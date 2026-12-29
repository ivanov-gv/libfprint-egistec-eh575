/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Deterministic USB/lifecycle tests. No reader, images from disk or system bus.
 * These test the driver callbacks, not the real image-device core or matcher.
 */
#include "drivers_api.h"

static GCancellable *test_get_cancellable (FpDevice *dev);
static void test_submit (FpiUsbTransfer        *transfer,
                         guint                  timeout,
                         GCancellable          *cancel,
                         FpiUsbTransferCallback callback,
                         gpointer               data);
static void test_activate_complete (FpImageDevice *dev,
                                    GError        *error);
static void test_deactivate_complete (FpImageDevice *dev,
                                      GError        *error);
static void test_session_error (FpImageDevice *dev,
                                GError        *error);
static void test_finger (FpImageDevice *dev,
                         gboolean       present);
static void test_image (FpImageDevice *dev,
                        FpImage       *image);
static void test_retry (FpImageDevice *dev,
                        FpDeviceRetry  reason);

#define fpi_device_get_cancellable test_get_cancellable
#define fpi_usb_transfer_submit test_submit
#define fpi_image_device_activate_complete test_activate_complete
#define fpi_image_device_deactivate_complete test_deactivate_complete
#define fpi_image_device_session_error test_session_error
#define fpi_image_device_report_finger_status test_finger
#define fpi_image_device_image_captured test_image
#define fpi_image_device_retry_scan test_retry
/* Skip the pause between initialization commands; keep the frame timing. */
#define g_timeout_add(delay, callback, data) g_timeout_add ((delay) == 2 ? 0 : (delay), callback, data)
#include "egis0575.c"
#undef g_timeout_add

typedef enum { GOOD, BAD_ACK, TRUNCATED, OVERFLOW, CANCEL_CALIBRATION, CANCEL_COMPARISON, EARLY_FINGER,
               SETTLING_PRESS, EARLY_TIMEOUT } Scenario;
static Scenario scenario;
static GCancellable *parent_cancel;
static FpiUsbTransfer *queued;
static guint queued_timeout;
static FpiUsbTransferCallback queued_cb;
static gpointer queued_data;
static guint activated, deactivated, errors, captured, submitted, frames;
static guint active_frames, retries;
static GError *last_error;
static int dc;
static int idle_bias;

static GCancellable *
test_get_cancellable (FpDevice *dev)
{
  return parent_cancel;
}

static void
test_submit (FpiUsbTransfer *transfer, guint timeout, GCancellable *cancel,
             FpiUsbTransferCallback callback, gpointer data)
{
  g_assert_null (queued);
  g_assert_cmpuint (timeout, >, 0);
  queued = transfer;
  queued_cb = callback;
  queued_data = data;
  queued_timeout = timeout;
  g_assert_null (cancel);
  submitted++;
}

static void
test_activate_complete (FpImageDevice *dev, GError *error)
{
  activated++;
  if (error)
    {
      errors++;
      g_clear_error (&last_error);
      last_error = error;
    }
  else
    {
      dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_AWAIT_FINGER_ON);
    }
}

static void
test_deactivate_complete (FpImageDevice *dev, GError *error)
{
  deactivated++;
  g_assert_no_error (error);
  dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_INACTIVE);
}

static void
test_session_error (FpImageDevice *dev, GError *error)
{
  g_assert_nonnull (error);
  errors++;
  g_clear_error (&last_error);
  last_error = error;
  dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_DEACTIVATING);
  dev_deactivate (dev);
}

static void
test_finger (FpImageDevice *dev, gboolean present)
{
  if (present)
    {
      dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_CAPTURE);
    }
  else
    {
      dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_DEACTIVATING);
      dev_deactivate (dev);
    }
}

static void
test_image (FpImageDevice *dev, FpImage *image)
{
  g_assert_cmpuint (image->width, ==, 206);
  g_assert_cmpuint (image->height, ==, 104);
  captured++;
  g_object_unref (image);
  if (scenario == CANCEL_COMPARISON)
    {
      dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_DEACTIVATING);
      dev_deactivate (dev);
    }
  else
    {
      dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_AWAIT_FINGER_OFF);
    }
}

static void
test_retry (FpImageDevice *dev, FpDeviceRetry reason)
{
  retries++;
  dev_change_state (dev, FPI_IMAGE_DEVICE_STATE_AWAIT_FINGER_OFF);
}

static void
dispatch (FpDeviceEgis0575 *self)
{
  FpiUsbTransfer *transfer = queued;
  FpiUsbTransferCallback callback = queued_cb;
  gpointer data = queued_data;
  GError *error = NULL;
  queued = NULL;
  transfer->actual_length = transfer->length;
  if (transfer->endpoint == EH575_EP_OUT)
    {
      if (transfer->buffer[4] == 0x61 && transfer->buffer[5] == 0x0f)
        dc = transfer->buffer[6];
    }
  else if (transfer->length == 64)
    {
      uint8_t op = self->command.data[4];
      transfer->actual_length = 7 + ((op == 0x62 || op == 0x63 || op == 0x71) ? self->command.data[6] : 0);
      memcpy (transfer->buffer, "SIGE", 4);
      transfer->buffer[4] = self->command.data[5];
      transfer->buffer[5] = self->mode == COMMAND_DC_READ ? dc : self->command.data[6];
      transfer->buffer[6] = scenario == BAD_ACK ? 0 : 1;
    }
  else if (transfer->length == 512)
    {
      error = g_error_new_literal (G_USB_DEVICE_ERROR, G_USB_DEVICE_ERROR_TIMED_OUT, "optional ACK absent");
    }
  else
    {
      int base = MAX (0, MIN (255, 128 + (dc - 32) * 23 + idle_bias));
      int amplitude = self->activating ? 12 : (captured ? 12 : 40);
      if ((scenario == EARLY_FINGER && self->activating && frames < 6) || scenario == EARLY_TIMEOUT)
        amplitude = 40;
      transfer->actual_length = self->frame_used ? 236 : 5120;
      if (scenario == OVERFLOW)
        transfer->actual_length = 8192;
      if (scenario == TRUNCATED && self->frame_used)
        transfer->actual_length = 0;
      for (gssize i = 0; i < transfer->actual_length; i++)
        transfer->buffer[i] = MAX (0, MIN (255, base + ((i + self->frame_used) % 7 < 3 ? amplitude : -amplitude)));
      if (!self->activating && !self->frame_used)
        active_frames++;
      if (scenario == SETTLING_PRESS && !self->activating && !captured)
        {
          for (gssize i = 0; i < transfer->actual_length; i++)
            {
              guint index = i + self->frame_used;
              guint shift = active_frames < 10 ? active_frames : 0;
              int background = index % 7 < 3 ? 12 : -12;
              int signal = (index + shift) % 7 < 3 ? 40 : -40;
              transfer->buffer[i] = base + background + signal;
            }
        }
      if (self->frame_used == 0)
        frames++;
      if (scenario == EARLY_TIMEOUT && frames == 2)
        self->operation_deadline = g_get_monotonic_time () + 1000;
      if (scenario == CANCEL_CALIBRATION && frames == 2)
        g_cancellable_cancel (parent_cancel);
    }
  callback (transfer, FP_DEVICE (self), data, error);
  fpi_usb_transfer_unref (transfer);
}

static FpDeviceEgis0575 *
new_device (Scenario selected)
{
  scenario = selected;
  activated = deactivated = errors = captured = submitted = frames = 0;
  active_frames = retries = 0;
  g_clear_error (&last_error);
  dc = 32;
  idle_bias = 0;
  parent_cancel = g_cancellable_new ();
  return g_object_new (fpi_device_egis0575_get_type (), NULL);
}

static void
assert_full_timeout (void)
{
  if (queued->endpoint == EH575_EP_OUT || queued->length == 64)
    g_assert_cmpuint (queued_timeout, ==, 500);
  else if (queued->length == 512)
    g_assert_cmpuint (queued_timeout, ==, 20);
  else
    g_assert_cmpuint (queued_timeout, >, 1000);
}

static void
run_until_stopped (FpDeviceEgis0575 *self)
{
  gint64 deadline = g_get_monotonic_time () + 5000000;

  while (self->running && g_get_monotonic_time () < deadline)
    {
      if (queued)
        dispatch (self);
      else
        g_main_context_iteration (NULL, TRUE);
    }
  g_assert_false (self->running);
  g_assert_null (queued);
  g_assert_cmpuint (self->timer, ==, 0);
}

static void
test_failure (gconstpointer data)
{
  FpDeviceEgis0575 *self = new_device (GPOINTER_TO_INT (data));

  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (activated, ==, 1);
  g_assert_cmpuint (errors, ==, 1);
  g_assert_cmpuint (captured, ==, 0);
  /* Only a broken exchange needs close/reopen; a stop between frames does not. */
  g_assert_cmpint (self->poisoned, ==, scenario == BAD_ACK || scenario == TRUNCATED || scenario == OVERFLOW);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

static void
test_capture (gconstpointer data)
{
  FpDeviceEgis0575 *self = new_device (GPOINTER_TO_INT (data));

  /* Also exercise the bounded DC search rather than only the fast path. */
  dc = 36;
  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (activated, ==, 1);
  g_assert_cmpuint (deactivated, ==, 1);
  g_assert_cmpuint (errors, ==, 0);
  g_assert_cmpuint (captured, ==, 1);
  g_assert_cmpint (dc, ==, 32);
  g_assert_cmpuint (retries, ==, 0);
  g_assert_cmpint (fp_device_get_scan_type (FP_DEVICE (self)), ==, FP_SCAN_TYPE_PRESS);
  if (scenario == SETTLING_PRESS)
    g_assert_cmpuint (active_frames, >=, 12);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

static void
test_initial_cancel (void)
{
  FpDeviceEgis0575 *self = new_device (GOOD);

  dev_activate (FP_IMAGE_DEVICE (self));
  g_cancellable_cancel (parent_cancel);
  run_until_stopped (self);
  /* Initialization is one exchange: it completes, then no frame is started. */
  g_assert_cmpuint (submitted, >, 1);
  g_assert_cmpuint (frames, ==, 0);
  g_assert_cmpuint (errors, ==, 1);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

typedef enum { STOP_DEADLINE, STOP_CANCEL, STOP_DEACTIVATE } Stop;

/* Stop the scan at every transfer and timer wait, from the first command into
 * live scanning. The reader must never see an abandoned exchange, and no
 * transfer may get a shortened timeout.
 */
static void
test_stop_between_frames (gconstpointer data)
{
  Stop stop = GPOINTER_TO_INT (data);
  guint stop_at = 0, timer_stops = 0;
  gboolean reached = TRUE;

  while (reached)
    {
      FpDeviceEgis0575 *self = new_device (GOOD);
      guint frames_at_stop = 0, step = 0;
      reached = FALSE;
      stop_at++;
      dev_activate (FP_IMAGE_DEVICE (self));
      while (self->running && (reached || active_frames < 2))
        {
          g_assert_true (queued || self->timer);
          if (queued)
            assert_full_timeout ();
          if (++step == stop_at)
            {
              gboolean mid_exchange = self->wire_dirty;
              timer_stops += !queued;
              reached = TRUE;
              frames_at_stop = frames;
              if (stop == STOP_DEADLINE)
                self->operation_deadline = 0;
              else if (stop == STOP_CANCEL)
                g_cancellable_cancel (parent_cancel);
              else
                dev_deactivate (FP_IMAGE_DEVICE (self));
              /* Only an idle wire may stop at once. */
              g_assert_true (self->running || !mid_exchange);
            }
          if (queued)
            dispatch (self);
          else if (self->running)
            g_main_context_iteration (NULL, TRUE);
        }
      if (reached)
        {
          g_assert_null (queued);
          g_assert_false (self->wire_dirty);
          g_assert_cmpuint (self->timer, ==, 0);
          g_assert_cmpuint (frames - frames_at_stop, <=, 1);
          g_assert_cmpuint (errors, ==, stop == STOP_DEACTIVATE ? 0 : 1);
          if (stop == STOP_DEADLINE)
            g_assert_error (last_error, G_IO_ERROR, G_IO_ERROR_TIMED_OUT);
          else if (stop == STOP_CANCEL)
            g_assert_error (last_error, G_IO_ERROR, G_IO_ERROR_CANCELLED);
          g_assert_false (self->poisoned);
        }
      else
        {
          dev_deactivate (FP_IMAGE_DEVICE (self));
          run_until_stopped (self);
        }
      g_object_unref (self);
      g_object_unref (parent_cancel);
    }
  g_assert_cmpuint (stop_at, >, 100);
  g_assert_cmpuint (timer_stops, >, 40);
}

static void
test_clean_reactivation (void)
{
  FpDeviceEgis0575 *self = new_device (GOOD);

  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_false (self->poisoned);
  captured = 0;
  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (activated, ==, 2);
  g_assert_cmpuint (deactivated, ==, 2);
  g_assert_cmpuint (captured, ==, 1);
  g_assert_cmpuint (errors, ==, 0);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

static void
test_polling_policy (void)
{
  FpDeviceEgis0575 *self = new_device (GOOD);
  const gint64 now = 1000000;

  self->image_state = FPI_IMAGE_DEVICE_STATE_AWAIT_FINGER_ON;
  g_assert_cmpuint (frame_interval (self, now), ==, 20);
  self->image_state = FPI_IMAGE_DEVICE_STATE_CAPTURE;
  self->settle_until = now + 250000;
  g_assert_cmpuint (frame_interval (self, now), ==, 80);
  g_assert_cmpuint (frame_interval (self, now + 240000), ==, 10);
  g_assert_cmpuint (frame_interval (self, now + 249999), ==, 1);
  g_assert_cmpuint (frame_interval (self, self->settle_until), ==, 80);
  self->sample_count = 1;
  g_assert_cmpuint (frame_interval (self, now), ==, 80);
  self->image_state = FPI_IMAGE_DEVICE_STATE_AWAIT_FINGER_OFF;
  g_assert_cmpuint (frame_interval (self, now), ==, 80);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

static void
test_cached_early_contact (void)
{
  FpDeviceEgis0575 *self = new_device (GOOD);

  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_true (self->calibration.valid);
  guint8 saved[EH575_CALIBRATION_SIZE];
  memcpy (saved, self->calibration.bytes, sizeof saved);
  captured = frames = active_frames = 0;
  scenario = EARLY_FINGER;
  dc = 36; /* Initialization must restore the cached DC before using its bg. */
  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (errors, ==, 0);
  g_assert_cmpuint (captured, ==, 1);
  g_assert_cmpint (dc, ==, 32);
  g_assert_cmpuint (frames - active_frames, ==, 2);
  g_assert_cmpmem (saved, sizeof saved, self->calibration.bytes, sizeof saved);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

static void
test_cached_idle (void)
{
  FpDeviceEgis0575 *self = new_device (GOOD);

  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  guint8 saved[EH575_CALIBRATION_SIZE];
  memcpy (saved, self->calibration.bytes, sizeof saved);
  captured = frames = active_frames = 0;
  dc = 53;
  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (errors, ==, 0);
  g_assert_cmpuint (captured, ==, 1);
  g_assert_cmpint (dc, ==, 32);
  g_assert_cmpuint (frames - active_frames, ==, 2);
  g_assert_cmpmem (saved, sizeof saved, self->calibration.bytes, sizeof saved);
  /* A measured idle mismatch must instead cause real remeasurement/search. */
  captured = frames = active_frames = 0;
  idle_bias = 24;
  dev_activate (FP_IMAGE_DEVICE (self));
  run_until_stopped (self);
  g_assert_cmpuint (errors, ==, 0);
  g_assert_cmpuint (captured, ==, 1);
  g_assert_cmpuint (frames - active_frames, >, 4);
  g_assert_cmpint (dc, ==, 31);
  g_assert_true (self->calibration.valid);
  g_assert_cmpint (self->calibration.bytes[10], ==, 31);
  g_object_unref (self);
  g_object_unref (parent_cancel);
}

int
main (int argc, char **argv)
{
  g_test_init (&argc, &argv, NULL);
  g_test_add_data_func ("/egis0575/bad-ack", GINT_TO_POINTER (BAD_ACK), test_failure);
  g_test_add_data_func ("/egis0575/truncated", GINT_TO_POINTER (TRUNCATED), test_failure);
  g_test_add_data_func ("/egis0575/overflow", GINT_TO_POINTER (OVERFLOW), test_failure);
  g_test_add_data_func ("/egis0575/calibration-cancel", GINT_TO_POINTER (CANCEL_CALIBRATION), test_failure);
  g_test_add_data_func ("/egis0575/early-finger-lift-recovery", GINT_TO_POINTER (EARLY_FINGER), test_capture);
  g_test_add_data_func ("/egis0575/cold-early-contact-deadline", GINT_TO_POINTER (EARLY_TIMEOUT), test_failure);
  g_test_add_data_func ("/egis0575/capture-lift", GINT_TO_POINTER (GOOD), test_capture);
  g_test_add_data_func ("/egis0575/settling-press", GINT_TO_POINTER (SETTLING_PRESS), test_capture);
  g_test_add_data_func ("/egis0575/capture-cancel", GINT_TO_POINTER (CANCEL_COMPARISON), test_capture);
  g_test_add_func ("/egis0575/initial-cancel", test_initial_cancel);
  g_test_add_data_func ("/egis0575/deadline-between-frames", GINT_TO_POINTER (STOP_DEADLINE), test_stop_between_frames);
  g_test_add_data_func ("/egis0575/cancel-between-frames", GINT_TO_POINTER (STOP_CANCEL), test_stop_between_frames);
  g_test_add_data_func ("/egis0575/deactivate-between-frames", GINT_TO_POINTER (STOP_DEACTIVATE), test_stop_between_frames);
  g_test_add_func ("/egis0575/clean-reactivation", test_clean_reactivation);
  g_test_add_func ("/egis0575/polling-policy", test_polling_policy);
  g_test_add_func ("/egis0575/cached-early-contact-restores-dc", test_cached_early_contact);
  g_test_add_func ("/egis0575/cached-idle-skips-search-drift-remeasures", test_cached_idle);
  return g_test_run ();
}
