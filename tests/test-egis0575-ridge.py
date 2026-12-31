#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Synthetic-only native matcher rejection/identity/input/cancel checks."""
import json
import math
import random
import struct
import subprocess
import sys

binary = sys.argv[1]
size = 103 * 52
background = bytes([128]) * size
def noise(seed):
    rng = random.Random(seed)
    return bytes(rng.randrange(40, 211) for _ in range(size))
def ridges(seed, stretch=1.0, dx=0, dy=0, contrast=60, period=(6, 12), flow=math.pi, squeeze=1.0):
    """Smooth ridge-like texture that can be moved and stretched exactly."""
    rng = random.Random(seed)
    waves = []
    for _ in range(16):
        angle, k = rng.uniform(0, flow), 2 * math.pi / rng.uniform(*period)
        waves.append((k * math.cos(angle), k * math.sin(angle), rng.uniform(0, 2 * math.pi)))
    return bytes(round(min(255, max(0, 128 + contrast * sum(
        math.sin(kx * ((x - 51) * stretch + dx) + ky * ((y - 26) * squeeze + dy) + phase) for kx, ky, phase in waves) / 4)))
        for y in range(52) for x in range(103))
def join(left, right, column):
    return bytes(a if i % 103 < column else b for i, (a, b) in enumerate(zip(left, right)))
def payload(reference, probe, gallery=None, frames=None, probe_background=background):
    gallery = gallery or [reference] * 6
    frames = frames or [probe] * 5
    return struct.pack('<I', len(gallery)) + b''.join(image + background for image in gallery) + b''.join(frames) + probe_background
def check(reference, probe, cancel=False, gallery=None, frames=None, probe_background=background):
    result = subprocess.run([binary] + (['cancel'] if cancel else []),
                            input=payload(reference, probe, gallery, frames, probe_background), capture_output=True, check=True, timeout=100)
    assert not result.stderr
    return json.loads(result.stdout)
for data in (b'', bytes(4), struct.pack('<I', 25), struct.pack('<I', 6) + bytes(size)):
    result = subprocess.run([binary], input=data, capture_output=True, check=False)
    assert result.returncode == 2 and not result.stdout
a = noise(1)
assert check(a, a)['accepted']
# An early valid match must not hide a bad LAST gallery area.
assert check(a, a, gallery=[a] * 14 + [background])['status'] == 3
# Gallery acceptance remains an OR, including a match in the LAST area.
b = noise(2)
assert check(a, a, gallery=[b] * 14 + [a])['accepted']
# Still require at least three of the SAME five frames against ONE area.
assert not check(a, a, frames=[a, a, b, b, b])['accepted']
assert check(a, a, frames=[a, a, a, b, b])['accepted']
# Two different enrolled areas cannot pool their two matching frames.
assert not check(a, a, gallery=[a, b] * 3, frames=[a, a, b, b, noise(3)])['accepted']
assert not check(a, noise(2))['accepted']
assert check(a, background)['status'] == 2
assert not check(background, a)['accepted']
assert check(a, a, True)['status'] == 4
periodic = bytes(int(128 + 60 * math.sin(2 * math.pi * (i // 103) / 7)) for i in range(size))
assert not check(periodic, periodic)['accepted']
# Every shift by one period fits this pattern: only the margin can tell.
grid = bytes(int(128 + 30 * (math.sin(2 * math.pi * (i // 103) / 9) + math.sin(2 * math.pi * (i % 103) / 9))) for i in range(size))
result = check(grid, grid)
assert not result['accepted'] and result['correlation'] > .99 and result['margin'] < .04
# So does an alignment that is itself too distorted to be accepted.
narrow = ridges(5, period=(6, 6.48), flow=.3)
assert not check(narrow, narrow)['accepted']
# Neighbours of the right alignment are no rivals, however wide the ridges are.
wide = {'period': (11, 16.5), 'flow': .5}
assert check(ridges(16, **wide), ridges(16, dx=10, dy=5, **wide))['accepted']
finger = ridges(4)
assert check(finger, ridges(4, dx=8, dy=4))['accepted']
assert check(finger, ridges(4, stretch=1.04))['accepted']
# A rigid sensor cannot stretch a finger this much.
assert not check(finger, ridges(4, stretch=1.12))['accepted']
assert not check(finger, ridges(4, stretch=1.055, squeeze=.95))['accepted']
# Matching half of the pad is not enough.
assert not check(finger, ridges(4, dx=20, dy=15))['accepted']
# Residue in the background must not stand in for ridges in the live image.
smooth = bytes(128 + round(42 * (i % 103 - 51) / 51) for i in range(size))
assert check(finger, smooth, probe_background=ridges(4, contrast=-20))['status'] == 2
assert check(finger, join(ridges(4), smooth, 25), probe_background=join(background, ridges(4, contrast=-30), 25))['status'] == 2
# Nor may other ridges on a part of the pad vouch for it.
result = check(finger, join(ridges(9, contrast=90), smooth, 18), probe_background=ridges(4, dx=-25, contrast=-20))
assert result['status'] == 0 and result['correlation'] > .99
# Nor the right ones, when the rest of the match is residue.
result = check(finger, join(finger, smooth, 72), probe_background=join(background, ridges(4, contrast=-30), 72))
assert result['status'] == 0 and result['correlation'] > .9
# Nor may residue lift a merely similar image over the limit.
other = ridges(9)
similar = bytes(min(255, max(0, round(128 + .76 * (a - 128) + .65 * (b - 128)))) for a, b in zip(finger, other))
result = check(finger, similar, probe_background=bytes(round(128 + .3 * (b - 128)) for b in other))
assert result['status'] == 0 and result['correlation'] > .85
print('Native ridge synthetic identity/wrong-texture/blank/ambiguity/distortion/overlap/residue/input/cancel checks passed')
