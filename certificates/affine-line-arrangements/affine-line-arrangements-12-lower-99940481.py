"""Prints random arrangements of 12 lines, one per row: a b c for each line
a x + b y = c, here -s 1 t for the line y = s x + t. The slopes s start at 0
and increase by 1 to 31 from each line to the next, so no two lines are
parallel, and each t is uniform from -30000000 to 30000000. The 7 draws in
SKIP, where three of the lines meet at a point, aren't printed. Rows can
repeat a combinatorial type; the checker counts the distinct types.

The sampler is the one in the generator of
affine-line-arrangements-general-position-10-lower-56500001, by Badaoui and
Vaughan, with 12 lines and another seed. Standard library only, and seeded,
so the output is the same on every run.

This file is the generator of
affine-line-arrangements-general-position-12-lower-99940481,
unchanged: an arrangement in general position is an arrangement, so the same
rows count toward the number of all types."""

import random
import sys

N = 12
DRAWS = 100000000
SEED = 2026121212
SKIP = frozenset((9867577, 22942113, 30390033, 31616133, 35534425, 41216492, 95234057))

rand64 = random.Random(SEED).getrandbits
write = sys.stdout.buffer.write
pending = []
size = 0
for draw in range(DRAWS):
    s = 0
    parts = ["0 1 %d" % (rand64(64) % 60_000_001 - 30_000_000)]
    for _ in range(N - 1):
        s += 1 + rand64(64) % 31
        parts.append("%d 1 %d" % (-s, rand64(64) % 60_000_001 - 30_000_000))
    if draw in SKIP:
        continue
    row = " ".join(parts)
    pending.append(row)
    size += len(row) + 1
    if size >= 1 << 20:
        write(("\n".join(pending) + "\n").encode())
        pending = []
        size = 0
if pending:
    write(("\n".join(pending) + "\n").encode())
