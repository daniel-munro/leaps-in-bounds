"""Prints a binary non-overlapping code of length 20 with 11272 words, one
word per line: the words 0 b_1 b_2 ... b_m of length 20, where each block b_i
is 1, 01, 001 or 00011, and no block ends at position 2, 3 or 5. This is the
code that Proposition 10 of Stanovnik, Moškon and Mraz (arXiv:2307.12593)
builds from their optimal solution x = (1, 0, 0, 1, 0, 2, 3, 5, 11, ...) of
the integer program SQN, with every word of U_i in L_i for i >= 6."""

import sys

N = 20
BLOCKS = ["1", "01", "001", "00011"]
out = sys.stdout


def extend(word):
    if len(word) == N:
        out.write(word + "\n")
        return
    for block in BLOCKS:
        end = len(word) + len(block)
        if end <= N and end not in (2, 3, 5):
            extend(word + block)


extend("0")
