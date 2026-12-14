"""Stream 201,599,427 non-overlapping words of length 35, one per line.

Use the split construction of Stanovnik, Moskon and Mraz (arXiv:2307.12593).
The only nonempty left classes are the five singletons below. In particular
0001111 = 0 + 001111 goes left at length 7, and 0101111 goes right.
"""

import sys

LEFT = (b"0", b"01", b"011", b"0111", b"0001111")
RIGHT = {1: (b"1",), 2: (), 3: (), 4: (), 5: (b"01111",),
         6: (b"001111",), 7: (b"0101111",)}


def emit(prefix, remaining):
    if remaining <= 18:
        sys.stdout.buffer.write(b"".join(prefix + w + b"\n" for w in RIGHT[remaining]))
        return
    for word in LEFT:
        emit(prefix + word, remaining - len(word))


if __name__ == "__main__":
    for size in range(8, 19):
        RIGHT[size] = tuple(word + tail for word in LEFT for tail in RIGHT[size - len(word)])
    emit(b"", 35)
