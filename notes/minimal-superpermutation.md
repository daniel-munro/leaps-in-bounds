# Minimal superpermutations

## Upper bounds by construction

- The standard recursive construction (replace each permutation `p` of `n - 1` symbols, in order of first appearance in the string for `n - 1`, with `p n p`, merging overlaps) has length `1! + 2! + … + n!`. Certified for `n` up to 9 (46233 for `n = 8`, 409113 for `n = 9`). The string for `n = 9` is 409 kB, so it's stored xz-compressed (22 kB). The checker takes a few seconds.
- The records for `n = 8` and `n = 9`, 46205 and 408966, are Egan's construction (`egan-superpermutations`), of length `n! + (n-1)! + (n-2)! + (n-3)! + n - 3`, which uses Williams' Hamilton cycles in a Cayley graph of the symmetric group. Not reproduced here, but the published strings are now certified (see below).

## Published superpermutations imported (Nov 2026)

The superpermutators repository (github.com/superpermutators/superperm, `superpermutations/<n>/`) keeps the record strings, and certificates now use them for L(6) <= 872, L(7) <= 5906, L(8) <= 46173 and L(9) <= 408966. For n = 8 it has strings shorter than Egan's 46205, added in 2026: 46204 (Raudvere), 46188 and 46173/46174, now in the literature data. No string of length 5905 for n = 7 (Teodorescu, on the Google Group) was in the repository when checked, so that bound wasn't certified then (it now is, from W-0021: see below). It is now on the Superpermutation Almanac (https://superpermutations.com) as W-0021, with raw text at https://superpermutations.com/w/W-0021/download/text, and the Almanac's /api/words also has the n = 9 records 408719 (W-0099) and 408717 (W-0103), which aren't in the superpermutators repository and have since been superseded. L(6) = 872 is now proved (`gheorghe-2026` and later Lean proofs), so the n = 6 lower bound needs a Lean certificate rather than a witness.

## Almanac words imported (2026-12-03)

An AI agent (Claude) imported W-0021 from the Superpermutation Almanac (its data are CC BY 4.0), from the raw text at `/w/<id>/download/text`, for L(7) <= 5905 (Teodorescu). The Almanac writes a word on the symbols 0 to n - 1 and the checker here wants 1 to n, so each symbol was shifted by one. Before that, the SHA-256 of the downloaded word was compared with the one in `/api/words/<id>`, and it matches.

W-0245, for L(9) <= 408691 (Halfar), was imported the same way and passes the same check, but it isn't kept as a certificate: the Almanac has since listed two shorter words for n = 9, W-0267 (408690, Echols, 2026-12-01) and W-0270 (408689, Echols, 2026-12-02), and a certificate for the shortest implies the others. Both are now in the literature data (`echols-2026-12-01`, `echols-2026-12-02`), and L(9) <= 408689 is certified from W-0270, imported the same way.
