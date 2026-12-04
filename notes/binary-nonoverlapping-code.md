# Binary non-overlapping codes

The four exact maxima at lengths 30–33 and their enumeration are documented in the [Zenodo archive](https://doi.org/10.5281/zenodo.24841553). The marker construction supplies the lower bounds. The upper bounds use the integer optimization theorem of [Stanovnik, Moškon, and Mraz](https://doi.org/10.1007/s10623-023-01344-z) and two independently implemented exact traversals. The archive includes commands, code, receipts, and a disclosure of substantive AI work.

The existing binary Hamming-code verifier tests a different predicate. A new lower-bound checker could accept the marker length and check the resulting non-overlapping language and its count by a finite-state recurrence. For the upper bound, a checker would need to establish exhaustive coverage of the integer split profile tree and verify each pruning certificate. The archive contains reproducible enumerators but there is no platform-supported checker for this family yet.
