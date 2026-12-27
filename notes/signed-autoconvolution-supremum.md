# Supremum of signed autoconvolutions (Tao's 1d)

See also the notes on the [nonnegative variant](autoconvolution-supremum.md).

- **Which variant.** Sources mix three constants: this one, with `max_t |(f * f)(t)|`; the one-sided `max_t (f * f)(t)` for signed `f` (EinsteinArena's "third autocorrelation inequality", and Appendix A.5 of Bianchi et al., arXiv:2606.10402), whose records are smaller; and the nonnegative 1a. A witness for the one-sided variant isn't a witness here, and the checker rejects it unless `|f * f|` happens to be small enough too.
- **Size.** With xz, integers of 40 bits take about 5 bytes a step and of 56 bits about 7, and binary64 values about 7.4, so stored witnesses stop near 50,000 to 80,000 steps. Weill's 102,400 steps take 755 kB, and later records use 102,400 to 13,107,200 steps; these are attested from their published files.
- **Time.** Heights of both signs take three products of large integers instead of one. In pure Python, 102,400 steps of 56 bits take about 19 s, and the time grows like `N^1.6`.
- The trivial bound 1 follows from `∫ (f * f) = (∫ f)^2` over an interval of length 1. The 2026 lower bounds (Patankar's Rouché argument, Tomar's nested contours, Kirschenman's winding certificates) are interval-arithmetic proofs about zeros of `\hat f^2 - M sinc`, with no Lean formalization yet.
