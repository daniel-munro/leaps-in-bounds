# De Bruijn–Newman constant

- **Pitfall:** Alpöge's Lean proof of the Riemann hypothesis (2026) proves Mathlib's `RiemannHypothesis`, not `UpperBound 0` in terms of H(t, z), so it can't be attested for the statement here as it is. Getting from one to the other needs H(0, z) = ξ(1/2 + iz/2)/8 and de Bruijn's theorem that H(t, ·) having only real zeros implies the same for every larger t, neither of which was in Mathlib as of 2026-11.
