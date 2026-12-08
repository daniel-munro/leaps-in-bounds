import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Statements.Golomb
import LeapsInBounds.Proofs.GolombWindowFive

/-!
# Bridge from `GolombGapLowerBound` to `LeapsInBounds.Golomb.LowerBound`

Connects the pure-kernel Shifted-Rank Polymatroid Tree Verifier (`Core.checkTree`)
to the official `LeapsInBounds.Golomb.LowerBound n L` statement.
-/

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core

private def rulerGap {n : Nat} (a : Fin n ↪o ℕ) (k : Nat) : Nat :=
  if h : k + 1 < n then a ⟨k + 1, h⟩ - a ⟨k, Nat.lt_of_succ_lt h⟩ else 0

private theorem gapSum_rulerGap {n : Nat} (a : Fin n ↪o ℕ) (i len : Nat) (h : i + len < n) :
    gapSum (rulerGap a) i len = a ⟨i + len, h⟩ - a ⟨i, by omega⟩ := by
  induction len generalizing i with
  | zero => simp [gapSum]
  | succ len ih =>
    simp only [gapSum]
    have hi1 : i + 1 < n := by omega
    simp only [rulerGap, hi1, ↓reduceDIte]
    rw [ih (i + 1) (by omega)]
    have hidx : i + 1 + len = i + (len + 1) := by omega
    have h1 : a ⟨i, by omega⟩ ≤ a ⟨i + 1, hi1⟩ := a.monotone (by show i ≤ i + 1; omega)
    have h2 : a ⟨i + 1, hi1⟩ ≤ a ⟨i + 1 + len, by omega⟩ :=
      a.monotone (by show i + 1 ≤ i + 1 + len; omega)
    have heq_fin : (⟨i + 1 + len, by omega⟩ : Fin n) = ⟨i + (len + 1), h⟩ := by
      ext; omega
    rw [heq_fin] at h2 ⊢
    omega

private theorem isGolombGaps_rulerGap {n : Nat} {s : Finset ℕ}
    (hs : s.card = n) (hg : IsGolomb s) :
    IsGolombGaps n (rulerGap (s.orderEmbOfFin hs)) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk1 : k + 1 < n := by omega
    simp only [rulerGap, hk1, ↓reduceDIte]
    have hlt : s.orderEmbOfFin hs ⟨k, Nat.lt_of_succ_lt hk1⟩ < s.orderEmbOfFin hs ⟨k + 1, hk1⟩ :=
      (s.orderEmbOfFin hs).strictMono (by show k < k + 1; omega)
    omega
  · intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
    unfold pairVal at heq
    rw [gapSum_rulerGap (s.orderEmbOfFin hs) i1 (j1 - i1) (by omega),
        gapSum_rulerGap (s.orderEmbOfFin hs) i2 (j2 - i2) (by omega)] at heq
    have hf1 : (⟨i1 + (j1 - i1), by omega⟩ : Fin n) = ⟨j1, hj1⟩ := by ext; dsimp; omega
    have hf2 : (⟨i2 + (j2 - i2), by omega⟩ : Fin n) = ⟨j2, hj2⟩ := by ext; dsimp; omega
    rw [hf1, hf2] at heq
    have hlt1 : s.orderEmbOfFin hs ⟨i1, Nat.lt_trans hi1 hj1⟩ < s.orderEmbOfFin hs ⟨j1, hj1⟩ :=
      (s.orderEmbOfFin hs).strictMono hi1
    have hlt2 : s.orderEmbOfFin hs ⟨i2, Nat.lt_trans hi2 hj2⟩ < s.orderEmbOfFin hs ⟨j2, hj2⟩ :=
      (s.orderEmbOfFin hs).strictMono hi2
    obtain ⟨heq1, heq2⟩ := hg _ (s.orderEmbOfFin_mem hs _) _ (s.orderEmbOfFin_mem hs _)
      _ (s.orderEmbOfFin_mem hs _) _ (s.orderEmbOfFin_mem hs _) hlt1 hlt2 heq
    have hfin1 := (s.orderEmbOfFin hs).injective heq1
    have hfin2 := (s.orderEmbOfFin hs).injective heq2
    exact ⟨Fin.mk.inj hfin1, Fin.mk.inj hfin2⟩

/-- Convert any `GolombGapLowerBound n L` (`2 <= n` when `L > 0`) into the official
`LeapsInBounds.Golomb.LowerBound n L`. -/
theorem lowerBound_of_golombGapLowerBound {n L : Nat} (hn : 2 ≤ n)
    (h : GolombGapLowerBound n L) : LowerBound n L := by
  intro s hs hg
  have hgap := h (rulerGap (s.orderEmbOfFin hs)) (isGolombGaps_rulerGap hs hg)
  rw [gapSum_rulerGap (s.orderEmbOfFin hs) 0 (n - 1) (by omega)] at hgap
  have hf : (⟨0 + (n - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
  rw [hf] at hgap
  exact ⟨s.orderEmbOfFin hs ⟨0, by omega⟩, s.orderEmbOfFin_mem hs _,
         s.orderEmbOfFin hs ⟨n - 1, by omega⟩, s.orderEmbOfFin_mem hs _, hgap⟩

/-- Direct single-theorem entry point from `Core.checkTree` to `LeapsInBounds.Golomb.LowerBound`. -/
theorem lowerBound_of_checkTree {n L : Nat} {subLbs : List (Nat × Nat)} {root : CertTree}
    (hn : 2 ≤ n)
    (hsub_ok : SubLbsValid subLbs)
    (h : checkTree n L subLbs root = true) :
    LowerBound n L :=
  lowerBound_of_golombGapLowerBound hn (golombGapLowerBound_of_checkTree hsub_ok h)

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
