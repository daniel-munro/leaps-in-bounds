import Mathlib.Data.Finset.Sort
import LeapsInBounds.Proofs.CapSetExact.Residual
import LeapsInBounds.Proofs.CapSetExact.Counting

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.Proofs.CapSetExact.CapMask LeapsInBounds.CapSet Finset

/-- Every compatible point lies in its allowed row. -/
private theorem fits_row {b c} (ok : Compatible b c) {i : Fin 27} (hi : index.symm i ∈ c) :
    b ⊆ points 3 (row i) := by
  intro p hp
  have eq := row_correct i (index p)
  have ht := third_index (index.symm i) p
  simp only [Equiv.apply_symm_apply] at ht
  rw [ht] at eq
  have h := ok _ hi _ hp
  rw [mem_points, eq, Bool.not_eq_true']
  simpa only [mem_points, Bool.not_eq_true] using h

/-- Intersecting pools combines the independent row constraints. -/
private theorem fits_and {b : Finset (Point 3)} {m n}
    (hm : b ⊆ points 3 m) (hn : b ⊆ points 3 n) : b ⊆ points 3 (m &&& n) := by
  intro p hp
  simpa [mem, Nat.testBit_and] using And.intro ((mem_points _).mp (hm hp)) ((mem_points _).mp (hn hp))

/-- An eight-point bound for a pool also bounds every cap inside it. -/
private theorem bounded_eight {m b} (h : atMostEight m) (sub : b ⊆ points 3 m) (hb : IsCap b) :
    b.card ≤ 8 := by
  have hcard := card_le_card sub
  rw [card_points] at hcard
  simp [atMostEight] at h
  rcases h with h | ⟨h, hn⟩
  · omega
  · by_contra! hnine
    have eq := eq_of_subset_of_card_le sub (show (points 3 m).card ≤ b.card by rw [card_points]; omega)
    have := (isCap_points 3 m).mpr (eq ▸ hb)
    simp_all

/-- Choose k increasing nonzero indices in C, all different from the anchor at zero. -/
private theorem choose_rows {c : Finset (Point 3)} {k : ℕ} (enough : k+1 ≤ c.card) :
    ∃ e : Fin k ↪o Fin 27, ∀ j, 0 < (e j).val ∧ index.symm (e j) ∈ c := by
  let u := (c.map index.toEmbedding).erase 0
  have room : k ≤ u.card := by
    by_cases hz : (0 : Fin 27) ∈ c.map index.toEmbedding
    · simp [u, card_erase_of_mem hz]; omega
    · simp [u, erase_eq_of_notMem hz]; omega
  obtain ⟨v, hv, hk⟩ := exists_subset_card_eq room
  refine ⟨v.orderEmbOfFin hk, fun j => ?_⟩
  have mem := hv (v.orderEmbOfFin_mem hk j)
  obtain ⟨hne, hmem⟩ := mem_erase.mp mem
  constructor
  · exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
  · simpa using hmem

/-- With three points in the anchored layer, an opposite cap can have at most eight points. -/
private theorem bound_three {b c} (ok : Compatible b c) (zero : index.symm 0 ∈ c) (hb : IsCap b)
    (hc : 3 ≤ c.card) : b.card ≤ 8 := by
  obtain ⟨e, he⟩ := choose_rows (k := 2) hc
  let i := e 1
  let j : Fin i.val := ⟨e 0, e.strictMono (by decide : (0 : Fin 2) < 1)⟩
  have sub := fits_and (fits_and (fits_row ok zero) (fits_row ok (he 1).2)) (fits_row ok (he 0).2)
  exact bounded_eight (threeRows i j (he 0).1) sub hb

/-- Four anchored points leave at most six choices in the opposite layer. -/
private theorem bound_four {b c} (ok : Compatible b c) (zero : index.symm 0 ∈ c)
    (hc : 4 ≤ c.card) : b.card ≤ 6 := by
  obtain ⟨e, he⟩ := choose_rows (k := 3) hc
  let i := e 2
  let j : Fin i.val := ⟨e 1, e.strictMono (by decide : (1 : Fin 3) < 2)⟩
  let k : Fin j.val := ⟨e 0, e.strictMono (by decide : (0 : Fin 3) < 1)⟩
  have sub := fits_and (fits_and (fits_and (fits_row ok zero) (fits_row ok (he 2).2))
    (fits_row ok (he 1).2)) (fits_row ok (he 0).2)
  exact (card_le_card sub).trans ((card_points ..).symm ▸ fourRows i j k (he 0).1)

/-- Five anchored points leave at most five choices in the opposite layer. -/
private theorem bound_five {b c} (ok : Compatible b c) (zero : index.symm 0 ∈ c)
    (hc : 5 ≤ c.card) : b.card ≤ 5 := by
  obtain ⟨e, he⟩ := choose_rows (k := 4) hc
  let i := e 3
  let j : Fin i.val := ⟨e 2, e.strictMono (by decide : (2 : Fin 4) < 3)⟩
  let k : Fin j.val := ⟨e 1, e.strictMono (by decide : (1 : Fin 4) < 2)⟩
  let l : Fin k.val := ⟨e 0, e.strictMono (by decide : (0 : Fin 4) < 1)⟩
  have sub := fits_and (fits_and (fits_and (fits_and (fits_row ok zero) (fits_row ok (he 3).2))
    (fits_row ok (he 2).2)) (fits_row ok (he 1).2)) (fits_row ok (he 0).2)
  exact (card_le_card sub).trans ((card_points ..).symm ▸ fiveRows i j k l (he 0).1)

/-- After normalization, the two other layers together contribute at most eleven points. -/
theorem normalized_bound {b c : Finset (Point 3)} (ok : Compatible b c)
    (zero : index.symm 0 ∈ c) (hb : IsCap b) (small : c.card ≤ b.card) :
    b.card + c.card ≤ 11 := by
  have nine := upperThree b hb
  have three := bound_three ok zero hb
  have four := bound_four ok zero
  have five := bound_five ok zero
  omega

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
