module

public import LeapsInBounds.Statements.BookRamsey
public import LeapsInBounds.Proofs.BookRamsey612.RegularBridge
public import LeapsInBounds.Proofs.BookRamsey612.Terminals
public import LeapsInBounds.Proofs.BookRamsey612.Five
public import LeapsInBounds.Proofs.BookRamsey612.Singleton

@[expose] public section


namespace BookRamsey612
open IdentitiesCore Finset

theorem no_book_ramsey_6_12_37 (G : BookGraph37) : False := by
  by_cases top : ∃ i, G.x i = 1
  · obtain ⟨i, hi⟩ := top
    exact G.no_regular 1 (Or.inr rfl) (G.at18 i hi)
  have mx (i) : G.x i ≤ 0 := by
    have := G.x1 i
    have : G.x i ≠ 1 := fun e => top ⟨_, e⟩
    omega
  have two (i) : G.x i = -1 ∨ G.x i = 0 := by
    have := G.xm1 mx i
    have := mx i
    omega
  by_cases reg : ∃ i, G.x i = 0
  · have C : G.Classes := ⟨two, reg⟩
    rcases C.small with h|h|h
    · obtain ⟨v,hv⟩ := card_eq_one.mp (show G.X.card = 1 by unfold BookGraph37.h at h; omega)
      exact BookGraph37.One.impossible (show G.One v from ⟨C,hv⟩)
    · exact C.three h
    · exact C.five h
  · exact G.no_regular (-1) (Or.inl rfl) fun i => (two i).resolve_right (fun e => reg ⟨i,e⟩)

theorem ramsey_book_6_12_le_37
    (Adj : Fin 37 → Fin 37 → Prop) [DecidableRel Adj]
    (hsymm : ∀ i j, Adj i j → Adj j i)
    (hloop : ∀ i, ¬ Adj i i)
    (hred : ∀ i j, i ≠ j → Adj i j →
      (Finset.univ.filter (fun k : Fin 37 => Adj i k ∧ Adj j k)).card ≤ 5)
    (hblue : ∀ i j, i ≠ j → ¬ Adj i j →
      (Finset.univ.filter (fun k : Fin 37 => k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k)).card ≤ 11) :
    False := by
  let A (i j : Fin 37) : ℤ := if Adj i j then 1 else 0
  have sym (i j) : A i j = A j i := by
    by_cases h : Adj i j
    · simp [A,h,hsymm _ _ h]
    · simp [A,h, show ¬ Adj j i from fun e => h (hsymm _ _ e)]
  refine no_book_ramsey_6_12_37 {
    A := A
    symm := sym
    loopless := fun i => by simp [A,hloop i]
    zero_one := fun i j => by unfold A; split <;> simp
    red_book := ?_
    blue_book := ?_ }
  · intro i j ne ha
    have h := hred i j ne (by simpa [A] using ha)
    have pt (k) : A i k * A k j = if Adj i k ∧ Adj j k then (1 : ℤ) else 0 := by
      rw [sym k j]
      by_cases a : Adj i k <;> by_cases b : Adj j k <;> simp [A,a,b]
    simp_rw [pt]
    rw [← sum_filter]
    simpa using (Int.ofNat_le.mpr h)
  · intro i j ne ha
    have h := hblue i j ne (by simpa [A] using ha)
    have pt (k) : A k j = 0 ↔ ¬ Adj j k := by rw [sym k j]; simp [A]
    have pi (k) : A i k = 0 ↔ ¬ Adj i k := by simp [A]
    simp only [pt,pi]
    rw [← sum_filter]
    simpa using (Int.ofNat_le.mpr h)

end BookRamsey612


namespace LeapsInBounds.Proofs.BookRamsey612

open LeapsInBounds

/-- Every red-blue coloring of `K_37` contains a red `B_6` or a blue `B_12`: `R(B_6, B_12) ≤ 37`. -/
theorem book_ramsey_6_12_upper : BookRamsey.UpperBound 6 12 37 := by
  classical
  intro G
  by_cases hr : BookRamsey.HasBook G 6
  · exact Or.inl hr
  · right
    by_contra hb
    refine BookRamsey612.ramsey_book_6_12_le_37 (fun i j => G.Adj i j)
      (fun _ _ h => G.symm.symm _ _ h) (fun i => G.loopless.irrefl i) ?_ ?_
    · intro i j _ hij
      by_contra hlt
      have h6 : 6 ≤ (Finset.univ.filter (fun k : Fin 37 => G.Adj i k ∧ G.Adj j k)).card := by omega
      obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq h6
      exact hr ⟨i, j, hij, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩
    · intro i j hij hna
      by_contra hlt
      have h12 : 12 ≤ (Finset.univ.filter (fun k : Fin 37 => k ≠ i ∧ k ≠ j ∧ ¬ G.Adj i k ∧ ¬ G.Adj j k)).card := by omega
      obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq h12
      refine hb ⟨i, j, ⟨hij, hna⟩, s, hcard, fun w hw => ?_⟩
      have hfw := (Finset.mem_filter.mp (hs hw)).2
      exact ⟨⟨hfw.1.symm, hfw.2.2.1⟩, ⟨hfw.2.1.symm, hfw.2.2.2⟩⟩

end LeapsInBounds.Proofs.BookRamsey612
