module
public import LeapsInBounds.Proofs.BandOverlapMiddleSeam
public import LeapsInBounds.Proofs.MapFoldingEnumeration

/-! Kernel-checked finite open-meander upper counts. Reuses the upstream
rank insertion enumeration (Daniel Munro / Leaps in Bounds contributors),
filtering the canonical strip words by the last cell's required rank.
The known open-meander numbers themselves are not a new computation claim. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingEnumeration
set_option maxHeartbeats 3000000

def meanderStates (g : ℕ) : List (List ℕ) :=
  (insertions (schedule (rules 1 (g+2)) 1 (g+1)) [0]).filter
    (fun a => a.getD (g+1) 0 == g+1)

-- Public version of elementary upstream get lemma, reproduced here
-- without changing the original certificate evidence files.
theorem meander_levels_get {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) (x : Cell m n) :
    (levels l).getD (cellId x) 0 = (l x).val := by
  change (List.ofFn fun i => (l (finProdFinEquiv.symm i)).val).getD
    (finProdFinEquiv x).val 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (finProdFinEquiv x).isLt]
  change (l (finProdFinEquiv.symm (finProdFinEquiv x))).val = _
  rw [Equiv.symm_apply_apply]

theorem meander_levels_inj {m n : ℕ} :
    Function.Injective (levels (m := m) (n := n)) := by
  intro l k he
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [←meander_levels_get l,he,meander_levels_get]

theorem fixed_levels_normalized {g : ℕ} (f : FixedEnds g) :
    normalizedLevels f.val.val=levels f.val.val := by
  have hh : (levels f.val.val).headD 0=0 := by
    rw [List.headD_eq_getD]
    have hzero : cellId ((0,0) : Cell 1 (g+2))=0 := by
      simp [cellId, finProdFinEquiv]
    calc
      _ = (f.val.val (0,0)).val := by simpa only [hzero] using meander_levels_get f.val.val (0,0)
      _ = 0 := f.property.1
  unfold normalizedLevels
  rw [hh]
  have hcut : LeapsInBounds.Proofs.MapFoldingEnumeration.cut (1*(g+2)) 0=id := by
    funext a
    simp [LeapsInBounds.Proofs.MapFoldingEnumeration.cut]
  rw [hcut,List.map_id]

theorem fixed_levels_mem {g : ℕ} (f : FixedEnds g) :
    levels f.val.val ∈ meanderStates g := by
  have hp := folding_partition (m:=1) (n:=g+2) (by omega) 0 (g+1)
    (by omega) f.val.property
  obtain ⟨z,hz,_⟩ := hp
  have hz' : z=[0] := by
    simpa [schedule,insertions] using hz.1
  have hmem := hz.2
  rw [hz',fixed_levels_normalized] at hmem
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · simpa [meanderStates] using hmem
  · simp only [beq_iff_eq]
    have hlast : cellId ((0,farAux g) : Cell 1 (g+2))=g+1 := by
      simp [cellId, finProdFinEquiv,farAux]
    calc
      _ = (f.val.val (0,farAux g)).val := by simpa only [hlast] using meander_levels_get f.val.val (0,farAux g)
      _ = g+1 := f.property.2

noncomputable def meanderEncode (g : ℕ) (f : FixedEnds g) : ↥(meanderStates g).toFinset :=
  ⟨levels f.val.val,List.mem_toFinset.mpr (fixed_levels_mem f)⟩

theorem meanderEncode_inj (g : ℕ) : Function.Injective (meanderEncode g) := by
  intro f k he
  apply Subtype.ext
  apply Subtype.ext
  exact meander_levels_inj (congrArg Subtype.val he)

theorem fixedEnds_le_length (g : ℕ) : Nat.card (FixedEnds g) ≤ (meanderStates g).length := by
  have h := Nat.card_le_card_of_injective (meanderEncode g) (meanderEncode_inj g)
  rw [Nat.card_eq_fintype_card (α:=↥(meanderStates g).toFinset),Fintype.card_coe] at h
  exact h.trans (List.toFinset_card_le _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_1 : Nat.card (FixedEnds 1) ≤ 1 :=
  (fixedEnds_le_length 1).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_2 : Nat.card (FixedEnds 2) ≤ 1 :=
  (fixedEnds_le_length 2).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_3 : Nat.card (FixedEnds 3) ≤ 2 :=
  (fixedEnds_le_length 3).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_4 : Nat.card (FixedEnds 4) ≤ 3 :=
  (fixedEnds_le_length 4).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_5 : Nat.card (FixedEnds 5) ≤ 8 :=
  (fixedEnds_le_length 5).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_6 : Nat.card (FixedEnds 6) ≤ 14 :=
  (fixedEnds_le_length 6).trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem meander_upper_7 : Nat.card (FixedEnds 7) ≤ 42 :=
  (fixedEnds_le_length 7).trans (by decide +kernel)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
