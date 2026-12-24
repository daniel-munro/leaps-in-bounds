module
public import LeapsInBounds.Proofs.RootedGaps.Recolor
public import LeapsInBounds.Statements.Folding
import all LeapsInBounds.Proofs.MapFoldingCatalan

/-! Import the private partners of #622 directly. Width is n+1 in this file.
The two obstruction lemmas below come from PanoramicaSystems/leaps-in-bounds,
folding-intervals/extra.lean.txt at a0b06dd59f7866d45441601727cf7bb17a7b1648.
The recovery induction follows MapFoldingCatalan.recover (MIT, see LICENSE). -/
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Finset
variable {m n : ℕ} {odd ban : Bool}
/-- Every nonempty subset closed under the two horizontal partner maps
contains a first-column level. This applies even to sets wrapping around
the end of the stack, and needs no noncrossing assumption. -/
private theorem closed_hits_first (s : Stack m n) (X : Set (Lev m n))
    (hn : X.Nonempty)
    (hc : ∀ p x, x ∈ X → mate s p x ∈ X) :
    ∃ i : Fin m, s (i, 0) ∈ X := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨⟨i, j⟩, rfl⟩ := s.surjective x
  refine ⟨i, ?_⟩
  induction j using Fin.induction with
  | zero => exact hx
  | succ j ih =>
    let p : Fin 2 := ⟨j.val % 2, by omega⟩
    have hj : step p j.castSucc = j.succ := by
      simp [step, p, j.isLt, Fin.ext_iff]
    have he : mate s p (s (i, j.castSucc)) = s (i, j.succ) := by
      rw [mate_cell, hj]
    apply ih
    have h := hc p _ hx
    rw [← he, mate_twice] at h
    exact h

/-- When the row has at least three cells, no moving edge has
both ends in the two boundary columns. -/
private theorem boundary_partner_interior (s : Stack m n) (hn : 2 ≤ n)
    (p : Fin 2) (x : Lev m n) (hmove : mate s p x ≠ x)
    (hb : (s.symm x).2 = 0 ∨ (s.symm x).2 = Fin.last n) :
    (s.symm (mate s p x)).2 ≠ 0 ∧ (s.symm (mate s p x)).2 ≠ Fin.last n := by
  obtain ⟨⟨i,j⟩, rfl⟩ := s.surjective x
  simp only [mate_cell, Equiv.symm_apply_apply] at hb hmove ⊢
  have h : step p j ≠ j := fun e => hmove (by rw [e])
  have hd := step_dir p j h
  have lim : (step p j).val < n + 1 := (step p j).isLt
  clear hmove h
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hb ⊢
  omega

private def raw (s : Stack m n) : Raw (m*(n+1)) := ⟨firsts s,(ends s).val,mate s⟩
private lemma first_iff (s : Stack m n) (x : Lev m n) :
    x ∈ (raw s).F ↔ (s.symm x).2 = 0 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective x
  have he (k : Fin m) : starts s k = s (k,0) := rfl
  simp [raw,mem_firsts,he,s.injective.eq_iff,eq_comm]
private lemma last_iff (s : Stack m n) (x : Lev m n) :
    x ∈ (raw s).L ↔ (s.symm x).2 = Fin.last n := by
  obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective x
  simp [raw,ends,s.injective.eq_iff,eq_comm]
private lemma edge_iff (s : Stack m n) (x : Lev m n) :
    (raw s).Edge x ↔ (s.symm x).2 = 0 ∨ (s.symm x).2 = Fin.last n := by
  rw [Raw.Edge,first_iff,last_iff]

private theorem legal (s : Stack m n) (hs : IsFolding s) (hm : 0 < m) (hn : 0 < n)
    (ho : odd = decide (n%2 = 0)) (hb : ban = true → 2 ≤ n) :
    (raw s).Legal m odd ban := by
  refine ⟨hm,card_firsts s,(ends s).property,?_,fun p => ⟨mate_twice s p,nested_mate hs p⟩,?_,?_⟩
  · intro x hx hy
    rw [first_iff] at hx
    rw [last_iff] at hy
    have he := hx.symm.trans hy
    simp [Fin.ext_iff] at he
    omega
  · intro p x
    change mate s p x = x ↔ (x ∈ firsts s ∧ p = 1) ∨ (x ∈ (ends s).val ∧ _)
    rw [fixed_levels,mem_firsts,ho]
    have h₁ : 0 ≠ p.val ↔ p = 1 := by simp only [Fin.ext_iff,Fin.val_one]; omega
    have h₂ : n%2 = p.val ↔ p = (if decide (n%2 = 0) then 0 else 1) := by
      simp only [decide_eq_true_eq]; split <;> simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one] <;> omega
    rw [h₁,h₂]
  · intro h x hx he hy
    have a := boundary_partner_interior s (hb h) 0 x hx ((edge_iff s x).1 he)
    exact ((edge_iff s _).1 hy).elim a.1 a.2

private theorem clean (s : Stack m n) : (raw s).Clean := by
  have aux (X : Lev m n → Prop) (x) (hx : X x)
      (h : ∀ p y, X y → X (mate s p y)) (inner : ∀ y, X y → y ∉ (raw s).F) : False := by
    obtain ⟨i,hi⟩ := closed_hits_first s {y | X y} ⟨x,hx⟩ h
    exact inner _ hi ((first_iff s (s (i,0))).2 (by simp))
  constructor
  · rintro x ⟨X,h,hx⟩
    exact aux X x hx h.closed fun y hy he => h.inner y hy (.inl he)
  · rintro i x ⟨X,h,hx⟩
    obtain ⟨y,rfl⟩ := (turn i).surjective x
    apply aux (fun z => X (turn i z)) y hx
    · intro p z hz
      have he := h.closed p _ hz
      rw [Raw.rotP] at he
      exact he
    · intro z hz he
      exact h.inner _ hz (.inl (((raw s).rotF i z).2 he))

private abbrev Fold (m n : ℕ) := {s : Stack m n // IsFolding s}
private abbrev Stamp (m : ℕ) := {s : Fin 1 × Fin m ≃ Fin (1*m) // IsFolding s}
private def stamp (s : Fold m n) : Stamp m := ⟨strip s.val,strip_folds _ s.property⟩

private lemma recoverFrom {s t : Fold m n} (hF : (raw s.val).F = (raw t.val).F)
    (hP : mate s.val = mate t.val) (hst : stamp s = stamp t) : s = t := by
  have he : firstCode s.val s.property = firstCode t.val t.property :=
    Prod.ext (Subtype.ext hF) hst
  have hs := firstCode_inj s.property t.property he
  apply Subtype.ext
  ext ⟨i,j⟩ : 1
  induction j using Fin.induction with
  | zero => exact hs i
  | succ j ih =>
    let p : Fin 2 := ⟨j.val%2,by omega⟩
    have hj : step p j.castSucc = j.succ := by simp [step,p,j.isLt,Fin.ext_iff]
    have follow (u : Stack m n) : mate u p (u (i,j.castSucc)) = u (i,j.succ) := by
      rw [mate_cell]; exact congrArg (fun c => u (i,c)) hj
    rw [← follow,← follow t.val,hP,ih]

/-- Rows of a reference stack cannot change rows in a second stack with
the same partners. This uses only actual paths, never arbitrary cycles. -/
private lemma same_row (s t : Stack m n) (h : mate s = mate t) (i : Fin m) (j : Fin (n+1)) :
    (t.symm (s (i,j))).1 = (t.symm (s (i,0))).1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    let p : Fin 2 := ⟨j.val%2,by omega⟩
    have hj : step p j.castSucc = j.succ := by simp [step,p,j.isLt,Fin.ext_iff]
    have e : mate s p (s (i,j.castSucc)) = s (i,j.succ) := by rw [mate_cell,hj]
    rw [← e,h]
    simpa only [mate,Equiv.symm_apply_apply] using ih

private lemma endpoint_flip (s t : Stack m n) (hn : 0 < n)
    (h : mate s = mate t) (e : ∀ x, (raw s).Edge x ↔ (raw t).Edge x) (i : Fin m) :
    s (i,Fin.last n) ∈ (raw t).F ↔ s (i,0) ∉ (raw t).F := by
  have a := (edge_iff t _).1 ((e _).1 ((edge_iff s (s (i,0))).2 (by simp)))
  have b := (edge_iff t _).1 ((e _).1 ((edge_iff s (s (i,Fin.last n))).2 (by simp)))
  have ne : (t.symm (s (i,Fin.last n))).2 ≠ (t.symm (s (i,0))).2 := by
    intro he
    have eq := s.injective (t.symm.injective (Prod.ext (same_row s t h i _) he))
    simp [Fin.ext_iff] at eq
    omega
  rw [first_iff,first_iff]
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at a b ne ⊢
  omega

private def reference (s : Stack m n) : Stack m n :=
  Classical.choose (show ∃ u : Stack m n, mate u = mate s from ⟨s,rfl⟩)
private lemma ref_mate (s : Stack m n) : mate (reference s) = mate s :=
  Classical.choose_spec (show ∃ u : Stack m n, mate u = mate s from ⟨s,rfl⟩)
private lemma ref_eq {s t : Stack m n} (h : mate s = mate t) : reference s = reference t := by
  unfold reference
  congr 1
  funext u
  rw [h]

private def bits (s : Fold m n) (i : Fin m) : Bool :=
  decide (reference s.val (i,0) ∈ (raw s.val).F)

private lemma even_edges (s t : Stack m n) (ho : n%2 ≠ 0) (h : mate s = mate t) (x) :
    (raw s).Edge x ↔ (raw t).Edge x := by
  have eq (u : Stack m n) : (raw u).Edge x ↔ mate u 1 x = x := by
    rw [fixed_levels]
    have : n%2 = 1 := by omega
    simp [Raw.Edge,raw,mem_firsts,this]
  rw [eq,eq,h]

private lemma from_bits {s t : Fold m n} (hn : 0 < n) (ho : n%2 ≠ 0)
    (h : mate s.val = mate t.val) (hb : bits s = bits t) :
    (raw s.val).F = (raw t.val).F := by
  let u := reference s.val
  have hu : mate u = mate s.val := ref_mate _
  have hv := hu.trans h
  have a (i) : u (i,0) ∈ (raw s.val).F ↔ u (i,0) ∈ (raw t.val).F := by
    have hh := congrFun hb i
    simp only [bits,← ref_eq h,decide_eq_decide] at hh
    exact hh
  ext x
  by_cases e : (raw u).Edge x
  · obtain ⟨⟨i,j⟩,rfl⟩ := u.surjective x
    rw [edge_iff,Equiv.symm_apply_apply] at e
    rcases e with rfl|rfl
    · exact a i
    · rw [endpoint_flip u s.val hn hu (even_edges _ _ ho hu),
        endpoint_flip u t.val hn hv (even_edges _ _ ho hv),a]
  · exact iff_of_false (fun f => e ((even_edges _ _ ho hu x).2 (.inl f)))
      (fun f => e ((even_edges _ _ ho hv x).2 (.inl f)))

public theorem labelled_bound (hm : 0 < m) (hn : 0 < n)
    (ho : odd = decide (n%2 = 0)) (hb : ban = true → 2 ≤ n)
    {S : ℕ} (hs : StampUpperBound m S) :
    UpperBound m (n+1) (Nat.card (CleanCodes m odd ban (m*(n+1))) * S) := by
  let code (s : Fold m n) : CleanCodes m odd ban (m*(n+1)) :=
    ⟨raw s.val,legal _ s.property hm hn ho hb,clean _⟩
  let f (s : Fold m n) := (code s,stamp s)
  have inj : Function.Injective f := by
    intro s t h
    have e : raw s.val = raw t.val := congrArg (fun z => z.1.val) h
    exact recoverFrom (congrArg Raw.F e) (congrArg Raw.P e) (congrArg Prod.snd h)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

public theorem oriented_bound (hm : 0 < m) (hn : 0 < n)
    (ho : n%2 ≠ 0) (hb : ban = true → 2 ≤ n)
    {S : ℕ} (hs : StampUpperBound m S) :
    count m (n+1) * (2*m).choose m ≤
      Nat.card (CleanCodes m false ban (m*(n+1))) * (2^m * S) := by
  let code (s : Fold m n) : CleanCodes m false ban (m*(n+1)) :=
    ⟨raw s.val,legal _ s.property hm hn (by simp [ho]) hb,clean _⟩
  have h := orientation_bound code stamp bits (fun _ _ hp he ht =>
    recoverFrom (from_bits hn ho hp he) hp ht)
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))

end LeapsInBounds.Proofs.MapFoldingCatalan
