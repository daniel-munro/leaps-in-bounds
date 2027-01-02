module

public import LeapsInBounds.Proofs.BookRamsey418.Local

@[expose] public section

/-!
# Linear inequalities for exterior neighbourhoods
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


def exterior (A : V → V → ℤ) (o : V) := univ \ insert o (redNeighbors A o)
def mask (A : V → V → ℤ) (f : I → V) (w : V) (i : I) : Bool := decide (A (f i) w = 1)

def redRule (G : Pattern) (z : Option I) (i j : I) : Bool :=
  if i = j then decide (z ≠ some i) else G i j
def entry (red : Bool) (t : I → Bool) (i j : I) : Bool :=
  if red then t i && t j else (!t i) && (!t j)
def rhs (G : Pattern) (z : Option I) (i j : I) : ℤ :=
  if i = j then (if z = some i then 11 + q G i else 15 - q G i - need G i)
  else (if G i j then 2 else 3 + q G i + q G j) - apart G i j

variable {o : V} {f : I → V} {G : Pattern}
    (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o) (L : Label A o f G)

include h

theorem out_iff (w : V) : w ∈ exterior A o ↔ o ≠ w ∧ A o w = 0 := by
  have := h.binary o w
  simp only [exterior,mem_sdiff,mem_insert,mem_redNeighbors,mem_univ,true_and]
  grind

theorem no_self : o ∉ redNeighbors A o := by simp [h.loopless]

theorem mask_val (f : I → V) (w : V) (i : I) :
    ((mask A f w i).toNat : ℤ) = A (f i) w := by
  rcases h.binary (f i) w with e|e <;> simp [mask,e]

theorem blue_common {i j : V} (ne : i ≠ j) (e : A i j = 0) :
    common A i j ≤ deg A i + deg A j - 24 := by
  have b := h.blue_cap i j ne e
  rw [blue_common_on_pair h i j ne,e] at b
  norm_num at b; omega

include hk

theorem out_card : (exterior A o).card = 26 := by
  rw [exterior,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_insert_of_notMem (no_self h)]
  have z := card_redNeighbors h o; omega

include L

theorem out_sum (g : V → ℤ) :
    (∑ w ∈ exterior A o, g w) + (g o + ∑ i, g (f i)) = ∑ w, g w := by
  rw [← label_sum h hk L,← sum_insert (no_self h)]
  exact sum_sdiff (subset_univ _)

theorem mask_size {w : V} (hw : w ∈ exterior A o) :
    total (fun i => (mask A f w i).toNat) ≤ 8 := by
  obtain ⟨ne,e⟩ := (out_iff h w).mp hw
  have z := blue_common h ne e
  have d := bounded h w
  rw [BookRamseyRow4.common_eq_cX h, BookRamseyRow4.cX, at_label h hk L (A w)] at z
  have eq : (∑ i, A w (f i)) = ((total (fun i => (mask A f w i).toNat) : ℕ) : ℤ) := by
    rw [total_eq,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [h.symm,mask_val h]
  rw [eq] at z
  omega

theorem single_sum (i : I) :
    ∑ w ∈ exterior A o, A (f i) w = 15 - q G i - gap A (f i) := by
  have t := out_sum h hk L (A (f i))
  have r : (∑ j, A (f i) (f j)) = q G i := by
    rw [q,total_eq]; exact sum_congr rfl fun j _ => L.edge _ _
  rw [h.symm (f i) o,L.root,r] at t
  unfold gap deg; omega

theorem pair_sum (i j : I) :
    ∑ w ∈ exterior A o, A (f i) w * A (f j) w =
      common A (f i) (f j) - 1 - apart G i j := by
  have t := out_sum h hk L (fun w => A (f i) w * A (f j) w)
  have r : (∑ k, A (f i) (f k) * A (f j) (f k)) = apart G i j := by
    rw [apart,total_eq]; exact sum_congr rfl fun k _ => by rw [L.edge,L.edge]
  rw [h.symm (f i) o,h.symm (f j) o,L.root,L.root,r] at t
  rw [BookRamseyRow4.common_eq_cX h,BookRamseyRow4.cX]; linarith

omit h hk L in
theorem eval_entry (b : Bool) (t : I → Bool) (i j : I) :
    ((entry b t i j).toNat : ℤ) =
      if b then (t i).toNat * ((t j).toNat : ℤ)
      else (1-((t i).toNat : ℤ))*(1-((t j).toNat : ℤ)) := by
  unfold entry
  cases b <;> cases t i <;> cases t j <;> rfl

include cl

theorem limit {z : Option I} (zero : ∀ i, z = some i → gap A (f i) = 0) (i j : I) :
    ∑ w ∈ exterior A o, ((entry (redRule G z i j) (mask A f w) i j).toNat : ℤ)
      ≤ rhs G z i j := by
  by_cases eq : i = j
  · subst j
    by_cases p : z = some i
    · have e (w : V) : ((entry (redRule G z i i) (mask A f w) i i).toNat : ℤ) =
          1 - A (f i) w := by
        rw [← mask_val h f w i]
        simp [redRule,p,entry]; cases mask A f w i <;> rfl
      rw [sum_congr rfl (fun w _ => e w),sum_sub_distrib,sum_const,nsmul_eq_mul,
        out_card h hk,single_sum h hk L,zero i p]
      simp [rhs,p]
    · have e (w : V) : ((entry (redRule G z i i) (mask A f w) i i).toNat : ℤ) =
          A (f i) w := by
        rw [← mask_val h f w i]
        simp [redRule,p,entry]
      rw [sum_congr rfl (fun w _ => e w),single_sum h hk L]
      simp only [rhs,ite_true,ite_eq_right p]
      have u := need_le h hk cl L i; omega
  simp only [eval_entry,redRule,ite_eq_right eq,mask_val h,rhs]
  rcases h.binary (f i) (f j) with ep|ep
  · have b := blue_common h (L.one.ne eq) ep
    have ij : G i j = false := by
      rw [L.edge] at ep
      cases q' : G i j <;> simp [q'] at ep ⊢
    simp only [ij,Bool.false_eq_true,ite_false]
    have e (w : V) : (1-A (f i) w) * (1-A (f j) w) =
        1 - A (f i) w - A (f j) w + A (f i) w * A (f j) w := by ring
    rw [sum_congr rfl (fun w _ => e w),sum_add_distrib,sum_sub_distrib,
      sum_sub_distrib,sum_const,nsmul_eq_mul,out_card h hk,
      single_sum h hk L,single_sum h hk L,pair_sum h hk L]
    unfold gap; push_cast; linarith
  · have b := h.red_cap _ _ ep
    have ij : G i j = true := by
      rw [L.edge] at ep
      cases q' : G i j <;> simp [q'] at ep ⊢
    rw [ij]
    simp only [ite_true,pair_sum h hk L]
    omega

end LeapsInBounds.Proofs.BookRamsey418
