module

public import LeapsInBounds.Proofs.QaryCoveringGame
public import LeapsInBounds.Proofs.SymbolGeometry
import Mathlib.Tactic

/-!
Two consecutive prescribed symbol choices extend the partition game
of Haas, Halupczok and Schlage-Puchta. First rule out undersized classes,
then rule out disjoint minimum classes in different coordinates.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.PairColumns
open Finset LeapsInBounds.CoveringCode QaryCoveringGame QaryCoveringGreedy
set_option maxHeartbeats 2000000
variable {n M p G : ℕ}

def AvoidImpossible (w : Fin M → Fin n → Fin 4) :=
  ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → Fin 4),
    (∀ j, 0 + agr x (fun i => w j (e i)) n < 4) → False

theorem seed (w : Fin M → Fin n → Fin 4) (cover : AvoidImpossible w)
    {d s r : ℕ} (hd : d ≤ n)
    (test : verify G M 4 n r = true)
    (hmin : ∀ i a, r ≤ (cell w i a).card)
    (hit : inG G M d (M-s, s, 0, 0) = true)
    (e : Equiv.Perm (Fin n)) (x : Fin n → Fin 4)
    (U : Finset (Fin M)) (hu : U.card = s)
    (start : ∀ j, agr x (fun i => w j (e i)) d = if j ∈ U then 1 else 0) :
    False := by
  let v := fun (j : Fin M) (i : Fin n) => w j (e i)
  have levels : lev (fun j => 0 + agr x (v j) d) = (M-s,s,0,0) := by
    have H : ∀ j, 0 + agr x (v j) d = if j ∈ U then 1 else 0 := by
      intro j
      rw [Nat.zero_add]
      exact start j
    have z : (univ.filter fun j => 0 + agr x (v j) d = 0) = univ \ U := by
      ext j
      by_cases hj : j ∈ U <;> simp [H, hj]
    have one : (univ.filter fun j => 0 + agr x (v j) d = 1) = U := by
      ext j
      by_cases hj : j ∈ U <;> simp [H, hj]
    have other : ∀ a : ℕ, 1 < a → (univ.filter fun j => 0 + agr x (v j) d = a) = ∅ := by
      intro a ha
      apply filter_eq_empty_iff.mpr
      intro j _
      rw [H]
      split <;> omega
    unfold lev
    rw [z, one, other 2 (by omega), other 3 (by omega), card_sdiff_of_subset (subset_univ U)]
    simp [hu]
  have bound : ∀ j, 0 + agr x (v j) d < 4 := by
    intro j
    rw [Nat.zero_add, show agr x (v j) d = _ from start j]
    split <;> decide
  obtain ⟨y, hy⟩ := game_sound test v (fun _ => 0) (fun i a => hmin (e i) a)
    (n-d) d (by omega) x bound (by rw [levels]; exact hit)
  exact cover e y hy

theorem minimum (w : Fin M → Fin n → Fin 4) (cover : AvoidImpossible w)
    (hn : 0 < n) (test : verify G M 4 n 0 = true)
    (ready : ∀ s < p, inG G M 1 (M-s, s, 0, 0) = true) :
    ∀ i a, p ≤ (cell w i a).card := by
  intro i a
  by_contra! h
  let z : Fin n := ⟨0, hn⟩
  let e := Equiv.swap z i
  let x : Fin n → Fin 4 := fun _ => a
  refine seed w cover hn test (fun _ _ => Nat.zero_le _) (ready _ h)
    e (Function.update x z a) (cell w i a) rfl ?_
  intro j
  have hstep := agr_succ hn x (fun l => w j (e l)) a
  have he : e ⟨0,hn⟩ = i := Equiv.swap_apply_left z i
  rw [agr_zero, he, zero_add] at hstep
  rw [hstep]
  simp [cell, eq_comm]

theorem crossing (w : Fin M → Fin n → Fin 4) (cover : AvoidImpossible w)
    (hn : 2 ≤ n) (test : verify G M 4 n p = true)
    (hmin : ∀ i a, p ≤ (cell w i a).card)
    (ready : inG G M 2 (M-2*p,2*p,0,0) = true) :
    ∀ i j, i ≠ j → ∀ a ∈ small w p i, ∀ b ∈ small w p j,
      ∃ r, w r i = a ∧ w r j = b := by
  intro i j hij a ha b hb
  by_contra no
  have dis : Disjoint (cell w i a) (cell w j b) := by
    exact disjoint_left.mpr fun r hi hj => no ⟨r, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  have H : (cell w i a ∪ cell w j b).card = 2*p := by
    rw [card_union_of_disjoint dis, (mem_filter.mp ha).2, (mem_filter.mp hb).2, two_mul]
  have h0 : 0 < n := by omega
  have h1 : 1 < n := hn
  let z : Fin n := ⟨0,h0⟩
  let u : Fin n := ⟨1,h1⟩
  have hzu : z ≠ u := by intro h; have := congrArg Fin.val h; contradiction
  let f := Equiv.swap z i
  let e := (Equiv.swap u (f.symm j)).trans f
  have hz : f z = i := Equiv.swap_apply_left z i
  have he0 : e z = i := by
    have hz' : z ≠ f.symm j := by
      intro h
      exact hij (hz.symm.trans ((congrArg f h).trans (f.apply_symm_apply j)))
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hzu hz', hz]
  have he1 : e u = j := by simp [e]
  let base : Fin n → Fin 4 := fun _ => a
  let x := Function.update base z a
  refine seed w cover hn test hmin ready e (Function.update x u b) _ H ?_
  intro r
  have one : agr x (fun l => w r (e l)) 1 = if a = w r i then 1 else 0 := by
    have h := agr_succ h0 base (fun l => w r (e l)) a
    simp only [agr_zero, show e ⟨0,h0⟩ = i from he0, zero_add] at h
    exact h
  have two := agr_succ h1 x (fun l => w r (e l)) b
  rw [one, show e ⟨1,h1⟩ = j from he1] at two
  rw [two]
  by_cases A : w r i = a
  · have B : w r j ≠ b := fun B => no ⟨r,A,B⟩
    simp [cell, A, B, Ne.symm B]
  · by_cases B : w r j = b
    · simp [cell, A, Ne.symm A, B]
    · simp [cell, A, Ne.symm A, B, Ne.symm B]

theorem lower {R G₀ G₁ : ℕ} (hR : R + 4 = n) (hp : 2 ≤ p)
    (hm : M+p ≤ 4*(p+1)) (hn : 4*p < n*(p-1))
    (check₀ : verify G₀ M 4 n 0 = true) (check₁ : verify G₁ M 4 n p = true)
    (h₀ : ∀ s < p, inG G₀ M 1 (M-s,s,0,0) = true)
    (h₁ : inG G₁ M 2 (M-2*p,2*p,0,0) = true) :
    LowerBound 4 n R (M+1) := by
  classical
  intro C hC
  by_contra! hlt
  obtain ⟨c₀, hc₀, -⟩ := hC (fun _ => 0)
  let w := fun j : Fin M => C.toList.getD j.val c₀
  have rep : ∀ c ∈ C, ∃ r, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    have hlen : C.toList.length ≤ M := by rw [length_toList]; omega
    exact ⟨⟨i,by omega⟩,by simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, hci]⟩
  have cover : AvoidImpossible w := by
    intro e x hx
    obtain ⟨c,hc,hd⟩ := hC (fun i => x (e.symm i))
    obtain ⟨j,rfl⟩ := rep c hc
    have hj := hx j
    have hagr : agr x (fun i => w j (e i)) n =
        (univ.filter fun i : Fin n => x (e.symm i) = w j i).card := by
      unfold agr
      apply Finset.card_equiv e
      intro i
      simp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => x (e.symm i) = w j i)
    rw [card_univ,Fintype.card_fin] at hsum
    change (univ.filter fun i : Fin n => ¬ x (e.symm i) = w j i).card ≤ R at hd
    omega
  have hmin := minimum w cover (by omega) check₀ h₀
  have cross := crossing w cover (by omega) check₁ hmin h₁
  exact (Nat.not_le_of_gt hn) (limited w ⟨0,by omega⟩ hp hm hmin cross)
end LeapsInBounds.Proofs.PairColumns
