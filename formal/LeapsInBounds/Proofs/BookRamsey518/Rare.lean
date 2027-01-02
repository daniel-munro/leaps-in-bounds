module

public import LeapsInBounds.Proofs.BookRamsey518.Three

@[expose] public section

/-!
# Deficient local vertices and their full neighbors
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def Rare (A : V → V → ℤ) (o : V) := (redNeighbors A o).filter fun i => b A o i ≠ 0
def bundle (A : V → V → ℤ) (o x : V) :=
  insert x ((redCommon A o x).filter fun z => b A o z = 0)
def pay (A : V → V → ℤ) (o x : V) := ∑ z ∈ bundle A o x, cost A o z
@[simp] theorem rare_iff {o i : V} : i ∈ Rare A o ↔ A o i = 1 ∧ b A o i ≠ 0 := by simp [Rare]
@[simp] theorem bundle_iff {o x z : V} : z ∈ bundle A o x ↔
    z = x ∨ (A o z = 1 ∧ A x z = 1) ∧ b A o z = 0 := by simp [bundle]
theorem bundle_sub {o x : V} (ox : A o x = 1) : bundle A o x ⊆ redNeighbors A o := by
  intro z hz
  rw [mem_redNeighbors]
  rcases bundle_iff.mp hz with e|⟨⟨e,_⟩,_⟩
  · rwa [e]
  · exact e

variable (h : Avoiding 4 17 A) {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o)
include h hk hm cl

theorem rare_range {x : V} (hx : x ∈ Rare A o) :
    2 ≤ b A o x ∧ b A o x ≤ 4 := by
  obtain ⟨ox,d⟩ := rare_iff.mp hx
  have u := not_three h hk hm cl ox
  obtain ⟨l,t⟩ := range_b h ox
  omega

theorem rare_cost {x : V} (hx : x ∈ Rare A o) :
    21 ≤ cost A o x ∧ (b A o x ≠ 3 → 26 ≤ cost A o x) ∧
      (b A o x = 4 → 32 ≤ cost A o x) := by
  obtain ⟨lo,hi⟩ := rare_range h hk hm cl hx
  have ox := (rare_iff.mp hx).1
  have p := nb_zero h ox (cl _ ox)
  have nn : 0 ≤ loss A o x := sub_nonneg.mpr (hm x)
  unfold cost fee
  interval_cases b A o x <;> simp [hk] at * <;> omega

omit cl in
theorem cost_pair {x y : V} (ox : A o x = 1) (oy : A o y = 1) (ne : x ≠ y) :
    cost A o x + cost A o y ≤ 72 := by
  have sub : ({x,y} : Finset V) ⊆ redNeighbors A o := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with e|e <;> rw [e,mem_redNeighbors] <;> assumption
  have u := sum_le_sum_of_subset_of_nonneg sub (f:=cost A o)
    (fun z hz _ => (prices h hm (mem_redNeighbors.mp hz)).1)
  simpa [ne] using u.trans (budget72 h hk)

omit cl in
theorem cost_three {x y z : V} (ox : A o x = 1) (oy : A o y = 1) (oz : A o z = 1)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    cost A o x + cost A o y + cost A o z ≤ 72 :=
  (three_le (redNeighbors A o) (cost A o) (fun _ hi => (prices h hm (mem_redNeighbors.mp hi)).1)
    (mem_redNeighbors.mpr ox) (mem_redNeighbors.mpr oy) (mem_redNeighbors.mpr oz)
    xy xz yz).trans (budget72 h hk)

theorem unique_full {x y z : V} (hx : x ∈ Rare A o) (hy : y ∈ Rare A o)
    (oz : A o z = 1) (bz : b A o z = 0) (xz : A x z = 1) (yz : A y z = 1) : x = y := by
  by_contra ne
  have ox := (rare_iff.mp hx).1
  have oy := (rare_iff.mp hy).1
  have t := cost_three h hk hm ox oy oz ne (red_ne h xz) (red_ne h yz)
  have a := nb_cap h oz (cl _ oz) (mem_redCommon.mpr ⟨ox,rev h xz⟩)
    (mem_redCommon.mpr ⟨oy,rev h yz⟩) ne
  have p : cost A o z = 10*loss A o z := by unfold cost fee; rw [bz]; ring
  have x1 := (rare_range h hk hm cl hx).1
  have y1 := (rare_range h hk hm cl hy).1
  have x2 := rare_cost h hk hm cl hx
  have y2 := rare_cost h hk hm cl hy
  by_cases v : b A o x = 3
  · omega
  · have := x2.2.1 v; omega

theorem bundle_disj {x y : V} (hx : x ∈ Rare A o) (hy : y ∈ Rare A o) (ne : x ≠ y) :
    Disjoint (bundle A o x) (bundle A o y) := by
  apply disjoint_left.mpr
  intro z zx zy
  rcases bundle_iff.mp zx with eq|⟨⟨oz,xz⟩,bz⟩
  · subst z
    rcases bundle_iff.mp zy with e|e
    · exact ne e
    · exact (rare_iff.mp hx).2 e.2
  rcases bundle_iff.mp zy with e|⟨⟨_,yz⟩,_⟩
  · subst z; exact (rare_iff.mp hy).2 bz
  exact ne (unique_full h hk hm cl hx hy oz bz xz yz)

theorem pair_pay {x y : V} (hx : x ∈ Rare A o) (hy : y ∈ Rare A o) (ne : x ≠ y) :
    pay A o x + pay A o y ≤ 72 := by
  have sub := union_subset (bundle_sub (rare_iff.mp hx).1) (bundle_sub (rare_iff.mp hy).1)
  unfold pay
  rw [← sum_union (bundle_disj h hk hm cl hx hy ne)]
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun z hz _ =>
    (prices h hm (mem_redNeighbors.mp hz)).1)) (budget72 h hk)

theorem pay_full {x : V} (hx : x ∈ Rare A o) (pos : b A o x ≤ 3)
    (full : ∀ j ∈ redCommon A o x, b A o j = 0) :
    41 ≤ pay A o x := by
  have ox := (rare_iff.mp hx).1
  have c := rare_cost h hk hm cl hx
  have n := (rare_range h hk hm cl hx).1
  have pt (j : V) (hj : j ∈ redCommon A o x) :
      10*(b A o x-1) ≤ cost A o j := by
    obtain ⟨oj,xj⟩ := mem_redCommon.mp hj
    have bj := full j hj
    have t := nb_one h oj (cl _ oj) (by omega) (mem_redCommon.mpr ⟨ox,rev h xj⟩)
    linarith [(prices h hm oj).2.1]
  have t := sum_le_sum (s:=redCommon A o x) fun j hj => pt j hj
  rw [sum_const,nsmul_eq_mul,b_card h ox] at t
  have eq : bundle A o x = insert x (redCommon A o x) := by
    unfold bundle
    rw [filter_true_of_mem full]
  unfold pay
  rw [eq,sum_insert (by simp [h.loopless])]
  interval_cases b A o x <;> linarith [c.1]

end LeapsInBounds.Proofs.BookRamsey518
