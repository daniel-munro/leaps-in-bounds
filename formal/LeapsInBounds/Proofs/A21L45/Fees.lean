import LeapsInBounds.Proofs.A21L45.Columns
namespace A21L45
open Finset
set_option maxHeartbeats 3000000

/-- The remaining local arm tests. Degree is always in the distance-16 graph. -/
structure Arms (x : Code) : Prop where
  three : ∀ i j, D x i j = 16 → deg x 16 i = 3 → deg x 14 i = 3 →
    deg x 16 j ≤ 2 ∧ (deg x 16 j = 2 → deg x 14 j ≤ 4)
  two : ∀ i j, D x i j = 16 → deg x 16 i = 3 → deg x 14 i = 2 →
    deg x 16 j = 2 → deg x 14 j ≤ 5
  unique : ∀ i j k, D x i j = 16 → D x i k = 16 → deg x 16 i = 3 →
    deg x 14 i = 2 → deg x 16 j = 3 → deg x 16 k = 3 → j = k

structure Caps (x : Code) : Prop where
  four : ∀ i, deg x 16 i ≤ 4
  low : ∀ i, deg x 16 i ≤ 2 → deg x 14 i ≤ 16 - 5*deg x 16 i - (if deg x 16 i = 1 then 1 else 0)
  three : ∀ i, deg x 16 i = 3 → deg x 14 i ≤ 3
  star : ∀ i, deg x 16 i = 4 → deg x 14 i = 0
  leaf : ∀ i j, D x i j = 16 → deg x 16 i = 4 → deg x 16 j = 1

/-- Far pair charges use both endpoints, never the number of distinct edges. -/
structure Far (x : Code) : Prop where
  eighteen : ∀ i j, D x i j = 18 → 4 ≤ deg x 12 i + deg x 12 j ∧ deg x 14 i + deg x 14 j ≤ 10
  twenty : ∀ i j, D x i j = 20 → deg x 14 i + deg x 14 j = 0 ∧
    ∀ t, Profile.FarCost (A x) t → t ≤ deg x 12 i + deg x 12 j

variable {x : Code}

def far (x : Code) (i : R) := deg x 18 i + deg x 20 i
def active (x : Code) (i : R) := 1 - far x i
def big (x : Code) (i : R) : ℤ := if deg x 16 i = 3 ∧ deg x 14 i = 3 then 1 else 0
def triples (x : Code) := univ.filter fun i => deg x 16 i = 3

theorem isolated (g : Good x) (i : R) : far x i ≤ 1 ∧ (0 < deg x 16 i → far x i = 0) := by
  let Y := univ.filter fun j => D x i j = 18 ∨ D x i j = 20
  have hf : far x i = (Y.card : ℤ) := by
    unfold far deg Y; rw [← sum_add_distrib,← sum_boole]
    apply sum_congr rfl; intro j _; unfold E; split_ifs <;> omega
  have u : Y.card ≤ 1 := by
    apply card_le_one.mpr; intro a ha b hb
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
    by_contra ne; have := (g a b ne).1; have := perimeter x i a b; omega
  refine ⟨by omega, ?_⟩
  rw [deg_count]; intro h
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast h : 0 < (univ.filter fun j => D x i j = 16).card)
  have ha' := (mem_filter.mp ha).2
  have hn : Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro b hb
    have := (mem_filter.mp hb).2; have ne : a ≠ b := by rintro rfl; omega
    have := (g a b ne).1; have := perimeter x i a b; omega
  simp [hf,hn]

theorem sum_ends (x : Code) (k : ℤ) (u : R → ℤ) :
    ∑ i, ∑ j, E x k i j * (u i + u j) = 2 * ∑ i, deg x k i * u i := by
  have h : (∑ i, ∑ j, E x k i j * u j) = ∑ i, deg x k i * u i := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; unfold deg; rw [sum_mul]
    apply sum_congr rfl; intro j _; rw [Esymm]
  simp only [mul_add,sum_add_distrib,h,← sum_mul,deg,two_mul]

theorem far_bounds (farOK : Far x) (t : ℤ) (ht : Profile.FarCost (A x) t) :
    (∑ i, far x i * deg x 14 i) ≤ 5*N x 18 ∧
    4*N x 18 + t*N x 20 ≤ 2*(∑ i, far x i * deg x 12 i) := by
  have byEdge (k : ℤ) (u : R → ℤ) (a : ℤ) (h : ∀ i j, D x i j = k → u i + u j ≤ a) :
      2*(∑ i, deg x k i * u i) ≤ a * N x k := by
    rw [← sum_ends]; unfold N deg; simp only [mul_sum]
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    unfold E; split
    · rename_i e; simpa using h i j e
    · simp
  have b1 := byEdge 18 (deg x 14) 10 fun i j e => (farOK.eighteen i j e).2
  have b2 := byEdge 20 (deg x 14) 0 fun i j e => (farOK.twenty i j e).1.le
  have a1 := byEdge 18 (fun i => -deg x 12 i) (-4) fun i j e => by have := (farOK.eighteen i j e).1; omega
  have a2 := byEdge 20 (fun i => -deg x 12 i) (-t) fun i j e => by have := (farOK.twenty i j e).2 t ht; omega
  simp only [mul_neg,sum_neg_distrib,neg_mul] at a1 a2
  simp only [far,add_mul,sum_add_distrib]; constructor <;> omega

/-- Twice the charge on an oriented distance-16 edge. A four-star
    transfers its deficit to its leaves. -/
def fee (x : Code) (i j : R) : ℤ :=
  if deg x 16 i = 4 ∨ big x i = 1 then 2 else
  if deg x 16 i = 3 ∧ deg x 14 i = 2 ∧ deg x 16 j ≠ 3 then 1 else 0

def outgo (x : Code) (i : R) := ∑ j, E x 16 i j * fee x i j
def income (x : Code) (i : R) := ∑ j, E x 16 i j * fee x j i

theorem payIn (g : Good x) (cap : Caps x) (arm : Arms x) (i : R) :
    income x i ≤ (if deg x 16 i ≤ 2 then
      2*((16-5*deg x 16 i)*active x i - active x i * deg x 14 i) else 0) := by
  have di := deg_nn x 16 i
  have hi := isolated g i
  have hf := deg_nn x 18 i; have hg := deg_nn x 20 i
  have lo := cap.low i
  have bound (u : ℤ) (ht : ∀ j, D x i j = 16 → fee x j i ≤ u) : income x i ≤ u * deg x 16 i := by
    unfold income deg; rw [mul_sum]; apply sum_le_sum; intro j _; unfold E; split
    · rename_i e; simpa using ht j e
    · simp
  have simple := bound 2 (by intro j _; unfold fee; split_ifs <;> omega)
  by_cases hz : deg x 16 i = 0
  · have ha : active x i = 0 ∨ active x i = 1 := by unfold active; unfold far at *; omega
    rcases ha with h|h <;> simp [h,hz] <;> omega
  have one : active x i = 1 := by unfold active; rw [hi.2 (by omega)]; omega
  by_cases hh : deg x 16 i ≤ 2
  · rw [ite_eq_left hh,one]; simp only [mul_one,one_mul]
    by_cases u : deg x 16 i = 1 ∨ deg x 14 i ≤ 4
    · have := lo hh; split_ifs at * <;> omega
    have sm := bound (6-deg x 14 i) (by
      intro j e
      have je := (Dsymm x j i).trans e
      have a := cap.leaf j i je
      have b := arm.three j i je
      have c := arm.two j i je
      have := lo hh
      unfold fee big; split_ifs at * <;> omega)
    rw [show deg x 16 i = 2 by omega] at sm; omega
  rw [ite_eq_right hh]
  have z := bound 0 (by
    intro j e
    have je := (Dsymm x j i).trans e
    have a := cap.leaf j i je
    have b := cap.leaf i j e
    have c := arm.three j i je
    have := cap.four i
    unfold fee big; split_ifs at * <;> omega)
  omega

theorem payment (g : Good x) (cap : Caps x) (arm : Arms x) (i : R) :
    2*(active x i * deg x 14 i + big x i) + income x i ≤
      2*(16*active x i - 5*deg x 16 i) + outgo x i := by
  have ineq := payIn g cap arm i
  have lo := deg_nn x 16 i
  have nn : 0 ≤ outgo x i := by
    apply sum_nonneg; intro j _; unfold E fee; split_ifs <;> decide
  by_cases h : deg x 16 i ≤ 2
  · rw [ite_eq_left h] at ineq
    have hb : big x i = 0 := by unfold big; split <;> omega
    have eq : deg x 16 i * active x i = deg x 16 i := by
      by_cases z : deg x 16 i = 0
      · rw [z,zero_mul]
      · simp [active,(isolated g i).2 (by omega)]
    rw [sub_mul,mul_assoc,eq] at ineq; omega
  rw [ite_eq_right h] at ineq
  have ha : active x i = 1 := by simp [active,(isolated g i).2 (by omega)]
  rw [ha,one_mul]; have := cap.four i
  by_cases high : deg x 16 i = 4 ∨ big x i = 1
  · have eq : outgo x i = deg x 16 i * 2 := by
      unfold outgo deg; rw [sum_mul]; apply sum_congr rfl; intro j _; simp [fee,high]
    have := cap.star i; unfold big at *; split_ifs at * <;> omega
  have di : deg x 16 i = 3 := by omega
  have := cap.three i di
  by_cases mid : deg x 14 i = 2
  · let ex := univ.filter fun j => D x i j = 16 ∧ deg x 16 j = 3
    have hu : ex.card ≤ 1 := by
      apply card_le_one.mpr; intro a ha b hb
      obtain ⟨ea,da⟩ := (mem_filter.mp ha).2
      obtain ⟨eb,db⟩ := (mem_filter.mp hb).2
      exact arm.unique i a b ea eb di mid da db
    have hg : deg x 16 i ≤ outgo x i + (ex.card : ℤ) := by
      unfold deg outgo ex; rw [← sum_boole, ← sum_add_distrib]
      apply sum_le_sum; intro j _; unfold E fee; split_ifs <;> omega
    unfold big; split_ifs <;> omega
  unfold big at *; split_ifs at * <;> omega

theorem totalCharge (g : Good x) (cap : Caps x) (arm : Arms x) :
    (∑ i, active x i * deg x 14 i) + ∑ i, big x i ≤ 16*(46-N x 18-N x 20) - 5*N x 16 := by
  have bal : ∑ i, income x i = ∑ i, outgo x i := by
    unfold income outgo; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; rw [Esymm]
  have h := sum_le_sum (s := univ) (fun i _ => payment g cap arm i)
  have a : ∑ i, active x i = 46-N x 18-N x 20 := by
    simp [active,far,sum_sub_distrib,sum_add_distrib,N]; ring
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,a,bal] at h
  unfold N at *; omega
end A21L45
