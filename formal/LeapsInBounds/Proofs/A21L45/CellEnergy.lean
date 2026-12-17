import LeapsInBounds.Proofs.A21L45.Lift

namespace A21L45.Energy
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Sum an arbitrary integer signal in one cell of the column partition. -/
def part (c : Cells) (g : J → ℤ) (v : Cell) : ℤ := ∑ z, hit (c z) v * g z

theorem partAdd (c : Cells) (f g : J → ℤ) (v : Cell) :
    part c (fun z => f z + g z) v = part c f v + part c g v := by
  simp only [part,mul_add,sum_add_distrib]

theorem partScale (c : Cells) (a : ℤ) (f : J → ℤ) (v : Cell) :
    part c (fun z => a * f z) v = a * part c f v := by
  unfold part; rw [mul_sum]; apply sum_congr rfl; intro z _; ring

/-- The integer tangent bound holds for any slope parameter, including negative ones. -/
theorem tangent (a x : ℤ) : (2*a+1)*x - a*(a+1) ≤ x^2 := by
  have p : 0 ≤ (x-a)*(x-a-1) := by
    rcases (show x ≤ a ∨ a+1 ≤ x by omega) with l|l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

def score (m q a : ℤ) : ℤ := (2*a+1)*q - a*(a+1)*m

theorem localBound (c : Cells) (g : J → ℤ) (v : Cell) (a : ℤ) :
    score (freq c v) (part c g v) a ≤ part c (fun z => (g z)^2) v := by
  unfold score freq part
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum; intro z _
  unfold hit; split
  · simpa using tangent a (g z)
  · simp

/-- `bound` consumes a multiplicity, a signed row total and a tangent per cell. -/
def bound : List ℤ → List ℤ → List ℤ → ℤ
  | m::ms, q::qs, a::asc => score m q a + bound ms qs asc
  | _, _, _ => 0

theorem bound_le (c : Cells) (g : J → ℤ) (vs : List Cell) (as : List ℤ) :
    bound (vs.map (freq c)) (vs.map (part c g)) as ≤
      (vs.map (part c (fun z => (g z)^2))).sum := by
  induction vs generalizing as with
  | nil => simp [bound]
  | cons v vs ih =>
    cases as with
    | nil =>
      have u : 0 ≤ part c (fun z => (g z)^2) v := by
        apply sum_nonneg; intro z _; unfold hit; split <;> simp [sq_nonneg]
      simp only [List.map_cons,List.sum_cons,bound]
      have w := ih []; cases vs <;> simp only [List.map_cons,List.map_nil,bound] at w ⊢ <;> omega
    | cons a xs =>
      simp only [List.map_cons,List.sum_cons,bound]
      exact add_le_add (localBound c g v a) (ih xs)

theorem collect (c : Cells) (g : J → ℤ) (vs : List Cell) :
    (vs.map (part c g)).sum = ∑ z, ((vs.map (hit (c z))).sum * g z) := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih,add_mul,sum_add_distrib,part]

theorem hit_le (v : Cell) (vs : List Cell) (h : vs.Nodup) :
    (vs.map (hit v)).sum = if v ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
    obtain ⟨hw,ht⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,ih ht,List.mem_cons,hit]
    by_cases e : v = w
    · subst v; simp [hw]
    · simp [e]

theorem globalBound (c : Cells) (g : J → ℤ) (vs : List Cell) (as : List ℤ) (h : vs.Nodup) :
    bound (vs.map (freq c)) (vs.map (part c g)) as ≤ ∑ z, (g z)^2 := by
  apply le_trans (bound_le c g vs as)
  rw [collect]; apply sum_le_sum; intro z _; rw [hit_le _ _ h]
  split <;> simp [sq_nonneg]

/-- The argument needs no assumption that the listed cells cover all coordinates. -/
theorem exclude {c : Cells} {g : J → ℤ} {vs : List Cell} {ms qs : List ℤ} {n : ℤ}
    (as : List ℤ) (hn : vs.Nodup) (hm : vs.map (freq c) = ms)
    (hq : vs.map (part c g) = qs) (he : ∑ z, (g z)^2 = n)
    (hc : n < bound ms qs as) : False := by
  have h := globalBound c g vs as hn
  rw [hm,hq,he] at h
  exact (not_lt.mpr h) hc
end A21L45.Energy