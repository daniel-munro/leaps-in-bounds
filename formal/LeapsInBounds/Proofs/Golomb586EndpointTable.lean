/- Independent finite endpoint classification for G(29) >= 586.
   Conditional on the 5938 endpoint budget and distinct distances.
   Candidate Lean source: requires local compilation. -/
module
public import LeapsInBounds.Proofs.GolombWindowFive
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

public section
namespace LeapsInBounds.Proofs.Golomb586EndpointTable
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure End6 where
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  y1 : ℕ
  y2 : ℕ
  y3 : ℕ
  deriving DecidableEq, Repr

def endpointDistances (q : End6) : List ℕ :=
  [q.x1, q.x2, q.x3, q.x1 + q.x2, q.x2 + q.x3,
   q.x1 + q.x2 + q.x3, q.y1, q.y2, q.y3, q.y1 + q.y2,
   q.y2 + q.y3, q.y1 + q.y2 + q.y3]

def endpointTable : List End6 :=
  [⟨1, 3, 6, 2, 5, 8⟩,
   ⟨1, 3, 6, 2, 5, 11⟩,
   ⟨1, 3, 6, 2, 5, 12⟩,
   ⟨1, 3, 8, 2, 5, 9⟩,
   ⟨1, 3, 8, 2, 5, 10⟩,
   ⟨1, 3, 12, 2, 5, 6⟩,
   ⟨1, 6, 4, 2, 3, 9⟩,
   ⟨2, 3, 9, 1, 6, 4⟩,
   ⟨2, 5, 6, 1, 3, 12⟩,
   ⟨2, 5, 8, 1, 3, 6⟩,
   ⟨2, 5, 9, 1, 3, 8⟩,
   ⟨2, 5, 10, 1, 3, 8⟩,
   ⟨2, 5, 11, 1, 3, 6⟩,
   ⟨2, 5, 12, 1, 3, 6⟩]

def choices (w budget : ℕ) : List ℕ :=
  (List.range 81).filter (fun n => decide (0 < n ∧ w * n ≤ budget))

theorem mem_choices {w budget n : ℕ} (hp : 0 < n) (hu : n < 81)
    (hb : w * n ≤ budget) : n ∈ choices w budget := by
  simp [choices, List.mem_filter, List.mem_range, hp, hu, hb]

def validFor (a d : ℕ) : List End6 :=
  let r := 5938 - 695 * (a + d)
  ((choices 312 (r - 460)).flatMap fun b =>
    (choices 312 (r - 312 * b - 148)).flatMap fun e =>
    if [a, b, a+b, d, e, d+e].Nodup then
      (choices 74 (r - 312 * b - 312 * e - 74)).flatMap fun c =>
      (choices 74 (r - 312 * b - 312 * e - 74 * c)).map fun f =>
        (⟨a, b, c, d, e, f⟩ : End6)
    else []).filter
        (fun q => decide (endpointDistances q).Nodup)

-- Each feasible outer-coordinate slice is checked in a separate theorem.
-- Early rejection of repeated two-gap distances keeps kernel reduction small.
theorem slice_1_2 : validFor 1 2 = endpointTable.filter
    (fun q => decide (q.x1 = 1 ∧ q.y1 = 2)) := by decide

theorem slice_1_3 : validFor 1 3 = endpointTable.filter
    (fun q => decide (q.x1 = 1 ∧ q.y1 = 3)) := by decide

theorem slice_1_4 : validFor 1 4 = endpointTable.filter
    (fun q => decide (q.x1 = 1 ∧ q.y1 = 4)) := by decide

theorem slice_1_5 : validFor 1 5 = endpointTable.filter
    (fun q => decide (q.x1 = 1 ∧ q.y1 = 5)) := by decide

theorem slice_1_6 : validFor 1 6 = endpointTable.filter
    (fun q => decide (q.x1 = 1 ∧ q.y1 = 6)) := by decide

theorem slice_2_1 : validFor 2 1 = endpointTable.filter
    (fun q => decide (q.x1 = 2 ∧ q.y1 = 1)) := by decide

theorem slice_2_3 : validFor 2 3 = endpointTable.filter
    (fun q => decide (q.x1 = 2 ∧ q.y1 = 3)) := by decide

theorem slice_2_4 : validFor 2 4 = endpointTable.filter
    (fun q => decide (q.x1 = 2 ∧ q.y1 = 4)) := by decide

theorem slice_2_5 : validFor 2 5 = endpointTable.filter
    (fun q => decide (q.x1 = 2 ∧ q.y1 = 5)) := by decide

theorem slice_3_1 : validFor 3 1 = endpointTable.filter
    (fun q => decide (q.x1 = 3 ∧ q.y1 = 1)) := by decide

theorem slice_3_2 : validFor 3 2 = endpointTable.filter
    (fun q => decide (q.x1 = 3 ∧ q.y1 = 2)) := by decide

theorem slice_3_4 : validFor 3 4 = endpointTable.filter
    (fun q => decide (q.x1 = 3 ∧ q.y1 = 4)) := by decide

theorem slice_4_1 : validFor 4 1 = endpointTable.filter
    (fun q => decide (q.x1 = 4 ∧ q.y1 = 1)) := by decide

theorem slice_4_2 : validFor 4 2 = endpointTable.filter
    (fun q => decide (q.x1 = 4 ∧ q.y1 = 2)) := by decide

theorem slice_4_3 : validFor 4 3 = endpointTable.filter
    (fun q => decide (q.x1 = 4 ∧ q.y1 = 3)) := by decide

theorem slice_5_1 : validFor 5 1 = endpointTable.filter
    (fun q => decide (q.x1 = 5 ∧ q.y1 = 1)) := by decide

theorem slice_5_2 : validFor 5 2 = endpointTable.filter
    (fun q => decide (q.x1 = 5 ∧ q.y1 = 2)) := by decide

theorem slice_6_1 : validFor 6 1 = endpointTable.filter
    (fun q => decide (q.x1 = 6 ∧ q.y1 = 1)) := by decide

theorem validFor_table (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hne : a ≠ d) (hb : 695 * (a + d) + 772 ≤ 5938) :
    validFor a d = endpointTable.filter
      (fun q => decide (q.x1 = a ∧ q.y1 = d)) := by
  have ha6 : a ≤ 6 := by omega
  have hd6 : d ≤ 6 := by omega
  interval_cases a <;> interval_cases d <;>
    first | omega | exact slice_1_2 | exact slice_1_3 | exact slice_1_4 | exact slice_1_5 | exact slice_1_6 | exact slice_2_1 | exact slice_2_3 | exact slice_2_4 | exact slice_2_5 | exact slice_3_1 | exact slice_3_2 | exact slice_3_4 | exact slice_4_1 | exact slice_4_2 | exact slice_4_3 | exact slice_5_1 | exact slice_5_2 | exact slice_6_1

theorem endpoint_reduction (a b c d e f : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hbudget : 695 * (a + d) + 312 * (b + e) + 74 * (c + f) ≤ 5938)
    (hn : (endpointDistances ⟨a,b,c,d,e,f⟩).Nodup) :
    (⟨a,b,c,d,e,f⟩ : End6) ∈ endpointTable := by
  have hpre : [a, b, a+b, d, e, d+e].Nodup := by
    simp only [endpointDistances, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ⊢
    tauto
  have hne : a ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hpre
    tauto
  let r := 5938 - 695 * (a+d)
  have hbmem : b ∈ choices 312 (r - 460) := by
    apply mem_choices hb (by omega)
    dsimp [r]
    omega
  have hemem : e ∈ choices 312 (r - 312*b - 148) := by
    apply mem_choices he (by omega)
    dsimp [r]
    omega
  have hcmem : c ∈ choices 74 (r - 312*b - 312*e - 74) := by
    apply mem_choices hc (by omega)
    dsimp [r]
    omega
  have hfmem : f ∈ choices 74 (r - 312*b - 312*e - 74*c) := by
    apply mem_choices hf (by omega)
    dsimp [r]
    omega
  have hm : (⟨a,b,c,d,e,f⟩ : End6) ∈ validFor a d := by
    unfold validFor
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨b, hbmem, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨e, hemem, ?_⟩
      rw [if_pos hpre]
      apply List.mem_flatMap.mpr
      refine ⟨c, hcmem, ?_⟩
      exact List.mem_map.mpr ⟨f, hfmem, rfl⟩
    · simpa using hn
  rw [validFor_table a d ha hd hne (by omega)] at hm
  exact (List.mem_filter.mp hm).1

end LeapsInBounds.Proofs.Golomb586EndpointTable

#print axioms LeapsInBounds.Proofs.Golomb586EndpointTable.endpoint_reduction
