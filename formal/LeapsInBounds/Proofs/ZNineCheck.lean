import LeapsInBounds.Proofs.ZNineRows

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000


def mix (a x b y : Row) : Bool :=
  away x y && (stamp a x &&& stamp b y == 0)

def unitRow : Row := (0,1,2,3,4)
def candidates (a : Row) := choices.filter (mix unitRow unitRow a)

def attempt (a b c : Row) : Bool :=
  (candidates a).all fun x =>
    ((candidates b).filter (mix a x b)).all fun y =>
      ((candidates c).filter (fun z => mix a x c z && mix b y c z)).all fun z =>
        blocked (grid a b c) (grid x y z)

def test (a : Row) : Bool :=
  ((optionsAt 2).filter (away a)).all fun b =>
    ((optionsAt 3).filter (fun c => away a c && away b c)).all fun c => attempt a b c

variable {A B : Square}

theorem mixed (h : Reduced A B) {i j : G} (ne : i ≠ j) :
    mix (rowOf A i) (rowOf B i) (rowOf A j) (rowOf B j) := by
  rw [mix,reduced_away h.second ne,apart h ne]
  simp

theorem unit_first (h : Latin A) : rowOf A 0 = unitRow := by simp [rowOf,h.hor,unitRow]

theorem from_candidates (h : Reduced A B) {j : G} (ne : j ≠ 0) :
    rowOf B j ∈ candidates (rowOf A j) := by
  have m := mixed h (Ne.symm ne)
  rw [unit_first h.first,unit_first h.second] at m
  exact List.mem_filter.mpr ⟨chosen h.second j ne,m⟩

theorem paired (h : Reduced A B) (a : (optionsAt 1).all test) : blocked A B := by
  have f (i : G) (v : i ≠ 0) : rowOf A i ∈ optionsAt i.castSucc := by
    have q := reduced_row h.first i v
    rw [h.vert] at q
    exact q
  have m := List.all_eq_true.mp a _ (f 1 (by decide))
  have n := List.all_eq_true.mp m _ (List.mem_filter.mpr
    ⟨f 2 (by decide),reduced_away h.first (by decide : (1:G) ≠ 2)⟩)
  have p := List.all_eq_true.mp n _ (List.mem_filter.mpr
    ⟨f 3 (by decide),by simp only [reduced_away h.first (by decide : (1:G) ≠ 3),
      reduced_away h.first (by decide : (2:G) ≠ 3),Bool.and_self]⟩)
  have q := List.all_eq_true.mp p _ (from_candidates h (by decide : (1:G) ≠ 0))
  have r := List.all_eq_true.mp q _ (List.mem_filter.mpr
    ⟨from_candidates h (by decide : (2:G) ≠ 0),mixed h (by decide : (1:G) ≠ 2)⟩)
  have s := List.all_eq_true.mp r _ (List.mem_filter.mpr
    ⟨from_candidates h (by decide : (3:G) ≠ 0),by simp only [mixed h (by decide : (1:G) ≠ 3),
      mixed h (by decide : (2:G) ≠ 3),Bool.and_self]⟩)
  rw [restore h.first,restore h.second] at s
  exact s

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
