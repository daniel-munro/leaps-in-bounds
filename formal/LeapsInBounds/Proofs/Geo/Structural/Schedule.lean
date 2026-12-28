import LeapsInBounds.Proofs.Geo.Structural.Check

namespace C1584.Geo.Structural
abbrev Jobs := List (List Nat × List Nat)
def decks (ps : Jobs) := ps.flatMap fun p =>
  (grids p.1 []).map fun l => (l,p.2)

def Done (zs : List Nat) (ts : Table) (ps : Jobs) :=
  ∃ prog, checkList zs ts prog (decks ps) = true

theorem Done.join {zs : List Nat} {ts : Table} {p q : Jobs}
    (h : Done zs ts p) (g : Done zs ts q) : Done zs ts (p ++ q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a ++ b,?_⟩
  rw [decks,List.flatMap_append]
  change checkList zs ts (a ++ b) (decks p ++ decks q) = true
  generalize decks p = xs at *
  induction a generalizing xs with
  | nil => cases xs <;> simp_all [checkList]
  | cons x a ih =>
    cases xs with
    | nil => simp [checkList] at ha
    | cons y ys =>
      rw [checkList,Bool.and_eq_true] at ha
      rw [List.cons_append,List.cons_append,checkList,ha.1,ih ys ha.2,Bool.and_self]
end C1584.Geo.Structural
