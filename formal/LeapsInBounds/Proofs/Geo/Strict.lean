import LeapsInBounds.Proofs.Geo.Center

/-! The strict-demand classes need nine, four and four local tests. -/
namespace C1584.Geo
open Finset CenterRule
set_option maxHeartbeats 3000000

def strictCap (k : Fin 6) (z : Ctr) := 6 - Scan.wt (traceCode k z)
abbrev Strict (k : Fin 6) (z : Ctr) :=
  CenterRule k z (fun U => 7 * strictCap k z < LocalDemand.demand U)

theorem strict_to_other {k : Fin 6} (pass : ∀ z, Strict k z) : Other k := by
  intro x y X Y r p
  obtain ⟨c,e⟩ := relabel p
  have total : ∀ k : Fin 6, (∑ z, (strictCap k z + 1)) = 49 := by
    have all : (List.finRange 13).toFinset = (univ : Finset Ctr) := by ext; simp
    intro a
    rw [← all,List.sum_toFinset _ (List.nodup_finRange 13)]
    revert a
    decide +kernel
  rw [← total k]
  refine injectSum e.inj _ _ (fun z => ?_)
  obtain ⟨f,inj,away,lt⟩ := pass z _ _ _ _ _ _
    ⟨p.left,p.diff,p.inj,p.image.trans p.first.symm⟩
    ⟨p.right,p.diff.symm,p.inj,p.image.trans p.second.symm⟩ e
  have := lt.trans_le (pullback _ _ _ inj away)
  unfold demand
  omega

private theorem split (j : Ctr) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by revert j; decide

theorem second_of_nine (a : Strict 1 0) (b : Strict 1 2) (c : Strict 1 4)
    (d : Strict 1 6) (e : Strict 1 7) (f : Strict 1 9) (g : Strict 1 10)
    (h : Strict 1 11) (i : Strict 1 12) : Other 1 := by
  have t : CommonSym 1 id (atIdx [1,0,3,2,5,4,6,8,7,9,10,11,12]) := by decide +kernel
  apply strict_to_other
  intro z
  rcases split z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact transport t a
  · exact b
  · exact transport t b
  · exact c
  · exact transport t c
  · exact d
  · exact e
  · exact transport t e
  · exact f
  · exact g
  · exact h
  · exact i

theorem fourth_of_four (a : Strict 3 0) (b : Strict 3 6) (c : Strict 3 7)
    (d : Strict 3 9) : Other 3 := by
  have s : CommonSym 3 (atIdx [1,3,5,0,2,4,6]) (atIdx [4,5,0,1,2,3,6,10,7,11,8,12,9]) :=
    by decide +kernel
  have t : CommonSym 3 id (atIdx [1,0,3,2,5,4,6,7,8,9,10,11,12]) := by decide +kernel
  apply strict_to_other
  intro z
  rcases split z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact transport t a
  · exact transport s (transport s a)
  · exact transport s (transport s (transport t a))
  · exact transport s a
  · exact transport s (transport t a)
  · exact b
  · exact c
  · exact transport s (transport s c)
  · exact d
  · exact transport s c
  · exact transport s d
  · exact transport s (transport s d)

theorem sixth_of_four (a : Strict 5 0) (b : Strict 5 4) (c : Strict 5 5)
    (d : Strict 5 7) : Other 5 := by
  have s : CommonSym 5 (atIdx [0,4,3,6,5,1,2]) (atIdx [2,3,10,11,8,9,4,7,6,12,0,1,5]) :=
    by decide +kernel
  have t : CommonSym 5 id (atIdx [1,0,3,2,4,5,6,7,8,9,11,10,12]) := by decide +kernel
  apply strict_to_other
  intro z
  rcases split z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact transport t a
  · exact transport s a
  · exact transport s (transport t a)
  · exact b
  · exact c
  · exact transport s (transport s b)
  · exact d
  · exact transport s b
  · exact transport s c
  · exact transport s (transport s a)
  · exact transport s (transport s (transport t a))
  · exact transport s (transport s c)

end C1584.Geo
