module
public import LeapsInBounds.Proofs.C1584.Select
public import LeapsInBounds.Proofs.C1584.Realize
public import LeapsInBounds.Proofs.C1584.CutBatch0
public import LeapsInBounds.Proofs.C1584.CutBatch1
public import LeapsInBounds.Proofs.C1584.CutBatch2
public import LeapsInBounds.Proofs.C1584.CutBatch3
public import LeapsInBounds.Proofs.C1584.CutBatch4
public import LeapsInBounds.Proofs.C1584.CutBatch5

/-! Class five in the supplement has no extension even to one point link.
Indices in Lean start at zero. -/
@[expose] public section
namespace C1584.Scan
open Finset Matrix Packed LeapsInBounds.CoveringDesign
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

theorem excluded : ∀ p ∈ plans, blocked p = true := by
  apply List.all_eq_true.mp
  change (Cut.group0 ++ Cut.group1 ++ Cut.group2 ++ Cut.group3 ++ Cut.group4 ++ Cut.group5).all blocked = true
  simp only [List.all_append,Cut.checked0,Cut.checked1,Cut.checked2,Cut.checked3,Cut.checked4,Cut.checked5,Bool.and_self]

theorem noFifth {x y X r} (h : Side x y X r)
    (table : (field x y).val.map (column r) = ↑(cols 4)) : False := by
  obtain ⟨s,p,g,hp,eq⟩ := normalized h table
  exact Bool.noConfusion ((excluded p hp).symm.trans (realize g eq))

theorem impossible {x y X Y r} (p : PairCase 4 x y X Y r) : False :=
  noFifth ⟨p.left,p.diff,p.inj,p.image.trans p.first.symm⟩ p.table

theorem classFive : ClassGap 4 := fun _ _ _ _ _ p => False.elim (impossible p)

theorem lower_of_five (gap : ∀ k : Fin 6, k ≠ 4 → ClassGap k) : LowerBound 15 8 4 30 := by
  apply lower30_of_six
  intro k
  by_cases b : k = 4
  · exact b.symm ▸ classFive
  · exact gap k b

theorem lower_of_checks (pass : ∀ k : Fin 6, k ≠ 4 → Matrix.check k) :
    LowerBound 15 8 4 30 := by
  intro B h
  by_contra! small
  have size : B.card = 29 := by have := lower29 B h; omega
  obtain ⟨k,x,y,X,Y,r,p,le,_⟩ := remaining h size
  have ne : k ≠ 4 := by rintro rfl; exact impossible p
  obtain ⟨s,hs⟩ := chooseRows p.left (show degree X y = 7 by rw [degree,p.first,p.count])
  obtain ⟨u,hu⟩ := chooseRows p.right (show degree Y x = 7 by rw [degree,p.second,p.count])
  have e : Encoding k x y X Y r s u := ⟨p,hs,hu⟩
  have bad := (pass k ne _ (encValid e)).trans ((scoreLe e).trans le)
  omega

end C1584.Scan
