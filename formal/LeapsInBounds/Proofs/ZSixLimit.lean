import LeapsInBounds.Proofs.ZSixList0
import LeapsInBounds.Proofs.ZSixList1
import LeapsInBounds.Proofs.ZSixList2
import LeapsInBounds.Proofs.ZSixList3
import LeapsInBounds.Proofs.ZSixList4
import LeapsInBounds.Proofs.ZSixList5
import LeapsInBounds.Proofs.ZSixList6
import LeapsInBounds.Proofs.ZSixList7
import LeapsInBounds.Proofs.ZSixList8
import LeapsInBounds.Proofs.ZSixList9
import LeapsInBounds.Proofs.ZSixList10
import LeapsInBounds.Proofs.ZSixList11
import LeapsInBounds.Proofs.ZSixList12
import LeapsInBounds.Proofs.ZSixList13
import LeapsInBounds.Proofs.ZSixList14
import LeapsInBounds.Proofs.ZSixFinals

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

theorem first_bucket : bucket 3 = [6277101735386680763835789423207666416102355725939011227656,1461501637330902918203686041642102634285107253256,22300745198530702369698232536985955049934856,6277101735386680763835789423207666416102355445563547189256,1461501637330902918203684837438649502525578805256,87112285931839474809138163840126207131656,22300745198530623141540440639131299870670856,87112285931760247855549719117230556315656,6277101735386680763835789423207666416102355444532770766856,1461501637330902918203684833011430924835302146056,5444517870814243577928258056501852110856,22300745198530623141536013420554640370434056,5444517870735016624339813334636977717256,87112285931760246646919047689186991669256,5444517870735015420136360483252913307656] := by decide +kernel

theorem forced {Q : List ℕ} (h : live Q) (e : Q ∈ run heads [] 0) : Q ∈ finals := by
  obtain ⟨x,hx,px⟩ := List.mem_flatMap.mp e
  change x ∈ bucket 3 at hx
  rw [first_bucket] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  simp only [Nat.zero_and,Nat.zero_or,ite_true] at px
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact intro_group _ _ _ test0 (by decide +kernel) h px
  · exact intro_group _ _ _ test1 (by decide +kernel) h px
  · exact intro_group _ _ _ test2 (by decide +kernel) h px
  · exact intro_group _ _ _ test3 (by decide +kernel) h px
  · exact intro_group _ _ _ test4 (by decide +kernel) h px
  · exact intro_group _ _ _ test5 (by decide +kernel) h px
  · exact intro_group _ _ _ test6 (by decide +kernel) h px
  · exact intro_group _ _ _ test7 (by decide +kernel) h px
  · exact intro_group _ _ _ test8 (by decide +kernel) h px
  · exact intro_group _ _ _ test9 (by decide +kernel) h px
  · exact intro_group _ _ _ test10 (by decide +kernel) h px
  · exact intro_group _ _ _ test11 (by decide +kernel) h px
  · exact intro_group _ _ _ test12 (by decide +kernel) h px
  · exact intro_group _ _ _ test13 (by decide +kernel) h px
  · exact intro_group _ _ _ test14 (by decide +kernel) h px

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
