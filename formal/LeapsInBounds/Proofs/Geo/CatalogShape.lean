import LeapsInBounds.Proofs.Geo.MatrixTest

/-! Row witnesses recovered by the packed test need no consistency data.
Two different template rows never fit together in seven places. -/
namespace C1584.StarTable
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 500000000

def points (r : Nat) := univ.filter fun j : Fin 13 => r.testBit j.val
def actual (b : Fin 13 → Nat) (i : Fin 8) := univ.filter fun j => (b j).testBit i.val
def rowAt (t : List Nat) (i : Fin 8) := t[i.val]?.getD 0
def size13 (r : Nat) := ((List.range 13).filter (r.testBit ·)).length

lemma size_points (r : Nat) : (points r).card = size13 r := by
  have e : (List.finRange 13).toFinset = univ := by ext; simp
  have u : (List.finRange 13).map Fin.val = List.range 13 := by decide
  unfold points size13
  rw [← u,List.filter_map,List.length_map,← e]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 13))]
  congr 1
  ext
  simp

end C1584.StarTable
