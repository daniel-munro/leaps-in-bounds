import LeapsInBounds.Proofs.SevenOrder
import LeapsInBounds.Proofs.SevenChoices

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY

def indexDegree (D : List ℕ) (i : ℕ) :=
  ((List.range D.length).map fun j => (edgeAt D i j).toNat).sum

def volume (D : List ℕ) := ((List.range D.length).map (indexDegree D)).sum

def scarce (d : ℕ) (D : List ℕ) :=
  (options D 5 d (d-1) 4 (39-d-volume D/2)).isEmpty

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


theorem map_deck_indices {U W : Type} (xs : List U) (x : U) (f : U → W) :
    (List.range xs.length).map (fun i => f (xs.getD i x)) = xs.map f := by
  refine List.ext_getElem (by simp) ?_
  intro i h k
  rw [List.getElem_map,List.getElem_range,List.getElem_map,get_of_lt x (by simpa using k)]

theorem index_degree (x : V) (nd : xs.Nodup) {i : ℕ} (hi : i < xs.length) :
    indexDegree (deck G xs) i = dS G xs.toFinset (xs.getD i x) := by
  rw [indexDegree,deck_length]
  rw [List.map_congr_left (g:=fun j => (decide (G.Adj (xs.getD i x) (xs.getD j x))).toNat)
    (fun j hj => congrArg Bool.toNat (edge_correct hi (List.mem_range.mp hj)))]
  have m := map_deck_indices xs x (fun u => (decide (G.Adj (xs.getD i x) u)).toNat)
  rw [m,←List.sum_toFinset _ nd,dS,nb,Finset.card_filter]
  apply sum_congr rfl
  intro y _
  split <;> simp_all

theorem volume_eq (x : V) (nd : xs.Nodup) :
    volume (deck G xs) = E2 G xs.toFinset := by
  rw [volume,deck_length]
  rw [List.map_congr_left (g:=fun i => dS G xs.toFinset (xs.getD i x))
    (fun i hi => index_degree x nd (List.mem_range.mp hi))]
  rw [map_deck_indices xs x (dS G xs.toFinset),←List.sum_toFinset _ nd]
  rfl

theorem links_weight (nd : ys.Nodup) :
    weight (links G xs ys) = ∑ y ∈ ys.toFinset, dS G xs.toFinset y :=
  sum_links nd Item.size

end LeapsInBounds.Proofs.Seven
