import LeapsInBounds.Proofs.SevenVectors

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

def links (G : SimpleGraph V) [DecidableRel G.Adj] (xs ys : List V) :=
  ys.map (linkItem G xs)

theorem links_length : (links G xs ys).length = ys.length := List.length_map _

theorem sum_links (nd : ys.Nodup) (f : Item → ℕ) :
    ((links G xs ys).map f).sum = ∑ y ∈ ys.toFinset, f (linkItem G xs y) := by
  rw [links,List.map_map,List.sum_toFinset _ nd]
  rfl

theorem link_evades {T : Finset V} (sub : T ⊆ xs.toFinset) :
    evades (linkItem G xs x) (item xs T) = if ∀ y ∈ T, ¬ G.Adj x y then 1 else 0 := by
  rw [evades,link_code]
  exact if_congr (row_zero sub) rfl rfl

theorem avoidance {T : Finset V} {t : ℕ} (sub : T ⊆ xs.toFinset) (hT : Stable G T)
    (ss : xs.toFinset ⊆ S) (se : E ⊆ S) (sep : Disjoint xs.toFinset E)
    (he : Stable G E) (hi : IndepLt G S (t+1)) :
    T.card + ∑ x ∈ E, evades (linkItem G xs x) (item xs T) ≤ t := by
  let U := E.filter fun x => ∀ y ∈ T, ¬ G.Adj x y
  have e : (∑ x ∈ E, evades (linkItem G xs x) (item xs T)) = U.card := by
    rw [sum_congr rfl (fun _ _ => link_evades sub),Finset.sum_boole]
    rfl
  have us : U ⊆ E := filter_subset _ _
  have h : Stable G (T ∪ U) := hT.join (he.mono us) (by
    intro x hx y hy edge
    exact (mem_filter.mp hy).2 x hx edge.symm)
  have d : Disjoint T U := sep.mono sub us
  have g := hi _ (union_subset (sub.trans ss) (us.trans se)) h
  rw [card_union_of_disjoint d] at g
  omega

theorem safe_links {t c : ℕ} (ht : t ≤ 7) (nd : xs.Nodup) (ne : ys.Nodup)
    (ss : xs.toFinset ⊆ S) (se : ys.toFinset ⊆ S) (sep : Disjoint xs.toFinset ys.toFinset)
    (he : Stable G ys.toFinset) (hi : IndepLt G S (t+1)) :
    safe (tests t c (deck G xs)) t (links G xs ys) = true := by
  apply safe_of_hits ht
  intro v hv
  obtain ⟨T,hT,st,rfl⟩ := picks_out nd (List.mem_filter.mp hv).1
  rw [sum_links ne]
  exact avoidance hT st ss se sep he hi

end LeapsInBounds.Proofs.Seven
