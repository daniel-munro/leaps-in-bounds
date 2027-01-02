import LeapsInBounds.Proofs.SevenShape

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

variable {p q : V}

variable {zs : List V}

theorem loads (ny : ys.Nodup) {i : ℕ} (hi : i < xs.length) :
    load (links G xs ys) i = dS G ys.toFinset xs[i] := by
  rw [load,sum_links ny,dS,nb,card_filter]
  refine sum_congr rfl ?_
  intro y _
  rw [touch,link_code,row,tag_bit hi]
  simp only [SimpleGraph.adj_comm]
  split <;> simp_all

theorem crossing (tr : Tri G) (ny : ys.Nodup) (nz : zs.Nodup) :
    ∑ x ∈ ys.toFinset, dS G zs.toFinset x ≤ possibleEdges (links G xs ys) (links G xs zs) := by
  rw [possibleEdges,sum_links ny]
  apply sum_le_sum
  intro u _
  rw [sum_links nz,dS,nb,card_filter]
  apply sum_le_sum
  intro v _
  split
  next edge =>
    have no : Disjoint (nb G xs.toFinset u) (nb G xs.toFinset v) :=
      Finset.disjoint_left.mpr fun _ hx hy => tr edge (mem_nb.mp hx).2 (mem_nb.mp hy).2
    have hit : (linkItem G xs u).code &&& (linkItem G xs v).code = 0 := (masks_zero (xs:=xs) (filter_subset _ _)).mpr no
    rw [evades,ite_eq_left hit]
  · exact Nat.zero_le _

theorem load_append (A B : List Item) (i : ℕ) : load (A++B) i = load A i + load B i := by
  rw [load,List.map_append,List.sum_append]
  rfl

namespace Fork
variable (f : Fork G S p q)
include f

theorem side_in (nx : xs.Nodup) (dx : xs.toFinset = middle G S p q)
    (ny : ys.Nodup) (dy : ys.toFinset = side G S p q)
    (ord : ordered (links G xs ys)) : links G xs ys ∈ sides (deck G xs) := by
  have len : ys.length = 3 := by rw [←List.toFinset_card_of_nodup ny,dy,f.three]
  have eq : weight (links G xs ys) = 30-volume (deck G xs)/2 := by
    rw [links_weight ny,volume_eq p nx,dy,dx]
    have := f.count_side
    omega
  unfold sides
  apply List.mem_filter.mpr
  refine ⟨?_,beq_iff_eq.mpr eq⟩
  refine options_links f.tri (by decide) nx ny ?_ ?_ ?_ ?_
    (indepLt_nonN f.rev.hp f.indep) ?_ eq.le ord len
  · rw [dx]
    exact inside_sub
  · rw [dy]
    exact filter_subset _ _
  · rw [dx,dy]
    exact apart
  · rw [dy]
    exact stable_nb f.tri _ _
  · rw [dx,dy]
    exact fun _ hx => f.limits hx

theorem enough (nx : xs.Nodup) (dx : xs.toFinset = middle G S p q)
    (ny : ys.Nodup) (dy : ys.toFinset = side G S p q)
    (nz : zs.Nodup) (dz : zs.toFinset = side G S q p) :
    volume (deck G xs)/2 ≤ 15 + possibleEdges (links G xs ys) (links G xs zs) := by
  have u := crossing (xs:=xs) f.tri ny nz
  rw [dy,dz] at u
  rw [volume_eq p nx,dx]
  have e := sum_congr (show side G S p q = _ from rfl) (fun _ hx => f.across hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,f.three] at e
  have := f.count_side
  omega

theorem incidence {ws : List V}
    (nx : xs.Nodup) (dx : xs.toFinset = middle G S p q)
    (ny : ys.Nodup) (dy : ys.toFinset = side G S p q)
    (nz : zs.Nodup) (dz : zs.toFinset = side G S q p)
    (nw : ws.Nodup) (dw : ws.toFinset = link G S p q) :
    ∀ i < (deck G xs).length, load (links G xs ws ++ (links G xs ys ++ links G xs zs)) i =
      needed (deck G xs) i := by
  intro i hi
  rw [deck_length] at hi
  have xmem : xs[i] ∈ middle G S p q := by
    rw [←dx]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  rw [load_append,load_append,loads nw hi,loads ny hi,loads nz hi,needed,index_degree p nx hi,
    get_of_lt p hi,dy,dz,dw,dx]
  have := f.sum_full xmem
  omega
end Fork

end LeapsInBounds.Proofs.Seven
