import LeapsInBounds.Proofs.SevenSides

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

variable {p q : V}

theorem impossible (check : pool12.all excludes = true) (f : Fork G S p q) : False := by
  have ii := indepLt_nonN (k:=5) f.rev.hq (indepLt_nonN f.rev.hp f.indep)
  obtain ⟨D,hD,xs,nx,dx,rfl⟩ := types12 f.tri f.dozen ii f.unused
  obtain ⟨ys,ny,dy,ordy⟩ := ordered_list (side G S p q) G xs
  obtain ⟨zs,nz,dz,ordz⟩ := ordered_list (side G S q p) G xs
  obtain ⟨ws,nw,dw,_⟩ := ordered_list (link G S p q) G xs
  have dx' : xs.toFinset = middle G S p q := dx
  have mb := f.side_in nx dx' ny dy ordy
  have mc := f.rev.side_in nx (dx'.trans middle_flip) nz dz ordz
  have len : (links G xs ws).length = 3 := by
    rw [links_length,←List.toFinset_card_of_nodup nw,dw,f.common]
  have four : ∀ a ∈ links G xs ws, a ∈ picks (deck G xs) ∧ a.size = 4 := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    have m : u ∈ link G S p q := by rw [←dw];exact List.mem_toFinset.mpr hu
    exact ⟨link_mem f.tri nx _,by rw [link_size,dx'];exact f.link_four m⟩
  apply kill mb mc len (f.enough nx dx' ny dy nz dz) four
    (f.incidence nx dx' ny dy nz dz nw dw) _ (List.all_eq_true.mp check _ hD)
  have nd : (ws++ys).Nodup := by
    apply nw.append ny
    intro u h k
    have e : u ∈ ws.toFinset := List.mem_toFinset.mpr h
    have v : u ∈ ys.toFinset := List.mem_toFinset.mpr k
    rw [dw] at e
    rw [dy] at v
    exact Finset.disjoint_left.mp side_separate e v
  have full : (ws++ys).toFinset = nb G S p := by
    rw [List.toFinset_append,dw,dy,f.whole]
  have ex : xs.toFinset ⊆ nonN G S p := (dx'.trans middle_flip).le.trans inside_sub
  have h := safe_links (c:=6) (t:=6) (by decide) nx nd
    (ex.trans (filter_subset _ _)) (full.le.trans (filter_subset _ _))
    (apart.mono ex full.le) (full.symm ▸ stable_nb f.tri S p) f.indep
  simpa only [links,List.map_append] using h

theorem twenty_eight (check : pool12.all excludes = true)
    (tr : Tri G) (h : S.card = 23) (hi : IndepLt G S 7) (reg : ∀ u ∈ S, dS G S u = 6)
    (hp : p ∈ S) : ∑ q ∈ nonN G S p,
      ((link G S p q).card * (link G S p q).card - (link G S p q).card) = 28 := by
  have a : ∀ q ∈ nonN G S p, (link G S p q).card * (link G S p q).card -
      (link G S p q).card + 2 = 2*(link G S p q).card := by
    intro q hq
    have lo := link_pos tr hi reg hp hq
    have up := link_le tr h hi reg hp hq
    have u : (link G S p q).card ≠ 3 := fun eq =>
      impossible check ⟨tr,h,hi,reg,hp,hq,eq⟩
    rcases show (link G S p q).card = 1 ∨ (link G S p q).card = 2 by omega with r|r <;>
      rw [r]
  have v := sum_congr (show nonN G S p = _ from rfl) a
  rw [sum_add_distrib,←mul_sum,sum_link tr reg hp,sum_const,smul_eq_mul] at v
  have u := card_nonN (G:=G) hp
  rw [h,reg _ hp] at u
  omega

end LeapsInBounds.Proofs.Seven
