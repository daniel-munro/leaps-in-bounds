import LeapsInBounds.Proofs.SevenCensus

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


theorem degree_budget (tr : Tri G) (hx : x ∈ S) :
    E2 G (nonN G S x) + 2*(dS G S x + ∑ y ∈ nb G S x, dS G (nonN G S x) y) =
      E2 G S := by
  have h := E2_nonN tr hx
  rw [sum_congr rfl (fun _ hy => next_degree tr hx hy),sum_add_distrib,
    sum_const,smul_eq_mul,mul_one,add_comm _ (nb G S x).card] at h
  exact h

theorem too_few {d : ℕ} {src : List (List ℕ)} (tr : Tri G) (hx : x ∈ S)
    (hi : IndepLt G S 6) (lo : ∀ v ∈ S, d ≤ dS G S v) (dx : dS G S x = d)
    (bad : E2 G S < 80) (old : Covered G (nonN G S x) src)
    (checked : src.all (scarce d) = true) : False := by
  obtain ⟨g,hg,p⟩ := old
  have e : volume g = E2 G (nonN G S x) := by
    obtain ⟨xs,nd,eq,rfl⟩ := p
    rw [volume_eq x nd,eq]
  have count := degree_budget tr hx
  have bound : ∑ y ∈ nb G S x, dS G (nonN G S x) y ≤ 39-d-volume g/2 := by omega
  obtain ⟨L,hL,_⟩ := root_menu (t:=5) hx tr (by decide) hi lo dx p bound
  have empty := List.all_eq_true.mp checked g hg
  simp only [scarce,List.isEmpty_iff] at empty
  rw [empty] at hL
  contradiction

/-- No triangle-free graph on 17 vertices with independence number at most
five can have fewer than forty edges. -/
theorem minimum40 (c12 : pool12.all (scarce 4) = true)
    (c13 : pool13.all (scarce 3) = true) : LB 6 17 80 := by
  intro V _ G _ tr S size hi
  by_contra! bad
  obtain ⟨x,hx,lo⟩ := exists_min_image S (dS G S)
    (Finset.card_pos.mp (show 0 < S.card by omega))
  have a := sum_le_sum lo
  rw [sum_const,smul_eq_mul,size] at a
  have m : 17*dS G S x ≤ E2 G S := a
  have b := deg_range (k:=5) (lo:=3) tr ramseyProp_3_5_14 (by decide) size hi hx
  have c := card_nonN (G:=G) hx
  have hI := indepLt_nonN (k:=5) hx hi
  rcases show dS G S x = 3 ∨ dS G S x = 4 by omega with dx|dx
  · exact too_few tr hx hi (fun v hv => dx ▸ lo v hv) dx bad (types13 tr (by omega) hI) c13
  · have h : E2 G (nonN G S x) < 48 := by
      have t := sum_le_sum (s:=nb G S x) (fun y hy => lo y (mem_nb.mp hy).1)
      rw [sum_const,smul_eq_mul] at t
      have z : (nb G S x).card = 4 := dx
      rw [z,dx] at t
      have eq := E2_nonN tr hx
      omega
    exact too_few tr hx hi (fun v hv => dx ▸ lo v hv) dx bad (types12 tr (by omega) hI h) c12

end LeapsInBounds.Proofs.Seven
