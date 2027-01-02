import LeapsInBounds.Proofs.ZBlankLines

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

namespace Missing
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}

theorem Grid.far (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ D) (ly : y ∉ H) (ne : x ≠ y) :
    3 ≤ (p y \ p x).card := by
  have e := g.apart hy hx (Ne.symm ne)
  rw [card_un,g.four _ hy ly] at e
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (p x \ p y).card by omega)
  obtain ⟨jx,jy⟩ := mem_sdiff.mp hj
  have h : ∀ u ∈ pen p H j, 1 ≤ (p u ∩ (p y \ p x)).card := by
    intro u hu
    obtain ⟨uh,ju⟩ := mem_pen.mp hu
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (p u ∩ p y).card by
      rw [g.transversal hy ly uh];decide)
    obtain ⟨ku,ky⟩ := mem_inter.mp hk
    have kx : k ∉ p x := by
      intro f
      exact jy ((g.touched hx lx uh jx ju f ku) ▸ ky)
    exact card_pos.mpr ⟨k,mem_inter.mpr ⟨ku,mem_sdiff.mpr ⟨ky,kx⟩⟩⟩
  have v := (sum_le_sum h).trans (g.pencils (j:=j) (fun h => jy (mem_sdiff.mp h).1))
  rw [sum_const,Nat.nsmul_eq_mul,g.reg _ (g.inside _ hx jx)] at v
  exact v

theorem Grid.split (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ D) (ly : y ∉ H) (ne : x ≠ y) (jx : j ∈ p x) (jy : j ∈ p y) : False := by
  let A := p x ∪ p y
  have a : A ⊆ P := union_subset (g.inside _ hx) (g.inside _ hy)
  have u : j ∈ A := mem_union_left _ jx
  have h : ∀ w ∈ pen p H j, 2 ≤ (p w ∩ (P \ A)).card := by
    intro w hw
    obtain ⟨wh,jw⟩ := mem_pen.mp hw
    rw [inside_out (g.inside _ (g.rest wh))]
    have s : p w ∩ A ⊆ {j} := by
      intro k hk
      obtain ⟨kw,ka⟩ := mem_inter.mp hk
      rcases mem_union.mp ka with kx|ky
      · exact mem_singleton.mpr (g.touched hx lx wh jx jw kx kw)
      · exact mem_singleton.mpr (g.touched hy ly wh jy jw ky kw)
    have e := card_sdiff_add_card_inter (p w) A
    have t := card_le_card s
    rw [card_singleton] at t
    rw [g.three _ wh] at e
    omega
  have v := (sum_le_sum h).trans (g.pencils (j:=j) (fun h => (mem_sdiff.mp h).2 u))
  rw [sum_const,Nat.nsmul_eq_mul,g.reg _ (g.inside _ hx jx),card_sdiff_of_subset a,g.space] at v
  unfold A at v
  rw [card_un,g.four _ hx lx] at v
  have := g.far hx lx hy ly ne
  omega

theorem Grid.impossible (g : Grid p D P H) (sizeD : D.card = 17) : False := by
  have e : ∑ x ∈ D \ H, (p x ∩ P).card ≤ P.card := by
    apply thin
    intro x hx y hy ne j _ jx jy
    obtain ⟨xd,xl⟩ := mem_sdiff.mp hx
    obtain ⟨yd,yl⟩ := mem_sdiff.mp hy
    exact g.split xd xl yd yl ne jx jy
  have u : ∀ x ∈ D \ H, (p x ∩ P).card = 4 := by
    intro x hx
    obtain ⟨xd,xl⟩ := mem_sdiff.mp hx
    rw [inter_eq_left.mpr (g.inside _ xd),g.four _ xd xl]
  rw [sum_const_nat u,card_sdiff_of_subset g.rest,sizeD,g.count,g.space] at e
  omega

end Missing

end LeapsInBounds.Proofs.EdgeNeighborhood
