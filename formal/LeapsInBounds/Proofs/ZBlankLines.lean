import LeapsInBounds.Proofs.ZBlankPairs

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

namespace Missing
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}

theorem outsider (hx : x ∉ R) (hy : y ∈ R) : x ≠ y := by rintro rfl; exact hx hy

theorem Grid.triple (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ H) (hz : z ∈ H) (yz : y ≠ z) :
    7 ≤ (p x ∪ p y ∪ p z).card := by
  by_contra! bad
  let R := (H.erase y).erase z
  have sub : R ⊆ H := (erase_subset _ _).trans (erase_subset _ _)
  have sz : R.card = 10 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm yz,hz⟩),card_erase_of_mem hy,g.count]
  let U := p x ∪ p y ∪ p z
  have inside : U ⊆ P := union_subset
    (union_subset (g.inside _ hx) (g.inside _ (g.rest hy))) (g.inside _ (g.rest hz))
  have h : ∀ w ∈ R, 8-U.card ≤ (p w \ U).card := by
    intro w hw
    obtain ⟨wz,hw'⟩ := mem_erase.mp hw
    have wy := (mem_erase.mp hw').1
    have e := g.cover _ hx _ (g.rest hy) _ (g.rest hz) _ (g.rest (sub hw))
      (outsider lx hy) (outsider lx hz)
      (outsider lx (sub hw)) yz (Ne.symm wy) (Ne.symm wz)
    rw [card_un U] at e
    omega
  have v := (sum_le_sum h).trans (g.le_total inside sub)
  rw [sum_const,Nat.nsmul_eq_mul,sz] at v
  change U.card < 7 at bad
  omega

theorem Grid.pair (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ H) : 6 ≤ (p x ∪ p y).card := by
  by_contra! bad
  let U := p x ∪ p y
  have inside : U ⊆ P := union_subset (g.inside _ hx) (g.inside _ (g.rest hy))
  have t : ∀ z ∈ H.erase y, 7-U.card ≤ (p z \ U).card := by
    intro z hz
    obtain ⟨zy,zh⟩ := mem_erase.mp hz
    have e := g.triple hx lx hy zh (Ne.symm zy)
    rw [card_un U] at e
    omega
  have v := (sum_le_sum t).trans (g.le_total inside (erase_subset _ _))
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hy,g.count] at v
  change U.card < 6 at bad
  omega

theorem Grid.transversal (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ H) : (p y ∩ p x).card = 1 := by
  have cap : ∀ z ∈ H, (p z ∩ p x).card ≤ 1 := by
    intro z hz
    have e := g.pair hx lx hz
    have t := card_union_add_card_inter (p x) (p z)
    rw [inter_comm,g.three z hz,g.four x hx lx] at t
    omega
  apply (sum_eq_sum_iff_of_le cap).mp _ y hy
  rw [incidence,sum_const_nat (fun j hj => g.reg j (g.inside _ hx hj)),g.four x hx lx,
    sum_const,Nat.nsmul_eq_mul,g.count]

theorem Grid.simple (g : Grid p D P H) (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) :
    (p x ∩ p y).card ≤ 1 := by
  have l := g.apart (g.rest hx) (g.rest hy) ne
  have v := card_union_add_card_inter (p x) (p y)
  rw [g.three _ hx,g.three _ hy] at v
  omega

theorem Grid.pencils (g : Grid p D P H) (avoid : j ∉ A) :
    ∑ x ∈ pen p H j, (p x ∩ A).card ≤ A.card := by
  apply thin
  intro u hu v hv uv k hk ku kv
  obtain ⟨uh,ju⟩ := mem_pen.mp hu
  obtain ⟨vh,jv⟩ := mem_pen.mp hv
  have e := card_le_one.mp (g.simple uh vh uv)
    k (mem_inter.mpr ⟨ku,kv⟩) j (mem_inter.mpr ⟨ju,jv⟩)
  exact avoid (e ▸ hk)

theorem Grid.touched (g : Grid p D P H) (hx : x ∈ D) (lx : x ∉ H)
    (hy : y ∈ H) (ju : j ∈ p x) (jv : j ∈ p y) (ku : k ∈ p x) (kv : k ∈ p y) :
    k = j :=
  card_le_one.mp (g.transversal hx lx hy).le k (mem_inter.mpr ⟨kv,ku⟩) j (mem_inter.mpr ⟨jv,ju⟩)

end Missing

end LeapsInBounds.Proofs.EdgeNeighborhood
