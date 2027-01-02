import LeapsInBounds.Proofs.TripleMeet

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

variable {B : Family} {x y z a b : Point} {U V : Block}

theorem budget (h : Cover B) : 156 + (high B).card ≤ B.card * 5 := by
  have p : ∀ y ∈ (univ : Block), 12 + (if y ∈ high B then 1 else 0) ≤ deg B y := by
    intro y _
    have e := r12 h y
    simp only [high,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have m := sum_le_sum p
  simpa [sum_add_distrib,sum_const,sum_boole,total h] using m

theorem tight_twin (h : Cover B) (tx : tight B x) (few : (high B).card ≤ 4) :
    ∃ U V y z, Twin B U V x y z ∧ tight B y ∧ tight B z := by
  let L := other x \ high B
  let f (y : Point) := if e : y ≠ x then Classical.choose (mate h tx e) else y
  have hf {y : Point} (e : y ≠ x) :
      f y ≠ x ∧ f y ≠ y ∧ 2 ≤ n3 B x y (f y) := by
    unfold f
    rw [dite_eq_left e]
    obtain ⟨u,v,w,_⟩ := Classical.choose_spec (mate h tx e)
    exact ⟨u,v,w.ge⟩
  by_contra bad
  have le : L.card ≤ (high B).card := by
    apply card_le_card_of_injOn f
    · intro u hu
      obtain ⟨e,nt⟩ := mem_sdiff.mp hu
      have ux := mem_other.mp e
      obtain ⟨fx,fu,q⟩ := hf ux
      obtain ⟨U,V,t⟩ := twin_of_repeat ux fx fu q
      by_contra nu
      exact bad ⟨U,V,u,f u,t,(not_high h).mp nt,(not_high h).mp nu⟩
    · intro u hu v hv eq
      have ux := mem_other.mp (mem_sdiff.mp hu).1
      have vx := mem_other.mp (mem_sdiff.mp hv).1
      obtain ⟨fx,fu,qu⟩ := hf ux
      obtain ⟨_,fv,qv⟩ := hf vx
      rw [← eq] at fv qv
      rw [n3_right] at qu qv
      exact unique h tx fx ux fu.symm vx fv.symm qu qv
  have a : (other x).card - (high B).card ≤ L.card := le_card_sdiff _ _
  rw [card_other] at a
  omega

/-- In the link of any tight point, the four high points are paired
    among themselves. The two block differences already exhaust them. -/
theorem pair_closed (h : Cover B) (tx : tight B x) (few : (high B).card ≤ 4)
    (aH : a ∈ high B) : ∃ b ∈ high B, b ≠ a ∧ 2 ≤ n3 B x a b := by
  obtain ⟨U,V,y,z,t,ty,tz⟩ := tight_twin h tx few
  have l := sides_high h tx ty tz t
  have r := sides_high h tx ty tz t.rev
  have e : (U \ V) ∪ (V \ U) = high B := by
    apply eq_of_subset_of_card_le (union_subset l r)
    have d : Disjoint (U \ V) (V \ U) := by
      rw [disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    rw [card_union_of_disjoint d,t.left h tx,t.rev.left h tx]
    exact few
  rw [← e] at aH
  rcases mem_union.mp aH with ha|ha
  · obtain ⟨b,hb,p⟩ := promote h tx t ha
    exact ⟨b,r hb,fun eq => (mem_sdiff.mp ha).2 (eq ▸ (mem_sdiff.mp hb).1),p⟩
  · obtain ⟨b,hb,p⟩ := promote h tx t.rev ha
    exact ⟨b,l hb,fun eq => (mem_sdiff.mp ha).2 (eq ▸ (mem_sdiff.mp hb).1),p⟩

theorem pair_transfer (h : Cover B) (tx : tight B x) (few : (high B).card ≤ 4)
    (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) (q : 2 ≤ n3 B x y z)
    (hy : y ∈ high B) : z ∈ high B := by
  obtain ⟨b,bh,by',r⟩ := pair_closed h tx few hy
  have bx : b ≠ x := fun e => (not_high h).mpr tx (e ▸ bh)
  exact (unique h tx yx bx by' zx zy r q) ▸ bh

theorem two_high (h : Cover B) (tx : tight B x) (few : (high B).card ≤ 4)
    (hu : U ∈ rows B x) : 2 ≤ (high B ∩ U).card := by
  obtain ⟨V,y,z,t⟩ := find_twin h tx hu
  have win (hy : y ∈ high B) : 2 ≤ (high B ∩ U).card := by
    have hz := pair_transfer h tx few t.yx t.zx t.zy t.repeat hy
    exact one_lt_card.mpr ⟨y,mem_inter.mpr ⟨hy,t.uy⟩,z,mem_inter.mpr ⟨hz,t.uz⟩,t.zy.symm⟩
  by_cases hy : y ∈ high B
  · exact win hy
  by_cases hz : z ∈ high B
  · have r := t.repeat
    rw [n3_right] at r
    exact win (pair_transfer h tx few t.zx t.yx t.zy.symm r hz)
  have sub := sides_high h tx ((not_high h).mp hy) ((not_high h).mp hz) t
  have c := card_le_card (subset_inter sub sdiff_subset)
  rwa [t.left h tx] at c

theorem lower_13_5_3 : LowerBound 13 5 3 33 := by
  intro B h
  by_contra! bad
  have s := budget h
  have few : (high B).card ≤ 4 := by omega
  have c : (univ : Block).card = 13 := by simp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ high B).card by
    have := le_card_sdiff (high B) univ
    omega)
  have tx := (not_high h).mp (mem_sdiff.mp hx).2
  have l := sum_le_sum (s := rows B x) (fun _ hu => two_high h tx few hu)
  have r : ∀ y ∈ high B, deg (rows B x) y = 4 := by
    intro y hy
    exact at_tight h tx (fun e => (mem_sdiff.mp hx).2 (e ▸ hy))
  rw [sum_const,Nat.nsmul_eq_mul, show (rows B x).card = 12 from tx, ← sum_deg,
    sum_const_nat r] at l
  omega

open LeapsInBounds.Proofs.CoveringDesignLift

/-- The point-deletion argument keeps the ceiling at each step. -/
theorem lower_14_6_4 : LowerBound 14 6 4 77 := pointDeletion lower_13_5_3
theorem lower_15_7_5 : LowerBound 15 7 5 165 := pointDeletion lower_14_6_4
theorem lower_16_8_6 : LowerBound 16 8 6 330 := pointDeletion lower_15_7_5

end LeapsInBounds.Proofs.TripleLinks
