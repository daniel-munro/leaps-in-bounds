module

public import LeapsInBounds.Proofs.U10.Basic
import Mathlib.Tactic.Tauto

@[expose] public section

namespace LeapsInBounds.Proofs.U10

open Finset LeapsInBounds.UnitDistance

/-- Two of the three spokes have already spent one common neighbour outside t. -/
private theorem spoke_inter {t : Finset Plane} {v x y : Plane} (hv : v ∉ t)
    (hxy : x ≠ y) (hx : dist v x = 1) (hy : dist v y = 1) :
    ((near x t) ∩ (near y t)).card ≤ 1 := by
  classical
  let n := insert v (near x t)
  have hr : ∀ z ∈ n, dist z x = 1 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [dist_comm z x] using (mem_near.mp hz).2
  have sub : insert v (near x t ∩ near y t) ⊆ near y n := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_near.mpr ⟨mem_insert_self _ _, (dist_comm _ _).trans hy⟩
    · exact mem_near.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,
        (mem_near.mp (mem_inter.mp hz).2).2⟩
  have he := (card_le_card sub).trans (common_bound hxy.symm hr)
  have hn : v ∉ near x t ∩ near y t :=
    fun h => hv (near_subset x t (mem_inter.mp h).1)
  rw [card_insert_of_notMem hn] at he
  omega

private theorem ordinary_inter {t : Finset Plane} {x y : Plane} (h : x ≠ y) :
    (near x t ∩ near y t).card ≤ 2 := by
  classical
  have sub : near x t ∩ near y t ⊆ near y (near x t) :=
    fun _ hz => mem_near.mpr ⟨(mem_inter.mp hz).1, (mem_near.mp (mem_inter.mp hz).2).2⟩
  exact (card_le_card sub).trans (common_bound h.symm (fun z hz =>
    (dist_comm z x).trans (mem_near.mp hz).2))

/-- Three four-element sets with pairwise overlaps at most one saturate nine places. -/
private theorem cover_nine {s A B C : Finset Plane} (h : s.card = 9)
    (sa : A ⊆ s) (sb : B ⊆ s) (sc : C ⊆ s)
    (a : A.card = 4) (b : B.card = 4) (c : C.card = 4)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1) :
    (A ∪ B ∪ C = s) ∧ (A ∩ B).Nonempty ∧ (∀ x ∈ A ∩ B, x ∉ C) := by
  classical
  have sub : A ∪ B ∪ C ⊆ s := union_subset (union_subset sa sb) sc
  have size := card_le_card sub
  have split : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x; simp only [mem_inter, mem_union]; tauto
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [← split] at h₃
  refine ⟨eq_of_subset_of_card_le sub (by omega), card_pos.mp (by omega), ?_⟩
  intro x hx hc
  have pos : 0 < ((A ∩ C) ∩ (B ∩ C)).card := card_pos.mpr
    ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).1, hc⟩,
      mem_inter.mpr ⟨(mem_inter.mp hx).2, hc⟩⟩⟩
  omega

private theorem two_in_near {s : Finset Plane} {i j k : Plane} (hj : j ∈ s)
    (hk : k ∈ s) (hjk : j ≠ k) (ij : dist i j = 1) (ik : dist i k = 1) :
    2 ≤ (near i s).card := by
  classical
  have sub : ({j,k} : Finset Plane) ⊆ near i s := by
    intro x h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact mem_near.mpr ⟨hj, ij⟩
    · exact mem_near.mpr ⟨hk, ik⟩
  simpa [hjk] using card_le_card sub

private theorem spoke_not_triangle {v a b c : Plane} {s : Finset Plane}
    (hs : s = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (rad : ∀ x ∈ s, dist x v = 1) (ab : dist a b = 1) (ac : dist a c = 1)
    (bc : dist b c = 1) : False := by
  classical
  have ha : a ∈ s := by simp [hs]
  have hb : b ∈ s := by simp [hs]
  have hc : c ∈ s := by simp [hs]
  have ca := two_in_near hb hc hbc ab ac
  have cb := two_in_near ha hc hac ((dist_comm _ _).trans ab) bc
  have cc := two_in_near ha hb hab ((dist_comm _ _).trans ac) ((dist_comm _ _).trans bc)
  have size : s.card = 3 := by simp [hs, hab, hac, hbc]
  have ring := circle_bound rad ⟨a,ha⟩ (by omega)
  have sum : (near a s).card + ((near b s).card + (near c s).card) = 2 * unitPairs s := by
    simpa [hs, hab, hac, hbc, add_assoc] using degree_sum s
  omega

private theorem path_impossible {t : Finset Plane} {v a b c : Plane}
    (ht : t.card = 9) (hv : v ∉ t) (hreg : ∀ x ∈ t, (near x t).card = 4)
    (ha : a ∈ near v t) (hb : b ∈ near v t) (hc : c ∈ near v t)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (bc : dist b c ≠ 1) : False := by
  classical
  obtain ⟨at', va⟩ := mem_near.mp ha
  obtain ⟨bt, vb⟩ := mem_near.mp hb
  obtain ⟨ct, vc⟩ := mem_near.mp hc
  have cap := spoke_inter hv nbc vb vc
  obtain ⟨cover, ⟨d,hd⟩, no3⟩ := cover_nine ht (near_subset a t) (near_subset b t)
    (near_subset c t) (hreg a at') (hreg b bt) (hreg c ct)
    (spoke_inter hv nab va vb) (spoke_inter hv nac va vc) cap
  have ba : b ∈ near a t := by
    have h : b ∈ near a t ∪ near b t ∪ near c t := by rw [cover]; exact bt
    rcases mem_union.mp h with h | h
    · exact (mem_union.mp h).resolve_right (not_self_near _ _)
    · exact (bc ((dist_comm _ _).trans (mem_near.mp h).2)).elim
  have ca : c ∈ near a t := by
    have h : c ∈ near a t ∪ near b t ∪ near c t := by rw [cover]; exact ct
    rcases mem_union.mp h with h | h
    · exact (mem_union.mp h).resolve_right (fun k => bc (mem_near.mp k).2)
    · exact (not_self_near _ _ h).elim
  have ad := (mem_near.mp (mem_inter.mp hd).1).2
  have bd := (mem_near.mp (mem_inter.mp hd).2).2
  have dt := near_subset a t (mem_inter.mp hd).1
  have dv : d ≠ v := fun e => hv (e ▸ dt)
  have db : d ≠ b := by intro e; simp [e] at bd
  have ab := (mem_near.mp ba).2
  have ac := (mem_near.mp ca).2
  have ain : a ∈ near b t ∩ near c t := mem_inter.mpr
    ⟨mem_near.mpr ⟨at', (dist_comm _ _).trans ab⟩,
     mem_near.mpr ⟨at', (dist_comm _ _).trans ac⟩⟩
  -- The path d,b,v,c lies on the unit circle about a.
  have cap' : ((near b t ∪ near d t) ∩ near c t).card ≤ 1 := by
    have sub : (near b t ∪ near d t) ∩ near c t ⊆ {a} := by
      intro x hx
      obtain ⟨hx', xc⟩ := mem_inter.mp hx
      apply mem_singleton.mpr
      rcases mem_union.mp hx' with xb | xd
      · exact (card_le_one.mp cap) x (mem_inter.mpr ⟨xb,xc⟩) a ain
      · by_contra xa
        exact UnitDistanceEight.no_F691 dv nbc xa ad ab ((dist_comm _ _).trans va) ac
          ((dist_comm _ _).trans bd) ((dist_comm _ _).trans vb) vc
          ((dist_comm _ _).trans (mem_near.mp xd).2)
          ((dist_comm _ _).trans (mem_near.mp xc).2)
    simpa using card_le_card sub
  have dc : dist d c ≠ 1 := fun e => no3 d hd (mem_near.mpr ⟨dt, (dist_comm _ _).trans e⟩)
  have sub : near b t ∪ near d t ∪ near c t ⊆ t.erase c := by
    intro x hx
    apply mem_erase.mpr
    constructor
    · intro e
      subst x
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with k | k
        · exact bc (mem_near.mp k).2
        · exact dc (mem_near.mp k).2
      · exact not_self_near _ _ h
    · exact (union_subset (union_subset (near_subset b t) (near_subset d t)) (near_subset c t)) hx
  have size := card_le_card sub
  rw [card_erase_of_mem ct, ht] at size
  have h₁ := card_union_add_card_inter (near b t) (near d t)
  have h₂ := card_union_add_card_inter (near b t ∪ near d t) (near c t)
  have cap₂ := ordinary_inter (t := t) db.symm
  have hb₄ := hreg b bt
  have hc₄ := hreg c ct
  have hd₄ := hreg d dt
  omega

/-- A degree-three point cannot be adjoined to a four-regular nine-point configuration. -/
theorem low_impossible {t : Finset Plane} {v : Plane} (ht : t.card = 9) (hv : v ∉ t)
    (hd : (near v t).card = 3) (hreg : ∀ x ∈ t, (near x t).card = 4) : False := by
  classical
  obtain ⟨a,b,c,nab,nac,nbc,hs⟩ := card_eq_three.mp hd
  have ha : a ∈ near v t := by simp [hs]
  have hb : b ∈ near v t := by simp [hs]
  have hc : c ∈ near v t := by simp [hs]
  by_cases bc : dist b c = 1
  · by_cases ac : dist a c = 1
    · by_cases ab : dist a b = 1
      · exact spoke_not_triangle hs nab nac nbc
          (fun x hx => (dist_comm x v).trans (mem_near.mp hx).2) ab ac bc
      · exact path_impossible ht hv hreg hc ha hb nac.symm nbc.symm nab ab
    · exact path_impossible ht hv hreg hb ha hc nab.symm nbc nac ac
  · exact path_impossible ht hv hreg ha hb hc nab nac nbc bc

end LeapsInBounds.Proofs.U10
