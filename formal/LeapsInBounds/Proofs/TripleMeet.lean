import LeapsInBounds.Proofs.TripleLinks

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

/-- The same three distinct points occur together in two blocks. -/
structure Twin (B : Family) (U V : Block) (x y z : Point) : Prop where
  u : U ∈ B
  v : V ∈ B
  ne : U ≠ V
  yx : y ≠ x
  zx : z ≠ x
  zy : z ≠ y
  ux : x ∈ U
  uy : y ∈ U
  uz : z ∈ U
  vx : x ∈ V
  vy : y ∈ V
  vz : z ∈ V

variable {B : Family} {x y z a b : Point} {U V : Block}

theorem Twin.rot (t : Twin B U V x y z) : Twin B U V y z x :=
  ⟨t.u,t.v,t.ne,t.zy,t.yx.symm,t.zx.symm,t.uy,t.uz,t.ux,t.vy,t.vz,t.vx⟩
theorem Twin.rev (t : Twin B U V x y z) : Twin B V U x y z :=
  ⟨t.v,t.u,t.ne.symm,t.yx,t.zx,t.zy,t.vx,t.vy,t.vz,t.ux,t.uy,t.uz⟩
theorem Twin.repeat (t : Twin B U V x y z) : 2 ≤ n3 B x y z :=
  repeated t.u t.v t.ne t.ux t.vx t.uy t.vy t.uz t.vz

theorem Twin.meet_eq (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    U ∩ V = {x,y,z} := by
  ext a
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨u,v⟩
    by_cases p : a = x
    · exact Or.inl p
    by_cases q : a = y
    · exact Or.inr (Or.inl q)
    exact Or.inr (Or.inr (unique h tx t.yx p q t.zx t.zy
      (repeated t.u t.v t.ne t.ux t.vx t.uy t.vy u v) t.repeat))
  · rintro (rfl|rfl|rfl)
    · exact ⟨t.ux,t.vx⟩
    · exact ⟨t.uy,t.vy⟩
    · exact ⟨t.uz,t.vz⟩

theorem Twin.inter_card (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    (U ∩ V).card = 3 := by
  rw [t.meet_eq h tx,card_insert_of_notMem (by simp [t.yx.symm,t.zx.symm]),
    card_pair_eq_two_iff.mpr t.zy.symm]

theorem Twin.left (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    (U \ V).card = 2 := by
  rw [card_sdiff, h.1 U t.u, inter_comm V U,t.inter_card h tx]

theorem Twin.off (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    share x V U = 2 := by
  unfold share
  rw [inter_assoc,inter_comm V U,t.meet_eq h tx]
  rw [show other x ∩ ({x,y,z} : Block) = {y,z} by
    ext w
    simp only [mem_inter,mem_other,mem_insert,mem_singleton]
    have := t.yx
    have := t.zx
    grind]
  exact card_pair_eq_two_iff.mpr t.zy.symm

/-- Every block through x and a meets V outside x. Since U meets V in
    two further points, one point of V must be repeated with x and a. -/
theorem promote (h : Cover B) (tx : tight B x) (t : Twin B U V x y z)
    (pa : a ∈ U \ V) : ∃ b ∈ V \ U, 2 ≤ n3 B x a b := by
  obtain ⟨au,av⟩ := mem_sdiff.mp pa
  have ax : a ≠ x := fun e => av (e.symm ▸ t.vx)
  have cv := mem_rows.mpr ⟨t.v,t.vx⟩
  have cu := mem_both.mpr ⟨t.u,t.ux,au⟩
  have rr := card_both h tx ax
  have p : ∀ W ∈ both B x a, 1 ≤ share x V W :=
    fun _ hw => meet h tx cv (mem_rows.mp hw).1
  have q := point_upper p cu
  rw [rr,t.off h tx] at q
  change _ ≤ ∑ W ∈ both B x a, ((other x ∩ V) ∩ W).card at q
  rw [← sum_deg] at q
  have ex : ∃ b ∈ other x ∩ V, 2 ≤ n3 B x a b := by
    by_contra! no
    have r := sum_le_sum (fun b hb =>
      show deg (both B x a) b ≤ 1 from Nat.le_of_lt_succ (no b hb))
    rw [sum_const,Nat.nsmul_eq_mul,block_size h cv] at r
    omega
  obtain ⟨b,hb,rep⟩ := ex
  obtain ⟨bx,bv⟩ := mem_inter.mp hb
  have nb := mem_other.mp bx
  have ba : a ≠ b := fun e => av (e.symm ▸ bv)
  rw [n3_right] at rep
  refine ⟨b,mem_sdiff.mpr ⟨bv,?_⟩,by rwa [n3_right]⟩
  intro bu
  have mem : b ∈ U ∩ V := mem_inter.mpr ⟨bu,bv⟩
  rw [t.meet_eq h tx] at mem
  simp only [mem_insert,mem_singleton,nb,false_or] at mem
  rcases mem with rfl|rfl
  · exact av ((unique h tx nb ax ba t.zx t.zy rep t.repeat).symm ▸ t.vz)
  · have r := t.repeat
    rw [n3_right] at r
    exact av ((unique h tx nb ax ba t.yx t.zy.symm rep r).symm ▸ t.vy)

private theorem differ (h : Cover B) (ta : tight B a) {p q : Point}
    (pa : p ≠ a) (ba : b ≠ a) (bp : b ≠ p) (qa : q ≠ a) (bq : b ≠ q) (pq : p ≠ q)
    (l : 2 ≤ n3 B p a b) (r : 2 ≤ n3 B q a b) : False := by
  rw [n3_left,n3_right] at l r
  exact pq (unique h ta ba pa bp.symm qa bq.symm l r)

/-- A tight point on one side of the two blocks would need three
    different partners in the two slots on the opposite side. -/
theorem sides_high (h : Cover B) (tx : tight B x) (ty : tight B y) (tz : tight B z)
    (t : Twin B U V x y z) : U \ V ⊆ high B := by
  intro a ha
  by_contra bad
  have ta := (not_high h).mp bad
  obtain ⟨au,av⟩ := mem_sdiff.mp ha
  have ax : x ≠ a := fun e => av (e ▸ t.vx)
  have ay : y ≠ a := fun e => av (e ▸ t.vy)
  have az : z ≠ a := fun e => av (e ▸ t.vz)
  obtain ⟨p,hp,rp⟩ := promote h tx t ha
  obtain ⟨q,hq,rq⟩ := promote h ty t.rot ha
  obtain ⟨r,hr,rr⟩ := promote h tz t.rot.rot ha
  have outside {i j : Point} (hi : i ∈ V \ U) (hj : j ∈ U) : i ≠ j :=
    fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hj)
  have pq : p ≠ q := by
    rintro rfl
    exact differ h ta ax (outside hp au) (outside hp t.ux) ay (outside hp t.uy) t.yx.symm rp rq
  have pr : p ≠ r := by
    rintro rfl
    exact differ h ta ax (outside hp au) (outside hp t.ux) az (outside hp t.uz) t.zx.symm rp rr
  have qr : q ≠ r := by
    rintro rfl
    exact differ h ta ay (outside hq au) (outside hq t.uy) az (outside hq t.uz) t.zy.symm rq rr
  have sub : ({p,q,r} : Block) ⊆ V \ U :=
    insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [pq,pr]),card_pair_eq_two_iff.mpr qr,t.rev.left h tx] at c
  omega

theorem find_twin (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) :
    ∃ V y z, Twin B U V x y z := by
  obtain ⟨cl,sl⟩ := apart h tx hu
  have ex : ∃ V ∈ (rows B x).erase U, 2 ≤ share x U V := by
    by_contra! bad
    have p := sum_le_sum (fun W hw => show share x U W ≤ 1 from Nat.le_of_lt_succ (bad W hw))
    rw [sl,sum_const,Nat.nsmul_eq_mul,cl] at p
    omega
  obtain ⟨V,hv,r⟩ := ex
  obtain ⟨ne,b⟩ := mem_erase.mp hv
  obtain ⟨bu,ux⟩ := mem_rows.mp hu
  obtain ⟨bv,vx⟩ := mem_rows.mp b
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp r
  simp only [mem_inter,mem_other] at hy hz
  exact ⟨V,y,z,bu,bv,ne.symm,hy.1.1,hz.1.1,yz.symm,ux,hy.1.2,hz.1.2,vx,hy.2,hz.2⟩

theorem twin_of_repeat (e : y ≠ x) (zx : z ≠ x) (zy : z ≠ y)
    (r : 2 ≤ n3 B x y z) : ∃ U V, Twin B U V x y z := by
  obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp r
  simp only [mem_rows,mem_both] at hu hv
  exact ⟨U,V,hu.1.1,hv.1.1,ne,e,zx,zy,hu.1.2.1,hu.1.2.2,hu.2,hv.1.2.1,hv.1.2.2,hv.2⟩

end LeapsInBounds.Proofs.TripleLinks
