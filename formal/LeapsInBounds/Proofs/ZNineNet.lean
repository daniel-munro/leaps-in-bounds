import LeapsInBounds.Proofs.ZNineClasses

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3900000
set_option maxRecDepth 45000

variable {M : Board 39} {i j k p a b c : I} {S T : Finset I}

abbrev F := Fin 5
abbrev G := Fin 4
abbrev Cell := G × F
abbrev Points (M : Board 39) := ↥(high M)

def Joined (M : Board 39) (x y : Points M) :=
  ∃ j ∈ high (flipBoard M), j ∈ adj M x.1 ∧ j ∈ adj M y.1

structure Axis (M : Board 39) (a : I) (r : ℕ) where
  coord : Points M → Fin r
  label : Points M → I
  area : ∀ u, label u ∈ classOf (flipBoard M) a
  hit : ∀ u, label u ∈ adj M u.1
  agree : ∀ x y, coord x = coord y → label x = label y

theorem axis {r : ℕ} (h : Full M) (x : a ∈ low (flipBoard M)) (sz : (classOf (flipBoard M) a).card ≤ r) :
    Nonempty (Axis M a r) := by
  let L := classOf (flipBoard M) a
  let g := L.equivFinOfCardEq (rfl : L.card = L.card)
  let t : ↥L → Fin r := fun z => Fin.castLE sz (g z)
  have inj : Function.Injective t := fun _ _ e => g.injective (Fin.ext (congrArg (fun v : Fin r => v.val) e))
  have step (u : Points M) : ∃ j : ↥L, j.val ∈ adj M u.val := by
    obtain ⟨j,mem⟩ := card_pos.mp (show 0 < (part M u.val L).card by
      rw [class_part h u.property x];decide)
    obtain ⟨v,w⟩ := mem_inter.mp mem
    exact ⟨⟨j,w⟩,v⟩
  choose f hf using step
  exact ⟨⟨fun u => t (f u), fun u => (f u).val, fun u => (f u).property,hf,
    fun _ _ eq => congrArg Subtype.val (inj eq)⟩⟩

theorem unique_axis {r s : ℕ} (h : Full M) (t : i ∈ high M)
    (x : a ∈ part M i (low (flipBoard M))) (y : b ∈ part M i (low (flipBoard M)))
    (ne : a ≠ b) (p : Axis M a r) (q : Axis M b s) :
    Function.Injective (fun u => (p.coord u,q.coord u)) := by
  intro u v z
  by_contra w
  have d : u.val ≠ v.val := fun he => w (Subtype.ext he)
  have r := p.agree u v (congrArg Prod.fst z)
  have s := q.agree u v (congrArg Prod.snd z)
  have e := common_unique h d (p.hit u) (r.symm ▸ p.hit v) (q.hit u) (s.symm ▸ q.hit v)
  exact disjoint_columns h t x y ne (p.area u) (e.symm ▸ q.area u)

theorem separate_axis {r : ℕ} (h : Full M) (x : a ∈ low (flipBoard M)) (p : Axis M a r)
    (u v : Points M) (d : u ≠ v) (edge : Joined M u v) : p.coord u ≠ p.coord v := by
  intro eq
  obtain ⟨j,t,l,m⟩ := edge
  have ne : u.val ≠ v.val := fun he => d (Subtype.ext he)
  have e := p.agree u v eq
  have r := common_unique h ne (p.hit u) (e.symm ▸ p.hit v) l m
  have y := class_low (reverse h) x (p.area u)
  exact (low_iff (reverse h)).mp y (r.symm ▸ t)

structure Net (M : Board 39) where
  x : Points M → G
  y : Points M → F
  z : Points M → F
  w : Points M → F
  xy : Function.Injective fun u => (x u,y u)
  xz : Function.Injective fun u => (x u,z u)
  xw : Function.Injective fun u => (x u,w u)
  yz : Function.Injective fun u => (y u,z u)
  yw : Function.Injective fun u => (y u,w u)
  zw : Function.Injective fun u => (z u,w u)
  distinct : ∀ u v, u ≠ v → Joined M u v →
    x u ≠ x v ∧ y u ≠ y v ∧ z u ≠ z v ∧ w u ≠ w v

theorem net (h : Full M) : Nonempty (Net M) := by
  obtain ⟨i,t,a,x,b,y,c,z,d,w,sz,ab,ac,ad,bc,bd,cd⟩ := four h
  obtain ⟨p⟩ := axis h (mem_inter.mp x).2 sz
  obtain ⟨q⟩ := axis h (mem_inter.mp y).2 (low_class (reverse h) (mem_inter.mp y).2)
  obtain ⟨r⟩ := axis h (mem_inter.mp z).2 (low_class (reverse h) (mem_inter.mp z).2)
  obtain ⟨s⟩ := axis h (mem_inter.mp w).2 (low_class (reverse h) (mem_inter.mp w).2)
  refine ⟨⟨p.coord,q.coord,r.coord,s.coord,unique_axis h t x y ab p q,unique_axis h t x z ac p r,
    unique_axis h t x w ad p s,unique_axis h t y z bc q r,unique_axis h t y w bd q s,
    unique_axis h t z w cd r s,?_⟩⟩
  intro u v m e
  exact ⟨separate_axis h (mem_inter.mp x).2 p u v m e,
    separate_axis h (mem_inter.mp y).2 q u v m e,separate_axis h (mem_inter.mp z).2 r u v m e,
    separate_axis h (mem_inter.mp w).2 s u v m e⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
