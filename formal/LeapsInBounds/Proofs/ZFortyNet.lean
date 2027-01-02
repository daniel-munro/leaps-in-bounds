import LeapsInBounds.Proofs.ZFortyClasses

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

abbrev F := Fin 5
abbrev Cell := F × F
abbrev Points (M : Board 40) := ↥(high M)

def Joined (M : Board 40) (x y : Points M) :=
  ∃ j ∈ high (flipBoard M), j ∈ adj M x.1 ∧ j ∈ adj M y.1

structure Axis (M : Board 40) (a : I) where
  coord : Points M → F
  label : Points M → I
  area : ∀ u, label u ∈ classOf (flipBoard M) a
  hit : ∀ u, label u ∈ adj M u.1
  agree : ∀ x y, coord x = coord y → label x = label y

theorem axis (h : Full M) (x : a ∈ low (flipBoard M)) : Nonempty (Axis M a) := by
  let L := classOf (flipBoard M) a
  let t := L.equivFinOfCardEq (low_class (reverse h) x)
  have step (u : Points M) : ∃ j : ↥L, j.val ∈ adj M u.val := by
    obtain ⟨j,mem⟩ := card_pos.mp (show 0 < (part M u.val L).card by
      rw [class_part h u.property x];decide)
    obtain ⟨v,w⟩ := mem_inter.mp mem
    exact ⟨⟨j,w⟩,v⟩
  choose f hf using step
  exact ⟨⟨fun u => t (f u), fun u => (f u).val, fun u => (f u).property,hf,
    fun _ _ eq => congrArg Subtype.val (t.injective eq)⟩⟩

theorem unique_axis (h : Full M) (t : i ∈ high M)
    (x : a ∈ part M i (low (flipBoard M))) (y : b ∈ part M i (low (flipBoard M)))
    (ne : a ≠ b) (p : Axis M a) (q : Axis M b) :
    Function.Injective (fun u => (p.coord u,q.coord u)) := by
  intro u v z
  by_contra w
  have d : u.val ≠ v.val := fun he => w (Subtype.ext he)
  have r := p.agree u v (congrArg Prod.fst z)
  have s := q.agree u v (congrArg Prod.snd z)
  have e := common_unique h d (p.hit u) (r.symm ▸ p.hit v) (q.hit u) (s.symm ▸ q.hit v)
  exact disjoint_columns h t x y ne (p.area u) (e.symm ▸ q.area u)

theorem separate_axis (h : Full M) (x : a ∈ low (flipBoard M)) (p : Axis M a)
    (u v : Points M) (d : u ≠ v) (edge : Joined M u v) : p.coord u ≠ p.coord v := by
  intro eq
  obtain ⟨j,t,l,m⟩ := edge
  have ne : u.val ≠ v.val := fun he => d (Subtype.ext he)
  have e := p.agree u v eq
  have r := common_unique h ne (p.hit u) (e.symm ▸ p.hit v) l m
  have y := class_low (reverse h) x (p.area u)
  exact (low_iff (reverse h)).mp y (r.symm ▸ t)

structure Net (M : Board 40) where
  x : Points M → F
  y : Points M → F
  z : Points M → F
  xy : Function.Injective fun u => (x u,y u)
  xz : Function.Injective fun u => (x u,z u)
  yz : Function.Injective fun u => (y u,z u)
  distinct : ∀ u v, u ≠ v → Joined M u v → x u ≠ x v ∧ y u ≠ y v ∧ z u ≠ z v

theorem net (h : Full M) : Nonempty (Net M) := by
  obtain ⟨i,t,a,x,b,y,c,z,ab,ac,bc⟩ := three h
  obtain ⟨p⟩ := axis h (mem_inter.mp x).2
  obtain ⟨q⟩ := axis h (mem_inter.mp y).2
  obtain ⟨r⟩ := axis h (mem_inter.mp z).2
  refine ⟨⟨p.coord,q.coord,r.coord,unique_axis h t x y ab p q,unique_axis h t x z ac p r,
    unique_axis h t y z bc q r,?_⟩⟩
  intro u v d e
  exact ⟨separate_axis h (mem_inter.mp x).2 p u v d e,
    separate_axis h (mem_inter.mp y).2 q u v d e,separate_axis h (mem_inter.mp z).2 r u v d e⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
