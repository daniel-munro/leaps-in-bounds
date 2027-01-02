import LeapsInBounds.Proofs.TripleMeet
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

theorem full_meet (hp : x ∈ U) (hq : x ∈ V) :
    (U ∩ V).card = share x U V + 1 := by
  rw [share,show (other x ∩ U) ∩ V = (U ∩ V).erase x by ext; simp,
    card_erase_of_mem (mem_inter.mpr ⟨hp,hq⟩)]
  have nz := card_pos.mpr ⟨x,mem_inter.mpr ⟨hp,hq⟩⟩
  omega

theorem Twin.outside (t : Twin B U V x y z) (h : Cover B) (tx : tight B x)
    (hw : W ∈ rows B x) (wu : W ≠ U) (wv : W ≠ V) : (U ∩ W).card = 2 := by
  have hu := mem_rows.mpr ⟨t.u,t.ux⟩
  have hv := mem_rows.mpr ⟨t.v,t.vx⟩
  have v := mem_erase.mpr ⟨t.ne.symm,hv⟩
  have w := mem_erase.mpr ⟨wv,mem_erase.mpr ⟨wu,hw⟩⟩
  have p := point_upper (S := ((rows B x).erase U).erase V) (m:=1) (f := share x U)
    (fun _ hz => meet h tx hu (mem_erase.mp (mem_erase.mp hz).2).2) w
  obtain ⟨c,r⟩ := apart h tx hu
  rw [← sum_erase_add _ _ v,t.rev.off h tx] at r
  rw [card_erase_of_mem v,c] at p
  have le : share x U W + 9 + 2 ≤ 12 :=
    (Nat.add_le_add_right p 2).trans r.le
  have ge := meet h tx hu hw
  rw [full_meet t.ux (mem_rows.mp hw).2]
  omega

theorem Twin.agree (t : Twin B U V x y z) (h : Cover B) (tx : tight B x)
    (hw : W ∈ both B x y) (wu : W ≠ U) (wv : W ≠ V) :
    U ∩ W = {x,y} := by
  symm
  have q := t.outside h tx (mem_rows.mp hw).1 wu wv
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_inter.mpr ⟨t.ux,(mem_both.mp hw).2.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨t.uy,(mem_both.mp hw).2.2⟩))
  rw [q,card_pair_eq_two_iff.mpr t.yx.symm]

structure Tail (B : Family) (x y : Point) (U V W T : Block) : Prop where
  w : W ∈ both B x y
  t : T ∈ both B x y
  wu : W ≠ U
  wv : W ≠ V
  tu : T ≠ U
  tv : T ≠ V
  wt : W ≠ T

theorem Tail.rev (r : Tail B x y U V W T) : Tail B x y U V T W :=
  ⟨r.t,r.w,r.tu,r.tv,r.wu,r.wv,r.wt.symm⟩
theorem Tail.swap (r : Tail B x y U V W T) : Tail B y x U V W T := by
  have alt : both B x y = both B y x := CoveringDesignCounts.swap _ _ _
  exact ⟨alt ▸ r.w,alt ▸ r.t,r.wu,r.wv,r.tu,r.tv,r.wt⟩

theorem Twin.tail (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    ∃ W T, Tail B x y U V W T := by
  have hu := mem_both.mpr ⟨t.u,t.ux,t.uy⟩
  have hv := mem_erase.mpr ⟨t.ne.symm,mem_both.mpr ⟨t.v,t.vx,t.vy⟩⟩
  have c : (((both B x y).erase U).erase V).card = 2 := by
    rw [card_erase_of_mem hv,card_erase_of_mem hu,card_both h tx t.yx]
  obtain ⟨W,m,T,n,p⟩ := one_lt_card.mp (show 1 < _ by rw [c]; decide)
  simp only [mem_erase] at m n
  exact ⟨W,T,m.2.2,n.2.2,m.2.1,m.1,n.2.1,n.1,p⟩

theorem Twin.turn (t : Twin B U V x y z) : Twin B U V x z y :=
  ⟨t.u,t.v,t.ne,t.zx,t.yx,t.zy.symm,t.ux,t.uz,t.uy,t.vx,t.vz,t.vy⟩

theorem Twin.swap (t : Twin B U V x y z) : Twin B U V y x z :=
  ⟨t.u,t.v,t.ne,t.yx.symm,t.zy,t.zx,t.uy,t.ux,t.uz,t.vy,t.vx,t.vz⟩

theorem Tail.inter (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : W ∩ T = {x,y} := by
  obtain ⟨bw,wx,wy⟩ := mem_both.mp r.w
  obtain ⟨bt,tt,ty⟩ := mem_both.mp r.t
  ext a
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨aw,at'⟩
    by_contra! bad
    have e := unique h tx t.yx bad.1 bad.2 t.zx t.zy
      (repeated bw bt r.wt wx tt wy ty aw at') t.repeat
    have p := mem_inter.mpr ⟨t.uz,e ▸ aw⟩
    rw [t.agree h tx r.w r.wu r.wv] at p
    simp [t.zx,t.zy] at p
  · rintro (rfl|rfl)
    · exact ⟨wx,tt⟩
    · exact ⟨wy,ty⟩

def rem6 (U V : Block) : Block := univ \ (U ∪ V)
def tri (U V W : Block) : Block := W ∩ rem6 U V

@[simp] theorem tri_mem : a ∈ tri U V W ↔ a ∈ W ∧ a ∉ U ∧ a ∉ V := by
  simp [tri,rem6]

theorem six (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    (rem6 U V).card = 6 := by
  have q := card_inter_add_card_union U V
  rw [t.inter_card h tx, h.1 U t.u,h.1 V t.v] at q
  rw [rem6,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem Tail.part (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : tri U V W = W \ {x,y} := by
  have u := t.agree h tx r.w r.wu r.wv
  have v := t.rev.agree h tx r.w r.wv r.wu
  ext a
  simp only [tri_mem,mem_sdiff]
  have f : a ∈ U ∧ a ∈ W ↔ a ∈ ({x,y}:Block) := by rw [← u,mem_inter]
  have g : a ∈ V ∧ a ∈ W ↔ a ∈ ({x,y}:Block) := by rw [← v,mem_inter]
  tauto

theorem Tail.three (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : (tri U V W).card = 3 := by
  obtain ⟨w,p,q⟩ := mem_both.mp r.w
  rw [r.part t h tx,card_sdiff_of_subset (insert_subset p (singleton_subset_iff.mpr q)),
    h.1 W w,card_pair_eq_two_iff.mpr t.yx.symm]

theorem Tail.recover (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : ({x,y} : Block) ∪ tri U V W = W := by
  obtain ⟨_,p,q⟩ := mem_both.mp r.w
  rw [r.part t h tx]
  exact union_sdiff_of_subset (insert_subset p (singleton_subset_iff.mpr q))

theorem Tail.separate (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : Disjoint (tri U V W) (tri U V T) := by
  rw [disjoint_left,r.part t h tx,r.rev.part t h tx]
  intro p u v
  have m := mem_inter.mpr ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp v).1⟩
  rw [r.inter t h tx] at m
  exact (mem_sdiff.mp u).2 m

theorem Tail.sum (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : tri U V W ∪ tri U V T = rem6 U V := by
  refine eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) ?_
  rw [card_union_of_disjoint (r.separate t h tx),r.three t h tx,r.rev.three t h tx,six t h tx]

theorem Tail.cross (r : Tail B x y U V W T) (s : Tail B x z U V D E) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) : 1 ≤ (tri U V W ∩ tri U V D).card := by
  have p := meet h tx (mem_rows.mp r.w).1 (mem_rows.mp s.w).1
  obtain ⟨a,m⟩ := card_pos.mp p
  simp only [mem_inter,mem_other] at m
  have ay : a ≠ y := by
    intro e
    have q : y ∈ U ∩ D := mem_inter.mpr ⟨t.uy,e ▸ m.2⟩
    rw [t.turn.agree h tx s.w s.wu s.wv] at q
    simp [t.yx,t.zy.symm] at q
  have az : a ≠ z := by
    intro e
    have q : z ∈ U ∩ W := mem_inter.mpr ⟨t.uz,e ▸ m.1.2⟩
    rw [t.agree h tx r.w r.wu r.wv] at q
    simp [t.zx,t.zy] at q
  rw [r.part t h tx,s.part t.turn h tx]
  exact card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨m.1.2,by simp [m.1.1,ay]⟩,
    mem_sdiff.mpr ⟨m.2,by simp [m.1.1,az]⟩⟩⟩

theorem parts {L P Q S : Block} (e : P ∪ Q = S) (d : Disjoint P Q)
    (l : L ⊆ S) : L ∩ P ∪ L ∩ Q = L ∧ (L ∩ P).card + (L ∩ Q).card = L.card := by
  have a : L ∩ P ∪ L ∩ Q = L := by
    rw [← inter_union_distrib_left,e,inter_eq_left.mpr l]
  exact ⟨a,by rw [← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right),a]⟩

theorem Tail.partition (r : Tail B x y U V W T) (s : Tail B x z U V D E)
    (t : Twin B U V x y z) (h : Cover B) (tx : tight B x) :
    (tri U V W ∩ tri U V D).card + (tri U V W ∩ tri U V E).card = 3 := by
  rw [(parts (s.sum t.turn h tx) (s.separate t.turn h tx)
    (show tri U V W ⊆ rem6 U V from inter_subset_right)).2,r.three t h tx]

theorem align (r : Tail B x y U V W T) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) :
    ∃ D E, Tail B x z U V D E ∧ (tri U V W ∩ tri U V D).card = 2 := by
  obtain ⟨D,E,s⟩ := t.turn.tail h tx
  have q := r.partition s t h tx
  have p := r.cross s t h tx
  have n := r.cross s.rev t h tx
  by_cases k : (tri U V W ∩ tri U V D).card = 2
  · exact ⟨D,E,s,k⟩
  · exact ⟨E,D,s.rev,by omega⟩

end LeapsInBounds.Proofs.TripleLinks
