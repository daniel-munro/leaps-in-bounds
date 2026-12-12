module

public import LeapsInBounds.Proofs.U13.Six

/-!
# Choosing a degree-five center

If no vertex has six neighbors, the high vertices cannot each see two
low ones. Otherwise the neighborhood of a degree-six vertex has two high
vertices and four low ones. The six remaining points all have degree five.
One of them sees exactly one of the two high vertices on the ring.
-/

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

variable {s : Finset Plane} {o : Plane}

private theorem weight_of_few (h : Counter s) (five : (near o s).card = 5)
    (few : ((near o s).filter (fun x => (near x s).card = 4)).card ≤ 1) :
    24 ≤ ∑ x ∈ near o s, (near x s).card := by
  have lower := sum_le_sum (s := near o s) (fun x hx =>
    show 5 ≤ (near x s).card + if (near x s).card = 4 then 1 else 0 by
      have := h.lower x (near_subset o s hx)
      split <;> omega)
  rw [card_filter] at few
  simp only [sum_const, smul_eq_mul, sum_add_distrib, five] at lower
  omega

private theorem from_five (h : Counter s) (cap : ∀ x ∈ s, (near x s).card ≤ 5) :
    ∃ o, Good s o := by
  let l := s.filter (fun x => (near x s).card = 4)
  let t := s \ l
  have lm {x : Plane} : x ∈ l ↔ x ∈ s ∧ (near x s).card = 4 := mem_filter
  have tm {x : Plane} : x ∈ t ↔ x ∈ s ∧ x ∉ l := mem_sdiff
  have sub : l ⊆ s := filter_subset _ _
  have union : l ∪ t = s := by rw [union_comm]; exact sdiff_union_of_subset sub
  have dis : Disjoint l t := disjoint_left.mpr fun _ hl ht => (tm.mp ht).2 hl
  have sizes : l.card + t.card = 13 := by rw [← card_union_of_disjoint dis,union,h.size]
  have high (x : Plane) (hx : x ∈ t) : (near x s).card = 5 := by
    obtain ⟨xs,xl⟩ := tm.mp hx
    have := cap x xs
    have := h.lower x xs
    have ne : (near x s).card ≠ 4 := fun e => xl (lm.mpr ⟨xs,e⟩)
    omega
  have lows : (∑ x ∈ l, (near x s).card) = l.card * 4 :=
    U11.exact_links (fun _ hx => (lm.mp hx).2)
  have highs : (∑ x ∈ t, (near x s).card) = t.card * 5 := U11.exact_links high
  have deg : (∑ x ∈ l ∪ t, (near x s).card) = 2*unitPairs s := by rw [union,degree_sum]
  rw [sum_union dis,lows,highs] at deg
  have ex : ∃ o ∈ t, (near o l).card ≤ 1 := by
    by_contra! contra
    have bound : 2*t.card ≤ ∑ x ∈ t, (near x l).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := t) (fun x hx =>
        show 2 ≤ (near x l).card from contra x hx)
    rw [cross_sum] at bound
    have rev := sum_le_sum (s := l) (fun x _ =>
      show (near x t).card ≤ (near x s).card from card_le_card (fun y hy =>
        mem_near.mpr ⟨(tm.mp (mem_near.mp hy).1).1,(mem_near.mp hy).2⟩))
    have := h.edges
    omega
  obtain ⟨o,ot,small⟩ := ex
  have eq : (near o s).filter (fun x => (near x s).card = 4) = near o l := by
    ext x; simp only [mem_filter,mem_near,lm]; grind
  refine ⟨o,h,(tm.mp ot).1,high o ot,weight_of_few h (high o ot) (by rwa [eq]),
    fun x hx => cap x (near_subset o s hx),?_⟩
  intro x hx big
  have := cap x (mem_outside.mp hx).1.2
  omega

private theorem from_six (h : Counter s) (ho : o ∈ s) (hd : 6 ≤ (near o s).card) :
    ∃ y, Good s y := by
  obtain ⟨size,four,cap,double⟩ := six_local h ho hd
  let n := near o s
  let t := outside s o
  let l := n.filter (fun x => (near x s).card = 4)
  let p := n \ l
  have nt : n ⊆ s := near_subset o s
  have no : o ∉ n := not_self_near o s
  have sub : n ⊆ s.erase o := fun x hx => mem_erase.mpr ⟨fun e => no (e ▸ hx),nt hx⟩
  have un : n ∪ t = s.erase o := by rw [union_comm]; exact sdiff_union_of_subset sub
  have dis : Disjoint n t := disjoint_left.mpr fun _ hn ht => (mem_sdiff.mp ht).2 hn
  have tc : t.card = 6 := by
    rw [show t = s.erase o \ n from rfl,card_sdiff_of_subset sub,card_erase_of_mem ho,h.size]
    change n.card = 6 at size
    omega
  have ns : n.card = 6 := size
  have ls : l.card = 4 := four
  have lm {x : Plane} : x ∈ l ↔ x ∈ n ∧ (near x s).card = 4 := mem_filter
  have pm {x : Plane} : x ∈ p ↔ x ∈ n ∧ x ∉ l := mem_sdiff
  have lp : Disjoint l p := disjoint_left.mpr fun _ hx hy => (pm.mp hy).2 hx
  have unlp : l ∪ p = n := by rw [union_comm]; exact sdiff_union_of_subset (filter_subset _ _)
  have pc : p.card = 2 := by rw [show p = n \ l from rfl,card_sdiff_of_subset (filter_subset _ _),ns,ls]
  have high (x : Plane) (hx : x ∈ p) : (near x s).card = 5 := by
    obtain ⟨xn,xl⟩ := pm.mp hx
    have := cap x xn
    have := h.lower x (nt xn)
    have ne : (near x s).card ≠ 4 := fun e => xl (lm.mpr ⟨xn,e⟩)
    omega
  have split (x : Plane) : (near x s).card =
      (if dist x o = 1 then 1 else 0) + ((near x n).card + (near x t).card) := by
    have out : o ∉ n ∪ t := by simp [un]
    calc
      _ = (near x (insert o (n ∪ t))).card := by rw [un,insert_erase ho]
      _ = _ := by rw [near_insert_card _ _ _ out,near_union _ dis]
  have complete : insert o (n ∪ t) = s := by rw [un,insert_erase ho]
  have ts (x : Plane) (hx : x ∈ t) : x ∈ s := (mem_outside.mp hx).1.2
  have full (x : Plane) (hx : x ∈ t) : (near x n).card = 2 := double x hx
  obtain ⟨a,b,ab,pp⟩ := card_eq_two.mp pc
  have ap : a ∈ p := by rw [pp]; simp
  have bp : b ∈ p := by rw [pp]; simp
  have an := (pm.mp ap).1
  have bn := (pm.mp bp).1
  have nc (x : Plane) (hx : x ∈ n) : dist x o = 1 := (dist_comm _ _).trans (mem_near.mp hx).2
  have shared : (near b (near a t)).card ≤ 1 := by
    have bound := common_bound (o := a) (x := b) (n := insert o (near a t)) ab.symm
      (fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact (mem_near.mp an).2
        · exact (dist_comm _ _).trans (mem_near.mp hz).2)
    have out : o ∉ near a t := fun z => (mem_outside.mp (mem_near.mp z).1).1.1 rfl
    rw [near_insert_card _ _ _ out,ite_eq_left (nc b bn)] at bound
    omega
  have lowT : (t.filter (fun x => (near x s).card = 4)).card ≤ 1 := by
    refine le_trans (card_le_card ?_) shared
    intro x hx
    obtain ⟨xt,lo⟩ := mem_filter.mp hx
    have eq : near x n = p := by
      apply eq_of_subset_of_card_le _ (by rw [full x xt,pc])
      intro y hy
      obtain ⟨yn,xy⟩ := mem_near.mp hy
      exact pm.mpr ⟨yn, fun yl => h.independent x (ts x xt) y (nt yn) lo (lm.mp yl).2 xy⟩
    rw [← eq] at ap bp
    exact mem_near.mpr ⟨mem_near.mpr ⟨xt,(dist_comm _ _).trans (mem_near.mp ap).2⟩,
      (dist_comm _ _).trans (mem_near.mp bp).2⟩
  have maxT (x : Plane) (hx : x ∈ t) : (near x s).card ≤ 5 := by
    by_contra! big
    have four' := (six_local h (ts x hx) big).2.1
    have sub' : (near x s).filter (fun z => (near z s).card = 4) ⊆
        near x n ∪ t.filter (fun z => (near z s).card = 4) := by
      intro z hz
      obtain ⟨hz,z4⟩ := mem_filter.mp hz
      obtain ⟨zs,xz⟩ := mem_near.mp hz
      rw [← complete] at zs
      rcases mem_insert.mp zs with rfl | zu
      · change (near z s).card = 6 at size; omega
      rcases mem_union.mp zu with zn | zt
      · exact mem_union.mpr (Or.inl (mem_near.mpr ⟨zn,xz⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨zt,z4⟩))
    have := (card_le_card sub').trans (card_union_le _ _)
    have := full x hx
    omega
  have highT (x : Plane) (hx : x ∈ t) : (near x s).card = 5 := by
    have deg : (near o s).card + ((∑ z ∈ n, (near z s).card) +
        ∑ z ∈ t, (near z s).card) = 2*unitPairs s := by
      calc
        _ = ∑ z ∈ insert o (n ∪ t), (near z s).card := by
          rw [sum_insert (by simp [un]),sum_union dis]
        _ = _ := by rw [complete,degree_sum]
    have lsum : (∑ z ∈ l, (near z s).card) = l.card * 4 := U11.exact_links (fun _ hz => (lm.mp hz).2)
    have psum : (∑ z ∈ p, (near z s).card) = p.card * 5 := U11.exact_links high
    rw [← unlp, sum_union lp,lsum,psum,ls,pc] at deg
    by_contra hne
    have lt := lt_of_le_of_ne (maxT x hx) hne
    have strict := Finset.sum_lt_sum (s := t) (f := fun z => (near z s).card)
      (g := fun _ => 5) maxT ⟨x,hx,lt⟩
    have small : (∑ z ∈ t, (near z s).card) < 30 := by simpa [tc] using strict
    have := h.edges
    omega
  have two : 2 ≤ (near a t).card := by
    have q := high a ap
    rw [split,ite_eq_left (nc a an)] at q
    have := common_bound (x := a) (o := o) (fun e => no (e ▸ an)) nc
    omega
  obtain ⟨y,ya,yb⟩ := Set.not_subset.mp (show ¬ (↑(near a t) : Set Plane) ⊆ ↑(near b (near a t)) by
    exact fun e => by have := card_le_card (show near a t ⊆ near b (near a t) from e); omega)
  have yt : y ∈ t := (mem_near.mp ya).1
  have yb' : dist b y ≠ 1 := fun e => yb (mem_near.mpr ⟨ya,e⟩)
  have ay : a ∈ near y n := mem_near.mpr ⟨an,(dist_comm _ _).trans (mem_near.mp ya).2⟩
  have erased : ((near y n).erase a).card = 1 := by rw [card_erase_of_mem ay,full y yt]
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < ((near y n).erase a).card)
  obtain ⟨va,vn⟩ := mem_erase.mp hv
  obtain ⟨vn',yv⟩ := mem_near.mp vn
  have vl : v ∈ l := by
    by_contra bad
    have vp := pm.mpr ⟨vn',bad⟩
    rw [pp,mem_insert,mem_singleton] at vp
    rcases vp with eq | eq
    · exact va eq
    · subst v; exact yb' ((dist_comm _ _).trans yv)
  have allNei (x : Plane) (hx : x ∈ near y s) : x ∈ n ∪ t := by
    rw [un]
    exact mem_erase.mpr ⟨fun e => (mem_outside.mp yt).2 (by
      subst x; exact (dist_comm _ _).trans (mem_near.mp hx).2),(mem_near.mp hx).1⟩
  have few : ((near y s).filter (fun z => (near z s).card = 4)).card ≤ 1 := by
    refine le_trans (card_le_card ?_) erased.le
    intro x hx
    obtain ⟨hy,h4⟩ := mem_filter.mp hx
    rcases mem_union.mp (allNei x hy) with xn | xt
    · have xa : x ≠ a := by intro e; subst x; have := high a ap; omega
      exact mem_erase.mpr ⟨xa,mem_near.mpr ⟨xn,(mem_near.mp hy).2⟩⟩
    · have := highT x xt; omega
  refine ⟨y,h,ts y yt,highT y yt,weight_of_few h (highT y yt) few,?_,?_⟩
  · intro x hx
    rcases mem_union.mp (allNei x hx) with xn | xt
    · exact cap x xn
    · exact maxT x xt
  · intro x hx big
    have xs := (mem_outside.mp hx).1.2
    rw [← complete] at xs
    rcases mem_insert.mp xs with eq | xu
    · subst x
      have flip : near o (near y s) = near y n := by
        ext z; simp only [mem_near,n]; grind
      rw [flip]
      exact ⟨full y yt, v, vn, (lm.mp vl).2⟩
    rcases mem_union.mp xu with xn | xt
    · have := cap x xn; omega
    · have := maxT x xt; omega

public theorem good_exists {s : Finset Plane} (h : Counter s) : ∃ o, Good s o := by
  by_cases large : ∃ o ∈ s, 6 ≤ (near o s).card
  · obtain ⟨o,ho,hd⟩ := large
    exact from_six h ho hd
  · push Not at large
    exact from_five h fun x hx => Nat.le_of_lt_succ (large x hx)

end LeapsInBounds.Proofs.U13
