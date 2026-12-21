module

public import LeapsInBounds.Proofs.B315.Elementary

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 2500000

/-! Basic counting lemmas at order 34. -/
section

abbrev V := Fin 34
abbrev M := V → V → ℤ
abbrev Avoid (A : M) := Avoiding 2 14 A
def mass (A : M) := ∑ i, deg A i
def Full (A : M) (i j : V) := A i j = 1 ∧ common A i j = 2
def HighEdge (A : M) := ∃ i j, Full A i j ∧ deg A i = 12 ∧ deg A j = 12
def Tile (A : M) := ∃ i j k, Full A i j ∧ A i k = 1 ∧ A j k = 1 ∧
    deg A i = 12 ∧ deg A j = 12 ∧ deg A k = 12
structure Range (A : M) : Prop where
  low : ∀ v, 9 ≤ deg A v
  high : ∀ v, deg A v ≤ 13
  upper : mass A ≤ 414
  nine : ∀ v, deg A v = 9 → mass A ≤ 408

variable {A : M} (h : Avoid A)
include h

theorem rev {i j : V} {c : ℤ} (e : A i j = c) : A j i = c :=
  (h.symm j i).trans e

theorem flipFull {i j : V} (e : Full A i j) : Full A j i :=
  ⟨rev h e.1, (Edge.comm h j i).trans e.2⟩

theorem blueBound {i j : V} (ne : i ≠ j) (e : A i j = 0) :
    common A i j ≤ deg A i + deg A j - 18 := by
  have q := blue_pair_red_common (A := A) 2 14 i j ne e
  have := deficit_nonnegative h i j
  norm_num at q
  omega

theorem triangleBound {i j k : V} (a : A i j = 1) (b : A i k = 1) (c : A j k = 1) :
    deg A i + deg A j + deg A k ≤ 34 + common A i j + common A i k + common A j k := by
  have t := triangle_neighborhoods h a b c
  norm_num at t
  omega

/-- Partition ordered red triangles according to the position of the least vertex.
This is the counting argument used for the order-25 instance in BookRamsey39. -/
theorem triangles : (3 : ℤ) ∣ tripleSum (tri A) := by
  let f (x y z : V) := if x < y ∧ x < z then tri A x y z else 0
  have partition (i j k : V) :
      tri A i j k = f i j k + f j i k + f k i j := by
    by_cases ij : i = j
    · subst j
      simp [f, tri, h.loopless]
    by_cases ik : i = k
    · subst k
      simp [f, tri, h.loopless]
    by_cases jk : j = k
    · subst k
      simp [f, tri, h.loopless]
    have eq1 := tri_swap h i j k
    have eq2 := (tri_last h i j k).trans (tri_swap h i k j)
    unfold f
    rw [← eq1, ← eq2]
    have least : (i < j ∧ i < k) ∨ (j < i ∧ j < k) ∨ (k < i ∧ k < j) := by
      rcases lt_or_gt_of_ne ij with e|e
      · rcases lt_or_gt_of_ne ik with d|d
        · exact .inl ⟨e,d⟩
        exact .inr (.inr ⟨d,d.trans e⟩)
      rcases lt_or_gt_of_ne jk with d|d
      · exact .inr (.inl ⟨e,d⟩)
      exact .inr (.inr ⟨d.trans e,d⟩)
    rcases least with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      simp [a,b,not_lt_of_gt a,not_lt_of_gt b]
  have sums : tripleSum (tri A) =
      tripleSum f + tripleSum (fun i j k => f j i k) + tripleSum (fun i j k => f k i j) := by
    unfold tripleSum
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => partition i j k
  have turn : tripleSum (fun i j k => f k i j) = tripleSum f :=
    (triple_second_third (fun i j k => f j i k)).trans (triple_first_second f)
  rw [triple_first_second f, turn] at sums
  exact ⟨tripleSum f, by omega⟩

theorem mass_low : 376 ≤ mass A := by
  have parity : ∃ z, mass A = 2 * z := even_double_sum A h.symm h.loopless
  have bd (i : V) : beta 34 2 14 (deg A i) ≤ 21 * deg A i - 231 := by
    have q := sq_nonneg (deg A i - 11)
    norm_num [beta]
    nlinarith only [q]
  have s := sum_le_sum (s := univ) fun i _ => bd i
  rw [← global_deficit_sum 2 14 h.symm,sum_sub_distrib,← mul_sum] at s
  norm_num at s
  change (∑ i, rowDeficit 2 14 A i) ≤ 21 * mass A - 7854 at s
  by_contra! small
  obtain ⟨z,hz⟩ := parity
  have nn : 0 ≤ ∑ i, rowDeficit 2 14 A i :=
    sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  have tight : mass A = 374 := by omega
  have all : ∀ i j, deficit 2 14 A i j = 0 := by
    intro i j
    have a := single_le_sum (s := univ) (f := rowDeficit 2 14 A)
      (fun t _ => row_deficit_nonnegative h t) (mem_univ i)
    have b := single_le_sum (s := univ) (f := deficit 2 14 A i)
      (fun t _ => deficit_nonnegative h i t) (mem_univ j)
    change deficit 2 14 A i j ≤ rowDeficit 2 14 A i at b
    have := deficit_nonnegative h i j
    omega
  have tt : tripleSum (tri A) = 2 * mass A := by
    unfold tripleSum mass deg
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [tri_row h]
    rcases h.binary i j with e|e
    · simp [e]
    simp [red_common h i j e,all,e]
  obtain ⟨k,hk⟩ := triangles h
  omega

theorem fullOfPages {a b x y : V} (e : A a b = 1) (p : A a x = 1) (q : A b x = 1)
    (r : A a y = 1) (s : A b y = 1) (ne : x ≠ y) : Full A a b := by
  have sub : ({x,y} : Finset V) ⊆ redCommon A a b :=
    insert_subset (mem_redCommon.mpr ⟨p,q⟩) (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨r,s⟩))
  have u := card_le_card sub
  rw [card_pair ne] at u
  have := card_redCommon h a b
  have := h.red_cap a b e
  exact ⟨e,by omega⟩

theorem otherPage {a b x : V} (e : Full A a b) (p : A a x = 1) (q : A b x = 1) :
    ∃ y, x ≠ y ∧ A a y = 1 ∧ A b y = 1 ∧ redCommon A a b = {x,y} := by
  have c := card_redCommon h a b
  have f := e.2
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < (redCommon A a b).card by omega) x
  have k := mem_redCommon.mp hy
  refine ⟨y, ne.symm, k.1, k.2, ?_⟩
  exact Eq.symm (eq_of_subset_of_card_le
    (insert_subset (mem_redCommon.mpr ⟨p,q⟩) (singleton_subset_iff.mpr hy))
    (by rw [card_pair ne.symm]; omega))

theorem full_sum (lo : ∀ i, 9 ≤ deg A i) {a b : V} (e : Full A a b) :
    deg A a + deg A b ≤ 24 := by
  have c := card_redCommon h a b
  have f := e.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (redCommon A a b).card by omega)
  obtain ⟨p,q⟩ := mem_redCommon.mp hx
  obtain ⟨y,ne,r,s,_⟩ := otherPage h e p q
  rcases h.binary x y with bl|red
  · have t := Edge.diamond h e.1 p q r s ne bl
    have u := sum_nonneg (s := univ) fun z _ => Edge.miss_nn A a b x y z
    have := h.red_cap a x p
    have := h.red_cap b x q
    have := h.red_cap a y r
    have := h.red_cap b y s
    omega
  have t := k4_deg h e.1 p r q s red
  have := lo x
  have := lo y
  norm_num at t
  omega
end

/-! Full red edges of endpoint degree sum 24. -/
section

structure Ridge (A : M) (a b x y : V) : Prop where
  ab : Full A a b
  ax : Full A a x
  bx : Full A b x
  ay : Full A a y
  by' : Full A b y
  sum : deg A a + deg A b = 24
  ne : x ≠ y
  blue : A x y = 0
  eq : common A x y = deg A x + deg A y - 18
  cover : ∀ z, A a z = 0 → A b z = 0 → A x z = 0 → A y z = 1

abbrev Hole (A : M) (a b c : V) := blueNeighbors A c ∩ blueCommon A a b

variable {A : M} {a b x y s z : V} (h : Avoid A)
include h

theorem ridge (e : Full A a b) (p : A a x = 1) (q : A b x = 1)
    (r : A a y = 1) (t : A b y = 1) (ne : x ≠ y) (bl : A x y = 0)
    (d : deg A a + deg A b = 24) : Ridge A a b x y := by
  have u := refined h e.1 p q r t ne bl
  have nn := sum_nonneg (s := univ) fun z _ => miss_nn A a b x y z
  have := deficit_nonnegative h x y
  have := e.2
  have := h.red_cap a x p
  have := h.red_cap b x q
  have := h.red_cap a y r
  have := h.red_cap b y t
  have near := blue_pair_red_common (A := A) 2 14 x y ne bl
  norm_num at near
  refine ⟨e, ⟨p,by omega⟩, ⟨q,by omega⟩, ⟨r,by omega⟩, ⟨t,by omega⟩, d, ne, bl,
    by omega, ?_⟩
  intro z az bz xz
  apply (h.binary y z).resolve_left
  intro yz
  have m := single_le_sum (s := univ) (f := miss A a b x y)
    (fun v _ => miss_nn A a b x y v) (mem_univ z)
  rw [show miss A a b x y z = 1 by simp [miss,az,bz,xz,yz]] at m
  omega

theorem Ridge.reverse (g : Ridge A a b x y) : Ridge A b a x y :=
  ⟨flipFull h g.ab, g.bx, g.ax, g.by', g.ay, (add_comm _ _).trans g.sum,
    g.ne,g.blue,g.eq,fun z bz az => g.cover z az bz⟩

theorem Ridge.swap (g : Ridge A a b x y) : Ridge A a b y x :=
  ridge h g.ab g.ay.1 g.by'.1 g.ax.1 g.bx.1 g.ne.symm (rev h g.blue) g.sum

theorem onlyPages (e : Full A a b) (ax : A a x = 1) (bx : A b x = 1)
    (ay : A a y = 1) (by' : A b y = 1) (ne : x ≠ y)
    (az : A a z = 1) (bz : A b z = 1) : z = x ∨ z = y := by
  have n := card_redCommon h a b
  have := e.2
  have eq : redCommon A a b = {x,y} :=
    Eq.symm (eq_of_subset_of_card_le
      (insert_subset (mem_redCommon.mpr ⟨ax,bx⟩)
        (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨ay,by'⟩)))
      (by rw [card_pair ne]; omega))
  have j : z ∈ redCommon A a b := mem_redCommon.mpr ⟨az,bz⟩
  simpa [eq] using j

theorem Ridge.noThree (g : Ridge A a b x y)
    (az : A a z = 1) (bz : A b z = 1) (yz : A y z = 1) : False := by
  rcases onlyPages h g.ab g.ax.1 g.bx.1 g.ay.1 g.by'.1 g.ne az bz with rfl|rfl
  · exact absurd ((rev h g.blue).symm.trans yz) (by decide)
  exact red_ne h yz rfl

theorem Ridge.holes (g : Ridge A a b x y) :
    ((Hole A a b y).card : ℤ) = 16 - deg A y := by
  have empty : (redNeighbors A y ∩ redCommon A a b).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨yz,ab⟩ := mem_inter.mp hz
    exact g.noThree h (mem_redCommon.mp ab).1 (mem_redCommon.mp ab).2
      (mem_redNeighbors.mp yz)
  have tri := triangle_neighborhoods h g.ab.1 g.ay.1 g.by'.1
  rw [empty,g.ab.2,g.ay.2,g.by'.2] at tri
  unfold Hole
  have := g.sum
  omega

theorem ridgeOfThree (lo : ∀ i, 9 ≤ deg A i) (e : Full A a b)
    (ax : A a x = 1) (bx : A b x = 1)
    (sum : deg A a + deg A b = 24) (dx : 10 ≤ deg A x) :
    ∃ y, Ridge A a b x y := by
  obtain ⟨y,ne,ay,by',_⟩ := otherPage h e ax bx
  refine ⟨y,ridge h e ax bx ay by' ne ?_ sum⟩
  apply (h.binary x y).resolve_right
  intro xy
  have := k4_deg h e.1 ax ay bx by' xy
  have := lo y
  norm_num at *
  omega

theorem Ridge.further (g : Ridge A a b x y) :
    ∃ s, s ≠ b ∧ A a s = 1 ∧ A y s = 1 ∧ A b s = 0 ∧ x ≠ s := by
  obtain ⟨s,ne,az,yz,_⟩ := otherPage h g.ay g.ab.1 (rev h g.by'.1)
  refine ⟨s,ne.symm,az,yz,(h.binary b s).resolve_right (fun bz =>
    g.noThree h az bz yz), ?_⟩
  exact fun e => by subst s; have := rev h g.blue; omega

end

/-! The other page across one side of a tight diamond. -/
section

variable {A : M} {a b x y s : V} (h : Avoid A)
include h

theorem Ridge.charge (g : Ridge A a b x y) (sa : A a s = 1) :
    17 - deg A y ≤ common A x s + (∑ z, miss A a y b s z) ∧
    (17 - deg A y = common A x s + (∑ z, miss A a y b s z) →
      ∀ z, A x z = 1 → A s z = 1 → z = a ∨ z ∈ Hole A a b y) := by
  have point (z : V) : ind (Hole A a b y) z + (if z = a then 1 else 0) ≤
      ind (redCommon A x s) z + miss A a y b s z := by
    have nn := miss_nn A a y b s z
    by_cases za : z = a
    · subst z
      have no : a ∉ Hole A a b y := fun r => ((mem_blueCommon.mp (mem_inter.mp r).2).1.1) rfl
      simp [ind,no,rev h g.ax.1,rev h sa]
      exact nn
    rw [ite_eq_right za]
    by_cases hz : z ∈ Hole A a b y
    · obtain ⟨hy,hp⟩ := mem_inter.mp hz
      have yz := (mem_blueNeighbors.mp hy).2
      obtain ⟨⟨_,az⟩,⟨_,bz⟩⟩ := mem_blueCommon.mp hp
      have xz := g.swap h |>.cover z az bz yz
      rcases h.binary s z with sz|sz
      · simp [ind,hz,miss,az,bz,yz,sz]
      simp [ind,hz,xz,sz]
      exact nn
    rw [ind,ite_eq_right hz,add_zero]
    unfold ind
    split <;> omega
  let L (z : V) := ind (Hole A a b y) z + (if z = a then 1 else 0)
  let R (z : V) := ind (redCommon A x s) z + miss A a y b s z
  have ls : ∑ z, L z = 17 - deg A y := by
    simp only [L,sum_add_distrib,sum_ind,sum_ite_eq',mem_univ,ite_true,g.holes h]
    ring
  have rs : ∑ z, R z = common A x s + ∑ z, miss A a y b s z := by
    simp only [R,sum_add_distrib,sum_ind,card_redCommon h]
  rw [← ls,← rs]
  refine ⟨sum_le_sum fun z _ => point z,?_⟩
  intro eq z xz sz
  have u := (sum_eq_sum_iff_of_le (s := univ) (fun w _ => point w)).mp eq z (mem_univ z)
  have nn := miss_nn A a y b s z
  by_contra! no
  simp [ind,no.1,no.2,xz,sz] at u
  omega

theorem Ridge.estimate (g : Ridge A a b x y) (da : deg A a = 12)
    (ne : s ≠ b) (sa : A a s = 1) (sy : A y s = 1) (bs : A b s = 0) (xs : x ≠ s) :
    A x s = 0 ∧ 23 + (2-common A a s) + (2-common A y s) ≤ deg A x + deg A s ∧
    (deg A x + deg A s = 23 → Full A a s ∧ Full A y s ∧
      common A b s = deg A b + deg A s - 18 ∧
      (∑ z, miss A a y b s z) = 12 - deg A y ∧
      ∀ z, A x z = 1 → A s z = 1 → z = a ∨ z ∈ Hole A a b y) := by
  have u := refined h g.ay.1 g.ab.1 (rev h g.by'.1) sa sy ne.symm bs
  rw [g.ay.2,g.ab.2,comm h y b,g.by'.2] at u
  have v := deficit_nonnegative h b s
  have as' := h.red_cap a s sa
  have ys := h.red_cap y s sy
  obtain ⟨q,w⟩ := g.charge h sa
  have bl := (h.binary x s).resolve_right (fun red => by
    have := h.red_cap x s red
    omega)
  have up := blueBound h xs bl
  have near := blue_pair_red_common (A := A) 2 14 b s ne.symm bs
  norm_num at near
  refine ⟨bl,by omega,?_⟩
  intro small
  exact ⟨⟨sa,by omega⟩,⟨sy,by omega⟩,by omega,by omega,w (by omega)⟩

theorem Ridge.pageLower (g : Ridge A a b x y) (bounds : Range A) (da : deg A a = 12) :
    11 ≤ deg A x := by
  obtain ⟨s,ne,p,q,bs,xs⟩ := g.further h
  obtain ⟨_,sum,_⟩ := g.estimate h da ne p q bs xs
  have := h.red_cap a s p
  have := h.red_cap y s q
  have := bounds.high s
  by_cases f : common A a s = 2
  · have := full_sum h bounds.low (a := a) (b := s) ⟨p,f⟩
    omega
  omega

theorem Ridge.next (g : Ridge A a b x y) (bounds : Range A) (da : deg A a = 12)
    (dx : deg A x = 11) (dy : deg A y = 11)
    (ne : s ≠ b) (sa : A a s = 1) (sy : A y s = 1) :
    A b s = 0 ∧ A x s = 0 ∧ deg A s = 12 ∧ Full A a s ∧ Full A y s ∧
      common A b s = 6 ∧ (∑ z, miss A a y b s z) = 1 ∧
      ∀ z, A x z = 1 → A s z = 1 → z = a ∨ z ∈ Hole A a b y := by
  have bs := (h.binary b s).resolve_right (fun bz => g.noThree h sa bz sy)
  have xs : x ≠ s := fun e => by subst s; have := rev h g.blue; omega
  obtain ⟨bl,su,q⟩ := g.estimate h da ne sa sy bs xs
  have := h.red_cap a s sa
  have := h.red_cap y s sy
  have := bounds.high s
  have ds : deg A s = 12 := by
    by_cases f : common A a s = 2
    · have := full_sum h bounds.low (a := a) (b := s) ⟨sa,f⟩
      omega
    have ds : deg A s = 13 := by omega
    have ys : Full A y s := ⟨sy,by omega⟩
    obtain ⟨z,r⟩ := ridgeOfThree h bounds.low ys (rev h g.ay.1) (rev h sa) (by omega) (by omega)
    exact False.elim (f (flipFull h r.bx).2)
  obtain ⟨as',ys,bs',n,r⟩ := q (by omega)
  have := g.sum
  exact ⟨bs,bl,ds,as',ys,by omega,by omega,r⟩

end

end LeapsInBounds.Proofs.B315
