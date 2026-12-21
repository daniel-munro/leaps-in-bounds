module

public import LeapsInBounds.Proofs.B315.Strips

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 2500000

/-! The three parts of the vertex set and the pages of the active edges. -/
namespace Strip
variable {A : M} {u v x y z : V} (q : Quiet A) (s : Strip A)

def block (s : Strip A) (i : ℕ) : Finset V := {(s.p i).a,(s.p i).b}
def H (s : Strip A) := (range 8).biUnion s.block
noncomputable def R (s : Strip A) := (s.H ∪ s.L)ᶜ

theorem memB (i : ℕ) : u ∈ s.block i ↔ (s.p i).has u := by simp [block,Duo.has]
theorem memH : u ∈ s.H ↔ ∃ i < 8, (s.p i).has u := by simp [H,s.memB]
theorem memR : u ∈ s.R ↔ u ∉ s.H ∧ u ∉ s.L := by simp [R]

include q

theorem splitH : (↑(range 8) : Set ℕ).PairwiseDisjoint s.block := by
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ a b =>
    s.separate q (mem_range.mp hi) (mem_range.mp hj) ne
      ((s.memB i).mp a) ((s.memB j).mp b) rfl

theorem sumH (f : V → ℤ) :
    ∑ u ∈ s.H, f u = ∑ i ∈ range 8, (f (s.p i).a + f (s.p i).b) := by
  rw [H,sum_biUnion (s.splitH q)]
  exact sum_congr rfl fun i _ => by simp [block,(s.p i).mate.1]

theorem cardH : s.H.card = 16 := by
  rw [H,card_biUnion (s.splitH q)]
  have h (i : ℕ) : (s.block i).card = 2 := by simp [block,(s.p i).mate.1]
  simp [h]

omit q in
theorem someEdge (hu : u ∈ s.H) : ∃ v, HH A u v := by
  obtain ⟨i,_,h⟩ := s.memH.mp hu
  exact ⟨_,((s.p i).relate h _).mpr (s.edge i)⟩

omit q in
theorem degH (hu : u ∈ s.H) : deg A u = 12 := (s.someEdge hu).choose_spec.data.2.1

theorem sizes (hu : u ∈ s.H) : (highSet A u).card = 4 ∧ (lowSet A u).card = 4 :=
  (s.someEdge hu).choose_spec.choose_spec.sizes q

theorem dis : Disjoint s.H s.L :=
  disjoint_left.mpr fun _ hu hx => by have := s.degH hu; have := s.degL q hx; omega

theorem cardR : s.R.card = 10 := by
  rw [R,card_compl,card_union_of_disjoint (s.dis q),s.cardH q,s.cardL q]
  rfl

theorem belongs (i : ℕ) (h : (s.p i).has u) : u ∈ s.H := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < 8
    · exact s.memH.mpr ⟨_,hi,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
    rw [Nat.add_comm] at h
    apply ih k (by omega)
    have e := s.shift q k
    rcases h with rfl|rfl
    · exact .inl e
    have m := (s.p (k+8)).mate
    rw [e] at m
    exact .inr (m.unique q (s.p k).mate (s.edge k))

theorem prev (hu : u ∈ s.H) : ∃ i, (s.p (i+1)).has u := by
  obtain ⟨i,_,h⟩ := s.memH.mp hu
  refine ⟨i+7,?_⟩
  have e := s.shift q i
  rcases h with rfl|rfl
  · exact .inl e.symm
  have m := (s.p (i+8)).mate
  rw [e] at m
  exact .inr ((s.p i).mate.unique q m (s.edge i))

theorem lowIn (hu : u ∈ s.H) (l : HL A u x) : x ∈ s.L := by
  obtain ⟨i,_,h⟩ := s.memH.mp hu
  rw [←s.crew q i]
  exact (s.p i).onCrew h l

theorem touch (hu : u ∈ s.H) (hx : x ∈ s.L) (e : A u x = 1) : HL A u x := by
  obtain ⟨i,_,h⟩ := s.memH.mp hu
  have t : s.take i x = u := ((s.p i).pick_iff q (by rw [s.crew q]; exact hx) h).mpr e
  exact t ▸ s.hl q hx i

theorem pages (hu : u ∈ s.H) (hx : x ∈ s.L) (e : A u x = 1)
    (uz : A u z = 1) (xz : A x z = 1) : z ∈ s.H := by
  obtain ⟨i,hi⟩ := s.prev q hu
  have t : s.take (i+1) x = u := ((s.p _).pick_iff q
    (by rw [s.crew q]; exact hx) hi).mpr e
  subst u
  have p := (s.lowEdge q hx i).reverse q.h
  have r := s.lowEdge q hx (i+1)
  rcases onlyPages q.h p.ax p.ab.1 (rev q.h p.bx.1) r.ab.1 (rev q.h r.bx.1)
      (s.notBack q x i) uz xz with rfl|rfl
  · exact s.belongs q i ((s.p i).taken _)
  exact s.belongs q (i+2) ((s.p (i+2)).taken _)

theorem other (hu : u ∈ s.H) (e : HH A u v)
    (uz : A u z = 1) (vz : A v z = 1) : z ∈ s.L := by
  obtain ⟨x,t⟩ := e
  by_cases ne : z=x
  · subst z; exact s.lowIn q hu ⟨_,t⟩
  exact s.lowIn q hu ⟨_,(t.nextLow q ne (rev q.h uz) (rev q.h vz)).1⟩

end Strip

/-! Two distinct lows have either no common high or at least four. -/
namespace Strip
variable {A : M} {u v x y z : V} (q : Quiet A) (s : Strip A)

def cnt (A : M) (x : V) (S : Finset V) := ∑ u ∈ S, A x u
def adj (A : M) (x : V) (S : Finset V) := S.filter (fun u => A x u = 1)

theorem memAdj {S : Finset V} : u ∈ adj A x S ↔ u ∈ S ∧ A x u = 1 := mem_filter

theorem pile (h : Avoid A) (x : V) (S : Finset V) :
    cnt A x S = ((adj A x S).card : ℤ) := by
  rw [cnt,adj,← sum_boole]
  apply sum_congr rfl
  intro u _
  rcases h.binary x u with e|e <;> simp [e]

include q

theorem divFour (hx : x ∈ s.L) (hy : y ∈ s.L) :
    4 ∣ ∑ u ∈ s.H, A x u * A y u := by
  let m (i : ℕ) : ℤ := if s.bit i x = s.bit i y then 1 else 0
  have eq (i : ℕ) : A x (s.p i).a * A y (s.p i).a + A x (s.p i).b * A y (s.p i).b = m i := by
    rw [q.h.symm x _,q.h.symm y _,q.h.symm x (s.p i).b,q.h.symm y (s.p i).b]
    have h := s.bits_both q i hx
    have k := s.bits_both q i hy
    unfold m bit
    rcases q.h.binary (s.p i).a x with a|a <;>
      rcases q.h.binary (s.p i).a y with b|b <;>
      rw [a,b,show A (s.p i).b x = 1 - A (s.p i).a x by omega,
        show A (s.p i).b y = 1 - A (s.p i).a y by omega,a,b] <;> decide
  have par (i : ℕ) : 2 ∣ m i + s.bit i x + s.bit i y - 1 := by
    unfold m
    have := s.binary q i x
    have := s.binary q i y
    split <;> omega
  have rep (i : ℕ) : m (4+i) = m i := by
    unfold m
    rw [Nat.add_comm,s.repeat4 q _ hx,s.repeat4 q _ hy]
  rw [s.sumH q]
  simp only [eq]
  rw [show 8 = 4+4 by rfl,sum_range_add]
  simp only [rep]
  have e : 2 ∣ ∑ i ∈ range 4, m i := by
    have a := s.even4 q 0 hx
    have b := s.even4 q 0 hy
    have := par 0
    have := par 1
    have := par 2
    have := par 3
    norm_num [sum_range_succ] at a b ⊢
    omega
  omega

theorem opposite (hx : x ∈ s.L) (hy : y ∈ s.L) (ne : x ≠ y)
    (small : A x y = 1 ∨ ∃ z ∉ s.H, A x z = 1 ∧ A y z = 1) :
    ∀ u ∈ s.H, A u x + A u y = 1 := by
  have k := s.divFour q hx hy
  have nn (w : V) : 0 ≤ A x w * A y w :=
    mul_nonneg (by have := q.h.binary x w; omega) (by have := q.h.binary y w; omega)
  have m := sum_add_sum_compl s.H (fun w => A x w * A y w)
  rw [←cross q.h] at m
  have le : (∑ w ∈ s.H, A x w * A y w) < 4 := by
    rcases q.h.binary x y with b|r
    · have := blueBound q.h ne b
      have := s.degL q hx
      have := s.degL q hy
      obtain ⟨w,hw,wx,wy⟩ := small.resolve_left (by omega)
      have d := single_le_sum (f:=fun w => A x w * A y w)
        (fun w _ => nn w) (mem_compl.mpr hw)
      rw [wx,wy] at d
      omega
    have := q.h.red_cap x y r
    have := sum_nonneg (s:=s.Hᶜ) (fun w _ => nn w)
    omega
  have zero (u : V) (hu : u ∈ s.H) : A u x * A u y ≤ 0 := by
    rw [q.h.symm u x,q.h.symm u y]
    have := single_le_sum (f:=fun w => A x w * A y w) (fun w _ => nn w) hu
    omega
  intro u hu
  obtain ⟨i,_,h⟩ := s.memH.mp hu
  have a := zero _ (s.belongs q i (s.p i).has_a)
  have b := zero _ (s.belongs q i (s.p i).has_b)
  have := s.bits_both q i hx
  have := s.bits_both q i hy
  have aux (w : V) (p : A w x * A w y ≤ 0) : A w x + A w y ≤ 1 := by
    rcases q.h.binary w x with h|h <;> rw [h] at p <;> have := q.h.binary w y <;> omega
  have := aux _ a
  have := aux _ b
  rcases h with rfl|rfl <;> omega

theorem uniqueOpp (hx : x ∈ s.L) (hy : y ∈ s.L) (eq : ∀ v ∈ s.H, A v x = A v y) :
    x = y := by
  have e (i : ℕ) : s.bit i x = s.bit i y := eq _ (s.belongs q i (s.p i).has_a)
  apply s.unique q 0 hx hy
  simp only [tag,e]

theorem insideL (hx : x ∈ s.L) : cnt A x s.L ≤ 1 := by
  rw [pile q.h]
  suffices (adj A x s.L).card ≤ 1 by omega
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ma,xa⟩ := memAdj.mp ha
  obtain ⟨mb,xb⟩ := memAdj.mp hb
  apply s.uniqueOpp q ma mb
  intro u hu
  have := s.opposite q hx ma (red_ne q.h xa) (.inl xa) u hu
  have := s.opposite q hx mb (red_ne q.h xb) (.inl xb) u hu
  omega

end Strip

/-! Counting neighbors within the sixteen high vertices. -/
namespace Strip
variable {A : M} {u v x y z : V} (q : Quiet A) (s : Strip A)

include q

theorem fromL (hx : x ∈ s.L) : cnt A x s.H = 8 := by
  rw [cnt,s.sumH q]
  have a (i : ℕ) : A x (s.p i).a + A x (s.p i).b = 1 := by
    rw [q.h.symm x _,q.h.symm x _]
    exact s.bits_both q i hx
  simp [a]

theorem fromH (hu : u ∈ s.H) : cnt A u s.L = 4 := by
  have eq : adj A u s.L = lowSet A u := by
    ext v
    rw [memAdj,in_low]
    exact ⟨fun h => s.touch q hu h.1 h.2,fun l => ⟨s.lowIn q hu l,l.data.1.1⟩⟩
  rw [pile q.h,eq,(s.sizes q hu).2]
  rfl

theorem extras (hu : u ∈ s.H) (hv : v ∈ s.H) (e : A u v = 1) (no : ¬HH A u v) :
    ∀ t ∈ s.L, A u t + A v t = 1 := by
  have dis : Disjoint (lowSet A u) (lowSet A v) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨o,g⟩ := in_low.mp h
    have n : v ≠ o := by rintro rfl; exact no ⟨_,g⟩
    exact no ⟨_,(g.nextHigh q n (rev q.h e) (in_low.mp k).data.1.1).1⟩
  have eq : lowSet A u ∪ lowSet A v = s.L := by
    refine eq_of_subset_of_card_le (union_subset (fun _ m => s.lowIn q hu (in_low.mp m))
      (fun _ m => s.lowIn q hv (in_low.mp m))) ?_
    rw [card_union_of_disjoint dis,(s.sizes q hu).2,(s.sizes q hv).2,s.cardL q]
  intro t ht
  rw [←eq] at ht
  have ex : ¬(A u t=1 ∧ A v t=1) := by
    rintro ⟨ut,vt⟩
    rw [eq] at ht
    exact disjoint_left.mp dis (in_low.mpr (s.touch q hu ht ut)) (in_low.mpr (s.touch q hv ht vt))
  have := q.h.binary u t
  have := q.h.binary v t
  rcases mem_union.mp ht with m|m <;> have := (in_low.mp m).data.1.1 <;> omega

theorem insideH (hu : u ∈ s.H) : cnt A u s.H ≤ 6 := by
  obtain ⟨i,hi,p⟩ := s.memH.mp hu
  let r (k : ℕ) := if A u s.x = 0 then (s.p k).a else (s.p k).b
  have sub : adj A u s.H ⊆ highSet A u ∪ {r (i%4), r (i%4+4)} := by
    intro v m
    obtain ⟨hv,e⟩ := memAdj.mp m
    by_cases h : HH A u v
    · exact mem_union_left _ (in_high.mpr h)
    apply mem_union_right
    have g := s.extras q hu hv e h
    obtain ⟨j,hj,t⟩ := s.memH.mp hv
    have mod : i%4 = j%4 := by
      have a (z : V) (hz : z ∈ s.L) := s.bits_both q i hz
      rcases p with rfl|rfl
      · exact s.distinct_mod q (s.p i).has_b t (fun z hz => by have := a z hz; have := g z hz; omega)
      exact s.distinct_mod q (s.p i).has_a t (fun z hz => by have := a z hz; have := g z hz; omega)
    have rv : v = r j := by
      have := g _ s.xmem
      have : A (s.p j).a s.x = 1 := s.first j
      have := s.bits_both q j s.xmem
      unfold r
      rcases t with rfl|rfl
      · rw [ite_eq_left (by omega)]
      rw [ite_eq_right (by omega)]
    rw [rv,mem_insert,mem_singleton]
    exact (show j=i%4 ∨ j=i%4+4 by omega).imp (congrArg r) (congrArg r)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have d : ({r (i%4),r (i%4+4)} : Finset V).card ≤ 2 := card_le_two
  rw [(s.sizes q hu).1] at c
  rw [pile q.h]
  omega

theorem leftover (x : V) : cnt A x s.H + cnt A x s.L + cnt A x s.R = deg A x := by
  unfold cnt R deg
  rw [←sum_union (s.dis q),sum_add_sum_compl]

end Strip

/-! A vertex outside the strip can supply only eight weighted incidences. -/
namespace Strip
variable {A : M} {u v x y z : V} (q : Quiet A) (s : Strip A)

def line (s : Strip A) (z : V) (i : ℕ) := A z (s.p i).a + A z (s.p i).b

include q

theorem busy (hz : z ∈ s.R) (two : 1 < cnt A z s.L) :
    cnt A z s.L ≤ 2 ∧ cnt A z s.H = 0 := by
  have h := (s.memR.mp hz).1
  rw [pile q.h] at two ⊢
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (show 1 < (adj A z s.L).card by omega)
  have comp {x y : V} (mx : x ∈ adj A z s.L) (my : y ∈ adj A z s.L) (ne : x ≠ y) :=
    s.opposite q (memAdj.mp mx).1 (memAdj.mp my).1 ne
      (.inr ⟨z,h,rev q.h (memAdj.mp mx).2,rev q.h (memAdj.mp my).2⟩)
  constructor
  · have sub : adj A z s.L ⊆ {a,b} := by
      intro t mt
      rw [mem_insert,mem_singleton]
      by_cases e : t=a
      · exact .inl e
      refine .inr (s.uniqueOpp q (memAdj.mp mt).1 (memAdj.mp hb).1 ?_)
      intro u hu
      have := comp mt ha e u hu
      have := comp ha hb n u hu
      omega
    have := (card_le_card sub).trans card_le_two
    omega
  apply sum_eq_zero
  intro u hu
  apply (q.h.binary _ _).resolve_right
  intro zu
  have aux {x : V} (mx : x ∈ adj A z s.L) : A u x = 0 := by
    obtain ⟨xl,zx⟩ := memAdj.mp mx
    exact (q.h.binary _ _).resolve_right fun e =>
      h (s.pages q hu xl e (rev q.h zu) (rev q.h zx))
  have := aux ha
  have := aux hb
  have := comp ha hb n u hu
  omega

theorem lineBound (hz : z ∈ s.R) (small : cnt A z s.L ≤ 1) (i : ℕ) :
    s.line z i + cnt A z s.L ≤ 2 := by
  unfold line
  have := q.h.binary z (s.p i).a
  have := q.h.binary z (s.p i).b
  by_cases l : cnt A z s.L ≤ 0
  · omega
  rw [pile q.h] at l
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (adj A z s.L).card by omega)
  obtain ⟨hx,zx⟩ := memAdj.mp m
  have e : ¬(A z (s.p i).a = 1 ∧ A z (s.p i).b = 1) := by
    rintro ⟨a,b⟩
    have h : A (s.take i x) z = 1 := by
      apply rev q.h
      rcases (s.p i).taken x with g|g <;> change s.take i x = _ at g <;> rwa [g]
    exact (s.memR.mp hz).1 (s.pages q (s.belongs q i ((s.p i).taken x)) hx
      (s.hl q hx i).data.1.1 h (rev q.h zx))
  omega

theorem couple (hz : z ∈ s.R) (small : cnt A z s.L ≤ 1) (i : ℕ) :
    s.line z i + s.line z (i+1) + cnt A z s.L ≤ 2 := by
  have no {u v : V} (hu : (s.p i).has u) (hv : (s.p (i+1)).has v)
      (e : A z u = 1) : A z v = 0 := by
    apply (q.h.binary _ _).resolve_right
    intro g
    exact (s.memR.mp hz).2 (s.other q (s.belongs q i hu)
      ((s.p i).adjacent q _ (s.edge i) hu hv) (rev q.h e) (rev q.h g))
  have b := s.lineBound q hz small i
  have c := s.lineBound q hz small (i+1)
  by_cases l : s.line z i ≤ 0
  · omega
  have eq : s.line z (i+1) = 0 := by
    unfold line at l ⊢
    have := q.h.binary z (s.p i).a
    have := q.h.binary z (s.p i).b
    rcases show A z (s.p i).a = 1 ∨ A z (s.p i).b = 1 by omega with e|e
    · rw [no (s.p i).has_a (s.p (i+1)).has_a e,no (s.p i).has_a (s.p (i+1)).has_b e]; rfl
    rw [no (s.p i).has_b (s.p (i+1)).has_a e,no (s.p i).has_b (s.p (i+1)).has_b e]; rfl
  omega

theorem budget (hz : z ∈ s.R) : cnt A z s.H + 4 * cnt A z s.L ≤ 8 := by
  by_cases sm : cnt A z s.L ≤ 1
  · have e : cnt A z s.H = ∑ i ∈ range 8, s.line z i := s.sumH q (A z)
    have a := s.couple q hz sm 0
    have b := s.couple q hz sm 2
    have c := s.couple q hz sm 4
    have d := s.couple q hz sm 6
    norm_num [sum_range_succ] at e a b c d
    omega
  have := s.busy q hz (by omega)
  omega

theorem turnSum (S T : Finset V) :
    ∑ x ∈ S, cnt A x T = ∑ y ∈ T, cnt A y S := by
  unfold cnt
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => q.h.symm x y

include s in
theorem impossible : False := by
  have hr := sum_le_sum (s:=s.R) (fun _ hz => s.budget q hz)
  rw [sum_add_distrib,←mul_sum,turnSum q s.R s.H,turnSum q s.R s.L,sum_const,s.cardR q] at hr
  have hh := sum_le_sum (s:=s.H) (f:=fun _ => (2:ℤ)) (g:=fun x => cnt A x s.R)
    (fun x hx => by have := s.leftover q x; have := s.fromH q hx
                    have := s.insideH q hx; have := s.degH hx; omega)
  have hl := sum_le_sum (s:=s.L) (f:=fun _ => (2:ℤ)) (g:=fun x => cnt A x s.R)
    (fun x hx => by have := s.leftover q x; have := s.fromL q hx
                    have := s.insideL q hx; have := s.degL q hx; omega)
  rw [sum_const,s.cardH q] at hh
  rw [sum_const,s.cardL q] at hl
  norm_num at hr hh hl
  omega

end Strip

end LeapsInBounds.Proofs.B315
