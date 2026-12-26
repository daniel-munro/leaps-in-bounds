module
public import LeapsInBounds.Proofs.B410.Pairs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset

open Lanes

namespace Gram
open Generate

abbrev Edge := ℕ × ℕ
abbrev Matching := List Edge

def tick (i j : ℕ) := if i = j then 1 else 0
def link (x y : ℕ) (e : Edge) := tick x e.1 * tick y e.2 + tick x e.2 * tick y e.1
def value (l : Matching) (x y : ℕ) := (l.map (link x y)).sum
def reduce (d : Rows) (i j x : ℕ) := d x - (tick x i + tick x j)

def mates : ℕ → Rows → List Matching
  | 0, _ => [[]]
  | n+1, d =>
    match (List.range 11).find? (fun i => d i != 0) with
    | none => [[]]
    | some i =>
      ((List.range 11).filter (fun j => j != i && d j != 0)).flatMap fun j =>
        (mates n (reduce d i j)).map (fun l => (i,j)::l)

def ins (a : Edge) : Matching → Matching
  | [] => [a]
  | b::l => if 11*a.1+a.2 ≤ 11*b.1+b.2 then a::b::l else b::ins a l

def canon : Matching → Matching
  | [] => []
  | a::l => ins a (canon l)

theorem canon_perm (l : Matching) : (canon l).Perm l := by
  have step (a) (s : Matching) : (ins a s).Perm (a::s) := by
    induction s with
    | nil => exact List.Perm.refl _
    | cons b s ih =>
      rw [ins]
      split
      · exact List.Perm.refl _
      · exact (ih.cons b).trans (List.Perm.swap _ _ _)
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (step a _).trans (ih.cons a)

def matrices (g : Rows) := ((mates 3 (stubs g)).map canon).eraseDups

def Fits (F : ℕ → Rows) (d : Rows) : Prop :=
  (∀ x y, F x y = F y x) ∧ (∀ x, F x x = 0) ∧
  ∀ x < 11, ∑ y ∈ range 11, F x y = d x

theorem tick_sum {i} (hi : i < 11) : ∑ j ∈ range 11, tick j i = 1 := by
  simp [tick, hi]

theorem remove_edge {F : ℕ → Rows} {d : Rows} (h : Fits F d)
    {i j} (hi : i < 11) (hj : j < 11) (hp : F i j ≠ 0) :
    let G := fun x y => F x y - link x y (i,j)
    Fits G (reduce d i j) ∧ (∀ x y, F x y = link x y (i,j) + G x y) ∧
    (∑ x ∈ range 11, d x) = (∑ x ∈ range 11, reduce d i j x) + 2 := by
  intro G
  have ne : i ≠ j := by rintro rfl; exact hp (h.2.1 _)
  have he (x y) : F x y = link x y (i,j) + G x y := by
    apply (Nat.add_sub_of_le _).symm
    by_cases xi : x = i
    · subst x
      by_cases yj : y = j
      · subst y; simp [link, tick, ne, Nat.one_le_iff_ne_zero, hp]
      · simp [link, tick, ne, yj]
    by_cases xj : x = j
    · subst x
      by_cases yi : y = i
      · subst y; simp [link, tick, ne, ne.symm, Nat.one_le_iff_ne_zero, h.1 j i, hp]
      · simp [link, tick, xi, yi]
    simp [link, tick, xi, xj]
  have hr (x) (hx : x < 11) : d x =
      tick x i + tick x j + ∑ y ∈ range 11, G x y := by
    rw [← h.2.2 x hx, sum_congr rfl (fun y _ => he x y), sum_add_distrib]
    simp only [link, sum_add_distrib, ← mul_sum, tick_sum hi, tick_sum hj, mul_one]
  have hd (x) (hx : x < 11) : ∑ y ∈ range 11, G x y = reduce d i j x := by
    rw [reduce, hr x hx, Nat.add_sub_cancel_left]
  refine ⟨⟨?_, ?_, hd⟩, he, ?_⟩
  · intro x y
    simp only [G, link, h.1 x y]
    congr 1
    ring
  · intro x
    simp [G, h.2.1]
  · rw [sum_congr rfl (fun x hx => (hr x (mem_range.mp hx)).trans
        (by rw [hd x (mem_range.mp hx)] : _ = tick x i + tick x j + reduce d i j x)),
      sum_add_distrib, sum_add_distrib, tick_sum hi, tick_sum hj]
    omega

theorem mates_sound (n : ℕ) (d : Rows) (F : ℕ → Rows)
    (h : Fits F d) (hs : ∑ x ∈ range 11, d x ≤ 2*n) :
    ∃ l ∈ mates n d, ∀ x < 11, ∀ y < 11, F x y = value l x y := by
  induction n generalizing d F with
  | zero =>
    refine ⟨[], by simp [mates], ?_⟩
    intro x hx y hy
    have hu := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
    have hv := single_le_sum (f := F x) (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)
    rw [h.2.2 _ hx] at hv
    simp [value]; omega
  | succ n ih =>
    rw [mates]
    split
    next he =>
      refine ⟨[], by simp, ?_⟩
      intro x hx y hy
      have hz := List.find?_eq_none.mp he x (List.mem_range.mpr hx)
      have hv := single_le_sum (f := F x) (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)
      rw [h.2.2 _ hx] at hv
      simp at hz
      simp [value]; omega
    next i he =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some he)
      have hn := List.find?_some he
      simp only [bne_iff_ne, ← h.2.2 i hi] at hn
      obtain ⟨j,hj,hp⟩ := exists_ne_zero_of_sum_ne_zero hn
      have hj' := mem_range.mp hj
      obtain ⟨hg,eq,sz⟩ := remove_edge h hi hj' hp
      obtain ⟨l,hl,hf⟩ := ih _ _ hg (by omega)
      have nj : j ≠ i := by rintro rfl; exact hp (h.2.1 _)
      have dj : d j ≠ 0 := by
        have hv := single_le_sum (f := F j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
        rw [h.2.2 _ hj', h.1 j i] at hv
        omega
      refine ⟨(i,j)::l, List.mem_flatMap.mpr ⟨j, by simp [hj', nj, dj], List.mem_map.mpr ⟨l,hl,rfl⟩⟩, ?_⟩
      intro x hx y hy
      exact (eq x y).trans (congrArg (link x y (i,j) + ·) (hf x hx y hy))

def census (i : ℕ) : Bool :=
  total (stubs (graph11 i)) 11 ≤ 6

theorem matrix_count : Catalog.every census 41 = true ∧
    total (fun i => (matrices (graph11 i)).length) 41 = 285 := by decide +kernel

theorem matrix_cover {A : M} {u : V} {a : Root A 11 u} (ha : Regular a)
    {i} (hi : i < 41) (hg : full a = graph11 i) :
    ∃ l ∈ matrices (graph11 i), ∀ x < 11, ∀ y < 11, slack a x y = value l x y := by
  have fit : Fits (slack a) (stubs (graph11 i)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      unfold slack
      rw [symmetric a.avoid ha.reg]
    · intro x
      simp [slack, E, deficit_diag a.avoid]
    · intro x hx
      rw [← total_eq, stub_eq ha hx, hg]
  have hs := Catalog.every_eq.mp matrix_count.1 i hi
  simp only [census, decide_eq_true_eq, total_eq] at hs
  obtain ⟨l, hl, hf⟩ := mates_sound 3 _ _ fit hs
  refine ⟨canon l, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩), ?_⟩
  intro x hx y hy
  exact (hf x hx y hy).trans (((canon_perm l).map (link x y)).sum_eq.symm)

end Gram

end

section
open Finset

open Lanes

namespace Gram
open Generate PairKernel

def target (g : Rows) (l : Matching) (i j : ℕ) :=
  (if i = j then 10 else 4) - 2*bit (g i) j - countBits 11 (g i &&& g j) - value l i j

def record (g x : Rows) : Instance :=
  ⟨28, 11, (List.range 11).map g, (List.range 11).map x, List.replicate 11 11, 0,0,[],[]⟩

def sameInput (b c : Instance) : Bool :=
  b.n == c.n && b.d == c.d && b.h == c.h && b.x == c.x && b.deg == c.deg

structure Design (g : Rows) (l : Matching) (x : Rows) : Prop where
  bound : ∀ i < 11, x i < 2^16
  dot : ∀ i < 11, ∀ j < 11, countBits 16 (x i &&& x j) = target g l i j
  columns : ∀ w < 16, total (fun i => bit (x i) w) 11 = 5
  alive : ∀ w < 16, choices (record g x) w ≠ 0
  safe : ∀ b, b.u < b.b → b.v < b.b → b.u ≠ b.v → blockedPair b = true →
    sameInput b (record g x) ≠ true

def Ordered (p : Rows) (x : Rows) := ∀ i < 11, ∀ j < 15,
    (∀ k < 11, i < k → (x (p k)).testBit j = (x (p k)).testBit (j+1)) →
    (x (p i)).testBit (j+1) = true → (x (p i)).testBit j = true

variable {A : M} {u : V} (a : Root A 11 u)

def tableX (e : Label (blueSet A u) 16) (i : ℕ) := e.row A (a.red.atV i)

theorem best_label {s : Finset V} {n : ℕ} (hc : s.card = n)
    (score : (Fin n → V) → List (List ℤ)) :
    ∃ e : Label s n, ∀ t : Label s n,
      score (fun j => t.atV j) ≤ score (fun j => e.atV j) := by
  classical
  let key (e : Label s n) (j : Fin n) := e.atV j
  let S := univ.filter (fun f => ∃ e, key e = f)
  have mem (e) : key e ∈ S := mem_filter.mpr ⟨mem_univ _,e,rfl⟩
  obtain ⟨z⟩ := Label.exists_label hc
  obtain ⟨_, he, max⟩ := exists_max_image S score ⟨_,mem z⟩
  obtain ⟨e, rfl⟩ := (mem_filter.mp he).2
  exact ⟨e, fun t => max _ (mem t)⟩

theorem ordered_label (p : Rows) :
    ∃ e : Label (blueSet A u) 16, Ordered p (tableX a e) := by
  classical
  let score (f : Fin 16 → V) :=
    Order.vec (fun i => Order.vec (fun j => if h : j < 16 then
      -A (a.red.atV (p i)) (f ⟨j,h⟩) else 0) 16) 11
  obtain ⟨e, max⟩ := best_label (show (blueSet A u).card = 16 from a.blueCard) score
  refine ⟨e, ?_⟩
  intro i hi j hj ht hy
  have h0 : j < 16 := by omega
  have h1 : j+1 < 16 := by omega
  simp only [tableX, e.test _ h0, e.test _ h1, decide_eq_true_eq] at ht hy ⊢
  by_contra hn
  let s := Order.swap e j (j+1) h0 h1
  apply (max s).not_gt
  apply Order.better hi
  · intro l hl hil
    apply Order.same
    intro m hm
    have eq : A (a.red.atV (p l)) (e.atV j) = A (a.red.atV (p l)) (e.atV (j+1)) := by
      have hh := ht l hl hil
      rcases a.avoid.binary (a.red.atV (p l)) (e.atV j) with b | b <;>
        rcases a.avoid.binary (a.red.atV (p l)) (e.atV (j+1)) with c | c <;>
        simp_all only [zero_ne_one, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false]
    by_cases h : m = j
    · subst m; simp [s, Order.swap, h0, eq]
    by_cases h' : m = j+1
    · subst m; simp [s, Order.swap, h1, eq]
    simp [s, Order.swap, hm, Equiv.swap_apply_of_ne_of_ne h h']
  · apply Order.better h1
    · intro l hl hjl
      simp [s, Order.swap, hl, Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ j) (by omega : l ≠ j+1)]
    · have hzero := (a.avoid.binary _ _).resolve_right hn
      simp [s, Order.swap, h1, hy, hzero]

theorem design_of {l : Matching} (ha : Regular a)
    (hl : ∀ i < 11, ∀ j < 11, slack a i j = value l i j)
    (e : Label (blueSet A u) 16) : Design (full a) l (tableX a e) := by
  let x := tableX a e
  have he : Models (a := record (full a) x) a e := by
    refine ⟨rfl,rfl,rfl,Or.inl rfl,?_,?_,?_⟩
    · intro i hi
      simp [record, hi, full]
    · intro i hi
      simp [record, hi, x, tableX]; rfl
    · intro i hi
      rw [ha.reg]
      change ((List.replicate 11 (11 : ℕ))[i]! : ℤ) = 11
      rw [getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; rfl
  refine ⟨fun _ _ => mask_lt _ _, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have h := gram_entry ha e hi hj
    rw [hl i hi j hj] at h
    unfold target tableX
    split <;> split at h <;> omega
  · intro w hw
    have h := five ha (e.mem hw)
    rw [toSet, a.red.sum] at h
    rw [total_eq]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [← h]
    exact sum_congr rfl fun i _ => (e.entry a.avoid (a.red.atV i) hw).trans (a.avoid.symm _ _)
  · intro w hw hzero
    have h := he.actual_choice (w := w) hw
    rw [hzero, Nat.zero_testBit] at h
    contradiction
  · intro b hu hv ne hb heq
    change sameInput b (record (full a) x) = true at heq
    rcases b with ⟨bn,bd,bh,bx,bdeg,bu,bv,byy,bzz⟩
    simp only [sameInput, record, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := heq
    exact Models.blockedPair_false (t := a)
      (a := {record (full a) x with u := bu, v := bv, ys := byy, zs := bzz}) (e := e)
      ⟨he.hn,he.hr,he.hd,he.branch,he.H,he.X,he.D⟩ hu hv ne hb

end Gram

end

namespace Gram
open Finset Lanes Generate

abbrev cut (g : Rows) (l : Matching) (c : Rows) (k : ℕ) :=
  total (fun i => c i * total (fun j => c j * target g l i j) 11) 11 +
    16*k*(k+1) < (2*k+1) * total (fun i => c i * target g l i i) 11

theorem cut_sound {g l x} (d : Design g l x) (c k) : ¬ cut g l c k := by
  let v (w : ℕ) := ∑ i ∈ range 11, c i * bit (x i) w
  have ha (i) (hi : i ∈ range 11) : target g l i i = ∑ w ∈ range 16, bit (x i) w := by
    rw [← d.dot i (mem_range.mp hi) i (mem_range.mp hi), Nat.and_self, countBits, total_eq]
  have hb (i) (hi : i ∈ range 11) (j) (hj : j ∈ range 11) :
      target g l i j = ∑ w ∈ range 16, bit (x i) w * bit (x j) w := by
    rw [← d.dot i (mem_range.mp hi) j (mem_range.mp hj), countBits, total_eq]
    apply sum_congr rfl
    intro w _
    simp [bit]
    cases (x i).testBit w <;> cases (x j).testBit w <;> rfl
  have h1 : total (fun i => c i * target g l i i) 11 = ∑ w ∈ range 16, v w := by
    rw [total_eq, sum_congr rfl (fun i hi => congrArg (c i * ·) (ha i hi))]
    simp only [mul_sum]
    exact sum_comm
  have h2 : total (fun i => c i * total (fun j => c j * target g l i j) 11) 11 =
      ∑ w ∈ range 16, v w * v w := by
    simp only [total_eq, v, sum_mul, mul_sum]
    rw [sum_comm (s := range 16)]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm (s := range 16)]
    apply sum_congr rfl
    intro j hj
    rw [hb i hi j hj, mul_sum, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  have hs (w) (_ : w ∈ range 16) : (2*k+1)*v w ≤ v w*v w + k*(k+1) := by
    have := convex_k (v w) k
    zify
    linarith
  have h := sum_le_sum hs
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_assoc] at h
  rw [cut, h1, h2]
  exact h.not_gt

def atMatch (i j : ℕ) := (matrices (graph11 i))[j]!

def cutAt (i j m : ℕ) := decide (cut (graph11 i) (atMatch i j) (Catalog.unpack 4 m) (m >>> 44))

end Gram

section
open Finset

open Lanes

namespace Gram
open Generate PairKernel

def exactWord (m c : ℕ) :=
  let v := countWord 8 16 m
  let t := c * units 8 16
  ge 7 16 v t &&& ge 7 16 t v

theorem exact_hit {m y c} (hy : y < 2^16) (he : countBits 16 (m &&& y) = c) :
    (exactWord m c).testBit (8*y) = true := by
  have hc : c < 2^7 := by have := count_le 16 (m &&& y); omega
  have lo (i) (_ : i < 2^16) : countBits 16 (m &&& i) < 2^7 := by have := count_le 16 (m &&& i); omega
  simp only [exactWord, countWord_eq, scalar, Nat.testBit_and]
  rw [test_ge (p := 7) hy lo (fun _ _ => hc), test_ge (p := 7) hy (fun _ _ => hc) lo]
  simp [he]

theorem test_plane {y j : ℕ} (hy : y < 2^16) (hj : j < 16) :
    (plane 8 16 j).testBit (8*y) = y.testBit j := by
  rw [plane_eq _ _ _ hj]
  have hr := Lanes.read (k := 8) (f := fun m => bit m j)
    (fun m _ => by have := bit_le m j; omega) hy (by decide : 0 < 8)
  rw [Nat.add_zero] at hr
  rw [hr, bit]
  cases y.testBit j <;> rfl

end Gram
