module
public import LeapsInBounds.Proofs.B410.Core

@[expose] public section

namespace LeapsInBounds.Proofs.B410

-- The low set bit is 2^(32q+8r). Reduction modulo (2^32-1)^2 recovers q.
-- This is only a hint. Each branch toggles one bit and the residual must vanish.
def Gram.pick (w : ℕ) :=
  let v := w - (w &&& (w-1))
  let a := 4294967295
  let r := v % a
  4 * (v / r % 18446744065119617025 / a) +
    if r == 1 then 0 else if r == 256 then 1 else if r == 65536 then 2 else 3

section
-- Big-endian radix 85, ASCII 35 through 120 except backslash.
-- A tilde appends 12 zero bits. Short chunks bound the cost of UTF-8 conversion.
def number (parts : List String) : Nat :=
  parts.foldl (fun acc s => s.toByteArray.data.toList.foldl (fun n b =>
    let c := b.toNat
    if c = 126 then n <<< 12 else n * 85 + (c - if c < 92 then 35 else 36)) acc) 0

def keyAt (rows : List String) (i : Nat) := number [rows[i]?.getD ""]

def field (bits x i : Nat) := (x >>> (bits*i)) &&& ((1 <<< bits)-1)

def windowsOf (n x : Nat) := (List.range n).map fun i =>
  let w := field 16 x i
  (w % 4096, w / 4096)

def masksOf (n x : Nat) := (List.range n).map (field 12 x)

open Finset

namespace Lanes

def bit (m j : ℕ) := (m.testBit j).toNat

def pack (k n : ℕ) (f : ℕ → ℕ) := ∑ m ∈ range n, 2^(k*m) * f m

theorem congr {k n : ℕ} {f g : ℕ → ℕ} (e : ∀ i < n, f i = g i) :
    pack k n f = pack k n g :=
  sum_congr rfl fun i hi => by rw [e i (mem_range.mp hi)]

theorem plus (k n : ℕ) (f g : ℕ → ℕ) :
    pack k n f + pack k n g = pack k n (fun i => f i + g i) := by
  simp only [pack, mul_add, sum_add_distrib]

theorem scale (k n a : ℕ) (f : ℕ → ℕ) :
    a * pack k n f = pack k n (fun i => a * f i) := by
  simp only [pack, mul_sum, mul_left_comm a]

@[simp] theorem zero (k n : ℕ) : pack k n (fun _ => 0) = 0 := by simp [pack]

theorem snoc (k n : ℕ) (f : ℕ → ℕ) :
    pack k (n+1) f = 2^(k*n) * f n + pack k n f := by
  rw [pack, sum_range_succ, add_comm]; rfl

theorem bound {k n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^k) :
    pack k n f < 2^(k*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [snoc, Nat.mul_succ, pow_add]
    calc
      _ < 2^(k*n) * (f n + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_lt_add_left (ih fun i hi => h i (by omega)) _
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem read {k n m d : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^k)
    (hm : m < n) (hd : d < k) :
    (pack k n f).testBit (k*m+d) = (f m).testBit d := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hb (i) (hi : i < n) := h i (by omega)
    rw [snoc, Nat.testBit_two_pow_mul_add _ (bound hb)]
    by_cases he : m = n
    · subst m; simp
    have lt : k*m+d < k*n := by
      have := Nat.mul_le_mul_left k (show m+1 ≤ n by omega)
      rw [Nat.mul_succ] at this
      omega
    rw [ite_eq_left lt, ih hb (by omega)]

-- Doubling builds masks of all columns without traversing them.
def units (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => let x := units k b; x + (x <<< (k <<< b))

def plane (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, j =>
    if j = b then units k b <<< (k <<< b)
    else let x := plane k b j; x + (x <<< (k <<< b))

theorem halves (k b : ℕ) (f : ℕ → ℕ) :
    pack k (2^(b+1)) f = pack k (2^b) f +
      (pack k (2^b) (fun i => f (2^b+i)) <<< (k <<< b)) := by
  rw [pow_succ, mul_two, pack, sum_range_add, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    mul_comm _ (2 ^ (k * 2 ^ b))]
  simp only [pack, mul_sum, mul_add k, pow_add, mul_assoc]

theorem units_eq (k b) : units k b = pack k (2^b) (fun _ => 1) := by
  induction b with
  | zero => simp [units, pack]
  | succ b ih => rw [units, halves, ih]

theorem plane_eq (k b j) (hj : j < b) : plane k b j = pack k (2^b) (fun i => bit i j) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [plane, halves]
    split
    next e =>
      subst j
      have a : pack k (2^b) (fun i => bit i b) = 0 := by
        rw [← zero k (2^b)]
        exact congr fun i hi => by simp [bit, Nat.testBit_lt_two_pow hi]
      rw [a, zero_add, units_eq]
      congr 1
      exact congr fun i hi => by simp [bit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
    next e =>
      rw [ih (by omega)]
      simp only [bit, Nat.testBit_two_pow_add_gt (by omega : j < b)]

def ge (p b x y : ℕ) : ℕ :=
  let u := units (p+1) b
  ((2^p * u + x - y) >>> p) &&& u

theorem test_units (p b m : ℕ) (hm : m < 2^b) :
    (units (p+1) b).testBit ((p+1)*m) = true := by
  rw [units_eq]
  exact read (fun _ _ => by simp) hm (Nat.succ_pos p) |>.trans (by rfl)

theorem test_ge {p b m : ℕ} {f g : ℕ → ℕ} (hm : m < 2^b)
    (hf : ∀ i < 2^b, f i < 2^p) (hg : ∀ i < 2^b, g i < 2^p) :
    (ge p b (pack (p+1) (2^b) f) (pack (p+1) (2^b) g)).testBit ((p+1)*m) =
      decide (g m ≤ f m) := by
  let t (i) := 2^p + f i - g i
  have he : 2^p * units (p+1) b + pack (p+1) (2^b) f - pack (p+1) (2^b) g =
      pack (p+1) (2^b) t := by
    apply Nat.sub_eq_of_eq_add
    rw [units_eq, scale, plus, plus]
    exact congr fun i hi => by simp only [mul_one, t]; have := hg i hi; omega
  have ht (i) (hi : i < 2^b) : t i < 2^(p+1) := by
    rw [pow_succ]; unfold t; have := hf i hi; omega
  rw [ge, Nat.testBit_and, test_units _ _ _ hm, Bool.and_true, he, Nat.testBit_shiftRight,
    add_comm p ((p+1)*m), read ht hm (Nat.lt_succ_self _)]
  by_cases e : g m ≤ f m
  · rw [decide_eq_true e]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by unfold t; omega) (ht m hm)
  · rw [decide_eq_false e]
    exact Nat.testBit_lt_two_pow (by unfold t; have := hg m hm; omega)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

theorem total_pack (k n r : ℕ) (f : ℕ → ℕ → ℕ) :
    total (fun i => pack k n (f i)) r = pack k n (fun m => total (fun i => f i m) r) := by
  induction r with
  | zero => simp [total]
  | succ r ih => simp only [total, ih, plus]

def mask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => mask f n ||| (if f n then 1 <<< n else 0)

theorem test_mask (f : ℕ → Bool) (n i : ℕ) :
    (mask f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [mask, Nat.testBit_or, ih]
    by_cases h : i = n
    · subst i; cases f n <;> simp [Nat.shiftLeft_eq]
    have he : i < n+1 ↔ i < n := by omega
    split <;> simp [Nat.shiftLeft_eq, Ne.symm h, he]

theorem mask_lt (f : ℕ → Bool) (n : ℕ) : mask f n < 2^n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [test_mask, Nat.not_lt_of_ge hi]

def countBits (r m : ℕ) := total (bit m) r
def countWord (k b m : ℕ) := total (fun j => if m.testBit j then plane k b j else 0) b

theorem bit_le (m i) : bit m i ≤ 1 := by unfold bit; cases m.testBit i <;> decide

theorem count_le (r m) : countBits r m ≤ r := by
  unfold countBits
  induction r with
  | zero => simp [total]
  | succ r ih => rw [total]; exact Nat.add_le_add ih (bit_le m r)

theorem countWord_eq (k b m) :
    countWord k b m = pack k (2^b) (fun i => countBits b (m &&& i)) := by
  let f (j i : ℕ) := bit (m &&& i) j
  change _ = pack k (2^b) (fun i => total (fun j => f j i) b)
  rw [← total_pack, countWord, total_eq, total_eq]
  apply sum_congr rfl
  intro j hj
  rw [plane_eq _ _ _ (mem_range.mp hj)]
  cases e : m.testBit j <;> simp [f, bit, e]

theorem count_ones (b m) : countBits b ((1 <<< b) - 1 &&& m) = countBits b m := by
  unfold countBits
  rw [total_eq, total_eq]
  exact sum_congr rfl fun j hj => by simp [bit, Nat.shiftLeft_eq, mem_range.mp hj]

theorem scalar (k b a) : a * units k b = pack k (2^b) (fun _ => a) := by
  simp only [units_eq, scale, mul_one]

end Lanes

end

section
open Finset

open Lanes

structure Label (s : Finset V) (n : ℕ) where
  atV : ℕ → V
  inj : Set.InjOn atV ↑(range n)
  onto : (range n).image atV = s

namespace Label

variable {s : Finset V} {n : ℕ} (e : Label s n)

theorem exists_label (hc : s.card = n) : Nonempty (Label s n) := by
  let f := (s.equivFinOfCardEq hc).symm
  let a (i : ℕ) := if h : i < n then (f ⟨i,h⟩).val else (0 : V)
  refine ⟨⟨a, ?_, ?_⟩⟩
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only [a, dite_eq_left hi', dite_eq_left hj'] at he
    exact congrArg Fin.val (f.injective (Subtype.ext he))
  · ext v
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [a, dite_eq_left (mem_range.mp hi)]
      exact Subtype.property _
    · intro hv
      obtain ⟨i, hi⟩ := f.surjective ⟨v,hv⟩
      exact ⟨i.val, mem_range.mpr i.isLt, by simp [a, hi]⟩

theorem mem {i} (hi : i < n) : e.atV i ∈ s := by
  have he := mem_image_of_mem e.atV (mem_range.mpr hi)
  rwa [e.onto] at he

theorem sum (f : V → ℤ) : ∑ v ∈ s, f v = ∑ i ∈ range n, f (e.atV i) := by
  conv => lhs; arg 1; rw [← e.onto]
  exact sum_image e.inj

def row (A : M) (v : V) := mask (fun i => decide (A v (e.atV i) = 1)) n

variable {A : M}

theorem test (v : V) {i} (hi : i < n) :
    (e.row A v).testBit i = decide (A v (e.atV i) = 1) := by simp [row, test_mask, hi]

theorem entry (h : Avoid A) (v : V) {i} (hi : i < n) :
    (bit (e.row A v) i : ℤ) = A v (e.atV i) := by
  rw [bit, e.test v hi]
  rcases h.binary v (e.atV i) with r | r <;> simp [r]

theorem size (h : Avoid A) (v : V) :
    (countBits n (e.row A v) : ℤ) = toSet A s v := by
  rw [countBits, total_eq, toSet, e.sum]
  push_cast
  exact sum_congr rfl fun _ hi => e.entry h v (mem_range.mp hi)

theorem joint (h : Avoid A) (v w : V) :
    (countBits n (e.row A v &&& e.row A w) : ℤ) = commonIn A s v w := by
  rw [countBits, total_eq, commonIn, e.sum]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [bit, Nat.testBit_and, e.test v (mem_range.mp hi), e.test w (mem_range.mp hi)]
  rcases h.binary v (e.atV i) with a | a <;> rcases h.binary w (e.atV i) with b | b <;> simp [a,b]

end Label

theorem joint_split {A : M} (h : Avoid A) (u i j : V) :
    common A i j = A i u * A j u + commonIn A (redSet A u) i j +
      commonIn A (blueSet A u) i j := by
  rw [common, sum_congr rfl (fun k _ => show A i k * A k j = A i k * A j k by rw [h.symm k j]),
    split_univ h u]
  rfl

structure Root (A : M) (r : ℕ) (u : V) where
  avoid : Avoid A
  max : ∀ i, deg A i ≤ deg A u
  degree : deg A u = r
  red : Label (redSet A u) r

namespace Root
variable {A : M} {r : ℕ} {u : V} (t : Root A r u)

def graph (i : ℕ) := t.red.row A (t.red.atV i)

theorem hit {i} (hi : i < r) : A u (t.red.atV i) = 1 :=
  (mem_filter.mp (t.red.mem hi)).2

include t

theorem outside {w : V} (hw : w ∈ blueSet A u) :
    toSet A (redSet A u) w ≤ 2 * r - 17 ∧
    (27 - (r : ℤ)) - 10 ≤ toSet A (blueSet A u) w := by
  obtain ⟨hne, ha⟩ := (mem_filter.mp hw).2
  have hb := t.avoid.blue_cap u w hne.symm ha
  have hd : deg A w = 0 + toSet A (redSet A u) w + toSet A (blueSet A u) w := by
    rw [deg, split_univ t.avoid u, t.avoid.symm w u, ha]; rfl
  rw [blue_common_on_pair t.avoid u w hne.symm, ha, ← red_sum t.avoid] at hb
  have := t.max w
  have := t.degree
  omega

theorem blueCard : (blueSet A u).card = 27 - r := by
  have := blueSet_card t.avoid u
  have := t.degree
  omega

end Root

end

section
open Finset

open Lanes

namespace Order

def vec {α : Type} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | i+1 => f i :: vec f i

theorem same {α : Type} {n} {f g : ℕ → α} (e : ∀ i < n, f i = g i) :
    vec f n = vec g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec, vec, e n (by omega), ih (fun i hi => e i (by omega))]

theorem better {α : Type} [LinearOrder α] {f g : ℕ → α} {n i} (hi : i < n)
    (e : ∀ j < n, i < j → f j = g j) (gt : f i < g i) : vec f n < vec g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [vec, vec]
    by_cases h : i = n
    · subst n; exact List.Lex.rel gt
    rw [e n (by omega) (by omega)]
    exact List.Lex.cons (ih (by omega) fun j hj => e j (by omega))

variable {r : ℕ} {s : Finset V}

def swap (t : Label s r) (j k : ℕ) (hj : j < r) (hk : k < r) : Label s r := by
  let p := Equiv.swap j k
  have pm (i) (hi : i ∈ range r) : p i ∈ range r := by
    by_cases a : i = j
    · simp [p, a, hk]
    by_cases b : i = k
    · simp [p, b, hj]
    rw [Equiv.swap_apply_of_ne_of_ne a b]; exact hi
  refine ⟨fun i => t.atV (p i), fun i hi l hl e => p.injective (t.inj (pm _ hi) (pm _ hl) e), ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact t.mem (mem_range.mp (pm i hi))
  · intro hv
    have hh : v ∈ (range r).image t.atV := by rwa [t.onto]
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨p i, pm i hi, by simp [p]⟩

def score (A : M) (s : Finset V) (r : ℕ) (f : ℕ → V) :=
  vec (fun i => -toSet A s (f i)) r :: vec (fun i => vec (fun j => A (f i) (f j)) r) r

theorem best (A : M) (hc : s.card = r) :
    ∃ t : Label s r, ∀ e : Label s r, score A s r e.atV ≤ score A s r t.atV := by
  classical
  let key (t : Label s r) (i : Fin r) := t.atV i
  let S := univ.filter (fun f => ∃ t, key t = f)
  let ext (f : Fin r → V) (i : ℕ) := if h : i < r then f ⟨i,h⟩ else 0
  have hmem (t) : key t ∈ S := mem_filter.mpr ⟨mem_univ _, t, rfl⟩
  have hs (t) : score A s r (ext (key t)) = score A s r t.atV := by
    unfold score
    congr 1
    · exact same fun i hi => by simp [ext, hi, key]
    · exact same fun i hi => same fun j hj => by simp [ext, hi, hj, key]
  obtain ⟨z⟩ := Label.exists_label hc
  obtain ⟨_, hx, hm⟩ := exists_max_image S (fun f => score A s r (ext f)) ⟨_, hmem z⟩
  obtain ⟨t, rfl⟩ := (mem_filter.mp hx).2
  exact ⟨t, fun e => by simpa only [hs] using hm (key e) (hmem e)⟩

structure Sorted (A : M) (t : Label s r) : Prop where
  degree : ∀ j k, j < k → k < r → toSet A s (t.atV k) ≤ toSet A s (t.atV j)
  row : ∀ i j k, j < k → k < i → i < r → toSet A s (t.atV j) = toSet A s (t.atV k) →
    (∀ l < r, i < l → A (t.atV l) (t.atV j) = A (t.atV l) (t.atV k)) →
    A (t.atV i) (t.atV j) ≤ A (t.atV i) (t.atV k)

theorem sorted (A : M) (hc : s.card = r) : ∃ t : Label s r, Sorted A t := by
  obtain ⟨t, ht⟩ := best A hc
  refine ⟨t, ?_, ?_⟩
  · intro j k hj hk
    by_contra! h
    apply (ht (swap t j k (by omega) hk)).not_gt
    apply List.Lex.rel
    apply better hk
    · intro l _ hl
      simp only [swap, Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ j) (by omega : l ≠ k)]
    · simpa [swap] using h
  · intro i j k hj hk hi hd he
    by_contra! h
    apply (ht (swap t j k (by omega) (by omega))).not_gt
    unfold score
    have hd' : vec (fun l => -toSet A s (t.atV l)) r =
        vec (fun l => -toSet A s ((swap t j k (by omega) (by omega)).atV l)) r := by
      apply same
      intro l _
      by_cases a : l = j
      · simp [swap, a, hd]
      by_cases b : l = k
      · simp [swap, b, hd]
      simp [swap, Equiv.swap_apply_of_ne_of_ne a b]
    rw [← hd']
    apply List.Lex.cons
    apply better hi
    · intro l hl hil
      apply same
      intro m _
      simp only [swap, Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ j) (by omega : l ≠ k)]
      by_cases a : m = j
      · simp [a, he l hl hil]
      by_cases b : m = k
      · simp [b, he l hl hil]
      simp [Equiv.swap_apply_of_ne_of_ne a b]
    · apply better (show k < r by omega)
      · intro l _ hl
        simp [swap, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ k),
          Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ j) (by omega : l ≠ k)]
      · simpa [swap, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ k)] using h

end Order
