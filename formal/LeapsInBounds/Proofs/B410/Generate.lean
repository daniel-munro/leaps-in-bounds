module
public import LeapsInBounds.Proofs.B410.Lanes

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset

open Lanes

namespace Generate

abbrev Rows := ℕ → ℕ
abbrev Test := Rows → Bool

def extend (i : ℕ) (g d : Rows) (k : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, need, x => need != 0 || k x
  | j+1, need, x =>
    if j+1 < need then true else
    (need == 0 || d j == 0 ||
      (j+1 < i && !x.testBit (j+1) && d j == d (j+1) && g j == g (j+1)) ||
      extend i g d k j (need-1) (x ||| (1 <<< j))) &&
    extend i g d k j need x

def put (i x : ℕ) (g : Rows) : Rows := fun v =>
  g v ||| (if v = i then x else if x.testBit v then 1 <<< i else 0)

def dec (x : ℕ) (d : Rows) : Rows := fun v => if x.testBit v then d v - 1 else d v

def triangle (g : Rows) (i : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => ((g i).testBit j && (g i &&& g j) != 0) || triangle g i j

def bucket (g : Rows) := total (fun j => g j <<< (11*j)) 11 % 1000000007 % 6

def skip (z i : ℕ) (g : Rows) := triangle g i i || (i == 5 && bucket g != z)

def check (p : Test) (z : ℕ) : ℕ → Rows → Rows → Bool
  | 0, g, _ => p g
  | i+1, g, d => extend i g d (fun x => let t := put i x g; skip z i t || check p z i t (dec x d)) i (d i) 0

def run (z : ℕ) (p : Test) (d : Rows) := check p z 11 (fun _ => 0) d

def prefixMask (f : ℕ → Bool) (i j : ℕ) := mask (fun l => decide (j ≤ l) && f l) i

theorem prefix_step (f : ℕ → Bool) {i j : ℕ} (hj : j < i) :
    prefixMask f i j = if f j then prefixMask f i (j+1) ||| (1 <<< j)
      else prefixMask f i (j+1) := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases e : l = j
  · subst l; cases h : f j <;> simp [prefixMask, test_mask, hj, h, Nat.shiftLeft_eq]
  have eq : j ≤ l ↔ j+1 ≤ l := by omega
  split <;> simp [prefixMask, test_mask, eq, Nat.shiftLeft_eq, Ne.symm e]

theorem extend_sound {i : ℕ} {g d : Rows} {k : ℕ → Bool} (m : ℕ)
    (hp : ∀ j < i, m.testBit j = true → 0 < d j)
    (hs : ∀ j, j+1 < i → m.testBit j = true → d j = d (j+1) →
      g j = g (j+1) → m.testBit (j+1) = true)
    (ok : extend i g d k i (countBits i m) 0 = true) :
    k (mask m.testBit i) = true := by
  have work (j : ℕ) (hj : j ≤ i)
      (e : extend i g d k j (countBits j m) (prefixMask m.testBit i j) = true) :
      k (mask m.testBit i) = true := by
    induction j with
    | zero => simpa [extend, countBits, total, prefixMask] using e
    | succ j ih =>
      rw [extend, ite_eq_right (not_lt.mpr (count_le _ _)), Bool.and_eq_true] at e
      apply ih (by omega)
      rw [prefix_step _ hj]
      cases he : m.testBit j
      · simpa [countBits, total, bit, he] using e.2
      · have hb : (decide (j+1 < i) && !(prefixMask m.testBit i (j+1)).testBit (j+1) &&
            (d j == d (j+1)) && (g j == g (j+1))) = false := by
          by_cases hlt : j+1 < i
          · by_cases eq : d j = d (j+1) ∧ g j = g (j+1)
            · simp [prefixMask, test_mask, hlt, hs j hlt he eq.1 eq.2]
            · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
          · simp [hlt]
        have h1 := e.1
        rw [hb] at h1
        have hd := hp j hj he
        simpa [countBits, total, bit, he, Nat.ne_of_gt hd] using h1
  apply work i le_rfl
  have hz : prefixMask m.testBit i i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro l
    by_cases h : l < i <;> simp [prefixMask, test_mask, Nat.not_le.mpr, *]
  rwa [hz]

variable {A : M} {u : V} {r : ℕ} (a : Root A r u)

def full (i : ℕ) := if i < r then a.graph i else 0
def remDeg (n : ℕ) (j : ℕ) := countBits n (full a j)
def past (n : ℕ) (j : ℕ) := if j < n then prefixMask (full a j).testBit r n else full a j

theorem full_test (i j : ℕ) : (full a i).testBit j =
    (decide (i < r) && decide (j < r) && decide (A (a.red.atV i) (a.red.atV j) = 1)) := by
  by_cases hi : i < r <;> simp [full, hi, Root.graph, Label.row, test_mask]

theorem symm (i j : ℕ) : (full a i).testBit j = (full a j).testBit i := by
  rw [full_test, full_test, a.avoid.symm, Bool.and_comm (decide (i < r))]

theorem past_test (n v j : ℕ) :
    (past a n v).testBit j = (decide (v ≥ n ∨ j ≥ n) && (full a v).testBit j) := by
  by_cases hv : v < n
  · by_cases hj : j < r <;> simp [past, hv, prefixMask, test_mask, Nat.not_le.mpr hv, full_test, hj]
  · simp [past, hv, Nat.le_of_not_gt hv]

theorem begin_rows : past a r = fun _ => 0 := by
  funext v
  apply Nat.eq_of_testBit_eq
  intro j
  rw [past_test, full_test]
  by_cases hv : v < r <;> by_cases hj : j < r <;>
    simp [Nat.not_le.mpr, *]

def low (i : ℕ) := mask (full a i).testBit i

theorem put_past (i) : put i (low a i) (past a (i+1)) = past a i := by
  funext v
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [put, Nat.testBit_or, past_test, low, test_mask]
  split
  next e =>
    subst v
    rcases lt_trichotomy j i with lt | eq | gt
    · simp [test_mask, lt]
    · subst j; simp [test_mask, full_test, a.avoid.loopless]
    · simp [test_mask, Nat.succ_le_of_lt gt, Nat.not_lt_of_ge gt.le]
  next ne =>
    rw [symm a i v]
    by_cases hj : j = i
    · subst j
      by_cases hv : v < i
      · cases h : (full a v).testBit i <;>
          simp [hv, Nat.not_le.mpr (show v < i+1 by omega), Nat.shiftLeft_eq]
      · simp [hv, show v ≥ i+1 by omega]
    · simp only [show (v ≥ i+1 ∨ j ≥ i+1) ↔ (v ≥ i ∨ j ≥ i) by omega]
      split <;> simp [Nat.shiftLeft_eq, Ne.symm hj]

theorem dec_rem (i) (d : Rows) (hd : ∀ j < i+1, d j = remDeg a (i+1) j) :
    ∀ j < i, dec (low a i) d j = remDeg a i j := by
  intro j hj
  rw [dec, hd _ (by omega), low, test_mask, symm a i j]
  cases h : (full a j).testBit i <;> simp [hj, remDeg, countBits, total, bit, h]

theorem rem_same {i j k} (hi : i < r) (_hj : j ≤ i) (_hk : k ≤ i)
    (hd : remDeg a (i+1) j = remDeg a (i+1) k) (hg : past a (i+1) j = past a (i+1) k) :
    remDeg a r j = remDeg a r k := by
  have work (n) (hn : i < n) : remDeg a n j = remDeg a n k := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : i = n
      · subst n; exact hd
      have hh := congrArg (fun m => Nat.testBit m n) hg
      simp only [past_test, show n ≥ i+1 by omega, or_true, decide_true, Bool.true_and] at hh
      have he := ih (by omega)
      unfold remDeg countBits at *
      rw [total, total, he, bit, bit, hh]
  exact work r hi

theorem rem_size {j} (hj : j < r) :
    (remDeg a r j : ℤ) = toSet A (redSet A u) (a.red.atV j) := by
  rw [remDeg, full, ite_eq_left hj]
  exact a.red.size a.avoid _

theorem free (hr : ∀ i, deg A i = 11) (i n : ℕ) : triangle (past a i) i n = false := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [triangle, ih, Bool.or_false]
    by_cases h : (past a i i).testBit j = true
    · have eq : past a i i &&& past a i j = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and, Nat.zero_testBit]
        apply Bool.eq_false_iff.mpr
        intro hh
        simp only [past_test, full_test, Bool.and_eq_true, decide_eq_true_eq] at h hh
        have := k4_sum a.avoid
          (a.hit h.2.1.1) (a.hit h.2.1.2) (a.hit hh.1.2.1.2) h.2.2 hh.1.2.2 hh.2.2.2
        simp only [hr] at this
        omega
      simp [eq]
    simp [h]

theorem complete (hr : ∀ i, deg A i = 11) (hs : Order.Sorted A a.red) {p : Test} {d : Rows}
    (hd : ∀ j < r, d j = remDeg a r j) (ok : ∀ z < 6, check p z r (fun _ => 0) d = true) : p (full a) = true := by
  let z := bucket (past a 5)
  have work (n) (hn : n ≤ r) (ds : Rows) (hds : ∀ j < n, ds j = remDeg a n j)
      (e : check p z n (past a n) ds = true) : p (full a) = true := by
    induction n generalizing ds with
    | zero => simpa [check, show past a 0 = full a by funext v; simp [past]] using e
    | succ i ih =>
      rw [check, hds i (by omega), remDeg, countBits, total, bit, full_test,
        a.avoid.loopless] at e
      simp only [zero_ne_one, decide_false, Bool.and_false, Bool.toNat_false, add_zero] at e
      apply ih (by omega) _ (dec_rem a i ds hds)
      rw [← put_past]
      have hy : skip z i (past a i) = false := by
        rw [skip, free a hr]
        by_cases f : i = 5 <;> simp [f,z]
      rw [← put_past] at hy
      suffices v : (skip z i (put i (low a i) (past a (i+1))) ||
          check p z i (put i (low a i) (past a (i+1))) (dec (low a i) ds)) = true by
        simpa only [hy, Bool.false_or] using v
      exact extend_sound (full a i) (k := fun x => let g := put i x (past a (i+1))
        skip z i g || check p z i g (dec x ds)) (by
        intro j hj he
        rw [hds _ (by omega), remDeg, countBits, total, bit, symm a j i, he]
        simp) (by
        intro j hj he eq eg
        rw [hds j (by omega), hds _ (by omega)] at eq
        have hd' := rem_same a hn (by omega : j ≤ i) (by omega : j+1 ≤ i) eq eg
        have hdeg := congrArg Nat.cast (α := ℕ) (β := ℤ) hd'
        rw [rem_size a (by omega), rem_size a (by omega)] at hdeg
        have lex := hs.row i j (j+1) (by omega) hj hn hdeg
        have hlt : j < r := by omega
        have hlt' : j+1 < r := by omega
        have cmp := lex (by
          intro l hl hil
          have hp := congrArg (fun m => Nat.testBit m l) eg
          simp only [past_test, show l ≥ i+1 by omega, or_true, decide_true, Bool.true_and,
            symm a j l, symm a (j+1) l, full_test, hl, hlt, hlt'] at hp
          rcases a.avoid.binary (a.red.atV l) (a.red.atV j) with b | b <;>
            rcases a.avoid.binary (a.red.atV l) (a.red.atV (j+1)) with c | c <;>
            simp_all only [zero_ne_one, decide_false, decide_true, Bool.false_eq_true,
              Bool.true_eq_false])
        simp only [full_test, show i < r from hn, hlt, hlt', decide_true, Bool.true_and,
          decide_eq_true_eq] at he ⊢
        rcases a.avoid.binary (a.red.atV i) (a.red.atV (j+1)) with b | b <;> omega) e
  apply work r le_rfl d hd
  rw [begin_rows]
  exact ok z (Nat.mod_lt _ (by decide))

end Generate

end

section
open Finset

open Lanes

namespace Generate

def profile (k : ℕ) (j : ℕ) := if j < k then 3 else if j = 10 then 10-k else 2

theorem profile_eq (d : Rows) (hm : ∀ i j, i < j → j < 11 → d j ≤ d i)
    (hu : ∀ i < 11, d i ≤ 3) (hs : total d 11 = 30) :
    ∃ k, (k = 8 ∨ k = 9 ∨ k = 10) ∧ ∀ j < 11, profile k j = d j := by
  have h0 := hu 0 (by decide)
  have h1 := hm 0 1 (by decide) (by decide)
  have h2 := hm 1 2 (by decide) (by decide)
  have h3 := hm 2 3 (by decide) (by decide)
  have h4 := hm 3 4 (by decide) (by decide)
  have h5 := hm 4 5 (by decide) (by decide)
  have h6 := hm 5 6 (by decide) (by decide)
  have h7 := hm 6 7 (by decide) (by decide)
  have h8 := hm 7 8 (by decide) (by decide)
  have h9 := hm 8 9 (by decide) (by decide)
  have h10 := hm 9 10 (by decide) (by decide)
  simp only [total] at hs
  have hl : 3 ≤ d 7 := by
    by_contra! h
    have := Nat.le_of_lt_succ h
    linarith
  have pre : ∀ j < 8, d j = 3 := by
    intro j hj
    have := hu j (by omega)
    by_cases h : j = 7
    · subst j; omega
    have := hm j 7 (by omega) (by decide)
    omega
  rw [pre 0 (by decide), pre 1 (by decide), pre 2 (by decide), pre 3 (by decide),
    pre 4 (by decide), pre 5 (by decide), pre 6 (by decide), pre 7 (by decide)] at hs
  have := hu 8 (by decide)
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 hl
  by_cases e : d 8 = 2
  · refine ⟨8, by decide, fun j hj => ?_⟩
    unfold profile
    split
    · exact (pre j (by omega)).symm
    · interval_cases j <;> simp <;> omega
  by_cases f : d 9 = 2
  · refine ⟨9, by decide, fun j hj => ?_⟩
    by_cases h : j < 8
    · simp [profile, show j < 9 by omega, pre _ h]
    interval_cases j <;> simp [profile] <;> omega
  refine ⟨10, by decide, fun j hj => ?_⟩
  by_cases h : j < 8
  · simp [profile, show j < 10 by omega, pre _ h]
  interval_cases j <;> simp [profile] <;> omega

theorem cover11 {A : M} {u : V} (h : Avoid A) (hr : ∀ i, deg A i = 11)
    (he : ∑ i ∈ redSet A u, toSet A (redSet A u) i = 30)
    (p : Test) (hp : ∀ k, k = 8 ∨ k = 9 ∨ k = 10 → ∀ z < 6, run z p (profile k) = true) :
    ∃ a : Root A 11 u, p (full a) = true := by
  have hc : (redSet A u).card = 11 := by have := redSet_card h u; rw [hr] at this; omega
  obtain ⟨e, hs⟩ := Order.sorted A hc
  let a : Root A 11 u := ⟨h, fun i => by rw [hr, hr], by rw [hr]; rfl, e⟩
  have hd {j} (hj : j < 11) := rem_size a hj
  obtain ⟨k, hk, hdeg⟩ := profile_eq (remDeg a 11) (by
    intro i j hi hj
    exact Nat.cast_le (α := ℤ) |>.mp (by rw [hd hj, hd (by omega)]; exact hs.degree _ _ hi hj))
    (by
      intro i hi
      have hq := h.red_cap _ _ (a.hit hi)
      rw [← red_sum h, ← hd hi] at hq
      omega)
    (by
      rw [total_eq]
      have hsum : (∑ j ∈ range 11, (remDeg a 11 j : ℤ)) = 30 := by
        rw [← he, a.red.sum]
        exact sum_congr rfl fun _ hj => hd (mem_range.mp hj)
      exact_mod_cast hsum)
  exact ⟨a, complete a hr hs hdeg (hp k hk)⟩

end Generate

end

section
open Finset

open Lanes

namespace Catalog
open Generate

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_eq {f : ℕ → Bool} {n} : every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih => rw [every, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

abbrev unpack := field

def row (r key i : ℕ) := if i < r then unpack r key i else 0

def code (r : ℕ) (g : Rows) := total (fun i => g i <<< (r*i)) r

def cert (r : ℕ) (g : Rows) (key pm : ℕ) : Bool :=
  let p := unpack 4 pm
  every (fun i => p i < r && every (fun j => p i != p j) i &&
    mask (fun j => (g (p i)).testBit (p j)) r == row r key i) r

theorem cert_sound {A : M} {u : V} {r : ℕ} (a : Root A r u) {key pm}
    (hc : cert r (full a) key pm = true) : ∃ t : Root A r u, full t = row r key := by
  let p := unpack 4 pm
  simp only [cert, every_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at hc
  let f (i) := a.red.atV (p i)
  have hp (i) (hi : i < r) : p i < r := (hc i hi).1.1
  have inj : Set.InjOn f ↑(range r) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq := a.red.inj (mem_range.mpr (hp i hi')) (mem_range.mpr (hp j hj')) he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hc j hj').1.2 i h eq.symm)
    · exact h
    · exact False.elim ((hc i hi').1.2 j h eq)
  have onto : (range r).image f = redSet A u := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact a.red.mem (hp i (mem_range.mp hi))
    · rw [card_image_of_injOn inj, card_range]
      have := redSet_card a.avoid u
      have := a.degree
      omega
  let t : Root A r u := {a with red := ⟨f, inj, onto⟩}
  refine ⟨t, ?_⟩
  funext i
  by_cases hi : i < r
  · rw [← (hc i hi).2]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [full_test, test_mask, full_test]
    by_cases hj : j < r
    · simp only [hi, hj, (hc i hi).1.1, (hc j hj).1.1, decide_true, Bool.true_and]
      rfl
    · simp [hj]
  · simp [full, row, hi]

structure Table where
  size : ℕ
  graphs : List String
  slots : ℕ
  offsets : List String
  hints : List String

-- A symmetric graph needs just the 55 bits above the diagonal.
-- Repeat each strip in every 11-bit row, then mask to space the bits 12 apart.
def get (t : Table) (i : ℕ) :=
  let x := keyAt t.graphs i
  total (fun j =>
    let strip := field (j+1) (x >>> (j*(j+1)/2)) 0
    let diag := (strip * ((2^121-1)/2047)) &&& ((2^132-1)/4095)
    let k := 10-j
    (diag <<< k) + (diag <<< (11*k))) 10

-- Decode a permutation by successive choices from a shrinking array of nibbles.
def order11 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, a =>
    let j := k % (n+1)
    let x := unpack 4 a j
    let b := a ^^^ ((x ^^^ unpack 4 a n) <<< (4*j))
    x + 16 * order11 n (k / (n+1)) b

-- Only decode the block containing the requested entry.
def lookup (width count : ℕ) (blocks : List String) (i : ℕ) :=
  field width (keyAt blocks (i / count)) (i % count)

def hint (t : Table) (key : ℕ) :=
  let off := lookup 10 14 t.offsets ((key / t.slots) % 256)
  let z := lookup 34 4 t.hints ((key + off) % t.slots)
  (z >>> 26) <<< 44 ||| order11 11 (z &&& 67108863) 0xa9876543210

def verify (t : Table) (r : ℕ) (g : Rows) :=
  let h := hint t (code r g % 1000000007)
  let i := h >>> 44
  i < t.size && cert r g (get t i) h

theorem verify_sound {A : M} {u : V} {r : ℕ} (a : Root A r u) {t : Table}
    (hc : verify t r (full a) = true) :
    ∃ i < t.size, ∃ z : Root A r u, full z = row r (get t i) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨_, hc.1, cert_sound a hc.2⟩

end Catalog

end

section
open Finset

open Lanes

namespace W17
open Generate

def sumOn (m : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => if m.testBit n then sumOn m f n + f n else sumOn m f n

def score (r : ℕ) (g : Rows) (m : ℕ) (k : ℤ) :=
  let b := 27 - (r : ℤ)
  let d (i) : ℤ := countBits r (g i)
  b * k * (k+1) +
    sumOn m (fun i => 2 * ((countBits r (m &&& g i) : ℤ) - k) * (28 - 2 * (r : ℤ) + d i)) r +
    sumOn m (fun i => sumOn m (fun j =>
      let c : ℤ := countBits r (g i &&& g j)
      if i = j then 0 else if (g i).testBit j then 2 - b - c
      else 11 - (r : ℤ) + d i + d j - c) r) r

def sel (m n : ℕ) := (range n).filter (fun i => m.testBit i)

theorem sum_eq (m f n) : sumOn m f n = ∑ i ∈ sel m n, f i := by
  rw [sel, sum_filter]
  induction n with
  | zero => simp [sumOn]
  | succ n ih => rw [sumOn, sum_range_succ, ih]; split <;> simp_all

variable {A : M} {u : V} {r : ℕ} (a : Root A r u)

theorem sound (m : ℕ) (k : ℤ) (hk : 3 ≤ k) : 0 ≤ score r (full a) m k := by
  let S := (sel m r).image a.red.atV
  have sub : S ⊆ redSet A u := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact a.red.mem (mem_range.mp (mem_filter.mp hi).1)
  have he (f : V → ℤ) : ∑ v ∈ S, f v = ∑ i ∈ sel m r, f (a.red.atV i) :=
    sum_image (a.red.inj.mono (by intro i hi; exact (mem_filter.mp hi).1))
  have hs (i) (hi : i ∈ sel m r) : full a i = a.graph i := by
    rw [full, ite_eq_left (mem_range.mp (mem_filter.mp hi).1)]
  have ds (i) (hi : i ∈ sel m r) :
      (countBits r (m &&& full a i) : ℤ) = toSet A S (a.red.atV i) := by
    rw [hs i hi, countBits, total_eq, toSet, he, sel, sum_filter]
    push_cast
    apply sum_congr rfl
    intro j hj
    rw [← a.red.entry a.avoid (a.red.atV i) (mem_range.mp hj)]
    cases e : m.testBit j <;> simp [bit, Root.graph, e]
  have upper (v) (hv : v ∈ S) : toSet A S v ≤ k := by
    have hu := a.avoid.red_cap u v (mem_filter.mp (sub hv)).2
    rw [← red_sum a.avoid] at hu
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
      rcases a.avoid.binary v i with f | f <;> omega)).trans (hu.trans hk)
  have h := w17_subset_convexity a.avoid u a.max S sub k upper
  dsimp only at h
  rw [a.degree, he, he] at h
  unfold score
  simp only [sum_eq]
  norm_num only [Nat.cast_ofNat, show (28 : ℤ) - 1 = 27 by decide,
    show (3 : ℤ) - 1 = 2 by decide, show (9 : ℤ) + 2 = 11 by decide] at h
  refine h.trans_eq ?_
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    rw [ds i hi, hs i hi, Root.graph, a.red.size a.avoid]
  · apply sum_congr rfl
    intro i hi
    rw [he]
    apply sum_congr rfl
    intro j hj
    have hij : a.red.atV i = a.red.atV j ↔ i = j :=
      ⟨fun e => a.red.inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e, congrArg _⟩
    rw [hs i hi, hs j hj, Root.graph, Root.graph, a.red.joint a.avoid,
      a.red.size a.avoid, a.red.size a.avoid, a.red.test _ (mem_range.mp (mem_filter.mp hj).1)]
    simp only [hij, decide_eq_true_eq]

end W17
