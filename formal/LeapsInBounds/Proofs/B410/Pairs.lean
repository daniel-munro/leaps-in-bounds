module
public import LeapsInBounds.Proofs.B410.Graphs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
namespace PairKernel

open Lanes

structure Instance where
  n : Nat
  d : Nat
  h : List Nat
  x : List Nat
  deg : List Nat
  u : Nat
  v : Nat
  ys : List Nat
  zs : List Nat

def Instance.r (a : Instance) := a.x.length
def Instance.b (a : Instance) := a.n - a.r - 1

def traceAt (a : Instance) (w : ℕ) := mask (fun i => a.x[i]!.testBit w) a.r

def blocked (a : Instance) (w : ℕ) :=
  mask (fun j => j == w || (a.d != 11 && countBits a.r (traceAt a w &&& traceAt a j) > 3)) a.b

def merge (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | n+1 => merge f start n &&& f n

def choices (a : Instance) (w : ℕ) : ℕ :=
  let b := a.b
  let m := traceAt a w
  let s := countBits a.r m
  let u := units 8 b
  let sizes := countWord 8 b ((1 <<< b) - 1)
  let start := ge 7 b sizes ((b - 10) * u) &&&
    ge 7 b (a.d * u) (sizes + s * u) &&& ge 7 b 0 (countWord 8 b (blocked a w))
  merge (fun i =>
    let seen := countBits a.r (a.h[i]! &&& m)
    let common := seen * u + countWord 8 b a.x[i]!
    if m.testBit i then ge 7 b (3 * u) common
    else ge 7 b (sizes + (s + a.deg[i]! + 11) * u) (common + a.n * u)) start a.r

def encode (l : List Nat) : Nat := l.foldl (fun acc m => acc ||| (1 <<< (8*m))) 0

def blockedPair (a : Instance) : Bool :=
  let r := a.r
  let b := a.b
  let p := traceAt a a.u
  let q := traceAt a a.v
  choices a a.u == encode a.ys && choices a a.v == encode a.zs &&
    a.ys.all fun y => a.zs.all fun z =>
      let cn := countBits r (p &&& q) + countBits b (y &&& z)
      let total := countBits r p + countBits r q + countBits b y + countBits b z
      (y.testBit a.v != z.testBit a.u) ||
        if y.testBit a.v then decide (3 < cn) else decide (total + 11 < a.n + cn)

end PairKernel

end

section
namespace PairKernel

open Lanes

theorem merge_test (f : ℕ → ℕ) (s n p : ℕ) :
    (merge f s n).testBit p = true ↔ s.testBit p = true ∧ ∀ i < n, (f i).testBit p = true := by
  induction n with
  | zero => simp [merge]
  | succ n ih =>
    rw [merge, Nat.testBit_and, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_assoc]

def legal (a : Instance) (w y : ℕ) : Prop :=
  let m := traceAt a w
  let s := countBits a.r m
  let k := countBits a.b y
  ((a.b - 10 ≤ k ∧ k + s ≤ a.d) ∧ countBits a.b (blocked a w &&& y) ≤ 0) ∧
  ∀ i < a.r,
    let c := countBits a.r (a.h[i]! &&& m) + countBits a.b (a.x[i]! &&& y)
    if m.testBit i then c ≤ 3 else c + a.n ≤ k + (s + a.deg[i]! + 11)

theorem choices_iff {a : Instance} {w y : ℕ} (hy : y < 2^a.b)
    (hn : a.n ≤ 28) (hr : a.r ≤ 12) (hd : a.d ≤ 12) (hg : ∀ i < a.r, a.deg[i]! ≤ 12) :
    (choices a w).testBit (8*y) = true ↔ legal a w y := by
  have hb : a.b ≤ 28 := by unfold Instance.b; omega
  have hs := count_le a.r (traceAt a w)
  have read8 {f g : ℕ → ℕ} (hf : ∀ i < 2^a.b, f i < 128) (hg' : ∀ i < 2^a.b, g i < 128) :
      (ge 7 a.b (pack 8 (2^a.b) f) (pack 8 (2^a.b) g)).testBit (8*y) = true ↔ g y ≤ f y := by
    rw [test_ge (p := 7) hy hf hg', decide_eq_true_eq]
  have sz (i) (_ : i < 2^a.b) : countBits a.b i < 128 := by have := count_le a.b i; omega
  have hb0 : ge 7 a.b 0 (countWord 8 a.b (blocked a w)) =
      ge 7 a.b (pack 8 (2^a.b) (fun _ => 0)) (countWord 8 a.b (blocked a w)) := by rw [zero]
  unfold choices
  simp only [hb0]
  simp only [legal, merge_test, Nat.testBit_and, Bool.and_eq_true,
    countWord_eq, scalar, plus, count_ones]
  apply and_congr
  · rw [read8 sz (fun _ _ => by omega), read8 (fun _ _ => by omega)
        (fun i _ => by have := count_le a.b i; omega),
      read8 (fun _ _ => by decide) (fun i _ => by have := count_le a.b (blocked a w &&& i); omega)]
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have := hg i hi
    have := count_le a.r (a.h[i]! &&& traceAt a w)
    split
    · exact read8 (fun _ _ => by decide) (fun j _ => by have := count_le a.b (a.x[i]! &&& j); omega)
    · exact read8 (fun j _ => by have := count_le a.b j; omega)
        (fun j _ => by have := count_le a.b (a.x[i]! &&& j); omega)

theorem encoded {l : List ℕ} {m : ℕ} (h : (encode l).testBit (8*m) = true) : m ∈ l := by
  suffices ∀ (u : ℕ), (l.foldl (fun acc j => acc ||| (1 <<< (8*j))) u).testBit (8*m) = true →
      u.testBit (8*m) = true ∨ m ∈ l by simpa using this 0 h
  clear h
  induction l with
  | nil => simp
  | cons j l ih =>
    intro u hu
    rcases ih _ hu with h | h
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inl (by omega)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

end PairKernel

end

section
open Finset

open Lanes

namespace PairKernel

variable {A : M} {u : V} {r : ℕ} {a : Instance}

structure Models (t : Root A r u) (e : Label (blueSet A u) a.b) : Prop where
  hn : a.n = 28
  hr : a.r = r
  hd : a.d = r
  branch : r = 11 ∨ r = 12
  H : ∀ i < r, a.h[i]! = t.graph i
  X : ∀ i < r, a.x[i]! = e.row A (t.red.atV i)
  D : ∀ i < r, (a.deg[i]! : ℤ) = deg A (t.red.atV i)

namespace Models

variable {t : Root A r u} {e : Label (blueSet A u) a.b} (h : Models t e)
include h

theorem trace {w} (hw : w < a.b) : traceAt a w = t.red.row A (e.atV w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [traceAt, Label.row, test_mask, test_mask, h.hr]
  by_cases hi : i < r
  · rw [h.X i hi, e.test _ hw, t.avoid.symm]
  · simp [hi]

theorem size {w} (hw : w < a.b) :
    (countBits a.r (traceAt a w) : ℤ) + countBits a.b (e.row A (e.atV w)) = deg A (e.atV w) := by
  have ha := (mem_filter.mp (e.mem hw)).2.2
  rw [h.hr, h.trace hw, t.red.size t.avoid, e.size t.avoid, deg, split_univ t.avoid u,
    t.avoid.symm (e.atV w) u, ha, zero_add]; rfl

theorem outside_joint {w j} (hw : w < a.b) (hj : j < a.b) :
    (countBits a.r (traceAt a w &&& traceAt a j) : ℤ) +
      countBits a.b (e.row A (e.atV w) &&& e.row A (e.atV j)) =
        common A (e.atV w) (e.atV j) := by
  have ha := (mem_filter.mp (e.mem hw)).2.2
  rw [h.hr, h.trace hw, h.trace hj, t.red.joint t.avoid, e.joint t.avoid,
    joint_split t.avoid u, t.avoid.symm (e.atV w) u, ha, zero_mul, zero_add]

theorem clear {w} (hw : w < a.b) :
    countBits a.b (blocked a w &&& e.row A (e.atV w)) = 0 := by
  rw [countBits, total_eq]
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  rw [bit, Nat.testBit_and, e.test _ hj']
  by_cases ha : A (e.atV w) (e.atV j) = 1
  · have ne : j ≠ w := by rintro rfl; exact red_ne t.avoid ha rfl
    have hc := t.avoid.red_cap _ _ ha
    have he := h.outside_joint hw hj'
    have h3 : countBits a.r (traceAt a w &&& traceAt a j) ≤ 3 := by omega
    simp [blocked, test_mask, ne, Nat.not_lt_of_ge h3]
  · simp [ha]

theorem cross {i w} (hi : i < r) (hw : w < a.b) :
    (countBits a.r (a.h[i]! &&& traceAt a w) : ℤ) +
      countBits a.b (a.x[i]! &&& e.row A (e.atV w)) =
        common A (t.red.atV i) (e.atV w) := by
  have ha := (mem_filter.mp (e.mem hw)).2.2
  rw [h.hr, h.H i hi, Root.graph, h.trace hw, h.X i hi, t.red.joint t.avoid, e.joint t.avoid,
    joint_split t.avoid u, t.avoid.symm (e.atV w) u, ha, mul_zero, zero_add]

theorem actual_choice {w} (hw : w < a.b) :
    (choices a w).testBit (8 * e.row A (e.atV w)) = true := by
  have hn := h.hn
  have hr := h.hr
  have hd := h.hd
  have := h.branch
  have := t.degree
  have hc := t.max (e.atV w)
  have hy : e.row A (e.atV w) < 2^a.b := mask_lt _ _
  rw [choices_iff hy (by omega) (by omega) (by omega) (fun i hi => by
    have := h.D i (by omega)
    have := t.max (t.red.atV i)
    omega)]
  have hs := h.size hw
  refine ⟨⟨⟨?_, by omega⟩, le_of_eq (h.clear hw)⟩, ?_⟩
  · have hb := (t.outside (e.mem hw)).2
    have hc' := e.size t.avoid (e.atV w)
    unfold Instance.b
    unfold Instance.b at hc'
    omega
  · intro i hi
    have hi' : i < r := by omega
    have he := h.cross hi' hw
    have hh : (traceAt a w).testBit i = decide (A (t.red.atV i) (e.atV w) = 1) := by
      rw [h.trace hw, t.red.test _ hi', t.avoid.symm]
    have hn' : t.red.atV i ≠ e.atV w := by
      have ha := (mem_filter.mp (e.mem hw)).2.2
      have := t.hit hi'
      intro eq
      rw [eq] at this
      omega
    have := h.D i hi'
    rcases t.avoid.binary (t.red.atV i) (e.atV w) with f | f
    · have hb := t.avoid.blue_cap _ _ hn' f
      rw [blue_common_on_pair t.avoid _ _ hn', f] at hb
      rw [hh, f, ite_eq_right (by decide : ¬decide ((0 : ℤ) = 1) = true)]
      omega
    · have := t.avoid.red_cap _ _ f
      simp only [hh, f, decide_true, ↓reduceIte]
      omega

theorem blockedPair_false (hu : a.u < a.b) (hv : a.v < a.b) (hne : a.u ≠ a.v)
    (hc : blockedPair a = true) : False := by
  simp only [blockedPair, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  have hy := h.actual_choice hu
  have hz := h.actual_choice hv
  rw [hc.1.1] at hy
  rw [hc.1.2] at hz
  have fail := hc.2 _ (encoded hy) _ (encoded hz)
  rw [e.test _ hv, e.test _ hu, t.avoid.symm (e.atV a.v) (e.atV a.u)] at fail
  have he := h.outside_joint hu hv
  have h1 := h.size hu
  have h2 := h.size hv
  have hn := h.hn
  have ne : e.atV a.u ≠ e.atV a.v :=
    fun eq => hne (e.inj (mem_range.mpr hu) (mem_range.mpr hv) eq)
  rcases t.avoid.binary (e.atV a.u) (e.atV a.v) with f | f
  · have hb := t.avoid.blue_cap _ _ ne f
    rw [blue_common_on_pair t.avoid _ _ ne, f] at hb
    simp [f] at fail
    omega
  · have := t.avoid.red_cap _ _ f
    simp [f] at fail
    omega

end Models
end PairKernel

end

section
open Finset

open Lanes

namespace Gram
open Generate

variable {A : M} {u : V}

abbrev E (A : M) := deficit 3 9 A

theorem formula (hr : ∀ i, deg A i = 11) (i j) :
    E A i j = 5 - 2 * A i j - common A i j + if i = j then 6 else 0 := by
  unfold E deficit
  rw [hr, hr]
  split <;> ring

theorem symmetric (h : Avoid A) (hr : ∀ i, deg A i = 11) (i j) : E A i j = E A j i := by
  rw [formula hr, formula hr, ← card_redCommon h, ← card_redCommon h, redCommon, redCommon,
    inter_comm, h.symm i j]
  simp only [eq_comm (a := i) (b := j)]

theorem row (hr : ∀ i, deg A i = 11) (i) : ∑ j, E A i j = 3 := by
  change rowDeficit 3 9 A i = _
  rw [deficit_row_sum]
  simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  change _ - 2 * (deg A i * 11) = _
  rw [hr]; norm_num

theorem commute (h : Avoid A) (hr : ∀ i, deg A i = 11) (i j) :
    ∑ k, A i k * E A k j = ∑ k, E A i k * A k j := by
  have hc : ∑ k, A i k * common A k j = ∑ k, common A i k * A k j := by
    simp only [common, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  have h1 : (∑ k, A i k) = 11 := hr _
  have h2 : (∑ k, A k j) = 11 := (sum_congr rfl fun k _ => h.symm k j).trans (hr _)
  simp only [formula hr, mul_add, add_mul, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero,
    zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    mul_left_comm (A i _) 2, mul_assoc (2 : ℤ), hc, ← sum_mul, ← mul_sum, h1, h2]
  ring

structure Regular (a : Root A 11 u) : Prop where
  reg : ∀ i, deg A i = 11
  edges : ∑ i ∈ redSet A u, toSet A (redSet A u) i = 30

variable {a : Root A 11 u} (ha : Regular a)
include ha

omit ha in
include a in
theorem red_slack {v} (hv : v ∈ redSet A u) :
    E A u v = 3 - toSet A (redSet A u) v := by
  rw [red_sum a.avoid, red_common a.avoid u v (mem_filter.mp hv).2]; unfold E; ring

theorem blue_zero {w} (hw : w ∈ blueSet A u) : E A u w = 0 := by
  have h := row ha.reg u
  rw [split_univ a.avoid u, show E A u u = 0 from deficit_diag a.avoid _,
    sum_congr rfl (fun _ hi => red_slack (a := a) hi), sum_sub_distrib, ha.edges,
    sum_const, nsmul_eq_mul, redSet_card a.avoid, ha.reg] at h
  have hn (i) (_ : i ∈ blueSet A u) : 0 ≤ E A u i := deficit_nonnegative a.avoid u i
  have le := single_le_sum hn hw
  have := hn _ hw
  omega

theorem five {w} (hw : w ∈ blueSet A u) : toSet A (redSet A u) w = 5 := by
  obtain ⟨hne, e⟩ := (mem_filter.mp hw).2
  rw [red_sum a.avoid, blue_pair_red_common 3 9 u w hne.symm e, ha.reg, ha.reg,
    show deficit 3 9 A u w = 0 from blue_zero ha hw]
  norm_num

theorem red_budget (v : V) :
    ∑ i ∈ redSet A u, E A v i = ∑ i ∈ redSet A u, A v i * (3 - toSet A (redSet A u) i) := by
  have he := commute a.avoid ha.reg u v
  have e1 : ∑ k, A u k * E A k v = ∑ k ∈ redSet A u, E A v k := by
    rw [redSet, sum_filter]
    apply sum_congr rfl
    intro k _
    rw [symmetric a.avoid ha.reg k v]
    rcases a.avoid.binary u k with h | h <;> simp [h]
  rw [e1, split_univ a.avoid u (fun k => E A u k * A k v),
    show E A u u = 0 from deficit_diag a.avoid _, zero_mul, zero_add,
    sum_eq_zero (s := blueSet A u) (fun k hk => by rw [blue_zero ha hk, zero_mul]), add_zero] at he
  rw [he]
  exact sum_congr rfl fun i hi => by rw [red_slack (a := a) hi, a.avoid.symm i v, mul_comm]

def q (g : Rows) (i : ℕ) := countBits 11 (g i)
def stubs (g : Rows) (i : ℕ) := total (fun j => bit (g i) j * (3 - q g j)) 11
def slack (a : Root A 11 u) (i j : ℕ) := (E A (a.red.atV i) (a.red.atV j)).toNat

omit ha in
theorem slack_eq (i j) : (slack a i j : ℤ) = E A (a.red.atV i) (a.red.atV j) :=
  Int.toNat_of_nonneg (deficit_nonnegative a.avoid _ _)

omit ha in
theorem q_eq {i} (hi : i < 11) :
    (q (full a) i : ℤ) = toSet A (redSet A u) (a.red.atV i) := by
  rw [q, full, ite_eq_left hi]; exact a.red.size a.avoid _

omit ha in
theorem q_le {i} (hi : i < 11) : q (full a) i ≤ 3 := by
  have := a.avoid.red_cap u _ (a.hit hi)
  rw [← red_sum a.avoid, ← q_eq hi] at this
  omega

theorem stub_eq {i} (hi : i < 11) : total (slack a i) 11 = stubs (full a) i := by
  have he := red_budget ha (a.red.atV i)
  rw [a.red.sum, a.red.sum] at he
  apply Nat.cast_injective (R := ℤ)
  rw [total_eq, stubs, total_eq]
  push_cast
  simp only [slack_eq]
  rw [he]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (q_le (a := a) hj'), q_eq hj', full, ite_eq_left hi, Root.graph,
    a.red.entry a.avoid _ hj']
  rfl

theorem gram_entry (e : Label (blueSet A u) 16) {i j} (hi : i < 11) (hj : j < 11) :
    (countBits 16 (e.row A (a.red.atV i) &&& e.row A (a.red.atV j)) : ℤ) =
      4 - 2 * (bit (full a i) j : ℤ) - countBits 11 (full a i &&& full a j) +
      (if i = j then 6 else 0) - slack a i j := by
  have he := formula ha.reg (a.red.atV i) (a.red.atV j)
  rw [joint_split a.avoid u, a.avoid.symm (a.red.atV i) u, a.avoid.symm (a.red.atV j) u,
    a.hit hi, a.hit hj] at he
  have hij : a.red.atV i = a.red.atV j ↔ i = j :=
    ⟨fun eq => a.red.inj (mem_range.mpr hi) (mem_range.mpr hj) eq, congrArg _⟩
  rw [e.joint a.avoid, full, full, ite_eq_left hi, ite_eq_left hj, Root.graph, Root.graph,
    a.red.entry a.avoid _ hj, a.red.joint a.avoid, slack_eq]
  simp only [hij] at he
  linarith

end Gram
