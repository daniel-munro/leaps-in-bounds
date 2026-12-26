module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-! Increasing relabelling and the k gaps, including the last. -/
@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {k r : ℕ} {g : Fin k → ℕ}

/-- Cuts start at the root. The terminal cut r is a sentinel, never a level. -/
structure Frame (r : ℕ) (g : Fin k → ℕ) where
  cut : ℕ → ℕ
  start : cut 0 = 0
  stop : cut k = r
  step : ∀ i : Fin k, cut (i.val+1) = cut i + 1 + g i

namespace Frame
variable (s : Frame r g)

lemma mono {i j : ℕ} (h : i < j) (hj : j ≤ k) : s.cut i < s.cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ht := s.step ⟨j, by omega⟩
    simp only at ht
    by_cases e : i = j
    · subst i; omega
    have := ih (by omega) (by omega)
    omega

lemma bound (i : Fin k) : s.cut (i.val+1) ≤ r := by
  refine le_trans ?_ s.stop.le
  rcases lt_or_eq_of_le (show i.val+1 ≤ k from i.isLt) with h | h
  · exact (s.mono h le_rfl).le
  · rw [h]

def old (i : Fin k) : Fin r := ⟨s.cut i, lt_of_lt_of_eq (s.mono i.isLt le_rfl) s.stop⟩
def fresh (i : Fin k) (x : Fin (g i)) : Fin r :=
  ⟨s.cut i + 1 + x, by have := s.bound i; have := s.step i; omega⟩

lemma strict : StrictMono s.old := fun _ j h => s.mono h (Nat.le_of_lt j.isLt)
lemma strictGap (i : Fin k) : StrictMono (s.fresh i) := by
  intro x y h
  simp only [fresh, Fin.lt_def] at *
  omega

def Slot (i : Fin k) (x : Fin r) := s.cut i < x.val ∧ x.val < s.cut (i.val+1)
lemma slot (i : Fin k) (x : Fin (g i)) : s.Slot i (s.fresh i x) := by
  simp only [Slot, fresh, s.step i]
  omega

lemma in_slot {i : Fin k} {x : Fin r} (h : s.Slot i x) : ∃ a, s.fresh i a = x := by
  unfold Slot at h
  have := s.step i
  refine ⟨⟨x.val - (s.cut i + 1), by omega⟩, Fin.ext ?_⟩
  simp only [fresh]
  omega

lemma before {i j : Fin k} (h : i < j) : s.cut (i.val+1) ≤ s.cut j := by
  rcases lt_or_eq_of_le (show i.val+1 ≤ j.val from h) with h | h
  · exact (s.mono h (Nat.le_of_lt j.isLt)).le
  · rw [h]

lemma old_lt {i j : Fin k} {x : Fin r} (hx : s.Slot i x) :
    s.old j < x ↔ j ≤ i := by
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (s.before h')) ((show s.cut j < x.val from h).trans hx.2)
  · intro h
    exact lt_of_le_of_lt (s.strict.monotone h) (show s.old i < x from hx.1)

lemma lt_old {i j : Fin k} {x : Fin r} (hx : s.Slot i x) :
    x < s.old j ↔ i < j := by
  constructor
  · intro h
    by_contra! h'
    exact lt_asymm h ((s.old_lt hx).2 h')
  · intro h
    exact Fin.lt_def.mpr <| lt_of_lt_of_le hx.2 (s.before h)

lemma no_old {i : Fin k} {x : Fin r} (hx : s.Slot i x) (j : Fin k) : s.old j ≠ x := by
  rcases le_or_gt j i with h | h
  · exact ((s.old_lt hx).2 h).ne
  · exact ((s.lt_old hx).2 h).ne'

lemma unique {i j : Fin k} {x : Fin r} (hi : s.Slot i x) (hj : s.Slot j x) : i = j :=
  le_antisymm ((s.old_lt hj).1 hi.1) ((s.old_lt hi).1 hj.1)

lemma cover (x : Fin r) : (∃ i, s.old i = x) ∨ ∃ i a, s.fresh i a = x := by
  have aux (n : ℕ) (hn : n ≤ k) (hx : x.val < s.cut n) :
      (∃ i, s.old i = x) ∨ ∃ i a, s.fresh i a = x := by
    induction n with
    | zero => rw [s.start] at hx; omega
    | succ n ih =>
      let i : Fin k := ⟨n, hn⟩
      rcases lt_trichotomy x.val (s.cut n) with h | h | h
      · exact ih (by omega) h
      · exact .inl ⟨i, Fin.ext h.symm⟩
      · exact .inr ⟨i, s.in_slot ⟨h,hx⟩⟩
  exact aux k le_rfl (by rw [s.stop]; exact x.isLt)

lemma same (t : Frame r g) (n : ℕ) (hn : n ≤ k) : s.cut n = t.cut n := by
  induction n with
  | zero => rw [s.start, t.start]
  | succ n ih =>
    let i : Fin k := ⟨n, hn⟩
    exact (s.step i).trans (by rw [show s.cut i = t.cut i from ih (by omega), ← t.step i])

def build (h : k + ∑ i, g i = r) : Frame r g := by
  let f (i : ℕ) := if h : i < k then g ⟨i,h⟩ else 0
  refine ⟨fun n => n + ∑ i ∈ range n, f i, by simp, ?_, ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa [f] using h
  · intro i
    rw [sum_range_succ]
    simp only [f, dite_eq_left i.isLt, Fin.eta]
    omega

include s in
lemma size : k + ∑ i, g i = r := by
  let t : Frame (k + ∑ i, g i) g := build rfl
  have aux (n : ℕ) (hn : n ≤ k) : s.cut n = t.cut n := by
    induction n with
    | zero => rw [s.start,t.start]
    | succ n ih =>
      let i : Fin k := ⟨n, hn⟩
      exact (s.step i).trans (by rw [show s.cut i = t.cut i from ih (by omega), ← t.step i])
  exact t.stop.symm.trans ((aux k le_rfl).symm.trans s.stop)

lemma ofOld (e : Fin k → Fin r) (em : StrictMono e) (ez : ∃ i, (e i).val = 0) :
    ∃ (d : Fin k → ℕ) (t : Frame r d), t.old = e := by
  let c (n : ℕ) := if h : n < k then (e ⟨n,h⟩).val else r
  have eq (i : Fin k) : c i = (e i).val := by simp [c]
  have lt (i : Fin k) : c i < c (i.val+1) := by
    rw [eq]
    unfold c
    split
    · exact em (show i < ⟨i.val+1, by assumption⟩ by exact Nat.lt_succ_self _)
    · exact (e i).isLt
  have z : c 0 = 0 := by
    obtain ⟨i,hi⟩ := ez
    let j : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have := em.monotone (show j ≤ i by exact Nat.zero_le _)
    change c j = 0
    rw [eq]
    omega
  let d := fun i : Fin k => c (i.val+1) - (c i + 1)
  exact ⟨d, ⟨c,z, by simp [c], fun i => by dsimp [d]; have := lt i; omega⟩, funext fun i => Fin.ext (eq i)⟩

lemma lengths {d : Fin k → ℕ} (t : Frame r d) (h : s.old = t.old) : g = d := by
  have aux (n : ℕ) (hn : n ≤ k) : s.cut n = t.cut n := by
    rcases lt_or_eq_of_le hn with h' | rfl
    · exact congrArg Fin.val (congrFun h ⟨n,h'⟩)
    · rw [s.stop,t.stop]
  funext i
  have h1 := s.step i
  rw [aux _ i.isLt, aux _ (le_of_lt i.isLt), t.step i] at h1
  omega

def put {α : Type} (a : Fin k → α) (b : ∀ i, Fin (g i) → α) (x : Fin r) : α := by
  classical
  exact if h : ∃ i, s.old i = x then a h.choose else
    let t := (s.cover x).resolve_left h
    b t.choose t.choose_spec.choose

@[simp] lemma put_old {α : Type} (a : Fin k → α) (b : ∀ i, Fin (g i) → α) (i) :
    s.put a b (s.old i) = a i := by
  have h : ∃ j, s.old j = s.old i := ⟨i,rfl⟩
  unfold put
  rw [dite_eq_left h]
  exact congrArg a (s.strict.injective h.choose_spec)

@[simp] lemma put_fresh {α : Type} (a : Fin k → α) (b : ∀ i, Fin (g i) → α) (i x) :
    s.put a b (s.fresh i x) = b i x := by
  have h : ¬∃ j, s.old j = s.fresh i x := fun ⟨j,hj⟩ => s.no_old (s.slot i x) j hj
  have aux (j) (y : Fin (g j)) (e : s.fresh j y = s.fresh i x) : b j y = b i x := by
    have he := s.unique (e ▸ s.slot j y : s.Slot j (s.fresh i x)) (s.slot i x)
    subst j
    rw [(s.strictGap i).injective e]
  unfold put
  rw [dite_eq_right h]
  exact aux _ _ ((s.cover _).resolve_left h).choose_spec.choose_spec
end Frame
end Gaps
