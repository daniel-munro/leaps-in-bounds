module

public import LeapsInBounds.Statements.Folding
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# An upper bound on map foldings from two noncrossing matchings

For each of the two parities of horizontal creases, mark the lower end of
each arc in the stack. The two bit strings, the levels of the first column
(in row order) and the set of levels of the last column determine the stack.
The vertical creases impose further constraints that we can discard for an
upper bound.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingArcs

open Folding

variable {k m n : ℕ}

/-- Exclude interlaced arcs, reading from a closing and an opening. -/
private def Nested (f : Fin k → Fin k) : Prop :=
  ∀ x y, f x < y → y < x → x < f y → False

/-- Suppose two matchings close at x but the first reaches farther back.
The second's opening y must be matched strictly inside the first arc in
the first matching. Thus the matchings already differ at an earlier close. -/
private theorem earlier {f g : Fin k → Fin k} (hf : Function.Involutive f)
    (hg : Function.Involutive g) (nf : Nested f)
    (op : ∀ i, i < g i → i < f i) (x : Fin k) (lt : f x < g x) (cl : g x < x)
    (agree : ∀ i, i < x → f i < i → f i = g i) : False := by
  have h : g x < f (g x) := op _ (by rwa [hg])
  have inner : f (g x) < x := by
    rcases lt_trichotomy (f (g x)) x with hl | he | hr
    · exact hl
    · have e := congrArg f he
      rw [hf] at e
      exact ((ne_of_lt lt) e.symm).elim
    · exact (nf x (g x) lt cl hr).elim
  have e := agree _ inner (by rwa [hf])
  rw [hf] at e
  have := congrArg g e
  rw [hg, hg] at this
  exact (ne_of_lt inner) this.symm

/-- In a noncrossing partial matching the openings and the unmatched levels
determine all the pairs. Model an unmatched level by a fixed point. -/
private theorem unique_matching {f g : Fin k → Fin k} (hf : Function.Involutive f)
    (hg : Function.Involutive g) (nf : Nested f) (ng : Nested g)
    (op : ∀ i, i < f i ↔ i < g i) (fix : ∀ i, f i = i ↔ g i = i) : f = g := by
  have cl : ∀ i, f i < i ↔ g i < i := by
    intro i
    have ho := op i
    have he := fix i
    omega
  have same (x : Fin k) : f x < x → f x = g x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro fx
      have gx := (cl x).mp fx
      rcases lt_trichotomy (f x) (g x) with h | h | h
      · exact (earlier hf hg nf (fun i => (op i).mpr) x h gx ih).elim
      · exact h
      · exact (earlier hg hf ng (fun i => (op i).mp) x h fx
          (fun i hi gi => (ih i hi ((cl i).mpr gi)).symm)).elim
  funext x
  rcases lt_trichotomy (f x) x with h | h | h
  · exact same x h
  · exact h.trans ((fix x).mp h).symm
  · have e := same (f x) (by rwa [hf])
    rw [hf] at e
    exact (congrArg g e).trans (hg _) |>.symm

/-- Follow the horizontal crease of parity p, staying put if there is none. -/
private def step (p : Fin 2) (j : Fin (n + 1)) : Fin (n + 1) :=
  if j.val % 2 = p.val then
    if h : j.val < n then ⟨j.val + 1, by omega⟩ else j
  else ⟨j.val - 1, by omega⟩

private theorem step_twice (p : Fin 2) : Function.Involutive (step (n := n) p) := by
  intro j
  apply Fin.ext
  unfold step
  split_ifs <;> simp only at * <;> omega

private theorem step_fixed (p : Fin 2) (j : Fin (n + 1)) :
    step p j = j ↔ (j = 0 ∧ 0 ≠ p.val) ∨ (j = Fin.last n ∧ n % 2 = p.val) := by
  unfold step
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, true_iff] at * <;> omega

private theorem step_dir (p : Fin 2) (j : Fin (n + 1)) (h : step p j ≠ j) :
    (j.val % 2 = p.val ∧ (step p j).val = j.val + 1) ∨
    ((step p j).val % 2 = p.val ∧ j.val = (step p j).val + 1) := by
  unfold step at *
  split_ifs at *
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact (h rfl).elim
  · right
    change (j.val - 1) % 2 = p.val ∧ j.val = j.val - 1 + 1
    have hj : 0 < j.val := by
      by_contra hz
      apply h
      apply Fin.ext
      change j.val - 1 = j.val
      omega
    clear h
    omega

private abbrev Stack (m n : ℕ) := Fin m × Fin (n + 1) ≃ Fin (m * (n + 1))

private def mate (s : Stack m n) (p : Fin 2) (x : Fin (m * (n + 1))) :=
  s ((s.symm x).1, step p (s.symm x).2)

private theorem mate_twice (s : Stack m n) (p : Fin 2) :
    Function.Involutive (mate s p) := by
  intro x
  simp [mate, step_twice p _]

private theorem mate_cell (s : Stack m n) (p : Fin 2) (a : Fin m × Fin (n + 1)) :
    mate s p (s a) = s (a.1, step p a.2) := by
  simp [mate]

private theorem nested_mate {s : Stack m n} (hs : IsFolding s) (p : Fin 2) :
    Nested (mate s p) := by
  intro x y
  obtain ⟨a, rfl⟩ := s.surjective x
  obtain ⟨b, rfl⟩ := s.surjective y
  rw [mate_cell, mate_cell]
  intro h₁ h₂ h₃
  let a' := (a.1, step p a.2)
  let b' := (b.1, step p b.2)
  have ha : step p a.2 ≠ a.2 := by
    intro e
    rw [e, Prod.mk.eta] at h₁
    exact (lt_asymm h₁ h₂)
  have hb : step p b.2 ≠ b.2 := by
    intro e
    rw [e, Prod.mk.eta] at h₃
    exact (lt_asymm h₂ h₃)
  change s a' < s b at h₁
  change s a < s b' at h₃
  rcases step_dir p a.2 ha with ⟨pa, ea⟩ | ⟨pa, ea⟩ <;>
    rcases step_dir p b.2 hb with ⟨pb, eb⟩ | ⟨pb, eb⟩
  · apply hs.2 a a' b b' ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a a' b' b ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a' a b b' ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a' a b' b ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega

private def starts (s : Stack m n) : Fin m ↪ Fin (m * (n + 1)) where
  toFun i := s (i, 0)
  inj' _ _ e := congrArg Prod.fst (s.injective e)

private def ends (s : Stack m n) : {t : Finset (Fin (m * (n + 1))) // t.card = m} :=
  ⟨Finset.univ.image (fun i => s (i, Fin.last n)), by
    rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst (s.injective e))]
    simp⟩

private theorem fixed_levels (s : Stack m n) (p : Fin 2) (x : Fin (m * (n + 1))) :
    mate s p x = x ↔ ((∃ i, starts s i = x) ∧ 0 ≠ p.val) ∨
      (x ∈ (ends s).val ∧ n % 2 = p.val) := by
  obtain ⟨a, rfl⟩ := s.surjective x
  rw [mate_cell, s.injective.eq_iff, Prod.ext_iff, and_iff_right rfl, step_fixed]
  have first (i : Fin m) : starts s i = s (i, 0) := rfl
  simp [first, ends, s.injective.eq_iff, Prod.ext_iff, eq_comm]

private def encode (s : Stack m n) :=
  (starts s, ends s, fun (p : Fin 2) (x : Fin (m * (n + 1))) => decide (x < mate s p x))

private theorem recover {s t : Stack m n} (hs : IsFolding s) (ht : IsFolding t)
    (e : encode s = encode t) : s = t := by
  obtain ⟨hstart, hend, bits⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj e)
  have mates (p : Fin 2) : mate s p = mate t p := by
    apply unique_matching (mate_twice s p) (mate_twice t p) (nested_mate hs p) (nested_mate ht p)
    · intro x
      simpa using congrFun (congrFun bits p) x
    · intro x
      rw [fixed_levels, fixed_levels, hstart, hend]
  ext ⟨i, j⟩ : 1
  induction j using Fin.induction with
  | zero => exact DFunLike.congr_fun hstart i
  | succ j ih =>
    let p : Fin 2 := ⟨j.val % 2, by omega⟩
    have hj : step p j.castSucc = j.succ := by
      simp [step, p, j.isLt, Fin.ext_iff]
    have follow (u : Stack m n) : mate u p (u (i, j.castSucc)) = u (i, j.succ) := by
      rw [mate_cell]
      exact congrArg (fun c => u (i, c)) hj
    rw [← follow, ← follow t, mates, ih]

/-- With N levels, the ordered starts have (N)ₘ possibilities, the unordered
ends have N choose m, and there are two bits per level. -/
theorem upper (m n : ℕ) :
    UpperBound m (n + 1)
      ((m * (n + 1)).descFactorial m * ((m * (n + 1)).choose m * (2 ^ (m * (n + 1))) ^ 2)) := by
  let f := fun s : {s : Stack m n // IsFolding s} => encode s.val
  have inj : Function.Injective f :=
    fun s t e => Subtype.ext (recover s.property t.property e)
  have h := Nat.card_le_card_of_injective f inj
  unfold UpperBound count
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_finset_len, Fintype.card_embedding_eq]

theorem upper_7_18 : UpperBound 7 18
    260013546171209905598754629303649061294600104091578950379937661973550478371582444372071850967040000000 := by
  have h := upper 7 17
  rw [Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

end LeapsInBounds.Proofs.MapFoldingArcs
