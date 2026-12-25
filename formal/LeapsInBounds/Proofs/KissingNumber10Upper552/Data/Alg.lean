
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Dense polynomial arithmetic with a verified evaluation map

`Ops α` packages the coefficient operations of a computable type `α` (here `ℤ`, `ℚ` and nested
lists of them). `lift o` gives the same operations on dense coefficient lists (position = exponent).
An evaluation map `h : α → ℝ` that respects the operations (`IsHom o h`) lifts to Horner
evaluation `evL h x` on lists (`IsHom.lift`). The list functions are written with raw recursors
(`List.rec`, `Nat.rec`) so that the kernel reduces them quickly; their equations hold by `rfl`.
-/


namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

/-- coefficient operations -/
structure Ops (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α
  smul : Int → α → α
  isZero : α → Bool

variable {α β : Type}

/-- map with a raw recursor -/
def mapL (f : α → β) (p : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => f a :: ih) p

/-- coefficientwise sum (lists of different lengths allowed) -/
def addL (o : Ops α) (p : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun q => q)
    (fun a p' ih q => List.rec (motive := fun _ => List α) (a :: p') (fun b q' _ => o.add a b :: ih q') q) p

/-- multiplication by the variable: `0 :: l`, except that `[]` stays `[]` -/
def cons0 (o : Ops α) (l : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a l' _ => o.zero :: a :: l') l

/-- polynomial product (Horner in the first factor) -/
def mulL (o : Ops α) (p q : List α) : List α :=
  List.rec (motive := fun _ => List α) []
    (fun a _ ih => cond (o.isZero a) (cons0 o ih) (addL o (mapL (o.mul a) q) (cons0 o ih))) p

def smulL (o : Ops α) (n : Int) (p : List α) : List α := mapL (o.smul n) p

def isZeroL (o : Ops α) (p : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => o.isZero a && ih) p

/-- the operations on dense lists -/
def lift (o : Ops α) : Ops (List α) := ⟨[], addL o, mulL o, smulL o, isZeroL o⟩

/-- `sum_{i < n} f i` with a raw recursor -/
def rsum (o : Ops α) (f : ℕ → α) (n : ℕ) : α :=
  Nat.rec (motive := fun _ => α) o.zero (fun i ih => o.add ih (f i)) n

def subO (o : Ops α) (a b : α) : α := o.add a (o.smul (-1) b)

def intIsZero : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false
def intOps : Ops Int := ⟨0, Int.add, Int.mul, Int.mul, intIsZero⟩
def ratOps : Ops ℚ := ⟨0, (· + ·), (· * ·), fun n a => (n : ℚ) * a, fun a => decide (a = 0)⟩

/-- Horner evaluation, the same `foldr` shape as `eval1/eval2/eval3` -/
noncomputable def evL (h : α → ℝ) (x : ℝ) (l : List α) : ℝ := l.foldr (fun a acc => h a + x * acc) 0

@[simp] theorem evL_nil (h : α → ℝ) (x : ℝ) : evL h x [] = 0 := rfl
@[simp] theorem evL_cons (h : α → ℝ) (x : ℝ) (a : α) (l : List α) :
    evL h x (a :: l) = h a + x * evL h x l := rfl

@[simp] theorem mapL_nil (f : α → β) : mapL f [] = [] := rfl
@[simp] theorem mapL_cons (f : α → β) (a : α) (l : List α) : mapL f (a :: l) = f a :: mapL f l := rfl

structure IsHom (o : Ops α) (h : α → ℝ) : Prop where
  zero : h o.zero = 0
  add : ∀ a b, h (o.add a b) = h a + h b
  mul : ∀ a b, h (o.mul a b) = h a * h b
  smul : ∀ n a, h (o.smul n a) = (n : ℝ) * h a
  isZero : ∀ a, o.isZero a = true → h a = 0

section
variable {o : Ops α} {h : α → ℝ}

theorem evL_addL (hh : IsHom o h) (x : ℝ) :
    ∀ p q : List α, evL h x (addL o p q) = evL h x p + evL h x q
  | [], q => by simp [addL]
  | a :: p, [] => by simp [addL]
  | a :: p, b :: q => by
      show h (o.add a b) + x * evL h x (addL o p q) = _
      rw [hh.add, evL_addL hh x p q]; simp; ring

theorem evL_mapL_mul (hh : IsHom o h) (x : ℝ) (a : α) :
    ∀ q : List α, evL h x (mapL (o.mul a) q) = h a * evL h x q
  | [] => by simp
  | b :: q => by simp [hh.mul, evL_mapL_mul hh x a q]; ring

theorem evL_cons0 (hh : IsHom o h) (x : ℝ) : ∀ l : List α, evL h x (cons0 o l) = x * evL h x l
  | [] => by simp [cons0]
  | a :: l => by
      show h o.zero + x * (h a + x * evL h x l) = x * (h a + x * evL h x l)
      rw [hh.zero]; ring

theorem evL_mulL (hh : IsHom o h) (x : ℝ) :
    ∀ p q : List α, evL h x (mulL o p q) = evL h x p * evL h x q
  | [], q => by simp [mulL]
  | a :: p, q => by
      show evL h x (cond (o.isZero a) (cons0 o (mulL o p q))
        (addL o (mapL (o.mul a) q) (cons0 o (mulL o p q)))) = _
      cases hz : o.isZero a
      · simp only [Bool.cond_false]
        rw [evL_addL hh, evL_mapL_mul hh, evL_cons0 hh, evL_mulL hh x p q]; simp; ring
      · simp only [Bool.cond_true]
        rw [evL_cons0 hh, evL_mulL hh x p q]; simp [hh.isZero a hz]; ring

theorem evL_smulL (hh : IsHom o h) (x : ℝ) (n : Int) :
    ∀ p : List α, evL h x (smulL o n p) = (n : ℝ) * evL h x p
  | [] => by simp [smulL]
  | a :: p => by
      have := evL_smulL hh x n p
      simp only [smulL] at this ⊢
      simp [hh.smul, this]; ring

theorem evL_isZeroL (hh : IsHom o h) (x : ℝ) :
    ∀ p : List α, isZeroL o p = true → evL h x p = 0
  | [], _ => by simp
  | a :: p, hp => by
      have hp' : o.isZero a = true ∧ isZeroL o p = true := by
        simpa [isZeroL] using hp
      simp [hh.isZero a hp'.1, evL_isZeroL hh x p hp'.2]

theorem IsHom.lift (hh : IsHom o h) (x : ℝ) : IsHom (lift o) (evL h x) where
  zero := rfl
  add := evL_addL hh x
  mul := evL_mulL hh x
  smul := evL_smulL hh x
  isZero := evL_isZeroL hh x

theorem IsHom.rsum (hh : IsHom o h) (f : ℕ → α) :
    ∀ n, h (Data.rsum o f n) = ∑ i ∈ Finset.range n, h (f i)
  | 0 => by simp [Data.rsum, hh.zero]
  | n + 1 => by
      show h (o.add (Data.rsum o f n) (f n)) = _
      rw [hh.add, IsHom.rsum hh f n, Finset.sum_range_succ]

theorem IsHom.sub (hh : IsHom o h) (a b : α) : h (subO o a b) = h a - h b := by
  simp [subO, hh.add, hh.smul]; ring

theorem IsHom.eq_of_isZero (hh : IsHom o h) (a b : α) (hz : o.isZero (subO o a b) = true) :
    h a = h b := by
  have := hh.isZero _ hz; rw [hh.sub] at this; linarith

end

theorem isHom_int : IsHom intOps (fun c : Int => (c : ℝ)) where
  zero := by simp [intOps]
  add a b := by simp [intOps]
  mul a b := by simp [intOps]
  smul n a := by simp [intOps]
  isZero a ha := by
    cases a with
    | ofNat n =>
      have : n = 0 := by simpa [intOps, intIsZero] using ha
      simp [this]
    | negSucc n => simp [intOps, intIsZero] at ha

theorem isHom_rat : IsHom ratOps (fun c : ℚ => (c : ℝ)) where
  zero := by simp [ratOps]
  add a b := by simp [ratOps]
  mul a b := by simp [ratOps]
  smul n a := by simp [ratOps]
  isZero a ha := by
    have : a = 0 := by simpa [ratOps] using ha
    simp [this]

/-! ### Concrete levels -/

abbrev ops1 : Ops (List Int) := lift intOps
abbrev ops2 : Ops (List (List Int)) := lift ops1
abbrev qops1 : Ops (List ℚ) := lift ratOps

noncomputable def E1 (p : List Int) (x : ℝ) : ℝ := evL (fun c : Int => (c : ℝ)) x p
noncomputable def E2 (p : List (List Int)) (x y : ℝ) : ℝ := evL (fun r => E1 r y) x p
noncomputable def E3 (p : List (List (List Int))) (x y z : ℝ) : ℝ := evL (fun s => E2 s y z) x p
noncomputable def F1 (p : List ℚ) (x : ℝ) : ℝ := evL (fun c : ℚ => (c : ℝ)) x p

theorem hom1 (x : ℝ) : IsHom ops1 (fun p => E1 p x) := isHom_int.lift x
theorem hom2 (x y : ℝ) : IsHom ops2 (fun p => E2 p x y) := (hom1 y).lift x
theorem qhom1 (x : ℝ) : IsHom qops1 (fun p => F1 p x) := isHom_rat.lift x

/-! ### pairs `(p, n) ↦ p - n` of naturals (fast in the kernel) -/

abbrev NP := ℕ × ℕ
def ofI (x : Int) : NP := match x with
  | .ofNat n => (n, 0)
  | .negSucc n => (0, Nat.succ n)
def pMul (a b : NP) : NP :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
def pOps : Ops NP :=
  ⟨(0, 0), fun a b => (Nat.add a.1 b.1, Nat.add a.2 b.2), pMul, fun n a => pMul (ofI n) a,
    fun a => Nat.beq a.1 a.2⟩
noncomputable def hP (a : NP) : ℝ := (a.1 : ℝ) - a.2

theorem hP_ofI (x : Int) : hP (ofI x) = x := by
  cases x with
  | ofNat n => simp [hP, ofI]
  | negSucc n => simp [hP, ofI, Int.cast_negSucc]

theorem isHom_P : IsHom pOps hP where
  zero := by simp [pOps, hP]
  add a b := by simp [pOps, hP]; ring
  mul a b := by simp [pOps, pMul, hP]; ring
  smul n a := by
    rw [← hP_ofI n]; simp only [pOps, pMul, hP, Nat.add_eq, Nat.mul_eq]; push_cast; ring
  isZero a ha := by
    have : a.1 = a.2 := Nat.eq_of_beq_eq_true ha
    simp [hP, this]

abbrev pp1 : Ops (List NP) := lift pOps
abbrev pp2 : Ops (List (List NP)) := lift pp1
abbrev pp3 : Ops (List (List (List NP))) := lift pp2

noncomputable def P1 (p : List NP) (x : ℝ) : ℝ := evL hP x p
noncomputable def P2 (p : List (List NP)) (x y : ℝ) : ℝ := evL (fun r => P1 r y) x p
noncomputable def P3 (p : List (List (List NP))) (x y z : ℝ) : ℝ := evL (fun s => P2 s y z) x p

theorem phom1 (x : ℝ) : IsHom pp1 (fun p => P1 p x) := isHom_P.lift x
theorem phom2 (x y : ℝ) : IsHom pp2 (fun p => P2 p x y) := (phom1 y).lift x
theorem phom3 (x y z : ℝ) : IsHom pp3 (fun p => P3 p x y z) := (phom2 y z).lift x

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
