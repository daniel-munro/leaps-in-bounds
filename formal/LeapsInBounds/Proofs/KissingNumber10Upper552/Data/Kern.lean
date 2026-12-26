import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.AlgX
import LeapsInBounds.Proofs.KissingNumber10Upper552.BV3.Defs

/-! Computable mirrors: `Hh k = zc k * homogGegenbauer 9 k`, `Prec l = gegenbauer 10 l`,
data decoding, and `Fh Y a = fd * threePointRaw`. -/

namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

open LeapsInBounds.Proofs.KissingNumber10Upper552.BV3

def XH : List (List Int) := [[], [1]]
def WH : List (List Int) := [[0, 1]]

def mz (r : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun j _ => j + 8) r

def zc (k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun r ih => mz r * ih) k

def hstep (r : ℕ) (a b : List (List Int)) : List (List Int) :=
  addL ops1 (smulL ops1 (2 * (r : Int) + 9) (mulL ops1 XH b))
    (smulL ops1 (-(((r : Int) + 1) * (mz r : Int))) (mulL ops1 WH a))

def hpair (n : ℕ) : List (List Int) × List (List Int) :=
  Nat.rec (motive := fun _ => List (List Int) × List (List Int)) ([[1]], XH)
    (fun r ih => (ih.2, hstep r ih.1 ih.2)) n

def Hh (k : ℕ) : List (List Int) := (hpair k).1

theorem zc_succ (r : ℕ) : zc (r + 1) = mz r * zc r := rfl
theorem mz_succ (j : ℕ) : mz (j + 1) = j + 8 := rfl
theorem mz_zero : mz 0 = 1 := rfl

theorem hG_succ_succ (n r : ℕ) (x N : ℝ) :
    homogGegenbauer n (r + 2) x N =
      ((2 * (r : ℝ) + (n : ℝ)) * x * homogGegenbauer n (r + 1) x N -
        ((r : ℝ) + 1) * N * homogGegenbauer n r x N) / ((r : ℝ) + (n : ℝ) - 1) := by
  rw [homogGegenbauer]

theorem E2_XH (X W : ℝ) : E2 XH X W = X := by simp [E2, E1, XH]
theorem E2_WH (X W : ℝ) : E2 WH X W = W := by simp [E2, E1, WH]

theorem E2_hstep (r : ℕ) (a b : List (List Int)) (X W : ℝ) :
    E2 (hstep r a b) X W =
      (2 * (r : ℝ) + 9) * X * E2 b X W - ((r : ℝ) + 1) * (mz r : ℝ) * W * E2 a X W := by
  have hh := hom2 X W
  unfold hstep
  rw [show addL ops1 = ops2.add from rfl, hh.add, show smulL ops1 = ops2.smul from rfl, hh.smul,
    hh.smul, show mulL ops1 = ops2.mul from rfl, hh.mul, hh.mul, E2_XH, E2_WH]
  push_cast; ring

theorem E2_Hh (X W : ℝ) : ∀ k, E2 (Hh k) X W = (zc k : ℝ) * homogGegenbauer 9 k X W := by
  have key : ∀ r, E2 (Hh r) X W = (zc r : ℝ) * homogGegenbauer 9 r X W ∧
      E2 (Hh (r + 1)) X W = (zc (r + 1) : ℝ) * homogGegenbauer 9 (r + 1) X W := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Hh, hpair, E2, E1, zc, homogGegenbauer]
      · show E2 XH X W = _
        rw [E2_XH]; simp [zc, mz, homogGegenbauer]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have e : Hh (r + 2) = hstep r (Hh r) (Hh (r + 1)) := rfl
      rw [e, E2_hstep, ih.1, ih.2, hG_succ_succ, zc_succ (r + 1), zc_succ r]
      rcases r with _ | j
      · simp [mz_zero, mz_succ]; field_simp; ring
      · rw [mz_succ, mz_succ]
        have h1 : ((j + 1 : ℕ) : ℝ) + ((9 : ℕ) : ℝ) - 1 ≠ 0 := by
          have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); push_cast; intro h; linarith
        field_simp
        push_cast; ring
  exact fun k => (key k).1

theorem threePointZonal_10 (k : ℕ) (u v t : ℝ) :
    threePointZonal 10 k u v t = homogGegenbauer 9 k (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2)) := rfl

def pstep (r : ℕ) (a b : List ℚ) : List ℚ :=
  mapL (fun c => c * (1 / ((r : ℚ) + 9)))
    (addL ratOps (smulL ratOps (2 * (r : Int) + 10) (cons0 ratOps b)) (smulL ratOps (-((r : Int) + 1)) a))

def ppair (n : ℕ) : List ℚ × List ℚ :=
  Nat.rec (motive := fun _ => List ℚ × List ℚ) ([1], [0, 1]) (fun r ih => (ih.2, pstep r ih.1 ih.2)) n

def Prec (l : ℕ) : List ℚ := (ppair l).1

theorem F1_mul_const (q : ℚ) (p : List ℚ) (x : ℝ) :
    F1 (mapL (fun c => c * q) p) x = (q : ℝ) * F1 p x := by
  unfold F1
  rw [evL_mapL (h := fun c : ℚ => (c : ℝ)) _ (q : ℝ) _ x p]
  intro c; push_cast; ring

theorem F1_Prec (u : ℝ) : ∀ l, F1 (Prec l) u = gegenbauer 10 l u := by
  have hh := qhom1 u
  have key : ∀ r, F1 (Prec r) u = gegenbauer 10 r u ∧ F1 (Prec (r + 1)) u = gegenbauer 10 (r + 1) u := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Prec, ppair, F1, gegenbauer, homogGegenbauer]
      · simp [Prec, ppair, F1, gegenbauer, homogGegenbauer]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have e : Prec (r + 2) = pstep r (Prec r) (Prec (r + 1)) := rfl
      rw [e]
      unfold pstep
      rw [F1_mul_const, show addL ratOps = qops1.add from rfl, hh.add,
        show smulL ratOps = qops1.smul from rfl, hh.smul, hh.smul]
      have hc : F1 (cons0 ratOps (Prec (r + 1))) u = u * F1 (Prec (r + 1)) u :=
        evL_cons0 isHom_rat u _
      rw [hc, ih.1, ih.2]
      simp only [gegenbauer]
      rw [hG_succ_succ]
      push_cast
      have h3 : (r : ℝ) + 10 - 1 = r + 9 := by ring
      rw [h3]
      have h2 : (r : ℝ) + 9 ≠ 0 := by positivity
      field_simp
      ring
  exact fun l => (key l).1

/-! ### data decoding (nothing is proved about these) -/

variable {α : Type}

def nthD (l : List α) (d : α) (n : ℕ) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun j _ => ih j) n) l n

def takeL (n : ℕ) (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun a t _ => a :: ih t) l) n l

def dropL (n : ℕ) (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun l => l)
    (fun _ ih l => ih (List.rec (motive := fun _ => List α) [] (fun _ t _ => t) l)) n l

/-- chunks of lengths `n-1, ..., 0` -/
def colsp (n : ℕ) (l : List α) : List (List α) :=
  Nat.rec (motive := fun _ => List α → List (List α)) (fun _ => [])
    (fun n ih l => takeL n l :: ih (dropL n l)) n l

/-- `Σ cᵢ pᵢ` -/
def lin (cs : List Int) (ps : List (List Int)) : List Int :=
  List.rec (motive := fun _ => List (List Int) → List Int) (fun _ => [])
    (fun a _ ih ps => List.rec (motive := fun _ => List Int) []
      (fun p ps' _ => addL intOps (smulL intOps a p) (ih ps')) ps) cs ps

/-- Gegenbauer `[C₀^a, ..., C_{n-1}^a]` (integer coefficients) -/
def cg (a n : ℕ) : List (List Int) :=
  Nat.rec (motive := fun _ => ℕ → List Int → List Int → List (List Int)) (fun _ _ _ => [])
    (fun _ ih i x y => x :: ih (i + 1) y (mapL (fun c => c / ((i : Int) + 1))
      (addL intOps (smulL intOps (2 * ((i : Int) + a)) (cons0 intOps y))
        (smulL intOps (-((i : Int) + 2 * a - 1)) x)))) n 1 [1] [0, 2 * (a : Int)]

def outerP (d : ℕ) (g : List NP) : List (List NP) := mapL (fun a => mapL (fun b => pMul (pMul (d, 0) a) b) g) g

theorem P2_outerP (d : ℕ) (g : List NP) (u v : ℝ) :
    P2 (outerP d g) u v = (d : ℝ) * P1 g u * P1 g v := by
  unfold P2 outerP
  rw [evL_mapL (h := hP) _ ((d : ℝ) * P1 g v) _ u g]
  · simp [P1]; ring
  intro a
  unfold P1
  rw [evL_mapL (h := hP) _ ((d : ℝ) * hP a) _ v g]
  · ring
  intro b; simp [hP, pMul]; ring

theorem P1_ofI (g : List Int) (u : ℝ) : P1 (mapL ofI g) u = E1 g u := by
  unfold P1 E1
  rw [evL_mapL (h := fun c : Int => (c : ℝ)) _ 1 _ u g]
  · ring
  intro c; rw [hP_ofI]; ring

/-! ### `fd * threePointRaw` -/

def Wuv : List (List NP) := [[(1, 0), (0, 0), (0, 1)], [], [(0, 1), (0, 0), (1, 0)]]
def Xuvt : List (List (List NP)) := [[[(0, 0), (1, 0)]], [[], [(0, 1)]]]

theorem P2_Wuv (u v : ℝ) : P2 Wuv u v = (1 - u ^ 2) * (1 - v ^ 2) := by
  simp [P2, P1, hP, Wuv]; ring
theorem P3_Xuvt (u v t : ℝ) : P3 Xuvt u v t = t - u * v := by
  simp [P3, P2, P1, hP, Xuvt]; ring

abbrev pp4 : Ops (List (List (List (List NP)))) := lift pp3

def embK (Y : List (List NP)) (a : Int) (H : List (List Int)) : List (List (List (List NP))) :=
  mapL (mapL (fun h => cond (intIsZero h) [] (smulL pp1 (a * h) Y))) H

def Tsum (Yl : ℕ → List (List NP)) (al : ℕ → ℕ) : List (List (List (List NP))) :=
  rsum pp4 (fun k => embK (Yl k) (al k) (Hh k)) 22

def Fh (Yl : ℕ → List (List NP)) (al : ℕ → ℕ) : List (List (List NP)) :=
  hornerSub pp3 liftT Xuvt (mapL (hornerSub pp2 id Wuv) (Tsum Yl al))

theorem eval_embK (Y : List (List NP)) (a : Int) (H : List (List Int)) (u v X W : ℝ) :
    evL (evL (fun r => P2 r u v) W) X (embK Y a H) = (a : ℝ) * P2 Y u v * E2 H X W := by
  unfold embK
  rw [evL_mapL (h := fun row => E1 row W) _ ((a : ℝ) * P2 Y u v) _ X H]
  · simp [E2]
  intro row
  unfold E1
  rw [evL_mapL (h := fun c : Int => (c : ℝ)) _ ((a : ℝ) * P2 Y u v) _ W row]
  intro c
  cases hc : intIsZero c
  · simp only [Bool.cond_false]
    rw [show smulL pp1 = pp2.smul from rfl, (phom2 u v).smul]; push_cast; ring
  · have : c = 0 := by
      have := isHom_int.isZero c hc
      exact_mod_cast this
    simp [this, P2]

theorem P3_Fh (Yl : ℕ → List (List NP)) (al : ℕ → ℕ) (u v t : ℝ) :
    P3 (Fh Yl al) u v t =
      ∑ k ∈ Finset.range 22, (al k : ℝ) * P2 (Yl k) u v * (zc k : ℝ) *
        threePointZonal 10 k u v t := by
  unfold Fh
  have h3 := hom_hornerSub (phom3 u v t) liftT Xuvt (mapL (hornerSub pp2 id Wuv) (Tsum Yl al))
  rw [h3, P3_Xuvt]
  rw [evL_congr (h := fun a => P2 a u v) (fun a => P3_liftT a u v t)]
  rw [evL_mapL (h := evL (fun r => P2 r u v) ((1 - u ^ 2) * (1 - v ^ 2))) _ 1 _ _ _]
  · rw [one_mul]
    have hT := ((phom2 u v).lift ((1 - u ^ 2) * (1 - v ^ 2))).lift (t - u * v)
    unfold Tsum
    rw [hT.rsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_embK, E2_Hh, threePointZonal_10]; push_cast; ring
  intro p
  rw [hom_hornerSub (phom2 u v) id Wuv p, P2_Wuv]; simp

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
