
import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.Alg

/-!
# More verified polynomial tools

Substitution (`hornerSub`), transposition of the two outer variables (`tr`), the affine change of
variable `x ↦ 2x - 1` (`shiftL`), the diagonal `p(x, x)` (`diag2`) and small embeddings, each with
its evaluation lemma.
-/


namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

variable {α β : Type}

/-- substitute `m` for the variable: `p(m) = a0 + m (a1 + m (...))` -/
def hornerSub (o : Ops β) (emb : α → β) (m : β) (p : List α) : β :=
  List.rec (motive := fun _ => β) o.zero (fun a _ ih => o.add (emb a) (o.mul m ih)) p

theorem hom_hornerSub {o : Ops β} {h : β → ℝ} (hh : IsHom o h) (emb : α → β) (m : β) :
    ∀ p : List α, h (hornerSub o emb m p) = evL (fun a => h (emb a)) (h m) p
  | [] => by simp [hornerSub, hh.zero]
  | a :: p => by
      show h (o.add (emb a) (o.mul m (hornerSub o emb m p))) = _
      rw [hh.add, hh.mul, hom_hornerSub hh emb m p]; simp

theorem evL_mapL {h : α → ℝ} {h' : β → ℝ} (f : α → β) (κ : ℝ) (hf : ∀ a, h' (f a) = κ * h a)
    (x : ℝ) : ∀ p : List α, evL h' x (mapL f p) = κ * evL h x p
  | [] => by simp
  | a :: p => by simp [hf, evL_mapL f κ hf x p]; ring

theorem evL_congr {h h' : α → ℝ} (hf : ∀ a, h' a = h a) (x : ℝ) (p : List α) :
    evL h' x p = evL h x p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [hf, ih]

/-! ### transposition -/

/-- prepend the row `r` to the columns `cs` (padding with `z`) -/
def zipCons (z : α) (r : List α) : List (List α) → List (List α) :=
  List.rec (motive := fun _ => List (List α) → List (List α))
    (fun cs => mapL (fun c => z :: c) cs)
    (fun a _ ih cs => List.rec (motive := fun _ => List (List α)) ([a] :: ih [])
      (fun c cs' _ => (a :: c) :: ih cs') cs) r

def tr (o : Ops α) (p : List (List α)) : List (List α) :=
  List.rec (motive := fun _ => List (List α)) [] (fun r _ ih => zipCons o.zero r ih) p

theorem evL_zipCons_nil {h : α → ℝ} {z : α} (hz : h z = 0) (x y : ℝ) :
    ∀ cs : List (List α), evL (evL h x) y (mapL (fun c => z :: c) cs) = x * evL (evL h x) y cs
  | [] => by simp
  | c :: cs => by simp [hz, evL_zipCons_nil hz x y cs]; ring

theorem evL_zipCons {h : α → ℝ} {z : α} (hz : h z = 0) (x y : ℝ) :
    ∀ (r : List α) (cs : List (List α)),
      evL (evL h x) y (zipCons z r cs) = evL h y r + x * evL (evL h x) y cs
  | [], cs => by
      show evL (evL h x) y (mapL (fun c => z :: c) cs) = _
      rw [evL_zipCons_nil hz]; simp
  | a :: r, [] => by
      show evL (evL h x) y ([a] :: zipCons z r []) = _
      rw [evL_cons, evL_zipCons hz x y r []]; simp
  | a :: r, c :: cs => by
      show evL (evL h x) y ((a :: c) :: zipCons z r cs) = _
      rw [evL_cons, evL_zipCons hz x y r cs]; simp; ring

theorem evL_tr {o : Ops α} {h : α → ℝ} (hz : h o.zero = 0) (x y : ℝ) :
    ∀ p : List (List α), evL (evL h x) y (tr o p) = evL (evL h y) x p
  | [] => by simp [tr]
  | r :: p => by
      show evL (evL h x) y (zipCons o.zero r (tr o p)) = _
      rw [evL_zipCons hz, evL_tr hz x y p]; simp

/-! ### the change of variable `x ↦ 2x - 1` -/

def shiftL (o : Ops α) (p : List α) : List α :=
  List.rec (motive := fun _ => List α) []
    (fun a _ ih => addL o [a] (addL o (cons0 o (smulL o 2 ih)) (smulL o (-1) ih))) p

theorem evL_shiftL {o : Ops α} {h : α → ℝ} (hh : IsHom o h) (x : ℝ) :
    ∀ p : List α, evL h x (shiftL o p) = evL h (2 * x - 1) p
  | [] => by simp [shiftL]
  | a :: p => by
      show evL h x (addL o [a] (addL o (cons0 o (smulL o 2 (shiftL o p)))
        (smulL o (-1) (shiftL o p)))) = _
      rw [evL_addL hh, evL_addL hh, evL_cons0 hh, evL_smulL hh, evL_smulL hh, evL_shiftL hh x p]
      simp; ring

/-! ### diagonal -/

def diag2 (o : Ops α) (p : List (List α)) : List α :=
  List.rec (motive := fun _ => List α) [] (fun r _ ih => addL o r (cons0 o ih)) p

theorem evL_diag2 {o : Ops α} {h : α → ℝ} (hh : IsHom o h) (x : ℝ) :
    ∀ p : List (List α), evL h x (diag2 o p) = evL (evL h x) x p
  | [] => by simp [diag2]
  | r :: p => by
      show evL h x (addL o r (cons0 o (diag2 o p))) = _
      rw [evL_addL hh, evL_cons0 hh, evL_diag2 hh x p]; simp

def sumI (l : List Int) : Int := List.rec (motive := fun _ => Int) 0 (fun a _ ih => Int.add a ih) l

theorem E1_one (l : List Int) : E1 l 1 = (sumI l : ℝ) := by
  induction l with
  | nil => simp [E1, sumI]
  | cons a l ih =>
      simp only [E1] at ih ⊢
      rw [evL_cons, ih]
      show (a : ℝ) + 1 * (sumI l : ℝ) = ((Int.add a (sumI l) : Int) : ℝ)
      simp

/-! ### three-variable tools over pairs -/

/-- constant in the last variable -/
def liftT (r : List (List NP)) : List (List (List NP)) := mapL (mapL (fun c => [c])) r

theorem P3_liftT (r : List (List NP)) (x y z : ℝ) : P3 (liftT r) x y z = P2 r x y := by
  unfold P3 P2 liftT
  rw [evL_mapL (h := fun s => P1 s y) _ 1 _ x r]
  · simp
  intro s
  rw [evL_mapL (h := hP) _ 1 _ y s]
  · simp [P1]
  intro c; simp [P1]

/-- `p(x, y, z) ↦ p(x, z, y)` -/
def sw23 (p : List (List (List NP))) : List (List (List NP)) := mapL (tr pOps) p
/-- `p(x, y, z) ↦ p(y, x, z)` -/
def sw12 (p : List (List (List NP))) : List (List (List NP)) := tr pp1 p

theorem P3_sw23 (p : List (List (List NP))) (x y z : ℝ) : P3 (sw23 p) x y z = P3 p x z y := by
  unfold P3 sw23
  rw [evL_mapL (h := fun s => P2 s z y) _ 1 _ x p]
  · simp
  intro s
  unfold P2 P1
  rw [evL_tr (h := hP) (by simp [pOps, hP]) z y s]
  simp

theorem P3_sw12 (p : List (List (List NP))) (x y z : ℝ) : P3 (sw12 p) x y z = P3 p y x z := by
  unfold P3 sw12 P2
  exact evL_tr (o := pp1) (h := fun r => P1 r z) (by simp [P1, lift]) y x p

/-! ### `p(x) ↦ p(2x - 1)`: shift by `-1` (additions only), then scale `x ↦ 2x` -/

section
variable {o : Ops α} {h : α → ℝ}

def tsh (o : Ops α) (ng : α → α) (p : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a _ ih => addL o [a] (addL o (cons0 o ih) (mapL ng ih))) p

theorem evL_tsh (hh : IsHom o h) {ng : α → α} (hng : ∀ a, h (ng a) = -h a) (x : ℝ) :
    ∀ p : List α, evL h x (tsh o ng p) = evL h (x - 1) p
  | [] => by simp [tsh]
  | a :: p => by
      show evL h x (addL o [a] (addL o (cons0 o (tsh o ng p)) (mapL ng (tsh o ng p)))) = _
      rw [evL_addL hh, evL_addL hh, evL_cons0 hh, evL_mapL (h := h) ng (-1) (fun b => by rw [hng]; ring),
        evL_tsh hh hng x p]
      simp; ring

def sclE (o : Ops α) (p : List α) : ℕ → List α :=
  List.rec (motive := fun _ => ℕ → List α) (fun _ => []) (fun a _ ih e => o.smul (2 ^ e) a :: ih (e + 1)) p

theorem evL_sclE (hh : IsHom o h) (x : ℝ) :
    ∀ (p : List α) (e : ℕ), evL h x (sclE o p e) = 2 ^ e * evL h (2 * x) p
  | [], e => by simp [sclE]
  | a :: p, e => by
      show h (o.smul (2 ^ e) a) + x * evL h x (sclE o p (e + 1)) = _
      rw [hh.smul, evL_sclE hh x p (e + 1)]; simp; ring

def sh2 (o : Ops α) (ng : α → α) (p : List α) : List α := sclE o (tsh o ng p) 0

theorem evL_sh2 (hh : IsHom o h) {ng : α → α} (hng : ∀ a, h (ng a) = -h a) (x : ℝ) (p : List α) :
    evL h x (sh2 o ng p) = evL h (2 * x - 1) p := by
  unfold sh2; rw [evL_sclE hh, evL_tsh hh hng]; simp

end

def swp (a : NP) : NP := (a.2, a.1)

theorem hP_swp (a : NP) : hP (swp a) = -hP a := by simp [hP, swp]
theorem P1_swp (r : List NP) (z : ℝ) : P1 (mapL swp r) z = -P1 r z := by
  unfold P1; rw [evL_mapL (h := hP) swp (-1) (fun b => by rw [hP_swp]; ring)]; ring
theorem P2_swp (s : List (List NP)) (y z : ℝ) : P2 (mapL (mapL swp) s) y z = -P2 s y z := by
  unfold P2; rw [evL_mapL (h := fun r => P1 r z) _ (-1) (fun b => by rw [P1_swp]; ring)]; ring

def shX (p : List (List (List NP))) : List (List (List NP)) := sh2 pp2 (mapL (mapL swp)) p
def shY (p : List (List (List NP))) : List (List (List NP)) := mapL (sh2 pp1 (mapL swp)) p
def shZ (p : List (List (List NP))) : List (List (List NP)) := mapL (mapL (sh2 pOps swp)) p

theorem P3_shX (p : List (List (List NP))) (x y z : ℝ) : P3 (shX p) x y z = P3 p (2 * x - 1) y z :=
  evL_sh2 (phom2 y z) (fun s => P2_swp s y z) x p

theorem P3_shY (p : List (List (List NP))) (x y z : ℝ) : P3 (shY p) x y z = P3 p x (2 * y - 1) z := by
  unfold P3 shY
  rw [evL_mapL (h := fun s => P2 s (2 * y - 1) z) _ 1 _ x p]
  · simp
  intro s; simp [P2, evL_sh2 (phom1 z) (fun r => P1_swp r z) y s]

theorem P1_sh (r : List NP) (z : ℝ) : P1 (sh2 pOps swp r) z = P1 r (2 * z - 1) :=
  evL_sh2 isHom_P hP_swp z r

theorem P3_shZ (p : List (List (List NP))) (x y z : ℝ) : P3 (shZ p) x y z = P3 p x y (2 * z - 1) := by
  unfold P3 shZ
  rw [evL_mapL (h := fun s => P2 s y (2 * z - 1)) _ 1 _ x p]
  · simp
  intro s
  unfold P2
  rw [evL_mapL (h := fun r => P1 r (2 * z - 1)) _ 1 (fun r => by rw [P1_sh]; ring) y s]

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
