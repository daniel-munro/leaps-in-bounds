module

public import LeapsInBounds.Proofs.C16.Boxes
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.C16

@[expose] public def move (fx fy : Bool) (k : ℤ) (i : ℕ) : ℕ :=
  let col := if fx then 3 - i % 4 else i % 4
  let row : ℤ := if fy then 4 - ((i / 4 : ℕ) : ℤ) else ((i / 4 : ℕ) : ℤ)
  4 * (row + k).toNat + col

/-- The moved endpoints are the reflected and translated original endpoints. -/
@[expose] public def Endpoints (flip : Bool) (shift : ℤ) (lo hi lo' hi' : ℕ) : Prop :=
  (lo' : ℤ) = (if flip then 3000 - (hi : ℤ) else (lo : ℤ)) + shift ∧
  (hi' : ℤ) = (if flip then 3000 - (lo : ℤ) else (hi : ℤ)) + shift

public instance (f : Bool) (z : ℤ) (a b c d : ℕ) : Decidable (Endpoints f z a b c d) := by
  unfold Endpoints
  infer_instance

/-- Each original and image index is in the square, its four endpoints transfer
exactly, and distinct indices in the pattern stay distinct. -/
@[expose] public def MoveOK (xs : List ℕ) (fx fy : Bool) (k : ℤ) : Prop :=
  ∀ i ∈ xs, let j := move fx fy k i
    i < 20 ∧ j < 20 ∧
    Endpoints fx 0 (left i) (right i) (left j) (right j) ∧
    Endpoints fy (600*k) (bottom i) (bottom i + 600) (bottom j) (bottom j + 600) ∧
    ∀ t ∈ xs, i ≠ t → j ≠ move fx fy k t

public instance (xs : List ℕ) (fx fy : Bool) (k : ℤ) : Decidable (MoveOK xs fx fy k) := by
  unfold MoveOK
  infer_instance

private noncomputable def undo (f : Bool) (shift : ℤ) (x : ℝ) : ℝ :=
  if f then 3000 - (x - (shift : ℝ)) else x - (shift : ℝ)

private theorem undo_bounds {f : Bool} {z : ℤ} {a b c d : ℕ} {x : ℝ}
    (e : Endpoints f z a b c d) (hc : (c : ℝ) ≤ x) (hd : x ≤ (d : ℝ)) :
    (a : ℝ) ≤ undo f z x ∧ undo f z x ≤ (b : ℝ) := by
  cases f <;> obtain ⟨ec,ed⟩ := e
  · change (c : ℤ) = a + z at ec
    change (d : ℤ) = b + z at ed
    have lc : (c : ℝ) = a + (z : ℝ) := by exact_mod_cast ec
    have ud : (d : ℝ) = b + (z : ℝ) := by exact_mod_cast ed
    change (a : ℝ) ≤ x - z ∧ x - z ≤ (b : ℝ)
    constructor <;> linarith only [hc,hd,lc,ud]
  · change (c : ℤ) = 3000 - (b : ℤ) + z at ec
    change (d : ℤ) = 3000 - (a : ℤ) + z at ed
    have lc : (c : ℝ) = 3000 - (b : ℝ) + (z : ℝ) := by exact_mod_cast ec
    have ud : (d : ℝ) = 3000 - (a : ℝ) + (z : ℝ) := by exact_mod_cast ed
    change (a : ℝ) ≤ 3000 - (x - z) ∧ 3000 - (x - z) ≤ (b : ℝ)
    constructor <;> linarith only [hc,hd,lc,ud]

private theorem undo_sq (f : Bool) (z : ℤ) (x y : ℝ) :
    (undo f z x - undo f z y)^2 = (x-y)^2 := by
  cases f <;> simp [undo]
  ring

public theorem move_banned (xs : List ℕ) (fx fy : Bool) (k : ℤ)
    (h : Banned xs) (hc : MoveOK xs fx fy k) : Banned (xs.map (move fx fy k)) := by
  intro p valid
  let image := move fx fy k
  let pre (i : ℕ) : Point := (undo fx 0 (p (image i)).1, undo fy (600*k) (p (image i)).2)
  have hit {i : ℕ} (hi : i ∈ xs.toFinset) : image i ∈ (xs.map (move fx fy k)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩)
  apply h pre
  constructor
  · intro i hi
    obtain ⟨_,_,ex,ey,_⟩ := hc i (List.mem_toFinset.mp hi)
    obtain ⟨xl,xh,yl,yh⟩ := valid.1 (image i) (hit hi)
    obtain ⟨lo,up⟩ := undo_bounds ex xl xh
    obtain ⟨bot,top⟩ := undo_bounds ey yl yh
    exact ⟨lo,up,bot,top⟩
  · intro i hi j hj ij
    have distinct := (hc i (List.mem_toFinset.mp hi)).2.2.2.2 j (List.mem_toFinset.mp hj) ij
    have far := valid.2 (image i) (hit hi) (image j) (hit hj) distinct
    change 1000000 < (undo fx 0 (p (image i)).1 - undo fx 0 (p (image j)).1)^2 +
      (undo fy (600*k) (p (image i)).2 - undo fy (600*k) (p (image j)).2)^2
    rw [undo_sq,undo_sq]
    exact far

end LeapsInBounds.Proofs.C16
