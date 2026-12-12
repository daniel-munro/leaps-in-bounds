module

public import LeapsInBounds.Proofs.C16.Local
public import LeapsInBounds.Proofs.C16.Step

@[expose] public section
namespace LeapsInBounds.Proofs.C16

def Band (i : ℕ) (x : ℝ) : Prop :=
  800 * (i : ℝ) ≤ x ∧ x ≤ 800 * (i : ℝ) + 600

def Slot (p : ℕ → Point) (s : Finset ℕ) (i j k : ℕ) : Prop :=
  k ∈ s ∧ Band i (p k).1 ∧ Band j (p k).2

theorem slot {p : ℕ → Point} {s : Finset ℕ} (i j k : ℕ) {l r b t : ℤ}
    (xl : Lo p k false l) (xr : Hi p k false r) (yb : Lo p k true b) (yt : Hi p k true t)
    (h : k ∈ s ∧ 800 * (i : ℤ) ≤ l ∧ r ≤ 800 * (i : ℤ) + 600 ∧
       800 * (j : ℤ) ≤ b ∧ t ≤ 800 * (j : ℤ) + 600) : Slot p s i j k := by
  obtain ⟨hk,hl,hr,hb,ht⟩ := h
  change (l : ℝ) ≤ (p k).1 at xl
  change (p k).1 ≤ (r : ℝ) at xr
  change (b : ℝ) ≤ (p k).2 at yb
  change (p k).2 ≤ (t : ℝ) at yt
  refine ⟨hk, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · exact le_trans (by exact_mod_cast hl) xl
  · exact le_trans xr (by exact_mod_cast hr)
  · exact le_trans (by exact_mod_cast hb) yb
  · exact le_trans yt (by exact_mod_cast ht)

theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> assumption

private theorem interior {i : Fin 4} {x : ℝ} (h : Band i.val x) :
    0 ≤ x ∧ x ≤ 3000 := by
  have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hlo : (0 : ℝ) ≤ i.val := by exact_mod_cast Nat.zero_le _
  unfold Band at h
  constructor <;> linarith

private theorem ordered {i j : Fin 4} {x y : ℝ} (lt : i < j)
    (hx : Band i.val x) (hy : Band j.val y) : x < y := by
  have gap : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from lt)
  unfold Band at hx hy
  linarith

private theorem small {i : ℕ} {x y : ℝ} (hx : Band i x) (hy : Band i y) :
    |x - y| ≤ 600 := by
  unfold Band at hx hy
  rw [abs_le]
  constructor <;> linarith

def address (table : List ℕ) (i j : Fin 4) : ℕ :=
  (table[i.val + 4*j.val]?).getD 0

/-- Once there is a center in each of the sixteen bands' intersections,
the bound on the largest transverse span gives a contradiction. -/
theorem finishGrid {p : ℕ → Point} {s : Finset ℕ} (h : Valid p s) (table : List ℕ)
    (hs : ∀ j i : Fin 4, Slot p s i.val j.val (address table i j)) : False := by
  let f (z : Grid) := address table z.1 z.2
  let q (z : Grid) := p (f z)
  have X (z : Grid) : Band z.1.val (q z).1 := (hs z.2 z.1).2.1
  have Y (z : Grid) : Band z.2.val (q z).2 := (hs z.2 z.1).2.2
  have ox (a b : Grid) (lt : a.1 < b.1) : (q a).1 < (q b).1 := ordered lt (X a) (X b)
  have oy (a b : Grid) (lt : a.2 < b.2) : (q a).2 < (q b).2 := ordered lt (Y a) (Y b)
  have inj : Function.Injective f := by
    intro a b eq
    have e : q a = q b := congrArg p eq
    apply Prod.ext
    · exact le_antisymm (le_of_not_gt fun t => (ox b a t).ne (congrArg Prod.fst e.symm))
        (le_of_not_gt fun t => (ox a b t).ne (congrArg Prod.fst e))
    · exact le_antisymm (le_of_not_gt fun t => (oy b a t).ne (congrArg Prod.snd e.symm))
        (le_of_not_gt fun t => (oy a b t).ne (congrArg Prod.snd e))
  refine grid_impossible (p := q) ⟨?_,?_,?_,?_⟩
    (fun i j t => (ox i j t).le) (fun i j t => (oy i j t).le)
  · intro i
    exact ⟨(interior (i := i.1) (X i)).1,(interior (i := i.1) (X i)).2,
      interior (i := i.2) (Y i)⟩
  · intro i j ij
    exact h.2 _ (hs i.2 i.1).1 _ (hs j.2 j.1).1 (inj.ne ij)
  · intro i j eq
    have a := X i
    rw [eq] at a
    exact small a (X j)
  · intro i j eq
    have a := Y i
    rw [eq] at a
    exact small a (Y j)

end LeapsInBounds.Proofs.C16
