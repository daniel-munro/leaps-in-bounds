import LeapsInBounds.Proofs.Z35Lines

/-! A linear certificate for eliminating a possible line type.
Charge each row and column according to its degree and load. To test
a particular row, adjust the charges of its neighboring columns. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

abbrev Kind := ℤ × ℤ
structure Weights where
  c : ℤ
  d : ℤ
  h : ℤ
  x : ℤ
  p : ℤ
  f : ℤ
  l : ℤ
structure Price where
  a : Weights
  b : Weights
  cross : ℤ
  step : ℤ
  top : ℤ
  reach : ℤ
  travel : ℤ

def correct (w : Weights) : Prop := 0 ≤ w.d ∧ 0 ≤ w.p ∧ 0 ≤ w.f ∧ 0 ≤ w.l
instance (w : Weights) : Decidable (correct w) := by unfold correct;infer_instance

def signs (p : Price) : Prop :=
  correct p.a ∧ correct p.b ∧ 0 ≤ p.reach ∧ 0 ≤ p.b.f + p.travel
instance (p : Price) : Decidable (signs p) := by unfold signs;infer_instance

def own (w : Weights) (t : Kind) : ℤ :=
  w.c - w.d*t.1 + w.h*hi t.1 + w.x*t.2 + w.p*(t.2*(t.2-1)) +
  w.f*((t.1-6)*t.2) - w.l*(lo t.1*t.2)
def other (w : Weights) (t : Kind) : ℤ :=
  w.f*((5*t.1-34)*hi t.1) - w.x*(t.1*hi t.1)
def quota (w : Weights) (h k : ℤ) : ℤ :=
  35*w.c - 214*w.d + w.h*h + w.p*(k*(k-1)) - w.l*k
def row (p : Price) (t : Kind) : ℤ :=
  own p.a t + other p.b t + p.cross*(hi t.1*t.2)
def col (p : Price) (t : Kind) : ℤ :=
  own p.b t + other p.a t - p.cross*(hi t.1*t.2)
def bound (p : Price) (h k : ℤ) : ℤ := quota p.a h k + quota p.b k h
def link (p : Price) (t : Kind) : ℤ :=
  p.step + p.top*hi t.1 + p.reach*(t.1-1) + p.travel*t.2
def bonus (p : Price) (h : ℤ) (t : Kind) : ℤ :=
  p.step*t.1 + p.top*t.2 + 34*p.reach + p.travel*(h+(t.1-1)*hi t.1)

variable {M : Grid}

def partialSum (M : Grid) (w : Weights) : ℤ :=
  (∑ i, own w (typ M i)) + ∑ i, other w (typ (flipBoard M) i)

theorem partial_cap (H : Candidate M) {w : Weights} (ok : correct w) :
    partialSum M w + w.f * lost (flipBoard M) ≤ quota w (pop M) (pop (flipBoard M)) := by
  rcases ok with ⟨wd,wp,_,wl⟩
  have a := mul_le_mul_of_nonneg_left H.large wd
  have b := mul_le_mul_of_nonneg_left (hit_pairs H) wp
  have c := mul_le_mul_of_nonneg_left (seen H) wl
  have f := miss_account (flipBoard M)
  have g : flipBoard (flipBoard M) = M := rfl
  rw [g] at f
  have ff := congrArg (w.f * ·) f
  have x := congrArg (w.x * ·) (hit_sum M)
  have p : ∑ i, hi (wt M i) = pop M := rfl
  have y : (∑ i, (5*wt (flipBoard M) i - 34)*hi (wt (flipBoard M) i)) =
      ∑ i, (5*wt (flipBoard M) i - 34)*heavy (flipBoard M) i := rfl
  unfold partialSum own other quota
  simp only [typ,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,weight_sum,p,y]
  simp only [heavy,light,Ix,Nat.cast_ofNat] at *
  linarith only [a,b,c,ff,x]

theorem row_column (M : Grid) (p : Price) :
    (∑ i, row p (typ M i)) + (∑ j, col p (typ (flipBoard M) j)) =
      partialSum M p.a + partialSum (flipBoard M) p.b := by
  have t := congrArg (p.cross * ·) (shared M)
  change p.cross * (∑ i, hi (typ M i).1 * (typ M i).2) =
         p.cross * (∑ i, hi (typ (flipBoard M) i).1 * (typ (flipBoard M) i).2) at t
  have f : flipBoard (flipBoard M) = M := rfl
  simp only [partialSum, f, row, col, sum_add_distrib, sum_sub_distrib, ←mul_sum, t]
  ring

theorem account (H : Candidate M) {p : Price} (ok : signs p) :
    (∑ i, row p (typ M i)) + (∑ j, col p (typ (flipBoard M) j)) +
      p.b.f * lost M ≤ bound p (pop M) (pop (flipBoard M)) := by
  rw [row_column, bound]
  have f : flipBoard (flipBoard M) = M := rfl
  have v := partial_cap (reverse H) ok.2.1
  rw [f] at v
  linarith only [partial_cap H ok.1,v,mul_nonneg ok.1.2.2.1 (loss_ok (reverse H))]

theorem linked (H : Candidate M) {p : Price} (ok : signs p) (i : Ix) :
    (∑ j ∈ adj M i, link p (typ (flipBoard M) j)) ≤
      bonus p (pop M) (typ M i) + p.b.f * lost M := by
  have v := mul_le_mul_of_nonneg_left (burden H i) ok.2.2.1
  have m := mul_nonneg ok.2.2.2 (miss_ok H i)
  have u := mul_le_mul_of_nonneg_left (miss_le H i) ok.2.1.2.2.1
  have eq : (∑ j ∈ adj M i, hi (wt (flipBoard M) j)) = hit M i := rfl
  have ej : (∑ j ∈ adj M i, hit (flipBoard M) j) =
      allowance M i - missed M i := by
    unfold missed load
    ring
  simp only [link,bonus,typ,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,eq,ej]
  change wt M i * p.step + _ + _ + _ ≤ _ + _
  unfold allowance at *
  unfold heavy at *
  linarith only [v,m,u]

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
