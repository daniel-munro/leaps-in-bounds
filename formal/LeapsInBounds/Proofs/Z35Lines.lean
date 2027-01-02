import LeapsInBounds.Proofs.ZSqPairs

/-!
The degree and load identities for order 35. These use the notion of
a heavy line and missed meetings from J. Gan, Hexagon 2612.11180v1.
A load counts neighbors of degree at least seven on the opposite side.
-/

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

abbrev Grid := Board 35
abbrev Ix := Fin 35
abbrev Candidate (M : Grid) := Dense 214 M
def wt (M : Grid) (i : Ix) : ℤ := deg M i
def hi (d : ℤ) : ℤ := if 7 ≤ d then 1 else 0
def lo (d : ℤ) : ℤ := if d ≤ 5 then 1 else 0
def heavy (M : Grid) (i : Ix) := hi (wt M i)
def light (M : Grid) (i : Ix) := lo (wt M i)
def pop (M : Grid) : ℤ := ∑ i, heavy M i
def hit (M : Grid) (i : Ix) : ℤ := load M (heavy (flipBoard M)) i
def typ (M : Grid) (i : Ix) : ℤ × ℤ := (wt M i, hit M i)

variable {M : Grid}

theorem hbin (M : Grid) (i : Ix) : heavy M i = 0 ∨ heavy M i = 1 := by
  unfold heavy hi
  split <;> simp

theorem hp (M : Grid) (i : Ix) : 0 ≤ heavy M i := by
  have := hbin M i
  omega

theorem lp (M : Grid) (i : Ix) : 0 ≤ light M i := by
  unfold light lo
  split <;> decide

theorem prange (M : Grid) : 0 ≤ pop M ∧ pop M ≤ 35 := by
  refine ⟨sum_nonneg (fun i _ => hp M i), ?_⟩
  calc
    pop M ≤ ∑ _i : Ix, (1:ℤ) := sum_le_sum (fun i _ => by have := hbin M i; omega)
    _ = 35 := by simp [Ix]

theorem weight_sum (M : Grid) : ∑ i, wt M i = (ones M:ℤ) := degrees M

theorem load_range (M : Grid) (i : Ix) :
    0 ≤ hit M i ∧ hit M i ≤ wt M i := by
  unfold hit load
  refine ⟨sum_nonneg (fun j _ => hp (flipBoard M) j), ?_⟩
  calc
    (∑ j ∈ adj M i, heavy (flipBoard M) j) ≤ ∑ _j ∈ adj M i, (1:ℤ) :=
      sum_le_sum (fun j _ => by have := hbin (flipBoard M) j; omega)
    _ = wt M i := by simp [wt,deg]

theorem weight_cap (H : Candidate M) (i : Ix) : wt M i ≤ 16 := by
  unfold wt
  exact_mod_cast (show deg M i ≤ 16 from small_degrees H (by decide) i)

def pairFor (a b : ℕ) : ℤ × ℤ := ((a:ℤ),(b:ℤ))
def allKinds : List (ℤ × ℤ) := (List.range 17).flatMap fun a =>
  (List.range (a+1)).map (pairFor a)

def Within (M : Grid) (A : List (ℤ × ℤ)) : Prop := ∀ i, typ M i ∈ A

theorem initial (H : Candidate M) : Within M allKinds := by
  intro i
  have b := load_range M i
  have c := weight_cap H i
  simp only [allKinds, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(wt M i).toNat, by omega, (hit M i).toNat, by omega, ?_⟩
  simp only [typ, pairFor, Prod.mk.injEq]
  omega

theorem transport (M : Grid) (f g : Ix → ℤ) :
    ∑ i, f i * load M g i = ∑ j, g j * load (flipBoard M) f j := by
  have u := swap M (fun i j => f i * g j)
  unfold edges at u
  simp only [←mul_sum, ←sum_mul] at u
  simp only [mul_comm (g _) (load _ _ _)]
  exact u

theorem hit_sum (M : Grid) :
    ∑ i, hit M i = ∑ j, wt (flipBoard M) j * heavy (flipBoard M) j :=
  load_sum M _

theorem shared (M : Grid) :
    ∑ i, heavy M i * hit M i = ∑ j, heavy (flipBoard M) j * hit (flipBoard M) j :=
  transport M (heavy M) (heavy (flipBoard M))

theorem hit_pairs (H : Candidate M) :
    (∑ i, hit M i * (hit M i - 1)) ≤ pop (flipBoard M) * (pop (flipBoard M) - 1) := by
  let A := flipBoard M
  have u := pair_price H (heavy A) (hp A) (show ∑ j, heavy A j ≤ pop A from le_rfl)
  have t (i : Ix) : ((deg (flipBoard M) i:ℤ)-1)*heavy A i*(heavy A i-1) = 0 := by
    rcases hbin A i with q|q <;> rw [q] <;> ring
  simp only [t, add_zero, ←mul_sum] at u
  rw [mul_comm (pop (flipBoard M)) (pop (flipBoard M) - 1)]
  simpa only [mul_sub, mul_one, hit, A, pop] using u

/-- An integer count of missed heavy rows at a specified row.
The diagonal correction contributes d-1 on a heavy row. -/
def allowance (M : Grid) (i : Ix) :=
  pop M + (wt M i - 1) * heavy M i
def missed (M : Grid) (i : Ix) :=
  allowance M i - load M (hit (flipBoard M)) i
def lost (M : Grid) : ℤ := ∑ i, missed M i

theorem miss_ok (H : Candidate M) (i : Ix) : 0 ≤ missed M i := by
  apply sub_nonneg.mpr
  rw [allowance,add_comm]
  exact charge H i (heavy M) (hp M)

theorem miss_le (H : Candidate M) (i : Ix) : missed M i ≤ lost M :=
  single_le_sum (fun j _ => miss_ok H j) (mem_univ i)

theorem loss_ok (H : Candidate M) : 0 ≤ lost M :=
  sum_nonneg (fun i _ => miss_ok H i)

theorem miss_account (M : Grid) :
    (∑ i, (5 * wt M i - 34) * heavy M i) +
     (∑ j, (wt (flipBoard M) j - 6) * hit (flipBoard M) j) = -lost M := by
  have a : (∑ j, hit (flipBoard M) j) = ∑ i, wt M i * heavy M i :=
    hit_sum (flipBoard M)
  have b : (∑ i, load M (hit (flipBoard M)) i) =
      ∑ j, wt (flipBoard M) j * hit (flipBoard M) j := load_sum _ _
  unfold lost missed allowance
  simp only [sub_mul,mul_assoc,one_mul,sum_sub_distrib,sum_add_distrib,←mul_sum,
    b,a,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Ix,Nat.cast_ofNat,pop]
  ring

theorem burden (H : Candidate M) (i : Ix) :
    (∑ j ∈ adj M i, (wt (flipBoard M) j - 1)) ≤ 34 := by
  exact codegree H i

theorem low_meet (H : Candidate M) (i : Ix) :
    heavy M i ≤ heavy M i * load M (light (flipBoard M)) i := by
  rcases hbin M i with e | e
  · simp [e]
  have g : 7 ≤ wt M i := by
    unfold heavy hi at e
    split at e <;> omega
  have r (j : Ix) (_ : j ∈ adj M i) :
      5 - 6*light (flipBoard M) j ≤ wt (flipBoard M) j - 1 := by
    have u := load_range (flipBoard M) j
    unfold light lo
    split <;> omega
  have z := (sum_le_sum r).trans (burden H i)
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at z
  change wt M i * 5 - 6 * load M (light (flipBoard M)) i ≤ 34 at z
  rw [e,one_mul]
  omega

theorem seen (H : Candidate M) :
    pop (flipBoard M) ≤ ∑ i, light M i * hit M i := by
  have u := sum_le_sum (s:=univ) (fun i _ => low_meet (reverse H) i)
  rw [transport] at u
  exact u

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
