module

public import LeapsInBounds.Statements.Zarankiewicz
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 1800000

/-- A row and column set inside a square zero-one matrix. -/
abbrev Board (n : ℕ) := Fin n → Fin n → Bool
variable {n : ℕ}

def flipBoard (M : Board n) : Board n := fun j i => M i j
def adj (M : Board n) (i : Fin n) : Finset (Fin n) := univ.filter fun j => M i j = true
def deg (M : Board n) (i : Fin n) : ℕ := (adj M i).card

theorem mem_adj {M : Board n} {i j : Fin n} : j ∈ adj M i ↔ M i j = true := by
  simp [adj]

def mass (M : Board n) (A B : Finset (Fin n)) : ℤ :=
  ∑ i ∈ A, ∑ j ∈ B, if M i j = true then 1 else 0

def clear (M : Board n) (t : ℕ) (A B : Finset (Fin n)) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, X.card = t → Y.card = t →
    (∀ i ∈ X, ∀ j ∈ Y, M i j = true) → False

def Cap (t a b : ℕ) (k : ℤ) : Prop :=
  ∀ {N : ℕ} (M : Board N) (A B : Finset (Fin N)),
    A.card = a → B.card = b → clear M t A B → mass M A B ≤ k

theorem count_mass (M : Board n) : (ones M : ℤ) = mass M univ univ := by
  unfold ones mass
  rw [← Finset.sum_boole, Fintype.sum_prod_type]

theorem degrees (M : Board n) : (∑ i, (deg M i : ℤ)) = (ones M : ℤ) := by
  rw [count_mass]
  simp only [mass, Finset.sum_boole, deg, adj]

theorem mass_flip (M : Board n) (A B : Finset (Fin n)) :
    mass (flipBoard M) B A = mass M A B := by
  unfold mass flipBoard
  exact sum_comm

theorem count_flip (M : Board n) : ones (flipBoard M) = ones M := by
  have h := (count_mass (flipBoard M)).trans ((mass_flip M univ univ).trans (count_mass M).symm)
  exact_mod_cast h

theorem clear_flip {M : Board n} {A B : Finset (Fin n)} {t : ℕ} (h : clear M t A B) :
    clear (flipBoard M) t B A := by
  intro X hx Y hy px py ok
  exact h Y hy X hx py px fun i hi j hj => ok j hj i hi

theorem free_clear {M : Board n} {t : ℕ} (h : ¬HasAllOnes t M) :
    clear M t univ univ := by
  intro X _ Y _ px py ok
  exact h ⟨X,Y,px,py,ok⟩

theorem cap_flip {t a b : ℕ} {k : ℤ} (h : Cap t a b k) : Cap t b a k := by
  intro N M A B ha hb cl
  rw [← mass_flip]
  exact h _ _ _ hb ha (clear_flip cl)

private theorem sum_subtype {α : Type} {k : ℕ} {s : Finset α} (hs : s.card = k) (f : α → ℤ) :
    (∑ i : Fin k, f ((s.equivFinOfCardEq hs).symm i)) = ∑ i ∈ s, f i := by
  have h := (s.equivFinOfCardEq hs).symm.sum_comp (fun i : s => f i)
  exact h.trans (s.sum_attach f)

theorem square_cap {t r u : ℕ} (h : UpperBound r t u) : Cap t r r (u : ℤ) := by
  intro N M A B ha hb cl
  let f : Fin r ↪ Fin N := ⟨fun i => ((A.equivFinOfCardEq ha).symm i).1,
    fun _ _ eq => (A.equivFinOfCardEq ha).symm.injective (Subtype.ext eq)⟩
  let g : Fin r ↪ Fin N := ⟨fun i => ((B.equivFinOfCardEq hb).symm i).1,
    fun _ _ eq => (B.equivFinOfCardEq hb).symm.injective (Subtype.ext eq)⟩
  let P : Board r := fun i j => M (f i) (g j)
  have cf : ¬ HasAllOnes t P := by
    rintro ⟨X,Y,px,py,ok⟩
    apply cl (X.map f) _ (Y.map g) _ (by rw [card_map,px]) (by rw [card_map,py])
    · intro i hi j hj
      obtain ⟨a,ha',rfl⟩ := mem_map.mp hi
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hj
      exact ok a ha' b hb'
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact ((A.equivFinOfCardEq ha).symm a).2
    · intro j hj
      obtain ⟨b,_,rfl⟩ := mem_map.mp hj
      exact ((B.equivFinOfCardEq hb).symm b).2
  have w : mass P univ univ = mass M A B := by
    unfold mass
    rw [← sum_subtype ha]
    apply sum_congr rfl
    intro i _
    exact sum_subtype hb (fun j => if M (f i) j = true then 1 else 0)
  rw [← w, ← count_mass]
  exact_mod_cast h P cf

theorem clear_smaller {M : Board n} {A B A' B' : Finset (Fin n)} {t : ℕ}
    (h : clear M t A B) (i : A' ⊆ A) (j : B' ⊆ B) : clear M t A' B' := by
  intro X hx Y hy
  exact h X (hx.trans i) Y (hy.trans j)

theorem row_erase (M : Board n) (A B : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
    mass M (A.erase i) B = mass M A B - (∑ j ∈ B, if M i j = true then 1 else 0) := by
  exact eq_sub_of_add_eq (sum_erase_add A _ hi)

theorem grow {t r c : ℕ} {u v : ℤ} (h : Cap t r c u)
    (hr : 0 < r) (num : ((r:ℤ)+1)*u < (r:ℤ)*(v+1)) : Cap t (r+1) c v := by
  intro N M A B ha hb cl
  have D : ∀ i ∈ A, mass M A B - (∑ j ∈ B, if M i j = true then 1 else 0) ≤ u := by
    intro i hi
    rw [← row_erase M A B i hi]
    exact h M _ B (by rw [card_erase_of_mem hi,ha];omega) hb
      (clear_smaller cl (erase_subset _ _) (Subset.refl _))
  have b := sum_le_sum D
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,ha,Nat.cast_add,Nat.cast_one] at b
  change ((r:ℤ)+1) * mass M A B - mass M A B ≤ ((r:ℤ)+1)*u at b
  by_contra! bad
  have b' : v+1 ≤ mass M A B := by omega
  have g := mul_le_mul_of_nonneg_left b' (show (0:ℤ) ≤ r by omega)
  linarith


end LeapsInBounds.Proofs.EdgeNeighborhood
