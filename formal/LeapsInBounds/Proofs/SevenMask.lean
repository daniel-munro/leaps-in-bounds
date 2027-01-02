import LeapsInBounds.Proofs.SevenCore

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


def Stable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Stable.mono (h : Stable G S) (w : A ⊆ S) : Stable G A :=
  fun u hu v hv => h u (w hu) v (w hv)

omit [DecidableRel G.Adj] in
theorem Stable.join (u : Stable G A) (v : Stable G B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Stable G (A ∪ B) := by
  intro x hx y hy
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with t|t
  · exact u _ h _ t
  · exact sep _ h _ t
  · exact fun e => sep _ t _ h e.symm
  · exact v _ h _ t

omit [DecidableEq V] in
theorem stable_nb (t : Tri G) (D : Finset V) (x : V) : Stable G (nb G D x) :=
  fun _ hu _ hv => t (mem_filter.mp hu).2 (mem_filter.mp hv).2

/-- The first vertex occupies the low bit. -/
def tag {U : Type} (P : U → Bool) : List U → ℕ
  | [] => 0
  | x::xs => Nat.bit (P x) (tag P xs)

def mask (xs : List V) (S : Finset V) := tag (fun v => decide (v ∈ S)) xs

def row (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) (x : V) :=
  tag (fun y => decide (G.Adj x y)) xs

def deck (G : SimpleGraph V) [DecidableRel G.Adj] : List V → List ℕ
  | [] => []
  | x::xs => row G xs x :: deck G xs

omit [DecidableEq V] in
@[simp] theorem deck_length (xs : List V) : (deck G xs).length = xs.length := by
  induction xs <;> simp_all [deck]

omit [DecidableEq V] in
theorem tag_eq {P Q : V → Bool} (h : ∀ x ∈ xs, P x = Q x) : tag P xs = tag Q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tag,tag,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

omit [DecidableEq V] in
theorem tag_bit {P : V → Bool} {i : ℕ} (h : i < xs.length) :
    (tag P xs).testBit i = P xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [tag,Nat.testBit_bit_succ]
      exact ih (by simpa using h : i < xs.length)

theorem bit_cross (a b : Bool) (u v : ℕ) :
    Nat.bit a u &&& Nat.bit b v = Nat.bit (a && b) (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i <;> simp only [Nat.testBit_and,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

omit [DecidableEq V] in
theorem tag_disjoint {P Q : V → Bool} :
    tag P xs &&& tag Q xs = 0 ↔ ∀ v ∈ xs, P v = true → Q v = true → False := by
  induction xs with
  | nil => simp [tag]
  | cons x xs ih =>
    have e (b : Bool) (t : ℕ) : Nat.bit b t = 0 ↔ b = false ∧ t = 0 := by
      cases b <;> simp
    rw [tag,tag,bit_cross,e,ih,List.forall_mem_cons]
    cases hp : P x <;> cases hq : Q x <;> simp

theorem row_mask : row G xs x = mask xs (nb G xs.toFinset x) := by
  apply tag_eq
  intro y h
  simp [nb,h]

theorem row_zero (h : A ⊆ xs.toFinset) :
    row G xs x &&& mask xs A = 0 ↔ ∀ y ∈ A, ¬ G.Adj x y := by
  rw [row,mask,tag_disjoint]
  simp only [decide_eq_true_eq]
  exact ⟨fun b y hy a => b y (List.mem_toFinset.mp (h hy)) a hy,
    fun b y _ a hy => b y hy a⟩

theorem masks_zero (h : A ⊆ xs.toFinset) :
    mask xs A &&& mask xs B = 0 ↔ Disjoint A B := by
  rw [mask,mask,tag_disjoint,Finset.disjoint_left]
  simp only [decide_eq_true_eq]
  exact ⟨fun b y hy => b y (List.mem_toFinset.mp (h hy)) hy,
    fun b _ _ ha hb => b ha hb⟩

theorem mask_insert (h : x ∉ xs.toFinset) :
    mask xs (insert x A) = mask xs A := by
  apply tag_eq
  intro y hy
  have ne : y ≠ x := by rintro rfl; exact h (List.mem_toFinset.mpr hy)
  simp [ne]

theorem mask_erase (h : x ∉ xs.toFinset) :
    mask xs (A.erase x) = mask xs A := by
  apply tag_eq
  intro y hy
  have ne : y ≠ x := by rintro rfl; exact h (List.mem_toFinset.mpr hy)
  simp [ne]

end LeapsInBounds.Proofs.Seven
