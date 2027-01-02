import LeapsInBounds.Proofs.ZPanel

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

def marks (n z : ℕ) := (range n).filter fun i => z.testBit i
def cells (z : ℕ) := marks 13 z

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => pop n z + if z.testBit n then 1 else 0

def weight (z : ℕ) := pop 13 z

@[simp] theorem mark_iff {n z i : ℕ} : i ∈ marks n z ↔ i < n ∧ z.testBit i = true := by
  simp [marks]

theorem pop_eq (n z : ℕ) : pop n z = (marks n z).card := by
  rw [marks,card_filter]
  induction n with
  | zero => simp [pop]
  | succ n ih => rw [sum_range_succ,pop,ih]

theorem cells_all (z : ℕ) : cells z ⊆ range 13 := filter_subset _ _

theorem all_points : cells 8191 = range 13 := by
  change marks 13 (2^13-1) = _
  ext i
  rw [mark_iff,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range,and_self]

theorem have_points {S : Finset ℕ} (h : S ⊆ range 13) :
    ∃ z : ℕ, z < 8192 ∧ cells z = S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by decide,by ext i; simp [cells]⟩
  | @insert a s _ ih =>
    obtain ⟨z,lt,eq⟩ := ih (Subset.trans (subset_insert _ _) h)
    have ha := mem_range.mp (h (mem_insert_self a s))
    have bit : 2^a < 2^13 := Nat.pow_lt_pow_right (by decide) ha
    refine ⟨2^a ||| z,Nat.or_lt_two_pow bit lt,?_⟩
    rw [← eq]
    ext i
    simp only [cells,mark_iff,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,mem_insert]
    constructor
    · rintro ⟨hi,hz|hz⟩
      · exact Or.inl hz.symm
      · exact Or.inr ⟨hi,hz⟩
    · rintro (rfl|⟨l,t⟩)
      · exact ⟨ha,Or.inl rfl⟩
      · exact ⟨l,Or.inr t⟩

theorem combine (m n : ℕ) : cells (m ||| n) = cells m ∪ cells n := by
  ext i
  simp only [cells,mark_iff,mem_union,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem overlap (m n : ℕ) : cells (m &&& n) = cells m ∩ cells n := by
  ext i
  simp only [cells,mark_iff,mem_inter,Nat.testBit_and,Bool.and_eq_true]
  tauto

theorem smaller {z u : ℕ} (h : z < 8192) :
    cells z ⊆ cells u ↔ z &&& u = z := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases lt : i < 13
    · cases e : z.testBit i with
      | false => rfl
      | true => exact congrArg (fun v => true && v) (mark_iff.mp (sub (mark_iff.mpr ⟨lt,e⟩))).2
    · have l : z < 2^i := lt_of_lt_of_le h (Nat.pow_le_pow_right (n:=2) (i:=13) (by decide) (le_of_not_gt lt))
      rw [Nat.testBit_lt_two_pow l]
      rfl
  · intro eq
    exact inter_eq_left.mp (by rw [← overlap,eq])

def board (φ : ℕ → I) (m : ℕ) : F := (cells m).image φ
def Matches (P : F) (φ : ℕ → I) := (range 13).image φ = P

variable {φ : ℕ → I}

theorem name_board (w : P.card = 13) : ∃ φ, Matches P φ := by
  let e := P.equivFinOfCardEq w
  let φ (k : ℕ) : I := if h : k < 13 then (e.symm ⟨k,h⟩).val else 0
  refine ⟨φ,?_⟩
  unfold Matches
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [φ,dite_eq_left (mem_range.mp hk)]
    exact (e.symm _).property
  · intro hx
    let k := e ⟨x,hx⟩
    apply mem_image.mpr
    refine ⟨k.val,mem_range.mpr k.isLt,?_⟩
    simp [φ,k]

theorem Matches.inj (h : Matches P φ) (w : P.card = 13) :
    Set.InjOn φ (↑(range 13)) := by
  apply card_image_iff.mp
  unfold Matches at h
  rw [h,w,card_range]

theorem Matches.sub (h : Matches P φ) (z : ℕ) : board φ z ⊆ P :=
  (image_subset_image (f:=φ) (cells_all z)).trans_eq h

theorem Matches.find (h : Matches P φ) (sub : A ⊆ P) :
    ∃ z : ℕ, z < 8192 ∧ board φ z = A := by
  obtain ⟨z,l,e⟩ := have_points (filter_subset (fun i => φ i ∈ A) (range 13))
  refine ⟨z,l,?_⟩
  unfold Matches at h
  rw [board,e,← filter_image (p:=fun j => j ∈ A),h]
  ext i
  simp only [mem_filter,and_iff_right_of_imp (show i ∈ A → i ∈ P from fun t => sub t)]

theorem board_size (h : Matches P φ) (w : P.card = 13) (z : ℕ) :
    (board φ z).card = weight z := by
  rw [board,card_image_of_injOn ((h.inj w).mono (cells_all z)),weight,pop_eq]
  rfl

theorem board_join (φ : ℕ → I) (z u : ℕ) :
    board φ (z ||| u) = board φ z ∪ board φ u := by
  rw [board,combine,image_union];rfl

theorem board_meet (h : Matches P φ) (w : P.card = 13) (z u : ℕ) :
    board φ (z &&& u) = board φ z ∩ board φ u := by
  unfold board
  rw [overlap,image_inter_of_injOn]
  exact (h.inj w).mono (Set.union_subset (cells_all z) (cells_all u))

theorem board_sub (h : Matches P φ) (w : P.card = 13) {z : ℕ} (l : z < 8192) (u : ℕ) :
    board φ z ⊆ board φ u ↔ z &&& u = z :=
  (image_subset_image_iff_of_injOn (h.inj w) (cells_all z) (cells_all u)).trans (smaller l)

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
