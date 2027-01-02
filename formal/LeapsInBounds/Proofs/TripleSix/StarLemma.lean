module
public import LeapsInBounds.Proofs.TripleSix.Normal
public import LeapsInBounds.Proofs.TripleSix.Frame


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

theorem listed (cat : CompleteCatalogue) {B : Family} (h : IsCovering 13 6 3 B) {x : Point}
    (hx : degree B x = 9) :
    ∃ i < 107, Nonempty (Star B x (diagram i)) := by
  obtain ⟨R,Y,g⟩ := optimal hx
  obtain ⟨i,hi,p,q,e⟩ := cat _ (link_of_optimal h g)
  exact ⟨i,hi,star_of_perm g.rows g.cols e⟩

def plate (D j : ℕ) : ℕ := recordBits (fun r => D.testBit (12*r+j)) 9

theorem plate_small (D j : ℕ) : plate D j < 512 := record_small _ 9

theorem Star.uses {B x D} (A : Star B x D) (r : Fin 9) (j : Fin 12) :
    (plate D j.val).testBit r.val = true ↔ A.pt j ∈ A.row r := by
  rw [plate,recordBits_eq,A.entry]
  simp [r.isLt]

def through (B : Family) (x y a b : Point) :=
  (B.filter fun t => x ∈ t ∧ y ∈ t ∧ a ∈ t ∧ b ∈ t).card

def degreePair (B : Family) (x y : Point) := (B.filter fun t => x ∈ t ∧ y ∈ t).card

def tripleDeg (D y i j : ℕ) :=
  wt (plate D y &&& (plate D i &&& plate D j))

theorem star_count {B x D} (A : Star B x D) (y i j : Fin 12) :
    tripleDeg D y.val i.val j.val = through B x (A.pt y) (A.pt i) (A.pt j) := by
  unfold tripleDeg through
  rw [wt_sum (Nat.lt_of_le_of_lt Nat.and_le_left (plate_small _ _)),← Fin.sum_univ_eq_sum_range]
  let s := univ.filter fun r : Fin 9 => A.pt y ∈ A.row r ∧ A.pt i ∈ A.row r ∧ A.pt j ∈ A.row r
  have e : s.image A.row = B.filter fun t =>
      x ∈ t ∧ A.pt y ∈ t ∧ A.pt i ∈ t ∧ A.pt j ∈ t := by
    ext t
    constructor
    · intro ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      obtain ⟨a,b⟩ := mem_filter.mp (A.rows.good r)
      exact mem_filter.mpr ⟨a,b,(mem_filter.mp hr).2⟩
    · intro ht
      obtain ⟨a,b,c⟩ := mem_filter.mp ht
      obtain ⟨r,rfl⟩ := A.rows.all _ (mem_filter.mpr ⟨a,b⟩)
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,c⟩,rfl⟩
  rw [← e,card_image_of_injective _ A.rows.inj]
  unfold s
  rw [card_filter]
  simp only [Nat.testBit_and,Bool.and_eq_true,A.uses]

theorem portions {B x D} (A : Star B x D) (y : Fin 12) :
    wt (plate D y.val) = degreePair B x (A.pt y) := by
  have h := star_count A y y y
  simpa [tripleDeg,through,degreePair,Nat.and_self] using h

theorem degreePair_comm (B : Family) (x y : Point) :
    degreePair B x y = degreePair B y x := by
  unfold degreePair
  simp only [and_comm]

theorem through_comm (B : Family) (x y a b : Point) :
    through B x y a b = through B y x a b := by
  unfold through
  congr 1
  ext t
  simp
  tauto
