import LeapsInBounds.Proofs.ZFortyLocal

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

abbrev Row := F × F × F × F
def atCol (i : F) (A : Row) (j : F) : F :=
  match j.val with
  | 0 => i
  | 1 => A.1
  | 2 => A.2.1
  | 3 => A.2.2.1
  | _ => A.2.2.2

def grid (A B C D : Row) : Square := fun p =>
  match p.1.val with
  | 0 => p.2
  | 1 => atCol 1 A p.2
  | 2 => atCol 2 B p.2
  | 3 => atCol 3 C p.2
  | _ => atCol 4 D p.2

def rowOf (L : Square) (i : F) : Row :=
  (L (i,1),L (i,2),L (i,3),L (i,4))

def pass (i a b c d : F) : Bool :=
    i != 0 && a != 1 && b != 2 && c != 3 && d != 4 &&
    a != i && b != i && c != i && d != i &&
    a != b && a != c && a != d && b != c && b != d && c != d

def away (A B : Row) : Bool :=
    A.1 != B.1 && A.2.1 != B.2.1 && A.2.2.1 != B.2.2.1 && A.2.2.2 != B.2.2.2

def allowed (i : F) : List Row :=
  match i.val with
  | 1 => [(0,3,4,2),(0,4,2,3),(2,0,4,3),(2,3,4,0),(2,4,0,3),(3,0,4,2),(3,4,0,2),(3,4,2,0),(4,0,2,3),(4,3,0,2),(4,3,2,0)]
  | 2 => [(0,1,4,3),(0,3,4,1),(0,4,1,3),(3,0,4,1),(3,1,4,0),(3,4,0,1),(3,4,1,0),(4,0,1,3),(4,1,0,3),(4,3,0,1),(4,3,1,0)]
  | 3 => [(0,1,4,2),(0,4,1,2),(0,4,2,1),(2,0,4,1),(2,1,4,0),(2,4,0,1),(2,4,1,0),(4,0,1,2),(4,0,2,1),(4,1,0,2),(4,1,2,0)]
  | 4 => [(0,1,2,3),(0,3,1,2),(0,3,2,1),(2,0,1,3),(2,1,0,3),(2,3,0,1),(2,3,1,0),(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0)]
  | _ => []

set_option maxHeartbeats 15000000 in
theorem catalog : ∀ i a b c d : F, pass i a b c d = true →
    (a,b,c,d) ∈ allowed i := by decide +kernel

theorem reduced_row {L : Square} (h : Reduced L) (i : F) (v : i ≠ 0) :
    rowOf L i ∈ allowed i := by
  unfold rowOf
  apply catalog
  have d (j : F) : L (i,j) ≠ j := fun e => v (h.col j (e.trans (h.hor j).symm))
  have t (j : F) (ne : j ≠ 0) : L (i,j) ≠ i :=
    fun e => ne (h.row i (e.trans (h.vert i).symm))
  have r (j k : F) (ne : j ≠ k) : L (i,j) ≠ L (i,k) := (h.row i).ne ne
  simp only [pass,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v,d 1⟩,d 2⟩,d 3⟩,d 4⟩,t 1 (by decide)⟩,t 2 (by decide)⟩,
    t 3 (by decide)⟩,t 4 (by decide)⟩,r 1 2 (by decide)⟩,r 1 3 (by decide)⟩,
    r 1 4 (by decide)⟩,r 2 3 (by decide)⟩,r 2 4 (by decide)⟩,r 3 4 (by decide)⟩

theorem reduced_away {L : Square} (h : Reduced L) {i k : F} (n : i ≠ k) :
    away (rowOf L i) (rowOf L k) = true := by
  simp only [rowOf,away,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨(h.col 1).ne n,(h.col 2).ne n⟩,(h.col 3).ne n⟩,(h.col 4).ne n⟩

theorem restore {L : Square} (h : Reduced L) :
    grid (rowOf L 1) (rowOf L 2) (rowOf L 3) (rowOf L 4) = L := by
  funext ⟨i,j⟩
  have cases : ∀ x : F, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases j with rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact (h.hor _).symm | exact (h.vert _).symm

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
