import LeapsInBounds.Proofs.ZNineLocal

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

abbrev Tail := F × F × F × F
abbrev Row := F × Tail
def atCol (A : Row) (j : F) : F :=
  match j.val with
  | 0 => A.1
  | 1 => A.2.1
  | 2 => A.2.2.1
  | 3 => A.2.2.2.1
  | _ => A.2.2.2.2

def grid (A B C : Row) : Square := fun p =>
  match p.1.val with
  | 0 => p.2
  | 1 => atCol A p.2
  | 2 => atCol B p.2
  | _ => atCol C p.2

def rowOf (L : Square) (i : G) : Row :=
  (L (i,0),L (i,1),L (i,2),L (i,3),L (i,4))

def pass (i a b c d : F) : Bool :=
    i != 0 && a != 1 && b != 2 && c != 3 && d != 4 &&
    a != i && b != i && c != i && d != i &&
    a != b && a != c && a != d && b != c && b != d && c != d

def tailAway (A B : Tail) : Bool :=
    A.1 != B.1 && A.2.1 != B.2.1 && A.2.2.1 != B.2.2.1 && A.2.2.2 != B.2.2.2

def allowed (i : F) : List Tail :=
  match i.val with
  | 1 => [(0,3,4,2),(0,4,2,3),(2,0,4,3),(2,3,4,0),(2,4,0,3),(3,0,4,2),(3,4,0,2),(3,4,2,0),(4,0,2,3),(4,3,0,2),(4,3,2,0)]
  | 2 => [(0,1,4,3),(0,3,4,1),(0,4,1,3),(3,0,4,1),(3,1,4,0),(3,4,0,1),(3,4,1,0),(4,0,1,3),(4,1,0,3),(4,3,0,1),(4,3,1,0)]
  | 3 => [(0,1,4,2),(0,4,1,2),(0,4,2,1),(2,0,4,1),(2,1,4,0),(2,4,0,1),(2,4,1,0),(4,0,1,2),(4,0,2,1),(4,1,0,2),(4,1,2,0)]
  | 4 => [(0,1,2,3),(0,3,1,2),(0,3,2,1),(2,0,1,3),(2,1,0,3),(2,3,0,1),(2,3,1,0),(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0)]
  | _ => []

set_option maxHeartbeats 15000000 in
theorem catalog : ∀ i a b c d : F, pass i a b c d = true →
    (a,b,c,d) ∈ allowed i := by decide +kernel

def optionsAt (i : F) : List Row := (allowed i).map fun r => (i,r)
def choices : List Row := (List.finRange 5).flatMap optionsAt

def away (A B : Row) := A.1 != B.1 && tailAway A.2 B.2

theorem reduced_row {L : Square} (h : Latin L) (i : G) (v : i ≠ 0) :
    rowOf L i ∈ optionsAt (L (i,0)) := by
  refine List.mem_map.mpr ⟨(rowOf L i).2,?_,rfl⟩
  apply catalog
  have d (j : F) : L (i,j) ≠ j := fun e => v (h.col j (e.trans (h.hor j).symm))
  have r (j k : F) (ne : j ≠ k) : L (i,j) ≠ L (i,k) := (h.row i).ne ne
  simp only [pass,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d 0,d 1⟩,d 2⟩,d 3⟩,d 4⟩,r 1 0 (by decide)⟩,r 2 0 (by decide)⟩,
    r 3 0 (by decide)⟩,r 4 0 (by decide)⟩,r 1 2 (by decide)⟩,r 1 3 (by decide)⟩,
    r 1 4 (by decide)⟩,r 2 3 (by decide)⟩,r 2 4 (by decide)⟩,r 3 4 (by decide)⟩

theorem chosen {L : Square} (h : Latin L) (i : G) (v : i ≠ 0) :
    rowOf L i ∈ choices :=
  List.mem_flatMap.mpr ⟨_,by simp,reduced_row h i v⟩

theorem reduced_away {L : Square} (h : Latin L) {i k : G} (n : i ≠ k) :
    away (rowOf L i) (rowOf L k) = true := by
  simp only [rowOf,away,tailAway,Bool.and_eq_true,bne_iff_ne]
  exact ⟨(h.col 0).ne n,⟨⟨⟨(h.col 1).ne n,(h.col 2).ne n⟩,(h.col 3).ne n⟩,(h.col 4).ne n⟩⟩

theorem restore {L : Square} (h : Latin L) :
    grid (rowOf L 1) (rowOf L 2) (rowOf L 3) = L := by
  funext ⟨i,j⟩
  have first : ∀ x : G, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
  have last : ∀ x : F, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by decide
  rcases first i with rfl|rfl|rfl|rfl <;>
    rcases last j with rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | exact (h.hor _).symm

def idx (a b : F) := 5 * a.val + b.val
def stamp (a b : Row) : ℕ :=
  2^idx (atCol a 0) (atCol b 0) ||| 2^idx (atCol a 1) (atCol b 1) |||
  2^idx (atCol a 2) (atCol b 2) ||| 2^idx (atCol a 3) (atCol b 3) |||
  2^idx (atCol a 4) (atCol b 4)

theorem from_stamp {A B : Square} (i : G) (z : ℕ)
    (p : (stamp (rowOf A i) (rowOf B i)).testBit z) :
    ∃ j : F, idx (A (i,j)) (B (i,j)) = z := by
  simp only [stamp,Nat.testBit_or,Nat.testBit_two_pow,decide_eq_true_eq,Bool.or_eq_true] at p
  rcases p with (((a|a)|a)|a)|a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩
  · exact ⟨3,a⟩
  · exact ⟨4,a⟩

theorem apart {A B : Square} (h : Reduced A B) {i k : G} (ne : i ≠ k) :
    stamp (rowOf A i) (rowOf B i) &&& stamp (rowOf A k) (rowOf B k) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and]
  by_cases p : (stamp (rowOf A i) (rowOf B i)).testBit z
  · by_cases q : (stamp (rowOf A k) (rowOf B k)).testBit z
    · obtain ⟨x,a⟩ := from_stamp i z p
      obtain ⟨y,b⟩ := from_stamp k z q
      unfold idx at a b
      have u1 : A (i,x) = A (k,y) := Fin.ext (by omega)
      have u2 : B (i,x) = B (k,y) := Fin.ext (by omega)
      have u : (i,x) = (k,y) := h.pair (Prod.ext u1 u2)
      exact False.elim (ne (congrArg Prod.fst u))
    simp [q]
  simp [p]

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
