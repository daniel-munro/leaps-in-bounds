import LeapsInBounds.Proofs.ZFortyLayout

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

abbrev Tri := Cell × Cell × Cell
def vertices (t : Tri) : List Cell := [t.1,t.2.1,t.2.2]
def digit (p : Cell) := 5 * p.1.val + p.2.val
def tag (t : Tri) := 625 * digit t.1 + 25 * digit t.2.1 + digit t.2.2

theorem digit_inj : Function.Injective digit := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simp only [digit] at e
  have u : a = c := Fin.ext (by omega)
  have v : b = d := Fin.ext (by omega)
  rw [u,v]

def cells : List Cell :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)

def safe (L : Square) (x y : Cell) : Bool :=
  x.1 != y.1 && x.2 != y.2 && L x != L y

@[simp] theorem safe_iff {L : Square} {x y : Cell} :
    safe L x y = true ↔ Different L x y := by
  simp [Different,safe,and_assoc]

def afterCell (L : Square) (x y : Cell) : Bool :=
  decide (digit x < digit y) && safe L x y

def triangles (L : Square) (p : Cell) : List Tri :=
  let X := cells.filter (safe L p)
  X.flatMap fun a =>
    let Y := X.filter (afterCell L a)
    Y.flatMap fun b =>
      (Y.filter (afterCell L b)).map fun c => (a,b,c)

theorem all_cells (p : Cell) : p ∈ cells := by
  rcases p with ⟨a,b⟩
  simp [cells]

theorem triangle_in {L : Square} {p a b c : Cell}
    (pa : Different L p a) (pb : Different L p b) (pc : Different L p c)
    (ab : Different L a b) (ac : Different L a c) (bc : Different L b c)
    (l : digit a < digit b) (r : digit b < digit c) :
    (a,b,c) ∈ triangles L p := by
  refine List.mem_flatMap.mpr ⟨a,?_,List.mem_flatMap.mpr
    ⟨b,?_,List.mem_map.mpr ⟨c,?_,rfl⟩⟩⟩
  · simp [all_cells,pa]
  · simp [afterCell,all_cells,pb,ab,l]
  · simp [afterCell,all_cells,pc,ac,bc,r,lt_trans l r]

theorem have_triangle {L : Square} {p : Cell} {U : Finset Cell} (w : U.card = 3)
    (s : ∀ a ∈ U, Different L p a)
    (d : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → Different L a b) :
    ∃ t ∈ triangles L p, ∀ q ∈ vertices t, q ∈ U := by
  have r (a b c : Cell) (x : a ∈ U) (y : b ∈ U) (z : c ∈ U)
      (l : digit a < digit b) (m : digit b < digit c) :
      ∃ t ∈ triangles L p, ∀ q ∈ vertices t, q ∈ U := by
    refine ⟨(a,b,c),triangle_in (s a x) (s b y) (s c z)
      (d a x b y (fun e => (ne_of_lt l) (congrArg digit e)))
      (d a x c z (fun e => (ne_of_lt (l.trans m)) (congrArg digit e)))
      (d b y c z (fun e => (ne_of_lt m) (congrArg digit e))) l m,?_⟩
    simpa [vertices] using And.intro x (And.intro y z)
  obtain ⟨a,b,c,ab,ac,bc,g⟩ := card_eq_three.mp w
  have x : a ∈ U := by rw [g];simp
  have y : b ∈ U := by rw [g];simp
  have z : c ∈ U := by rw [g];simp
  have i : digit a ≠ digit b := fun e => ab (digit_inj e)
  have j : digit a ≠ digit c := fun e => ac (digit_inj e)
  have k : digit b ≠ digit c := fun e => bc (digit_inj e)
  rcases lt_or_gt_of_ne i with p|p <;> rcases lt_or_gt_of_ne j with q|q <;>
    rcases lt_or_gt_of_ne k with t|t
  all_goals first
    | exact r a b c x y z p t
    | exact r a c b x z y q t
    | exact r b c a y z x t q
    | exact r b a c y x z p q
    | exact r c a b z x y q p
    | exact r c b a z y x t p

def obstructed (L : Square) : Prop :=
  ∃ p : Cell, ∃ f : Tri → Fin 3, ∀ a ∈ triangles L p, ∀ b ∈ triangles L p,
    f a = f b → ∃ x ∈ vertices a, x ∈ vertices b

def paint (A B : List ℕ) (t : Tri) : Fin 3 :=
  if tag t ∈ A then 0 else if tag t ∈ B then 1 else 2

def certifiedColor (L : Square) (p : Cell) (A B : List ℕ) : Bool :=
  let T := triangles L p
  T.all fun a => T.all fun b =>
    paint A B a != paint A B b || (vertices a).any fun x => (vertices b).contains x

theorem no_four {L : Square} {p : Cell} {A B : List ℕ}
    (h : certifiedColor L p A B = true) : obstructed L := by
  simp only [certifiedColor,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,List.any_eq_true,
    List.contains_iff_mem] at h
  exact ⟨p,paint A B,fun a x b y e => (h a x b y).resolve_left (not_not.mpr e)⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
