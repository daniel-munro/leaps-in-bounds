import LeapsInBounds.Proofs.SevenDegree

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

def sides (D : List ℕ) : List (List Item) :=
  let total := 30-volume D/2
  (options D 5 3 2 4 total).filter fun X => weight X == total

def possibleEdges (B C : List Item) : ℕ := (B.map (fun x => (C.map (evades x)).sum)).sum

def touch (x : Item) (i : ℕ) := (x.code.testBit i).toNat
def load (X : List Item) (i : ℕ) := (X.map fun x => touch x i).sum
def needed (D : List ℕ) (i : ℕ) := 6 - indexDegree D i

def fillMask (D : List ℕ) := vector (fun _ => 8) (List.range D.length)
def ceiling (D : List ℕ) := vector (fun i => 7-needed D i) (List.range D.length)
def demand (D : List ℕ) := vector (needed D) (List.range D.length)
def footprint (D : List ℕ) (X : List Item) := vector (load X) (List.range D.length)

def available (D : List ℕ) (a : ℕ) := ((ceiling D+a) &&& fillMask D) == 0

def fours (D : List ℕ) :=
  ((picks D).filter fun x => x.size == 4).map fun x =>
    (vector (touch x) (List.range D.length),value (tests 6 6 D) x)

def complete (D : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, z, w => (z == demand D) && (w &&& bars (tests 6 6 D) == 0)
  | k+1, z, w =>
    (fours D).any fun r => available D (r.1+z) && complete D k (r.1+z) (r.2+w)

def canFill (D : List ℕ) (B C : List Item) :=
  if volume D/2 ≤ 15 + possibleEdges B C then
    complete D 3 (footprint D (B++C)) (bias 6 (tests 6 6 D)+sumVal (tests 6 6 D) B)
  else false

def excludes (D : List ℕ) :=
  (sides D).all fun B => (sides D).all fun C => !(canFill D B C)

theorem footprint_cons (D : List ℕ) (x : Item) (xs : List Item) :
    footprint D (x::xs) = vector (touch x) (List.range D.length) + footprint D xs := by
  unfold footprint load
  rw [vector_plus]
  rfl

theorem room {D : List ℕ} {X : List Item}
    (h : ∀ i < D.length, load X i ≤ needed D i) : available D (footprint D X) = true := by
  rw [available,beq_iff_eq,ceiling,footprint,fillMask,vector_plus]
  apply vector_clean
  intro i hi
  have := h i (List.mem_range.mp hi)
  have hn : needed D i ≤ 6 := Nat.sub_le _ _
  omega

theorem complete_of {D : List ℕ} {X Y A : List Item} (elig : ∀ x ∈ A, x ∈ picks D ∧ x.size = 4)
    (eq : ∀ i < D.length, load (A++X) i = needed D i)
    (good : safe (tests 6 6 D) 6 (A++Y) = true) :
    complete D A.length (footprint D X) (bias 6 (tests 6 6 D)+sumVal (tests 6 6 D) Y) = true := by
  induction A generalizing X Y with
  | nil =>
    have hc : footprint D X = demand D := by
      unfold footprint demand
      have e : ∀ f g : ℕ → ℕ, ∀ l : List ℕ, (∀ i ∈ l, f i = g i) → vector f l = vector g l := by
        intro f g l
        induction l with
        | nil => intro; rfl
        | cons a as ih =>
          intro h
          obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp h
          rw [vector,vector,h1,ih h2]
      exact e _ _ _ (fun i hi => eq _ (List.mem_range.mp hi))
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hc,good⟩
  | cons x A ih =>
    obtain ⟨⟨inD,sz⟩,el⟩ := List.forall_mem_cons.mp elig
    have mov (Z : List Item) (f : Item → ℕ) :
        (((x::A)++Z).map f).sum = ((A++(x::Z)).map f).sum := by
      simp only [List.cons_append,List.map_cons,List.map_append,List.sum_cons,List.sum_append];omega
    have eq' : ∀ i < D.length, load (A++(x::X)) i = needed D i := by
      intro i hi
      rw [load,←mov]
      exact eq i hi
    have good' : safe (tests 6 6 D) 6 (A++(x::Y)) = true := by
      unfold safe sumVal
      rw [←mov]
      exact good
    have leg := ih (X:=x::X) (Y:=x::Y) el eq' good'
    have fr := room (D:=D) (X:=x::X) (by
      intro i hi
      rw [←eq' i hi]
      simp only [load,List.map_append,List.sum_append]
      omega)
    rw [footprint_cons] at leg fr
    rw [List.length_cons,complete,List.any_eq_true]
    refine ⟨_,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨inD,beq_iff_eq.mpr sz⟩,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨fr,?_⟩⟩
    have move (s : List Item) : bias 6 s + sumVal s (x::Y) =
        value s x + (bias 6 s + sumVal s Y) := by
      simp only [sumVal,List.map_cons,List.sum_cons];omega
    rw [move] at leg
    exact leg

theorem kill {D : List ℕ} {A B C : List Item}
    (hb : B ∈ sides D) (hc : C ∈ sides D) (tri : A.length = 3)
    (he : volume D/2 ≤ 15 + possibleEdges B C)
    (elig : ∀ x ∈ A, x ∈ picks D ∧ x.size = 4)
    (eq : ∀ i < D.length, load (A++(B++C)) i = needed D i)
    (ok : safe (tests 6 6 D) 6 (A++B) = true) (no : excludes D = true) : False := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp no B hb) C hc
  have e := complete_of elig eq ok
  rw [tri] at e
  simp only [canFill,ite_eq_left he,e,Bool.not_true] at a
  contradiction

end LeapsInBounds.Proofs.Seven
