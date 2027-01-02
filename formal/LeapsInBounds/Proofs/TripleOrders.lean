import LeapsInBounds.Proofs.TriplePrices

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxRecDepth 100000

abbrev Pair := Point × Point
abbrev Three := Point × Point × Point
abbrev OrderData := Pair × Pair × Three × Three
def readOrder (p : OrderData) : Point → Point :=
  ![1,0,2,p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1.1,p.2.2.1.2.1,p.2.2.1.2.2,
    p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]

def encode (g : Label) : OrderData :=
  ((g 3,g 4),(g 5,g 6),(g 7,g 8,g 9),(g 10,g 11,g 12))

theorem read_encode {g : Label} (c : Compatible g) : readOrder (encode g) = g := by
  funext i
  have cut : ∀ p : Point, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
      p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by decide
  rcases cut i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c.1.symm
  · exact c.2.1.symm
  · exact c.2.2.1.symm
  all_goals rfl

def leftPairs : List Pair := [(3,4),(4,3)]
def rightPairs : List Pair := [(5,6),(6,5)]
def perm3 (a b c : Point) : List Three :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
def leftTri := perm3 7 8 9
def rightTri := perm3 10 11 12

def Listed (p : OrderData) : Prop := p.1 ∈ leftPairs ∧ p.2.1 ∈ rightPairs ∧
    p.2.2.1 ∈ leftTri ∧ p.2.2.2 ∈ rightTri
theorem in_group {g : Label} (c : Compatible g) {U : Block} (p : paint g U = U)
    {y : Point} (e : y ∈ U) (l : y ≠ 0) (m : y ≠ 1) (n : y ≠ 2) :
    g y ∈ U \ {0,1,2} := by
  have b : g y ∈ paint g U := by simpa using e
  rw [p] at b
  refine mem_sdiff.mpr ⟨b,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (a|a|a)
  · exact m (g.injective (a.trans c.2.1.symm))
  · exact l (g.injective (a.trans c.1.symm))
  · exact n (g.injective (a.trans c.2.2.1.symm))

theorem listed {g : Label} (c : Compatible g) : Listed (encode g) := by
  obtain ⟨u,v,w,t⟩ := c.2.2.2
  unfold Listed encode
  refine ⟨?_,?_,?_,?_⟩
  · have h : ∀ a ∈ Q0 \ {0,1,2}, ∀ b ∈ Q0 \ {0,1,2}, a ≠ b → (a,b) ∈ leftPairs := by decide +kernel
    exact h _ (in_group c u (y := 3) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c u (y := 4) (by decide) (by decide) (by decide) (by decide))
      (g.injective.ne (by decide))
  · have h : ∀ a ∈ Q1 \ {0,1,2}, ∀ b ∈ Q1 \ {0,1,2}, a ≠ b → (a,b) ∈ rightPairs := by decide +kernel
    exact h _ (in_group c v (y := 5) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c v (y := 6) (by decide) (by decide) (by decide) (by decide))
      (g.injective.ne (by decide))
  · have h : ∀ a ∈ Q2 \ {0,1,2}, ∀ b ∈ Q2 \ {0,1,2}, ∀ c ∈ Q2 \ {0,1,2}, a ≠ b → a ≠ c → b ≠ c → (a,b,c) ∈ leftTri := by decide +kernel
    exact h _ (in_group c w (y := 7) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c w (y := 8) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c w (y := 9) (by decide) (by decide) (by decide) (by decide))
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
  · have h : ∀ a ∈ Q3 \ {0,1,2}, ∀ b ∈ Q3 \ {0,1,2}, ∀ c ∈ Q3 \ {0,1,2}, a ≠ b → a ≠ c → b ≠ c → (a,b,c) ∈ rightTri := by decide +kernel
    exact h _ (in_group c t (y := 10) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c t (y := 11) (by decide) (by decide) (by decide) (by decide))
      _ (in_group c t (y := 12) (by decide) (by decide) (by decide) (by decide))
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))

def ValidFor (l : Price) (c : OrderData) : Prop :=
  ∀ S ∈ fullSet, value (bits (S.image (readOrder c))) l = 0

instance (l : Price) (c : OrderData) : Decidable (ValidFor l c) := by
  unfold ValidFor
  infer_instance

def Certified (c : OrderData) : Prop :=
  ∃ l n, Check l n ∧ ValidFor l c

end LeapsInBounds.Proofs.TripleLinks
