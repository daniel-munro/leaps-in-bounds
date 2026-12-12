import LeapsInBounds.Proofs.CircleInTriangleSeventeenBase
import Lean

namespace T17

def maskCells (p : ℕ) : Finset ℕ :=
  (Finset.range 25).filter (fun i => p.testBit i = true)

def Hit (M : Finset ℕ) (s : ℕ) : Prop :=
  ∃ j ∈ maskCells s, j ∈ M

def Impossible (M : Finset ℕ) (p : ℕ) : Prop :=
  ¬ maskCells p ⊆ M

/-- Setting one previously unknown cell to omitted. Also works if already set. -/
def extend (p j : ℕ) : ℕ := p ||| (2 ^ j)

private theorem mem_extend {p j i : ℕ} (h : i ∈ maskCells (extend p j)) :
    i ∈ maskCells p ∨ i = j := by
  have pair := Finset.mem_filter.mp h
  have bit : (p ||| 2 ^ j).testBit i = true := pair.2
  by_cases eq : i = j
  · exact Or.inr eq
  · exact Or.inl (Finset.mem_filter.mpr ⟨pair.1, by
      simpa [Nat.testBit_or, Nat.testBit_two_pow, eq, Ne.symm eq] using bit⟩)

/-- Eight identified omissions exhaust the omission set. -/
theorem leaf {M : Finset ℕ} {p s : ℕ} (sizeM : M.card = 8)
    (sizeP : (maskCells p).card = 8)
    (disj : Disjoint (maskCells p) (maskCells s)) (hit : Hit M s) : Impossible M p := by
  intro sub
  have equal : maskCells p = M := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨j, inS, inM⟩ := hit
  exact Finset.disjoint_left.mp disj (equal.symm ▸ inM) inS

/-- Every hit of the chosen support leads to a certified child. Child validity
    suffices even without a disjointness premise at internal nodes. -/
theorem node {M : Finset ℕ} {p s : ℕ} (hit : Hit M s)
    (children : ∀ j ∈ maskCells s, Impossible M (extend p j)) : Impossible M p := by
  intro sub
  obtain ⟨j, inS, inM⟩ := hit
  apply children j inS
  intro i hi
  rcases mem_extend hi with old | rfl
  · exact sub old
  · exact inM

/-- A list of child theorem references, in the generator's chosen order. -/
def Branches (M : Finset ℕ) (p : ℕ) : List ℕ → Prop
  | [] => True
  | j :: js => Impossible M (extend p j) ∧ Branches M p js

private theorem branch_at {M : Finset ℕ} {p j : ℕ} {js : List ℕ}
    (children : Branches M p js) (member : j ∈ js) : Impossible M (extend p j) := by
  induction js with
  | nil => simp at member
  | cons k ks ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact children.1
    · exact ih children.2 tail

/-- Generator interface. The coverage check allows extra children, but cannot
    drop any bit of the selected support. -/
theorem node_list {M : Finset ℕ} {p s : ℕ} (js : List ℕ)
    (covers : maskCells s ⊆ js.toFinset) (hit : Hit M s)
    (children : Branches M p js) : Impossible M p := by
  apply node hit
  intro j hj
  apply branch_at children
  simpa using covers hj

theorem root {M : Finset ℕ} (h : Impossible M 0) : False := by
  apply h
  rw [show maskCells 0 = ∅ by decide]
  exact Finset.empty_subset _

/-- Population count on board slots below the given cutoff. -/
def countLow (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if p.testBit n then countLow p n + 1 else countLow p n

private theorem countLow_card (p n : ℕ) :
    ((Finset.range n).filter (fun i => p.testBit i = true)).card = countLow p n := by
  induction n with
  | zero => simp [countLow]
  | succ n ih =>
    have hf : n ∉ (Finset.range n).filter (fun i => p.testBit i = true) := by simp
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hb : p.testBit n <;> simp [countLow, hb, hf, ih]

private theorem disjoint_of_and_zero {p s : ℕ} (h : p &&& s = 0) :
    Disjoint (maskCells p) (maskCells s) := by
  apply Finset.disjoint_left.mpr
  intro i hip his
  have hp : p.testBit i = true := (Finset.mem_filter.mp hip).2
  have hs : s.testBit i = true := (Finset.mem_filter.mp his).2
  have hbit := congrArg (fun z : ℕ => z.testBit i) h
  simp [Nat.testBit_and, hp, hs] at hbit

/-- Closed masks require only 25 bit tests for cardinality and a single
    bitwise AND for disjointness. High bits in p are ignored by countLow. -/
theorem leafFast {M : Finset ℕ} {p s : ℕ} (sizeM : M.card = 8)
    (sizeP : countLow p 25 = 8) (disj : p &&& s = 0) (hit : Hit M s) :
    Impossible M p :=
  leaf sizeM ((countLow_card p 25).trans sizeP) (disjoint_of_and_zero disj) hit

/-- Encode the child indices; extra or repeated indices are harmless. -/
def listMask : List ℕ → ℕ
  | [] => 0
  | j :: js => 2^j ||| listMask js

private theorem mem_of_listMask_bit {i : ℕ} (js : List ℕ)
    (hb : (listMask js).testBit i = true) : i ∈ js := by
  induction js with
  | nil => simp [listMask] at hb
  | cons j js ih =>
    by_cases h : j = i
    · exact List.mem_cons.mpr (Or.inl h.symm)
    · apply List.mem_cons.mpr
      apply Or.inr
      apply ih
      simpa [listMask, Nat.testBit_or, Nat.testBit_two_pow, h] using hb

theorem nodeFast {M : Finset ℕ} {p s : ℕ} (js : List ℕ)
    (covers : s &&& listMask js = s) (hit : Hit M s)
    (children : Branches M p js) : Impossible M p := by
  apply node_list js _ hit children
  intro i his
  have hs : s.testBit i = true := (Finset.mem_filter.mp his).2
  have he := congrArg (fun z : ℕ => z.testBit i) covers
  have hb : (listMask js).testBit i = true := by
    simpa [Nat.testBit_and, hs] using he
  exact List.mem_toFinset.mpr (mem_of_listMask_bit js hb)

/-- An impossible set of occupied cells requires a missing noncorner label. -/
theorem hitOf {s t : ℕ} (refuted : Refuted s) (h : s = t ||| 2^0 ||| 2^4 ||| 2^14)
    (m : Model) : Hit m.absent t := by
  by_contra miss
  have inside {i : ℕ} (hi : live s i = true) : i < 25 ∧ i ∉ m.absent := by
    obtain ⟨le,bit⟩ : i < 25 ∧ s.testBit i = true := by simpa [live] using hi
    refine ⟨le, ?_⟩
    rw [h] at bit
    by_cases h0 : 0 = i
    · exact h0 ▸ m.fixed.1
    by_cases h4 : 4 = i
    · exact h4 ▸ m.fixed.2.1
    by_cases h14 : 14 = i
    · exact h14 ▸ m.fixed.2.2
    have present : t.testBit i = true := by
      simpa only [Nat.testBit_or,Nat.testBit_two_pow,h0,h4,h14,decide_false,Bool.or_false] using bit
    exact fun bad => miss ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr le,present⟩,bad⟩
  apply refuted
  exact {
    p := m.p
    valid := fun i hi => m.valid i (inside hi).1 (inside hi).2
    init := fun i hi => m.init i (inside hi).1 (inside hi).2
    apart := fun i j hi hj => m.apart i j (inside hi).1 (inside hi).2 (inside hj).1 (inside hj).2
  }

/-! Reconstruct the eight-omission coverage proof from its geometric supports.
No search decision is trusted: the kernel checks every disjointness equation,
every witness application, and every branch through `nodeFast` or `leafFast`.
-/
namespace Cover
open Lean

abbrev Omission (p : ℕ) := ∀ (m : Model), m.absent.card = 8 → Impossible m.absent p

private abbrev Children (p : ℕ) (js : List ℕ) :=
  ∀ (m : Model), m.absent.card = 8 → Branches m.absent p js

private theorem noChildren (p : ℕ) : Children p [] := fun _ _ => True.intro

private theorem addChild (p j : ℕ) (js : List ℕ)
    (child : Omission (extend p j)) (rest : Children p js) : Children p (j :: js) :=
  fun m hm => ⟨child m hm, rest m hm⟩

private theorem splitCase (p s : ℕ) (js : List ℕ) (covers : s &&& listMask js = s)
    (hit : ∀ m : Model, Hit m.absent s) (children : Children p js) : Omission p :=
  fun m hm => nodeFast js covers (hit m) (children m hm)

private theorem leafCase (p s : ℕ) (eight : countLow p 25 = 8) (disjoint : p &&& s = 0)
    (hit : ∀ m : Model, Hit m.absent s) : Omission p :=
  fun m hm => leafFast hm eight disjoint (hit m)

private def caseName (p : Nat) : Name :=
  if p == 0 then `T17.omit0 else Name.str `T17.Cover.generated s!"omit{p}"

private def natRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit n)

/-- At each step pass the bitset of supports avoiding all omissions
selected so far. The lowest set bit is the index of the first such
support. Only the resulting individual proofs are kernel checked. -/
private def visit (supports compatible : Array Nat) : Nat → Nat → Nat → StateT (Std.HashSet Nat) CoreM Unit
  | remaining, p, eligible => do
    if (← get).contains p then return
    if eligible == 0 then throwError "no support left for {p}"
    let first := (eligible &&& ((1 <<< supports.size) - eligible)).log2
    let some s := supports[first]?
      | throwError "coverage incomplete: no support disjoint from partial omission mask {p}"
    let full := s ||| 16401
    let hit := mkApp4 (mkConst ``hitOf) (mkNatLit full) (mkNatLit s)
      (mkConst (Name.str `T17 s!"rule{full}")) (natRefl full)
    let P := mkNatLit p
    let S := mkNatLit s
    let proof ← match remaining with
      | 0 => pure <| mkAppN (mkConst ``leafCase) #[P,S,natRefl 8,natRefl 0,hit]
      | n+1 => do
        let mut js := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
        let mut children := mkApp (mkConst ``noChildren) P
        -- Prepending in reverse order produces the increasing list of set bits.
        for offset in [0:25] do
          let j := 24-offset
          if s.testBit j then
            let child := p ||| (1 <<< j)
            visit supports compatible n child (eligible &&& compatible[j]!)
            let J := mkNatLit j
            children := mkAppN (mkConst ``addChild)
              #[P,J,js,mkConst (caseName child),children]
            js := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) J js
        pure <| mkAppN (mkConst ``splitCase) #[P,S,js,natRefl s,hit,children]
    addDecl <| .thmDecl {
      name := caseName p, levelParams := [], type := mkApp (mkConst ``Omission) P, value := proof
    }
    modify fun checked => checked.insert p

/-- In supplied order, choose the first support disjoint from each partial
omission mask. Repeated masks share the same kernel-checked child theorem.
The exported root is `T17.omit0 (m : Model) (h : m.absent.card = 8)`. -/
def generate (supports : Array Nat) : CoreM Unit := do
  for s in supports do
    if s >= 2^25 then throwError "support {s} exceeds the 25-cell board"
  let mut compatible : Array Nat := #[]
  for j in [:25] do
    let mut flags := 0
    for i in [:supports.size] do
      if !(supports[i]!.testBit j) then flags := flags ||| (1 <<< i)
    compatible := compatible.push flags
  let _ ← (visit supports compatible 8 0 ((1 <<< supports.size)-1)).run {}
  pure ()

end Cover

end T17
