import LeapsInBounds.Proofs.Geo.Structural.Ordinary
import LeapsInBounds.Proofs.C1584.Eliminate
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def parity (i j k : Item) :=
  amount i j = 3 → amount i k = 3 → count3 i j k % 2 = 1
def Pair (i j : Item) := 3 ≤ amount i j ∧ amount i j ≤ 5
def Across (l : CList) (x : Item) :=
  ∀ i ∈ l, Pair i x ∧ ∀ j ∈ l, triple i j x ∧
    (i ≠ j → parity i j x ∧ parity j i x ∧ amount i j = 3)
def Inside (i j k : Item) := count3 i j k % 2 = 1

def Low : CList → Prop
  | [] => True
  | i::is => sizeOK i ∧ i.1.2 = true ∧ ascending is i.2 ∧ Low is ∧
    (∀ j ∈ is, amount j i = 3 ∧ ∀ k ∈ is, Inside j k i)

theorem limit_wt (n : Nat) : wt n < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem validOnes {n : Nat} (hn : n < 256) : ones.testBit n = true := by
  rw [ones,Nat.testBit_two_pow_sub_one,decide_eq_true hn]
theorem bitOdd {i j x : Item} (bi : i.2 < 256) (bx : x.2 < 256) (v : Inside i j x) :
    (oddSet (i.2 &&& j.2) (wt (meet i j (tr x)))).testBit x.2 = true := by
  rw [oddSet,Bank.correct Bank.oOK,Bank.rawOdd,memo_eq _ _ _ (Nat.lt_of_le_of_lt Nat.and_le_left bi),
    memo_eq 1 _ _ (show _ % 2 < 2^1 from Nat.mod_lt _ (by decide : 0 < 2)),bitsBit]
  refine ⟨bx,beq_iff_eq.mpr ?_⟩
  unfold Inside count3 at v
  omega
theorem bitEq {i x : Item} (bi : i.2 < 256) (bx : x.2 < 256) :
    (eqSet i (tr x)).testBit x.2 = true ↔ amount i x = 3 := by
  rw [eqSet,Bank.correct Bank.eOK,equalCost,memo_eq _ _ _ bi,memo_eq _ _ _ (limit_wt _),bitsBit]
  simp [bx,amount]
theorem foldBit {l : CList} {b n : Nat} {mask : Item → Nat}
    (hb : b.testBit n = true) (ok : ∀ j ∈ l, (mask j).testBit n = true) :
    (l.foldr (fun j m => m &&& mask j) b).testBit n = true := by
  induction l with
  | nil => exact hb
  | cons j js ih =>
    rw [List.foldr_cons,Nat.testBit_and,ok j (by simp),Bool.and_true]
    exact ih (fun k hk => ok k (by simp [hk]))

theorem lowBit {l : CList} {x : Item} (hl : Low l) (b : sizeOK x)
    (low : x.1.2 = true)
    (h : ∀ i ∈ l, amount i x = 3 ∧ ∀ j ∈ l, Inside i j x) :
    (lowSet (tr x) l).testBit x.2 = true := by
  induction l with
  | nil =>
    have big : extra x.1 x.2 ≤ 0 := by
      have q := b.2.2
      simp only [low,ite_true] at q
      simp [extra,low,q]
    have m := available b big (by decide)
    rw [lowSet,show (tr x,true) = x.1 from Prod.ext rfl low.symm]
    exact m
  | cons i is ih =>
    rw [Low] at hl
    have bi := hl.1.1
    have base := ih hl.2.2.2.1 fun j hj =>
      ⟨(h j (by simp [hj])).1,fun k hk => (h j (by simp [hj])).2 k (by simp [hk])⟩
    have cap := (bitEq bi b.1).mpr (h i (by simp)).1
    have ok := (h i (by simp)).2
    clear ih hl h
    rw [lowSet]
    apply foldBit
    · rw [Nat.testBit_and,base,cap,Bool.and_self]
    · exact fun j hj => bitOdd bi b.1 (ok j (by simp [hj]))

theorem lowMem {xs u : CList} (hl : Low (xs.reverse ++ u)) :
    xs.reverse ++ u ∈ grids (xs.map tr) u := by
  induction xs generalizing u with
  | nil => simp [grids]
  | cons x xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hl ⊢
    have tail {a b : CList} (ha : Low (a ++ b)) : Low b := by
      induction a with
      | nil => exact ha
      | cons i is ia =>
        rw [List.cons_append,Low] at ha
        exact ia ha.2.2.2.1
    have g : Low (x::u) := tail hl
    rw [Low] at g
    have m := lowBit g.2.2.2.1 g.1 g.2.1 g.2.2.2.2
    have top : ∀ v, ties v < 2^256 := by
      intro v
      unfold ties
      generalize List.range 7 = ns
      induction ns with
      | nil => exact (show 2^256-1 < (2:ℕ)^256 by decide)
      | cons k ks hk =>
        rw [List.foldr_cons]
        split
        · exact Nat.lt_of_le_of_lt Nat.and_le_left hk
        · exact hk
    rw [List.map_cons,grids]
    refine List.mem_flatMap.mpr ⟨x.2,choicesMem ?_ (Nat.lt_of_le_of_lt Nat.and_le_right (top u)),?_⟩
    · rw [Nat.testBit_and,m,tiesAllowed g.1.1 g.2.2.1,Bool.and_self]
    · rw [show ((tr x,true),x.2) = x from Prod.ext (Prod.ext rfl g.2.1.symm) rfl]
      exact ih hl
end C1584.Geo.Structural
