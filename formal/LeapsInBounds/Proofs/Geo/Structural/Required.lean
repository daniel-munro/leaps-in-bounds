import LeapsInBounds.Proofs.Geo.Structural.Skeleton
import LeapsInBounds.Proofs.Geo.Structural.Check
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem lawBit {i j x : Item} (bi : i.2 < 256) (bj : j.2 < 256) (bx : x.2 < 256)
    (h : triple i j x) (a : parity i j x) (b : parity j i x)
    (p : amount i j = 3) : (law i j (tr x)).testBit x.2 = true := by
  have odd : ((ones ^^^ (eqSet i (tr x) ||| eqSet j (tr x))) |||
      oddSet (i.2 &&& j.2) (wt (meet i j (tr x)))).testBit x.2 = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases e : amount i x = 3 ∨ amount j x = 3
    · right
      apply bitOdd bi bx
      rcases e with e|e
      · exact a p e
      · have eq : amount j i = 3 := by
          rw [amount,Nat.and_comm (tr j),Nat.and_comm j.2]
          exact p
        have u := b eq e
        unfold count3 meet at u
        rw [Nat.and_comm (tr j),Nat.and_comm j.2] at u
        exact u
    · left
      rw [Nat.testBit_xor,validOnes bx,Nat.testBit_or,
        Bool.eq_false_iff.mpr (mt (bitEq bi bx).mp (not_or.mp e).1),
        Bool.eq_false_iff.mpr (mt (bitEq bj bx).mp (not_or.mp e).2)]
      rfl
  simp only [law]
  split
  · rename_i z
    rw [Nat.testBit_and,odd,Bool.true_and,hitMask,Bank.correct Bank.hOK,Bank.rawHit,Scan.hits,
      memo_eq _ _ _ (show i.2 &&& j.2 < 2^8 from Nat.lt_of_le_of_lt Nat.and_le_left bi),bitsBit]
    refine ⟨bx,bne_iff_ne.mpr (h ?_)⟩
    rw [← Nat.and_assoc]
    exact eq_of_beq z
  · exact odd

theorem limitBit {l : CList} {x : Item}
    (h : Across l x) (b : ∀ i ∈ l, i.2 < 256) (nd : l.Nodup) (bx : x.2 < 256) :
    (limits (tr x) l).testBit x.2 = true := by
  induction l with
  | nil => exact validOnes bx
  | cons i is ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    have r := ih (fun j hj => ⟨(h j (by simp [hj])).1,fun k hk =>
        (h j (by simp [hj])).2 k (by simp [hk])⟩) (fun j hj => b j (by simp [hj])) nd
    have bi := b i (by simp)
    obtain ⟨⟨lo,hi⟩,hh⟩ := h i (by simp)
    rw [limits]
    apply foldBit
    · unfold amount at lo hi
      rw [Nat.testBit_and,r,Bool.true_and,load,Bank.correct Bank.lOK,Bank.rawLoad,memo_eq _ _ _ bi,
        memo_eq 3 _ _ (show wt (tr i &&& tr x) < 2^3 by omega),bitsBit]
      exact ⟨bx,decide_eq_true (by omega)⟩
    · intro j hj
      obtain ⟨t,p⟩ := hh j (by simp [hj])
      obtain ⟨u,v,a⟩ := p (by rintro rfl; contradiction)
      exact lawBit bi (b j (by simp [hj])) bx t u v a

structure Live (xs : CList) : Prop where
  good : ∀ i ∈ xs, i.2 < 256
  rows : Scan.rows xs
  sum : (xs.map fun i => wt i.2).sum = 56
  cover : ∀ i ∈ xs, ∀ j ∈ xs, ∀ k ∈ xs, triple i j k
  odd : ∀ i ∈ xs, i.1.2 = true → ∀ j ∈ xs, ∀ k ∈ xs, parity i j k

structure Input (l xs : CList) : Prop where
  live : Live (l ++ xs)
  low : Low l
  nd : (mark::l).Nodup
  bound : ∀ i ∈ mark::l, i.2 < 256
  high : ∀ x ∈ xs, x.1.2 = false ∧ sizeOK x ∧ Across (mark::l) x
  order : ordered l xs
  budget : supply xs = 7-xs.length

theorem joinValid {a b c d : CList} (h : List.Forall₂ allows a c) (g : List.Forall₂ allows b d) :
    List.Forall₂ allows (a ++ b) (c ++ d) := by
  induction h with
  | nil => exact g
  | cons x _ ih => exact .cons x ih

theorem seedValid {l xs : CList} (h : Input l xs) :
    List.Forall₂ allows (l ++ xs) (seed l (xs.map tr).reverse) := by
  have first : List.Forall₂ allows l (l.map fun i => (i.1,2^i.2)) := by
    clear h
    induction l with
    | nil => exact .nil
    | cons i is ih => exact .cons ⟨rfl,by simp⟩ ih
  have second : List.Forall₂ allows xs
      (xs.map fun a => ((tr a,false),privateSet l (xs.map tr).reverse (tr a))) := by
    have point (x : Item) (hx : x ∈ xs) :
        allows x ((tr x,false),privateSet l (xs.map tr).reverse (tr x)) := by
      obtain ⟨high,sz,near⟩ := h.high _ hx
      have e : (tr x,false) = x.1 := Prod.ext rfl high.symm
      refine ⟨e.symm,?_⟩
      have avail := available sz (flexible hx) (by rw [h.budget]; omega)
      rw [h.budget] at avail
      simp only [privateSet,List.length_reverse,List.length_map,e,Nat.testBit_and,avail,
        fits h.live.rows hx sz.1,limitBit near h.bound h.nd sz.1,Bool.and_self]
    generalize e : (xs.map tr).reverse = hs at *
    clear h e first
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (point x (by simp)) (ih fun j hj => point j (by simp [hj]))
  unfold seed
  rw [List.reverse_reverse,List.map_map]
  apply joinValid first
  change List.Forall₂ allows _ ((xs.map (fun a =>
    ((tr a,false),privateSet l (xs.map tr).reverse (tr a)))).modify 0 _)
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    cases second with
    | cons a rest =>
      have asc := (show ascending l x.2 ∧ ordered (x::l) xs from h.order).1
      have small := (h.high x (by simp)).2.1.1
      refine .cons ⟨a.1,?_⟩ rest
      simp only [Nat.testBit_and,a.2,tiesAllowed small asc,Bool.and_self]
end C1584.Geo.Structural
