import LeapsInBounds.Proofs.TripleNormal

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxRecDepth 100000

variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

def bits (A : Block) : ℕ := A.fold (· ||| ·) 0 (fun p => 2^p.val)
theorem bit_mem (A : Block) (p : Point) : (bits A).testBit p.val = true ↔ p ∈ A := by
  induction A using Finset.induction_on with
  | empty => simp [bits]
  | @insert q A h ih =>
    rw [bits,fold_insert h,Nat.testBit_or,Nat.testBit_two_pow]
    rw [Bool.or_eq_true,decide_eq_true_eq,mem_insert]
    change q.val = p.val ∨ (bits A).testBit p.val = true ↔ _
    rw [ih,Fin.val_inj,eq_comm]

structure Item where
  i : Point
  j : Point
  k : Point
  cost : ℕ

abbrev Price := List Item

def Item.ok (p : Item) := p.i < p.j ∧ p.j < p.k
instance (p : Item) : Decidable p.ok := by unfold Item.ok; infer_instance

def Item.get (p : Item) (mask : ℕ) :=
  if mask.testBit p.i.val && mask.testBit p.j.val && mask.testBit p.k.val
    then p.cost else 0

def totalCost : Price → ℕ
  | [] => 0
  | p :: ps => p.cost + totalCost ps

def value (mask : ℕ) : Price → ℕ
  | [] => 0
  | p :: ps => p.get mask + value mask ps

theorem price_floor (h : Cover B) (f : Label) (l : Price) (ok : ∀ p ∈ l, p.ok) :
    totalCost l ≤ ∑ U ∈ B, value (bits (paint f.symm U)) l := by
  induction l with
  | nil => simp [totalCost]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ok p (List.mem_cons_self)
    have c := lt_trans a b
    obtain ⟨U,u,r⟩ := h.2 {f p.i, f p.j, f p.k} (by
      rw [card_insert_of_notMem (by simp [ne_of_lt a,ne_of_lt c]),
        card_pair_eq_two_iff.mpr (f.injective.ne (ne_of_lt b))])
    have cost : p.get (bits (paint f.symm U)) = p.cost := by
      have t : f p.i ∈ U := r (by simp)
      have v : f p.j ∈ U := r (by simp)
      have w : f p.k ∈ U := r (by simp)
      rw [Item.get,ite_eq_left]
      simp only [Bool.and_eq_true,bit_mem,paint_mem,Equiv.symm_symm,t,v,w,and_self]
    simp only [totalCost,value,sum_add_distrib]
    refine Nat.add_le_add ?_ (ih (fun p hp => ok p (List.mem_cons_of_mem _ hp)))
    exact cost.ge.trans (single_le_sum (f := fun A => p.get (bits (paint f.symm A)))
      (fun _ _ => Nat.zero_le _) u)

def restPoints : Block := (other 0).erase 1
def baskets : Family := restPoints.powersetCard 5

def Check (l : Price) (n : ℕ) : Prop :=
  (∀ p ∈ l, p.ok) ∧ n * 13 < totalCost l ∧
  (∀ U ∈ fullSet, value (bits U) l = 0) ∧
  ∀ U ∈ baskets, value (bits U) l ≤ n
instance (l : Price) (n : ℕ) : Decidable (Check l n) := by unfold Check; infer_instance

end LeapsInBounds.Proofs.TripleLinks
