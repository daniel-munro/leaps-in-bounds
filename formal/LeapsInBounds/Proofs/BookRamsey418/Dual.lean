module

public import LeapsInBounds.Proofs.BookRamsey418.Exterior
public import LeapsInBounds.Proofs.BookRamsey418.Columns

@[expose] public section

/-!
# Exact certificates excluding a labelled neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


/-- A nonnegative linear combination of the exterior inequalities. -/
inductive Cert where
  | leaf (k : ℕ) (i j : I)
  | add (a b : Cert)

namespace Cert

open Bits

def term (G : Pattern) (z : Option I) (t : I → Bool) : Cert → ℕ
  | .leaf k i j => k*(entry (redRule G z i j) t i j).toNat
  | .add a b => term G z t a + term G z t b

def bound (G : Pattern) (z : Option I) : Cert → ℤ
  | .leaf k i j => k*rhs G z i j
  | .add a b => bound G z a + bound G z b

def column (G : Pattern) (z : Option I) (i j : I) :=
  if redRule G z i j then var 16 i.val &&& var 16 j.val
  else (ones 16 ^^^ var 16 i.val) &&& (ones 16 ^^^ var 16 j.val)

def scores (G : Pattern) (z : Option I) : Cert → List ℕ
  | .leaf k i j => scale (column G z i j) k
  | .add a b => combine (scores G z a) (scores G z b)

def sizes : List I → List ℕ
  | [] => []
  | i::is => combine [var 16 i.val] (sizes is)

theorem read_column {s : ℕ} (hs : s < 2^16) (G : Pattern) (z : Option I) (i j : I) :
    (column G z i j).testBit s =
      entry (redRule G z i j) (fun k => s.testBit k.val) i j := by
  unfold column entry
  split <;> simp [read_var i.isLt hs,read_var j.isLt hs,read_ones, show s < 65536 from hs]

theorem read_scores {s : ℕ} (hs : s < 2^16) (G : Pattern) (z : Option I) (c : Cert) :
    num s (scores G z c) = term G z (fun k => s.testBit k.val) c := by
  induction c with
  | leaf k i j => rw [scores,num_scale,read_column hs,term,Nat.mul_comm]
  | add a b ha hb => rw [scores,num_combine,ha,hb,term]

theorem read_sizes {s : ℕ} (hs : s < 2^16) (l : List I) :
    num s (sizes l) = (l.map fun i => (s.testBit i.val).toNat).sum := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [sizes,num_combine,ih,num,read_var i.isLt hs]

def ok (G : Pattern) (z : Option I) (k : ℕ) (c : Cert) : Bool :=
  decide (k ≤ 2^10) && decide (bound G z c < 26*(k:ℤ)) &&
  decide ((test 16 10 k (scores G z c) ||| test 16 4 9 (sizes ids)) = ones 16)

theorem lower {G : Pattern} {z : Option I} {k : ℕ} {c : Cert}
    (good : ok G z k c = true) (t : I → Bool) (small : total (fun i => (t i).toNat) ≤ 8) :
    k ≤ term G z t c := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨k0,_⟩,w⟩ := good
  obtain ⟨s,hs,v⟩ := assignments 16 (fun i => if h : i < 16 then t ⟨i,h⟩ else false)
  have h : (fun i : I => s.testBit i.val) = t := by
    funext i
    simpa only [read_var i.isLt hs,dite_eq_left i.isLt] using v i.val i.isLt
  have e := congrArg (fun f : ℕ => f.testBit s) w
  rw [read_ones,decide_eq_true hs,Nat.testBit_or, read_test _ hs k0,
    read_test _ hs (by decide), read_scores hs,h] at e
  have u : num s (sizes ids) = total (fun i => (t i).toNat) := by
    rw [read_sizes hs,total]
    congr 2
    exact funext fun i => congrArg Bool.toNat (congrFun h i)
  rw [u] at e
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  omega

variable {o : V} {f : I → V} {G : Pattern} {z : Option I}
    (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o)
    (L : Label A o f G) (zero : ∀ i, z = some i → gap A (f i) = 0)
include h hk cl L zero

theorem upper (c : Cert) : (∑ w ∈ exterior A o,
    (term G z (mask A f w) c : ℤ)) ≤ bound G z c := by
  induction c with
  | leaf k i j =>
    simp only [term,bound,Nat.cast_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (limit h hk cl L zero i j) (by positivity)
  | add a b ha hb =>
    simp only [term,bound,Nat.cast_add,sum_add_distrib]
    exact add_le_add ha hb

theorem exclude {k : ℕ} {c : Cert} (good : ok G z k c = true) : False := by
  have lo := sum_le_sum (s:=exterior A o) fun w hw =>
    (show (k:ℤ) ≤ term G z (mask A f w) c from
      Int.ofNat_le.mpr (lower good _ (mask_size h hk L hw)))
  rw [sum_const,out_card h hk,nsmul_eq_mul] at lo
  have p := lo.trans (upper h hk cl L zero c)
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at good
  exact (not_lt.mpr p) good.1.2

end Cert

def RuledOut (G : Pattern) : Prop :=
  ∀ {A : V → V → ℤ} {o : V} {f : I → V},
    Avoiding 3 17 A → deg A o = 16 → clear A o → Label A o f G → False

theorem rule {G : Pattern} {k : ℕ} {c : Cert} (good : Cert.ok G none k c = true) :
    RuledOut G := by
  intro A o f h hk cl L
  exact Cert.exclude h hk cl L (by simp) good

theorem rule_marked {G : Pattern}
    (cases : ∀ i : I, ∃ k c, Cert.ok G (some i) k c = true) : RuledOut G := by
  intro A o f h hk cl L
  have t := BookRamseyRow4.cost_row 18 h o 7 (by omega)
  rw [hk,at_label h hk L] at t
  change _ ≤ 112 at t
  by_cases e : ∃ i, gap A (f i) = 0
  · obtain ⟨i,u⟩ := e
    obtain ⟨k,c,good⟩ := cases i
    exact Cert.exclude h hk cl L (z:=some i) (by simpa using u) good
  push Not at e
  have b : ∀ i, 10 ≤ BookRamseyRow4.costC 18 (43:ℕ) 16 7
      (common A o (f i)) (16 - deg A (f i)) := by
    intro i
    have ge : 1 ≤ 16 - deg A (f i) := by
      have g := small_gap h (f i)
      specialize e i
      unfold gap at g e; omega
    rw [q_eq h hk L]
    obtain ⟨lo,hi⟩ := q_bound h hk L i
    unfold BookRamseyRow4.costC
    interval_cases q G i <;> norm_num <;> omega
  have v := (sum_le_sum (s:=univ) (fun i _ => b i)).trans t
  norm_num [I] at v

def unpack (x : ℕ) : Pattern := fun i j => x.testBit (16*i.val+j.val)

end LeapsInBounds.Proofs.BookRamsey418
