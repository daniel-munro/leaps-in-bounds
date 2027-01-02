module

public import LeapsInBounds.Proofs.BookRamsey719.Verify

@[expose] public section

/-!
# Checking the relabelling of a candidate graph
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

def pi (p i : ℕ) := (p >>> (5*i)) % 32

def matchOne (n g h p q : ℕ) : Bool :=
  allBelow (fun i =>
    decide (pi p i < n) && (pi q (pi p i) == i) &&
    allBelow (fun j => (rowBits g i).testBit j ==
      (rowBits h (pi p i)).testBit (pi p j)) n) n

structure Relabel where
  id : ℕ
  fwd : ℕ
  inv : ℕ

def reduceTo (n : ℕ) (targets : List ℕ) : List ℕ → List Relabel → Bool
  | [], [] => true
  | g::gs, t::ts =>
    match targets[t.id]? with
    | none => false
    | some h => matchOne n g h t.fwd t.inv && reduceTo n targets gs ts
  | _, _ => false

variable {n g h p q : ℕ} {B : Array2}

theorem transport (z : matchOne n g h p q = true)
    (e : ∀ i < n, ∀ j < n, array g i j = B i j) (a : Admissible n B) :
    Admissible n (array h) := by
  unfold matchOne at z
  have ok := allBelow_of z
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have into (i) (hi : i < n) := (ok i hi).1.1
  have m : Set.MapsTo (pi p) ↑(range n) ↑(range n) :=
    fun x hx => mem_range.mpr (into x (mem_range.mp hx))
  have t : Set.InjOn (pi p) ↑(range n) := by
    intro i hi j hj eq
    exact ((ok i (mem_range.mp hi)).1.2.symm.trans (congrArg (pi q) eq)).trans
      (ok j (mem_range.mp hj)).1.2
  have u := surjOn_of_injOn_of_card_le (pi p) m t le_rfl
  have rename (w : ℕ → ℤ) : (∑ i ∈ range n, w (pi p i)) = ∑ i ∈ range n, w i :=
    sum_bij (fun i _ => pi p i) (fun _ hi => m hi) (fun _ hi _ hj => t hi hj)
      (fun _ hi => by obtain ⟨x,y,w⟩ := u hi; exact ⟨x,y,w⟩) (fun _ _ => rfl)
  have perm (i) (hi : i < n) (j) (hj : j < n) : B i j = array h (pi p i) (pi p j) := by
    have eq := allBelow_of (ok i hi).2 j hj
    rw [← e i hi j hj]
    unfold array
    rw [beq_iff_eq.mp eq]
  have prod (w : ℕ → ℤ) (i) (hi : i < n) :
      productAt n B (fun j => w (pi p j)) i = productAt n (array h) w (pi p i) := by
    unfold productAt
    rw [← rename (fun t => array h (pi p i) t * w t)]
    exact sum_congr rfl fun j hj => by rw [perm i hi j (mem_range.mp hj)]
  have en (w : ℕ → ℤ) : energy n B (fun i => w (pi p i)) = energy n (array h) w := by
    unfold energy
    rw [rename w]
    congr 1
    rw [← rename (fun i => 10*(w i)^2 - 7*w i*productAt n (array h) w i -
      (productAt n (array h) w i)^2)]
    exact sum_congr rfl fun i hi => by rw [prod w i (mem_range.mp hi)]
  intro k X c hc cap
  have v := a k (fun w i => X w (pi p i)) c hc (fun i hi j hj =>
    cap _ (into i hi) _ (into j hj))
  rw [sum_congr rfl (fun i _ => en (X i))] at v
  exact v

theorem via {gs hs : List ℕ} (ts : List Relabel) (proved : Excluded n hs)
    (z : reduceTo n hs gs ts = true) : Excluded n gs := by
  induction gs generalizing ts with
  | nil => simp [Excluded]
  | cons g gs ih =>
    cases ts with
    | nil => simp [reduceTo] at z
    | cons t ts =>
      rw [reduceTo] at z
      split at z
      · contradiction
      rename_i h eh
      rw [Bool.and_eq_true] at z
      intro x hx B e a
      rcases List.mem_cons.mp hx with rfl|v
      · exact proved h (List.mem_of_getElem? eh) (array h) (fun _ _ _ _ => rfl) (transport z.1 e a)
      exact ih ts z.2 x v B e a
end LeapsInBounds.Proofs.BookRamsey719
