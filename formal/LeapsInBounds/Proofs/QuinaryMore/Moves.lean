module
public import LeapsInBounds.Proofs.QuinaryMore.Labels
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open LeapsInBounds.Proofs.QuinarySeven

/-! Change the order of the seven rows. Allow a separate alphabet
permutation at each older column. The order of columns is fixed. -/
def d (k p i : ℕ) : ℕ := (p / k^i) % k
def legal (k p : ℕ) : Bool :=
  allBelow (fun i => allBelow (fun j => d k p i != d k p j) i) k

def numbered {k : ℕ} [NeZero k] (p : ℕ) (i : Fin k) : Fin k :=
  ⟨d k p i.val, Nat.mod_lt _ (NeZero.pos k)⟩

theorem legal_inj {k p : ℕ} [NeZero k] (h : legal k p = true) :
    Function.Injective (numbered (k := k) p) := by
  have aux (i j : Fin k) (lt : j < i) : numbered p i ≠ numbered p j := by
    have ne := allBelow_ok (allBelow_ok h i.val i.isLt) j.val lt
    exact fun e => (bne_iff_ne.mp ne) (congrArg Fin.val e)
  intro i j e
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim (aux j i a e.symm)
  · exact a
  · exact False.elim (aux i j a e)

noncomputable def action {k p : ℕ} [NeZero k] (h : legal k p = true) :
    Equiv.Perm (Fin k) := Equiv.ofBijective (numbered p)
      ⟨legal_inj h,Finite.injective_iff_surjective.mp (legal_inj h)⟩

def sends (r s a b : ℕ) :=
  legal 5 s && allBelow (fun i => d 5 s (digit a (d 7 r i)) == digit b i) 7

theorem transport {r s a b : ℕ} (ok : legal 7 r = true) (h : sends r s a b = true)
    (f : Place → Alpha) (rep : Represents f a) : Represents (f ∘ action ok) b := by
  obtain ⟨g,hg⟩ := rep
  rw [sends,Bool.and_eq_true] at h
  refine ⟨g.trans (action h.1),?_⟩
  intro i
  change d 5 s (g (f (numbered r i))).val = digit b i.val
  rw [hg]
  exact beq_iff_eq.mp (allBelow_ok h.2 i.val i.isLt)

structure Move where
  rows : ℕ
  first : ℕ
  second : ℕ
  last : ℕ
  dest : ℕ

def route (u v : ℕ) (targets : List ℕ) : List ℕ → List Move → Bool
  | [],_ => true
  | _::_,[] => false
  | x::A,m::M =>
      legal 7 m.rows && sends m.rows m.first u u && sends m.rows m.second v v &&
      sends m.rows m.last x m.dest && targets.contains m.dest && route u v targets A M

def Pass (r : Equiv.Perm Place) (u v : ℕ) :=
  ∀ f : Place → Alpha, Represents f u → Represents (f ∘ r) v
def Path (u v : ℕ) (A : List ℕ) : Prop :=
  ∀ x ∈ words, ∃ y ∈ A, ∃ r : Equiv.Perm Place, Pass r u u ∧ Pass r v v ∧ Pass r x y

theorem route_sound {u v : ℕ} {A : List ℕ} {M : List Move}
    (good : route u v A words M = true) : Path u v A := by
  intro x
  generalize words = W at *
  induction W generalizing M with
  | nil => simp
  | cons y W ih =>
    cases M with
    | nil => simp [route] at good
    | cons m M =>
      simp only [route,Bool.and_eq_true] at good
      obtain ⟨⟨⟨⟨⟨hr,hu⟩,hv⟩,ht⟩,ha⟩,hl⟩ := good
      intro h
      rcases List.mem_cons.mp h with rfl|hm
      · exact ⟨_,List.contains_iff_mem.mp ha,action hr,transport hr hu,
          transport hr hv,transport hr ht⟩
      · exact ih hl hm

end LeapsInBounds.Proofs.QuinaryMore
