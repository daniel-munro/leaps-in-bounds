module

public import LeapsInBounds.Statements.LineArrangement
import all LeapsInBounds.Proofs.AffineLineSweep
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A smaller code for affine sweeps

Start with Deldor14's shear and slope ordering. Sort the line pairs by
their roots (parallel pairs have a dummy root). The ranks are recovered
from a single bit per position, including arbitrary simultaneous crossings.
The letter at each position is the smaller line index, with the last
letter reserved for a parallel pair.
Manas Agarwal with OpenAI Codex.
-/

noncomputable section
namespace LeapsInBounds.Proofs.SweepSlots
open Finset LeapsInBounds.LineArrangement LeapsInBounds.Proofs.AffineLineSweep

set_option maxHeartbeats 1200000

variable {n m : ℕ}

def listing (e : Fin m ≃ Pair n) (g : Graphs n) : Fin m ≃ Pair n :=
  (Tuple.sort (g.root ∘ e)).trans e

theorem ordered (e : Fin m ≃ Pair n) (g : Graphs n) :
    Monotone (fun i => g.root (listing e g i)) :=
  Tuple.monotone_sort (g.root ∘ e)

theorem below (e : Fin m ≃ Pair n) (g : Graphs n) (i : Fin m) :
    rank g.root (listing e g i) ≤ i.val := by
  classical
  let s := listing e g
  unfold rank
  have h : (univ.filter fun q => g.root q < g.root (s i)).card ≤ (Iio i).card := by
    refine card_le_card_of_injOn s.symm ?_ (s.symm.injective.injOn)
    intro p hp
    rw [mem_coe, mem_Iio]
    have hh := (mem_filter.mp hp).2
    by_contra! hk
    have ho : g.root (s i) ≤ g.root (s (s.symm p)) := ordered e g hk
    rw [s.apply_symm_apply] at ho
    exact hh.not_ge ho
  simpa [s] using h

theorem before (e : Fin m ≃ Pair n) (g : Graphs n) (i : Fin m) (p : Pair n)
    (hlt : g.root (listing e g i) < g.root p) :
    i.val < rank g.root p := by
  classical
  let s := listing e g
  have h : (Iic i).card ≤ (univ.filter fun q => g.root q < g.root p).card := by
    refine card_le_card_of_injOn s ?_ s.injective.injOn
    intro j hj
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, lt_of_le_of_lt (ordered e g (mem_Iic.mp hj)) hlt⟩
  rw [Nat.lt_iff_add_one_le]
  simpa [rank] using h

def mark (g : Graphs n) (k : ℕ) : Bool := by
  classical
  exact decide (∃ p : Pair n, rank g.root p = k)

theorem marked (g : Graphs n) (k : ℕ) :
    mark g k = true ↔ ∃ p : Pair n, rank g.root p = k := by
  classical
  simp [mark]

theorem recover (e : Fin m ≃ Pair n) (g h : Graphs n)
    (he : ∀ k : Fin m, mark g k.val = mark h k.val) (i : Fin m) :
    rank g.root (listing e g i) ≤ rank h.root (listing e h i) := by
  let k : Fin m := ⟨rank g.root (listing e g i), lt_of_le_of_lt (below e g i) i.isLt⟩
  have hm : mark g k.val = true := (marked _ _).mpr ⟨_,rfl⟩
  rw [he] at hm
  obtain ⟨p,hp⟩ := (marked h k.val).mp hm
  by_contra! hlt
  have hr : rank h.root (listing e h i) < rank h.root p := by
    rw [hp]
    exact hlt
  have hi := before e h i p ((rank_lt _ _ _).mp hr)
  rw [hp] at hi
  exact hi.not_ge (below e g i)

def letter (g : Graphs n) (p : Pair n) : Fin n := by
  classical
  have hi := p.property
  exact if g.finite p then p.val.1 else ⟨n-1, by omega⟩

def code (e : Fin m ≃ Pair n) (g : Graphs n) (i : Fin m) : Fin n × Bool :=
  (letter g (listing e g i), mark g i.val)

theorem transfer {g h : Graphs n} {p q : Pair n}
    (he : letter g p = letter h q) (hp : g.finite p) :
    h.finite q ∧ p.val.1 = q.val.1 := by
  classical
  have hlt := p.property
  unfold letter at he
  rw [ite_eq_left hp] at he
  by_cases hq : h.finite q
  · rw [ite_eq_left hq] at he
    exact ⟨hq, he⟩
  · rw [ite_eq_right hq] at he
    have hh := congrArg Fin.val he
    simp only at hh
    omega

def slice (g : Graphs n) (k : ℕ) (a : Fin n) : Finset (Pair n) := by
  classical
  exact univ.filter fun p => g.finite p ∧ p.val.1 = a ∧ rank g.root p = k

theorem mem_slice {g : Graphs n} {k : ℕ} {a : Fin n} {p : Pair n} :
    p ∈ slice g k a ↔ g.finite p ∧ p.val.1 = a ∧ rank g.root p = k := by
  classical
  simp [slice]

theorem size_le (e : Fin m ≃ Pair n) {g h : Graphs n} (hc : code e g = code e h)
    (k : ℕ) (a : Fin n) : (slice g k a).card ≤ (slice h k a).card := by
  let σ := (listing e g).symm.trans (listing e h)
  refine card_le_card_of_injOn σ ?_ σ.injective.injOn
  intro p hp
  obtain ⟨i,rfl⟩ := (listing e g).surjective p
  obtain ⟨hf,ha,hk⟩ := mem_slice.mp hp
  have marks (j : Fin m) : mark g j.val = mark h j.val :=
    congrArg Prod.snd (congrFun hc j)
  have ht := transfer (g := g) (h := h) (q := listing e h i)
    (congrArg Prod.fst (congrFun hc i)) hf
  have heq : rank g.root (listing e g i) = rank h.root (listing e h i) :=
    le_antisymm (recover e g h marks i) (recover e h g (fun j => (marks j).symm) i)
  have hs : σ (listing e g i) = listing e h i := by simp [σ]
  rw [mem_coe,hs,mem_slice]
  exact ⟨ht.1,ht.2.symm.trans ha,heq.symm.trans hk⟩

end LeapsInBounds.Proofs.SweepSlots
