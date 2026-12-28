module

public import LeapsInBounds.Statements.LineArrangement
import all LeapsInBounds.Proofs.AffineLineSweep
import all LeapsInBounds.Proofs.AffineSweepSlots
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Recovery of a line arrangement from the compressed sweep

Manas Agarwal with OpenAI Codex, using the model of Deldor14.
-/

noncomputable section
namespace LeapsInBounds.Proofs.SweepSlots
open Finset LeapsInBounds.LineArrangement LeapsInBounds.Proofs.AffineLineSweep

set_option maxHeartbeats 1200000

variable {n m : ℕ} {k : ℕ} {g h : Graphs n}

/-- The sweep has already gone through exactly the same pairs. -/
def earlier (g h : Graphs n) (k : ℕ) : Prop :=
  ∀ j < k, ∀ a, slice g j a = slice h j a

theorem rev (h0 : earlier g h k) : earlier h g k :=
  fun j hj a => (h0 j hj a).symm

theorem prior (h0 : earlier g h k) (p : Pair n) (hp : g.finite p)
    (hlt : rank g.root p < k) :
    h.finite p ∧ rank h.root p = rank g.root p := by
  have hs : p ∈ slice g (rank g.root p) p.val.1 := mem_slice.mpr ⟨hp,rfl,rfl⟩
  rw [h0 _ hlt] at hs
  exact ⟨(mem_slice.mp hs).1,(mem_slice.mp hs).2.2⟩

/-- A pair crossing in one sweep at this rank but absent in the other
must still be in its initial order in that other sweep. -/
theorem strict (h0 : earlier g h k) {a : Fin n} {p q : Pair n}
    (hp : p ∈ slice g k a) (hq : q ∈ slice h k a) (hq' : q ∉ slice g k a) :
    g.y p.val.2 (g.root p) < g.y q.val.2 (g.root p) := by
  obtain ⟨fp,ap,rp⟩ := mem_slice.mp hp
  obtain ⟨_,aq,rq⟩ := mem_slice.mp hq
  have hw : g.y p.val.2 (g.root p) ≤ g.y p.val.1 (g.root p) :=
    le_of_not_gt (fun hh => lt_irrefl _ ((g.cross_left p _ fp).mp hh))
  rw [ap,← aq] at hw
  refine lt_of_le_of_lt hw ?_
  by_cases f : g.finite q
  · apply (g.cross_left q _ f).mpr
    apply (rank_lt _ _ _).mp
    rw [rp]
    rcases lt_trichotomy k (rank g.root q) with yes | tie | pre
    · exact yes
    · exact (hq' (mem_slice.mpr ⟨f,aq,tie.symm⟩)).elim
    · have e := (prior h0 q f pre).2
      rw [← e,rq] at pre
      exact (lt_irrefl _ pre).elim
  · exact g.parallel_lt q _ f

/-- A strict inversion at a root must have happened at an earlier rank. -/
theorem cannot (h0 : earlier g h k) {p q : Pair n}
    (rp : rank g.root p = k) (rq : rank h.root q = k)
    {i j : Fin n} (ij : i < j)
    (hg : g.y i (g.root p) < g.y j (g.root p))
    (hh : h.y j (h.root q) < h.y i (h.root q)) : False := by
  let z : Pair n := ⟨(i,j),ij⟩
  by_cases f : h.finite z
  · have hr : rank h.root z < k := by
      rw [← rq]
      exact (rank_lt _ _ _).mpr ((h.cross_right z _ f).mp hh)
    obtain ⟨fz,hz⟩ := prior (rev h0) z f hr
    have hr' : rank g.root z < rank g.root p := by rw [hz,rp]; exact hr
    exact hg.not_gt ((g.cross_right z _ fz).mpr ((rank_lt _ _ _).mp hr'))
  · exact hh.not_gt (h.parallel_lt z _ f)

/-- An exchange of missing pairs would reverse the strict order of
their second lines. Hence the sizes determine the entire slices. -/
theorem determined (e : Fin m ≃ Pair n) (hc : code e g = code e h) :
    ∀ k, ∀ a, slice g k a = slice h k a := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h0 : earlier g h k := ih
    intro a
    have cg := size_le e hc k a
    have ch := size_le e hc.symm k a
    by_contra ne
    have ha : ¬ slice g k a ⊆ slice h k a :=
      fun s => ne (eq_of_subset_of_card_le s ch)
    have hb : ¬ slice h k a ⊆ slice g k a :=
      fun s => ne (eq_of_subset_of_card_le s cg).symm
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp ha
    obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hb
    have u := strict h0 hp hq hq'
    have v := strict (rev h0) hq hp hp'
    have rp := (mem_slice.mp hp).2.2
    have rq := (mem_slice.mp hq).2.2
    rcases lt_trichotomy p.val.2 q.val.2 with ij | ij | ij
    · exact cannot h0 rp rq ij u v
    · rw [ij] at u
      exact lt_irrefl _ u
    · exact cannot (rev h0) rq rp ij v u

theorem restores (e : Fin m ≃ Pair n) (hc : code e g = code e h) :
    g.code = h.code := by
  classical
  have step {G H : Graphs n} (eq : code e G = code e H) (p : Pair n) (hp : G.finite p) :
      H.finite p ∧ rank H.root p = rank G.root p := by
    have hh : p ∈ slice G (rank G.root p) p.val.1 := mem_slice.mpr ⟨hp,rfl,rfl⟩
    rw [determined e eq] at hh
    exact ⟨(mem_slice.mp hh).1,(mem_slice.mp hh).2.2⟩
  funext p
  unfold Graphs.code
  by_cases f : g.finite p
  · obtain ⟨fh, eq⟩ := step hc p f
    simp [f,fh,eq]
  · have fh : ¬ h.finite p := fun h' => f (step hc.symm p h').1
    simp [f,fh]

/-- One bit and one line label per pair suffice for arbitrary
arrangements, including parallels and simultaneous intersections. -/
public theorem compressed_upper (n : ℕ) {r : ℕ}
    (hr : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = r) :
    UpperBound n ((n*2)^r) := by
  classical
  let e : Fin r ≃ Pair n := (Fintype.equivFinOfCardEq hr).symm
  intro A _
  choose g hg using fun i => model (A i)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => code e (g i)) (by
    simp)
  have he := restores e eq
  exact ⟨i,j,hij,equivalent (hg i) (hg j)
    (Set.Subset.antisymm (same_patterns _ _ he) (same_patterns _ _ he.symm))⟩

public theorem upper_10 : UpperBound 10 (20^45) := compressed_upper 10 (by decide)
public theorem upper_11 : UpperBound 11 (22^55) := compressed_upper 11 (by decide)
public theorem upper_12 : UpperBound 12 (24^66) := compressed_upper 12 (by decide)

end LeapsInBounds.Proofs.SweepSlots
