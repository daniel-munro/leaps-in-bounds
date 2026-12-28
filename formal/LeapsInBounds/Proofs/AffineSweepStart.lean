module

public import LeapsInBounds.Statements.LineArrangement
import all LeapsInBounds.Proofs.AffineLineSweep
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Putting the dummy crossings first

Translate horizontally so that the sweep starts at zero. One bit now
suffices to recognize all parallel pairs. Manas Agarwal with OpenAI Codex.
-/

noncomputable section
namespace LeapsInBounds.Proofs.SweepSlots
open Finset LeapsInBounds.LineArrangement LeapsInBounds.Proofs.AffineLineSweep

set_option maxHeartbeats 1200000

variable {n : ℕ}

def ready (g : Graphs n) : Prop := ∀ p, g.finite p → 0 < g.root p

def shift (g : Graphs n) (c : ℝ) : Graphs n where
  m := g.m
  b i := g.b i - g.m i * c
  sorted i j hij := by
    rcases g.sorted i j hij with h | ⟨h,k⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,by rw [h]; exact sub_lt_sub_right k _⟩

theorem same_after_shift (g : Graphs n) (c : ℝ) :
    (shift g c).patterns = g.patterns := by
  have h (i) (x : ℝ) : (shift g c).y i x = g.y i (x-c) := by
    simp only [shift,Graphs.y]
    ring
  ext v
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(x-c,y), by simp [h]⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(x+c,y), by simp [h]⟩

theorem positive_model (A : Arrangement n) : ∃ g, HasModel A g ∧ ready g := by
  obtain ⟨g,σ,e,he,hA⟩ := model A
  obtain ⟨d,hd⟩ := (Set.finite_range g.root).bddBelow
  let c := 1-d
  refine ⟨shift g c,⟨σ,e,he,by rw [same_after_shift]; exact hA⟩,?_⟩
  intro p fp
  have hx : -c < g.root p := by
    have : d ≤ g.root p := hd (Set.mem_range_self p)
    dsimp [c]
    linarith
  have hy := (g.cross_left p (-c) fp).mpr hx
  apply ((shift g c).cross_left p 0 fp).mp
  simp only [shift,Graphs.y] at hy ⊢
  linarith only [hy]

def dummy (g : Graphs n) : Bool := by
  classical
  exact decide (∃ p, ¬ g.finite p)

theorem is_dummy (g : Graphs n) (hg : ready g) (p : Pair n) :
    ¬ g.finite p ↔ dummy g = true ∧ rank g.root p = 0 := by
  classical
  have hz (q : Pair n) (hq : ¬ g.finite q) : g.root q = 0 := by
    have eq := not_ne_iff.mp hq
    simp [Graphs.root,eq]
  constructor
  · intro hp
    refine ⟨by simpa [dummy] using (show ∃ q, ¬ g.finite q from ⟨p,hp⟩),?_⟩
    rw [rank,card_eq_zero]
    exact filter_eq_empty_iff.mpr fun q _ h => by
      rw [hz p hp] at h
      by_cases hh : g.finite q
      · exact (hg q hh).not_gt h
      · rw [hz q hh] at h
        exact lt_irrefl _ h
  · rintro ⟨hd,he⟩ hp
    obtain ⟨q,hq⟩ : ∃ q, ¬ g.finite q := by simpa [dummy] using hd
    have hr := (rank_lt g.root q p).mpr (by rw [hz q hq];exact hg p hp)
    rw [he] at hr
    exact Nat.not_lt_zero _ hr

end LeapsInBounds.Proofs.SweepSlots
