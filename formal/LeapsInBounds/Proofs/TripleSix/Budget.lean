module
public import LeapsInBounds.Proofs.TripleSix.Force


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

/-- A triple missed by all nine blocks of the star still has to be covered. -/
def Need (i : ℕ) (E : Finset ℕ) : Prop :=
  ∀ t, firstMiss i t = true → ∃ b ∈ E, coversThree b t = true

theorem needed {B x i} (h : IsCovering 13 6 3 B) (A : Star B x (diagram i)) :
    Need i (extra A) := by
  intro t ht
  rw [firstMiss,Bool.and_eq_true,decide_eq_true_eq] at ht
  let u : Fin 12 := ⟨at4 t 0,ht.1.1⟩
  let v : Fin 12 := ⟨at4 t 1,ht.1.2.1⟩
  let w : Fin 12 := ⟨at4 t 2,ht.1.2.2⟩
  obtain ⟨b,hb,hv,hw⟩ := any_three h (A.pt u) (A.pt v) (A.pt w)
  obtain ⟨mem,hu⟩ := mem_filter.mp hb
  have miss : x ∉ b := by
    intro hx
    obtain ⟨r,rfl⟩ := A.rows.all b (mem_filter.mpr ⟨mem,hx⟩)
    have z : centerCovers i r.val t = true := by
      rw [centerCovers,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨(A.entry r u).mpr hu,(A.entry r v).mpr hv⟩,(A.entry r w).mpr hw⟩
    have p := allTo_ok ht.2 r.isLt
    simp [z] at p
  refine ⟨blockID A.toFrame b,mem_image_of_mem _ (mem_filter.mpr ⟨mem,miss⟩),?_⟩
  rw [coversThree,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨(id_bit _ _ u).mpr hu,(id_bit _ _ v).mpr hv⟩,(id_bit _ _ w).mpr hw⟩

section
variable {i g : ℕ} {E : Finset ℕ} {s : Live}

theorem check_budget (ok : Compatible i g E s) (few : E.card ≤ 11) (must : Need i E)
    {t w : ℕ} (z : budget i g s t w = true) : False := by
  rw [budget,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at z
  have facts (j : ℕ) (hj : j < bound t) :
      item w j ∈ E ∧ (t = 0 ∨ coversThree (item w j) t = false) ∧
      (j = 0 ∨ item w (j-1) < item w j) := by
    have a := allTo_ok z.2 hj
    simp only [certified,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      Bool.not_eq_true',decide_eq_true_eq] at a
    have b : item w j < 4096 := lt_of_le_of_lt Nat.and_le_right (by decide)
    exact ⟨(contains_test ok a.1.1.1.1 b a.1.1.1.2).2 a.1.1.2, a.1.2, a.2⟩
  have inc {j k : ℕ} (h : j < k) (hk : k < bound t) : item w j < item w k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have grow : item w k < item w (k+1) := (facts _ hk).2.2.resolve_left (by omega)
      by_cases e : j = k
      · rw [e]; exact grow
      exact lt_trans (ih (by omega) (by omega)) grow
  let T := (range (bound t)).image (item w)
  have incl : T ⊆ E := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (facts j (mem_range.mp hj)).1
  have c : T.card = bound t := by
    unfold T
    rw [card_image_of_injOn,card_range]
    intro j hj k hk e
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim ((inc h (mem_range.mp hk)).ne e)
    · exact h
    · exact False.elim ((inc h (mem_range.mp hj)).ne e.symm)
  by_cases ht : t = 0
  · have p := card_le_card incl
    rw [c,ht] at p
    change 12 ≤ E.card at p
    omega
  have eq : T = E := eq_of_subset_of_card_le incl (by simpa [c,bound,ht] using few)
  obtain ⟨b,hb,hc⟩ := must t (z.1.resolve_left ht)
  rw [← eq] at hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have h := (facts j (mem_range.mp hj)).2.1.resolve_left ht
  simp [h] at hc

theorem replay_sound (ok : Compatible i g E s) (few : E.card ≤ 11)
    (must : Need i E) (tr : Trace) (z : verify i g tr s = true) : False := by
  induction tr generalizing s with
  | no j =>
    rw [verify,Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨r,_,hr⟩ := ok _ z.1
    simp [z.2] at hr
  | done t w => exact check_budget ok few must (t := t) (w := w) z
  | steps n w tr ih => exact ih (moves_ok ok n w) z
  | fork j r a b ia ib =>
    rw [verify] at z
    rw [Bool.and_eq_true] at z
    rcases split_ok ok j r with e|e
    · exact ia e z.1
    · exact ib e z.2

end
