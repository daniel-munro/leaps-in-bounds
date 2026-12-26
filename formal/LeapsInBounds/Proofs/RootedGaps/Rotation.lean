module
public import LeapsInBounds.Proofs.RootedGaps.RawCount
@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {r m : ℕ} {odd ban : Bool}
def shift (i x : Fin r) : Fin r :=
  ⟨if i ≤ x then x.val-i.val else r-i.val+x.val,by split <;> omega⟩
lemma shift_inj (i : Fin r) : Function.Injective (shift i) := by
  intro x y h
  simp only [shift,Fin.mk.injEq] at h
  split_ifs at h <;> omega
def turn (i : Fin r) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (shift i) ⟨shift_inj i,Finite.surjective_of_injective (shift_inj i)⟩
lemma turn_val (i x : Fin r) :
    (turn i x).val = if i ≤ x then x.val-i.val else r-i.val+x.val := rfl
@[simp] lemma turn_self (i : Fin r) : (turn i i).val = 0 := by simp [turn_val]
lemma turn_comp (i j x : Fin r) : turn j (turn i x) = turn ((turn i).symm j) x := by
  obtain ⟨y,rfl⟩ := (turn i).surjective j
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp only [turn_val,Fin.le_def]
  split_ifs <;> omega

lemma cyclic_four (i a b c d : Fin r) (h : turn i a < turn i b)
    (h' : turn i b < turn i c) (h'' : turn i c < turn i d) :
    (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
    (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
  simp only [Fin.lt_def,turn_val] at h h' h''
  split_ifs at * <;> omega

namespace Raw
variable (c : Raw r) (i : Fin r)
def rot : Raw r := ⟨c.F.image (turn i),c.L.image (turn i),
  fun p x => turn i (c.P p ((turn i).symm x))⟩
@[simp] lemma rotP (p x) : (c.rot i).P p (turn i x) = turn i (c.P p x) := by simp [rot]
@[simp] lemma rotF (x) : turn i x ∈ (c.rot i).F ↔ x ∈ c.F := by simp [rot]
@[simp] lemma rotL (x) : turn i x ∈ (c.rot i).L ↔ x ∈ c.L := by simp [rot]
@[simp] lemma rotEdge (x) : (c.rot i).Edge (turn i x) ↔ c.Edge x := by simp [Edge]

lemma rot_comp (j) : (c.rot i).rot j = c.rot ((turn i).symm j) := by
  apply Raw.ext
  · simp only [rot,image_image,Function.comp_def,turn_comp]
  · simp only [rot,image_image,Function.comp_def,turn_comp]
  · funext p x
    obtain ⟨x,rfl⟩ := (turn j).surjective x
    obtain ⟨x,rfl⟩ := (turn i).surjective x
    rw [rotP,rotP,turn_comp,turn_comp,rotP]

lemma rot_inj : Function.Injective (fun c : Raw r => c.rot i) := by
  intro a b h
  refine Raw.ext (image_injective (turn i).injective (congrArg Raw.F h))
    (image_injective (turn i).injective (congrArg Raw.L h)) ?_
  funext p x
  apply (turn i).injective
  change a.rot i = b.rot i at h
  rw [← rotP,h,rotP]

lemma rot_legal (h : c.Legal m odd ban) : (c.rot i).Legal m odd ban := by
  refine ⟨h.pos,(card_image_of_injective _ (turn i).injective).trans h.cf,
    (card_image_of_injective _ (turn i).injective).trans h.cl,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := (turn i).surjective x
    simpa only [rotF,rotL] using h.sep x
  · intro p
    have inv := (h.mat p).inv
    have nest := (h.mat p).nest
    constructor
    · intro x
      obtain ⟨x,rfl⟩ := (turn i).surjective x
      rw [rotP,rotP,inv]
    · intro x y
      obtain ⟨x,rfl⟩ := (turn i).surjective x
      obtain ⟨y,rfl⟩ := (turn i).surjective y
      rw [rotP,rotP]
      intro h₁ h₂ h₃
      rcases cyclic_four i _ _ _ _ h₁ h₂ h₃ with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩
      · exact nest x y a b d
      · exact nest (c.P p y) x (by rw [inv]; exact a) b d
      · exact nest (c.P p x) (c.P p y) (by rw [inv]; exact a) b (by rw [inv]; exact d)
      · exact nest y (c.P p x) a b (by rw [inv]; exact d)
  · intro p x
    obtain ⟨x,rfl⟩ := (turn i).surjective x
    simp only [rotP,(turn i).injective.eq_iff,h.fixed,rotF,rotL]
  · intro hb x
    obtain ⟨x,rfl⟩ := (turn i).surjective x
    simpa only [rotP,ne_eq,(turn i).injective.eq_iff,rotEdge] using h.test hb x

/-- Cyclic reduction means linear reduction after every possible cut. -/
def Clean := c.Reduced ∧ ∀ i, (c.rot i).Reduced

lemma rot_clean (h : c.Clean) : (c.rot i).Clean := by
  refine ⟨h.2 i,fun j => ?_⟩
  rw [rot_comp]
  exact h.2 _

lemma root_clean (h : c.Root) (hr : c.Reduced) : c.Clean := by
  obtain ⟨z,hz,hzero⟩ := h
  refine ⟨hr,?_⟩
  intro j y hy
  obtain ⟨x,rfl⟩ := (turn j).surjective y
  obtain ⟨X,hX,hx⟩ := hy
  have no : ¬ X (turn j z) := fun he => hX.inner _ he ((c.rotEdge j z).2 (.inl hz))
  apply hr x
  refine ⟨fun u => X (turn j u),⟨?_,?_,?_⟩,hx⟩
  · intro u v w hu hw huv hvw
    have aux : (turn j u ≤ turn j v ∧ turn j v ≤ turn j w) ∨
        (turn j w ≤ turn j z ∧ turn j z ≤ turn j u) := by
      simp only [Fin.le_def,turn_val]
      split_ifs <;> omega
    rcases aux with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact hX.convex hu hw h₁ h₂
    · exact (no (hX.convex hw hu h₁ h₂)).elim
  · exact fun u hu he => hX.inner _ hu ((c.rotEdge j u).2 he)
  · intro p u hu
    simpa only [rotP] using hX.closed p _ hu

lemma rot_root : (c.rot i).Root ↔ i ∈ c.F := by
  constructor
  · rintro ⟨x,hx,hz⟩
    have e : x = turn i i := Fin.ext (hz.trans (turn_self i).symm)
    rw [e,rotF] at hx
    exact hx
  · exact fun hi => ⟨_,(c.rotF i i).2 hi,turn_self _⟩
end Raw

/-- Count labelled incidences, retaining the cut index. No freeness hypothesis. -/
theorem incidence (Q : Raw r → Prop) (sz : ∀ c, Q c → c.F.card = m)
    (stable : ∀ c i, Q c → Q (c.rot i)) :
    Nat.card {c // Q c} * m = r * Nat.card {c // Q c ∧ c.Root} := by
  let A := {c // Q c}
  let B := {c // Q c ∧ c.Root}
  let f (i : Fin r) (c : A) : A := ⟨c.val.rot i,stable _ i c.property⟩
  have inj (i) : Function.Injective (f i) :=
    fun _ _ h => Subtype.ext (Raw.rot_inj i (congrArg Subtype.val h))
  let g : (Σ c : A, ↥c.val.F) → Fin r × B := fun ⟨c,i⟩ =>
    (i.val,⟨(f i.val c).val,(f i.val c).property,(c.val.rot_root i.val).2 i.property⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ h
      have e : i.val = j.val := congrArg Prod.fst h
      have e' : c.val.rot i.val = d.val.rot j.val :=
        congrArg (fun x : Fin r × B => x.2.val) h
      rw [e] at e'
      have : c = d := Subtype.ext (Raw.rot_inj _ e')
      subst d
      rw [show i = j from Subtype.ext e]
    · rintro ⟨i,b⟩
      obtain ⟨c,hc⟩ := Finite.surjective_of_injective (inj i) ⟨b.val,b.property.1⟩
      have e : c.val.rot i = b.val := congrArg Subtype.val hc
      exact ⟨⟨c,⟨i,(c.val.rot_root i).mp (by rw [e]; exact b.property.2)⟩⟩,
        Prod.ext rfl (Subtype.ext e)⟩
  have h := Nat.card_congr (Equiv.ofBijective g hg)
  rw [sigma_const (β := fun c : A => ↥c.val.F) (N:=m) (fun c => (Nat.card_eq_finsetCard _).trans (sz c.val c.property)),
    Nat.card_prod,Nat.card_fin] at h
  exact h

abbrev CleanCodes (m : ℕ) (odd ban : Bool) (r : ℕ) :=
  {c : Raw r // c.Legal m odd ban ∧ c.Clean}

theorem rooting (m : ℕ) (odd ban : Bool) (r : ℕ) :
    Nat.card (All m odd ban r) * m = r * Nat.card (Rooted m odd ban r) :=
  incidence (fun c : Raw r => c.Legal m odd ban) (fun _ h => h.cf) (fun c i => c.rot_legal i)

theorem unrooting (m : ℕ) (odd ban : Bool) (r : ℕ) :
    Nat.card (CleanCodes m odd ban r) * m = r * Nat.card (Core m odd ban r) := by
  have h := incidence (fun c : Raw r => c.Legal m odd ban ∧ c.Clean)
    (m:=m) (fun _ h => h.1.cf) (fun c i h => ⟨c.rot_legal i h.1,c.rot_clean i h.2⟩)
  refine h.trans (congrArg (r * ·) (Nat.card_congr ?_))
  exact {
    toFun := fun c => ⟨c.val,⟨c.property.1.1,c.property.2⟩,c.property.1.2.1⟩
    invFun := fun c => ⟨c.val,⟨c.property.1.1,c.val.root_clean c.property.1.2 c.property.2⟩,c.property.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end Gaps
