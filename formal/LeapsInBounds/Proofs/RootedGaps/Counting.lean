module
public import LeapsInBounds.Proofs.RootedGaps.Catalan

@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {k r m j : ℕ} {odd ban : Bool}

/-- Coefficients of the kth power by the Cauchy product. -/
def Dpow : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | k+1, j => ∑ i : Fin (j+1), catalan i.val ^ 2 * Dpow k (j-i.val)

@[simp] theorem Dpow_const (k) : Dpow k 0 = 1 := by
  induction k with
  | zero => simp [Dpow]
  | succ k ih => simp [Dpow,ih]

abbrev Letter := Σ i : ℕ, Fill (2*i)
abbrev Series (k j : ℕ) := {a : Fin k → Letter // ∑ i, (a i).1 = j}
abbrev Split (k j : ℕ) := Σ i : Fin (j+1), Fill (2*i.val) × Series k (j-i.val)

def prepend (a : Split k j) : Series (k+1) j := by
  refine ⟨Fin.cons (α:=fun _ => Letter) ⟨a.1.val,a.2.1⟩ a.2.2.val,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,a.2.2.property]
  omega

theorem prepend_bij : Function.Bijective (@prepend k j) := by
  constructor
  · rintro ⟨i,b,t⟩ ⟨i',b',t'⟩ h
    have e := congrArg Subtype.val h
    change Fin.cons (α:=fun _ => Letter) ⟨i.val,b⟩ t.val =
      Fin.cons (α:=fun _ => Letter) ⟨i'.val,b'⟩ t'.val at e
    have z := congrFun e 0
    simp only [Fin.cons_zero,Sigma.mk.injEq] at z
    have := Fin.ext z.1
    subst i'
    have hb : b = b' := eq_of_heq z.2
    have ht : t = t' := Subtype.ext (funext fun u => by simpa using congrFun e u.succ)
    subst b'; subst t'; rfl
  · rintro ⟨a,h⟩
    rw [Fin.sum_univ_succ] at h
    let i : Fin (j+1) := ⟨(a 0).1,by omega⟩
    have tail : ∑ u : Fin k, (a u.succ).1 = j-i.val := by dsimp [i]; omega
    refine ⟨⟨i,(a 0).2,⟨fun u => a u.succ,tail⟩⟩,Subtype.ext ?_⟩
    exact Fin.cons_self_tail a

theorem finSigma {α : Type} [Finite α] {β : α → Type} (h : ∀ a, Finite (β a)) : Finite (Σ a, β a) := by
  let := Fintype.ofFinite α
  let (a : α) := @Fintype.ofFinite (β a) (h a)
  exact Finite.of_fintype _

instance seriesFinite (k j) : Finite (Series k j) := by
  induction k generalizing j with
  | zero =>
    have : Subsingleton (Series 0 j) := ⟨fun _ _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    infer_instance
  | succ k ih =>
    have : ∀ i : Fin (j+1), Finite (Fill (2*i.val) × Series k (j-i.val)) := fun i => by
      have := ih (j-i.val)
      infer_instance
    have : Finite (Split k j) := finSigma this
    exact Finite.of_surjective _ (prepend_bij (k:=k) (j:=j)).2

theorem series_card (k j) : Nat.card (Series k j) = Dpow k j := by
  induction k generalizing j with
  | zero =>
    rw [Dpow]
    split
    · rename_i h; subst j
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun _ _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩,⟨⟨fun i => Fin.elim0 i,by simp⟩⟩⟩
    · rename_i h
      exact Nat.card_eq_zero.mpr (.inl ⟨fun a => h (by simpa using a.property.symm)⟩)
  | succ k ih =>
    rw [← Nat.card_congr (Equiv.ofBijective prepend (prepend_bij (k:=k) (j:=j))),
      Nat.card_sigma,Dpow]
    apply sum_congr rfl
    intro i _
    rw [Nat.card_prod,fill_card,ih]

def flatten (a : Series k j) : GapsOf k (k+2*j) := by
  refine ⟨⟨fun i => 2*(a.val i).1, ?_⟩,fun i => (a.val i).2⟩
  rw [← mul_sum,a.property]

theorem flatten_bij : Function.Bijective (@flatten k j) := by
  constructor
  · intro a b h
    have e := congrArg (fun d : GapsOf k (k+2*j) => fun i => (⟨d.1.val i,d.2 i⟩ : Σ n, Fill n)) h
    apply Subtype.ext
    funext i
    have aux (x y : Letter) (eq : (⟨2*x.1,x.2⟩ : Σ n, Fill n) = ⟨2*y.1,y.2⟩) : x = y := by
      obtain ⟨u,p⟩ := x
      obtain ⟨v,q⟩ := y
      simp only [Sigma.mk.injEq] at eq
      exact Sigma.ext (by dsimp; omega) eq.2
    exact aux _ _ (congrFun e i)
  · rintro ⟨⟨g,hg⟩,b⟩
    let d := fun i => (openings ((fillEquiv (b i)) 0).val).card
    have eq : g = fun i => 2*d i := funext fun i => (twice ((fillEquiv (b i)) 0)).symm
    -- Generalize the half lengths before substituting, to avoid dependent casts.
    suffices ∀ (u : Fin k → ℕ), g = (fun i => 2*u i) →
        ∃ a : Series k j, flatten a = ⟨⟨g,hg⟩,b⟩ from this d eq
    intro u hu
    clear eq d
    subst g
    have hd : ∑ i, u i = j := by rw [← mul_sum] at hg; omega
    exact ⟨⟨fun i => ⟨u i,b i⟩,hd⟩,rfl⟩

theorem gaps_card (k j : ℕ) : Nat.card (GapsOf k (k+2*j)) = Dpow k j :=
  (Nat.card_congr (Equiv.ofBijective flatten flatten_bij)).symm.trans (series_card k j)

theorem gaps_even (a : GapsOf k r) : ∃ j, r = k + 2*j := by
  refine ⟨∑ i, (openings ((fillEquiv (a.2 i)) 0).val).card,?_⟩
  rw [mul_sum]
  simp_rw [twice]
  exact a.1.property.symm

theorem stratum_card (m : ℕ) (odd ban : Bool) (k j : ℕ) :
    Nat.card (Stratum m odd ban k (k+2*j)) = Nat.card (Core m odd ban k) * Dpow k j := by
  rw [← Nat.card_congr rootedGapEquiv,Nat.card_prod,gaps_card]

theorem stratum_zero (h : ¬∃ j, r = k+2*j) :
    Nat.card (Stratum m odd ban k r) = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun c => h (gaps_even (deleteGaps c).2)⟩)

theorem count_fibers {α β : Type} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ y, Nat.card {x // f x = y} := by
  rw [← Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv f)]

theorem rooted_sum (m : ℕ) (odd ban : Bool) (r : ℕ) :
    Nat.card (Rooted m odd ban r) =
    ∑ k ∈ range (r+1), Nat.card (Stratum m odd ban k r) := by
  let f : Rooted m odd ban r → Fin (r+1) := fun c => ⟨c.val.keep.card, by
    have h := card_le_univ c.val.keep; rw [Fintype.card_fin] at h; omega⟩
  rw [count_fibers f, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  exact Nat.card_congr {
    toFun := fun c => ⟨c.val.val,c.val.property,congrArg Fin.val c.property⟩
    invFun := fun c => ⟨⟨c.val,c.property.1⟩,Fin.ext c.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem core_step (m : ℕ) (odd ban : Bool) (r : ℕ) :
    Nat.card (Core m odd ban r) = Nat.card (Rooted m odd ban r) -
      ∑ k ∈ range r, Nat.card (Stratum m odd ban k r) := by
  have h := stratum_card m odd ban r 0
  simp only [Dpow_const,mul_zero,add_zero,mul_one] at h
  rw [rooted_sum,sum_range_succ,h,Nat.add_sub_cancel_left]

end Gaps
