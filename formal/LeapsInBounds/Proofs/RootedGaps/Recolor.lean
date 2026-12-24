module
public import LeapsInBounds.Proofs.RootedGaps.Rotation
@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {r m : ℕ} {ban : Bool}

lemma Raw.same_reduced {a b : Raw r} (h : a.P = b.P)
    (e : a.F ∪ a.L = b.F ∪ b.L) (ha : a.Reduced) : b.Reduced := by
  rintro x ⟨X,hX,hx⟩
  apply ha x
  refine ⟨X,⟨hX.convex,?_,?_⟩,hx⟩
  · intro y hy he
    have h' := mem_union.mpr he
    rw [e] at h'
    exact hX.inner y hy (mem_union.mp h')
  · rw [h]; exact hX.closed

lemma Raw.same_clean {a b : Raw r} (h : a.P = b.P)
    (e : a.F ∪ a.L = b.F ∪ b.L) (ha : a.Clean) : b.Clean := by
  refine ⟨Raw.same_reduced h e ha.1,fun i => Raw.same_reduced (a:=a.rot i) ?_ ?_ (ha.2 i)⟩
  · simp only [Raw.rot,h]
  · simp only [Raw.rot,← image_union,e]

def recolor (c : CleanCodes m false ban r) (S : Pick (c.val.F ∪ c.val.L) m) :
    CleanCodes m false ban r := by
  let d := paint c.property.1.pos ⟨bare ⟨c.val,c.property.1⟩,S⟩
  exact ⟨d.val,d.property,Raw.same_clean (a:=c.val) (pair_eta c.val.P).symm
    (union_sdiff_of_subset (Pick.sub S)).symm c.property.2⟩

lemma recolor_P (c : CleanCodes m false ban r) (S : Pick (c.val.F ∪ c.val.L) m) :
    (recolor c S).val.P = c.val.P := pair_eta c.val.P

lemma recolor_F (c : CleanCodes m false ban r) (S : Pick (c.val.F ∪ c.val.L) m) :
    (recolor c S).val.F = S.val := rfl

/-- A certificate-friendly version of orientation counting. Given m bits
that recover the original start set for fixed partners, multiply the input
by all balanced endpoint colourings. This needs no decomposition theorem
for disconnected graphs in the overcount. -/
theorem orientation_bound {X T : Type} [Finite X] [Finite T]
    (code : X → CleanCodes m false ban r) (stamp : X → T) (bits : X → Fin m → Bool)
    (recover : ∀ x y, (code x).val.P = (code y).val.P → bits x = bits y →
      stamp x = stamp y → x = y) :
    Nat.card X * (2*m).choose m ≤ Nat.card (CleanCodes m false ban r) *
      (2^m * Nat.card T) := by
  let E (x : X) := (code x).val.F ∪ (code x).val.L
  let f : (Σ x : X, Pick (E x) m) → CleanCodes m false ban r × (Fin m → Bool) × T :=
    fun ⟨x,S⟩ => (recolor (code x) S,bits x,stamp x)
  have inj : Function.Injective f := by
    rintro ⟨x,S⟩ ⟨y,U⟩ h
    have eq : recolor (code x) S = recolor (code y) U := congrArg Prod.fst h
    have hp := congrArg (fun c => c.val.P) eq
    rw [recolor_P,recolor_P] at hp
    have hxy := recover x y hp (congrArg (fun d => d.2.1) h) (congrArg (fun d => d.2.2) h)
    subst y
    have hs : S = U := Subtype.ext (congrArg (fun c => c.val.F) eq)
    rw [hs]
  have h := Nat.card_le_card_of_injective f inj
  have count (x : X) : Nat.card (Pick (E x) m) = (2*m).choose m := by
    rw [pick_card,(code x).property.1.union]
  rw [sigma_const (β:=fun x : X => Pick (E x) m) count,Nat.card_prod,Nat.card_prod,
    Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at h
  exact h

end Gaps
