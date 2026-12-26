module
public import LeapsInBounds.Proofs.RootedGaps.Domain
@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {r m a b : ℕ} {ban odd : Bool}

abbrev All (m : ℕ) (odd ban : Bool) (r : ℕ) := {c : Raw r // c.Legal m odd ban}
def pair (A B : Fin r → Fin r) : Pair r := fun p => if p = 0 then A else B
@[simp] lemma pairA (A B : Fin r → Fin r) : pair A B 0 = A := rfl
@[simp] lemma pairB (A B : Fin r → Fin r) : pair A B 1 = B := rfl
lemma pair_eta (p : Pair r) : pair (p 0) (p 1) = p := by
  funext i; fin_cases i <;> rfl

namespace Raw
variable {c : Raw r}
lemma Legal.union (h : c.Legal m odd ban) : (c.F ∪ c.L).card = 2*m := by
  rw [card_union_of_disjoint (disjoint_left.mpr fun {x} => h.sep x),h.cf,h.cl]; omega
lemma Legal.diff (h : c.Legal m odd ban) : (c.F ∪ c.L) \ c.F = c.L := by
  ext x
  rw [mem_sdiff,mem_union]
  exact ⟨fun ⟨e,n⟩ => e.resolve_left n, fun l => ⟨.inr l,fun f => h.sep x f l⟩⟩
end Raw

abbrev OddData (m : ℕ) (ban : Bool) (r : ℕ) :=
  Σ L : Pick (univ : Levels r) m, Σ A : On L.valᶜ, Σ F : Marks A m ban, On F.valᶜ

def oddPack (hm : 0 < m) (d : OddData m ban r) : All m true ban r := by
  obtain ⟨L,A,F,B⟩ := d
  have sep (x) (hx : x ∈ F.val) : x ∉ L.val := mem_compl.mp (F.property.1 hx)
  refine ⟨⟨F.val,L.val,pair A.val B.val⟩,hm,F.property.2.1,Pick.size L,sep,?_,?_,?_⟩
  · intro p; fin_cases p
    · exact A.property.1
    · exact B.property.1
  · intro p x; fin_cases p
    · change A.val x = x ↔ (x ∈ F.val ∧ (0 : Side) = 1) ∨ (x ∈ L.val ∧ (0 : Side) = 0)
      simp [A.property.2]
    · change B.val x = x ↔ (x ∈ F.val ∧ (1 : Side) = 1) ∨ (x ∈ L.val ∧ (1 : Side) = 0)
      simp [B.property.2]
  · intro hb x hx he ht
    change A.val x ≠ x at hx
    have hd := (On.active A).2 hx
    have f := he.resolve_right (mem_compl.mp hd)
    exact F.property.2.2 hb x f (ht.resolve_right (mem_compl.mp (On.partner A hd)))

def oddUnpack (c : All m true ban r) : OddData m ban r := by
  let h := c.property
  let L : Pick (univ : Levels r) m := ⟨c.val.L,mem_powersetCard.mpr ⟨subset_univ _,h.cl⟩⟩
  let A : On c.val.Lᶜ := ⟨c.val.P 0,h.mat 0,fun x => by simp [h.fixed]⟩
  have sub : c.val.F ⊆ c.val.Lᶜ := fun x hx => mem_compl.mpr (h.sep x hx)
  let F : Marks A m ban := ⟨c.val.F,sub,h.cf,fun hb x hx hy =>
    h.test hb x ((On.active A).1 (sub hx)) (.inl hx) (.inl hy)⟩
  exact ⟨L,A,F,c.val.P 1,h.mat 1,fun x => by
    change c.val.P 1 x = x ↔ x ∉ c.val.Fᶜ
    simp [h.fixed]⟩

def oddEquiv (hm : 0 < m) : OddData m ban r ≃ All m true ban r where
  toFun := oddPack hm
  invFun := oddUnpack
  left_inv := by rintro ⟨L,A,F,B⟩; rfl
  right_inv c := Subtype.ext (Raw.ext rfl rfl (pair_eta c.val.P))

abbrev EvenData (m : ℕ) (ban : Bool) (r : ℕ) :=
  Σ A : On (univ : Levels r), Σ E : Marks A (2*m) ban, On E.valᶜ
abbrev Colored (m : ℕ) (ban : Bool) (r : ℕ) :=
  Σ d : EvenData m ban r, Pick d.2.1.val m

def paint (hm : 0 < m) (d : Colored m ban r) : All m false ban r := by
  obtain ⟨⟨A,E,B⟩,F⟩ := d
  have eq : F.val ∪ (E.val \ F.val) = E.val := union_sdiff_of_subset (Pick.sub F)
  have edge (x) : (x ∈ F.val ∨ x ∈ E.val \ F.val) ↔ x ∈ E.val := by rw [← mem_union,eq]
  refine ⟨⟨F.val,E.val \ F.val,pair A.val B.val⟩,hm,Pick.size F,?_,?_,?_,?_,?_⟩
  · rw [card_sdiff_of_subset (Pick.sub F),E.property.2.1,Pick.size]; omega
  · exact fun x hx h => (mem_sdiff.mp h).2 hx
  · intro p; fin_cases p
    · exact A.property.1
    · exact B.property.1
  · intro p x; fin_cases p
    · change A.val x = x ↔ (x ∈ F.val ∧ (0 : Side) = 1) ∨ (x ∈ E.val \ F.val ∧ (0 : Side) = 1)
      simp [A.property.2]
    · change B.val x = x ↔ (x ∈ F.val ∧ (1 : Side) = 1) ∨ (x ∈ E.val \ F.val ∧ (1 : Side) = 1)
      simp only [B.property.2,mem_compl,not_not,and_true,edge]
  · exact fun hb x _ he ht => E.property.2.2 hb x ((edge x).1 he) ((edge _).1 ht)

def bare (c : All m false ban r) : EvenData m ban r := by
  let h := c.property
  let A : On (univ : Levels r) := ⟨c.val.P 0,h.mat 0,fun x => by simp [h.fixed]⟩
  let E : Marks A (2*m) ban := ⟨c.val.F ∪ c.val.L,subset_univ _,h.union,
    fun hb x hx hy => h.test hb x ((On.active A).1 (mem_univ _)) (mem_union.mp hx) (mem_union.mp hy)⟩
  exact ⟨A,E,c.val.P 1,h.mat 1,fun x => by
    change c.val.P 1 x = x ↔ x ∉ (c.val.F ∪ c.val.L)ᶜ
    simp [h.fixed]; tauto⟩

def unpaint (c : All m false ban r) : Colored m ban r :=
  ⟨bare c,⟨c.val.F,mem_powersetCard.mpr ⟨subset_union_left,c.property.cf⟩⟩⟩

lemma bare_ext (x y : EvenData m ban r)
    (h₁ : x.1.val = y.1.val) (h₂ : x.2.1.val = y.2.1.val) (h₃ : x.2.2.val = y.2.2.val) :
    x = y := by
  obtain ⟨⟨A,ha⟩,⟨E,he⟩,⟨B,hb⟩⟩ := x
  obtain ⟨⟨U,hu⟩,⟨V,hv⟩,⟨W,hw⟩⟩ := y
  change A = U at h₁; change E = V at h₂; change B = W at h₃
  subst U; subst V; subst W; rfl

lemma colored_ext (x y : Colored m ban r) (h : x.1 = y.1) (e : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨d,F⟩ := x
  obtain ⟨d',F'⟩ := y
  change d = d' at h
  subst d'
  exact congrArg (Sigma.mk d) (Subtype.ext e)

def evenEquiv (hm : 0 < m) : Colored m ban r ≃ All m false ban r where
  toFun := paint hm
  invFun := unpaint
  left_inv := by
    rintro ⟨⟨A,E,B⟩,F⟩
    exact colored_ext _ _ (bare_ext _ _ rfl (union_sdiff_of_subset (Pick.sub F)) rfl) rfl
  right_inv c := Subtype.ext (Raw.ext rfl c.property.diff (pair_eta c.val.P))

local instance sigmaFin {α : Type} [Finite α] {β : α → Type} [h : ∀ a, Finite (β a)] :
    Finite (Σ a, β a) := finSigma h

theorem odd_count (hm : 0 < m) (ha : r-m = 2*a) :
    Nat.card (All m true ban r) =
    r.choose m * (catalan a * ((if ban then a.choose m * 2^m else (r-m).choose m) * catalan a)) := by
  rw [← Nat.card_congr (oddEquiv hm)]
  have t : Nat.card (Pick (univ : Levels r) m) = r.choose m := by rw [pick_card,card_fin]
  rw [← t]
  apply sigma_const
  intro L
  have eq : L.valᶜ.card = 2*a := by rw [card_compl,Fintype.card_fin,Pick.size,ha]
  rw [← On.card _ eq]
  apply sigma_const
  intro A
  have h : Nat.card (Marks A m ban) = (if ban then a.choose m * 2^m else (r-m).choose m) := by
    cases ban
    · rw [Marks.unrestricted,card_compl,Fintype.card_fin,Pick.size]; rfl
    · exact Marks.card _ _ eq
  rw [← h,On.card _ eq]
  apply sigma_const
  intro F
  exact On.card _ (by rw [card_compl,Fintype.card_fin,F.property.2.1,ha])

theorem even_count (hm : 0 < m) (ha : r = 2*a) (hb : r-2*m = 2*b) :
    Nat.card (All m false ban r) =
    catalan a * ((if ban then a.choose (2*m) * 2^(2*m) else r.choose (2*m)) * catalan b)
      * (2*m).choose m := by
  rw [← Nat.card_congr (evenEquiv hm)]
  have hd : Nat.card (EvenData m ban r) =
      catalan a * ((if ban then a.choose (2*m) * 2^(2*m) else r.choose (2*m)) * catalan b) := by
    have eq : (univ : Levels r).card = 2*a := (card_fin _).trans ha
    rw [← On.card _ eq]
    apply sigma_const
    intro A
    have h : Nat.card (Marks A (2*m) ban) =
        (if ban then a.choose (2*m) * 2^(2*m) else r.choose (2*m)) := by
      cases ban
      · rw [Marks.unrestricted,card_fin]; rfl
      · exact Marks.card _ _ eq
    rw [← h]
    apply sigma_const
    intro E
    exact On.card _ (by rw [card_compl,Fintype.card_fin,E.property.2.1,hb])
  rw [← hd]
  apply sigma_const
  intro d
  rw [pick_card,d.2.1.property.2.1]

end Gaps
