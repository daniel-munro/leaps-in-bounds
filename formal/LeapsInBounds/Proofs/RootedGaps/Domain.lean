module
public import LeapsInBounds.Proofs.RootedGaps.Counting
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {r m q n : ℕ} {D : Finset (Fin r)}
abbrev Levels (r : ℕ) := Finset (Fin r)
abbrev Pick (D : Levels r) (q : ℕ) := ↥(D.powersetCard q)
lemma Pick.sub (S : Pick D q) : S.val ⊆ D := (mem_powersetCard.mp S.property).1
lemma Pick.size (S : Pick D q) : S.val.card = q := (mem_powersetCard.mp S.property).2
theorem pick_card (D : Levels r) (q : ℕ) : Nat.card (Pick D q) = D.card.choose q := by
  rw [Nat.card_eq_finsetCard,card_powersetCard]

theorem sigma_const {α : Type} [Finite α] {β : α → Type} [∀ a, Finite (β a)]
    {N : ℕ} (h : ∀ a, Nat.card (β a) = N) : Nat.card (Σ a, β a) = Nat.card α * N := by
  let := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simp only [h,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- An involution supported exactly on D. -/
abbrev On (D : Levels r) :=
  {f : Fin r → Fin r // Matching f ∧ ∀ x, f x = x ↔ x ∉ D}
namespace On
variable (D : Levels r)
def enum : Fin D.card → Fin r := D.orderEmbOfFin rfl
lemma strict : StrictMono (enum D) := (D.orderEmbOfFin rfl).strictMono
lemma mem (i) : enum D i ∈ D := D.orderEmbOfFin_mem rfl i
lemma onto {x} (hx : x ∈ D) : ∃ i, enum D i = x := by
  have : univ.image (enum D) = D := D.image_orderEmbOfFin_univ rfl
  have h : x ∈ univ.image (enum D) := by rw [this]; exact hx
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact ⟨i,hi⟩

def extend (a : PM D.card) : On D := by
  classical
  let f (x : Fin r) := if h : x ∈ D then enum D (a.val (onto D h).choose) else x
  have hit (i) : f (enum D i) = enum D (a.val i) := by
    unfold f
    rw [dite_eq_left (mem D i),(strict D).injective (onto D (mem D i)).choose_spec]
  have miss (x) (h : x ∉ D) : f x = x := by simp [f,h]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x
    by_cases h : x ∈ D
    · obtain ⟨i,rfl⟩ := onto D h
      rw [hit,hit,a.property.1.inv]
    · rw [miss x h,miss x h]
  · intro x y h₁ h₂ h₃
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · obtain ⟨i,rfl⟩ := onto D hx
        obtain ⟨j,rfl⟩ := onto D hy
        rw [hit] at h₁ h₃
        exact a.property.1.nest i j ((strict D).lt_iff_lt.mp h₁)
          ((strict D).lt_iff_lt.mp h₂) ((strict D).lt_iff_lt.mp h₃)
      · rw [miss y hy] at h₃; exact lt_asymm h₂ h₃
    · rw [miss x hx] at h₁; exact lt_asymm h₁ h₂
  · intro x
    refine ⟨?_,miss x⟩
    intro e hx
    obtain ⟨i,rfl⟩ := onto D hx
    rw [hit] at e
    exact a.property.2 _ ((strict D).injective e)

@[simp] lemma ext_hit (a : PM D.card) (i) :
    (extend D a).val (enum D i) = enum D (a.val i) := by
  simp only [extend,dite_eq_left (mem D i),(strict D).injective (onto D (mem D i)).choose_spec]

theorem extend_bij : Function.Bijective (extend D) := by
  constructor
  · intro a b h
    apply Subtype.ext
    funext i
    apply (strict D).injective
    rw [← ext_hit,h,ext_hit]
  · intro f
    have h (i) : ∃ j, enum D j = f.val (enum D i) := by
      apply onto
      by_contra he
      have e := (f.property.2 _).mpr he
      rw [f.property.1.inv] at e
      exact (f.property.2 _).mp e.symm (mem D i)
    let a := fun i => (h i).choose
    have e (i) : f.val (enum D i) = enum D (a i) := (h i).choose_spec.symm
    have ha : Perfect a := by
      refine ⟨Frame.restrictMat (strict D) f.property.1 e,?_⟩
      intro i hi
      exact (f.property.2 _).mp ((e i).trans (congrArg _ hi)) (mem D i)
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    funext x
    by_cases hx : x ∈ D
    · obtain ⟨i,rfl⟩ := onto D hx
      rw [ext_hit,e]
    · exact ((extend D ⟨a,ha⟩).property.2 _).mpr hx |>.trans ((f.property.2 _).mpr hx).symm

theorem card (h : D.card = 2*n) : Nat.card (On D) = catalan n := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (extend_bij D)),h,pm_card]

variable {D} (f : On D)
lemma active {x} : x ∈ D ↔ f.val x ≠ x := by simp [f.property.2]
lemma partner {x} (h : x ∈ D) : f.val x ∈ D := by
  rw [active f,f.property.1.inv]
  exact ((active f).1 h).symm

lemma opening_size (h : D.card = 2*n) : (openings f.val).card = n := by
  obtain ⟨a,rfl⟩ := (extend_bij D).2 f
  have e : openings (extend D a).val = (openings a.val).image (enum D) := by
    ext x
    rw [opens,mem_image]
    constructor
    · intro hx
      have hd := (active (extend D a)).2 hx.ne'
      obtain ⟨i,rfl⟩ := onto D hd
      rw [ext_hit] at hx
      exact ⟨i,opens.mpr ((strict D).lt_iff_lt.mp hx),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rw [ext_hit]
      exact strict D (opens.mp hi)
  rw [e,card_image_of_injective _ (strict D).injective]
  have := twice a
  omega
end On

/-- Choose q active endpoints, optionally separated on A. -/
abbrev Marks (f : On D) (q : ℕ) (ban : Bool) :=
  {S : Levels r // S ⊆ D ∧ S.card = q ∧ (ban = true → ∀ x ∈ S, f.val x ∉ S)}

namespace Marks
variable (f : On D)
def lo (x : Fin r) := min x (f.val x)
lemma lo_mate (x) : lo f (f.val x) = lo f x := by simp [lo,f.property.1.inv x,min_comm]
lemma lo_open {x} (h : x ∈ D) : lo f x ∈ openings f.val := by
  rcases lt_or_gt_of_ne ((On.active f).mp h) with h | h
  · rw [lo,min_eq_right h.le,opens,f.property.1.inv]; exact h
  · rw [lo,min_eq_left h.le,opens]; exact h
lemma lower {x} (h : x ∈ openings f.val) : lo f x = x := min_eq_left (opens.mp h).le
lemma either (x) : lo f x = x ∨ lo f x = f.val x := min_choice _ _

abbrev Data (f : On D) (q : ℕ) := Σ S : Pick (openings f.val) q, ↥(S.val.powerset)
def select (a : Data f q) (x : Fin r) := if x ∈ a.2.val then f.val x else x
lemma selects (a : Data f q) {x} (h : x ∈ a.1.val) : lo f (select f a x) = x := by
  unfold select
  split
  · rw [lo_mate,lower f (Pick.sub _ h)]
  · exact lower f (Pick.sub _ h)
lemma sel_inj (a : Data f q) : Set.InjOn (select f a) ↑a.1.val := by
  intro x hx y hy eq
  exact (selects f a hx).symm.trans ((congrArg (lo f) eq).trans (selects f a hy))

def make (a : Data f q) : Marks f q true := by
  refine ⟨a.1.val.image (select f a),?_,(card_image_iff.mpr (sel_inj f a)).trans (Pick.size _),?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hv := (On.active f).mpr (opens.mp (Pick.sub _ hy)).ne'
    unfold select
    split
    · exact On.partner f hv
    · exact hv
  · intro _ x hx hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,e⟩ := mem_image.mp hm
    have he : z = y := by rw [← selects f a hz,e,lo_mate,selects f a hy]
    subst z
    have hv := (opens.mp (Pick.sub a.1 hy)).ne
    unfold select at e
    split at e
    · rw [f.property.1.inv] at e; exact hv e.symm
    · exact hv e

lemma recover (a : Data f q) : (make f a).val.image (lo f) = a.1.val := by
  change (a.1.val.image _).image _ = _
  rw [image_image]
  exact (image_congr (g:=id) (fun x hx => selects f a hx)).trans image_id

theorem make_bij : Function.Bijective (make (q:=q) f) := by
  constructor
  · rintro ⟨S,U⟩ ⟨T,V⟩ h
    have e := congrArg (fun a : Marks f q true => a.val.image (lo f)) h
    simp only [recover] at e
    have he : S = T := Subtype.ext e
    subst T
    congr 1
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ S.val
    · have e' : select f ⟨S,U⟩ x ∈ (make f ⟨S,V⟩).val := by
        rw [← h]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,ey⟩ := mem_image.mp e'
      have eq : y = x := by
        rw [← selects f ⟨S,V⟩ hy,ey,selects f ⟨S,U⟩ hx]
      subst y
      have hn := (opens.mp (Pick.sub S hx)).ne
      simp only [select] at ey
      split_ifs at ey <;> first | exact (hn ey).elim | exact (hn ey.symm).elim | exact ⟨fun _ => by assumption,fun _ => by assumption⟩ | exact iff_of_false (by assumption) (by assumption)
    · exact iff_of_false (fun hu => hx (mem_powerset.mp U.property hu))
        (fun hv => hx (mem_powerset.mp V.property hv))
  · rintro ⟨T,ht,hq,hb⟩
    have inj : Set.InjOn (lo f) ↑T := by
      intro x hx y hy e
      rcases either f x with ex | ex <;> rcases either f y with ey | ey <;> rw [ex,ey] at e
      · exact e
      · exact (hb rfl y hy (e ▸ hx)).elim
      · exact (hb rfl x hx (e.symm ▸ hy)).elim
      · exact f.property.1.inv.injective e
    let S : Pick (openings f.val) q := ⟨T.image (lo f),mem_powersetCard.mpr
      ⟨image_subset_iff.mpr (fun _ hx => lo_open f (ht hx)),(card_image_iff.mpr inj).trans hq⟩⟩
    let U := S.val \ T
    let a : Data f q := ⟨S,⟨U,mem_powerset.mpr sdiff_subset⟩⟩
    refine ⟨a,Subtype.ext ?_⟩
    apply (eq_of_subset_of_card_le ?_ (show (make f a).val.card ≤ T.card by rw [(make f a).property.2.1,hq])).symm
    intro x hx
    refine mem_image.mpr ⟨lo f x,mem_image_of_mem _ hx,?_⟩
    have hs : lo f x ∈ S.val := mem_image_of_mem _ hx
    change (if lo f x ∈ U then f.val (lo f x) else lo f x) = x
    rcases either f x with e | e
    · simp [U,e,hx]
    · rw [ite_eq_left (mem_sdiff.mpr ⟨hs,by rw [e]; exact hb rfl x hx⟩),e,f.property.1.inv]

theorem card (q : ℕ) (h : D.card = 2*n) :
    Nat.card (Marks f q true) = n.choose q * 2^q := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (make_bij (q:=q) f))]
  refine (sigma_const (N:=2^q) (β:=fun S : Pick (openings f.val) q => ↥(S.val.powerset)) ?_).trans ?_
  · intro S
    rw [Nat.card_eq_finsetCard,card_powerset,Pick.size]
  · rw [pick_card,On.opening_size f h]

theorem unrestricted (q : ℕ) : Nat.card (Marks f q false) = D.card.choose q := by
  rw [← pick_card]
  exact Nat.card_congr {
    toFun := fun S => ⟨S.val,mem_powersetCard.mpr ⟨S.property.1,S.property.2.1⟩⟩
    invFun := fun S => ⟨S.val,Pick.sub S,Pick.size S,by simp⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end Marks
end Gaps
