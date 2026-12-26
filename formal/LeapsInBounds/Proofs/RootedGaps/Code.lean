module
public import LeapsInBounds.Proofs.RootedGaps.Frame
public import Mathlib.Data.Fintype.Powerset

/-! Labelled codes, independently of reduction. All comparisons use original levels.
Side 0 is A. Fixed points are precisely the omissions, never loops. -/
@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {k r m : ℕ} {g : Fin k → ℕ} {odd ban : Bool}
abbrev Side := Fin 2
abbrev Pair (r : ℕ) := Side → Fin r → Fin r

structure Matching (f : Fin r → Fin r) : Prop where
  inv : Function.Involutive f
  nest : ∀ x y, f x < y → y < x → x < f y → False

def Perfect (f : Fin r → Fin r) := Matching f ∧ ∀ x, f x ≠ x
def Filling (b : Pair r) := ∀ p, Perfect (b p)
abbrev Fill (r : ℕ) := {b : Pair r // Filling b}

@[ext] structure Raw (r : ℕ) where
  F : Finset (Fin r)
  L : Finset (Fin r)
  P : Pair r

instance : Finite (Raw r) := Finite.of_injective (fun c => (c.F,c.L,c.P)) (by
  intro a b e
  simp only [Prod.mk.injEq] at e
  exact Raw.ext e.1 e.2.1 e.2.2)

namespace Raw
variable (c : Raw r)
def Edge (x : Fin r) := x ∈ c.F ∨ x ∈ c.L

structure Legal (m : ℕ) (odd ban : Bool) : Prop where
  pos : 0 < m
  cf : c.F.card = m
  cl : c.L.card = m
  sep : ∀ x, x ∈ c.F → x ∉ c.L
  mat : ∀ p, Matching (c.P p)
  fixed : ∀ p x, c.P p x = x ↔
    (x ∈ c.F ∧ p = 1) ∨ (x ∈ c.L ∧ p = if odd then 0 else 1)
  test : ban = true → ∀ x, c.P 0 x ≠ x → c.Edge x → ¬ c.Edge (c.P 0 x)

def Root := ∃ x ∈ c.F, x.val = 0
def Good (m : ℕ) (odd ban : Bool) := c.Legal m odd ban ∧ c.Root

/-- An order-convex subset, internal and stable under both partners. -/
structure Block (X : Fin r → Prop) : Prop where
  convex : ∀ {x y z}, X x → X z → x ≤ y → y ≤ z → X y
  inner : ∀ x, X x → ¬ c.Edge x
  closed : ∀ p x, X x → X (c.P p x)

def Dead (x : Fin r) := ∃ X, c.Block X ∧ X x
def Reduced := ∀ x, ¬ c.Dead x
open Classical in
def keep := univ.filter fun x => ¬ c.Dead x

@[simp] lemma mem_keep (x) : x ∈ c.keep ↔ ¬ c.Dead x := by
  classical
  simp [keep]

lemma edge_alive {x} (h : c.Edge x) : ¬ c.Dead x :=
  fun ⟨_,b,hx⟩ => b.inner x hx h

lemma dead_mate (p) {x} (h : c.Dead x) : c.Dead (c.P p x) := by
  obtain ⟨X,b,hx⟩ := h
  exact ⟨X,b,b.closed p x hx⟩

lemma keep_mate (h : c.Legal m odd ban) (p) {x} (hx : x ∈ c.keep) : c.P p x ∈ c.keep := by
  rw [mem_keep] at *
  intro he
  apply hx
  simpa only [(h.mat p).inv x] using c.dead_mate p he

lemma lower (h : c.Legal m odd ban) : 2*m ≤ c.keep.card := by
  have sub : c.F ∪ c.L ⊆ c.keep := fun x hx =>
    (c.mem_keep x).2 (c.edge_alive (mem_union.mp hx))
  have eq := card_union_of_disjoint (show Disjoint c.F c.L from
    disjoint_left.mpr (fun {x} => h.sep x))
  have := card_le_card sub
  rw [eq,h.cf,h.cl] at this
  omega

end Raw

abbrev Rooted (m : ℕ) (odd ban : Bool) (r : ℕ) := {c : Raw r // c.Good m odd ban}
abbrev Core (m : ℕ) (odd ban : Bool) (k : ℕ) :=
  {c : Raw k // c.Good m odd ban ∧ c.Reduced}

namespace Frame
variable (s : Frame r g)

lemma zero_iff (i) : (s.old i).val = 0 ↔ i.val = 0 := by
  change s.cut i = 0 ↔ _
  constructor
  · intro h
    by_contra! he
    have := s.mono (Nat.pos_of_ne_zero he) (le_of_lt i.isLt)
    omega
  · intro h; rw [h,s.start]

lemma between {i : Fin k} {x y z : Fin r} (hx : s.Slot i x) (hz : s.Slot i z)
    (h : x ≤ y) (h' : y ≤ z) : s.Slot i y :=
  ⟨lt_of_lt_of_le hx.1 (Fin.le_def.mp h), lt_of_le_of_lt (Fin.le_def.mp h') hz.2⟩

lemma assemble {a : Fin k → Fin k} {b : ∀ i, Fin (g i) → Fin (g i)} {f : Fin r → Fin r}
    (ha : Matching a) (hb : ∀ i, Matching (b i))
    (o : ∀ i, f (s.old i) = s.old (a i))
    (n : ∀ i x, f (s.fresh i x) = s.fresh i (b i x)) : Matching f := by
  constructor
  · intro x
    rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · rw [o,o,ha.inv]
    · rw [n,n,(hb i).inv]
  · intro x y h₁ h₂ h₃
    rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · rw [o] at h₁
      rcases s.cover y with ⟨j,rfl⟩ | ⟨j,v,rfl⟩
      · rw [o] at h₃
        exact ha.nest i j (s.strict.lt_iff_lt.mp h₁) (s.strict.lt_iff_lt.mp h₂)
          (s.strict.lt_iff_lt.mp h₃)
      · rw [n] at h₃
        exact s.no_old (s.between (s.slot j v) (s.slot j _) h₂.le h₃.le) i rfl
    · rw [n] at h₁
      obtain ⟨v,rfl⟩ := s.in_slot (s.between (s.slot i _) (s.slot i u) h₁.le h₂.le)
      rw [n] at h₃
      exact (hb i).nest u v ((s.strictGap i).lt_iff_lt.mp h₁)
        ((s.strictGap i).lt_iff_lt.mp h₂) ((s.strictGap i).lt_iff_lt.mp h₃)

lemma restrictMat {f : Fin r → Fin r} {a : Fin k → Fin k} {e : Fin k → Fin r}
    (he : StrictMono e) (hf : Matching f) (h : ∀ i, f (e i) = e (a i)) : Matching a := by
  constructor
  · intro x; apply he.injective; rw [← h,← h,hf.inv]
  · intro x y h₁ h₂ h₃
    apply hf.nest (e x) (e y) _ (he h₂) _ <;> rw [h] <;> exact he (by assumption)

/-- Insert every gap at once. -/
def expand (a : Raw k) (b : ∀ i, Pair (g i)) : Raw r :=
  ⟨a.F.image s.old, a.L.image s.old, fun p =>
    s.put (fun i => s.old (a.P p i)) (fun i x => s.fresh i (b i p x))⟩

variable (a : Raw k) (b : ∀ i, Pair (g i))
@[simp] lemma oldP (p i) : (s.expand a b).P p (s.old i) = s.old (a.P p i) :=
  by simp [expand]
@[simp] lemma newP (p i x) : (s.expand a b).P p (s.fresh i x) = s.fresh i (b i p x) :=
  by simp [expand]
@[simp] lemma oldF (i) : s.old i ∈ (s.expand a b).F ↔ i ∈ a.F :=
  by simp [expand, s.strict.injective.eq_iff]
@[simp] lemma oldL (i) : s.old i ∈ (s.expand a b).L ↔ i ∈ a.L :=
  by simp [expand, s.strict.injective.eq_iff]
@[simp] lemma oldEdge (i) : (s.expand a b).Edge (s.old i) ↔ a.Edge i := by
  simp only [Raw.Edge,oldF,oldL]
lemma newInner (i x) : ¬ (s.expand a b).Edge (s.fresh i x) := by
  rintro (h|h) <;> obtain ⟨j,_,e⟩ := mem_image.mp h <;> exact s.no_old (s.slot i x) j e

theorem good_iff :
    (s.expand a b).Good m odd ban ↔ a.Good m odd ban ∧ ∀ i, Filling (b i) := by
  have eq (p i) : (s.expand a b).P p (s.old i) = s.old i ↔ a.P p i = i := by
    rw [oldP,s.strict.injective.eq_iff]
  have cf : (s.expand a b).F.card = a.F.card := card_image_of_injective _ s.strict.injective
  have cl : (s.expand a b).L.card = a.L.card := card_image_of_injective _ s.strict.injective
  constructor
  · rintro ⟨h,x,hx,hz⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨⟨⟨h.pos,cf.symm.trans h.cf,cl.symm.trans h.cl,?_,?_,?_,?_⟩,
      i,hi,(s.zero_iff i).mp hz⟩,?_⟩
    · intro j f l
      exact h.sep _ ((s.oldF a b j).2 f) ((s.oldL a b j).2 l)
    · exact fun p => restrictMat s.strict (h.mat p) (s.oldP a b p)
    · intro p j
      simpa only [eq,oldF,oldL] using h.fixed p (s.old j)
    · intro hb j hj e e'
      have t := h.test hb _ (mt (eq 0 j).mp hj) ((s.oldEdge a b j).2 e)
      rw [oldP,oldEdge] at t
      exact t e'
    · intro j p
      refine ⟨restrictMat (s.strictGap j) (h.mat p) (s.newP a b p j), ?_⟩
      intro u hu
      have fx := (h.fixed p (s.fresh j u)).mp (by rw [newP,hu])
      exact s.newInner a b j u (fx.imp And.left And.left)
  · rintro ⟨⟨h,i,hi,hz⟩,hb⟩
    refine ⟨⟨h.pos,cf.trans h.cf,cl.trans h.cl,?_,?_,?_,?_⟩,
      s.old i,(s.oldF a b i).2 hi,(s.zero_iff i).2 hz⟩
    · intro x hx hl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact h.sep _ hj ((s.oldL a b j).1 hl)
    · exact fun p => s.assemble (h.mat p) (fun j => (hb j p).1) (s.oldP a b p) (s.newP a b p)
    · intro p x
      rcases s.cover x with ⟨j,rfl⟩ | ⟨j,u,rfl⟩
      · simpa only [eq,oldF,oldL] using h.fixed p j
      · rw [newP,(s.strictGap j).injective.eq_iff]
        exact iff_of_false ((hb j p).2 u) (fun hx => s.newInner a b j u (hx.imp And.left And.left))
    · intro ht x hx he
      rcases s.cover x with ⟨j,rfl⟩ | ⟨j,u,rfl⟩
      · rw [oldP,oldEdge]
        exact h.test ht _ (mt (eq 0 j).mpr hx) ((s.oldEdge a b j).1 he)
      · exact (s.newInner a b j u he).elim

theorem gap_block (i) : (s.expand a b).Block (s.Slot i) := by
  refine ⟨fun hx hz h h' => s.between hx hz h h',?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := s.in_slot hx
    exact s.newInner a b i u
  · intro p x hx
    obtain ⟨u,rfl⟩ := s.in_slot hx
    rw [newP]; exact s.slot _ _

/-- Projection and lifting of a forbidden interval through any old level. -/
theorem old_dead (i) : (s.expand a b).Dead (s.old i) ↔ a.Dead i := by
  constructor
  · rintro ⟨X,h,hx⟩
    refine ⟨fun j => X (s.old j),⟨?_,?_,?_⟩,hx⟩
    · exact fun hx hz h₁ h₂ => h.convex hx hz (s.strict.monotone h₁) (s.strict.monotone h₂)
    · exact fun j hj he => h.inner _ hj ((s.oldEdge a b j).2 he)
    · intro p j hj
      simpa only [oldP] using h.closed p _ hj
  · rintro ⟨X,h,hx⟩
    let Y (x : Fin r) := ∃ j l, X j ∧ X l ∧ s.old j ≤ x ∧ x ≤ s.old l
    have pull (j) : Y (s.old j) → X j := by
      rintro ⟨u,v,hu,hv,h₁,h₂⟩
      exact h.convex hu hv (s.strict.le_iff_le.mp h₁) (s.strict.le_iff_le.mp h₂)
    have push (j) (hj : X j) : Y (s.old j) := ⟨j,j,hj,hj,le_rfl,le_rfl⟩
    refine ⟨Y,⟨?_,?_,?_⟩,push i hx⟩
    · rintro x y z ⟨j,_,hj,_,h₁,_⟩ ⟨_,l,_,hl,_,h₂⟩ h₃ h₄
      exact ⟨j,l,hj,hl,h₁.trans h₃,h₄.trans h₂⟩
    · intro x hy he
      rcases s.cover x with ⟨j,rfl⟩ | ⟨j,u,rfl⟩
      · exact h.inner _ (pull j hy) ((s.oldEdge a b j).1 he)
      · exact s.newInner a b j u he
    · intro p x hy
      rcases s.cover x with ⟨j,rfl⟩ | ⟨j,u,rfl⟩
      · rw [oldP]; exact push _ (h.closed p j (pull j hy))
      · obtain ⟨v,w,hv,hw,h₁,h₂⟩ := hy
        have lo := (s.old_lt (s.slot j u)).1 (lt_of_le_of_ne h₁ (s.no_old (s.slot j u) v))
        have hi := (s.lt_old (s.slot j u)).1 (lt_of_le_of_ne h₂ (s.no_old (s.slot j u) w).symm)
        rw [newP]
        exact ⟨v,w,hv,hw,((s.old_lt (s.slot j _)).2 lo).le,((s.lt_old (s.slot j _)).2 hi).le⟩

theorem survivors (ha : a.Reduced) :
    (s.expand a b).keep = univ.image s.old := by
  ext x
  rw [Raw.mem_keep,mem_image]
  constructor
  · intro h
    rcases s.cover x with ⟨j,rfl⟩ | ⟨j,u,rfl⟩
    · exact ⟨j,mem_univ _,rfl⟩
    · exact (h ⟨_,s.gap_block a b j,s.slot j u⟩).elim
  · rintro ⟨j,_,rfl⟩ h
    exact ha j ((s.old_dead a b j).1 h)

end Frame
end Gaps
