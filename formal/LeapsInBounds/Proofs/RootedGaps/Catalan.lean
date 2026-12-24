module
public import LeapsInBounds.Proofs.RootedGaps.Equivalence
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {r n : ℕ}
abbrev PM (r : ℕ) := {f : Fin r → Fin r // Perfect f}

def openings (f : Fin r → Fin r) := univ.filter fun x => x < f x
@[simp] lemma opens {f : Fin r → Fin r} {x} : x ∈ openings f ↔ x < f x := by simp [openings]

theorem twice (f : PM r) : 2 * (openings f.val).card = r := by
  have inv := f.property.1.inv
  have h : (openings f.val).image f.val = (openings f.val)ᶜ := by
    ext x
    rw [mem_compl,opens,mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [inv]
      exact not_lt_of_ge (opens.mp hy).le
    · intro hx
      exact ⟨f.val x,opens.mpr (by rw [inv]; exact lt_of_le_of_ne (le_of_not_gt hx) (f.property.2 x)),inv x⟩
  have e := congrArg Finset.card h
  rw [card_image_of_injective _ inv.injective,card_compl,Fintype.card_fin] at e
  have l := card_le_univ (openings f.val)
  rw [Fintype.card_fin] at l
  omega

namespace Arc

def swap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
lemma sw : Perfect swap := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i <;> decide
  · intro x y h₁ h₂ h₃; omega
  · intro i; fin_cases i <;> decide

variable {d : Fin 2 → ℕ} (s : Frame r d)
def join (b : ∀ i, PM (d i)) : PM r := by
  let f := s.put (fun i => s.old (swap i)) (fun i x => s.fresh i ((b i).val x))
  have o (i) : f (s.old i) = s.old (swap i) := by simp [f]
  have u (i x) : f (s.fresh i x) = s.fresh i ((b i).val x) := by simp [f]
  refine ⟨f,s.assemble sw.1 (fun i => (b i).property.1) o u,?_⟩
  intro x
  rcases s.cover x with ⟨i,rfl⟩ | ⟨i,y,rfl⟩
  · rw [o]; exact s.strict.injective.ne (sw.2 i)
  · rw [u]; exact (s.strictGap i).injective.ne ((b i).property.2 y)

@[simp] lemma join_old (b : ∀ i, PM (d i)) (i) :
    (join s b).val (s.old i) = s.old (swap i) := by simp [join]
@[simp] lemma join_gap (b : ∀ i, PM (d i)) (i x) :
    (join s b).val (s.fresh i x) = s.fresh i ((b i).val x) := by simp [join]

theorem join_inj : Function.Injective (join s) := by
  intro b c h
  funext i
  apply Subtype.ext
  funext x
  apply (s.strictGap i).injective
  rw [← join_gap,← join_gap,h]

theorem split (f : PM r) (h : f.val (s.old 0) = s.old 1) : ∃ b, join s b = f := by
  have inv := f.property.1.inv
  have h' : f.val (s.old 1) = s.old 0 := by rw [← h,inv]
  have o (i) : f.val (s.old i) = s.old (swap i) := by
    fin_cases i
    · exact h
    · exact h'
  have closed (i) (x : Fin (d i)) : ∃ y, s.fresh i y = f.val (s.fresh i x) := by
    let z := s.fresh i x
    have zs : s.Slot i z := s.slot i x
    have no (j) : s.old j ≠ f.val z := by
      intro e
      have e' := congrArg f.val e
      rw [o,inv] at e'
      exact s.no_old zs _ e'
    rcases s.cover (f.val z) with ⟨j,hj⟩ | ⟨j,u,hu⟩
    · exact (no j hj).elim
    have ws : s.Slot j (f.val z) := hu ▸ s.slot j u
    have same : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · have ii : i = 0 := by omega
        have jj : j = 1 := by omega
        exact (f.property.1.nest (s.old 1) z (by rw [h']; exact (s.old_lt zs).2 (by omega))
          ((s.lt_old zs).2 (by omega)) ((s.old_lt ws).2 (by omega))).elim
      · exact hij
      · apply False.elim
        apply f.property.1.nest (s.old 1) (f.val z)
        · rw [h']; exact (s.old_lt ws).2 (by omega)
        · exact (s.lt_old ws).2 (by omega)
        · rw [inv]; exact (s.old_lt zs).2 (by omega)
    subst j
    exact ⟨u,hu⟩
  let a := fun i x => (closed i x).choose
  have e (i x) : f.val (s.fresh i x) = s.fresh i (a i x) := (closed i x).choose_spec.symm
  have pm (i) : Perfect (a i) := by
    refine ⟨Frame.restrictMat (s.strictGap i) f.property.1 (e i),?_⟩
    intro x hx
    exact f.property.2 _ (by rw [e,hx])
  refine ⟨fun i => ⟨a i,pm i⟩,Subtype.ext ?_⟩
  funext x
  rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
  · rw [join_old,o]
  · rw [join_gap,e]

def widths (a b : ℕ) (i : Fin 2) := if i = 0 then a else b
def frame (a b : ℕ) (h : 2 + (a+b) = r) : Frame r (widths a b) :=
  Frame.build (by rw [Fin.sum_univ_two]; exact h)
lemma first (s : Frame r d) : (s.old 0).val = 0 := s.start
lemma second (s : Frame r d) : (s.old 1).val = 1 + d 0 := by
  have h := s.step 0
  simp only [Fin.val_zero,zero_add,s.start] at h
  exact h

def sizes (i : Fin (n+1)) := widths (2*i.val) (2*(n-i.val))
def layout (i : Fin (n+1)) : Frame (2*(n+1)) (sizes i) :=
  frame _ _ (by omega)
abbrev Parts (n : ℕ) := Σ i : Fin (n+1), ∀ j, PM (sizes i j)
def wrap (a : Parts n) : PM (2*(n+1)) := join (layout a.1) a.2

lemma wrap_bij : Function.Bijective (@wrap n) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change join (layout i) a = join (layout j) b at h
    have e : (layout i).old 0 = (layout j).old 0 := Fin.ext ((first _).trans (first _).symm)
    have q := join_old (layout i) a 0
    rw [h,e,join_old] at q
    have eq := congrArg Fin.val q
    change ((layout j).old 1).val = ((layout i).old 1).val at eq
    rw [second,second] at eq
    change 1+2*j.val = 1+2*i.val at eq
    have : i = j := by omega
    subst j
    rw [join_inj _ h]
  · intro f
    let z : Fin (2*(n+1)) := ⟨0,by omega⟩
    let t := (f.val z).val
    have ht : 0 < t := Nat.pos_of_ne_zero (fun e => f.property.2 z (Fin.ext e))
    have lim : t < 2*(n+1) := (f.val z).isLt
    let s : Frame (2*(n+1)) (widths (t-1) (2*n+1-t)) := frame _ _ (by omega)
    have hz (d : Fin 2 → ℕ) (u : Frame (2*(n+1)) d) : u.old 0 = z := Fin.ext (first _)
    obtain ⟨b,_⟩ := split s f (by
      rw [hz]
      apply Fin.ext
      rw [second]
      change t = 1+(t-1)
      omega)
    have ev := twice (b 0)
    change 2 * _ = t-1 at ev
    let i : Fin (n+1) := ⟨(openings (b 0).val).card,by omega⟩
    have ti : t = 1+2*i.val := by dsimp [i]; omega
    obtain ⟨c,hc⟩ := split (layout i) f (by rw [hz]; apply Fin.ext; rw [second]; exact ti)
    exact ⟨⟨i,c⟩,hc⟩
end Arc

theorem pm_card (n : ℕ) : Nat.card (PM (2*n)) = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [catalan_zero,Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun _ _ => Subtype.ext (funext fun x => Fin.elim0 x)⟩, ⟨⟨id,⟨fun _ => rfl,?_⟩,?_⟩⟩⟩ <;> intro x <;> exact Fin.elim0 x
    | succ n =>
      rw [← Nat.card_congr (Equiv.ofBijective Arc.wrap (Arc.wrap_bij (n:=n))),
        Nat.card_sigma,catalan_succ]
      apply sum_congr rfl
      intro i _
      rw [Nat.card_pi,Fin.prod_univ_two]
      change Nat.card (PM (2*i.val)) * Nat.card (PM (2*(n-i.val))) = _
      rw [ih _ i.isLt,ih _ (by omega)]

def fillEquiv : Fill r ≃ (Side → PM r) where
  toFun b p := ⟨b.val p,b.property p⟩
  invFun a := ⟨fun p => (a p).val,fun p => (a p).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fill_card (n : ℕ) : Nat.card (Fill (2*n)) = catalan n ^ 2 := by
  rw [Nat.card_congr fillEquiv,Nat.card_pi,Fin.prod_univ_two,pm_card,pow_two]

end Gaps
