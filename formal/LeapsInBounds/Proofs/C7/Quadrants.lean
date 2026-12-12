module

public import LeapsInBounds.Proofs.C7.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

namespace LeapsInBounds.Proofs.C7

open Finset
open scoped BigOperators

private lemma half_span {i : Bool} {x y : ℝ} (hx : InHalf i x) (hy : InHalf i y) :
    |x-y| ≤ 187/100 := by
  have h : Real.sqrt 3 ≤ 174/100 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  cases i <;> simp [InHalf,L] at hx hy <;> rw [abs_le] <;> constructor <;> linarith

private lemma sq_bound {u c : ℝ} (h : |u| ≤ c) : u^2 ≤ c^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (le_trans (abs_nonneg _) h) (abs_nonneg u)),
    sq_abs u]

private lemma quarter_gaps {i j : Bool} {a b : Point} (ha : InQuarter i j a)
    (hb : InQuarter i j b) (h : Far a b) :
    7/10 < |a.1-b.1| ∧ 7/10 < |a.2-b.2| := by
  have hx := sq_bound (half_span ha.1 hb.1)
  have hy := sq_bound (half_span ha.2 hb.2)
  change 4 < _ at h
  constructor <;> by_contra! small <;> have hh := sq_bound small <;> nlinarith

/-- Among three pairwise separated coordinates in an interval of width 1.87,
only the gap between the two extremes can exceed 1.17. -/
private lemma one_long {a b c : ℝ}
    (ab : |a-b| ≤ 187/100) (ac : |a-c| ≤ 187/100) (bc : |b-c| ≤ 187/100)
    (lo₁ : 7/10 < |a-b|) (lo₂ : 7/10 < |a-c|) (lo₃ : 7/10 < |b-c|) :
    (|a-b| ≤ 117/100 ∧ |a-c| ≤ 117/100) ∨
    (|a-b| ≤ 117/100 ∧ |b-c| ≤ 117/100) ∨
    (|a-c| ≤ 117/100 ∧ |b-c| ≤ 117/100) := by
  simp only [abs_le, lt_abs] at *
  grind

private lemma no_three {i j : Bool} {a b c : Point}
    (ha : InQuarter i j a) (hb : InQuarter i j b) (hc : InQuarter i j c)
    (ab : Far a b) (ac : Far a c) (bc : Far b c) : False := by
  have g₁ := quarter_gaps ha hb ab
  have g₂ := quarter_gaps ha hc ac
  have g₃ := quarter_gaps hb hc bc
  have xs := one_long (half_span ha.1 hb.1) (half_span ha.1 hc.1) (half_span hb.1 hc.1)
    g₁.1 g₂.1 g₃.1
  have ys := one_long (half_span ha.2 hb.2) (half_span ha.2 hc.2) (half_span hb.2 hc.2)
    g₁.2 g₂.2 g₃.2
  have ex {p q : Point} (f : Far p q) (x : |p.1-q.1| ≤ 117/100)
      (y : |p.2-q.2| ≤ 117/100) : False := by
    unfold Far at f
    nlinarith only [f,sq_bound x,sq_bound y]
  rcases xs with ⟨x₁,x₂⟩ | ⟨x₁,x₃⟩ | ⟨x₂,x₃⟩ <;>
    rcases ys with ⟨y₁,y₂⟩ | ⟨y₁,y₃⟩ | ⟨y₂,y₃⟩ <;> solve_by_elim

private noncomputable def side (x : ℝ) : Bool := decide (L/2 < x)

private lemma side_spec {x : ℝ} (hx : 0 ≤ x ∧ x ≤ L) : InHalf (side x) x := by
  by_cases h : L/2 < x <;> simp [side,InHalf,h] <;> grind

private noncomputable def flip (b : Bool) (x : ℝ) : ℝ := if b then L-x else x

private lemma flip_spec {b k : Bool} {x : ℝ} (h : InHalf k x) :
    InHalf (xor b k) (flip b x) := by
  cases b <;> cases k <;> simp [flip,InHalf] at * <;> grind

private lemma flip_far (u v : Bool) {a b : Point} (h : Far a b) :
    Far (flip u a.1,flip v a.2) (flip u b.1,flip v b.2) := by
  cases u <;> cases v <;> simp [flip,Far] at * <;> nlinarith only [h]

private lemma count_four (tag : Fin 7 → Bool × Bool) :
    ((univ.filter (fun i => tag i = (false,false))).card +
     (univ.filter (fun i => tag i = (true,false))).card +
     (univ.filter (fun i => tag i = (false,true))).card +
     (univ.filter (fun i => tag i = (true,true))).card) = 7 := by
  classical
  have h (u : Bool × Bool) : (univ.filter (fun i => tag i=u)).card =
      ∑ i : Fin 7, (if tag i=u then 1 else 0 : ℕ) := by
    calc
      _ = ∑ i ∈ univ.filter (fun i => tag i=u), (1:ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  simp only [h,← Finset.sum_add_distrib]
  have each (i : Fin 7) :
      (if tag i=(false,false) then 1 else 0 : ℕ) +
      (if tag i=(true,false) then 1 else 0) +
      (if tag i=(false,true) then 1 else 0) +
      (if tag i=(true,true) then 1 else 0) = 1 := by
    rcases e : tag i with ⟨k,l⟩
    cases k <;> cases l <;> decide
  simp [each]

private lemma order_pair (p : Fin 7 → Point) (tag : Fin 7 → Bool × Bool) (t : Bool × Bool)
    (h : (univ.filter (fun i => tag i=t)).card=2) :
    ∃ i j, tag i=t ∧ tag j=t ∧ i≠j ∧ (p i).1 ≤ (p j).1 := by
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp h
  have hi : tag i=t := (mem_filter.mp (show i ∈ univ.filter (fun k => tag k=t) by rw [e]; simp)).2
  have hj : tag j=t := (mem_filter.mp (show j ∈ univ.filter (fun k => tag k=t) by rw [e]; simp)).2
  rcases le_total (p i).1 (p j).1 with l | l
  · exact ⟨i,j,hi,hj,ne,l⟩
  · exact ⟨j,i,hj,hi,ne.symm,l⟩

public theorem pattern_exists (p : Fin 7 → Point) (box : ∀ i, Fits (p i))
    (far : ∀ i j, i ≠ j → Far (p i) (p j)) : ∃ q, Pattern q := by
  classical
  let tag (i : Fin 7) := (side (p i).1,side (p i).2)
  have spec (i : Fin 7) : InQuarter (tag i).1 (tag i).2 (p i) :=
    ⟨side_spec ⟨(box i).1,(box i).2.1⟩,side_spec (box i).2.2⟩
  have maxTwo (t : Bool × Bool) : (univ.filter (fun i => tag i=t)).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
    have mem {i} (hi : i ∈ univ.filter (fun i => tag i=t)) :
        InQuarter t.1 t.2 (p i) := by simpa only [(mem_filter.mp hi).2] using spec i
    exact no_three (mem ha) (mem hb) (mem hc) (far _ _ ab) (far _ _ ac) (far _ _ bc)
  have total := count_four tag
  have h₀ := maxTwo (false,false); have h₁ := maxTwo (true,false)
  have h₂ := maxTwo (false,true); have h₃ := maxTwo (true,true)
  have one : ∃ t : Bool × Bool, (univ.filter (fun i => tag i=t)).card=1 := by
    by_contra! none

    have e₀:=none (false,false); have e₁:=none (true,false)
    have e₂:=none (false,true); have e₃:=none (true,true)
    omega
  obtain ⟨⟨u,v⟩,single⟩ := one
  let tag' (i : Fin 7) := (xor u (tag i).1,xor v (tag i).2)
  let p' (i : Fin 7) : Point := (flip u (p i).1,flip v (p i).2)
  have spec' (i : Fin 7) : InQuarter (tag' i).1 (tag' i).2 (p' i) :=
    ⟨flip_spec (spec i).1, flip_spec (spec i).2⟩
  have fibers (k l : Bool) :
      univ.filter (fun i => tag' i=(k,l)) =
      univ.filter (fun i => tag i=(xor u k,xor v l)) := by
    ext i
    cases e : tag i with | mk a b =>
      cases u <;> cases v <;> cases k <;> cases l <;> cases a <;> cases b <;>
        simp [tag',e]
  have first : (univ.filter (fun i => tag' i=(false,false))).card=1 := by
    rw [fibers]; simpa using single
  have M (k l : Bool) : (univ.filter (fun i => tag' i=(k,l))).card ≤ 2 := by
    rw [fibers]; apply maxTwo
  have tot := count_four tag'
  have mr := M true false; have mu := M false true; have md := M true true
  obtain ⟨a,b,ea,eb,ab,xab⟩ := order_pair p' tag' (true,false) (by omega)
  obtain ⟨c,d,ec,ed,cd,xcd⟩ := order_pair p' tag' (false,true) (by omega)
  obtain ⟨e,f,ee,ef,efne,xef⟩ := order_pair p' tag' (true,true) (by omega)
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega :
    0 < (univ.filter (fun i => tag' i=(false,false))).card)
  have eg := (mem_filter.mp hg).2
  let idx : Fin 7 → Fin 7 := ![a,b,c,d,e,f,g]
  have inj : Function.Injective idx := by
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp [idx] at h <;> grind
  refine ⟨p' ∘ idx, ⟨?_,?_,?_,?_,?_,?_,?_,?_,xab,xcd,xef⟩⟩
  · intro i j hij
    exact flip_far u v (far _ _ (inj.ne hij))
  · have hi := spec' a; rw [ea] at hi; exact hi
  · have hi := spec' b; rw [eb] at hi; exact hi
  · have hi := spec' c; rw [ec] at hi; exact hi
  · have hi := spec' d; rw [ed] at hi; exact hi
  · have hi := spec' e; rw [ee] at hi; exact hi
  · have hi := spec' f; rw [ef] at hi; exact hi
  · have hi := spec' g; rw [eg] at hi; exact hi

end LeapsInBounds.Proofs.C7
