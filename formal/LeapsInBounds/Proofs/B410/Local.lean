module
public import LeapsInBounds.Proofs.B410.Isolated
public import LeapsInBounds.Proofs.B410.Batches1
public import LeapsInBounds.Proofs.B410.Batches10
public import LeapsInBounds.Proofs.B410.Batches13
public import LeapsInBounds.Proofs.B410.Batches3
public import LeapsInBounds.Proofs.B410.Batches4
public import LeapsInBounds.Proofs.B410.Batches7
public import LeapsInBounds.Proofs.B410.Check592
public import LeapsInBounds.Proofs.B410.Check615

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Gram
open Finset Lanes Generate Catalog

def passed := [part1,part3,part4,part7,part10,part13,part16].flatten

def pool := passed.flatMap Subtype.val ++ [592,596,601,615,622]

theorem pooled : pool.all testA = true := by
  have ok : (passed.flatMap Subtype.val).all testA = true := by
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hm
    exact List.all_eq_true.mp p.property m hp
  simp only [pool,List.all_append,ok,List.all_cons,whole592,whole596_601.1,whole596_601.2,
    whole615,whole622,List.all_nil,Bool.true_and]

def move (ij : ℕ) : ℕ × ℕ :=
  match ij with
  | 593 => (0,0x428756a3901)
  | 599 => (0,0xa0785643129)
  | 602 => (0,0x417865a3092)
  | 603 => (4,0x428756a3901)
  | 606 => (9,0x428756a3901)
  | 620 => (7,0x6897a452301)
  | _ => (0,0)

def iso (i j k v : ℕ) :=
  let p := unpack 4 v
  let g := graph11 i
  k < 16 && pool.contains (i*16+k) && perm p && every (fun a => every (fun b =>
    (g a).testBit b == (g (p a)).testBit (p b) &&
    value (atMatch i k) a b == value (atMatch i j) (p a) (p b)) 11) 11

def localCase (i j : ℕ) :=
  let g := graph11 i
  every (fun a => (q g a == 3 || stubs g a ≤ 1) &&
    every (fun b => !(g a).testBit b || value (atMatch i j) a b == 0) 11) 11

def rule (i : ℕ) :=
  let g := graph11 i
  !(every (fun a => 2 ≤ q g a) 11) ||
    every (fun j => j < 16 && (byCut i j || pool.contains (i*16+j) ||
      localCase i j || iso i j (move (i*16+j)).1 (move (i*16+j)).2)) (matrices g).length

theorem rules : every rule 41 = true := by decide +kernel

variable {A : M} {u : V} {t : Root A 11 u} {i j : ℕ}

theorem pooled_false (ha : Regular t) (hg : full t = graph11 i)
    (hs : ∀ a < 11, ∀ b < 11, slack t a b = value (atMatch i j) a b)
    (hj : j < 16) (hp : pool.contains (i*16+j) = true) : False := by
  obtain ⟨e,he⟩ := ordered_label t (orderA i j)
  have d := design_of t ha hs e
  rw [hg] at d
  exact testA_sound hj d he (List.all_eq_true.mp pooled _ (List.contains_iff_mem.mp hp))

theorem iso_false (ha : Regular t) (hg : full t = graph11 i)
    (hs : ∀ a < 11, ∀ b < 11, slack t a b = value (atMatch i j) a b)
    {k v} (h : iso i j k v = true) : False := by
  simp only [iso, Bool.and_eq_true, decide_eq_true_eq, every_eq, beq_iff_eq] at h
  obtain ⟨hb,inj,onto⟩ := perm_spec h.1.2
  let p := unpack 4 v
  let f := t.red.atV ∘ p
  have hf : Set.InjOn f ↑(range 11) := fun _ hx _ hy e => inj hx hy (t.red.inj
    (mem_range.mpr (hb _ (mem_range.mp hx))) (mem_range.mpr (hb _ (mem_range.mp hy))) e)
  have he : (range 11).image f = redSet A u := by
    unfold f p
    rw [← image_image, onto, t.red.onto]
  let z : Root A 11 u := {t with red := ⟨f,hf,he⟩}
  apply pooled_false (t := z) (i := i) (j := k) ⟨ha.reg,ha.edges⟩ _ _ h.1.1.1 h.1.1.2
  · funext a
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases aa : a < 11
    · by_cases bb : b < 11
      · rw [(h.2 a aa b bb).1, ← hg, full_test, full_test]
        simp only [aa,bb,hb a aa,hb b bb,decide_true,Bool.true_and]
        rfl
      rw [← hg, full_test, full_test]; simp [bb]
    rw [← hg, full_test, full_test]; simp [aa]
  · intro a aa b bb
    rw [(h.2 a aa b bb).2, ← hs _ (hb a aa) _ (hb b bb)]
    rfl

theorem goodAt (h : Avoid A) (hr : ∀ i, deg A i = 11) (u) (hu : redE A u = 3) : GoodAt A u := by
  obtain ⟨i,hi,t,ha,hg⟩ := at_shape h hr u hu
  obtain ⟨l,hl,hs⟩ := matrix_cover ha hi hg
  obtain ⟨j,hj,hjl⟩ := List.getElem_of_mem hl
  have eq : atMatch i j = l := by rwa [atMatch, getElem!_pos _ _ (by exact hj)]
  rw [← eq] at hs
  have qmin (a) (aa : a < 11) : 2 ≤ q (graph11 i) a := by
    have e := red_le_one h hr (t.hit aa)
    rw [red_slack (a := t) (t.red.mem aa), ← q_eq aa, hg] at e
    omega
  have ok := every_eq.mp rules _ hi
  have qe := (every_eq (f := fun a => decide (2 ≤ q (graph11 i) a)) (n := 11)).mpr
    (fun a aa => decide_eq_true (qmin a aa))
  simp only [rule, qe, Bool.not_true, Bool.false_or, every_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨h16,ho⟩ := ok j hj
  rcases ho with ((hc | hp) | hc) | hx
  · obtain ⟨e⟩ := Label.exists_label (show (blueSet A u).card = 16 from t.blueCard)
    have d := design_of t ha hs e
    rw [hg] at d
    exact False.elim (Bool.noConfusion (hc.symm.trans (cuts_sound hi hj d)))
  · exact False.elim (pooled_false ha hg hs h16 hp)
  · simp only [localCase, every_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    have pickV (x) (hx : A u x = 1) : ∃ a < 11, t.red.atV a = x := by
      have hm : x ∈ redSet A u := mem_filter.mpr ⟨mem_univ _,hx⟩
      rw [← t.red.onto, mem_image] at hm
      simpa only [mem_range] using hm
    constructor
    · intro x ex y ey axy
      obtain ⟨a,aa,rfl⟩ := pickV x ex
      obtain ⟨b,bb,rfl⟩ := pickV y ey
      have bit1 : (graph11 i a).testBit b = true := by simp [← hg, full_test,aa,bb,axy]
      have hv := (hc a aa).2 b bb
      simp only [bit1, Bool.not_true, Bool.false_eq_true, false_or] at hv
      have := slack_eq (a := t) a b
      rw [hs a aa b bb,hv] at this
      omega
    · intro x ex ne
      obtain ⟨a,aa,rfl⟩ := pickV x ex
      have hd := red_slack (a := t) (t.red.mem aa)
      rw [← q_eq aa,hg] at hd
      have le := (hc a aa).1.resolve_left (by omega)
      have hh := stub_eq ha aa
      rw [hg,total_eq] at hh
      have hsum : mass A u (t.red.atV a) =
          ∑ i ∈ redSet A u, E A (t.red.atV a) i := by
        unfold mass redSet
        rw [sum_filter]
        exact sum_congr rfl fun j _ => by rcases h.binary u j with e | e <;> simp [e]
      rw [hsum,t.red.sum, sum_congr rfl (fun b _ => (slack_eq (a := t) a b).symm),
        ← Nat.cast_sum, hh]
      omega
  exact False.elim (iso_false ha hg hs hx)

end Gram

namespace Gram
open Finset

def R (A : M) (i j : V) := E A i j * A i j
def B (A : M) (i j : V) := E A i j * (1 - A i j)
def light (A : M) (i : V) : ℤ := if redE A i = 3 then 1 else 0
def dark (A : M) (i : V) := 1 - light A i
def blueMass (A : M) (u i : V) := ∑ j, B A i j * A u j
def inside (A : M) (u : V) := ∑ i, A u i * blueMass A u i
def across (A : M) (u : V) := ∑ i, R A u i * blueMass A u i
def mixed (A : M) (i : V) := ∑ u, R A i u * blueMass A u i
def contribution (A : M) (i : V) := ∑ u, E A i u * E A i u + ∑ u, E A i u * mass A u i

variable {A : M} (h : Avoid A) (hr : ∀ i, deg A i = 11)

theorem splitE (A : M) (i j) : E A i j = R A i j + B A i j := by unfold R B; ring

include h
theorem Rpos (i j) : 0 ≤ R A i j := mul_nonneg (deficit_nonnegative h _ _) (Apos h _ _)
theorem Bpos (i j) : 0 ≤ B A i j :=
  mul_nonneg (deficit_nonnegative h _ _) (by rcases h.binary i j with e | e <;> omega)
theorem BMpos (u i) : 0 ≤ blueMass A u i :=
  sum_nonneg fun _ _ => mul_nonneg (Bpos h _ _) (Apos h _ _)
theorem inside_pos (u) : 0 ≤ inside A u :=
  sum_nonneg fun _ _ => mul_nonneg (Apos h _ _) (BMpos h _ _)

include hr
theorem Rsymm (i j) : R A i j = R A j i := by rw [R,R,symmetric h hr,h.symm]
theorem red_sumE (i) : ∑ j, R A i j = 1 + 2 * light A i := by
  change redE A i = _
  rcases kinds h hr i with e | e <;> simp [light,e]
theorem blue_sumE (i) : ∑ j, B A i j = 2 * dark A i := by
  have he := row hr i
  rw [sum_congr rfl (fun j _ => splitE A i j),sum_add_distrib,red_sumE h hr] at he
  unfold dark
  linarith only [he]

theorem red_bit (i j) : R A i j = 0 ∨ R A i j = 1 := by
  unfold R
  rcases h.binary i j with e | e
  · simp [e]
  have hn : 0 ≤ E A i j := deficit_nonnegative h _ _
  have := red_le_one h hr e
  rw [e,mul_one]; omega

theorem blue_le (i j) : B A i j ≤ 2 := by
  have hl := single_le_sum (f := B A i) (fun j _ => Bpos h i j) (mem_univ j)
  rw [blue_sumE h hr, dark, light] at hl
  split at hl <;> omega

theorem blue_zero_at {i} (hi : redE A i = 3) (j) : B A i j = 0 := by
  have hl := single_le_sum (f := B A i) (fun j _ => Bpos h i j) (mem_univ j)
  rw [blue_sumE h hr, dark,light,ite_eq_left hi] at hl
  have := Bpos h i j
  omega

theorem color_norm (i j) :
    E A i j * E A i j = R A i j + B A i j * B A i j := by
  have sq : R A i j * R A i j = R A i j := by
    rcases red_bit h hr i j with e | e <;> simp [e]
  rw [← sq]
  unfold R B
  rcases h.binary i j with e | e <;> simp [e]

theorem norm_bounds :
    84 ≤ normE A ∧ normE A ≤ 84 + 2 * ∑ i, dark A i := by
  have hsum : ∑ i, ∑ j, E A i j = 84 := by simp [row hr]
  constructor
  · rw [← hsum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [convex_k (E A i j) 0]
  have step (i j) : E A i j * E A i j ≤ E A i j + B A i j := by
    rw [color_norm h hr, splitE A i j]
    nlinarith [Bpos h i j,blue_le h hr i j]
  have hs := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => step i j))
  simp only [sum_add_distrib, blue_sumE h hr, hsum, ← mul_sum] at hs
  exact hs

theorem complete_mass {u} (hu : redE A u = 3) (i) (hi : A u i = 1) :
    blueMass A u i = mass A u i := by
  apply sum_congr rfl
  intro j _
  rcases h.binary u j with a | a
  · simp [a]
  unfold B
  rcases h.binary i j with b | b
  · simp [b]
  simp [(goodAt h hr u hu).1 i hi j a b]

theorem six_inside {u} (hu : redE A u = 3) : inside A u = 6 := by
  have step (i) : A u i * blueMass A u i = ∑ j, E A u j * (A u i * A j i) := by
    have e : A u i * blueMass A u i = A u i * mass A u i := by
      rcases h.binary u i with a | a
      · simp [a]
      rw [complete_mass h hr hu i a]
    rw [e, mass_flip h hr, mul_sum]
    exact sum_congr rfl fun j _ => by rw [h.symm i j]; ring
  have point (j) : E A u j * common A u j = 2 * R A u j := by
    have ez := (splitE A u j).trans (by rw [blue_zero_at h hr hu j,add_zero])
    rcases red_bit h hr u j with b | b
    · simp [ez,b]
    have a : A u j = 1 := (h.binary u j).resolve_left fun e => by simp [R,e] at b
    have hf := formula hr u j
    rw [a,ite_eq_right (red_ne h a)] at hf
    rw [ez,b]; omega
  rw [inside,sum_congr rfl (fun i _ => step i),sum_comm]
  simp only [← mul_sum,inner h,point,red_sumE h hr]
  simp [light,hu]

theorem inside_total :
    (∑ u, inside A u) + normE A = 84 + 8 * ∑ i, dark A i := by
  have step (i) : (∑ u, A u i * blueMass A u i) =
      ∑ j, B A i j * common A i j := by
    simp only [blueMass,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [common,mul_sum]
    exact sum_congr rfl fun u _ => by rw [h.symm u i]; ring
  have point (i j) : B A i j * common A i j + E A i j * E A i j =
      E A i j + 4*B A i j := by
    by_cases ne : i = j
    · subst j; simp [B,E,deficit_diag h]
    rw [color_norm h hr]
    have hf := formula hr i j
    rw [ite_eq_right ne] at hf
    rcases h.binary i j with e | e
    · unfold B R; rw [e] at hf ⊢; rw [hf]; ring
    simp [B,R,e]
  rw [show (∑ u, inside A u) = ∑ i, ∑ j, B A i j * common A i j from
    sum_comm.trans (sum_congr rfl fun i _ => step i),normE,← sum_add_distrib]
  simp only [← sum_add_distrib,point]
  simp only [sum_add_distrib, row hr, ← mul_sum, blue_sumE h hr, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end Gram

namespace Gram
open Finset

variable {A : M} (h : Avoid A) (hr : ∀ i, deg A i = 11)
include h hr

theorem blue_limit (u i) : B A i u + blueMass A u i ≤ 2 * dark A i := by
  rw [← blue_sumE h hr,blueMass,← sum_ite_eq' univ u (B A i) |>.trans (ite_eq_left (mem_univ _))]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j = u
  · subst j; simp [h.loopless]
  rcases h.binary u j with a | a <;> simp [hj,a,Bpos h]

theorem mixed_bound (i) : mixed A i ≤ 2 * dark A i := by
  have hs : mixed A i ≤ ∑ u, R A i u * (2 * dark A i) := by
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (Rpos h i u)
    have := Bpos h i u
    have := blue_limit h hr u i
    omega
  rw [← sum_mul,red_sumE h hr] at hs
  unfold dark light at *
  split at * <;> omega

theorem mixed_total : ∑ i, mixed A i = ∑ u, across A u := by
  unfold mixed across
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by rw [Rsymm h hr i u]

theorem across_bound (u) (hu : redE A u = 3) :
    across A u ≤ ∑ i, R A i u * dark A i := by
  apply sum_le_sum
  intro i _
  rw [Rsymm h hr i u]
  by_cases h0 : R A u i = 0
  · simp [h0]
  apply mul_le_mul_of_nonneg_left _ (Rpos h u i)
  by_cases hi : redE A i = 3
  · simp [blueMass,blue_zero_at h hr hi,dark,light,hi]
  rw [dark,light,ite_eq_right hi,sub_zero]
  have a : A u i = 1 := (h.binary u i).resolve_left fun e => by simp [R,e] at h0
  have ne : E A u i ≠ 0 := fun e => by simp [R,e] at h0
  rw [complete_mass h hr hu i a]
  exact (goodAt h hr u hu).2 i a ne

theorem across_total :
    ∑ i, light A i * across A i ≤ ∑ i, dark A i := by
  have hs (u) (_ : u ∈ univ) : light A u * across A u ≤ ∑ i, R A i u * dark A i := by
    unfold light
    split
    next e => rw [one_mul]; exact across_bound h hr u e
    rw [zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (Rpos h i u)
      (by unfold dark light; split <;> omega)
  apply (sum_le_sum hs).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,red_sumE h hr]
  unfold dark light
  split <;> norm_num

omit hr in
theorem across_zero (u) (hu : inside A u = 0) : across A u = 0 := by
  apply sum_eq_zero
  intro i _
  have hh : A u i * blueMass A u i ≤ inside A u :=
    single_le_sum (f := fun i => A u i * blueMass A u i)
      (fun j _ => mul_nonneg (Apos h u j) (BMpos h u j)) (mem_univ i)
  have := BMpos h u i
  rw [hu] at hh
  unfold R
  rw [mul_assoc, show A u i * blueMass A u i = 0 from
    le_antisymm hh (mul_nonneg (Apos h _ _) this),mul_zero]

theorem contrib_light (i) (hi : redE A i = 3) : contribution A i = 3 + across A i := by
  have hh (u) : E A i u * mass A u i = R A i u * blueMass A i u := by
    have e := (splitE A i u).trans (by rw [blue_zero_at h hr hi u,add_zero])
    rw [e,mass_flip h hr u i]
    rcases h.binary i u with b | b
    · simp [R,b]
    rw [complete_mass h hr hi u b]
    rfl
  rw [contribution,sum_congr rfl (fun u _ => hh u),
    sum_congr rfl (fun u _ => color_norm h hr i u)]
  simp only [blue_zero_at h hr hi, zero_mul, add_zero]
  rw [show ∑ j, R A i j = 3 from hi]
  rfl

theorem contrib_dark (i) (hi : redE A i = 1) : contribution A i ≤ 5 + 2 * mixed A i := by
  have hd : dark A i = 1 := by simp [dark,light,hi]
  have hr1 : ∑ u, R A i u = 1 := hi
  have hs (u) (hu : R A i u = 1) (j) (hj : j ≠ u) : R A i j = 0 := by
    have he := hr1
    rw [← add_sum_erase _ _ (mem_univ u),hu] at he
    have hb := single_le_sum (f := R A i) (fun k _ => Rpos h i k)
      (mem_erase.mpr ⟨hj,mem_univ j⟩)
    exact le_antisymm (hb.trans (by linarith only [he])) (Rpos h i j)
  let r (u) := ∑ j, R A i j * A u j
  have rm (u) : mass A u i = r u + blueMass A u i := by
    unfold mass r blueMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← add_mul,← splitE]
  have rr (u) : R A i u * r u = 0 := by
    rcases red_bit h hr i u with e | e
    · rw [e,zero_mul]
    rw [e,one_mul]
    apply sum_eq_zero
    intro j _
    by_cases ne : j = u
    · subst j; simp [h.loopless]
    rw [hs u e j ne,zero_mul]
  have cross : ∑ u, B A i u * r u = mixed A i := by
    simp only [r, mixed, blueMass, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun j _ => by rw [h.symm u j]; ring
  have step (u) (_ : u ∈ univ) :
      E A i u * E A i u + E A i u * mass A u i ≤
      R A i u + 2 * B A i u + R A i u * blueMass A u i + B A i u * r u := by
    have h2 := blue_limit h hr u i
    rw [hd,mul_one] at h2
    rw [color_norm h hr,splitE A i u,rm]
    linarith only [rr u,mul_le_mul_of_nonneg_left h2 (Bpos h i u)]
  have he := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, hr1,
    ← mul_sum,blue_sumE h hr,hd,cross] at he
  change _ ≤ 1 + 2*(2*1) + mixed A i + mixed A i at he
  exact he.trans_eq (by ring)

end Gram

section
open Finset Gram

theorem no_11_regular {A : M} (h : Avoid A) : ¬ ∀ i, deg A i = 11 := by
  intro hr
  let a := ∑ i, light A i
  let b := ∑ i, dark A i
  have hn : 0 ≤ a := sum_nonneg fun i _ => by unfold light; split <;> omega
  have size : a+b = 28 := by
    unfold a b dark
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; omega
  have he : ∑ i, redE A i = 28+2*a := by
    change ∑ i, ∑ j, R A i j = _
    simp only [red_sumE h hr,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [a]
  have div : ∃ k, 896-2*a = 3*k := by
    obtain ⟨k,hk⟩ := sum_red_common_div3 h
    rw [sum_congr rfl (fun u _ => red_total h hr u),sum_sub_distrib,hk,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact ⟨k,by omega⟩
  have low (i) (_ : i ∈ univ) : 6 * light A i ≤ inside A i := by
    unfold light
    split
    next hi => rw [six_inside h hr hi,mul_one]
    rw [mul_zero]; exact inside_pos h i
  have le : 6*a ≤ ∑ i, inside A i := by
    unfold a; rw [mul_sum]; exact sum_le_sum low
  have massEq : (∑ i, inside A i) + normE A = 84 + 8*b := inside_total h hr
  have blo : 84 ≤ normE A := (norm_bounds h hr).1
  have bhi : normE A ≤ 84+2*b := (norm_bounds h hr).2
  have cases : a ≤ 13 ∨ a = 16 := by obtain ⟨k,hk⟩ := div; omega
  have mm : ∑ i, mixed A i ≤ 2*b := by
    unfold b; rw [mul_sum]; exact sum_le_sum fun i _ => mixed_bound h hr i
  have point (i) (_ : i ∈ univ) :
      contribution A i ≤ 3 * light A i + 5 * dark A i + light A i * across A i + 2 * mixed A i := by
    rcases kinds h hr i with hi | hi
    · simpa [dark,light,hi] using contrib_dark h hr i hi
    have nonneg : 0 ≤ mixed A i := sum_nonneg fun u _ =>
      mul_nonneg (Rpos h i u) (BMpos h u i)
    simp [contrib_light h hr i hi,dark,light,hi,nonneg]
  have estimate : normE A + walkE A ≤ 3*a + 6*b + 2 * ∑ i, mixed A i := by
    have hh := sum_le_sum point
    simp only [contribution,sum_add_distrib,← mul_sum] at hh
    change normE A + walkE A ≤ 3*a + 5*b + (∑ i, light A i * across A i) + 2 * ∑ i, mixed A i at hh
    have hx : ∑ i, light A i * across A i ≤ b := across_total h hr
    omega
  have nn : 0 ≤ walkE A := sum_nonneg fun i _ => sum_nonneg fun u _ =>
    mul_nonneg (deficit_nonnegative h _ _) (sum_nonneg fun j _ =>
      mul_nonneg (deficit_nonnegative h _ _) (Apos h _ _))
  apply trace_contra h hr a b he
  refine ⟨by exact_mod_cast size,by exact_mod_cast hn,by exact_mod_cast cases,by exact_mod_cast bhi,
    ?_,?_,?_⟩
  · exact_mod_cast (show -6 ≤ normE A + walkE A - 90 by omega)
  · exact_mod_cast (show normE A + walkE A - 90 ≤ 190-7*a by omega)
  intro ha
  have ea : a = 16 := by exact_mod_cast ha
  have net : ∑ i, 6 * light A i = ∑ i, inside A i := by
    rw [← mul_sum]; change 6*a = _; omega
  have eq (i) : across A i = light A i * across A i := by
    unfold light
    split
    · rw [one_mul]
    next e =>
      have hz := (sum_eq_sum_iff_of_le low).mp net i (mem_univ _)
      simp [light,e] at hz
      rw [zero_mul]
      exact across_zero h i hz.symm
  have mx : ∑ i, mixed A i ≤ b := by
    rw [mixed_total h hr,sum_congr rfl (fun i _ => eq i)]
    exact across_total h hr
  exact ⟨by exact_mod_cast (show normE A ≤ 84 by omega),
    by exact_mod_cast (show normE A + walkE A - 90 ≤ 54 by omega)⟩

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem full_root : ∃ u, deg A u = 12 := by
  by_contra! no
  exact no_11_regular h (regular_of_le11 h fun i => by have := max12 h i; specialize no i; omega)
