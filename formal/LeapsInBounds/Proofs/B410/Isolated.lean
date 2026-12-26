module
public import LeapsInBounds.Proofs.B410.Spectral
public import LeapsInBounds.Proofs.B410.Cover11

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Gram
open Finset

variable {A : M} (h : Avoid A) (hr : ∀ i, deg A i = 11) {u t w v : V}

def Triple (A : M) (u t : V) := A u t = 1 ∧ E A u t = 3
def Far (A : M) (u t w : V) := A u w = 0 ∧ A t w = 0

include h hr

theorem flip_triple (p : Triple A u t) : Triple A t u :=
  ⟨(h.symm t u).trans p.1, (symmetric h hr t u).trans p.2⟩

theorem alone (p : Triple A u t) (i : V) (ne : i ≠ t) : E A u i = 0 := by
  have he := row hr u
  rw [← add_sum_erase _ _ (mem_univ t), p.2] at he
  have hb := single_le_sum (f := E A u) (fun j _ => deficit_nonnegative h u j)
    (mem_erase.mpr ⟨ne, mem_univ i⟩)
  have hn : 0 ≤ E A u i := deficit_nonnegative h _ _
  exact le_antisymm (hb.trans (by linarith only [he])) hn

theorem move_one (p : Triple A u t) {i j} (e : E A i j ≠ 0) : A u i = A t j := by
  have hn (k) : 0 ≤ E A k j := deficit_nonnegative h _ _
  have he := commute h hr u j
  rw [sum_eq_single_of_mem (f := fun k => E A u k * A k j) t (mem_univ _) (fun k _ hk => by rw [alone h hr p k hk, zero_mul]),
    p.2] at he
  have hh : ∀ k ∈ univ, 0 ≤ A u k * E A k j := by
    intro k _
    rcases h.binary u k with f | f <;> simp [f, hn]
  have hl := single_le_sum hh (mem_univ i)
  have hu := single_le_sum (s := univ) (f := fun k => E A k j - A u k * E A k j)
    (fun k _ => by rcases h.binary u k with f | f <;> simp [f, hn]) (mem_univ i)
  rw [sum_sub_distrib, sum_congr rfl (fun k _ => symmetric h hr k j), row hr, he] at hu
  rw [he] at hl
  have := hn i
  rcases h.binary u i with f | f <;> rw [f] at hu hl ⊢ <;> rcases h.binary t j with b | b <;> omega

theorem red_partner (w : V) : ∃ v, A w v = 1 ∧ E A w v ≠ 0 := by
  by_contra! h0
  obtain ⟨e,he⟩ := handshake_sub h (redSet A w)
  have eq (i) (hi : i ∈ redSet A w) : toSet A (redSet A w) i = 3 := by
    have a := (mem_filter.mp hi).2
    have b := h0 i a
    rw [red_sum h, red_common h w i a]
    unfold E at b
    omega
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, redSet_card h, hr] at he
  omega

omit hr in
theorem inner (i j : V) : (∑ k, A i k * A j k) = common A i j := by
  unfold common
  exact sum_congr rfl fun k _ => by rw [h.symm j k]

theorem disjoint_pair (p : Triple A u t) (i : V) : A u i + A t i ≤ 1 := by
  have a := p.2
  rw [formula hr, p.1, ite_eq_right (red_ne h p.1), ← card_redCommon h] at a
  by_contra! hh
  have b := h.binary u i
  have c := h.binary t i
  have e : i ∈ redCommon A u t := mem_redCommon.mpr ⟨by omega,by omega⟩
  have := card_pos.mpr ⟨i,e⟩
  omega

theorem far_sum (p : Triple A u t) (hw : Far A u t w) : ∑ k, A w k * (1 - A u k - A t k) = 1 := by
  have eq (a b) (p' : Triple A a b) (z : A a w = 0) (z' : A b w = 0) :
      common A w a = 5 := by
    have hu : w ≠ a := by rintro rfl; have := h.symm b w; have := p'.1; omega
    have ht : w ≠ b := by rintro rfl; have := p'.1; omega
    have he := (symmetric h hr w a).trans (alone h hr p' w ht)
    rw [formula hr, ite_eq_right hu, h.symm w a, z] at he
    omega
  simp only [mul_sub, mul_one, sum_sub_distrib, inner h, eq u t p hw.1 hw.2,
    eq t u (flip_triple h hr p) hw.2 hw.1]
  change deg A w - 5 - 5 = _
  rw [hr]; norm_num

theorem far_only (p : Triple A u t) (hw : Far A u t w) (hv : Far A u t v)
    (a : A w v = 1) {i} (hi : Far A u t i) (e : A w i = 1) : i = v := by
  by_contra ne
  let f (k) := A w k * (1 - A u k - A t k)
  have hh (k) (_ : k ∈ univ) : 0 ≤ f k := by
    have := disjoint_pair h hr p k
    unfold f
    rcases h.binary w k with b | b <;> rw [b] <;> omega
  have hs : f v + ∑ k ∈ univ.erase v, f k = 1 :=
    (add_sum_erase _ _ (mem_univ _)).trans (far_sum h hr p hw)
  have hl := single_le_sum (f := f) (s := univ.erase v) (fun k _ => hh k (mem_univ _))
    (mem_erase.mpr ⟨ne,mem_univ i⟩)
  have bv : f v = 1 := by simp [f,a,hv.1,hv.2]
  have bi : f i = 1 := by simp [f,e,hi.1,hi.2]
  omega

theorem far_pair (p : Triple A u t) (hw : Far A u t w) :
    ∃ v, Far A u t v ∧ Triple A w v := by
  obtain ⟨v,a,e⟩ := red_partner h hr w
  have hv : Far A u t v :=
    ⟨(move_one h hr (flip_triple h hr p) e).symm.trans hw.2, (move_one h hr p e).symm.trans hw.1⟩
  refine ⟨v,hv,a,?_⟩
  have hdef := formula hr w v
  rw [a, ite_eq_right (red_ne h a)] at hdef
  have cn := card_redCommon h w v
  by_cases zero : (redCommon A w v).card = 0
  · omega
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨wi,vi⟩ := mem_redCommon.mp hi
  have i0 : ¬Far A u t i := fun hi' => red_ne h vi (far_only h hr p hw hv a hi' wi).symm
  have one : A u i + A t i = 1 := by
    unfold Far at i0
    have := disjoint_pair h hr p i
    have := h.binary u i
    have := h.binary t i
    omega
  have iu : i ≠ u := by rintro rfl; have := h.symm w i; have := hw.1; omega
  have it : i ≠ t := by rintro rfl; have := h.symm w i; have := hw.2; omega
  have hu := alone h hr p i it
  have ht := alone h hr (flip_triple h hr p) i iu
  rw [formula hr, ite_eq_right iu.symm] at hu
  rw [formula hr, ite_eq_right it.symm] at ht
  -- In the twenty exclusive neighbors, i sees seven, while w and v each see ten.
  have point (k : V) (_ : k ∈ univ) :
      (A u k * A i k + A t k * A i k) - (A u k + A t k) + (A w k + A v k) -
        A w k * A v k + (if k = u then 1 - A i u else 0) + (if k = t then 1 - A i t else 0)
      ≤ A w k * A i k + A v k * A i k := by
    have uu := h.loopless u
    have tt := h.loopless t
    have ut := p.1
    have tu := (h.symm _ _).trans ut
    have wi' := (h.symm i w).trans wi
    have vi' := (h.symm i v).trans vi
    by_cases ku : k = u
    · subst k
      simp only [ite_true, ite_eq_right (red_ne h ut), uu, tu, h.symm w u, h.symm v u,
        hw.1,hv.1]; omega
    by_cases kt : k = t
    · subst k
      simp only [ite_true, ite_eq_right ku, tt, ut, h.symm w t, h.symm v t, hw.2,hv.2]; omega
    rw [ite_eq_right ku, ite_eq_right kt]
    by_cases f : Far A u t k
    · have hkw : A w k = 1 → A i k = 1 := fun r => (far_only h hr p hw hv a f r).symm ▸ vi'
      have hkv : A v k = 1 → A i k = 1 := fun r =>
        (far_only h hr p hv hw ((h.symm _ _).trans a) f r).symm ▸ wi'
      rw [f.1,f.2]
      rcases h.binary w k with b | b <;> rcases h.binary v k with c | c <;> rw [b,c] <;> omega
    have z : A u k + A t k = 1 := by
      unfold Far at f
      have := disjoint_pair h hr p k
      have := h.binary u k
      have := h.binary t k
      omega
    rw [← add_mul, z]
    rcases h.binary w k with b | b <;> rcases h.binary v k with c | c <;>
      rcases h.binary i k with d | d <;> rw [b,c,d] <;> decide
  have low := sum_le_sum point
  have reg (j) : (∑ k, A j k) = 11 := hr _
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, reg, inner h,
    h.symm i u, h.symm i t] at low
  have hn : 0 ≤ E A w v := deficit_nonnegative h _ _
  have := h.red_cap w i wi
  have := h.red_cap v i vi
  omega

theorem another (u t w v : V) : ∃ i, Far A u t i ∧ i ≠ w ∧ i ≠ v := by
  by_contra! no
  have hl (k) (_ : k ∈ univ) : (1 : ℤ) ≤ A u k + A t k +
      (if k = w then 1 else 0) + (if k = v then 1 else 0) := by
    specialize no k
    unfold Far at no
    have := h.binary u k
    have := h.binary t k
    by_cases hz : A u k = 0 ∧ A t k = 0
    · specialize no hz
      by_cases e : k = w
      · rw [ite_eq_left e]; split <;> omega
      rw [ite_eq_left (no e)]; split <;> omega
    split_ifs <;> omega
  have hsum := sum_le_sum hl
  have reg (j) : (∑ k, A j k) = 11 := hr _
  simp [sum_add_distrib,reg] at hsum

theorem partition_eq (p : Triple A u t) (hw : Far A u t w) (hv : Far A u t v)
    (q : Triple A w v) (i) :
    A w i + A v i + (if i = u then 1 else 0) + (if i = t then 1 else 0) =
    A u i + A t i + (if i = w then 1 else 0) + (if i = v then 1 else 0) := by
  have le (k : V) (_ : k ∈ univ) :
      A w k + A v k + (if k = u then 1 else 0) + (if k = t then 1 else 0) ≤
      A u k + A t k + (if k = w then 1 else 0) + (if k = v then 1 else 0) := by
    have a := h.binary u k
    have b := h.binary t k
    have c := h.binary w k
    have d := h.binary v k
    have e := disjoint_pair h hr q k
    by_cases ku : k = u
    · subst k
      rw [h.symm w u, h.symm v u, hw.1,hv.1,h.symm t u,p.1,ite_eq_right (red_ne h p.1)]
      split_ifs <;> omega
    by_cases kt : k = t
    · subst k
      rw [h.symm w t, h.symm v t, hw.2,hv.2,p.1,ite_eq_right ku]
      split_ifs <;> omega
    rw [ite_eq_right ku,ite_eq_right kt]
    have e1 : A u k = 0 → A t k = 0 → A w k = 1 → k = v :=
      fun z z' => far_only h hr p hw hv q.1 ⟨z,z'⟩
    have e2 : A u k = 0 → A t k = 0 → A v k = 1 → k = w :=
      fun z z' => far_only h hr p hv hw (flip_triple h hr q).1 ⟨z,z'⟩
    by_cases hz : A u k = 0 ∧ A t k = 0
    · specialize e1 hz.1 hz.2
      specialize e2 hz.1 hz.2
      rcases c with c | c
      · rcases d with d | d
        · split_ifs <;> omega
        rw [ite_eq_left (e2 d)]; split <;> omega
      rw [ite_eq_left (e1 c)]; split <;> omega
    split_ifs <;> omega
  have reg (j) : (∑ k, A j k) = 11 := hr _
  exact (sum_eq_sum_iff_of_le le).mp (by simp [sum_add_distrib,reg]) i (mem_univ i)

theorem transport {x y} (p : Triple A u t) (q : Triple A w v) (r : Triple A x y) :
    ∑ i, A u i * A w i * A x i = ∑ i, A t i * A v i * A y i := by
  have point (i j) : A u i * A w i * A x i * E A i j =
      A t j * A v j * A y j * E A j i := by
    rw [symmetric h hr j i]
    by_cases e : E A i j = 0
    · simp [e]
    rw [move_one h hr p e, move_one h hr q e, move_one h hr r e]
  have eq := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => point i j))
  rw [sum_comm (f := fun i j => A t j * A v j * A y j * E A j i)] at eq
  simp only [← mul_sum, row hr, ← sum_mul] at eq
  exact mul_right_cancel₀ (by decide : (3 : ℤ) ≠ 0) eq

theorem no_triple (p : Triple A u t) : False := by
  obtain ⟨w, hw, _, _⟩ := another h hr u t u t
  obtain ⟨v,hv,q⟩ := far_pair h hr p hw
  obtain ⟨x,hx,xw,xv⟩ := another h hr u t w v
  obtain ⟨y,hy,r⟩ := far_pair h hr p hx
  have wx : A w x = 0 := (h.binary w x).resolve_right (fun a =>
    xv (far_only h hr p hw hv q.1 hx a))
  have aw (k : V) (hk : k ≠ u) (ht : k ≠ t) (ek : A u k + A t k = 1) :
      A w k + A v k = 1 := by
    have eq := partition_eq h hr p hw hv q k
    have := disjoint_pair h hr q k
    rw [ite_eq_right hk, ite_eq_right ht, ek] at eq
    split_ifs at eq <;> omega
  have point (k : V) (_ : k ∈ univ) :
      A u k * A w k * A x k + A t k * A v k * A y k =
      A w k * A x k + A t k - A t k * A w k - A t k * A x k - (if k = u then 1 else 0) := by
    by_cases ku : k = u
    · subst k
      simp [h.loopless, h.symm w u, h.symm x u, h.symm t u, h.symm v u, h.symm y u,
        p.1,hw.1,hx.1,hv.1,hy.1]
    rw [ite_eq_right ku]
    by_cases kt : k = t
    · subst k
      simp [h.loopless, h.symm w t, h.symm x t, hw.2,hx.2]
    by_cases f : Far A u t k
    · rw [f.1,f.2]
      rcases h.binary w k with e | e
      · simp [e]
      have kv := far_only h hr p hw hv q.1 f e
      have ex : A x k = 0 := (h.binary x k).resolve_right (fun b =>
        xw (far_only h hr p hv hw (flip_triple h hr q).1 hx
          (by rw [h.symm]; rwa [← kv])))
      simp [ex]
    have z : A u k + A t k = 1 := by
      unfold Far at f
      have := disjoint_pair h hr p k
      have := h.binary u k
      have := h.binary t k
      omega
    have z' : A x k + A y k = 1 := by
      have eq := partition_eq h hr p hx hy r k
      have := disjoint_pair h hr r k
      rw [ite_eq_right ku, ite_eq_right kt, z] at eq
      split_ifs at eq <;> omega
    rw [show A v k = 1 - A w k by have := aw k ku kt z; omega,
      show A y k = 1 - A x k by omega, show A u k = 1 - A t k by omega]
    ring
  have common5 {a b c} (ab : Triple A a b) (ac : A a c = 0) (ca : c ≠ a) (cb : c ≠ b) :
      common A a c = 5 := by
    have e := alone h hr ab c cb
    rw [formula hr, ac, ite_eq_right ca.symm] at e
    omega
  have tw := common5 (flip_triple h hr p) hw.2
    (by rintro rfl; have := hw.1; have := p.1; omega)
    (by rintro rfl; have := hw.2; have := (flip_triple h hr p).1; omega)
  have tx := common5 (flip_triple h hr p) hx.2
    (by rintro rfl; have := hx.1; have := p.1; omega)
    (by rintro rfl; have := hx.2; have := (flip_triple h hr p).1; omega)
  have eq := sum_congr rfl point
  have reg : (∑ k, A t k) = 11 := hr _
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, reg, inner h,
    common5 q wx xw xv, tw, tx, transport h hr p q r] at eq
  omega

end Gram

namespace Gram
open Finset

def GoodAt (A : M) (u : V) :=
  (∀ i, A u i = 1 → ∀ j, A u j = 1 → A i j = 1 → E A i j = 0) ∧
  (∀ i, A u i = 1 → E A u i ≠ 0 → mass A u i ≤ 1)

variable {A : M} (h : Avoid A) (hr : ∀ i, deg A i = 11)
include h hr

theorem mass_flip (u i : V) : mass A u i = ∑ j, E A u j * A i j := by
  rw [mass, sum_congr rfl (fun j _ => congrArg (E A i j * ·) (h.symm u j)), ← commute h hr i u]
  exact sum_congr rfl fun j _ => by rw [symmetric h hr j u, mul_comm]

theorem red_le_one {u t} (a : A u t = 1) : E A u t ≤ 1 := by
  have he := formula hr u t
  rw [a,ite_eq_right (red_ne h a),← card_redCommon h] at he
  have h3 : E A u t ≠ 3 := fun e => no_triple h hr ⟨a,e⟩
  by_contra! h2
  have hc : (redCommon A u t).card = 1 := by omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  obtain ⟨ui,ti⟩ := mem_redCommon.mp (show i ∈ redCommon A u t by simp [hi])
  have lower (x y) (xy : 2 ≤ E A x y) (yi : A y i = 1) : 2 ≤ mass A x i := by
    rw [mass_flip h hr]
    have hn (k) (_ : k ∈ univ) : 0 ≤ E A x k * A i k := by
      have hk : 0 ≤ E A x k := deficit_nonnegative h _ _
      rcases h.binary i k with e | e <;> simp [e,hk]
    have := single_le_sum hn (mem_univ y)
    rw [h.symm i y, yi, mul_one] at this
    exact xy.trans this
  have hu := lower u t h2 ti
  have ht := lower t u (by rw [symmetric h hr]; exact h2) ui
  have ub : mass A u i + mass A t i ≤ ∑ j, E A i j := by
    rw [mass, mass, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hj : 0 ≤ E A i j := deficit_nonnegative h _ _
    rcases h.binary u j with x | x <;> rcases h.binary t j with y | y <;> rw [x,y]
    · omega
    · omega
    · omega
    have hz : j ∈ redCommon A u t := mem_redCommon.mpr ⟨x,y⟩
    rw [hi, mem_singleton] at hz
    subst j
    simp [E,deficit_diag h]
  rw [row hr] at ub
  omega

theorem red_total (u) : redE A u = 33 - ∑ i ∈ redSet A u, toSet A (redSet A u) i := by
  have eq : redE A u = ∑ i ∈ redSet A u, (3 - toSet A (redSet A u) i) := by
    rw [redE, redSet, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases h.binary u i with a | a
    · simp [a]
    rw [ite_eq_left a, a, mul_one]
    change E A u i = 3 - toSet A (redSet A u) i
    rw [red_sum h, red_common h u i a]
    unfold E; ring
  rw [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, redSet_card h, hr]
  norm_num

theorem kinds (u) : redE A u = 1 ∨ redE A u = 3 := by
  have le : redE A u ≤ ∑ i, E A u i := by
    apply sum_le_sum
    intro i _
    rcases h.binary u i with a | a
    · rw [a,mul_zero]; exact deficit_nonnegative h _ _
    rw [a,mul_one]
  rw [row hr] at le
  have hn : 0 ≤ redE A u := sum_nonneg fun i _ =>
    mul_nonneg (deficit_nonnegative h _ _) (by rcases h.binary u i with e | e <;> omega)
  obtain ⟨k,hk⟩ := handshake_sub h (redSet A u)
  have ho := red_total h hr u
  rw [hk] at ho
  omega

theorem at_shape (u) (hu : redE A u = 3) :
    ∃ (i : ℕ) (_ : i < 41) (t : Root A 11 u), Regular t ∧ Generate.full t = graph11 i := by
  have hed : ∑ i ∈ redSet A u, toSet A (redSet A u) i = 30 := by
    have := red_total h hr u; omega
  obtain ⟨a, ha⟩ := Generate.cover11 h hr hed (Catalog.verify catalog11 11) (by
    rintro k (rfl | rfl | rfl)
    · exact profile8_checked
    · exact profile9_checked
    · exact profile10_checked)
  obtain ⟨i, hi, z, hz⟩ := Catalog.verify_sound a ha
  change Generate.full z = graph11 i at hz
  refine ⟨i, ?_, z, ⟨hr,hed⟩, hz⟩
  by_contra! hbad
  have hp := pass11_checked i hbad hi
  unfold pass11 at hp
  rw [← hz] at hp
  split at hp
  · exact Dual.sound z (by decide) (dual_full z hp)
  · exact (W17.sound z _ _ (by omega)).not_gt (of_decide_eq_true hp)
