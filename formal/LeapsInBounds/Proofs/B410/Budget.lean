module
public import LeapsInBounds.Proofs.B410.Graphs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem cross_sum (R B : Finset V) :
    ∑ i ∈ R, toSet A B i = ∑ w ∈ B, toSet A R w := by
  unfold toSet
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => h.symm i w

def loss (A : M) (i : V) := 12 - deg A i
def totalLoss (A : M) := ∑ i, loss A i
def nearLoss (A : M) (i : V) := ∑ j, A i j * loss A j

theorem loss_budget :
    2 * totalLoss A + ∑ j, (loss A j ^ 2 - loss A j) ≤ 74 := by
  have pt (j) : beta 28 3 9 (deg A j) = 9 - 6 * loss A j - 3 * (loss A j ^ 2 - loss A j) := by
    unfold beta loss
    push_cast
    ring
  have e := sum_le_sum (s := univ) (fun i _ => positiveDeficit h i)
  rw [global_deficit_sum 3 9 h.symm] at e
  simp only [pt,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  rw [sum_sub_distrib]
  change 28 * (1 : ℤ) ≤ 28 * 9 - 6 * totalLoss A - 3 * ((∑ i : V, loss A i ^ 2) - totalLoss A) at e
  change 2 * totalLoss A + ((∑ i : V, loss A i ^ 2) - totalLoss A) ≤ 74
  omega

theorem loss_local (i) :
    totalLoss A + loss A i ^ 2 - loss A i ≤ 8 + 2 * nearLoss A i := by
  have hd := positiveDeficit h i
  rw [deficit_row_sum] at hd
  unfold totalLoss nearLoss loss
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub,← sum_mul]
  rw [show (∑ j, A i j) = deg A i from rfl]
  push_cast at *
  linarith

theorem loss_floor (i) : loss A i ^ 2 + loss A i ≤ totalLoss A + 8 := by
  have hi : nearLoss A i ≤ ∑ j, (loss A j - if j = i then loss A i else 0) := by
    apply sum_le_sum
    intro j _
    have hj : 0 ≤ loss A j := sub_nonneg.mpr (max12 h j)
    by_cases e : j = i
    · subst j; simp [h.loopless]
    rcases h.binary i j with r | r <;> simp [e,r,hj]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ i)] at hi
  change nearLoss A i ≤ totalLoss A - loss A i at hi
  have := loss_local h i
  omega

theorem loss_pair {i j : V} (ne : i ≠ j) : loss A i + loss A j ≤ 8 := by
  have pt (v) : 0 ≤ loss A v ^ 2 - loss A v := by nlinarith [convex_k (loss A v) 0]
  have sub := sum_le_sum_of_subset_of_nonneg (f := fun v => loss A v ^ 2 - loss A v)
    (subset_univ ({i,j} : Finset V)) (fun v _ _ => pt v)
  rw [sum_insert (by simp [ne]),sum_singleton] at sub
  by_contra! h9
  have big : 22 ≤ totalLoss A := by
    by_cases hi : 5 ≤ loss A i
    · nlinarith [loss_floor h i]
    nlinarith [loss_floor h j]
  have hi : 8 * loss A i - 20 ≤ loss A i ^ 2 - loss A i := by nlinarith [convex_k (loss A i) 4]
  have hj : 8 * loss A j - 20 ≤ loss A j ^ 2 - loss A j := by nlinarith [convex_k (loss A j) 4]
  have := loss_budget h
  omega

theorem min7 (i) : 7 ≤ deg A i := by
  have pt (v) (_ : v ∈ univ) : 0 ≤ loss A v ^ 2 - loss A v := by nlinarith [convex_k (loss A v) 0]
  have bound := single_le_sum pt (mem_univ i)
  have lo : loss A i ≤ 5 := by nlinarith [loss_budget h,loss_floor h i]
  unfold loss at lo
  omega

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem joint_lower {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (i j) : A i x * A j x + A i y * A j y ≤ commonIn A s i j := by
  have sub : ({x,y} : Finset V) ⊆ s := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have low := sum_le_sum_of_subset_of_nonneg (f := fun z => A i z * A j z) sub
    (fun z _ _ => mul_nonneg (Gram.Apos h _ _) (Gram.Apos h _ _))
  rwa [sum_insert (by simp [ne]),sum_singleton] at low

theorem no_four12 {u a b c d} (du : deg A u = 12)
    (ma : a ∈ redSet A u) (mb : b ∈ redSet A u)
    (mc : c ∈ redSet A u) (md : d ∈ redSet A u)
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : A a b = 1) (bc : A b c = 1) (cd : A c d = 1) (da : A d a = 1) : False := by
  let R := redSet A u
  let B := blueSet A u
  have cb : (B.card : ℤ) = 15 := by unfold B; rw [blueSet_card h,du]; decide
  have side {i j k l} (mi : i ∈ R) (mj : j ∈ R) (mk : k ∈ R) (ml : l ∈ R)
      (ij : A i j = 1) (jk : A j k = 1) (li : A l i = 1) (kl : A k l = 1) :
      commonIn A B i j ≤ 2 - A i k - A j l := by
    have low := joint_lower h mk ml (red_ne h kl) i j
    rw [jk,h.symm i l,li,mul_one,one_mul] at low
    change A i k + A j l ≤ commonIn A (redSet A u) i j at low
    have hi := commonIn_blue_red_le h u mi mj ij
    unfold B; omega
  have out (i) (mi : i ∈ R) : 8 - loss A i ≤ toSet A B i := by
    have row : deg A i = 1 + common A u i + toSet A B i := by
      rw [deg,split_univ h u,h.symm i u,(mem_filter.mp mi).2,← red_sum h]; rfl
    have := h.red_cap _ _ (mem_filter.mp mi).2
    unfold loss; omega
  have diag {i j k l} (mi : i ∈ R) (mj : j ∈ R) (mk : k ∈ R) (ml : l ∈ R)
      (ik : i ≠ k) (jl : j ≠ l) (ij : A i j = 1) (jk : A j k = 1)
      (kl : A k l = 1) (li : A l i = 1) : blueIn A B i k ≤ 3 + 4 * A i k := by
    have low := joint_lower h mj ml jl i k
    rw [ij,h.symm k j,jk,h.symm i l,li,kl] at low
    change 1 * 1 + 1 * 1 ≤ commonIn A (redSet A u) i k at low
    rcases h.binary i k with f | f
    · have hi := blueIn_blue_le h u mi mk ik f
      rw [red_sum h,red_sum h,du] at hi
      have := h.red_cap _ _ (mem_filter.mp mi).2
      have := h.red_cap _ _ (mem_filter.mp mk).2
      unfold B; omega
    have hi := commonIn_blue_red_le h u mi mk f
    have := loss_pair h ik
    have := out i mi
    have := out k mk
    rw [blueIn_expand,cb]
    change commonIn A B i k ≤ _ at hi
    omega
  have t1 := side ma mb mc md ab bc da cd
  have t2 := side mb mc md ma bc cd ab da
  have t3 := side mc md ma mb cd da bc ab
  have t4 := side md ma mb mc da ab cd bc
  rw [h.symm c a] at t2 t3
  rw [h.symm d b] at t3 t4
  have d1 := diag ma mb mc md ac bd ab bc cd da
  have d2 := diag mb mc md ma bd ac.symm bc cd da ab
  have bound : 15 ≤ commonIn A B a b + commonIn A B b c + commonIn A B c d + commonIn A B d a
      + blueIn A B a c + blueIn A B b d := by
    rw [← cb]
    conv => lhs; rw [← mul_one (B.card : ℤ),← nsmul_eq_mul,← sum_const]
    unfold commonIn blueIn
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    rcases h.binary a w with x | x <;> rcases h.binary b w with y | y <;>
      rcases h.binary c w with z | z <;> rcases h.binary d w with t | t <;>
      rw [x,y,z,t] <;> decide
  omega

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem row_six {u} (du : deg A u = 12) :
    0 ≤ ∑ v ∈ redSet A u, W 10 28 12 6 (common A u v) (deg A v) := by
  simpa only [du] using rooted_row h u 6

theorem isolated_bound {u} (du : deg A u = 12) :
    (∑ i ∈ redSet A u, if common A u i = 0 then (1 : ℤ) else 0) ≤ 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨mi,ci⟩ := mem_filter.mp hi
  obtain ⟨mj,cj⟩ := mem_filter.mp hj
  by_contra ne
  rcases h.binary i j with ij | ij
  · have g := blueIn_blue_le h u mi mj ne ij
    rw [du,red_sum h,red_sum h,ci,cj] at g
    have b : 0 ≤ blueIn A (blueSet A u) i j :=
      sum_nonneg fun k _ => mul_nonneg (by rcases h.binary i k with e | e <;> omega)
        (by rcases h.binary j k with e | e <;> omega)
    have r : 0 ≤ commonIn A (redSet A u) i j :=
      sum_nonneg fun k _ => mul_nonneg (Gram.Apos h _ _) (Gram.Apos h _ _)
    omega
  have hit : j ∈ redCommon A u i := mem_redCommon.mpr ⟨(mem_filter.mp mj).2,ij⟩
  have := card_pos.mpr ⟨_,hit⟩
  rw [← card_redCommon h] at ci
  omega

theorem fifteen12 {u} (du : deg A u = 12) :
    30 ≤ ∑ v ∈ redSet A u, toSet A (redSet A u) v := by
  let R := redSet A u
  let q := common A u
  let f (i) := W 10 28 12 6 (q i) (deg A i)
  let L := R.filter fun i => q i = 1
  let t (i) := if q i = 1 then (1 : ℤ) else 0
  let z (i) := if q i = 0 then (1 : ℤ) else 0
  let cost (i) := (5 - q i) * loss A i
  have cr : (R.card : ℤ) = 12 := (redSet_card h u).trans du
  have pos i : 0 ≤ loss A i := sub_nonneg.mpr (max12 h i)
  have cq (i) (mi : i ∈ R) : 0 ≤ q i ∧ q i ≤ 3 :=
    ⟨by rw [show q i = common A u i from rfl,← card_redCommon h]; omega,
      h.red_cap _ _ (mem_filter.mp mi).2⟩
  have eq (i) (_ : i ∈ R) : toSet A R i = q i := red_sum h u i
  obtain ⟨k,hk⟩ := handshake_sub h R
  change 30 ≤ ∑ i ∈ R, toSet A R i
  rw [sum_congr rfl eq] at hk ⊢
  by_contra! hlt
  have small : ∑ i ∈ R, q i ≤ 28 := hk.trans_le (by omega)
  have hw : 0 ≤ ∑ i ∈ R, f i := row_six h du
  have bound : ∑ i ∈ R, cost i ≤ 11 := by
    have pt (i) (mi : i ∈ R) : f i ≤ 54 - 48 * (3 - q i) - 24 * cost i := by
      obtain ⟨a,b⟩ := cq i mi
      unfold f W cost loss
      interval_cases q i <;> norm_num <;> omega
    have hs := sum_le_sum pt
    simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cr] at hs
    omega
  have sub (S : Finset V) (hs : S ⊆ R) : ∑ v ∈ S, cost v ≤ 11 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun i mi _ => mul_nonneg
      (by have := (cq i mi).2; omega : 0 ≤ 5 - q i) (pos i))).trans bound
  have free (i) (mi : i ∈ R) (a) (ma : a ∈ redCommon A u i)
      (b) (mb : b ∈ redCommon A u i) : A a b = 0 := by
    rcases h.binary a b with e | e
    · exact e
    obtain ⟨ua,ia⟩ := mem_redCommon.mp ma
    obtain ⟨ub,ib⟩ := mem_redCommon.mp mb
    have k4 := k4_sum h (mem_filter.mp mi).2 ua ub ia ib e
    have ra : a ∈ R := mem_filter.mpr ⟨mem_univ _,ua⟩
    have rb : b ∈ R := mem_filter.mpr ⟨mem_univ _,ub⟩
    have le := sub {i,a,b} (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mi,ra,rb⟩)
    rw [sum_insert (by simp [red_ne h ia,red_ne h ib]),sum_insert (by simp [red_ne h e]),
      sum_singleton] at le
    have low (v) (mv : v ∈ R) : 2 * loss A v ≤ cost v := mul_le_mul_of_nonneg_right
      (by have := (cq v mv).2; omega) (pos v)
    have := low i mi
    have := low a ra
    have := low b rb
    unfold loss at *
    omega
  have leaves (i) : toSet A L i = ((redCommon A u i).filter fun j => q j = 1).card := by
    have e : ((redCommon A u i).filter fun j => q j = 1) = L.filter fun j => A i j = 1 := by
      ext; simp [L,R,redSet,and_assoc,and_left_comm,and_comm]
    rw [e,toSet,card_filter]
    push_cast
    exact sum_congr rfl fun j _ => by rcases h.binary i j with f | f <;> simp [f]
  have pay (i) (mi : i ∈ R) :
      f i ≤ 54 - 90 * (3 - q i) + 54 * z i + 64 * (t i - toSet A L i) := by
    let P := redCommon A u i
    let K := P.filter fun j => q j = 1
    have ui := (mem_filter.mp mi).2
    have cp : (P.card : ℤ) = q i := card_redCommon h u i
    have ck : K.card ≤ P.card := card_filter_le _ _
    have li : toSet A L i = K.card := leaves i
    have pair {a b} (ma : a ∈ P) (mb : b ∈ P) (ne : a ≠ b) :
        9 ≤ loss A i + q i + q a + q b := by
      obtain ⟨ua,ia⟩ := mem_redCommon.mp ma
      obtain ⟨ub,ib⟩ := mem_redCommon.mp mb
      have := two_page_bound h ui ua ub ia ib (free i mi a ma b mb) ne
      unfold loss q
      omega
    have need (a) (ma : a ∈ P) (big : 2 ≤ q i) : 6 ≤ loss A i + q i + q a := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (P.erase a).card by rw [card_erase_of_mem ma]; omega)
      obtain ⟨ne,mb⟩ := mem_erase.mp hb
      have := pair ma mb ne.symm
      have rb : b ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_redCommon.mp mb).1⟩
      have := (cq b rb).2
      omega
    have two : q i = 2 → 1 ≤ loss A i := by
      intro c
      obtain ⟨a,ma⟩ := card_pos.mp (show 0 < P.card by omega)
      have := need a ma (by omega)
      have ra : a ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_redCommon.mp ma).1⟩
      have := (cq a ra).2
      omega
    have one : 0 < K.card → 2 ≤ q i ∧ 5 ≤ loss A i + q i := by
      intro c
      obtain ⟨a,ma⟩ := card_pos.mp c
      obtain ⟨pa,ca⟩ := mem_filter.mp ma
      have big : 2 ≤ q i := by
        by_contra! fe
        have ci : q i = 1 := by omega
        obtain ⟨ua,ia⟩ := mem_redCommon.mp pa
        have ra : a ∈ R := mem_filter.mpr ⟨mem_univ _,ua⟩
        have le := sub {i,a} (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mi,ra⟩)
        rw [sum_insert (by simp [red_ne h ia]),sum_singleton] at le
        simp only [cost,ci,ca] at le
        have tr := tri_sum h u i a
        have c3 := h.red_cap _ _ ia
        unfold q at ci ca
        unfold loss at le
        omega
      exact ⟨big,by have := need a pa big; omega⟩
    have many : 1 < K.card → 7 ≤ loss A i + q i := by
      intro c
      obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp c
      obtain ⟨pa,ca⟩ := mem_filter.mp ma
      obtain ⟨pb,cb⟩ := mem_filter.mp mb
      have := pair pa pb ne
      omega
    have := pos i
    obtain ⟨a,b⟩ := cq i mi
    unfold loss at two one many this
    unfold f W t z
    interval_cases q i <;> norm_num <;> omega
  have transfer : ∑ i ∈ R, toSet A L i = ∑ i ∈ R, t i := by
    rw [cross_sum h]
    have cl (i) (mi : i ∈ L) : toSet A R i = 1 :=
      (eq i (mem_filter.mp mi).1).trans (mem_filter.mp mi).2
    rw [sum_congr rfl cl]
    unfold t L
    rw [sum_filter]
  have zz : ∑ i ∈ R, z i ≤ 1 := isolated_bound h du
  have hs := sum_le_sum pay
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cr,transfer] at hs
  omega

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem diamond12 {u i a b} (du : deg A u = 12) (di : deg A i = 12)
    (ui : A u i = 1) (ha : a ∈ redCommon A u i) (hb : b ∈ redCommon A u i)
    (ne : a ≠ b) (ab : A a b = 0) :
    common A u i = 3 ∧ common A u a = 3 ∧ common A u b = 3 ∧
    common A a b = deg A a + deg A b - 17 ∧
    ∀ w, w ≠ u → w ≠ i → 1 ≤ A u w + A i w + A a w + A b w ∧
      A u w + A i w + A a w + A b w ≤ 2 := by
  obtain ⟨ua,ia⟩ := mem_redCommon.mp ha
  obtain ⟨ub,ib⟩ := mem_redCommon.mp hb
  let f (w) : ℤ := (if w = u then 1 else 0) + (if w = i then 1 else 0)
  have point (w) (m : w ∈ univ) : f w ≤ k4g A u i a b w := pages h ui ua ub ia ib w m
  have sf : ∑ w, f w = 2 := by simp [f,sum_add_distrib]
  have sg := slack_sum h u i a b
  have q := sum_le_sum point
  have c1 := h.red_cap _ _ ui
  have c2 := h.red_cap _ _ ua
  have c3 := h.red_cap _ _ ub
  have c4 := h.red_cap _ _ ia
  have c5 := h.red_cap _ _ ib
  have c6 := cap_blue 10 h ne ab
  norm_num at c6
  have eq := (sum_eq_sum_iff_of_le point).mp (by omega)
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro w wu wi
  have ew := eq w (mem_univ _)
  simp only [f,wu,wi,↓reduceIte,k4g] at ew
  rcases h.binary u w with x | x <;> rcases h.binary i w with y | y <;>
    rcases h.binary a w with z | z <;> rcases h.binary b w with t | t <;>
    rw [x,y,z,t] at ew ⊢ <;> norm_num at ew <;> norm_num
