module
public import LeapsInBounds.Proofs.B410.Budget

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset

variable {A : M} (h : Avoid A)
include h

def Trio (A : M) (u : V) (S : Finset V) := S ⊆ redSet A u ∧ S.card = 3 ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y = 1

variable {u : V} {S T : Finset V}

theorem trios_disjoint (du : deg A u = 12) (s : Trio A u S) (t : Trio A u T)
    (diff : S ≠ T) : Disjoint S T := by
  by_contra clash
  obtain ⟨i,si,ti⟩ := not_disjoint_iff.mp clash
  have sub : S ∪ T ⊆ insert i (redCommon A u i) := by
    intro x hx
    by_cases ne : x = i
    · simp [ne]
    apply mem_insert_of_mem
    apply mem_redCommon.mpr
    rcases mem_union.mp hx with sx | tx
    · exact ⟨(mem_filter.mp (s.1 sx)).2,s.2.2 i si x sx (Ne.symm ne)⟩
    exact ⟨(mem_filter.mp (t.1 tx)).2,t.2.2 i ti x tx (Ne.symm ne)⟩
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  have size := card_union_add_card_inter S T
  have eq := s.2.1
  have et := t.2.1
  have degi := (card_redCommon h u i).trans_le (h.red_cap _ _ (mem_filter.mp (s.1 si)).2)
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < (S ∩ T).card by omega)
  obtain ⟨sa,ta⟩ := mem_inter.mp ma
  obtain ⟨sb,tb⟩ := mem_inter.mp mb
  obtain ⟨c,sc,nc⟩ := not_subset.mp (show ¬ S ⊆ T from fun e => diff (eq_of_subset_of_card_le e (by omega)))
  obtain ⟨d,td,nd⟩ := not_subset.mp (show ¬ T ⊆ S from fun e => diff (eq_of_subset_of_card_le e (by omega)).symm)
  exact no_four12 h du (s.1 sa) (s.1 sc) (s.1 sb) (t.1 td) ab (by rintro rfl; contradiction)
    (s.2.2 a sa c sc (by rintro rfl; contradiction)) (s.2.2 c sc b sb (by rintro rfl; contradiction))
    (t.2.2 b tb d td (by rintro rfl; contradiction)) (t.2.2 d td a ta (by rintro rfl; contradiction))

theorem trio_sum (du : deg A u = 12) (f : V → ℤ)
    (solo : ∀ i ∈ redSet A u, f i < 0 → ∃ S, Trio A u S ∧ i ∈ S)
    (block : ∀ S, Trio A u S → 0 ≤ ∑ i ∈ S, f i) :
    0 ≤ ∑ i ∈ redSet A u, f i := by
  suffices aux : ∀ U : Finset V, U ⊆ redSet A u → (∀ S, Trio A u S → ∀ i ∈ S, i ∈ U → S ⊆ U) →
      0 ≤ ∑ i ∈ U, f i from aux _ (Subset.refl _) (fun _ s _ _ _ => s.1)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro sub cl
    by_cases ok : ∀ i ∈ U, 0 ≤ f i
    · exact sum_nonneg ok
    push Not at ok
    obtain ⟨i,hi,neg⟩ := ok
    obtain ⟨S,s,si⟩ := solo i (sub hi) neg
    have le := cl S s i si hi
    have strict : U \ S ⊂ U := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hi)).2 si⟩
    have low : 0 ≤ ∑ j ∈ U \ S, f j := by
      apply ih _ strict (sdiff_subset.trans sub)
      intro T t j tj hj x tx
      obtain ⟨uj,nj⟩ := mem_sdiff.mp hj
      have ne : S ≠ T := by rintro rfl; contradiction
      exact mem_sdiff.mpr ⟨cl T t j tj uj tx,fun sx =>
        disjoint_left.mp (trios_disjoint h du s t ne) sx tx⟩
    rw [← sum_sdiff le]
    exact add_nonneg low (block S s)

theorem trio_mem {i a b} (mi : i ∈ redSet A u) (ma : a ∈ redCommon A u i)
    (mb : b ∈ redCommon A u i) (ab : A a b = 1) :
    ∃ S, Trio A u S ∧ i ∈ S := by
  obtain ⟨ua,ia⟩ := mem_redCommon.mp ma
  obtain ⟨ub,ib⟩ := mem_redCommon.mp mb
  refine ⟨{i,a,b},⟨?_,?_,?_⟩,by simp⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mi,mem_filter.mpr ⟨mem_univ _,ua⟩,mem_filter.mpr ⟨mem_univ _,ub⟩⟩
  · exact card_eq_three.mpr ⟨i,a,b,red_ne h ia,red_ne h ib,red_ne h ab,rfl⟩
  intro x hx y hy ne
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | rwa [h.symm]

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

def layer (A : M) (u : V) (q : ℤ) := (redSet A u).filter fun i => common A u i = q

theorem layer_count (u i : V) (q) :
    toSet A (layer A u q) i = ((redCommon A u i).filter fun j => common A u j = q).card := by
  have e : ((redCommon A u i).filter fun j => common A u j = q) =
      (layer A u q).filter fun j => A i j = 1 := by
    ext; simp [layer,redSet,and_assoc,and_left_comm,and_comm]
  rw [e,toSet,card_filter]
  push_cast
  exact sum_congr rfl fun j _ => by rcases h.binary i j with f | f <;> simp [f]

theorem two_price {u} (du : deg A u = 12) :
    5 * ((layer A u 2).card : ℤ) ≤ ∑ i ∈ redSet A u, (5 - common A u i) * loss A i := by
  let R := redSet A u
  let q := common A u
  let f (i) := (5 - q i) * loss A i
  let g (i) := f i + (if q i = 2 then toSet A (layer A u 3) i - 5 else 0)
    - (if q i = 3 then toSet A (layer A u 2) i else 0)
  have cq (i) (mi : i ∈ R) : 0 ≤ q i ∧ q i ≤ 3 :=
    ⟨by rw [show q i = common A u i from rfl,← card_redCommon h]; omega,
      h.red_cap _ _ (mem_filter.mp mi).2⟩
  have solo (i) (mi : i ∈ R) (neg : g i < 0) : ∃ S, Trio A u S ∧ i ∈ S := by
    by_contra no
    let P := redCommon A u i
    have cp : (P.card : ℤ) = q i := card_redCommon h u i
    have ub (a) (ma : a ∈ P) : q a ≤ 3 := h.red_cap _ _ (mem_redCommon.mp ma).1
    have pair {a b} (ma : a ∈ P) (mb : b ∈ P) (ne : a ≠ b) :
        9 ≤ loss A i + q i + q a + q b := by
      have ab : A a b = 0 := (h.binary a b).resolve_right (fun e => no (trio_mem h mi ma mb e))
      obtain ⟨ua,ia⟩ := mem_redCommon.mp ma
      obtain ⟨ub',ib⟩ := mem_redCommon.mp mb
      have := two_page_bound h (mem_filter.mp mi).2 ua ub' ia ib ab ne
      unfold loss q
      omega
    have nn : 0 ≤ loss A i := sub_nonneg.mpr (max12 h i)
    obtain ⟨lo,hi⟩ := cq i mi
    unfold g f at neg
    by_cases c2 : q i = 2
    · obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (show P.card = 2 by omega)
      have ma : a ∈ P := by simp [e]
      have mb : b ∈ P := by simp [e]
      have p := pair ma mb ab
      have := ub a ma
      have := ub b mb
      simp only [c2,layer_count h,↓reduceIte,show (2 : ℤ) ≠ 3 by decide] at neg
      have both : q a = 3 ∧ q b = 3 := by omega
      change (5 - 2) * loss A i + (((P.filter fun j => q j = 3).card : ℤ) - 5) - 0 < 0 at neg
      rw [filter_true_of_mem (by intro j hj; rw [e] at hj; simp at hj; rcases hj with rfl | rfl <;> simp [both])] at neg
      omega
    by_cases c3 : q i = 3
    · simp only [c3,layer_count h,↓reduceIte,show (3 : ℤ) ≠ 2 by decide] at neg
      let S := P.filter fun j => q j = 2
      change (5 - 3) * loss A i + 0 - (S.card : ℤ) < 0 at neg
      have sub : S ⊆ P := filter_subset _ _
      have size := card_le_card sub
      obtain ⟨a,ma⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨pa,ca⟩ := mem_filter.mp ma
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (P.erase a).card by rw [card_erase_of_mem pa]; omega)
      obtain ⟨ne,pb⟩ := mem_erase.mp hb
      have := ub b pb
      have := pair pa pb ne.symm
      have full := eq_of_subset_of_card_le sub (by omega)
      have cb : q b = 2 := (mem_filter.mp (show b ∈ S by rwa [full])).2
      omega
    have := mul_nonneg (by omega : 0 ≤ 5 - q i) nn
    simp [c2,c3] at neg
    omega
  have lower (i) (mi : i ∈ R) : 2 * loss A i - 5 + min 2 (loss A i) ≤ g i := by
    have h1 := layer_count h u i 2
    have h2 := layer_count h u i 3
    have le : toSet A (layer A u 2) i ≤ q i := by
      rw [h1,show q i = common A u i from rfl,← card_redCommon h]
      exact_mod_cast card_filter_le _ _
    have nn : 0 ≤ loss A i := sub_nonneg.mpr (max12 h i)
    obtain ⟨a,b⟩ := cq i mi
    unfold g f
    interval_cases q i <;> norm_num <;> omega
  have block (S) (s : Trio A u S) : 0 ≤ ∑ i ∈ S, g i := by
    obtain ⟨i,j,k,ij,ik,jk,hs⟩ := card_eq_three.mp s.2.1
    have mi := s.1 (show i ∈ S by simp [hs])
    have mj := s.1 (show j ∈ S by simp [hs])
    have mk := s.1 (show k ∈ S by simp [hs])
    have edge {a b} (ma : a ∈ S) (mb : b ∈ S) (ne : a ≠ b) := s.2.2 _ ma _ mb ne
    have k4 := k4_sum h (mem_filter.mp mi).2 (mem_filter.mp mj).2 (mem_filter.mp mk).2
      (edge (by simp [hs]) (by simp [hs]) ij) (edge (by simp [hs]) (by simp [hs]) ik)
      (edge (by simp [hs]) (by simp [hs]) jk)
    rw [hs,sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton]
    have := lower i mi
    have := lower j mj
    have := lower k mk
    have := min7 h i
    have := min7 h j
    have := min7 h k
    have := max12 h i
    have := max12 h j
    have := max12 h k
    unfold loss at *
    omega
  have hg := trio_sum h du g solo block
  unfold g at hg
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul] at hg
  change 0 ≤ (∑ i ∈ R, f i) + ((∑ i ∈ layer A u 2, toSet A (layer A u 3) i)
    - (layer A u 2).card * (5 : ℤ)) - (∑ i ∈ layer A u 3, toSet A (layer A u 2) i) at hg
  rw [cross_sum h] at hg
  change _ ≤ ∑ i ∈ R, f i
  linarith! only [hg]

theorem at_most_three_twos {u} (du : deg A u = 12) : (layer A u 2).card ≤ 3 := by
  let R := redSet A u
  let q := common A u
  let f (i) := W 10 28 12 6 (q i) (deg A i)
  have hw : 0 ≤ ∑ i ∈ R, f i := row_six h du
  have four : (layer A u 2).card ≤ ∑ i ∈ R, (3 - q i) := by
    unfold layer
    rw [card_filter]
    push_cast
    apply sum_le_sum
    intro i mi
    have le : q i ≤ 3 := h.red_cap _ _ (mem_filter.mp mi).2
    change (if q i = 2 then (1 : ℤ) else 0) ≤ _
    split <;> omega
  have pt (i) (mi : i ∈ R) :
      f i ≤ 54 - 48 * (3 - q i) - 24 * ((5 - q i) * loss A i) := by
    have hi : q i ≤ 3 := h.red_cap _ _ (mem_filter.mp mi).2
    have lo : 0 ≤ q i := by rw [show q i = common A u i from rfl,← card_redCommon h]; omega
    unfold f W loss
    interval_cases q i <;> norm_num <;> omega
  have hs := sum_le_sum pt
  have cr : (R.card : ℤ) = 12 := (redSet_card h u).trans du
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cr] at hs four
  have tp := two_price h du
  change 5 * ((layer A u 2).card : ℤ) ≤ ∑ i ∈ R, (5 - q i) * loss A i at tp
  omega

end

namespace Generate
open Finset Lanes Catalog

def good (i : ℕ) (g : Rows) :=
  every (fun k => let m := g i &&& g (11-k); m &&& (m-1) == 0) (11-i)

def gate (n seed : ℕ) (g : Rows) := ((code 12 g * seed) % 1000000007) % n

def scan (n seed z : ℕ) (p : Test) : ℕ → Rows → Rows → Bool
  | 0,g,_ => p g
  | i+1,g,d => extend i g d (fun x =>
    let t := put i x g
    !good i t || (i == 7 && gate n seed t != z) || scan n seed z p i t (dec x d)) i (d i) 0

def shape12 (a b c : ℕ) (j : ℕ) := if j < a then 3 else if j < b then 2 else if j < c then 1 else 0

variable {A : M} {u : V} (a : Root A 12 u)

theorem one_bit {n : ℕ} (h : ∀ i j, n.testBit i → n.testBit j → i = j) :
    n &&& (n-1) = 0 := by
  by_cases hn : ∃ i, n.testBit i
  · obtain ⟨i,hi⟩ := hn
    have e : n = 2^i := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases f : i = j
      · subst j; simp [hi]
      have g : n.testBit j = false := Bool.eq_false_iff.mpr (fun x => f (h i j hi x))
      simp [g,f]
    rw [e,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  push Not at hn
  have : n = 0 := Nat.eq_of_testBit_eq fun j => by simpa using hn j
  simp [this]

theorem good_sound {i} (hi : i < 12) : good i (past a i) = true := by
  rw [good,every_eq]
  intro k hk
  apply beq_iff_eq.mpr
  apply one_bit
  intro j l x y
  simp only [Nat.testBit_and,past_test,full_test,Bool.and_eq_true,decide_eq_true_eq] at x y
  by_contra ne
  have inj {s t : ℕ} (hs : s < 12) (ht : t < 12) (st : s ≠ t) : a.red.atV s ≠ a.red.atV t :=
    fun e => st (a.red.inj (mem_range.mpr hs) (mem_range.mpr ht) e)
  exact no_four12 a.avoid a.degree (a.red.mem hi) (a.red.mem x.1.2.1.2)
    (a.red.mem x.2.2.1.1) (a.red.mem y.1.2.1.2) (inj hi (by omega) (by omega))
    (inj x.1.2.1.2 y.1.2.1.2 ne) x.1.2.2
    ((a.avoid.symm _ _).trans x.2.2.2) y.2.2.2 ((a.avoid.symm _ _).trans y.1.2.2)

theorem scan_complete {b seed : ℕ} (hb : 0 < b) (hs : Order.Sorted A a.red) {p : Test} {d : Rows}
    (hd : ∀ j < 12, d j = remDeg a 12 j) (ok : ∀ z < b, scan b seed z p 12 (fun _ => 0) d = true) : p (full a) = true := by
  let z := gate b seed (past a 7)
  have work (n) (hn : n ≤ 12) (ds : Rows) (hds : ∀ j < n, ds j = remDeg a n j)
      (e : scan b seed z p n (past a n) ds = true) : p (full a) = true := by
    induction n generalizing ds with
    | zero => simpa [scan, show past a 0 = full a by funext v; simp [past]] using e
    | succ i ih =>
      rw [scan, hds i (by omega), remDeg, countBits, total, bit, full_test,
        a.avoid.loopless] at e
      simp only [zero_ne_one, decide_false, Bool.and_false, Bool.toNat_false, add_zero] at e
      apply ih (by omega) _ (dec_rem a i ds hds)
      rw [← put_past]
      have branch := extend_sound (full a i) (k := fun x =>
        let next := put i x (past a (i+1))
        !good i next || (i == 7 && gate b seed next != z) || scan b seed z p i next (dec x ds))
        (d := ds) (g := past a (i+1)) (i := i) (by
        intro j hj he
        rw [hds _ (by omega), remDeg, countBits, total, bit, symm a j i, he]
        simp) (by
        intro j hj he eq eg
        rw [hds j (by omega), hds _ (by omega)] at eq
        have hd' := rem_same a hn (by omega : j ≤ i) (by omega : j+1 ≤ i) eq eg
        have hdeg := congrArg Nat.cast (α := ℕ) (β := ℤ) hd'
        rw [rem_size a (by omega), rem_size a (by omega)] at hdeg
        have lex := hs.row i j (j+1) (by omega) hj hn hdeg
        have hlt : j < 12 := by omega
        have hlt' : j+1 < 12 := by omega
        have cmp := lex (by
          intro l hl hil
          have hp := congrArg (fun m => Nat.testBit m l) eg
          simp only [past_test, show l ≥ i+1 by omega, or_true, decide_true, Bool.true_and,
            symm a j l, symm a (j+1) l, full_test, hl, hlt, hlt'] at hp
          rcases a.avoid.binary (a.red.atV l) (a.red.atV j) with b | b <;>
            rcases a.avoid.binary (a.red.atV l) (a.red.atV (j+1)) with c | c <;>
            simp_all only [zero_ne_one, decide_false, decide_true, Bool.false_eq_true,
              Bool.true_eq_false])
        simp only [full_test, show i < 12 from hn, hlt, hlt', decide_true, Bool.true_and,
          decide_eq_true_eq] at he ⊢
        rcases a.avoid.binary (a.red.atV i) (a.red.atV (j+1)) with b | b <;> omega
        ) e
      have skip : (i == 7 && gate b seed (past a i) != z) = false := by
        by_cases e : i = 7 <;> simp [e,z]
      change (!good i (put i (low a i) (past a (i+1))) ||
        (i == 7 && gate b seed (put i (low a i) (past a (i+1))) != z) ||
        scan b seed z p i (put i (low a i) (past a (i+1))) (dec (low a i) ds)) = true at branch
      rw [put_past,good_sound a hn,skip] at branch
      rw [put_past]
      exact branch
  apply work 12 le_rfl d hd
  rw [begin_rows]
  exact ok z (Nat.mod_lt _ hb)

end Generate

section
open Catalog Generate

def key12 (i) := keyAt ["3%j`@^[/9:2R0)Aitqm?.:","/Rp@(.OPqLdd*1/6ip#I-t",")f$)PB<QTx%PY@6G],LH'3","8Z>Q<quxY``2ipg$7Mnh_o",
  "/(S@`$<aK9eWWKuJ06ANp6","3Ofs?xFm68V&9*dR6KaJow","*:Dbi-cqob'sLlKZ`i-6r#","+9M5=</9:j&V-Hnv#RDtf(",
  "N.?)6gk=]gqE+5e.R?@3xp",".EWgu:mU@mvi$R4(eSL=tf",".EUJbP'x+1fOWQp:#*=FHq","NgVos$ocPPYC@CVpkll>1r",
  ">e(*ZO&jY&*bhB#YmNW9IL","0R%0(bV+'ex2d:IdTd,Tk3",">du'A0Q@dg(c`he,0_3%_`","9YOKDrT9uYFqX5qq`sR@RW",
  "&/$Rbob]`R@L:b:?Jl0a/Z",")f$[)POQg,X01pvQwVFiEQ","5N>c.a+sx_vF-Y=;Om(;e<","+9FN0N<[O=_KsQ5<IK1v]&",
  "Q:CjG-rbCms-c6.fh5*bv0","+9rA@RQw7k,x,7VU8(o8et","/Rt`Y@;2KJ)hQx0=>qTku`"] i

def duals12 : List (ℕ × List Dual.Term) := [
  (13, terms12 425 (number ["J1g>BFYu1Lu4#)e%VDI-A60<+nFsUudSfrfZ`PBdYj77JkwZ:cVC","@'5ZjA_:[#u=&,AW%_"])),
  (330767, terms12 2218 (number ["/I.+-9;sx/XxvAZJus80'<tvZQJ-%*/=>aH?f/CQTsuXn(I36Kkv",
    "uN5M^aZG3E[ZOq>wYJJ'CIT'QQgj^W^$wKeQ8Eo5#LWLZE9-$]<F","$T]FPp1p`'0sAk4-W#*q0't@G[/'fo@ceq-t6ZtRtKnA'/k(3Wvr",
    "L/0BiR,n"])),
  (28, terms12 683 (number ["(%oKQsOeKa=$R-kBu^0]_(Z;6u=EH@I`fdQx2Y[(#ZNO,W<?[xMs","Tep/Nm)(v+jt^l7egGDv<#aVKRXQfNnu&N>"])),
  (289473, terms12 2224 (number ["H/-cS9pb@ZD2CJ6#n&,wqrICk+5/FS=eY/%b_(Gk)eod/=;f^4`C",
    "+CbfV,[6uju>n5pYW62-&Caht#s>4+@b8_$dfPafVrbmGxAQFNvV","+tr@i70haLmY-NUfQWJ6S#tK%0[`+b%9Q])MS1OtXxm3#$0vUgvX",
    "-@1Lxfu?c1ej@takOGLEn$s?.)A=@wU"])),
  (313577, terms12 2231 (number ["UB%NPJiTOsDY-t@)s`[J%<FZ'-iFPW)n]>j3/l;S&_hp^13#w&OQ",
    ">:)6?QFR^Y&)H_]sF33L&_pRe?k`fBEPvIrZC<.D-$P_Pe+6=$Vb","KS?`*[Bis21XUsUp:/+9<#;QnR(6tjQNfCZs0Z<*G%4]-oTjQAV[",
    "Y/U`$=TH0%3m'JK>WCMc?hqaEQur]vtC;J9VOi]j9:Vv<-NFuCmK","<no5Pt"])),
  (39, terms12 692 (number ["2U8P)Tl0Y+%1^%5Kws&cr#9b$Q$bq./a>Q7ul6.A,9ZABbiYOXe=",
    "%gZGt/^_=Iv]2.$r%0bf?HV55T+#g$3ka@p1;.rP=aoK]i@3&4kx","'"])),
  (342855, terms12 2212 (number ["%+dc8U<fq^[6M<@)'l*x?:8o>MhpbCDX=QXbo`J=e#2w>?x2.1/g",
    "X%M?J<)Vwgu2D)p8NAFv7e)*E7.A2o>Z.^om<<?GC`J,LEud[SuO","/>-U5rNZNlcEVU<b6%Xlo9qECwZ(;qMg%1-.9"])),
  (399997, terms12 2236 (number ["5Za^?jZ]^K7T`I)3tK0=sX:TG]+/lg9<9u3^[?/ZDpBUZ>n-xfhs",
    "rdES/92QeMrY0O_v:C@ZKnIjvCU7*''dlHk<$/mZ1pcj^fmU3Yts","[kkEe'sxse=tOW/q)i>mg5#G96UoD%)<qH#RL'8;MY-3jJQ_%.wk",
    "l[xuHAIUa3uTwFb'f+Ph#Q-[vY8MG['m`.:Nx-BI7UCs.#a?nV=r","YDVda[`1teMPLu,R<d`KoLE',J"])),
  (374536, terms12 2241 (number ["b(4N.ul+e=;op^l<bY^02'5Y1_#da=dq%TokeZQ77=E0kgq=]Aw2",
    "^:HE%1-pu%?Ff)aa3j4mev<[*)/I+5>5.8'H^ga`%)UdY/.&=PW`","Jk+2eD24m1T>P-EJ8ockL5/=/rL2k@cE^x#^Uc5'Dt,fbU]SZ/-[",
    "F9[0UGCb'u+9T%tlIcIx*^t*8GV4Qe0D2lUkwsW1nJ[DdE:*-l[I","/6:oXS1B?xa*][6:iHH9C&Y4(##uI(n#577sK&eo>+A#7"])),
  (2, terms12 139 0x2e10cb542a08c4b0c0180a020),
  (258822, terms12 2232 (number ["MlDa#W-n7thn`?aZ8>vEIoF&LKM+Tvd*R8Vs83L/%U*[#C.YpG9O",
    "4S6&u@&92@s[rA&`9/A6j<8)j*<=leYFC`D#3=>&)J6`^n`Ht3Xg","IEZRN5Xd)=4/eadFNw)ASPV2EQ]8KYGQgTsYI:0PG5W6-I5%j9#9",
    "cLl2uimQLCJR9'r6;SW?np8e_OHsno.<?)G8nVw6*vIxX/9E7aVB","s0MXarYU;)"])),
  (9, terms12 287 (number ["qK0_V$UrD7G+r(Ij8_LALYXu/tUfOt__@wp[^TZB>33URMq="])),
  (373590, terms12 2236 (number ["/J3X>sFl&WAR+dK,i5Fn8N>De??.7g;b=YWJ(i%ZSTqGK<Uh0@cv",
    "EWO*BA-3/Tl:g2c&'Dj^RF=s`mrP0iS4.6WKC4oqFOp-W/A4S_HZ","^fR$e%al@+T8=i#=;(sQss[99SmI1djVvP/6V:4m,0Ulf/'bV^Y,",
    "ueh's3uLG5g;JR#'STi.cY0]ZI*cZ,H;FauXuOUGb8Fx]JNFsll;","X@nu/ZKDxn2twPAKM45`t0wEKL"])),
  (2, terms12 139 0x2e94eb5d29d5467329ac54251),
  (392306, terms12 2239 (number ["$OT?<#Fm[^<5u'H,^^2G]^a'SZxmZCCa*Fd$'wI-#(?9$$D:i'i@",
    "&)_pig*`]'%R:/:GJN8]Wds9A5R'Zt&K8qW$,4Q(kw=nnG_?M_j<","9*./E]i/`^+6kU'^A52--Gq<nd)bciCC]T<Di%$Yo941GKNoR_tj",
    "'i'r.%T=9H^^NKaHcC=;k`dv*$AR#OR,mx&HfHITD2;b4dC(oPTS","*]m#xfcpa1/['6OlbY7@w85>5xY3f5-V:T-NWc"]))]

def hint12 (k : ℕ) :=
  let off := lookup 12 12 ["1/bFMhIF`D3w'6>XaN,*?","%Ych:ARA^XY7F[Z+8[*3-;","$d(MSW@si&[pWc(Xk#sb",",r')to5Eia%B>%1R_E+K%)",
    "x^q%ILRM>w0c,x&2)cE`>",
    "j?DG<]R01&t#<*TxUmAX:","(tgo-pqpt0e9ZLu-8S7Of9",",*T>>a$X/wiMt/kV6VW`2+","$Z][O0gw*<sl=LQG:=G%@e","D`SL.7x9]d%soB_Y*$;Y67",
    "$ZKJTx=(pQYQSTL,%[7P4W","-c'4A#F'?k,e[B_v85EOOH","'.1wTVP+3#e2@.wMdBsqfB","$0](nKtfxQk)B[(J0I%V)h","4l(uPk8A-@'BSlKF0c`*uP",
    "(taK;vi-.Pg.olCET<%Yts","?S46Ys&@#j_oHZ9<_Av[","M68<HJ.JMS^r*_ADN`DOF","j:an%O+;ao2HqiW8..N3u","$LFoTfY%OUN-DWt;6f4iO9",
    "'uFN&GbEFEL2w6lSa,cLNE","[<m7XM;q[%aok.&Jp?nlY","$ZMg?-_'sYe%*VZ>]=hYQN","%=c_IC/1o:=UR4Du/50PRu","'gCvx(n:hP#b.R(=LS:^%L",
    "7wuJq:i+.LpJK,_2QhffWS","/PHR?xF/<]s**c4RSY[K",":hF3[Q$<Sw;6L]pXS7O8vv","06#TZY?OF^$(2'mSYEh$>2","x?%/+;BkH,B1pB2@kWu)]",
    "$*Q=oB+T=<@76/W0w`w`UJN","$>Bp`W'EhfN91/@=N;Ng.7","OK6^HbI:j72u*#3piV9roN","?1D/+b4:l]K,D/mIiZgjl","M3?pC,ixPN#8iC(q]r6ns",
    "$*CSQ<dUM(BLoNUvL2QB8-l","<;?i+73c=L):/)()GpSrha","$=Q[`EObjrho]i@qsAx29)^","'[I%QPr%x3YRRj-1x4-t","?U1P$#46XP7.Wh)FL:^T.:",
    "0Cna';?bnGcFY`B663Mfx>","'-<>EsLTj@1-I9ZPUqk?","64*g97m-VWuGAB"] ((k / 2162) % 512)
  lookup 14 10 [">oa,`f+u8ZxeTGJ:>nfOP","-h0.0e)K[Ue&[@g-IBT'X:","86U8#5SICb@XJPeO&E>6b$","-fE%?I+M.Wb)Sa]HX=-sg5",
    "$#LXviVL2&[QJ5&_6/2l",
    "$XNx.Ye`OoCMaDU1$f6l(5","$JMd-Rb8u;^:m;<C`?ku2Q",">nYr=D,a4t=SJ<,%(r4Nh","/&(Yp'QJvN?^4t.Qk;7W1_","&1utfRE8>[G),K%M0mH/t'",
    "-fAG]jX+mhK,:gB(]=S2Ym",">nD7W?H&j4K6`o2(:J':T","-iG0_)*)DFbb&K9&P=IW.,","&3Rl;vvLh5RrL*Mu/=;:F^","$UnM4hTex0:w%%d;E/fegv",
    "j%6(A_Mw4lX8Wc<Lk^xEn","$WXet&N-&n?/vk=f5Z$Fnc",">n_S&?xA7&BZOB;G47f>Q","j$d(;]4ZZF<#Lo@f%V(0Q","&81>TN;t'i.l'?LKqT^d&q",
    ".=R2nC7[?-q-MPqa?jL,1$","-auEP(sw%l`nc0vH1iNS;?","i.h8-T'ijKVR_s/1]nO#s","$,HEj+&W]wX^CW[e;:Dnl.","$W]+ZxpHD/V[wHc:'Lp<^[",
    "%:m(ido]R)j_iu>ELGFlJ&","$X,Z.@YL<jj'MC68nNT8Uw","%/#o8LErdCUQ3_'.^-NgMU","&1=@B#3smj>iBXmqfm/U`w","$JJS_>CFdNgwfCaFDK3hBl",
    "-fAe&,&07s<)K`ux5oi?,*","/&7Kucx:e0645DFiQ^^VPQ","uGW8K$J_`NWm1p?5:PkKp","&2%(cUx.L'sYUCcjZw,^U=","'U%.tpOpfP=+t_Y)Utfo0A",
    "bxYWX&EOG2GuR=$g7YUC%","%Jk:brSvq)&8SZYHP4C),'","&3R=VPUtl/+>7(RoXI>4tQ","$gDC:LSiq[5p)LLPGr6cux","(bvE>V1d,-s2:T#0%Vj5%o",
    "0o%Xc7aqvxq?J?^n-VWlw","$g,.V&UjluP^7M0J%:0Q3e","&2&#g@LPL@xC)=q/W@FvT=","$JIEU4Q,DALII1-T07IK8[",")+`?Pe,%MFlS6a<KED*",
    "&1gxJ$UQ`Z]QYJ,.PjX/Nu",">s;i'-AB3*5X)kK_vT@g]","$faFebA4&To#F%l?Ldrs<i","'SsKC`vl6CERpPH]j4tVet","pW'6*lltBLrs,kRGgdjpo",
    "%Jjk,U?i;dV2x5GM@c9+Dp",".:Lt,p4>U8s%k8Zg*A#]:/","&0HH[al()pxX@HcUUIbm5f","$L5rQfEG.Hkh-FLeYMVFHU","$gwWHbF^*8kX'P2D<gMl56",
    "%-c:&w19hJ`r'NTFupZQxH","%-49k<MMNM,TASdA<khCcR","&0H#=5-&6ePr],kiX_X#[Z","$f[Ki6SXe)6w8fr7Z45,Y3","%.uU/=:iDrMOkq4-:H)k(k",
    "/32[jw,^[G[e$E97uB5Dq-","-fAG]O4McDV7@$MO84>_pa",".,5i(TW;EJhmI0m#*;Qrp<",".A*)K^)pW56Rq/IAV#oE*B","%.uC'GxD0mUphhdBc2/#R#",
    "8=EIJ_(*RT0vX3sPa=>t*u","%<-6ur<QU9WZ$g+qWg9kAJ","%.OMf_&gA?=hNtfFwU(xbK","Yo;ndTR5bT8mD%YJNxn","-kW/3sL9s4r;TcuPPJ6w-[",
    "*ouFA8SRvj'mA^_5@'bW","/&$i^9R%T=#'8800dh1Xw?","h9C4ipD,iOn948bpF;_&c","879JDs%Uj].`HcUDP@WaWX","&0Gf@(q1A&Nb`VL)_+83I`",
    "bxsE.3a0B%/U5:rch<B/;","$(nQ_N+;=_dIr2)'irCUIb","j$x]Ri'R7*_k]CDt4K0`H","8=WFv8uXmK+m,I,p=-]ZH;","'v]=A8]rm9Qir-fQt^T5",
    "%Jj35<@</+rrbtQU;sY;$o","&qdaUJgT5JiB:LVFhbr,RY","%%;5Z9Xp'4h?:_V;RfSS","/%TwqD/Rl(^fu8^xA0v<7c","$JR>(m$v.HR(w>`rh1*n0`",
    "'Ki42T+gevO3'2IS)b7)Fv","&0L)GHF`^N)#XI%a@V-+h`","t&i9RWZbHQ)72axo%Lb","%<280lT69lhuu8a%AxbO8.","%s-:%/D7utnqm8EqO:B=1]",
    "(#SmNiHTAOCKjG+^pN<4","&qcTx`0gdgRf<f:_7cx*=9","$JI?g.2B.:l,rN:$%guMSX","$li(G-SLChR<-;J*mqM,GE","-iFmosa]A[0TI2YRp<9b#3",
    "'pY2c6$s*x[mIUrAc-w8Nn","&1=AqdTv-rq7?/%o;EKAQk","$X'wn`/>A8Wh-OKgYVH*[Y","%:h<Bw`QH3T/3xDm$xL;E0","$W],I0YE/9,SG%%kPp)P2?",
    "$JIeVP$=;Seq382Blm1m]e","pV,6W$f;Y.SML`54p-:)N","$(mv/34&&lw@)Hnc7drNZg","(BsWuVE_9ngL7+mAj`eq","-lwN7fk]cnn2=Cf>W*=NbK",
    "$,15mtbhx4d#6axpTMJ>%o",">o9<_l@6)80U,#c`<>>(,","c#^<XbZeoZSCTq6he^Ve3","$JJ9#Y5Am.m'R]T7x&KeG/","*0Y%l.]EGSbu1[n_clxjhI",
    "%.Ov)Xe<*&Sic`vqoeTF9'","$JJFXa9UQp8Z=uo3cSpT[R",".`^5:aE;@V)Csim>w*$r<;","$K?R#-B#F)B<r6rVLMg'[H","bxsDW/b*o)olX)CCM6I[M",
    "-_>x(x:qa1q+7M8G_.C9kv","/Em2xct,mu2''2#=T^bVV[","hBDJtIVw&#ZvYH+fRQ>_+","&3fMk=Pda@28,^pk.EA9Dp","%<-T=fSucjI^Vje>v(V@/2",
    "$g>t_m:rwE:QLs%$CPd=/F","$,DMZish<IfMn'_*KP=p5g","7&3Iw_O0=gtGQ:pHIfX4]r","$d%iI+-'aPs.?onJYeY(3P","h>?i'2HC`bYEIFbx&RgPC",
    "Z:36<60PF[+`HkfH--^","%.NqYiHpM,MQ^%*s:^]p0f","&0L?+iF3@U2S@IH%BW)6KE","0b9]F-8<nSb[oc;DwWPiI[","$,1bw@_TGf<j1VvqFS].Ce",
    "$(5;7?VmE?Jf+fBU>7NTmu","Su_>`xa84;-?6`;iEi>.9","j%]B$+_88+ZCixh0x-WAa","$JN;ht(Svt*#3&6E+;/6I.","&0L@M^gdAhb@`6fF:TfmvU",
    "%J1HGJGSB^YIkfVqrtC_s)",".=VwY*@bvd7[^2,vSWoRk8","-a*6VYK83VPLZ[JAwG-Vas","p1bt)W^R+m,F*u3qC3UuE","&0Hd2xoof$6b1;#$A+8n,h",
    "j$VgR9rg?tq9X$t=.8JY/","$WYC9ZQK/+dmhiH,(,F.t,","%oV:1xJ;QT%1B>DeAYB5Xv",">nv$H&uM9Lb1IL*OG60R7",">tBeM>oa8*DAd(ihm,7G^",
    "%.)Sh=23c<+qnc/esS)A`e","%<-nl#<>xROYdvUmgBqnH#","&1d7*8&hgp0)*6c6QSwp58",".=f6(D`'$ghj8^:k5?^^F;","-h4X[?qNDCfH+2JeA9X)lX",
    "i0'<pcwRBAglw^wtDqN0]","$JI@REePP.+]8HC4FSYqZ?","&1w]N]bX^[L;Nf+,D-#*Tw","%<24Y(Zl=GDi4J<D@')v2/","h>?ha3FjD-0H*Ou$I>90+",
    "0hgr:;D=FvE-YHIHMfPGpq","/&%:E+UsaQZZZ^Hfx9c`)h","84kMNT;4aZC`O$W)o2:^@5","%o`OT)(g^Tfi%[Uo@GnTgd","&2$ust^Y],YSF0g<8(VcR6",
    "$W]-'M3b3-Hx3Yj2<'@Z19","c*2m*NY.lu=Mfj8QUka0R","%J4X-J=G/?IxC`KU*'1tt]","h9j(d8>8DZ[4725F7JG6)","-f@jKd_%*5*_1X3B[u`jCL",
    "%oVI^56n;+#%rIZWppcS;S","uGlCm@#)]O^;R%Iku#$PO","'pTviawKqA7M_6iuMHG93$",".H+.45euee9t<K6I'<tm8p","$k'V,MB9XqV@u/ORdgQ$Gj",
    "LsbJHo<];C1^o%%d:f38g","%.O:8UnYeS)Wf;?43sc<2?","$S6t/n[%0B8,IEf'-r$g%4","$JI@QxK1DeY&fXOOO#iMNW","0b7H`*h'qb]f.C0B-R`:Os",
    "$JHw_^WUXljmagLvI,J09C","%Jnq6.7X$)1I7(D@+2?L@e",".:LfJF^Z5ISKi[Mn===qrw","bxZDR+'9f[)10r?[sm<b[","$f]'EXh._r/aSo=>=LH5h]",
    "$f[[>R2=Wg[vPikTp%S2s+","&8R:Z^m'dCx;)ijlp_3SaI","j$]xV1)7D,O<D6r9-)Zai","$eAExxlZB,@J(v>afQGqDW","-h,^2`C(w9gvP>2GPPiCia",
    ")'G.*S/-T@nD(+UKbAdm","$li('x4L9cN<Nsoh[SoU$M","&3jSCJ27^u?M-V.>$N-c[6",">nv$H'pw2jHM`&#op%.wH","h:&?jo(j6L'>S];w5FDgP",
    "'VRX#FqXtH1Hv.t60=>[('","%<.X?pI,&FA-U,T4TiIfMU","&0MF0*$)2lJ90CqfC1H%e0","$li(irSXLNB.h_'/U4?[2w","j$G=e<2d*Sw.+okH7vigU",
    "Stx>/q1u0a:5NOI(,mBgD","%-[d&3bR5I.i'Ixmim5CYK","'kvLcJZ;CZ.Uv(28P5Y#%b","87+L-$>vBghrERO$/tNh@1","j$PN?NEXkh,j$<%tJ_*%I",
    "%.v9HhYnn8S8WT*kxav0UH","Yni.)Oqek&3I-xB8MN^",">s*VFp,C3q[)wC_VmOM=i","$liA6pas1%u=G7<)8+*fQv","&1wC04Yugt/qv2PQe-os4+",
    "%.fqcr`l)FeJjZqaegxGUK","Z9fZO+gkK'w5h'WIej$","%JjE_0mj>)oObDj%o#TliN","81>eL=/h<ub3c?TYD96YhP","$JI=J/@fLKvN&E+JZ*c%WG",
    "Yq?l4f<#s'DoV0[73:I","&0G_e,[FW0kD@WS&*._pH7","-iGWeiATZSent,K#U#8R(]","&78&[K6SOXa1_m5n(+H1>b","-k[Yt<1nF>BB&&w6NiSKL-",
    "$WX;hiJua.dk'$^KQ<hf+T","%T7iF"] ((k + off) % 2162)

def relabel12 (i) := lookup 53 3 [".I^Qvc+n[;9_ngOghVwJtm%@r","0a?YXndp6+Acb@*Wm56I5m2<c","'vJq1JPT2wlI&5>]abW:or(wR",
  "2wN&5@JUp>60.ohb?wWbIO4j1","5CFh4jOrIJB`rjbF4xrZ;Nl%M",
    "7^FS#2nUT@f^g`XtQ^-G6>9]>","50AMD<4qLWH9`ZGHrV4G#vC%n","9sn2NYR[]6,Z:5r8_2w?iS/g3","9gUaSoQM]<;;2%/Wr48<9Ql6v",
      ")&Rb'@Q[Y.J2bx,%>%uNCJ.^%",
    "<Y=?1)OkOA)R+Ck$lP(;+POI+",";=J4@k3IGcrbMLPxrKfb]+E-Y","<<ghBoTZ)wd0NK>[;AM`[;LNT","<<ih9,pP6<uDF]$DJ&u.HcuFu",
      "+9Q^HiBKd4k3(>iM.1:XK5m/I",
    "$HG^rd-C4Z4U4IT9P9$Zt]T6_","+B`7C+9L(BNOT*&[hJ<]OKI&r","+EQ97UhC_WYe$4cPE[Vav#-H^","*RM,q`rd/s?*5V9L9EVUmu:s6",
      "*4+hXVt5#nju#G;0xr^l[_R`R",
    "*S7Sl1n91$PASokCeuV%%%:`x","*7i-7PBgH^SX%;4`xeoUoWve]","+F;w^awHw/[PqNk#Wn<?'lps5","+H_pa6t%A2b[IDZIf&8EWjECs"] i

end

section
open Catalog Generate Lanes

def graph12 (i) := row 12 (key12 i)

def pass12 (g : Rows) : Bool :=
  let v := hint12 (code 12 g % 1000000007)
  if v < 8192 then
    let m := v &&& 4095
    let k : ℤ := if v < 4096 then 3 else 2
    (v < 4096 || every (fun i => !m.testBit i || countBits 12 (m &&& g i) ≤ 2) 12) &&
      W17.score 12 g m k < 0
  else
    let p := relabel12 (v - 8192)
    let i := p >>> 48
    i < 23 && cert 12 g (key12 i) p

def slice12 (a b c n seed z : ℕ) :=
  scan n seed z pass12 12 (fun _ => 0) (shape12 a b c)

def dual12 (i : ℕ) :=
  let (y,ts) := duals12[i]?.getD (0,[])
  Dual.check 12 (graph12 (8+i)) y ts

theorem dual12_checked : every dual12 15 = true := by decide +kernel

end

section
open Finset Generate Catalog Lanes

namespace W17
variable {A : M} {u : V} {r : ℕ} (a : Root A r u)

theorem sparse (m : ℕ) (hk : every (fun i => !m.testBit i || countBits r (m &&& full a i) ≤ 2) r = true) : 0 ≤ score r (full a) m 2 := by
  let S := (sel m r).image a.red.atV
  have sub : S ⊆ redSet A u := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact a.red.mem (mem_range.mp (mem_filter.mp hi).1)
  have he (f : V → ℤ) : ∑ v ∈ S, f v = ∑ i ∈ sel m r, f (a.red.atV i) :=
    sum_image (a.red.inj.mono (by intro i hi; exact (mem_filter.mp hi).1))
  have hs (i) (hi : i ∈ sel m r) : full a i = a.graph i := by
    rw [full, ite_eq_left (mem_range.mp (mem_filter.mp hi).1)]
  have ds (i) (hi : i ∈ sel m r) :
      (countBits r (m &&& full a i) : ℤ) = toSet A S (a.red.atV i) := by
    rw [hs i hi, countBits, total_eq, toSet, he, sel, sum_filter]
    push_cast
    apply sum_congr rfl
    intro j hj
    rw [← a.red.entry a.avoid (a.red.atV i) (mem_range.mp hj)]
    cases e : m.testBit j <;> simp [bit, Root.graph, e]
  have upper (v) (hv : v ∈ S) : toSet A S v ≤ 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [← ds i hi]
    have := every_eq.mp hk i (mem_range.mp (mem_filter.mp hi).1)
    have bit := (mem_filter.mp hi).2
    simp [bit] at this
    exact_mod_cast this
  have h := w17_subset_convexity a.avoid u a.max S sub 2 upper
  dsimp only at h
  rw [a.degree, he, he] at h
  unfold score
  simp only [sum_eq]
  norm_num only [Nat.cast_ofNat, show (28 : ℤ) - 1 = 27 by decide,
    show (3 : ℤ) - 1 = 2 by decide, show (9 : ℤ) + 2 = 11 by decide] at h
  refine h.trans_eq ?_
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    rw [ds i hi, hs i hi, Root.graph, a.red.size a.avoid]
  · apply sum_congr rfl
    intro i hi
    rw [he]
    apply sum_congr rfl
    intro j hj
    have hij : a.red.atV i = a.red.atV j ↔ i = j :=
      ⟨fun e => a.red.inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e, congrArg _⟩
    rw [hs i hi, hs j hj, Root.graph, Root.graph, a.red.joint a.avoid,
      a.red.size a.avoid, a.red.size a.avoid, a.red.test _ (mem_range.mp (mem_filter.mp hj).1)]
    simp only [hij, decide_eq_true_eq]

end W17

set_option maxRecDepth 2048 in
theorem sieve12 {A : M} {u} (a : Root A 12 u) (ok : pass12 (full a) = true) :
    ∃ i < 8, ∃ t : Root A 12 u, full t = graph12 i := by
  unfold pass12 at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
    obtain ⟨lim,neg⟩ := ok
    have bad := of_decide_eq_true neg
    split at bad
    · exact ((W17.sound a _ _ le_rfl).not_gt bad).elim
    next hi =>
      have lo := lim.resolve_left (fun f => hi (of_decide_eq_true f))
      exact ((W17.sparse a _ lo).not_gt bad).elim
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨size,witness⟩ := ok
    have hi := of_decide_eq_true size
    obtain ⟨t,ht⟩ := cert_sound a witness
    generalize _ >>> 48 = i at hi ht
    refine ⟨i,?_,t,ht⟩
    by_contra! h
    have d := every_eq.mp dual12_checked (i-8) (by omega)
    simp only [dual12, Nat.add_sub_of_le h] at d
    change full t = graph12 i at ht
    rw [← ht] at d
    exact Dual.sound t (by decide) (dual_full t d)
