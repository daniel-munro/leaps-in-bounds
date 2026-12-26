import LeapsInBounds.Proofs.ZarankiewiczProjectionTight

/-!
The global inequality gives 297, 313, 332, 352. At order 30, equality
would force all lines to have degree 10, 11, 12 or 13. The second packing
certificate rules out 11. Seven rows of degree 10 would then have at least
42 incidences with at most eight columns of degree 13, contradicting the
upper bound on pairwise intersections. The four public theorems at the
end are stated in the repository's original definitions.
-/

namespace LeapsInBounds.Proofs.ZarankiewiczProjection

/- Result -/
open Finset
namespace Z
set_option maxHeartbeats 2000000
theorem allBounds (n : ℕ) (hn : 28 ≤ n) (hu : n ≤ 30) :
    Bound n 15 (4*(n-1)+60) 1 := by
  intro X I B h hi
  have a : X.card ≤ 30 := (card_le_univ X).trans (by simpa)
  have lg : 27 ≤ I.card := by omega
  have sm : I.card ≤ 29 := by omega
  rw [← hi,one_mul,one_mul]
  by_cases e : X.card ≤ 9
  · have u := smallK h e
    generalize X.card = r at e u ⊢
    interval_cases r <;> norm_num [Nat.choose] at u ⊢ <;> omega
  by_cases last : 13 ≤ X.card
  · have u := grow h last fun s D p c => thirt p c lg sm
    generalize X.card = k at a last u ⊢
    generalize I.card = l at lg sm u ⊢
    interval_cases l <;> interval_cases k <;> norm_num at u ⊢ <;> omega
  by_cases t : X.card=12
  · have u := (tw h t lg sm).1
    rw [t]; omega
  by_cases six : ∃ j ∈ I, 6 ≤ (B j).card
  · obtain ⟨j,mj,cj⟩ := six
    have u := heavy h (by omega) (by omega) mj cj (by omega)
    have v := card_le_card (h.sub j mj)
    have x : X.card=10 ∨ X.card=11 := by omega
    rcases x with x|x <;> rw [x] at v u ⊢ <;>
      generalize (B j).card = l at cj v u <;> interval_cases l <;> norm_num [Nat.choose] at u ⊢ <;> omega
  push Not at six
  by_cases x : X.card=10
  · have b := ten h x (by omega) (fun i mi => Nat.le_of_lt_succ (six i mi))
    rw [x]; omega
  · have l : X.card=11 := by omega
    have b := eleven node0_0 h l lg (fun i mi => Nat.le_of_lt_succ (six i mi))
    rw [l]; omega
end Z

def Allowed (n s : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin s → Fin n,
    (∀ i j, r i = r j → i = j) → (∀ i j, c i = c j → i = j) →
    ∃ i j, A (r i) (c j) = false

def ZGoal (n s k : Nat) : Prop :=
  ∃ A : Fin n → Fin n → Bool, Allowed n s A ∧
    k ≤ ((List.finRange n).map fun i =>
      ((List.finRange n).filter (A i)).length).sum

theorem mainBound (n k : ℕ) (l : 28 ≤ n) (u : n ≤ 30)
    (strict : n * (4*(n-1)+60) < 15*k) : ¬ ZGoal n 3 k := by
  rintro ⟨A,ha,t⟩
  have hf : Z.Free A := fun r c h g => ha r c (fun _ _ => @h _ _) (fun _ _ => @g _ _)
  have e := Z.finalBound hf (Z.allBounds n l u)
  have eq (r : Fin n) : ((List.finRange n).filter (A r)).length = (Z.row A r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (A r))]
    congr 1
    ext c
    simp [Z.row]
  simp_rw [eq] at t
  rw [← List.sum_toFinset _ (List.nodup_finRange n),show (List.finRange n).toFinset = univ by ext; simp] at t
  change k ≤ Z.total A at t
  omega

theorem z28 : ¬ ZGoal 28 3 314 := mainBound 28 314 (by decide) (by decide) (by decide)
theorem z29 : ¬ ZGoal 29 3 333 := mainBound 29 333 (by decide) (by decide) (by decide)
theorem preliminary30 : ¬ ZGoal 30 3 353 := mainBound 30 353 (by decide) (by decide) (by decide)

/- TenEq -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tenEq (h : Pack X I B) (hx : X.card=10) (hi : I.card=29)
    (small : ∀ i ∈ I, (B i).card ≤ 5) (w : weight I B=116) : ∀ i ∈ I, (B i).card ≤ 4 := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    intro i mi
    have := has i mi
    have := small i mi
    omega
  exfalso
  obtain ⟨r,hr,sr⟩ := has
  let J := I.erase r
  let S := B r
  let T := X \ S
  have ht : T.card=5 := by unfold T S; rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have de (i) (mi : i ∈ I) : (B i \ S) = B i ∩ T := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i mi e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  have split (i) (mi : i ∈ I) : (B i).card = b i + a i := by
    have := card_sdiff_add_card_inter (B i) S
    rw [de i mi] at this
    exact this.symm
  have lim (i) (mi : i ∈ J) : a i ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
  have main := add_sum_erase I (fun i => (B i).card) hr
  change (B r).card + weight J B = weight I B at main
  have jc : J.card = I.card-1 := card_erase_of_mem hr
  by_cases top : ∃ j ∈ J, b j = 5
  · obtain ⟨j,hj,e⟩ := top
    have sub : T ⊆ B j := by
      have v : B j ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by change T.card ≤ b j; omega)
      exact inter_eq_right.mp v
    have two (i) (m : i ∈ J.erase j) : b i ≤ 2 :=
      (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
        (h.meet i (mem_erase.mp (mem_erase.mp m).2).2 j (mem_erase.mp hj).2 (mem_erase.mp m).1)
    have bound := twoTwo (restrictPack h (show (J.erase j).filter (fun i => (B i).card = 4) ⊆ I from
      (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))) S T sr ht dt
      (by
        intro i mi
        obtain ⟨m,c⟩ := mem_filter.mp mi
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        change a i = 2 ∧ 2 ≤ b i
        omega)
    have q := sum_le_sum (s:=J.erase j) (f:=fun i => (B i).card)
      (g:=fun i => 3 + if (B i).card=4 then 1 else 0) (by
        intro i m
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hj,← card_filter] at q
    have w := add_sum_erase J (fun i => (B i).card) hj
    have := small j (mem_erase.mp hj).2
    unfold weight at *
    omega
  push Not at top
  have z := twoTwo (restrictPack h ((filter_subset (fun i => a i = 2 ∧ b i ≥ 2) J).trans
    (erase_subset _ _))) S T sr ht dt (fun i mi => (mem_filter.mp mi).2)
  have x : (J.filter (fun i => b i=4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i ∩ T) ∪ (B j ∩ T) ⊆ T from union_subset inter_subset_right inter_subset_right)
    have l := (card_le_card (show (B i ∩ T) ∩ (B j ∩ T) ⊆ B i ∩ B j from
      inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet i (mem_erase.mp vi).2 j (mem_erase.mp vj).2 ne)
    have w := card_union_add_card_inter (B i ∩ T) (B j ∩ T)
    unfold b at *
    omega
  have bud := tripleBudget (restrictPack h (show J ⊆ I from erase_subset _ _)) S 1 2 rfl
  simp only [Nat.choose_one_right,show S.card=5 from sr,show (X \ S).card = 5 from ht] at bud
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card)
    (g:=fun i => 9 + a i*(B i \ S).card.choose 2 +
      (if a i=2 ∧ b i ≥ 2 then 1 else 0) + 3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := top i m
       have ls := small i mi
       rw [split i mi] at ls ⊢
       rw [de i mi]
       change _ ≤ 9 + a i*(b i).choose 2 + _ + _
       have v : b i ≤ 4 := by omega
       generalize a i = l at la ls ⊢
       generalize b i = o at v ls ⊢
       interval_cases l <;> interval_cases o <;> first | decide | omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  change ∑ i ∈ J, a i*(B i \ S).card.choose 2 ≤ 50 at bud
  unfold weight at *
  omega
end Z

/- NoEleven -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem no11 (start : Closed []) (strong : HighClosed []) (h : Pack X I B) (hx : X.card=11)
    (hi : I.card=29) (low : ∀ x ∈ X, 9 ≤ load I B x) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B < 121 := by
  by_contra! bad
  let P := I.filter fun i => (B i).card = 5
  let Q := I.filter fun i => (B i).card = 4
  have a := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 4 + if (B i).card=5 then 1 else 0)
    (by intro i mi; have := sm i mi; split <;> omega)
  have b := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3 + 2*(if (B i).card=5 then 1 else 0) + (if (B i).card=4 then 1 else 0))
    (by intro i mi; have := sm i mi; split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at a b
  change weight I B ≤ I.card*4+P.card at a
  change weight I B ≤ I.card*3+2*P.card+Q.card at b
  let e : X ≃ V := Fintype.equivFinOfCardEq (by simp [hx])
  let f : α → V := fun x => if m : x ∈ X then e ⟨x,m⟩ else 0
  have inj : Set.InjOn f ↑X := by
    intro x mx y my ee
    simp only [f,dif_pos (show x ∈ X from mx),dif_pos (show y ∈ X from my)] at ee
    exact congrArg Subtype.val (e.injective ee)
  let H := fun i => (B i).image f
  have size (i) (mi : i ∈ I) : (H i).card = (B i).card :=
    card_image_of_injOn (inj.mono (h.sub i mi))
  have meet (i) (mi : i ∈ I) (j) (mj : j ∈ I) (ne : i ≠ j) : (H i ∩ H j).card ≤ 2 := by
    unfold H
    rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(B i) : Set α) ⊆ ↑X from h.sub i mi) (h.sub j mj)))]
    exact card_image_le.trans (h.meet i mi j mj ne)
  have block (k : ℕ) (hk : 3 ≤ k) (J : Finset ι) (he : J=I.filter (fun i => (B i).card=k)) :
      Apart (J.image H) ∧ (∀ u ∈ J.image H, u.card=k) ∧ (J.image H).card=J.card := by
    subst J
    refine ⟨?_,?_,card_image_of_injOn ?_⟩
    · intro u mu v mv ne
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
      exact meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 (fun e => ne (congrArg H e))
    · intro u mu
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      exact (size _ (mem_filter.mp mi).1).trans (mem_filter.mp mi).2
    · intro i mi j mj eq
      by_contra ne
      obtain ⟨l,v⟩ := mem_filter.mp mi
      have t := meet i l j (mem_filter.mp mj).1 ne
      rw [← eq,inter_self,size i l,v] at t
      omega
  obtain ⟨ap,sp,cp⟩ := block 5 (by decide) P rfl
  obtain ⟨aq,sq,cq⟩ := block 4 (by decide) Q rfl
  have cross : ∀ x ∈ Q.image H, ∀ y ∈ P.image H, (x ∩ y).card ≤ 2 := by
    intro u mu v mv
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
    obtain ⟨li,ci⟩ := mem_filter.mp mi
    obtain ⟨lj,cj⟩ := mem_filter.mp mj
    exact meet i li j lj (by rintro rfl; omega)
  have sub : P.card ≤ 5 := by
    by_contra! x
    exact start _ _ ⟨ap,aq,cross,sp,sq,by omega,by omega⟩ id Function.injective_id (by simp)
  have norm (i) (mi : i ∈ I) : 4 ≤ (B i).card := by
    by_contra! l
    let g j := 4+if (B j).card=5 then 1 else 0
    have gt := sum_lt_sum (s:=I) (f:=fun j => (B j).card) (g:=g)
      (by intro j mj; have := sm j mj;unfold g;split <;> omega)
      ⟨i,mi,by unfold g;omega⟩
    unfold g at gt
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at gt
    change weight I B < I.card*4+P.card at gt
    omega
  apply strong (P.image H) (Q.image H) _ id Function.injective_id (by simp)
  refine ⟨ap,aq,cross,sp,sq,by omega,by omega,?_⟩
  intro x
  let z := e.symm x
  have c := low _ z.property
  have rr := exists_mem_notMem_of_card_lt_card (show P.card < (I.filter (z.val ∈ B ·)).card by
    unfold load at c
    omega)
  obtain ⟨i,mi,no⟩ := rr
  obtain ⟨li,vi⟩ := mem_filter.mp mi
  have s4 : (B i).card=4 := by
    have := norm i li
    have := sm i li
    by_contra ne
    exact no (mem_filter.mpr ⟨li,by omega⟩)
  refine ⟨H i,mem_image_of_mem _ (show i ∈ Q from mem_filter.mpr ⟨li,s4⟩),?_⟩
  exact mem_image.mpr ⟨z.val,vi,by simp [f,z.property,z]⟩
end Z

/- Force -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}


theorem k13 (h : Pack X I B) (hx : X.card=13) (hi : I.card=29) (w : weight I B = 137)
    (x : α) (mx : x ∈ X) (m : load I B x=9) :
    ∀ i ∈ I, (B i).card ≤ 5 := by
  have del := packDelete h x
  have u := tw del (by rw [card_erase_of_mem mx,hx]) (by omega) hi.le
  have we := weightErase x I B
  have ll := u.2.1 (by omega) (by omega)
  have hh5 := u.2.2 (by omega) hi.ge
  let J := I.filter (x ∈ B ·)
  change J.card = 9 at m
  let A (i : ι) := (B i).erase x
  have ph := restrictPack h (show J ⊆ I from filter_subset _ _)
  let F (y : α) := J.filter (y ∈ A ·)
  have d : (↑(X.erase x) : Set α).PairwiseDisjoint (fun y => powersetCard 2 (F y)) := by
    intro y my z mz yn
    apply disjoint_left.mpr
    intro u hy hz
    have v := mem_powersetCard.mp hy
    obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp (show 1 < u.card by omega)
    have inc (k) (mk : k ∈ u) : ({x,y,z} : Finset α) ⊆ B k := by
      have ly := mem_filter.mp (v.1 mk)
      have lz := mem_filter.mp ((mem_powersetCard.mp hz).1 mk)
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_filter.mp ly.1).2, (mem_erase.mp ly.2).2,(mem_erase.mp lz.2).2⟩
    have e := (card_le_card (subset_inter (inc i mi) (inc j mj))).trans
      (ph.meet i (mem_filter.mp (v.1 mi)).1 j (mem_filter.mp (v.1 mj)).1 ij)
    simp [(mem_erase.mp my).1.symm,(mem_erase.mp mz).1.symm,yn] at e
  have u := card_le_card (show (X.erase x).biUnion (fun y => powersetCard 2 (F y)) ⊆ J.powersetCard 2 by
    apply biUnion_subset.mpr
    intro y _ a ha
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans (filter_subset _ _),(mem_powersetCard.mp ha).2⟩)
  rw [card_biUnion d,card_powersetCard,m] at u
  simp only [card_powersetCard] at u
  have v := sum_le_sum (s:=X.erase x) (f:=fun y => 3*(F y).card) (g:=fun y => (F y).card.choose 2+6)
    (by intro y _; have a := (card_le_card (show F y ⊆ J from filter_subset _ _)).trans m.le
        generalize (F y).card = k at a ⊢
        interval_cases k <;> decide)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem mx,hx] at v
  have hh : ∑ y ∈ X.erase x, (F y).card = weight J A := loadTotal (packDelete ph x).sub
  rw [hh] at v
  norm_num [Nat.choose] at u

  intro i mi
  by_cases mem : x ∈ B i
  · by_contra! e
    have vv := sum_lt_sum (s:=J) (f:=fun _ => 4) (g:=fun j => (A j).card)
      (fun j mj => ll j (mem_filter.mp mj).1)
      ⟨i, mem_filter.mpr ⟨mi,mem⟩, by unfold A;rw [card_erase_of_mem mem];omega⟩
    rw [sum_const,smul_eq_mul,m] at vv
    unfold weight at *
    omega
  · simpa [erase_eq_of_notMem mem] using hh5 i mi
end Z

/- Equality -/
open Finset
namespace Z
abbrev G := Mat 30
abbrev Pt := Fin 30
def deg (A : G) (i : Pt) := (row A i).card
def lows (A : G) := univ.filter (fun i => deg A i = 10)
def highs (A : G) := univ.filter (fun i => deg A i = 13)
def W (A : G) (i : Pt) := cost A i
def residual (A : G) (i : Pt) (j : Pt) := row A i ∩ row A j

theorem pointLoad (A : G) (i j : Pt) (m : j ∈ row A i) :
    load (univ.erase i) (residual A i) j = deg (tr A) j - 1 := by
  have inc : i ∈ row (tr A) j := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have eq : (univ.erase i).filter (j ∈ residual A i ·) = (row (tr A) j).erase i := by
    ext z
    have hx : z ∈ row (tr A) j ↔ j ∈ row A z := by
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
    rw [mem_filter,mem_erase,mem_erase,hx]
    simp only [residual,mem_inter,m,mem_univ,and_true,true_and]
  unfold load deg
  rw [eq,card_erase_of_mem inc]

theorem costEq (A : G) (h : Free A) (i : Pt) :
    W A i = ∑ j ∈ row A i, (deg (tr A) j - 1) := by
  rw [← show (∑ j ∈ row A i, load (univ.erase i) (residual A i) j) =
    ∑ j ∈ row A i, (deg (tr A) j - 1) from sum_congr rfl fun j m => pointLoad A i j m]
  exact (loadTotal (packRow A h i).sub).symm

structure Tight (A : G) : Prop where
  free : Free A
  mass : total A = 352
  eq : ∀ i, W A i + 15*deg A i = deg A i * (deg A i-1) + 176
  range : ∀ i, 10 ≤ deg A i ∧ deg A i ≤ 13

set_option maxHeartbeats 2000000
theorem makeTight (A : G) (h : Free A) (mass : total A = 352) (b : Bound 30 15 176 1) :
    Tight A := by
  have t := side h b
  have s := side (trFree h) b
  rw [trTotal,mass,one_mul,one_mul] at s
  change _ ≤ (∑ i, cost A i) + 30*176 at s
  have le (i : Pt) : W A i + 15*deg A i ≤ deg A i * (deg A i-1) + 176 := by
    have k := b _ _ _ (packRow A h i) (by simp)
    simp only [one_mul] at k
    rw [Nat.add_comm]; exact k
  have eq (i : Pt) : W A i + 15*deg A i = deg A i * (deg A i-1) + 176 := by
    by_contra ne
    have bad := sum_lt_sum (s:=univ) (fun i _ => le i) ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bad
    rw [costSum] at s
    change (∑ i, cost A i) + 15*total A < (∑ i, deg A i * (deg A i-1)) + 30*176 at bad
    change 15*352 + (∑ i, deg A i * (deg A i-1)) ≤ _ at s
    omega
  refine ⟨h,mass,eq,?_⟩
  intro i
  have er := eq i
  have proj : Pack (row A i) (univ.erase i) (residual A i) := packRow A h i
  have sz : (univ.erase i).card = 29 := by simp
  by_cases x : deg A i ≤ 9
  · have z := smallK proj x
    rw [sz] at z
    change 3*W A i ≤ (deg A i).choose 3 + 29*8 at z
    generalize deg A i = k at x er z ⊢
    interval_cases k <;> norm_num [Nat.choose] at z er ⊢ <;> omega
  have e : deg A i ≤ 30 := (card_le_univ _).trans (by simp)
  by_cases y : 14 ≤ deg A i
  · have z := grow proj (show 13 ≤ (row A i).card by unfold deg at y;omega)
      (fun _ _ p l => thirt p l (by omega) sz.le)
    rw [sz] at z
    change W A i ≤ 29*4+21 + (deg A i-13)*((29*4+21)/13) at z
    generalize deg A i = k at y e er z ⊢
    interval_cases k <;> norm_num at z er ⊢ <;> omega
  omega

theorem smalldeg {A : G} (h : Tight A) {i} (di : deg A i=10) (j) (m : j ≠ i) :
    (residual A i j).card ≤ 4 := by
  have proj : Pack (row A i) (univ.erase i) (residual A i) := packRow A h.free i
  have sz : (univ.erase i).card = 29 := by simp
  have wi : weight (univ.erase i) (residual A i)=116 := by
    have e := h.eq i; rw [di] at e; change W A i=116; omega
  apply tenEq proj di sz _ wi j (mem_erase.mpr ⟨m,mem_univ _⟩)
  intro l ml
  by_contra! u
  change (row A i).card = 10 at di
  have f := heavy proj (by omega) (by omega) ml u (by omega)
  have v := (card_le_card (proj.sub l ml)).trans di.le
  rw [sz,di,wi] at f
  generalize (residual A i l).card = k at f u v
  interval_cases k <;> norm_num [Nat.choose] at f

theorem skip11 (base : Closed []) (strong : HighClosed []) {A : G} (h : Tight A) (ht : Tight (tr A)) (i) :
    deg A i ≠ 11 := by
  intro d
  have proj : Pack (row A i) (univ.erase i) (residual A i) := packRow A h.free i
  have sz : (univ.erase i).card = 29 := by simp
  have wi : weight (univ.erase i) (residual A i)=121 := by
    have e := h.eq i; rw [d] at e; change W A i=121; omega
  have small (l) (ml : l ∈ univ.erase i) : (residual A i l).card ≤ 5 := by
    by_contra! u
    change (row A i).card = 11 at d
    have f := heavy proj (by omega) (by omega) ml u (by omega)
    have v := (card_le_card (proj.sub l ml)).trans d.le
    rw [sz,d,wi] at f
    generalize (residual A i l).card = k at f u v
    interval_cases k <;> norm_num [Nat.choose] at f
  have s := no11 base strong proj d sz (by
    intro x mx;rw [pointLoad A i x mx];have := ht.range x;omega) small
  omega
end Z

/- Endgame -/
open Finset
namespace Z
variable {A : G}

theorem balance (h : Tight A) (avoid : ∀ i, deg A i ≠ 11) :
    2*(lows A).card = (highs A).card+8 := by
  have calc1 (i : Pt) : deg A i + 2*(if deg A i=10 then 1 else 0) =
      12 + if deg A i=13 then 1 else 0 := by
    have := avoid i; have := h.range i
    split_ifs <;> omega
  have e := sum_congr (s₁:=univ) rfl (fun i _ => calc1 i)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at e
  change total A + 2*(lows A).card = 30*12 + (highs A).card at e
  rw [h.mass] at e; omega

theorem many (h : Tight A) (ht : Tight (tr A)) {i : Pt} (di : deg A i=10) :
    6 ≤ (row A i ∩ highs (tr A)).card := by
  have v := h.eq i
  rw [di,costEq A h.free] at v
  have a := sum_le_sum (s:=row A i) (f:=fun j => deg (tr A) j - 1)
    (g:=fun j => 11 + if deg (tr A) j=13 then 1 else 0) (by
      intro j _; have := ht.range j; split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a
  rw [show row A i ∩ highs (tr A) = (row A i).filter (fun j => deg (tr A) j=13) by ext;simp [highs]]
  change (row A i).card = 10 at di
  rw [di] at a
  linarith!

theorem atLeast (h : Tight A) (ht : Tight (tr A)) (e : ∀ i, deg A i ≠ 11)
    (et : ∀ i, deg (tr A) i ≠ 11) : 7 ≤ (lows (tr A)).card := by
  have b := balance h e
  have c := balance ht et
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (lows A).card by omega)
  have z := (many h ht (mem_filter.mp mi).2).trans (card_le_card inter_subset_right)
  omega

theorem atMost (h : Tight A) (ht : Tight (tr A)) (et : ∀ i, deg (tr A) i ≠ 11)
    (someHigh : 6 ≤ (highs A).card) : (lows A).card ≤ 8 := by
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (highs A).card by omega)
  have d : deg A i = 13 := (mem_filter.mp mi).2
  have w := h.eq i
  rw [d] at w
  have v : W A i = 137 := by omega
  have ex : ∃ x ∈ row A i, deg (tr A) x=10 := by
    by_contra! fail
    have a := sum_le_sum (s:=row A i) (f:=fun _ => 11) (g:=fun j => deg (tr A) j - 1)
      (by intro j mj;have := fail j mj;have := ht.range j;have := et j;omega)
    rw [sum_const,smul_eq_mul,← costEq A h.free,v] at a
    change (row A i).card=13 at d
    omega
  obtain ⟨x,mx,dx⟩ := ex
  have proj : Pack (row A i) (univ.erase i) (residual A i) := packRow A h.free i
  have sz : (univ.erase i).card = 29 := by simp
  have cap := k13 proj d sz v x mx (by rw [pointLoad A i x mx,dx])
  have s := sum_le_sum (s:=univ.erase i) (f:=fun j => (residual A i j).card+
      if j ∈ lows A then 1 else 0) (g:=fun _ => 5) (by
    intro j mj
    split
    next ml =>
      have k := smalldeg h (show deg A j = 10 from (mem_filter.mp ml).2) i (mem_erase.mp mj).1.symm
      unfold residual at *
      rw [inter_comm] at k
      omega
    next => exact cap j mj)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,sz] at s
  have eq : (univ.erase i).filter (· ∈ lows A) = lows A := by
    ext y; simp only [mem_filter,mem_erase,mem_univ,true_and,and_true,and_iff_right_iff_imp]
    intro l; have : deg A y = 10 := (mem_filter.mp l).2; rintro rfl;omega
  rw [eq] at s
  change W A i + _ ≤ _ at s
  omega

theorem block7 (h : Tight A) (ht : Tight (tr A)) (lo : 7 ≤ (lows A).card)
    (hi : (highs (tr A)).card ≤ 8) : False := by
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq lo
  let Y := highs (tr A)
  let C i := row A i ∩ Y
  have cr : ∀ i ∈ J, 6 ≤ (C i).card := fun i mi => many h ht (mem_filter.mp (sub mi)).2
  have t := sum_le_sum cr
  rw [sum_const,smul_eq_mul,sz] at t
  have t1 : 42 ≤ ∑ j ∈ Y, load J C j := by
    rw [loadTotal (fun i _ => show C i ⊆ Y from inter_subset_right)]
    exact t
  let grp j := J.filter (fun i => j ∈ C i)
  have lim (x : Finset Pt) (mx : x ∈ powersetCard 2 J) :
      (Y.filter (fun j => x ∈ powersetCard 2 (grp j))).card ≤ 4 := by
    obtain ⟨inc,c⟩ := mem_powersetCard.mp mx
    obtain ⟨i,mi,k,mk,ne⟩ := one_lt_card.mp (show 1 < x.card by omega)
    apply le_trans _ (smalldeg h ((mem_filter.mp (sub (inc mi))).2) k ne.symm)
    apply card_le_card
    intro j mj
    have e := (mem_powersetCard.mp (mem_filter.mp mj).2).1
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp (e mi)).2).1,
      (mem_inter.mp (mem_filter.mp (e mk)).2).1⟩
  have cap := sum_le_sum lim
  rw [sum_const,smul_eq_mul,card_powersetCard,sz] at cap
  let P j := powersetCard 2 (grp j)
  have s : ∀ j ∈ Y, P j ⊆ powersetCard 2 J := by
    intro j _ x mx; obtain ⟨m,n⟩ := mem_powersetCard.mp mx
    exact mem_powersetCard.mpr ⟨m.trans (filter_subset _ _),n⟩
  have q := loadTotal s
  change ∑ x ∈ powersetCard 2 J, load Y P x ≤ _ at cap
  rw [q] at cap
  unfold weight P at cap
  simp only [card_powersetCard] at cap
  have e := sum_le_sum (s:=Y) (f:=fun j => 5*load J C j) (g:=fun j => (grp j).card.choose 2 + 15)
    (by
      intro j _
      have m := (card_le_card (show grp j ⊆ J from filter_subset _ _)).trans sz.le
      change 5*(grp j).card ≤ _
      generalize (grp j).card = a at m ⊢
      interval_cases a <;> decide)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at e
  change Y.card ≤ 8 at hi
  norm_num [Nat.choose] at cap
  linarith!
end Z

namespace Z
theorem exclude352 (base : Closed []) (strong : HighClosed []) (b : Bound 30 15 176 1)
    (A : G) (h : Free A) (mass : total A=352) : False := by
  have t := makeTight A h mass b
  have u := makeTight (tr A) (trFree h) ((trTotal A).trans mass) b
  have f := skip11 base strong t u
  have g := skip11 base strong u t
  have m := atLeast u t g f
  have n := atLeast t u f g
  change 7 ≤ (lows A).card at m
  have r := balance u g
  have y := atMost u t f (by omega)
  have q := balance t f
  exact block7 t u m (by omega)
end Z

/- Complete -/
open Finset
theorem z30 : ¬ ZGoal 30 3 352 := by
  rintro ⟨A,ha,t⟩
  have hf : Z.Free A := fun r c h g => ha r c (fun _ _ => @h _ _) (fun _ _ => @g _ _)
  have eq (r : Fin 30) : ((List.finRange 30).filter (A r)).length = (Z.row A r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 30).filter (A r))]
    congr 1
    ext c
    simp [Z.row]
  simp_rw [eq] at t
  rw [← List.sum_toFinset _ (List.nodup_finRange 30),show (List.finRange 30).toFinset = univ by ext; simp] at t
  change 352 ≤ Z.total A at t
  have b : Z.Bound 30 15 176 1 := Z.allBounds 30 (by decide) (by decide)
  have e := Z.finalBound hf b
  exact Z.exclude352 Z.node0_0 Z.strong0_0 b A hf (by omega)

/- Earlier -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem wide (h : Pack X I B) (hx : X.card ≤ 13) (hi : 25 ≤ I.card)
    {i : ι} (mem : i ∈ I) (big : 6 ≤ (B i).card) (out : X.card - (B i).card ≤ 7) :
    14 * weight I B ≤ 14*(B i).card + (I.card-1)*50 +
      3*((B i).card * (X.card-(B i).card).choose 2) + 2*(X.card-(B i).card).choose 3 := by
  have hh := restrictPack h (erase_subset i I)
  have l := lin hh (h.sub i mem) 14 50 3 2 (fun _ => 0) (by
    intro j hj
    have a := h.meet j (mem_erase.mp hj).2 i mem (mem_erase.mp hj).1
    have b := card_le_card (sdiff_subset_sdiff (h.sub j (mem_erase.mp hj).2) (Subset.refl (B i)))
    rw [card_sdiff_of_subset (h.sub i mem)] at b
    have c := card_sdiff_add_card_inter (B j) (B i)
    rw [← c]
    have f := b.trans out
    generalize (B j ∩ B i).card = v at a ⊢
    generalize (B j \ B i).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  simp only [sum_const_zero,card_erase_of_mem mem,weight] at l
  unfold weight
  rw [← add_sum_erase _ _ mem]
  omega
theorem elSmall (start : Closed []) (h : Pack X I B) (hx : X.card=11)
    (hi : 25 ≤ I.card) (hu : I.card ≤ 26) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ I.card*3+32 := by
  by_contra! bad
  let P := I.filter fun i => (B i).card = 5
  let Q := I.filter fun i => (B i).card = 4
  have a := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 4 + if (B i).card=5 then 1 else 0)
    (by intro i mi; have := sm i mi; split <;> omega)
  have b := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3 + 2*(if (B i).card=5 then 1 else 0) + (if (B i).card=4 then 1 else 0))
    (by intro i mi; have := sm i mi; split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at a b
  change weight I B ≤ I.card*4+P.card at a
  change weight I B ≤ I.card*3+2*P.card+Q.card at b
  let e : X ≃ V := Fintype.equivFinOfCardEq (by simp [hx])
  let f : α → V := fun x => if m : x ∈ X then e ⟨x,m⟩ else 0
  have inj : Set.InjOn f ↑X := by
    intro x mx y my ee
    simp only [f,dif_pos (show x ∈ X from mx),dif_pos (show y ∈ X from my)] at ee
    exact congrArg Subtype.val (e.injective ee)
  let H := fun i => (B i).image f
  have size (i) (mi : i ∈ I) : (H i).card = (B i).card :=
    card_image_of_injOn (inj.mono (h.sub i mi))
  have meet (i) (mi : i ∈ I) (j) (mj : j ∈ I) (ne : i ≠ j) : (H i ∩ H j).card ≤ 2 := by
    unfold H
    rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(B i) : Set α) ⊆ ↑X from h.sub i mi) (h.sub j mj)))]
    exact card_image_le.trans (h.meet i mi j mj ne)
  have block (k : ℕ) (hk : 3 ≤ k) (J : Finset ι) (he : J=I.filter (fun i => (B i).card=k)) :
      Apart (J.image H) ∧ (∀ u ∈ J.image H, u.card=k) ∧ (J.image H).card=J.card := by
    subst J
    refine ⟨?_,?_,card_image_of_injOn ?_⟩
    · intro u mu v mv ne
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
      exact meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 (fun e => ne (congrArg H e))
    · intro u mu
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      exact (size _ (mem_filter.mp mi).1).trans (mem_filter.mp mi).2
    · intro i mi j mj eq
      by_contra ne
      obtain ⟨l,v⟩ := mem_filter.mp mi
      have t := meet i l j (mem_filter.mp mj).1 ne
      rw [← eq,inter_self,size i l,v] at t
      omega
  obtain ⟨ap,sp,cp⟩ := block 5 (by decide) P rfl
  obtain ⟨aq,sq,cq⟩ := block 4 (by decide) Q rfl
  apply start (P.image H) (Q.image H) _ id Function.injective_id (by simp)
  refine ⟨ap,aq,?_,sp,sq,by omega,by omega⟩
  intro u mu v mv
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
  obtain ⟨li,ci⟩ := mem_filter.mp mi
  obtain ⟨lj,cj⟩ := mem_filter.mp mj
  exact meet i li j lj (by rintro rfl; omega)
theorem ten25 (h : Pack X I B) (hx : X.card=10) (hi : I.card=25)
    (small : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ 101 := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    rw [show 101 = I.card*4+1 by omega]
    apply Nat.le_succ_of_le
    exact sum_le_card_nsmul I _ 4 fun i hi => by simpa using (show (B i).card ≤ 4 by have := small i hi; have := has i hi; omega)
  obtain ⟨r,hr,sr⟩ := has
  let J := I.erase r
  let S := B r
  let T := X \ S
  have ht : T.card=5 := by unfold T S; rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have de (i) (mi : i ∈ I) : (B i \ S) = B i ∩ T := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i mi e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  have split (i) (mi : i ∈ I) : (B i).card = b i + a i := by
    have := card_sdiff_add_card_inter (B i) S
    rw [de i mi] at this
    exact this.symm
  have lim (i) (mi : i ∈ J) : a i ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
  have main := add_sum_erase I (fun i => (B i).card) hr
  change (B r).card + weight J B = weight I B at main
  have jc : J.card = I.card-1 := card_erase_of_mem hr
  by_cases top : ∃ j ∈ J, b j = 5
  · obtain ⟨j,hj,e⟩ := top
    have sub : T ⊆ B j := by
      have v : B j ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by change T.card ≤ b j; omega)
      exact inter_eq_right.mp v
    have two (i) (m : i ∈ J.erase j) : b i ≤ 2 :=
      (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
        (h.meet i (mem_erase.mp (mem_erase.mp m).2).2 j (mem_erase.mp hj).2 (mem_erase.mp m).1)
    have bound := twoTwo (restrictPack h (show (J.erase j).filter (fun i => (B i).card = 4) ⊆ I from
      (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))) S T sr ht dt
      (by
        intro i mi
        obtain ⟨m,c⟩ := mem_filter.mp mi
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        change a i = 2 ∧ 2 ≤ b i
        omega)
    have q := sum_le_sum (s:=J.erase j) (f:=fun i => (B i).card)
      (g:=fun i => 3 + if (B i).card=4 then 1 else 0) (by
        intro i m
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hj,← card_filter] at q
    have w := add_sum_erase J (fun i => (B i).card) hj
    have := small j (mem_erase.mp hj).2
    unfold weight at *
    omega
  push Not at top
  have z := twoTwo (restrictPack h ((filter_subset (fun i => a i = 2 ∧ b i ≥ 2) J).trans
    (erase_subset _ _))) S T sr ht dt (fun i mi => (mem_filter.mp mi).2)
  have x : (J.filter (fun i => b i=4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i ∩ T) ∪ (B j ∩ T) ⊆ T from union_subset inter_subset_right inter_subset_right)
    have l := (card_le_card (show (B i ∩ T) ∩ (B j ∩ T) ⊆ B i ∩ B j from
      inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet i (mem_erase.mp vi).2 j (mem_erase.mp vj).2 ne)
    have w := card_union_add_card_inter (B i ∩ T) (B j ∩ T)
    unfold b at *
    omega
  have bud := tripleBudget (restrictPack h (show J ⊆ I from erase_subset _ _)) S 1 2 rfl
  simp only [Nat.choose_one_right,show S.card=5 from sr,show (X \ S).card = 5 from ht] at bud
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card)
    (g:=fun i => 9 + a i*(B i \ S).card.choose 2 +
      (if a i=2 ∧ b i ≥ 2 then 1 else 0) + 3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := top i m
       have ls := small i mi
       rw [split i mi] at ls ⊢
       rw [de i mi]
       change _ ≤ 9 + a i*(b i).choose 2 + _ + _
       have v : b i ≤ 4 := by omega
       generalize a i = l at la ls ⊢
       generalize b i = o at v ls ⊢
       interval_cases l <;> interval_cases o <;> first | decide | omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  change ∑ i ∈ J, a i*(B i \ S).card.choose 2 ≤ 50 at bud
  unfold weight at *
  omega
set_option maxHeartbeats 3000000
def lim (n k : ℕ) : ℕ :=
  if k ≤ 9 then (k.choose 3+8*(n-1))/3
  else if k=10 then (if n=26 then 101 else 104)
  else if k=11 then (if n=26 then 107 else 110)
  else if k=12 then (if n=26 then 113 else 117)
  else (if n=26 then 123 else 127) + (k-13)*9

theorem early (start : Closed []) (n : ℕ) (hn : n=26 ∨ n=27)
    (h : Pack X I B) (c : I.card=n-1) : weight I B ≤ lim n X.card := by
  by_cases sm : X.card ≤ 9
  · have z := smallK h sm
    rw [lim,if_pos sm]
    omega
  have mid (Y : Finset α) (D : ι → Finset α) (p : Pack Y I D)
      (l : 10 ≤ Y.card) (r : Y.card ≤ 13) : weight I D ≤ lim n Y.card := by
    by_cases b : ∃ j ∈ I, 6 ≤ (D j).card
    · obtain ⟨j,mj,cj⟩ := b
      have u := wide p r (by omega) mj cj (by omega)
      have v := (card_le_card (p.sub j mj)).trans r
      generalize Y.card = k at u l r ⊢
      generalize (D j).card = m at u cj v
      rw [c] at u
      rcases hn with rfl|rfl <;> interval_cases k <;> interval_cases m <;>
        norm_num [lim,Nat.choose] at u ⊢ <;> omega
    push Not at b
    have ss (i) (mi : i ∈ I) : (D i).card ≤ 5 := Nat.le_of_lt_succ (b i mi)
    have dd : Y.card=10 ∨ Y.card=11 ∨ Y.card=12 ∨ Y.card=13 := by omega
    rcases dd with e|e|e|e
    · rw [e]
      rcases hn with rfl|rfl
      · exact ten25 p e c ss
      · exact (ten p e c.ge ss).trans (by rw [c]; decide)
    · have k := elSmall start p e (by omega) (by omega) ss
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
    · have k := (small5 p e.le ss).1
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
    · obtain ⟨x,mx,lo⟩ := exists_min_image Y (load I D) (card_pos.mp (by omega))
      have lower := sum_le_sum lo
      rw [sum_const,smul_eq_mul,loadTotal p.sub,e] at lower
      have bd := (small5 (packDelete p x) (by rw [card_erase_of_mem mx,e])
        (fun i mi => (card_le_card (erase_subset _ _)).trans (ss i mi))).1
      rw [card_erase_of_mem mx,e] at bd
      have w := weightErase x I D
      rw [e]
      rcases hn with rfl|rfl <;> norm_num [lim] at * <;> omega
  by_cases big : 13 ≤ X.card
  · have u := grow h big (u:=lim n 13) (by
      intro s D p m; rw [← m]; exact mid s D p (by omega) m.le)
    rcases hn with rfl|rfl <;>
      simp [lim,sm,show X.card≠10 by omega,show X.card≠11 by omega,show X.card≠12 by omega] at u ⊢
    all_goals omega
  exact mid X B h (by omega) (by omega)

theorem b27 (start : Closed []) : Bound 27 57 627 4 := by
  intro X I B h c
  have e := early start 27 (Or.inr rfl) h c
  have l : X.card ≤ 27 := (card_le_univ X).trans (by simp)
  generalize X.card=k at e l ⊢
  interval_cases k <;> norm_num [lim,Nat.choose] at e ⊢ <;> omega

end Z

/- Verified -/
open Finset
theorem viaLinear (n k a b d : ℕ) (cap : Z.Bound n a b d)
    (strict : n * b < a*k) : ¬ ZGoal n 3 k := by
  rintro ⟨A,ha,t⟩
  have hf : Z.Free A := fun r c h g => ha r c (fun _ _ => @h _ _) (fun _ _ => @g _ _)
  have e := Z.finalBound hf cap
  have eq (r : Fin n) : ((List.finRange n).filter (A r)).length = (Z.row A r).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (A r))]
    congr 1
    ext c
    simp [Z.row]
  simp_rw [eq] at t
  rw [← List.sum_toFinset _ (List.nodup_finRange n),show (List.finRange n).toFinset = univ by ext; simp] at t
  change k ≤ Z.total A at t
  exact (Nat.not_le_of_gt strict) ((Nat.mul_le_mul_left a t).trans e)


theorem preliminary27 : ¬ ZGoal 27 3 298 :=
  viaLinear 27 298 57 627 4 (Z.b27 Z.node0_0) (by decide)

open LeapsInBounds.Zarankiewicz

theorem translate {n u : ℕ} (h : ¬ ZGoal n 3 (u+1)) : UpperBound n 3 u := by
  intro M hf
  by_contra! high
  apply h
  refine ⟨M, ?_, ?_⟩
  · intro r c hr hc
    by_contra! no
    apply hf
    refine ⟨univ.image r, univ.image c, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (show Function.Injective r from fun _ _ => hr _ _)]
      simp
    · rw [card_image_of_injective _ (show Function.Injective c from fun _ _ => hc _ _)]
      simp
    · intro x hx y hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      simpa using no i j
  · have eq (r : Fin n) : ((List.finRange n).filter (M r)).length = (Z.row M r).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (M r))]
      congr 1
      ext c
      simp [Z.row]
    simp_rw [eq]
    rw [← List.sum_toFinset _ (List.nodup_finRange n), show (List.finRange n).toFinset = univ by ext; simp]
    unfold Z.row
    unfold ones at high
    simp only [card_filter, Fintype.sum_prod_type] at high ⊢
    exact high

theorem upper_27_3_297 : UpperBound 27 3 297 := translate preliminary27
theorem upper_28_3_313 : UpperBound 28 3 313 := translate z28
theorem upper_29_3_332 : UpperBound 29 3 332 := translate z29
theorem upper_30_3_351 : UpperBound 30 3 351 := translate z30

end LeapsInBounds.Proofs.ZarankiewiczProjection
