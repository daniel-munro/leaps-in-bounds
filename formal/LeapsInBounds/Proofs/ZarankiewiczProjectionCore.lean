import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import LeapsInBounds.Statements.Zarankiewicz

/-!
Common lemmas for square K₃,₃-free matrices of orders 27–30.

For a marked row with k neighbors the other rows project to blocks on k
points. Intersections have size at most two. Sum the local bounds in both
orientations to cancel the load terms. For k = 11 we certify the finite
packing argument via masks. A relabeling must admit a left inverse on
all eleven points. At a terminal family the remaining four-sets form a
compatibility graph. A Tree certificate either splits on a pivot or
covers the remaining vertices with independent sets.

Related methods: Davies, Gill and Horsley (arXiv:2411.18842), Jason Davies
(github.com/jasondavies/zarankiewicz-numbers) and pinetail-a's projection
enumeration (github.com/pinetail-a/zarankiewicz).
-/

namespace LeapsInBounds.Proofs.ZarankiewiczProjection

/- Frame -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

structure Pack (X : Finset α) (I : Finset ι) (B : ι → Finset α) : Prop where
  sub : ∀ i ∈ I, B i ⊆ X
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ 2

def weight (I : Finset ι) (B : ι → Finset α) := ∑ i ∈ I, (B i).card

def load (I : Finset ι) (B : ι → Finset α) (x : α) := (I.filter (x ∈ B ·)).card
variable {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem sumLoads (s : Finset α) (I : Finset ι) (B : ι → Finset α) :
    ∑ x ∈ s, load I B x = ∑ i ∈ I, (s ∩ B i).card := by
  unfold load
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1


theorem loadTotal (h : ∀ i ∈ I, B i ⊆ X) :
    ∑ x ∈ X, load I B x = weight I B := by
  rw [sumLoads]
  exact sum_congr rfl fun i hi => by rw [inter_eq_right.mpr (h i hi)]

theorem packDelete (h : Pack X I B) (x : α) :
    Pack (X.erase x) I (fun i => (B i).erase x) := by
  constructor
  · exact fun i hi => erase_subset_erase _ (h.sub i hi)
  · intro i hi j hj hn
    exact (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
      (h.meet i hi j hj hn)

theorem weightErase (x : α) (I : Finset ι) (B : ι → Finset α) :
    weight I (fun i => (B i).erase x) + load I B x = weight I B := by
  unfold weight load
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : x ∈ B i
  · simpa [hi] using card_erase_add_one hi
  · simp [hi,erase_eq_of_notMem hi]

theorem countTriples (h : Pack X I B) :
    ∑ i ∈ I, (B i).card.choose 3 ≤ X.card.choose 3 := by
  simp only [← card_powersetCard]
  have dis : (I : Set ι).PairwiseDisjoint (fun i => powersetCard 3 (B i)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro t ht ht'
    have a := mem_powersetCard.mp ht
    have b := mem_powersetCard.mp ht'
    have := (card_le_card (subset_inter a.1 b.1)).trans (h.meet i hi j hj ne)
    omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro s hs
  obtain ⟨i,hi,hsi⟩ := mem_biUnion.mp hs
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp hsi
  exact mem_powersetCard.mpr ⟨ha.trans (h.sub i hi),hb⟩

theorem smallK (h : Pack X I B) (k : X.card ≤ 9) :
    3 * weight I B ≤ X.card.choose 3 + I.card*8 := by
  unfold weight
  rw [mul_sum]
  refine le_trans ?_ (Nat.add_le_add_right (countTriples h) _)
  rw [← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have l := (card_le_card (h.sub i hi)).trans k
  generalize (B i).card = d at *
  interval_cases d <;> decide

theorem grow (h : Pack X I B) {u : ℕ} (hx : 13 ≤ X.card)
    (base : ∀ (s : Finset α) (D : ι → Finset α), Pack s I D → s.card = 13 → weight I D ≤ u) :
    weight I B ≤ u + (X.card-13)*(u/13) := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    by_cases e : X.card = 13
    · simpa [e] using base X B h e
    have k : X.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,mem,min⟩ := exists_min_image X (load I B) k
    have de := card_erase_of_mem mem
    have he := ih _ (erase_ssubset mem) (packDelete h x) (by omega)
    have lt := weightErase x I B
    have lower : (X.card-1) * load I B x ≤ weight I (fun i => (B i).erase x) := by
      have h' := sum_le_sum min
      rw [sum_const,smul_eq_mul, loadTotal h.sub] at h'
      rw [Nat.sub_mul]
      omega
    have ll : load I B x ≤ u/13 := by
      by_contra! h1
      have eq : X.card - 1 = 13 + ((X.erase x).card - 13) := by omega
      rw [eq,add_mul] at lower
      have := Nat.mul_le_mul_left ((X.erase x).card - 13) (Nat.le_of_lt h1)
      omega
    rw [show X.card-13=(X.erase x).card-13+1 by omega, Nat.add_mul]
    omega
end Z

/- Global -/
open Finset
namespace Z
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
def row (A : Mat n) (i : Fin n) := univ.filter (A i · = true)
def tr (A : Mat n) : Mat n := fun i j => A j i
def total (A : Mat n) := weight univ (row A)
def Free (A : Mat n) :=
  ∀ r c : Fin 3 → Fin n, Function.Injective r → Function.Injective c →
    ∃ i j, A (r i) (c j) = false

theorem trFree {A : Mat n} (h : Free A) : Free (tr A) := by
  intro r c a b
  obtain ⟨i,j,hij⟩ := h c r b a
  exact ⟨j,i,hij⟩

theorem trTotal (A : Mat n) : total (tr A) = total A := by
  unfold total weight row tr
  simp only [card_filter]
  rw [sum_comm]

theorem packRow (A : Mat n) (h : Free A) (r : Fin n) :
    Pack (row A r) (univ.erase r) (fun j => row A r ∩ row A j) := by
  refine ⟨fun _ _ => inter_subset_left, ?_⟩
  intro i hi j hj ij
  by_contra! hb
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hb
  let f := (Fintype.equivFinOfCardEq (show Fintype.card t = 3 by simpa)).symm
  let R : Fin 3 → Fin n := ![r,i,j]
  have inj : Function.Injective R := by
    have ir := (mem_erase.mp hi).1
    have jr := (mem_erase.mp hj).1
    intro a b e
    have aux (c : Fin 3) : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases aux a with rfl|rfl|rfl <;> rcases aux b with rfl|rfl|rfl <;> simp [R,ir,jr,ij,Ne.symm ir,Ne.symm jr,Ne.symm ij] at e ⊢
  obtain ⟨a,b,ba⟩ := h R (fun x => (f x).val) inj (fun _ _ e => f.injective (Subtype.ext e))
  have hx := ht (f b).property
  simp only [mem_inter,row,mem_filter,mem_univ,true_and] at hx
  have aux : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases aux with rfl|rfl|rfl <;> simp [R,hx.1.1,hx.1.2,hx.2.2] at ba

def cost (A : Mat n) (r : Fin n) :=
  weight (univ.erase r) (fun j => row A r ∩ row A j)

theorem costSum (A : Mat n) :
    ∑ r, cost A r = ∑ c, (row (tr A) c).card * ((row (tr A) c).card-1) := by
  have eq (r : Fin n) : cost A r =
      ∑ c, if A r c = true then (row (tr A) c).card-1 else 0 := by
    unfold cost weight
    simp only [show ∀ i j, row A i ∩ row A j =
        univ.filter (fun c => A i c = true ∧ A j c = true) from
        fun i j => by ext; simp [row],card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    by_cases hc : A r c = true
    · simp only [hc,true_and,if_true]
      rw [← card_filter, filter_erase]
      exact card_erase_of_mem (s:=row (tr A) c) (by exact mem_filter.mpr ⟨mem_univ _,hc⟩ : r ∈ row (tr A) c)
    · simp [hc]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

def Bound (n a b d : ℕ) := ∀ (X I : Finset (Fin n)) (B : Fin n → Finset (Fin n)),
  Pack X I B → I.card = n-1 →
    a * X.card + d * weight I B ≤ d * (X.card*(X.card-1)) + b

theorem side {A : Mat n} (h : Free A) {a b d : ℕ} (bound : Bound n a b d) :
    a * total A + d * ∑ r, cost A r ≤ d * ∑ c, cost (tr A) c + n*b := by
  rw [costSum (tr A)]
  unfold total weight
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have ne : (∑ _ : Fin n, b) = n*b := by simp
  rw [← ne,← sum_add_distrib]
  exact sum_le_sum fun r _ => bound _ _ _ (packRow A h r) (by simp)

theorem finalBound {A : Mat n} (h : Free A) {a b d : ℕ} (bound : Bound n a b d) :
    a * total A ≤ n*b := by
  have ha := side h bound
  have hb := side (trFree h) bound
  rw [trTotal] at hb
  change _ ≤ d * ∑ r, cost A r + n*b at hb
  omega
end Z

/- Rank -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}
theorem fiveBound (h : Pack X I B) (k : X.card ≤ 12)
    (size : ∀ i ∈ I, (B i).card = 5) : I.card ≤ X.card := by
  let v (i : I) (x : X) : ℚ := if x.val ∈ B i then 1 else 0
  have val (i j : I) : (∑ x : X, v i x * v j x) = ((B i ∩ B j).card : ℚ) := by
    let S : Finset X := univ.filter fun x => x.val ∈ B i ∧ x.val ∈ B j
    have eq : S.image Subtype.val = B i ∩ B j := by
      ext x
      simp [S]
      exact fun hi _ => h.sub i i.property hi
    rw [← eq,card_image_of_injective _ Subtype.val_injective]
    unfold S
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    unfold v
    split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_one,mul_one,one_mul,mul_zero,zero_mul] <;> tauto
  have vs (i : I) : (∑ x : X, v i x) = 5 := by
    have p := val i i
    rw [inter_self,size _ i.property] at p
    have q (x : X) : v i x * v i x = v i x := by simp [v]
    simpa only [q,Nat.cast_ofNat] using p
  have lin : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    let w (f : I → ℚ) (x : X) := ∑ i, f i * v i x
    have wg (x : X) : w g x = 0 := by
      simpa [w,Finset.sum_apply] using congrFun hg x
    have ws (f : I → ℚ) : (∑ x : X, w f x) = (∑ i, f i)*5 := by
      unfold w
      rw [sum_comm,sum_mul]
      exact sum_congr rfl fun i _ => by rw [← mul_sum,vs]
    have gs : ∑ i, g i = 0 := by
      have e := ws g
      simp [wg] at e
      exact e
    have ww (f : I → ℚ) : (∑ x : X, w f x ^ 2) =
        ∑ i, ∑ j, f i * f j * ((B i ∩ B j).card : ℚ) := by
      simp_rw [← val, mul_sum]
      unfold w
      simp_rw [sq, sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
    let b (i : I) := |g i|
    let T := ∑ i, b i
    have est (i j : I) :
        b i*b j*((B i ∩ B j).card : ℚ) - g i*g j*((B i ∩ B j).card : ℚ)
        ≤ (b i*b j-g i*g j)*2 := by
      have u : 0 ≤ b i*b j-g i*g j := by
        unfold b
        rw [← abs_mul]
        exact sub_nonneg.mpr (le_abs_self _)
      rw [← sub_mul]
      by_cases e : i=j
      · subst j
        simp [b,← sq_abs,← sq]
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.meet _ i.property _ j.property (fun m => e (Subtype.ext m))) u
    have upper : (∑ x : X, w b x ^ 2) ≤ T*T*2 := by
      have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => est i j
      simp only [sum_sub_distrib,← sum_mul,← mul_sum] at e
      rw [← ww, ← ww] at e
      rw [gs] at e
      simpa [wg,T] using e
    by_contra bad
    have tp : 0 < T := sum_pos' (fun i _ => abs_nonneg _) ⟨a,mem_univ _,abs_pos.mpr bad⟩
    have bot := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (12*w b x - 5*T))
    have form (x : X) : (12*w b x - 5*T)^2 = 144*(w b x)^2 - 120*T*w b x + 25*T^2 := by ring
    simp only [form,sum_add_distrib,sum_sub_distrib,← mul_sum,ws,sum_const,card_univ,
      Fintype.card_coe,nsmul_eq_mul] at bot
    have q : (X.card : ℚ) * (25*T^2) ≤ 12 * (25*T^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by positivity)
    change 0 ≤ 144 * _ - 120 * T * (T * 5) + _ at bot
    nlinarith [sq_pos_of_pos tp]
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
end Z

/- Budget -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tripleBudget (h : Pack X I B) (S : Finset α) (a b : ℕ) (eq : a+b=3) :
    (∑ i ∈ I, (B i ∩ S).card.choose a * (B i \ S).card.choose b) ≤
    S.card.choose a * (X \ S).card.choose b := by
  let U (i : ι) := powersetCard a (B i ∩ S) ×ˢ powersetCard b (B i \ S)
  have dis : (I : Set ι).PairwiseDisjoint U := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hu hv
    simp only [U,mem_product,mem_powersetCard] at hu hv
    have hh : u ∪ v ⊆ B i ∩ B j := by
      intro x hx
      rcases mem_union.mp hx with H | H
      · exact mem_inter.mpr ⟨(mem_inter.mp (hu.1.1 H)).1,(mem_inter.mp (hv.1.1 H)).1⟩
      · exact mem_inter.mpr ⟨(mem_sdiff.mp (hu.2.1 H)).1,(mem_sdiff.mp (hv.2.1 H)).1⟩
    have hd : Disjoint u v := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hu.2.1 hy)).2 (mem_inter.mp (hu.1.1 hx)).2
    have tt := (card_le_card hh).trans (h.meet i hi j hj ne)
    rw [card_union_of_disjoint hd,hu.1.2,hu.2.2] at tt
    omega
  have sub : I.biUnion U ⊆ powersetCard a S ×ˢ powersetCard b (X \ S) := by
    intro t ht
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ht
    simp only [U, mem_product, mem_powersetCard] at *
    exact ⟨⟨hi'.1.1.trans inter_subset_right, hi'.1.2⟩,
      ⟨hi'.2.1.trans (sdiff_subset_sdiff (h.sub i hi) (Subset.refl _)),hi'.2.2⟩⟩
  simpa only [card_biUnion dis,U,card_product,card_powersetCard] using card_le_card sub

theorem restrictPack (h : Pack X I B) {J : Finset ι} (sub : J ⊆ I) : Pack X J B :=
  ⟨fun i hi => h.sub i (sub hi), fun i hi j hj => h.meet i (sub hi) j (sub hj)⟩

theorem lin (h : Pack X I B) {S : Finset α} (ss : S ⊆ X)
    (d r p q : ℕ) (extra : ι → ℕ)
    (aux : ∀ i ∈ I, d * (B i).card + extra i ≤ r +
      p * ((B i ∩ S).card * (B i \ S).card.choose 2) + q * (B i \ S).card.choose 3) :
    d * weight I B + ∑ i ∈ I, extra i ≤ I.card*r +
      p * (S.card * (X.card-S.card).choose 2) + q * (X.card-S.card).choose 3 := by
  have a := tripleBudget h S 1 2 rfl
  have b := tripleBudget h S 0 3 rfl
  simp only [Nat.choose_one_right,Nat.choose_zero_right,one_mul,card_sdiff_of_subset ss] at a b
  have s := sum_le_sum aux
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at s
  exact s.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left p a) _) (Nat.mul_le_mul_left q b))

theorem heavy (h : Pack X I B) (hx : X.card ≤ 12) (hi : 26 ≤ I.card)
    {i : ι} (mem : i ∈ I) (big : 6 ≤ (B i).card) (out : X.card - (B i).card ≤ 5) :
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
end Z

/- Ten -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem pairPack (h : Pack X I B) {x : α} (all : ∀ i ∈ I, x ∈ B i) (s : Finset α) (hx : x ∉ s) :
    ∑ i ∈ I, (B i ∩ s).card.choose 2 ≤ s.card.choose 2 := by
  let U (i : ι) := powersetCard 2 (B i ∩ s)
  have dis : (I : Set ι).PairwiseDisjoint U := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨su,cu⟩ := mem_powersetCard.mp hu
    have t := (mem_powersetCard.mp hv).1
    have sub : insert x u ⊆ B i ∩ B j :=
      insert_subset (mem_inter.mpr ⟨all i hi, all j hj⟩)
        (subset_inter (su.trans inter_subset_left) (t.trans inter_subset_left))
    have := (card_le_card sub).trans (h.meet i hi j hj ne)
    rw [card_insert_of_notMem (fun he => hx (mem_inter.mp (su he)).2),cu] at this
    omega
  have sub : I.biUnion U ⊆ powersetCard 2 s := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hi).1.trans inter_subset_right,(mem_powersetCard.mp hi).2⟩
  simpa only [card_biUnion dis,U,card_powersetCard] using card_le_card sub

theorem twoTwo (h : Pack X I B) (S : Finset α) (T : Finset α)
    (hs : S.card=5) (ht : T.card=5) (hd : Disjoint S T)
    (sizes : ∀ i ∈ I, (B i ∩ S).card=2 ∧ 2 ≤ (B i ∩ T).card) : I.card ≤ 20 := by
  let f i := B i ∩ S
  have eq := sum_fiberwise_of_maps_to (t:=S.powersetCard 2) (s:=I) (g:=f)
    (fun i hi => mem_powersetCard.mpr ⟨inter_subset_right,(sizes i hi).1⟩) (fun _ => (1:ℕ))
  have a := sum_le_card_nsmul (S.powersetCard 2) (fun p => ∑ i ∈ I with f i = p, (1:ℕ)) 2 (by
    intro p hp
    let J := I.filter (fun i => f i = p)
    have pc := (mem_powersetCard.mp hp).2
    have dis : (J : Set ι).PairwiseDisjoint (fun i => B i ∩ T) := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro x xi xj
      have mi := mem_filter.mp (show i ∈ J from hi)
      have mj := mem_filter.mp (show j ∈ J from hj)
      have sp : p ⊆ B i ∩ B j := subset_inter (by rw [← mi.2]; exact inter_subset_left)
        (by rw [← mj.2]; exact inter_subset_left)
      have xp : x ∉ p := fun z => disjoint_left.mp hd ((mem_powersetCard.mp hp).1 z) (mem_inter.mp xi).2
      have bd := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp xi).1,(mem_inter.mp xj).1⟩) sp)).trans
        (h.meet i mi.1 j mj.1 ne)
      rw [card_insert_of_notMem xp,pc] at bd
      omega
    have b := card_le_card (show J.biUnion (fun i => B i ∩ T) ⊆ T from
       biUnion_subset.mpr (fun _ _ => inter_subset_right))
    rw [card_biUnion dis,ht] at b
    have c := (sum_le_sum (s:=J) (fun i hi => (sizes i (mem_filter.mp hi).1).2)).trans b
    simp only [sum_const,smul_eq_mul] at c ⊢
    change J.card*1 ≤ 2
    omega)
  rw [eq] at a
  simp [hs,card_powersetCard] at a
  exact a

theorem ten (h : Pack X I B) (hx : X.card=10) (hi : 26 ≤ I.card)
    (small : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ 4*I.card := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    rw [Nat.mul_comm]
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
end Z

/- Twelve -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem small5 (h : Pack X I B) (k : X.card ≤ 12)
    (s : ∀ i ∈ I, (B i).card ≤ 5) :
    weight I B ≤ I.card*4 + X.card ∧
    (I.card*4 + X.card ≤ weight I B → ∀ i ∈ I, 4 ≤ (B i).card) := by
  let P := I.filter (fun i => (B i).card = 5)
  have u := fiveBound (restrictPack h (show P ⊆ I from filter_subset _ _)) k
    (fun i mi => (mem_filter.mp mi).2)
  let g i := 4 + if (B i).card = 5 then 1 else 0
  have eq : I.card*4 + P.card = ∑ i ∈ I, g i := by
    unfold P g
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_filter]
  have l (i) (mi : i ∈ I) : (B i).card ≤ g i := by
    have := s i mi
    unfold g
    split <;> omega
  unfold weight
  constructor
  · have := sum_le_sum l
    omega
  intro e i mi
  by_contra! bad
  have v := sum_lt_sum l ⟨i,mi,show (B i).card < g i by unfold g; omega⟩
  omega

theorem special (h : Pack X I B) {S T : Finset α} (ss : S ⊆ X) (tt : T ⊆ X \ S)
    (sc : S.card = 6) (tc : 5 ≤ T.card) (xc : X.card=12)
    (lim : ∀ i ∈ I, (B i ∩ S).card ≤ 2 ∧ (B i ∩ T).card ≤ 2) :
    weight I B ≤ I.card*4+7 := by
  let J := I.filter fun i => 5 ≤ (B i).card
  let R := (X \ S) \ T
  have rc : R.card ≤ 1 := by
    unfold R
    rw [card_sdiff_of_subset tt,card_sdiff_of_subset ss]; omega
  have facts (i) (mi : i ∈ I) :
      (B i).card ≤ 5 ∧ (5 ≤ (B i).card →
      (B i ∩ S).card = 2 ∧ (B i ∩ T).card = 2 ∧ R ⊆ B i ∧ R.card = 1) := by
    obtain ⟨l,r⟩ := lim i mi
    have a := card_sdiff_add_card_inter (B i) S
    have b := card_sdiff_add_card_inter (B i \ S) T
    rw [show (B i \ S) ∩ T = B i ∩ T by
      ext x; simp only [mem_inter,mem_sdiff]; exact ⟨fun e => ⟨e.1.1,e.2⟩,
        fun e => ⟨⟨e.1,(mem_sdiff.mp (tt e.2)).2⟩,e.2⟩⟩] at b
    have sub : ((B i \ S) \ T) ⊆ R := sdiff_subset_sdiff (sdiff_subset_sdiff (h.sub i mi) (Subset.refl _)) (Subset.refl _)
    have := card_le_card sub
    refine ⟨by omega,fun e => ⟨by omega,by omega,?_,by omega⟩⟩
    rw [← eq_of_subset_of_card_le sub (by omega)]
    exact sdiff_subset.trans sdiff_subset
  have jcard : J.card ≤ 7 := by
    by_cases j0 : J.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp j0]
    obtain ⟨j,mj⟩ := j0
    have ju (i) (mi : i ∈ J) := (facts i (mem_filter.mp mi).1).2 (mem_filter.mp mi).2
    have r1 := (ju j mj).2.2.2
    have t5 : T.card = 5 := by
      unfold R at r1
      rw [card_sdiff_of_subset tt,card_sdiff_of_subset ss] at r1; omega
    obtain ⟨x,mx⟩ := card_pos.mp (show R.card > 0 by omega)
    let U (i : ι) := (B i ∩ S) ×ˢ (B i ∩ T)
    have dis : (J : Set ι).PairwiseDisjoint U := by
      intro i mi j mj ne
      apply disjoint_left.mpr
      rintro ⟨y,z⟩ a b
      simp only [U,mem_product,mem_inter] at a b
      have s1 : ({x,y,z} : Finset α) ⊆ B i ∩ B j := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
        exact ⟨⟨(ju i mi).2.2.1 mx,(ju j mj).2.2.1 mx⟩,⟨a.1.1,b.1.1⟩,⟨a.2.1,b.2.1⟩⟩
      have xy : x ≠ y := by rintro rfl; exact (mem_sdiff.mp (mem_sdiff.mp mx).1).2 a.1.2
      have xz : x ≠ z := by rintro rfl; exact (mem_sdiff.mp mx).2 a.2.2
      have yz : y ≠ z := by rintro rfl; exact (mem_sdiff.mp (tt a.2.2)).2 a.1.2
      have l := (card_le_card s1).trans (h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne)
      simp [xy,xz,yz] at l
    have t := card_le_card (show J.biUnion U ⊆ S ×ˢ T by
      apply biUnion_subset.mpr
      intro i _
      exact product_subset_product inter_subset_right inter_subset_right)
    rw [card_biUnion dis,card_product,sc,t5] at t
    have a : (∑ i ∈ J, (U i).card) = J.card*4 := by
      apply sum_eq_card_nsmul
      intro i mi
      rw [show (U i).card = _ from card_product _ _, (ju i mi).1,(ju i mi).2.1]
    omega
  have q := sum_le_sum (s:=I) (f:=fun i => (B i).card) (g:=fun i => 4+if 5 ≤ (B i).card then 1 else 0)
    (by intro i mi; have := (facts i mi).1; split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at q
  exact q.trans (Nat.add_le_add_left jcard _)
end Z

/- Caps -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem tw (h : Pack X I B) (hx : X.card=12) (hi : 27 ≤ I.card) (hu : I.card ≤ 29) :
    weight I B ≤ I.card*4+12 ∧
    (weight I B = I.card*4+12 → 28 ≤ I.card → ∀ i ∈ I, 4 ≤ (B i).card) ∧
    (weight I B = I.card*4+12 → 29 ≤ I.card → ∀ i ∈ I, (B i).card ≤ 5) := by
  obtain ⟨r,hr,ma⟩ := exists_max_image I (fun i => (B i).card) (card_pos.mp (by omega))

  by_cases a : (B r).card ≤ 5
  · have u := small5 h (by omega) (fun i mi => (ma i mi).trans a)
    rw [hx] at u
    exact ⟨u.1,fun e _ => u.2 e.ge,fun _ _ i mi => (ma i mi).trans a⟩
  suffices weight I B < I.card*4+12 ∨
      (weight I B = I.card*4+12 ∧ I.card < 29 ∧ (28 ≤ I.card → ∀ i ∈ I, 4 ≤ (B i).card)) by
    rcases this with ht|⟨e,l,s⟩
    · exact ⟨ht.le,fun e => by omega,fun e => by omega⟩
    · exact ⟨e.le,fun _ => s,fun _ w => by omega⟩
  have cr := (card_le_card (h.sub r hr)).trans hx.le
  by_cases l : 7 ≤ (B r).card
  · left
    have t := heavy h hx.le (by omega) hr (by omega) (by omega)
    rw [hx] at t
    generalize (B r).card = k at l cr t
    interval_cases k <;> norm_num [Nat.choose] at t <;> omega
  have sr : (B r).card=6 := by omega
  by_cases mx : ∃ j ∈ I.erase r, 5 ≤ (B j \ B r).card
  · left
    obtain ⟨j,hj,uj⟩ := mx
    have jm := (mem_erase.mp hj).2
    have sub : (I.erase r).erase j ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
    have t := special (restrictPack h sub) (h.sub r hr)
      (sdiff_subset_sdiff (h.sub j jm) (Subset.refl _)) sr uj hx (by
        intro i mi
        exact ⟨h.meet i (sub mi) r hr (mem_erase.mp (mem_erase.mp mi).2).1,
          (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
            (h.meet i (sub mi) j jm (mem_erase.mp mi).1)⟩)
    rw [card_erase_of_mem hj,card_erase_of_mem hr] at t
    unfold weight at *
    rw [← add_sum_erase _ _ hr,← add_sum_erase _ _ hj]
    have := ma j jm
    omega
  push Not at mx
  let E i := if (B i).card ≤ 3 then 5 else 0
  have t := lin (restrictPack h (erase_subset r I)) (h.sub r hr) 9 32 2 1 E (by
    intro i mi
    have d := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
    have f : (B i \ B r).card ≤ 4 := by have := mx i mi; omega
    unfold E
    rw [← card_sdiff_add_card_inter (B i) (B r)]
    generalize (B i ∩ B r).card = v at d ⊢
    generalize (B i \ B r).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  rw [card_erase_of_mem hr,hx,sr] at t
  norm_num [Nat.choose] at t
  have w : weight I B = 6+weight (I.erase r) B := by
    unfold weight; rw [← add_sum_erase _ _ hr,sr]
  by_cases low : weight I B < I.card*4+12
  · exact Or.inl low
  refine Or.inr ⟨by omega,by omega,?_⟩
  intro e j mj
  by_cases m : j=r
  · subst j; omega
  have b := single_le_sum (f:=E) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨m,mj⟩)
  by_contra! bad
  rw [show E j = 5 by simp [E,show (B j).card ≤ 3 by omega]] at b
  omega

theorem thirt (h : Pack X I B) (hx : X.card=13) (hi : 27 ≤ I.card) (hu : I.card ≤ 29) :
    weight I B ≤ I.card*4+21 := by
  by_contra! bad
  obtain ⟨x,mx,l⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have del := packDelete h x
  have t := tw del (by rw [card_erase_of_mem mx,hx]) hi hu
  have q := sum_le_sum l
  rw [sum_const,smul_eq_mul,loadTotal h.sub,hx] at q
  have w := weightErase x I B
  have m : load I B x = 10 := by omega
  have eq : weight I (fun i => (B i).erase x) = I.card*4+12 := by omega
  have big : ∀ i ∈ I, 4 ≤ ((B i).erase x).card := by
    by_cases he : 28 ≤ I.card
    · exact t.2.1 eq he
    have small (i) (mi : i ∈ I) : (B i).card ≤ 5 := by
      have low := sum_le_sum (s:=B i) (fun y hy => l y (h.sub i mi hy))
      rw [sum_const,smul_eq_mul,m,sumLoads,← add_sum_erase _ _ mi,inter_self] at low
      have cap := sum_le_card_nsmul (I.erase i) (fun j => (B i ∩ B j).card) 2
        (fun j hj => h.meet i mi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      rw [smul_eq_mul,card_erase_of_mem mi] at cap
      omega
    exact (small5 del (by rw [card_erase_of_mem mx,hx]) (fun i mi =>
      (card_le_card (erase_subset _ _)).trans (small i mi))).2 (by rw [eq,card_erase_of_mem mx,hx])
  let J := I.filter (x ∈ B ·)
  change J.card = 10 at m
  let A (i : ι) := (B i).erase x
  have target : 40 ≤ weight J A := by
    have e := sum_le_sum (s:=J) (fun i mi => big i (mem_filter.mp mi).1)
    rw [sum_const,smul_eq_mul,m] at e
    exact e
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
  omega
end Z

/- Encoding -/
open Finset
namespace Z
abbrev V := Fin 11
def bits (x i : ℕ) : Bool := decide (x / 2^i % 2 = 1)
def D (x : ℕ) : Finset V := univ.filter fun i => bits x i.val
def digits (x : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => digits x k + x / 2^k % 2
def pc (x : ℕ) := digits x 11
theorem pcD (x : ℕ) : (D x).card = pc x := by
  have ff (n) : (∑ i ∈ range n, x / 2^i % 2) = digits x n := by
    induction n <;> simp [*,digits,sum_range_succ]
  unfold D pc
  rw [card_filter,← ff,Finset.sum_range]
  apply sum_congr rfl
  intro i _
  simp [bits]
  split <;> omega

theorem packBits (d : ℕ) (p : ℕ → Bool) : ∃ m < 2^d, ∀ i < d, m.testBit i = p i := by
  induction d generalizing p with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ d ih =>
    obtain ⟨m,l,t⟩ := ih (fun i => p (i+1))
    refine ⟨2*m + (p 0).toNat,by rw [pow_succ]; cases p 0 <;> simp <;> omega,?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases p 0 <;> simp [Nat.add_mod,Nat.mul_mod]
    | succ i =>
      rw [Nat.testBit_succ, show (2*m+(p 0).toNat)/2 = m by cases p 0 <;> simp <;> omega]
      exact t i (by omega)
theorem encode (S : Finset V) : ∃ m < 2048, D m = S := by
  obtain ⟨m,l,h⟩ := packBits 11 (fun i => decide ((⟨i%11,by omega⟩ : V) ∈ S))
  refine ⟨m,l,?_⟩
  ext i
  have e : (⟨i.val%11,by omega⟩ : V) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have a := h i i.isLt
  rw [e,Nat.testBit_eq_decide_div_mod_eq] at a
  unfold D
  rw [mem_filter, and_iff_right (mem_univ _)]
  unfold bits
  rw [a,decide_eq_true_eq]
def ok (x y : ℕ) := decide (pc (x &&& y) ≤ 2)
theorem okD (x y : ℕ) : ok x y = true ↔ (D x ∩ D y).card ≤ 2 := by
  have e : D x ∩ D y = D (x &&& y) := by
    ext i
    simp [D,bits,← Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_and]
  simp [e,pcD,ok]
def pool (k : ℕ) := (List.range 2048).filter fun x => pc x == k
def cand (k : ℕ) (s : List ℕ) := (pool k).filter fun x => s.all (ok x)
def πm (p : ℕ) (i : V) : V := ⟨(p / 16^i.val % 16) % 11,by omega⟩
def vs := List.finRange 11
def invTest (p q : ℕ) := vs.all fun i => πm q (πm p i) == i
theorem permInj {p q : ℕ} (h : invTest p q) : Function.Injective (πm p) := by
  apply Function.LeftInverse.injective (g:=πm q)
  exact fun i => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
def chk (p y x : ℕ) := vs.all fun i => bits y i.val == bits x (πm p i).val
theorem renameD {p q x y : ℕ} (h : invTest p q) (r : chk p y x) :
    (D y).image (πm p) = D x := by
  have onto := Finite.surjective_of_injective (permInj h)
  ext j
  obtain ⟨i,rfl⟩ := onto j
  have hh : πm p i ∈ image (πm p) (D y) ↔ i ∈ D y := by
    simp [mem_image,(permInj h).eq_iff]
  rw [hh]
  have e := beq_iff_eq.mp (List.all_eq_true.mp r i (List.mem_finRange i))
  simp [D,e]
end Z

/- Cover -/
open Finset
namespace Z
abbrev Family := Finset (Finset V)
def Apart (Q : Family) := ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (u ∩ v).card ≤ 2
def R (f : V → V) (x : ℕ) := (D x).image f
def Fits (Q : Family) (f : V → V) (s : List ℕ) :=
  ∀ u ∈ Q, ∃ x ∈ s, R f x = u
theorem okR {f : V → V} (hj : Function.Injective f) (x y : ℕ) :
    ok x y = true ↔ (R f x ∩ R f y).card ≤ 2 := by
  unfold R
  rw [← image_inter _ _ hj,card_image_of_injective _ hj,okD]
theorem label {f : V → V} (hj : Function.Injective f) {k : ℕ} {u : Finset V}
    (size : u.card=k) : ∃ x ∈ pool k, R f x = u := by
  let g := Equiv.ofBijective f ⟨hj,Finite.surjective_of_injective hj⟩
  obtain ⟨x,l,h⟩ := encode (u.image g.symm)
  have p : R f x = u := by
    change image g (D x) = _
    rw [h,image_image]; simp
  have c := congrArg Finset.card p
  rw [R,card_image_of_injective _ hj,pcD,size] at c
  exact ⟨x,by simp [pool,l,c],p⟩

inductive Tree where
  | leaf (c : List (List ℕ))
  | fork (x : ℕ) (yes no : Tree)
def coloring (C : List (List ℕ)) :=
  C.all fun a => a.all fun i => a.all fun j => !(ok i j)
def verify (s : List ℕ) (k : ℕ) : Tree → Bool
  | .leaf c => c.length ≤ k && coloring c && s.all (fun i => c.any (fun a => a.contains i))
  | .fork x y n => 0 < k && verify (s.filter (ok x)) (k-1) y &&
      verify (s.filter (· != x)) k n
theorem cert {f : V → V} (hj : Function.Injective f) (T : Tree)
    {s : List ℕ} {Q : Family} {k : ℕ} (ap : Apart Q) (cov : Fits Q f s)
    (t : verify s k T = true) : Q.card ≤ k := by
  induction T generalizing Q s k with
  | leaf c =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at t
    have h : ∀ u ∈ Q, ∃ a ∈ c.toFinset, ∃ x ∈ a, R f x = u := by
      intro u hu
      obtain ⟨i,hi,ui⟩ := cov u hu
      obtain ⟨a,ha,ia⟩ := List.any_eq_true.mp (List.all_eq_true.mp t.2 i hi)
      exact ⟨a,List.mem_toFinset.mpr ha,i,by simpa using ia,ui⟩
    choose! g h1 h2 using h
    have b : Q.card ≤ c.toFinset.card := by
      apply card_le_card_of_injOn g h1
      intro u hu v hv e
      obtain ⟨i,hi,ui⟩ := h2 u hu
      obtain ⟨j,hj',vj⟩ := h2 v hv
      rw [← e] at hj'
      have col := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        t.1.2 _ (List.mem_toFinset.mp (h1 u hu))) _ hi) _ hj'
      by_contra ne
      have r := (okR hj i j).mpr (by rw [ui,vj];exact ap u hu v hv ne)
      simp [r] at col
    exact b.trans ((List.toFinset_card_le c).trans t.1.1)
  | fork x y n ih jh =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at t
    by_cases mem : R f x ∈ Q
    · have h := ih (Q:=Q.erase (R f x))
        (fun a ha b hb => ap a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
        (by
          intro u hu
          obtain ⟨ne,m⟩ := mem_erase.mp hu
          obtain ⟨a,ha,e⟩ := cov u m
          exact ⟨a,List.mem_filter.mpr ⟨ha,(okR hj x a).mpr (by rw [e];exact ap _ mem _ m ne.symm)⟩,e⟩) t.1.2
      rw [card_erase_of_mem mem] at h
      omega
    · apply jh ap _ t.2
      intro u hu
      obtain ⟨i,hi,ui⟩ := cov _ hu
      have ne : i ≠ x := by rintro rfl; rw [ui] at mem; contradiction
      exact ⟨i,List.mem_filter.mpr ⟨hi,by simp [ne]⟩,ui⟩
end Z

/- Steps -/
open Finset
namespace Z
structure Bad (F Q : Family) : Prop where
  a : Apart F
  b : Apart Q
  c : ∀ x ∈ Q, ∀ y ∈ F, (x ∩ y).card ≤ 2
  p : ∀ x ∈ F, x.card=5
  q : ∀ x ∈ Q, x.card=4
  lo : 6 ≤ F.card
  hi : 33 ≤ 2*F.card+Q.card

def Closed (s : List ℕ) := ∀ (F Q : Family), Bad F Q →
  ∀ f : V → V, Function.Injective f → (∀ x ∈ s, R f x ∈ F) → False
abbrev Witness := ℕ × ℕ × ℕ

def link (s : List ℕ) (c : List (List ℕ)) (x : ℕ) (w : Witness) : Bool :=
  let p := w.1
  let q := w.2.1
  let j := w.2.2
  invTest p q && (c[j]?).any (fun t => t.all (fun y => (x::s).any (chk p y)))
def links (s : List ℕ) (c : List (List ℕ)) : List ℕ → List Witness → Bool
  | [], _ => true
  | _, [] => false
  | x::xs, w::ws => link s c x w && links s c xs ws

theorem allLinks {s : List ℕ} {c : List (List ℕ)} {l : List ℕ} {w : List Witness}
    (h : links s c l w) (x) (mem : x ∈ l) : ∃ u, link s c x u = true := by
  induction l generalizing w with
  | nil => simp at mem
  | cons a l ih =>
    cases w with
    | nil => simp [links] at h
    | cons u w =>
      rw [links,Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨u,h.1⟩
      · exact ih h.2 m

theorem step (s : List ℕ) (c : List (List ℕ)) (W : List Witness) (t : Tree)
    (hc : ∀ a ∈ c, Closed a)
    (exts : links s c (cand 5 s) W)
    (cover : s.length < 6 ∨ (s.length ≤ 16 ∧ verify (cand 4 s) (32-2*s.length) t)) :
    Closed s := by
  intro F Q bad f hf ss
  by_cases le : F.card ≤ s.length
  · have cQ : Fits Q f (cand 4 s) := by
      intro u hu
      obtain ⟨x,hx,e⟩ := label hf (bad.q u hu)
      exact ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr fun y hy =>
          (okR hf x y).mpr (by rw [e]; exact bad.c _ hu _ (ss y hy))⟩, e⟩
    have l := bad.lo
    have u := bad.hi
    rcases cover with z | ⟨z,k⟩
    · omega
    have := cert hf t bad.b cQ k
    omega
  have small : (s.map (R f)).toFinset.card < F.card := by
    have b := List.toFinset_card_le (s.map (R f))
    rw [List.length_map] at b; omega
  obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨x,mem,e⟩ := label hf (bad.p u hu)
  have cm : x ∈ cand 5 s := List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr (by
    intro y hy
    rw [okR hf,e]
    exact bad.a _ hu _ (ss y hy) (fun en => ne (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨y,hy,en.symm⟩))))⟩
  obtain ⟨⟨p,q,j⟩,li⟩ := allLinks exts x cm
  simp only [link,Bool.and_eq_true] at li
  cases hget : c[j]? with
  | none => simp [hget] at li
  | some v =>
    rw [hget] at li
    apply hc _ (List.mem_of_getElem? hget) F Q bad (f ∘ πm p) (hf.comp (permInj li.1))
    intro y hy
    obtain ⟨z,hz,ez⟩ := List.any_eq_true.mp (List.all_eq_true.mp (show
      v.all (fun y => (x::s).any (chk p y)) = true from li.2) _ hy)
    rw [R, ← image_image,renameD li.1 ez]
    rcases List.mem_cons.mp hz with rfl|mz
    · change R f z ∈ F; rw [e]; exact hu
    · exact ss _ mz
end Z

/- Eleven -/
open Finset
namespace Z
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem eleven (start : Closed []) (h : Pack X I B) (hx : X.card=11)
    (hi : 27 ≤ I.card) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ I.card*4+5 := by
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
end Z

/- High -/
open Finset
namespace Z
structure High (F Q : Family) : Prop where
  a : Apart F
  b : Apart Q
  c : ∀ x ∈ Q, ∀ y ∈ F, (x ∩ y).card ≤ 2
  p : ∀ x ∈ F, x.card=5
  q : ∀ x ∈ Q, x.card=4
  lo : 5 = F.card
  hi : 24 ≤ Q.card
  hit : ∀ x : V, ∃ y ∈ Q, x ∈ y

def HighClosed (s : List ℕ) := ∀ (F Q : Family), High F Q →
  ∀ f : V → V, Function.Injective f → (∀ x ∈ s, R f x ∈ F) → False

theorem stop5 (s : List ℕ) (t : Tree) (flag : Fin 11)
    (h : verify (cand 4 s) 23 t = true ∨ (cand 4 s).all (fun z => !(bits z flag.val)) = true) : HighClosed s := by
  intro F Q bad f hf ss
  have cQ : Fits Q f (cand 4 s) := by
      intro u hu
      obtain ⟨x,hx,e⟩ := label hf (bad.q u hu)
      exact ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr fun y hy =>
          (okR hf x y).mpr (by rw [e]; exact bad.c _ hu _ (ss y hy))⟩, e⟩

  rcases h with l|l
  · have := cert hf t bad.b cQ l
    have := bad.hi
    omega
  obtain ⟨y,hy,b⟩ := bad.hit (f flag)
  obtain ⟨z,hz,rfl⟩ := cQ _ hy
  have c := List.all_eq_true.mp l z hz
  have e : flag ∈ D z := by simpa [R,mem_image,hf.eq_iff] using b
  simp [D] at e
  simp [e] at c
theorem relay (s : List ℕ) (c : List (List ℕ)) (W : List Witness)
    (hc : ∀ a ∈ c, HighClosed a)
    (exts : links s c (cand 5 s) W)
    (lt : s.length < 5) :
    HighClosed s := by
  intro F Q bad f hf ss
  have le : ¬ F.card ≤ s.length := by have := bad.lo; omega
  have small : (s.map (R f)).toFinset.card < F.card := by
    have b := List.toFinset_card_le (s.map (R f))
    rw [List.length_map] at b; omega
  obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨x,mem,e⟩ := label hf (bad.p u hu)
  have cm : x ∈ cand 5 s := List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr (by
    intro y hy
    rw [okR hf,e]
    exact bad.a _ hu _ (ss y hy) (fun en => ne (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨y,hy,en.symm⟩))))⟩
  obtain ⟨⟨p,q,j⟩,li⟩ := allLinks exts x cm
  simp only [link,Bool.and_eq_true] at li
  cases hget : c[j]? with
  | none => simp [hget] at li
  | some v =>
    rw [hget] at li
    apply hc _ (List.mem_of_getElem? hget) F Q bad (f ∘ πm p) (hf.comp (permInj li.1))
    intro y hy
    obtain ⟨z,hz,ez⟩ := List.any_eq_true.mp (List.all_eq_true.mp (show
      v.all (fun y => (x::s).any (chk p y)) = true from li.2) _ hy)
    rw [R, ← image_image,renameD li.1 ez]
    rcases List.mem_cons.mp hz with rfl|mz
    · change R f z ∈ F; rw [e]; exact hu
    · exact ss _ mz
end Z


end LeapsInBounds.Proofs.ZarankiewiczProjection
