module
public import LeapsInBounds.Proofs.C1584.Cost

/-! Soundness of the strengthened incidence count. All counts in the
executable test use lists with multiplicities, even for equal columns. -/
@[expose] public section
namespace C1584.Packed
open Finset
set_option maxHeartbeats 1500000

structure Finish (V : Block) (R : Design) (f : Label → Joint) (t : List Joint) : Prop where
  record : V.val.map f = ↑t
  size : ∀ b ∈ R, (b ∩ V).card = 7
  fill : ∀ i ∈ V, ∀ j ∈ V, ∀ u ∈ V, hole (f i) (f j) (f u) = true →
    i ≠ j ∧ i ≠ u ∧ j ≠ u ∧ ∃ b ∈ R, i ∈ b ∧ j ∈ b ∧ u ∈ b

variable {V : Block} {R : Design} {f : Label → Joint} {t : List Joint}

theorem sumRecord (eq : V.val.map f = ↑t) (p : Joint → ℕ) :
    (t.map p).sum = ∑ i ∈ V, p (f i) := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,← eq,Multiset.map_map]
  rfl

theorem countRecord (eq : V.val.map f = ↑t) (p : Joint → Bool) :
    (t.filter p).length = (V.filter fun i => p (f i)).card := by
  have h := congrArg (Multiset.filter (fun a => p a = true)) eq
  rw [Multiset.filter_map,Multiset.filter_coe] at h
  simp only [Bool.decide_eq_true] at h
  have a := congrArg Multiset.card h
  rw [Multiset.card_map,Multiset.coe_card] at a
  exact a.symm

def room (V : Block) (i : Label) (b : Block) : Block := (b ∩ V).erase i
def seats (V : Block) (R : Design) (i j : Label) : Design :=
  (through R {i}).filter fun b => j ∈ room V i b

theorem roomSize (h : Finish V R f t) {i : Label} (hi : i ∈ V)
    {b : Block} (hb : b ∈ through R {i}) : (room V i b).card = 6 := by
  obtain ⟨a,c⟩ := mem_filter.mp hb
  rw [room,card_erase_of_mem (mem_inter.mpr ⟨singleton_subset_iff.mp c,hi⟩),h.size b a]

theorem seatsTotal (h : Finish V R f t) {i : Label} (hi : i ∈ V) :
    (∑ j ∈ V, (seats V R i j).card) = degree R i * 6 := by
  simp_rw [seats,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have eq (b) (hb : b ∈ through R {i}) :
      (∑ j ∈ V, if j ∈ room V i b then (1:ℕ) else 0) = 6 := by
    have sub : room V i b ⊆ V := (erase_subset _ _).trans inter_subset_right
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,← card_eq_sum_ones,roomSize h hi hb]
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  rw [← card_eq_sum_ones]

theorem ticket (h : Finish V R f t) {i j u : Label} (hi : i ∈ V) (hj : j ∈ V)
    (hu : u ∈ V) (miss : hole (f i) (f j) (f u) = true) :
    ∃ b ∈ seats V R i j, u ∈ (room V i b).erase j := by
  obtain ⟨ij,iu,ju,b,hb,bi,bj,bu⟩ := h.fill _ hi _ hj _ hu miss
  exact ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,singleton_subset_iff.mpr bi⟩,
    mem_erase.mpr ⟨ij.symm,mem_inter.mpr ⟨bj,hj⟩⟩⟩,
    mem_erase.mpr ⟨ju.symm,mem_erase.mpr ⟨iu.symm,mem_inter.mpr ⟨bu,hu⟩⟩⟩⟩

theorem priceLe (h : Finish V R f t) {i j : Label} (hi : i ∈ V) (hj : j ∈ V) :
    cost t (f i) (f j) ≤ (seats V R i j).card := by
  let g := fun b => (room V i b).erase j
  have sub : (V.filter fun u => hole (f i) (f j) (f u)) ⊆ (seats V R i j).biUnion g := by
    intro u hu
    obtain ⟨hv,miss⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr (ticket h hi hj hv miss)
  have sz : ∀ b ∈ seats V R i j, (g b).card ≤ 5 := by
    intro b hb
    obtain ⟨a,c⟩ := mem_filter.mp hb
    unfold g
    rw [card_erase_of_mem c,roomSize h hi a]
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul _ g 5 sz)
  rw [cost,countRecord h.record]
  omega

theorem confined (h : Finish V R f t) {i j : Label} (hi : i ∈ V) (hj : j ∈ V)
    {b : Block} (hb : b ∈ seats V R i j) (one : (seats V R i j).card ≤ 1)
    {u : Label} (hu : u ∈ V) (miss : hole (f i) (f j) (f u) = true) : u ∈ room V i b := by
  obtain ⟨c,hc,m⟩ := ticket h hi hj hu miss
  rw [card_le_one.mp one b hb c hc]
  exact (mem_erase.mp m).2

theorem extra (h : Finish V R f t) {i : Label} (hi : i ∈ V)
    (ok : Joint → Bool) (e : edge t (f i) ok = true) :
    ∃ j ∈ V, ok (f j) = true ∧ cost t (f i) (f j) < (seats V R i j).card := by
  have mem (a : Joint) (ha : a ∈ t) : ∃ j ∈ V, f j = a := by
    rw [← Multiset.mem_coe,← h.record] at ha
    exact Multiset.mem_map.mp ha
  simp only [edge,List.any_eq_true,Bool.and_eq_true] at e
  obtain ⟨a,ha,oa,c,hc,oc,cl⟩ := e
  obtain ⟨j,hj,rfl⟩ := mem _ ha
  obtain ⟨k,hk,rfl⟩ := mem _ hc
  simp only [clash,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cl
  obtain ⟨⟨⟨miss,cj⟩,ck⟩,too⟩ := cl
  by_contra! fail
  have one := (fail j hj oa).trans cj.le
  have two := (fail k hk oc).trans ck.le
  obtain ⟨b,hb,km⟩ := ticket h hi hj hk miss
  have kb : b ∈ seats V R i k :=
    mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_erase.mp km).2⟩
  rw [countRecord h.record] at too
  apply (Nat.not_le.mpr too)
  rw [← roomSize h hi (mem_filter.mp hb).1]
  apply card_le_card
  intro u hu
  obtain ⟨hv,dis⟩ := mem_filter.mp hu
  rcases Bool.or_eq_true_iff.mp dis with m|m
  · exact confined h hi hj hb one hv m
  · exact confined h hi hk kb two hv m

theorem needLe (h : Finish V R f t) {i : Label} (hi : i ∈ V) :
    need t (f i) ≤ degree R i := by
  let A := fun j => cost t (f i) (f j)
  let B := fun j => (seats V R i j).card
  have le : ∀ j ∈ V, A j ≤ B j := fun _ hj => priceLe h hi hj
  have total : (∑ j ∈ V, B j) = degree R i * 6 := seatsTotal h hi
  have sum := sum_le_sum le
  have gap (j : Label) (hj : j ∈ V) (strict : A j < B j) :
      (∑ j ∈ V, A j) < ∑ j ∈ V, B j := sum_lt_sum le ⟨j,hj,strict⟩
  have gap2 (j : Label) (hj : j ∈ V) (sj : A j < B j)
      (k : Label) (hk : k ∈ V) (sk : A k < B k) (kj : k ≠ j) :
      (∑ j ∈ V, A j) + 2 ≤ ∑ j ∈ V, B j := by
    have lt : (∑ a ∈ V.erase j, A a) < ∑ a ∈ V.erase j, B a :=
      sum_lt_sum (fun a ha => le a (mem_erase.mp ha).2) ⟨k,mem_erase.mpr ⟨kj,hk⟩,sk⟩
    have := sum_erase_add V A hj
    have := sum_erase_add V B hj
    omega
  unfold need
  rw [sumRecord h.record]
  change (if ((∑ j ∈ V, A j) == 12) && _ then _ else
    if ((∑ j ∈ V, A j) == 11) && _ then _ else ((∑ j ∈ V, A j)+5)/6) ≤ _
  split
  · rename_i he
    obtain ⟨n,e⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨j,hj,_,s⟩ := extra h hi _ e
    have := gap j hj s
    have := eq_of_beq n
    omega
  split
  · rename_i he
    obtain ⟨n,e⟩ := Bool.and_eq_true_iff.mp he
    have n' := eq_of_beq n
    have all (a) (ha : a ∈ V) : ∃ j ∈ V, (f j != f a) = true ∧ A j < B j := by
      have ma : f a ∈ t := by
        rw [← Multiset.mem_coe,← h.record]
        exact Multiset.mem_map.mpr ⟨a,ha,rfl⟩
      exact extra h hi _ (List.all_eq_true.mp e _ ma)
    obtain ⟨j,hj,_,sj⟩ := all i hi
    obtain ⟨k,hk,ne,sk⟩ := all j hj
    have kj : k ≠ j := fun eq => (bne_iff_ne.mp ne) (congrArg f eq)
    have := gap2 j hj sj k hk sk kj
    omega
  · omega

theorem capacity (h : Finish V R f t) : total t ≤ 7 * R.card := by
  rw [total,sumRecord h.record]
  refine (sum_le_sum (s := V) (fun _ hi => needLe h hi)).trans ?_
  rw [countOn,sum_congr rfl h.size,sum_const,smul_eq_mul,Nat.mul_comm]

end C1584.Packed
