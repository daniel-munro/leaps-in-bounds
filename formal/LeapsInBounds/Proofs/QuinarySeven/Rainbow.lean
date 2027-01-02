module
public import LeapsInBounds.Proofs.QuinarySeven.Bridge
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4200000

/-!
A rainbow matching of size three in seven matchings of size three.

First exclude an edge occurring in three colors. Fix an edge e of
color i. If two edges of color j avoid it, one edge avoiding e from
each of the five remaining colors would give five pairwise meeting
transversals of those two edges. At most two different transversals are
possible, so some edge occurs three times. Thus every other color has
exactly one edge avoiding e. In particular all colors have the same six
vertices and never repeat an edge. The partners of any one vertex now
give a contradiction.
-/

def NoRainbow (M : Pos → Family) : Prop :=
  ∀ i, ∀ e ∈ M i, ∀ j k, i ≠ j → i ≠ k → j ≠ k →
    Cross (avoiding (M j) e) (avoiding (M k) e)

structure Seven (M : Pos → Family) : Prop where
  matchings : ∀ i, Matching (M i)
  size : ∀ i, (M i).card = 3

variable {M : Pos → Family}

private theorem avoid_one (m : Seven M) {e : Edge} (sz : e.card = 2) (i : Pos) :
    1 ≤ (avoiding (M i) e).card := by
  have h := away_count (m.matchings i) e
  rw [m.size,sz] at h
  omega

private theorem avoid_two (m : Seven M) {e : Edge} {i : Pos} (h : e ∈ M i) :
    2 ≤ (avoiding (M i) e).card := by
  have s : (M i).erase e ⊆ avoiding (M i) e := by
    intro a ha
    obtain ⟨ne,hm⟩ := mem_erase.mp ha
    exact avoiding_mem.mpr ⟨hm,(m.matchings i).dis _ hm _ h ne⟩
  have hh := card_le_card s
  rwa [card_erase_of_mem h,m.size] at hh

private theorem at_most_two (m : Seven M) (h : NoRainbow M) (e : Edge) :
    (univ.filter (fun i : Pos => e ∈ M i)).card ≤ 2 := by
  by_contra! gt
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp gt
  replace hi := (mem_filter.mp hi).2
  replace hj := (mem_filter.mp hj).2
  replace hk := (mem_filter.mp hk).2
  have nc : 0 < ((univ : Finset Pos) \ {i,j,k}).card := by
    have u : ({i,j,k} : Finset Pos).card = 3 :=
      card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,u]
    decide
  obtain ⟨l,hl⟩ := card_pos.mp nc
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hl
  have il := Ne.symm hl.2.1
  have jl := Ne.symm hl.2.2.1
  have kl := Ne.symm hl.2.2.2
  exact four_cross ((m.matchings i).avoid e) ((m.matchings j).avoid e)
    ((m.matchings k).avoid e) ((m.matchings l).avoid e)
    (avoid_two m hi) (avoid_two m hj) (avoid_two m hk)
    (avoid_one m ((m.matchings i).size _ hi) l)
    (h k _ hk _ _ ik.symm jk.symm ij) (h j _ hj _ _ ij.symm jk ik)
    (h j _ hj _ _ ij.symm jl il) (h i _ hi _ _ ij ik jk)
    (h i _ hi _ _ ij il jl) (h i _ hi _ _ ik il kl)

private theorem unique_avoid (m : Seven M) (h : NoRainbow M)
    {i j : Pos} (ij : i ≠ j) {e : Edge} (he : e ∈ M i) :
    (avoiding (M j) e).card ≤ 1 := by
  by_contra! gt
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp gt
  have mj := (m.matchings j).avoid e
  let T : Finset Pos := univ \ {i,j}
  have size : T.card = 5 := by
    simp [T,card_sdiff_of_subset,ij,Pos]
  have tr (k : Pos) (hk : k ∈ T) : i ≠ k ∧ j ≠ k := by
    simp [T,ne_comm] at hk
    exact hk
  have exist (k : Pos) : (avoiding (M k) e).Nonempty :=
    card_pos.mp (avoid_one m ((m.matchings _).size e he) k)
  choose f hf using exist
  let S := T.image f
  have bridge : ∀ v ∈ S, Bridge a b v := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    obtain ⟨ik,jk⟩ := tr k hk
    have meet := h i e he k j ik ij jk.symm
    exact ⟨((m.matchings k).avoid e).size _ (hf k),meet _ (hf k) _ ha,meet _ (hf k) _ hb⟩
  have cross : ∀ u ∈ S, ∀ v ∈ S, ¬Disjoint u v := by
    intro u hu v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    by_cases kl : k = l
    · subst l
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (f k).card by
        rw [((m.matchings k).avoid e).size _ (hf k)];decide)
      exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
    exact h _ _ he k l (tr _ hk).1 (tr _ hl).1 kl _ (hf k) _ (hf l)
  have lim := bridge_limit (mj.size _ ha) (mj.size _ hb) (mj.dis _ ha _ hb ne) bridge cross
  have fiber (v : Edge) (_ : v ∈ S) : (T.filter (fun k => f k = v)).card ≤ 2 := by
    refine (card_le_card ?_).trans (at_most_two m h v)
    intro k hk
    rw [← (mem_filter.mp hk).2]
    exact mem_filter.mpr ⟨mem_univ _, (avoiding_mem.mp (hf k)).1⟩
  have cap := sum_le_card_nsmul _ _ 2 fiber
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun k hk => mem_image_of_mem _ hk),
    smul_eq_mul] at cap
  omega

private theorem partner_in (m : Seven M) (h : NoRainbow M) {i : Pos} {e : Edge}
    (he : e ∈ M i) {x : Row} (hx : x ∈ e) (j : Pos) : ∃ f ∈ M j, x ∈ f := by
  by_cases ij : i = j
  · exact ⟨e,ij ▸ he,hx⟩
  by_contra! miss
  have sub : avoiding (M j) (e.erase x) ⊆ avoiding (M j) e := by
    intro a ha
    obtain ⟨hm,hd⟩ := avoiding_mem.mp ha
    refine avoiding_mem.mpr ⟨hm,disjoint_left.mpr ?_⟩
    intro v hv hve
    have vx : v ≠ x := fun t => miss a hm (t ▸ hv)
    exact disjoint_left.mp hd hv (mem_erase.mpr ⟨vx,hve⟩)
  have low := away_count (m.matchings j) (e.erase x)
  rw [m.size,card_erase_of_mem hx,(m.matchings _).size _ he] at low
  have high' := (card_le_card sub).trans (unique_avoid m h ij he)
  omega

theorem rainbow (m : Seven M) : ¬NoRainbow M := by
  intro h
  have pos : 0 < (M 0).card := by rw [m.size];decide
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by
    rw [(m.matchings 0).size _ he];decide)
  have take (i : Pos) : ∃ y : Row, ({x,y} : Edge) ∈ M i := by
    obtain ⟨a,ha,hxa⟩ := partner_in m h he hx i
    obtain ⟨y,_,rfl⟩ := pair_form ((m.matchings i).size _ ha) hxa
    exact ⟨y,ha⟩
  choose f hf using take
  let U : Finset Row := (M 0).biUnion id
  have cap : U.card ≤ 6 := by
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat (m := 2) (by intro a ha;exact (m.matchings 0).size _ ha),m.size]
  have count : (univ : Finset Pos).card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro i _
      obtain ⟨a,ha,hf'⟩ := partner_in m h (hf i) (show f i ∈ ({x,f i} : Edge) by simp) 0
      exact mem_biUnion.mpr ⟨a,ha,hf'⟩
    · intro i _ j _ fe
      by_contra ij
      have same : ({x,f i} : Edge) ∈ M j := by rw [fe];exact hf j
      have low := avoid_two m same
      have high' := unique_avoid m h ij (hf i)
      omega
  rw [card_univ,Fintype.card_fin] at count
  omega

end LeapsInBounds.Proofs.QuinarySeven
