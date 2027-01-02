import LeapsInBounds.Proofs.Fringe.Common
import LeapsInBounds.Proofs.CagePlaneSix

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace Extension

abbrev Point := Fin 43
abbrev Block := Finset Point
abbrev Family := Finset Block

structure Valid (B : Family) : Prop where
  size : ∀ a ∈ B, a.card = 7
  meet : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card = 1

def through (B : Family) (x : Point) := B.filter (x ∈ ·)
def val (B : Family) (x : Point) : ℤ := (through B x).card

variable {B : Family}

theorem pairs (h : Valid B) (b : Block) (hb : b ∈ B) :
    ∑ x ∈ b, val B x = (B.card : ℤ) + 6 := by
  have z := piece_sum (s := B) (fun c => ((c ∩ b).card : ℤ)) hb 1
    (fun c hc ne => by rw [h.meet _ hc b hb ne,Nat.cast_one])
  have e := incidence B (fun c => c) b
  have ee : (∑ x ∈ b, val B x) = ∑ c ∈ B, ((c ∩ b).card : ℤ) := by
    unfold val through
    exact_mod_cast e.symm
  rw [ee,z,inter_self,h.size _ hb]
  push_cast
  ring

theorem degreeSix (h : Valid B) (lo : 38 ≤ B.card) (hi : B.card < 43) :
    ∃ x, (through B x).card = 6 := by
  have a : ∑ x, val B x = (B.card : ℤ)*7 := by
    have z := (sumCards B (fun c => c)).symm
    rw [sum_congr (s₁ := B) rfl h.size,sum_const,smul_eq_mul] at z
    unfold val through
    exact_mod_cast z
  have b : ∑ x, val B x * val B x = (B.card : ℤ)*(B.card+6 : ℤ) := by
    have z := (counted B (fun c => c) (val B)).symm
    rw [sum_congr rfl (pairs h),sum_const,nsmul_eq_mul] at z
    exact z
  by_contra! all
  have q (x : Point) (_ : x ∈ univ) : 0 ≤ val B x * val B x - 12 * val B x + 35 := by
    have e : val B x ≠ 6 := by unfold val; exact_mod_cast all x
    rcases (show val B x ≤ 5 ∨ 7 ≤ val B x by omega) with l|l
    · nlinarith [mul_nonneg (show 0 ≤ 5-val B x by omega) (show 0 ≤ 7-val B x by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ val B x-5 by omega) (show 0 ≤ val B x-7 by omega)]
  have u := sum_nonneg q
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,b,a,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin] at u
  push_cast at u
  nlinarith [mul_neg_of_pos_of_neg (show (0:ℤ) < B.card - 35 by omega)
    (show (B.card : ℤ) - 43 < 0 by omega)]

def occupied (B : Family) (x : Point) := (through B x).biUnion (·.erase x)

theorem separate (h : Valid B) (x : Point) :
    (↑(through B x) : Set Block).PairwiseDisjoint (fun b => b.erase x) := by
  intro a ha b hb ne
  obtain ⟨pa,qa⟩ := mem_filter.mp ha
  obtain ⟨pb,qb⟩ := mem_filter.mp hb
  have u := card_le_one.mp (le_of_eq (h.meet a pa b pb ne))
  apply disjoint_left.mpr
  intro y ya yb
  exact (mem_erase.mp ya).1 (u y (mem_inter.mpr ⟨(mem_erase.mp ya).2,
    (mem_erase.mp yb).2⟩) x (mem_inter.mpr ⟨qa,qb⟩))

theorem occ_card (h : Valid B) {x} (hx : (through B x).card = 6) :
    (occupied B x).card = 36 := by
  rw [occupied,card_biUnion (separate h x)]
  have f (b : Block) (hb : b ∈ through B x) : (b.erase x).card = 6 := by
    obtain ⟨m,e⟩ := mem_filter.mp hb
    rw [card_erase_of_mem e,h.size _ m]
  rw [sum_congr rfl f,sum_const,smul_eq_mul,hx]

theorem hits (h : Valid B) {x} (hx : (through B x).card = 6)
    {b} (hb : b ∈ B) : (b ∩ (occupied B x)ᶜ).card = 1 := by
  have w : (b ∩ occupied B x).card = 6 := by
    by_cases hit : x ∈ b
    · have e : b ∩ occupied B x = b.erase x := by
        ext y
        constructor
        · intro hy
          obtain ⟨yb,yo⟩ := mem_inter.mp hy
          obtain ⟨c,_,yc⟩ := mem_biUnion.mp yo
          exact mem_erase.mpr ⟨(mem_erase.mp yc).1,yb⟩
        · intro hy
          exact mem_inter.mpr ⟨(mem_erase.mp hy).2,mem_biUnion.mpr
            ⟨b,mem_filter.mpr ⟨hb,hit⟩,hy⟩⟩
      rw [e,card_erase_of_mem hit,h.size _ hb]
    · have e : b ∩ occupied B x = (through B x).biUnion (fun c => b ∩ c.erase x) := by
        ext y
        simp only [occupied,mem_inter,mem_biUnion]
        constructor
        · rintro ⟨yb,c,hc,ye⟩
          exact ⟨c,hc,yb,ye⟩
        · rintro ⟨c,hc,yb,ye⟩
          exact ⟨yb,c,hc,ye⟩
      have ds : (↑(through B x) : Set Block).PairwiseDisjoint (fun c => b ∩ c.erase x) := by
        intro u hu v hv ne
        exact (separate h x hu hv ne).mono inter_subset_right inter_subset_right
      have f (c) (hc : c ∈ through B x) : (b ∩ c.erase x).card = 1 := by
        obtain ⟨m,p⟩ := mem_filter.mp hc
        have eq : b ∩ c.erase x = b ∩ c := by
          ext y
          simp only [mem_inter,mem_erase]
          grind
        rw [eq]
        exact h.meet _ hb _ m (by intro eq; subst c; contradiction)
      rw [e,card_biUnion ds,sum_congr rfl f,sum_const,smul_eq_mul,hx]
  rw [← sdiff_eq_inter_compl]
  have e := card_sdiff_add_card_inter b (occupied B x)
  rw [h.size _ hb,w] at e
  omega

theorem extend (h : Valid B) (lo : 38 ≤ B.card) (hi : B.card < 43) :
    ∃ C : Family, Valid C ∧ C.card = B.card+1 := by
  obtain ⟨x,hx⟩ := degreeSix h lo hi
  let a := (occupied B x)ᶜ
  have size : a.card = 7 := by rw [show a = (occupied B x)ᶜ from rfl,card_compl,
    Fintype.card_fin,occ_card h hx]
  have ne : a ∉ B := by
    intro e
    have z : (a ∩ a).card = 1 := hits h hx e
    rw [inter_self,size] at z
    contradiction
  refine ⟨insert a B,⟨?_,?_⟩,card_insert_of_notMem ne⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|q
    · exact size
    · exact h.size _ q
  · intro t ht u hu diff
    rcases mem_insert.mp ht with e|m <;> rcases mem_insert.mp hu with f|p
    · exact False.elim (diff (e.trans f.symm))
    · rw [e,inter_comm]; exact hits h hx p
    · rw [f]; exact hits h hx m
    · exact h.meet _ m _ p diff

end Extension
