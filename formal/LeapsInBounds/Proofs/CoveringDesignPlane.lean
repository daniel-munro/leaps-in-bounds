module

public import LeapsInBounds.Proofs.CoveringDesignCounts
import Mathlib.Data.Finset.Powerset

/-!
# A projective plane in a putative (14,5,3) covering of size at most 39

Each point occurs at least 13 times. At most 39 blocks force equality at
some point p. Erasing p from the blocks through it gives thirteen lines of
size four, every pair in exactly one. Five points cannot be an arc: if no
three lie on a line, each line meets the five in zero or two points, and
counting on the lines through an exterior point gives a parity contradiction.

Consequently each remaining block repeats a triple from a line. At size 39
there is no room for any other repeats. The sum of the triple excesses
through each pair is divisible by three. Within each line this makes every
two of the four excesses sum to zero modulo three. Each excess is then zero
modulo three, contradicting the total excess 26.

Manas Agarwal with OpenAI Codex.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignPlane
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts

local notation "Pt" => Fin 14
local notation "Block" => Finset (Fin 14)
local notation "Family" => Finset (Finset (Fin 14))

variable {B : Finset (Finset (Fin 14))} {p : Fin 14}

private def copies (F : Family) (A : Block) := (F.filter (A ⊆ ·)).card

private def rest (B : Family) (p : Pt) := B.filter (p ∉ ·)

private def extra (B : Family) (T : Block) := copies B T - 1

private def charged (B : Family) (p : Pt) (T : Block) : ℕ :=
  if 0 < copies (rows B p) T then copies (rest B p) T else 0

private lemma census (F : Family) (S : Block) (j : ℕ) :
    ∑ T ∈ S.powersetCard j, copies F T = ∑ a ∈ F, (S ∩ a).card.choose j := by
  simp only [copies, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext T
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  exact and_right_comm

private lemma splitCopies (B : Family) (p : Pt) (T : Block) :
    copies B T = copies (rows B p) T + copies (rest B p) T := by
  unfold copies rest rows
  simp only [filter_filter]
  have h := card_filter_add_card_filter_not (s := B.filter (T ⊆ ·)) (fun a => p ∈ a)
  simp only [filter_filter] at h
  simpa only [and_comm, and_left_comm, and_assoc] using h.symm

private lemma meet (hB : IsCovering 14 5 3 B) {T : Block} (ht : T.card = 3) :
    1 ≤ copies B T := by
  obtain ⟨a, ha, hs⟩ := hB.2 T ht
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,hs⟩⟩

private lemma choosePoint (hB : IsCovering 14 5 3 B) (size : B.card ≤ 39) :
    ∃ p : Pt, deg B p = 13 := by
  have low : ∀ p, 13 ≤ deg B p := point_min hB (pairs_three (p := 4) hB (by decide))
    (by decide)
  by_contra! h
  have high := sum_le_sum (s := (univ : Block)) (fun x _ => show 14 ≤ deg B x from
    (by have := low x; have := h x; omega))
  rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin, total hB] at high
  omega

private lemma four (hB : IsCovering 14 5 3 B) (hp : deg B p = 13) {x : Pt} (ne : x ≠ p) :
    deg (rows B p) x = 4 := by
  have lo := pairs_three (p := 4) hB (by decide)
  have hi := pair_max hB lo ne
  change mult B p x = 4
  have := lo p x ne
  omega

/-- The blocks through p, with p ignored, form a 2-(13,4,1) design. -/
private lemma uniqueLine (hB : IsCovering 14 5 3 B) (hp : deg B p = 13)
    {Q : Block} (sz : Q.card = 2) (out : p ∉ Q) : copies (rows B p) Q = 1 := by
  let S : Block := univ.erase p
  have ls : ∀ a ∈ rows B p, (S ∩ a).card.choose 2 = 6 := by
    intro a ha
    obtain ⟨ha',hp'⟩ := mem_rows.mp ha
    rw [show S ∩ a = a.erase p by ext; simp [S], card_erase_of_mem hp',hB.1 a ha']
    decide
  have all : ∀ A ∈ S.powersetCard 2, 1 ≤ copies (rows B p) A := by
    intro A hA
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
    have ne : p ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
    obtain ⟨L,hL,s⟩ := hB.2 (insert p A) (by rw [card_insert_of_notMem ne,card])
    exact card_pos.mpr ⟨L,mem_filter.mpr ⟨mem_rows.mpr ⟨hL,s (mem_insert_self _ _)⟩,
      (subset_insert _ _).trans s⟩⟩
  have inS : Q ∈ S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun e => out (e ▸ hx), mem_univ _⟩,sz⟩
  have hi := point_upper all inS
  change (rows B p).card = 13 at hp
  have cs : S.card = 13 := by simp [S]
  rw [census, sum_const_nat ls, hp, card_powersetCard, cs, show Nat.choose 13 2 = 78 by decide] at hi
  have := all Q inS
  omega

/-- Every five-set missing p has at least three points on one line. -/
private lemma noArc (hB : IsCovering 14 5 3 B) (hp : deg B p = 13)
    {Y : Block} (hy : Y.card = 5) (out : p ∉ Y) :
    ∃ L ∈ rows B p, 3 ≤ (Y ∩ L).card := by
  by_contra! small
  have cnt := census (rows B p) Y 2
  have units : ∀ A ∈ Y.powersetCard 2, copies (rows B p) A = 1 :=
    fun A h => uniqueLine hB hp (mem_powersetCard.mp h).2 fun m => out ((mem_powersetCard.mp h).1 m)
  rw [sum_const_nat units,card_powersetCard,hy, show Nat.choose 5 2 = 10 by decide] at cnt
  have sizes := sum_deg (rows B p) Y
  rw [sum_const_nat (fun x hx => four hB hp (show x ≠ p from fun e => out (e ▸ hx))),hy] at sizes
  have even : ∀ L ∈ rows B p, (Y ∩ L).card = 2 * (Y ∩ L).card.choose 2 := by
    have low : ∀ L ∈ rows B p, 2 * (Y ∩ L).card.choose 2 ≤ (Y ∩ L).card := by
      intro L hL
      have := small L hL
      generalize (Y ∩ L).card = r at *
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with h|h|h <;> rw [h] <;> decide
    have eq : (∑ L ∈ rows B p, 2 * (Y ∩ L).card.choose 2) =
        ∑ L ∈ rows B p, (Y ∩ L).card := by
      rw [← mul_sum,← cnt,← sizes]
      decide
    intro L hl
    exact ((sum_eq_sum_iff_of_le low).mp eq L hl).symm
  obtain ⟨z,hz,hzy⟩ := exists_mem_notMem_of_card_lt_card
    (show Y.card < (univ.erase p).card by simp [hy])
  have neq := (mem_erase.mp hz).1
  have all : ∀ x ∈ Y, deg (rows (rows B p) z) x = 1 := by
    intro x hx
    have hxz : x ≠ z := by rintro rfl; contradiction
    have hxp : x ≠ p := by rintro rfl; contradiction
    have h := uniqueLine hB hp (card_pair_eq_two_iff.mpr hxz)
      (show p ∉ ({x,z} : Block) by simp [Ne.symm hxp,Ne.symm neq])
    simpa [copies,deg,rows,filter_filter,insert_subset_iff,and_comm,and_assoc,and_left_comm] using h
  have odd := sum_deg (rows (rows B p) z) Y
  rw [sum_const_nat all,hy] at odd
  have even' : ∀ L ∈ rows (rows B p) z, (Y ∩ L).card = 2 * (Y ∩ L).card.choose 2 :=
    fun L h => even L (mem_rows.mp h).1
  rw [sum_congr rfl even',← mul_sum] at odd
  omega


/-- Count each compulsory repeat outside the point link. -/
private lemma needCharges (hB : IsCovering 14 5 3 B) (hp : deg B p = 13) :
    (rest B p).card ≤ ∑ T ∈ univ.powersetCard 3, charged B p T := by
  let test := fun T : Block => 0 < copies (rows B p) T
  let S : Family := (univ.powersetCard 3).filter test
  change (rest B p).card ≤ ∑ T ∈ univ.powersetCard 3,
    if test T then copies (rest B p) T else 0
  rw [← sum_filter]
  simp only [copies, card_filter]
  rw [sum_comm]
  have bound : ∀ Y ∈ rest B p, 1 ≤ ∑ T ∈ S, if T ⊆ Y then 1 else 0 := by
    intro Y hy
    obtain ⟨h,notp⟩ := mem_filter.mp hy
    obtain ⟨L,hL,hsize⟩ := noArc hB hp (hB.1 Y h) notp
    obtain ⟨T,inT⟩ := powersetCard_nonempty.mpr hsize
    obtain ⟨sub,ht⟩ := mem_powersetCard.mp inT
    rw [← card_filter]
    refine card_pos.mpr ⟨T,mem_filter.mpr ⟨?_,sub.trans inter_subset_left⟩⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht⟩,?_⟩
    exact card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,sub.trans inter_subset_right⟩⟩
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_one] using sum_le_sum bound

private lemma excessTotal (hB : IsCovering 14 5 3 B) :
    (∑ T ∈ univ.powersetCard 3, extra B T) + 364 = B.card * 10 := by
  have all : ∀ T ∈ (univ : Block).powersetCard 3, copies B T = extra B T + 1 := by
    intro T ht
    have := meet hB (mem_powersetCard.mp ht).2
    unfold extra
    omega
  have h := census B univ 3
  rw [sum_congr rfl all,sum_add_distrib,sum_const, Nat.nsmul_eq_mul,mul_one,card_powersetCard,
    card_univ,Fintype.card_fin,show Nat.choose 14 3 = 364 by decide] at h
  rw [h]
  exact sum_const_nat fun L hL => by rw [univ_inter,hB.1 L hL]; decide

/-- At size 39 every excess is forced by one of the charges. -/
private lemma saturate (hB : IsCovering 14 5 3 B) (hp : deg B p = 13) (size : B.card ≤ 39) :
    B.card = 39 ∧ ∀ T : Block, T.card = 3 → extra B T = charged B p T := by
  have budget := excessTotal hB
  have need := needCharges hB hp
  have parts : deg B p + (rest B p).card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun Y => p ∈ Y)
  have low : ∀ T ∈ (univ : Block).powersetCard 3, charged B p T ≤ extra B T := by
    intro T _
    have split := splitCopies B p T
    unfold charged extra
    split <;> omega
  have le := sum_le_sum low
  have equality : (∑ T ∈ univ.powersetCard 3, charged B p T) =
      ∑ T ∈ univ.powersetCard 3, extra B T := by omega
  exact ⟨by omega, fun T ht => ((sum_eq_sum_iff_of_le low).mp equality T
    (mem_powersetCard.mpr ⟨subset_univ _,ht⟩)).symm⟩

/-- For every pair, triple multiplicities sum to three times its degree. -/
private lemma divPair (hB : IsCovering 14 5 3 B) {A : Block} (ha : A.card = 2) :
    3 ∣ ∑ x ∈ univ \ A, extra B (insert x A) := by
  let F := B.filter (A ⊆ ·)
  have hv : ∀ x ∈ univ \ A, deg F x = extra B (insert x A) + 1 := by
    intro x hx
    have notin := (mem_sdiff.mp hx).2
    have hm := meet hB (show (insert x A).card = 3 by rw [card_insert_of_notMem notin,ha])
    have e : deg F x = copies B (insert x A) := by
      simp [deg,rows,F,copies,filter_filter,insert_subset_iff,and_comm]
    unfold extra
    omega
  have hs := sum_deg F (univ \ A)
  have side : ∀ Y ∈ F, ((univ \ A) ∩ Y).card = 3 := by
    intro Y hy
    obtain ⟨mem,sub⟩ := mem_filter.mp hy
    rw [show (univ \ A) ∩ Y = Y \ A by ext; simp [and_comm],card_sdiff_of_subset sub,
      hB.1 Y mem,ha]
  rw [sum_congr rfl hv,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ha,sum_const_nat side] at hs
  omega


private lemma support (hB : IsCovering 14 5 3 B) (hp : deg B p = 13) (size : B.card ≤ 39)
    {T : Block} (ht : T.card = 3) (pos : 0 < extra B T) :
    ∃ L ∈ rows B p, T ⊆ L.erase p := by
  rw [(saturate hB hp size).2 T ht] at pos
  unfold charged at pos
  split at pos
  next active =>
    obtain ⟨L,hL⟩ := card_pos.mp active
    obtain ⟨hL',sub⟩ := mem_filter.mp hL
    obtain ⟨X,hX⟩ := card_pos.mp pos
    obtain ⟨hX',sub'⟩ := mem_filter.mp hX
    exact ⟨L,hL',fun x hx => mem_erase.mpr ⟨fun e => (mem_filter.mp hX').2
      (e ▸ sub' hx),sub hx⟩⟩
  next => omega

private lemma twoExtras (hB : IsCovering 14 5 3 B) (hp : deg B p = 13) (size : B.card ≤ 39)
    {L : Block} (hl : L ∈ rows B p) {x y : Pt} (hx : x ∈ L.erase p)
    (hy : y ∈ L.erase p) (ne : x ≠ y) :
    3 ∣ extra B ((L.erase p).erase x) + extra B ((L.erase p).erase y) := by
  let Q := L.erase p
  have sz : Q.card = 4 := by
    rw [show Q = L.erase p from rfl,card_erase_of_mem (mem_rows.mp hl).2,
      hB.1 L (mem_rows.mp hl).1]
  let A := (Q.erase x).erase y
  have sub : A ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have out : p ∉ A := fun h => notMem_erase _ _ (sub h)
  have width : A.card = 2 := by
    unfold A
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,hy⟩),card_erase_of_mem hx,sz]
  have h := divPair hB width
  have subs : ({x,y} : Block) ⊆ univ \ A := by
    simp [insert_subset_iff,A,ne]
  have off : ∀ z ∈ (univ : Block) \ A, z ∉ ({x,y} : Block) → extra B (insert z A) = 0 := by
    intro z hz notxy
    have outside := (mem_sdiff.mp hz).2
    by_contra! nonzero
    obtain ⟨M,hm,s⟩ := support hB hp size
      (show (insert z A).card = 3 by rw [card_insert_of_notMem outside,width])
      (Nat.pos_of_ne_zero nonzero)
    have eq : M = L := by
      obtain ⟨w,hw⟩ := card_eq_one.mp (uniqueLine hB hp width out)
      have l : L ∈ (rows B p).filter (A ⊆ ·) := mem_filter.mpr ⟨hl,sub.trans (erase_subset _ _)⟩
      have m : M ∈ (rows B p).filter (A ⊆ ·) :=
        mem_filter.mpr ⟨hm,((subset_insert _ _).trans s).trans (erase_subset _ _)⟩
      rw [hw,mem_singleton] at l m
      exact m.trans l.symm
    subst M
    have zq : z ∈ Q := s (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton,not_or] at notxy
    exact outside (mem_erase.mpr ⟨notxy.2,mem_erase.mpr ⟨notxy.1,zq⟩⟩)
  have ix : insert x A = Q.erase y := by
    unfold A
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨ne,hx⟩)]
  have iy : insert y A = Q.erase x := insert_erase (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  rw [← sum_subset subs off, sum_pair ne, ix, iy,add_comm] at h
  exact h

private lemma divTriple (hB : IsCovering 14 5 3 B) (hp : deg B p = 13)
    (size : B.card ≤ 39) {T : Block} (ht : T.card = 3) :
    3 ∣ extra B T := by
  by_cases e : extra B T = 0
  · rw [e]
    exact dvd_zero _
  obtain ⟨L,hl,s⟩ := support hB hp size ht (Nat.pos_of_ne_zero e)
  have sz : (L.erase p).card = 4 := by
    rw [card_erase_of_mem (mem_rows.mp hl).2,hB.1 L (mem_rows.mp hl).1]
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (L.erase p).card by omega)
  have eq : T = (L.erase p).erase x :=
    eq_of_subset_of_card_le (fun t h => mem_erase.mpr ⟨fun a => out (a ▸ h),s h⟩)
      (by rw [ht,card_erase_of_mem hx,sz])
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp
    (show 1 < ((L.erase p).erase x).card by rw [card_erase_of_mem hx,sz]; decide)
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  obtain ⟨nz,hz⟩ := mem_erase.mp hz
  have xy := twoExtras hB hp size hl hy hx ny
  have xz := twoExtras hB hp size hl hz hx nz
  have yz := twoExtras hB hp size hl hy hz ne
  rw [eq]
  omega

theorem lower_14_5_3 : LowerBound 14 5 3 40 := by
  intro B hB
  by_contra! small
  have size : B.card ≤ 39 := by omega
  obtain ⟨p,hp⟩ := choosePoint hB size
  have tot := excessTotal hB
  rw [(saturate hB hp size).1] at tot
  have dvd : 3 ∣ ∑ T ∈ (univ : Block).powersetCard 3, extra B T :=
    dvd_sum fun T h => divTriple hB hp size (mem_powersetCard.mp h).2
  omega

theorem lower_15_6_4 : LowerBound 15 6 4 100 :=
  CoveringDesignLift.pointDeletion lower_14_5_3

theorem lower_16_7_5 : LowerBound 16 7 5 229 :=
  CoveringDesignLift.pointDeletion lower_15_6_4

end LeapsInBounds.Proofs.CoveringDesignPlane
