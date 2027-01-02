module

public import LeapsInBounds.Proofs.BookRamsey719.Slots

@[expose] public section

/-!
# Counting the available positions for neighbours of local degree three
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i j k : V}

def threes (A : Graph) (o i : V) := (nb A (good A o) i).filter fun j => count A o j = 3

@[simp] theorem mem_threes :
    j ∈ threes A o i ↔ (j ∈ good A o ∧ A i j = 1) ∧ count A o j = 3 := by
  simp [threes]

def available (A : Graph) (o i : V) := fringe A o \ slots A o i

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
include h mx ho

omit mx ho in
theorem slot_count (hj : j ∈ threes A o i) : (slots A o j).card = 3 := by
  obtain ⟨⟨gj,_⟩,dj⟩ := mem_threes.mp hj
  have z : ((slots A o j).card:ℤ) = 6-count A o j := fringe_degree h gj
  omega

theorem slot_room (hi : i ∈ good A o) (hj : j ∈ threes A o i) :
    slots A o j ⊆ available A o i := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  obtain ⟨⟨gj,ij⟩,_⟩ := mem_threes.mp hj
  have pj := mem_redCommon.mpr ⟨(mem_good.mp gj).1,ij⟩
  intro w hw
  refine mem_sdiff.mpr ⟨slots_sub A o j hw,fun wi => ?_⟩
  have e := independent h mx oi ho di qi pj (mem_slots.mp wi).1
  have f := (mem_nb.mp hw).2
  omega

theorem overlap (hi : i ∈ good A o) (hj : j ∈ threes A o i)
    (hk : k ∈ threes A o i) (ne : j ≠ k) : (slots A o j ∩ slots A o k).card ≤ 1 := by
  obtain ⟨⟨gj,ij⟩,dj⟩ := mem_threes.mp hj
  obtain ⟨⟨gk,ik⟩,_⟩ := mem_threes.mp hk
  have q := (three_side h mx ho gj dj (good_sub _ _ gk) ne.symm
    (no_triangle h mx ho hi gj gk ij ik)).2
  have s : insert i (slots A o j ∩ slots A o k) ⊆ nb A (pages A o j) k := by
    refine insert_subset_iff.mpr ⟨mem_nb.mpr ⟨mem_redCommon.mpr ⟨(mem_good.mp hi).1,
      flip h ij⟩,flip h ik⟩,?_⟩
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_nb.mpr ⟨(mem_slots.mp a).1,(mem_nb.mp b).2⟩
  have w := card_le_card s
  have n : i ∉ slots A o j ∩ slots A o k := fun e =>
    (mem_slots.mp (mem_inter.mp e).1).2 hi
  rw [card_insert_of_notMem n] at w
  rw [← nb_card h] at q
  omega

omit mx in
theorem room_size (hi : i ∈ good A o) :
    ((available A o i).card:ℤ) = 17 - (good A o).card + count A o i := by
  have z := card_sdiff_add_card_eq_card (slots_sub A o i)
  have f := fringe_card h ho
  have q : ((slots A o i).card:ℤ) = 6-count A o i := fringe_degree h hi
  unfold available
  omega

theorem two_threes (hi : i ∈ good A o) (p : 1 < (threes A o i).card) :
    (good A o).card ≤ 12 + count A o i := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp p
  have q := overlap h mx ho hi hx hy xy
  have a := slot_count h hx
  have b := slot_count h hy
  have t := card_union_add_card_inter (slots A o x) (slots A o y)
  have u := card_le_card (union_subset (slot_room h mx ho hi hx) (slot_room h mx ho hi hy))
  have l := room_size h ho hi
  omega

theorem three_threes (hi : i ∈ good A o) (p : 2 < (threes A o i).card) :
    (good A o).card ≤ 11 + count A o i := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp p
  have p1 := overlap h mx ho hi hx hy xy
  have p2 := overlap h mx ho hi hx hz xz
  have p3 := overlap h mx ho hi hy hz yz
  have a := slot_count h hx
  have b := slot_count h hy
  have c := slot_count h hz
  have t := card_union_add_card_inter (slots A o x) (slots A o y)
  have m := card_union_add_card_inter (slots A o x ∪ slots A o y) (slots A o z)
  rw [union_inter_distrib_right] at m
  have n := card_union_le (slots A o x ∩ slots A o z) (slots A o y ∩ slots A o z)
  have u := card_le_card (union_subset
    (union_subset (slot_room h mx ho hi hx) (slot_room h mx ho hi hy)) (slot_room h mx ho hi hz))
  have l := room_size h ho hi
  omega
end LeapsInBounds.Proofs.BookRamsey719
