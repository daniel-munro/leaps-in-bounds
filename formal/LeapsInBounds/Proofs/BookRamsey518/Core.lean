module

public import LeapsInBounds.Proofs.BookRamsey518.Class

@[expose] public section

/-!
# A four-regular graph on the local vertices of degree four
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def core (A : V → V → ℤ) (o : V) := redNeighbors A o \ Rare A o
def shortcut (A : V → V → ℤ) (o i j : V) : Prop :=
  i ≠ j ∧ ∃ t ∈ Rare A o, A t i = 1 ∧ A t j = 1
def joined (A : V → V → ℤ) (o i j : V) : Prop :=
  A i j = 1 ∨ shortcut A o i j

@[simp] theorem core_iff {o i : V} :
    i ∈ core A o ↔ A o i = 1 ∧ b A o i = 0 := by
  simp only [core,mem_sdiff,mem_redNeighbors,rare_iff]; tauto

variable (h : Avoiding 4 17 A) {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o)
include h

theorem flip_join {x y : V} (e : joined A o x y) : joined A o y x := by
  rcases e with e|⟨ne,t,ht,tx,ty⟩
  · exact Or.inl (rev h e)
  · exact Or.inr ⟨ne.symm,t,ht,ty,tx⟩

theorem join_ne {x y : V} (e : joined A o x y) : x ≠ y :=
  e.elim (red_ne h) (fun t => t.1)

include hk hm cl

theorem core_size : 16 ≤ (core A o).card ∧ (core A o).card ≤ 18 := by
  have rr := rare_card h hk hm cl
  have he := card_redNeighbors h o
  have sub : Rare A o ⊆ redNeighbors A o := filter_subset _ _
  rw [core,card_sdiff_of_subset sub]
  omega

theorem boundary {x t : V} (hx : x ∈ core A o) (ht : t ∈ Rare A o)
    (tx : A t x = 1) : Rare A o = {t} ∧
      ∃ y ∈ core A o, x ≠ y ∧ redCommon A o t = {x,y} ∧ A x y = 0 := by
  obtain ⟨ox,bx⟩ := core_iff.mp hx
  have ot := (rare_iff.mp ht).1
  have xm := mem_redCommon.mpr ⟨ox,tx⟩
  obtain ⟨one,two⟩ := exceptions h hk hm cl ht xm bx
  have size : (redCommon A o t).card = 2 := by have := b_card h ot;omega
  have rem : ((redCommon A o t).erase x).card = 1 := by
    rw [card_erase_of_mem xm,size]
  obtain ⟨y,hy⟩ := card_eq_one.mp rem
  obtain ⟨yx,ym⟩ := mem_erase.mp (show y ∈ (redCommon A o t).erase x by simp [hy])
  have cy : y ∈ core A o := by
    obtain ⟨oy,ty⟩ := mem_redCommon.mp ym
    exact mem_sdiff.mpr ⟨mem_redNeighbors.mpr oy,by simp [one,(red_ne h ty).symm]⟩
  refine ⟨one,y,cy,yx.symm,?_,cl _ ot x xm y ym⟩
  rw [← hy,insert_erase xm]

theorem ends {x y : V} (hx : x ∈ core A o) (hy : y ∈ core A o)
    (e : shortcut A o x y) : ∃ t ∈ Rare A o, Rare A o = {t} ∧
      redCommon A o t = {x,y} ∧ A t x = 1 ∧ A t y = 1 ∧ restricted A o t := by
  obtain ⟨ne,t,ht,tx,ty⟩ := e
  obtain ⟨one,z,_,_,eq,_⟩ := boundary h hk hm cl hx ht tx
  have ym := mem_redCommon.mpr ⟨(core_iff.mp hy).1,ty⟩
  have yz : y=z := by simpa [eq,ne.symm] using ym
  subst z
  refine ⟨t,ht,one,eq,tx,ty,Or.inr ?_⟩
  rw [← card_redCommon h,eq]
  simp [ne]

open Classical in
theorem new_card {x : V} (hx : x ∈ core A o) :
    ((core A o).filter (joined A o x)).card = 4 := by
  obtain ⟨ox,bx⟩ := core_iff.mp hx
  have count : (redCommon A o x).card = 4 := by have := b_card h ox;omega
  by_cases exists_t : ∃ t ∈ Rare A o, A t x = 1
  · obtain ⟨t,ht,tx⟩ := exists_t
    obtain ⟨one,y,hy,ne,eq,xy⟩ := boundary h hk hm cl hx ht tx
    have ty := (mem_redCommon.mp (show y ∈ redCommon A o t by simp [eq])).2
    have tm := mem_redCommon.mpr ⟨(rare_iff.mp ht).1,rev h tx⟩
    have same : (core A o).filter (joined A o x) =
        insert y ((redCommon A o x).erase t) := by
      ext i
      rw [mem_filter,mem_insert,mem_erase]
      constructor
      · rintro ⟨hi,xi|⟨nx,u,hu,_,ui⟩⟩
        · right
          have it := (mem_sdiff.mp hi).2
          exact ⟨fun e => it (e.symm ▸ ht),mem_redCommon.mpr ⟨(core_iff.mp hi).1,xi⟩⟩
        · rw [one,mem_singleton] at hu
          subst u
          have ii := mem_redCommon.mpr ⟨(core_iff.mp hi).1,ui⟩
          left; simpa [eq,nx.symm] using ii
      · rintro (rfl|⟨it,ii⟩)
        · exact ⟨hy,Or.inr ⟨ne,t,ht,tx,ty⟩⟩
        · have oi := (mem_redCommon.mp ii).1
          exact ⟨mem_sdiff.mpr ⟨mem_redNeighbors.mpr oi,by simp [one,it]⟩,
            Or.inl (mem_redCommon.mp ii).2⟩
    rw [same,card_insert_of_notMem (by simp [xy]),card_erase_of_mem tm,count]
  · suffices (core A o).filter (joined A o x) = redCommon A o x by rw [this,count]
    ext i;rw [mem_filter]
    constructor
    · rintro ⟨hi,xi|⟨_,t,ht,tx,_⟩⟩
      · exact mem_redCommon.mpr ⟨(core_iff.mp hi).1,xi⟩
      · exact (exists_t ⟨t,ht,tx⟩).elim
    · intro hi
      obtain ⟨oi,xi⟩ := mem_redCommon.mp hi
      exact ⟨mem_sdiff.mpr ⟨mem_redNeighbors.mpr oi,fun ir => exists_t ⟨i,ir,rev h xi⟩⟩,
        Or.inl xi⟩

end LeapsInBounds.Proofs.BookRamsey518
