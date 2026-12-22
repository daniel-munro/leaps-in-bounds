module
public import LeapsInBounds.Proofs.C1794.Project

/-! Points meeting two common rows and exactly one private row per side.
The two private choices assign such a point to one of four cells. -/
@[expose] public section
namespace C1794.Five
open Finset

def isolated (C : Common) := univ.filter fun i => miss C i = ∅
def once (C : Common) := univ.filter fun i => (support C i).card = 1
def outside (X : PrivateRows) := univ \ (X 0 ∪ X 1)

variable {C : Common} {X : PrivateRows}
theorem symm_miss {i j : Ordinary} (m : j ∈ miss C i) : i ∈ miss C j :=
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.symm⟩

theorem out_size (h : Side C X) : (outside X).card = (X 0 ∩ X 1).card := by
  have eq := card_union_add_card_inter (X 0) (X 1)
  rw [h.size,h.size] at eq
  rw [outside,card_univ_sdiff,Fintype.card_fin]
  omega

theorem out_iso (h : Side C X) : outside X ⊆ isolated C := by
  intro i hi
  have m := (mem_sdiff.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro j hj
  obtain ⟨r,ri,_⟩ := h.edge i j hj
  apply m
  have e : r = 0 ∨ r = 1 := by omega
  rcases e with rfl|rfl
  · exact mem_union_left _ ri
  · exact mem_union_right _ ri

theorem once_row (h : Side C X) {i : Ordinary} {r : Fin 5} (sing : support C i = {r}) :
    outside X ⊆ C r := by
  intro j hj
  have m : miss C j = ∅ := (mem_filter.mp (out_iso h hj)).2
  by_contra no
  have d : Disjoint (support C i) (support C j) := by
    rw [sing]
    simpa [support] using no
  have e := symm_miss (C:=C) (i:=i) (j:=j) (mem_filter.mpr ⟨mem_univ _,d⟩)
  rw [m] at e
  exact notMem_empty _ e

abbrev R := Fin 5
abbrev Slot := Fin 2 × Fin 2
def twiceCommon (C : Common) := univ.filter fun i => (support C i).card = 2
def shared (X : PrivateRows) := X 0 ∩ X 1
def thin (C : Common) (X Y : PrivateRows) := twiceCommon C \ (shared X ∪ shared Y)
def cell (X Y : PrivateRows) (z : Slot) := X z.1 ∩ Y z.2
def pick (X : PrivateRows) (i : Ordinary) : Fin 2 := if i ∈ X 0 then 0 else 1
def slot (X Y : PrivateRows) (i : Ordinary) := (pick X i,pick Y i)

variable {Y : PrivateRows} {i j : Ordinary} {r s : R}

theorem supp_iff : r ∈ support C i ↔ i ∈ C r := by simp [support]

theorem total_common (h : Pattern C X Y) : ∑ i, (support C i).card = 30 := by
  have m := cross univ univ C (support C) (fun _ _ => supp_iff.symm)
  simp only [inter_univ,h.size,sum_const,card_univ,Fintype.card_fin] at m
  exact m.symm

theorem once_shared (h : Side C X) : once C ⊆ shared X := by
  intro i hi
  have one : (support C i).card = 1 := (mem_filter.mp hi).2
  have n := h.minimum i
  have all : support X i = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; omega)
  have f (r : Fin 2) : i ∈ X r := (mem_filter.mp (show r ∈ support X i by rw [all]; simp)).2
  exact mem_inter.mpr ⟨f 0,f 1⟩

theorem two_iff : i ∈ twiceCommon C ↔ (support C i).card = 2 := by simp [twiceCommon]
theorem once_iff : i ∈ once C ↔ (support C i).card = 1 := by simp [once]

theorem many_thin (h : Pattern C X Y) (x : (shared X).card ≤ 3) (y : (shared Y).card ≤ 3) :
    6 ≤ (thin C X Y).card := by
  have point (i : Ordinary) (_ : i ∈ univ) :
      3 ≤ (support C i).card + (if i ∈ once C then 2 else 0) +
        (if i ∈ twiceCommon C then 1 else 0) := by
    have := card_pos.mpr (h.seen i)
    simp only [two_iff,once_iff]
    split_ifs <;> omega
  have m := sum_le_sum point
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    total_common h,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,
    univ_inter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at m
  have ox := once_shared h.left
  have oy := once_shared h.right
  have b := card_le_card (subset_inter ox oy)
  have a := card_union_add_card_inter (shared X) (shared Y)
  have sub : once C ∪ (twiceCommon C ∩ (shared X ∪ shared Y)) ⊆ shared X ∪ shared Y :=
    union_subset (ox.trans subset_union_left) inter_subset_right
  have dis : Disjoint (once C) (twiceCommon C ∩ (shared X ∪ shared Y)) := by
    refine disjoint_left.mpr ?_
    intro k hk mk
    have := once_iff.mp hk
    have := two_iff.mp (mem_inter.mp mk).1
    omega
  have t := card_le_card sub
  rw [card_union_of_disjoint dis] at t
  unfold thin
  have := card_sdiff_add_card_inter (twiceCommon C) (shared X ∪ shared Y)
  omega

theorem thin_two (a : i ∈ thin C X Y) : (support C i).card = 2 :=
  two_iff.mp (mem_sdiff.mp a).1

theorem side_pick (h : Side C X) (a : (support C i).card = 2) (b : i ∉ shared X)
    (t : Fin 2) : i ∈ X t ↔ t = pick X i := by
  have lo := h.minimum i
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (support X i).card by omega)
  have yes : i ∈ X 0 ∨ i ∈ X 1 := by
    have v : i ∈ X k := (mem_filter.mp hk).2
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> tauto
  simp only [shared,mem_inter] at b
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;>
    by_cases p : i ∈ X 0 <;> simp [pick,p] <;> tauto

theorem in_cell (h : Pattern C X Y) (a : i ∈ thin C X Y) (z : Slot) :
    i ∈ cell X Y z ↔ slot X Y i = z := by
  have m := not_or.mp (mt mem_union.mpr (mem_sdiff.mp a).2)
  rw [cell,mem_inter,side_pick h.left (thin_two a) m.1,side_pick h.right (thin_two a) m.2]
  simp [slot,Prod.ext_iff,eq_comm]

theorem cell_cap (h : Pattern C X Y) (z : Slot) : (cell X Y z).card ≤ 5 := h.across _ _

theorem off_hits (h : Pattern C X Y) (a : i ∈ thin C X Y) {z : Slot}
    (key : slot X Y i = z) (off : j ∉ cell X Y z) :
    ∃ r ∈ support C i, j ∈ C r := by
  by_contra no
  have m : j ∈ miss C i := mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr
    (fun t ht u => no ⟨t,ht,supp_iff.mp u⟩)⟩
  obtain ⟨r,ir,jr⟩ := h.left.edge i j m
  obtain ⟨s,is,js⟩ := h.right.edge i j m
  have eq := (in_cell h a (r,s)).mp (mem_inter.mpr ⟨ir,is⟩)
  rw [← key,eq] at off
  exact off (mem_inter.mpr ⟨jr,js⟩)

theorem off_pair (h : Pattern C X Y) (a : i ∈ thin C X Y) {z : Slot}
    (key : slot X Y i = z) (eq : support C i = {r,s}) (off : j ∉ cell X Y z) :
    j ∈ C r ∨ j ∈ C s := by
  obtain ⟨t,m,tj⟩ := off_hits h a key off
  rw [eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> tauto

theorem thin_overlap (h : Pattern C X Y) (a : i ∈ thin C X Y) (eq : support C i = {r,s}) :
    (C r ∩ C s).card ≤ 2 := by
  let U := cell X Y (slot X Y i)
  have sub : univ \ U ⊆ C r ∪ C s := fun _ m =>
    mem_union.mpr (off_pair h a rfl eq (mem_sdiff.mp m).2)
  have inU : i ∈ U := (in_cell h a _).mpr rfl
  have ir : i ∈ C r := supp_iff.mp (by rw [eq]; simp)
  have cap : U.card ≤ 5 := cell_cap h _
  have b := card_le_card (insert_subset_iff.mpr ⟨mem_union_left _ ir,sub⟩)
  rw [card_insert_of_notMem (by simp [inU]),card_univ_sdiff,Fintype.card_fin] at b
  have t := card_union_add_card_inter (C r) (C s)
  rw [h.size,h.size] at t
  omega

theorem disjoint_in_cell (h : Pattern C X Y) (a : i ∈ thin C X Y)
    (b : j ∈ thin C X Y) (ne : i ≠ j) (same : slot X Y i = slot X Y j) :
    Disjoint (support C i) (support C j) := by
  by_contra no
  obtain ⟨p,pi,pj⟩ := not_disjoint_iff.mp no
  have pair (k : Ordinary) (t : k ∈ thin C X Y) (pk : p ∈ support C k) :
      ∃ q, support C k = {p,q} := by
    obtain ⟨q,hq⟩ := card_eq_one.mp (show ((support C k).erase p).card = 1 by
      rw [card_erase_of_mem pk,thin_two t])
    exact ⟨q,by rw [← hq,insert_erase pk]⟩
  obtain ⟨q,iq⟩ := pair i a pi
  obtain ⟨v,jv⟩ := pair j b pj
  let U := cell X Y (slot X Y j)
  have sub : univ \ U ⊆ C p ∪ (C q ∩ C v) := by
    intro k m
    have o := (mem_sdiff.mp m).2
    have f := off_pair h a same iq o
    have g := off_pair h b rfl jv o
    simp only [mem_union,mem_inter]
    tauto
  have dis : Disjoint ({i,j} : Set14) (univ \ U) := by
    have ui : i ∈ U := (in_cell h a _).mpr same
    have uj : j ∈ U := (in_cell h b _).mpr rfl
    exact disjoint_left.mpr (by
      intro k mk out
      simp only [mem_insert,mem_singleton] at mk
      exact (mem_sdiff.mp out).2 (by rcases mk with rfl|rfl <;> assumption))
  have ij : ({i,j} : Set14) ⊆ C p :=
    insert_subset_iff.mpr ⟨supp_iff.mp pi,singleton_subset_iff.mpr (supp_iff.mp pj)⟩
  have cap : U.card ≤ 5 := cell_cap h _
  have le := card_le_card (union_subset (ij.trans subset_union_left) sub)
  rw [card_union_of_disjoint dis,card_pair ne,card_univ_sdiff,Fintype.card_fin] at le
  by_cases e : q = v
  · subst v
    rw [inter_self] at le
    have ss : ({i,j} : Set14) ⊆ C p ∩ C q := subset_inter ij (by
      rw [insert_subset_iff,singleton_subset_iff,← supp_iff,← supp_iff,iq,jv]; simp)
    have m := card_le_card ss
    rw [card_pair ne] at m
    have t := card_union_add_card_inter (C p) (C q)
    rw [h.size,h.size] at t
    omega
  have := (le.trans (card_union_le _ _))
  rw [h.size] at this
  have := h.overlap q v e
  omega

end C1794.Five
