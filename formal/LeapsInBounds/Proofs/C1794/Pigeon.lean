module
public import LeapsInBounds.Proofs.C1794.Cells

/-! Two different cells must each contain a pair when there are six thin points. -/
@[expose] public section
namespace C1794.Five
open Finset
variable {C : Common} {X Y : PrivateRows} {i j k l : Ordinary}

theorem thin_cell_size (h : Pattern C X Y) (z : Slot) :
    (thin C X Y ∩ cell X Y z).card ≤ 2 := by
  let D := thin C X Y ∩ cell X Y z
  have sub (i : Ordinary) (mi : i ∈ D) : i ∈ thin C X Y ∧ slot X Y i = z := by
    obtain ⟨a,b⟩ := mem_inter.mp mi
    exact ⟨a,(in_cell h a z).mp b⟩
  have bound (r : R) (_ : r ∈ univ) : (C r ∩ D).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ci,di⟩ := mem_inter.mp hi
    obtain ⟨cj,dj⟩ := mem_inter.mp hj
    obtain ⟨ti,si⟩ := sub i di
    obtain ⟨tj,sj⟩ := sub j dj
    by_contra ne
    exact disjoint_left.mp (disjoint_in_cell h ti tj ne (si.trans sj.symm))
      (supp_iff.mpr ci) (supp_iff.mpr cj)
  have e := cross univ D C (support C) (fun _ _ => supp_iff.symm)
  simp only [inter_univ] at e
  have le := sum_le_sum bound
  rw [e,sum_congr rfl (fun i hi => thin_two (sub i hi).1),sum_const,sum_const,
    card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at le
  change D.card ≤ 2
  omega

theorem two_pairs (h : Pattern C X Y) (n : 6 ≤ (thin C X Y).card) :
    ∃ i ∈ thin C X Y, ∃ j ∈ thin C X Y, ∃ k ∈ thin C X Y, ∃ l ∈ thin C X Y,
      i ≠ j ∧ k ≠ l ∧ slot X Y i = slot X Y j ∧ slot X Y k = slot X Y l ∧
      slot X Y i ≠ slot X Y k := by
  have m : (univ : Finset Slot).card = 4 := by decide
  have b : (univ : Finset Slot).card < (thin C X Y).card := by omega
  obtain ⟨i,ti,j,tj,ne,ij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to b
    (f:=slot X Y) (fun _ _ => mem_univ _)
  let z := slot X Y i
  let D := thin C X Y \ cell X Y z
  have cut : (univ.erase z).card < D.card := by
    have a := thin_cell_size h z
    have := card_sdiff_add_card_inter (thin C X Y) (cell X Y z)
    rw [card_erase_of_mem (mem_univ _),m]
    unfold D
    omega
  have sub (k : Ordinary) (mk : k ∈ D) : slot X Y k ∈ univ.erase z := by
    obtain ⟨tk,off⟩ := mem_sdiff.mp mk
    exact mem_erase.mpr ⟨mt (in_cell h tk z).mpr off,mem_univ _⟩
  obtain ⟨k,tk,l,tl,kl,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cut (f:=slot X Y) sub
  exact ⟨i,ti,j,tj,k,(mem_sdiff.mp tk).1,l,(mem_sdiff.mp tl).1,ne,kl,ij,eq,
    (mem_erase.mp (sub k tk)).1.symm⟩

theorem square (h : Pattern C X Y)
    (ti : i ∈ thin C X Y) (tj : j ∈ thin C X Y) (tk : k ∈ thin C X Y) (tl : l ∈ thin C X Y)
    (ij : i ≠ j) (kl : k ≠ l) (u : slot X Y i = slot X Y j)
    (v : slot X Y k = slot X Y l) (ne : slot X Y i ≠ slot X Y k) :
    ∃ a b c d : R, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      support C i = {a,b} ∧ support C j = {c,d} ∧
      support C k = {a,c} ∧ support C l = {b,d} := by
  have hit {p q : Ordinary} (tp : p ∈ thin C X Y) (tq : q ∈ thin C X Y)
      (diff : slot X Y p ≠ slot X Y q) :
      ∃ a ∈ support C p, a ∈ support C q := by
    obtain ⟨a,ap,aq⟩ := off_hits h tp rfl (mt (in_cell h tq _).mp diff.symm)
    exact ⟨a,ap,supp_iff.mpr aq⟩
  obtain ⟨a,ia,ka⟩ := hit ti tk ne
  obtain ⟨b,ib,lb⟩ := hit ti tl (by rwa [← v])
  obtain ⟨c,jc,kc⟩ := hit tj tk (by rwa [← u])
  obtain ⟨d,jd,ld⟩ := hit tj tl (by rwa [← u,← v])
  have apart {E F : Finset R} {r s} (e : Disjoint E F) (x : r ∈ E) (y : s ∈ F) : r ≠ s :=
    fun eq => disjoint_left.mp e x (eq.symm ▸ y)
  have m := disjoint_in_cell h ti tj ij u
  have n := disjoint_in_cell h tk tl kl v
  have exact2 {p : Ordinary} {r s} (tp : p ∈ thin C X Y)
      (x : r ∈ support C p) (y : s ∈ support C p) (rs : r ≠ s) : support C p = {r,s} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨x,singleton_subset_iff.mpr y⟩)
      (by rw [thin_two tp,card_pair rs])).symm
  exact ⟨a,b,c,d,apart n ka lb,apart m ia jc,apart m ia jd,apart m ib jc,
    apart m ib jd,apart n kc ld,exact2 ti ia ib (apart n ka lb),exact2 tj jc jd (apart n kc ld),
    exact2 tk ka kc (apart m ia jc),exact2 tl lb ld (apart m ib jd)⟩

end C1794.Five
