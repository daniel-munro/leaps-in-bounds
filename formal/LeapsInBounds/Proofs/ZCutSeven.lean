import LeapsInBounds.Proofs.ZCutTouch

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


/-- A short list with a lower size bound must have many sets attaining it. -/
theorem avg (p : I → F) {a : ℕ} (R : F) (lo : ∀ x ∈ R, a ≤ (p x).card) :
    R.card * (a+1) ≤ (∑ x ∈ R, (p x).card) + (R.filter fun x => (p x).card=a).card := by
  have h (x) (hx : x ∈ R) :
      a+1 ≤ (p x).card + if (p x).card=a then (1:ℕ) else 0 := by
    have := lo x hx
    split <;> omega
  have e := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole] at e
  exact e

theorem seven_min (g : three p D 7) (sd : D.card=7) (sp : P.card≤10)
    (sub : ∀ x ∈ D, p x ⊆ P) (tot : (∑ x ∈ D, (p x).card) ≤ 21) (x) (hx : x ∈ D) :
    2 ≤ (p x).card := by
  by_contra! low
  let R := D.erase x
  have cr : R.card=6 := by rw [show R=D.erase x from rfl,card_erase_of_mem hx,sd]
  rw [← add_sum_erase D _ hx] at tot
  change (p x).card + (∑ y ∈ R, (p y).card) ≤ 21 at tot
  have u (y) (hy : y ∈ R) (z) (hz : z ∈ R) (e : y ≠ z) :
      7 ≤ (p x).card + (p y ∪ p z).card := by
    obtain ⟨ny,dy⟩ := mem_erase.mp hy
    obtain ⟨nz,dz⟩ := mem_erase.mp hz
    have b := g _ hx _ dy _ dz ny.symm nz.symm e
    rw [union_assoc] at b
    exact b.trans (card_union_le _ _)
  have lo (y) (hy : y ∈ R) : 3 ≤ (p y).card := by
    have h (z) (hz : z ∈ R.erase y) : 7 - ((p x).card+(p y).card) ≤ (p z).card := by
      obtain ⟨n,m⟩ := mem_erase.mp hz
      have := u y hy z m n.symm
      have := card_union_le (p y) (p z)
      omega
    have e := sum_le_sum h
    rw [sum_const,smul_eq_mul,card_erase_of_mem hy,cr] at e
    rw [← add_sum_erase R _ hy] at tot
    omega
  let L := R.filter fun y => (p y).card=3
  have many : 3 + (p x).card ≤ L.card := by
    have a := avg p R lo
    rw [cr] at a
    change 6 * (3+1) ≤ (∑ x ∈ R, (p x).card) + L.card at a
    omega
  have a : ∑ y ∈ L, (p y ∩ P).card ≤ P.card := by
    apply thin
    intro y hy z hz ne j _ jy jz
    obtain ⟨dy,cy⟩ := mem_filter.mp hy
    obtain ⟨dz,cz⟩ := mem_filter.mp hz
    have d := u y dy z dz ne
    have e : Disjoint (p y) (p z) := disjoint_card (by omega)
    exact disjoint_left.mp e jy jz
  have same (y) (hy : y ∈ L) : (p y ∩ P).card = 3 := by
    obtain ⟨dy,cy⟩ := mem_filter.mp hy
    rw [inter_eq_left.mpr (sub y (mem_erase.mp dy).2),cy]
  rw [sum_const_nat same] at a
  obtain ⟨y,hy,z,hz,ne⟩ := pick_two (A:=L) (by omega)
  obtain ⟨dy,cy⟩ := mem_filter.mp hy
  obtain ⟨dz,cz⟩ := mem_filter.mp hz
  have := u y dy z dz ne
  have := card_union_le (p y) (p z)
  omega

theorem separated (g : three p D 7) (sp : P.card ≤ 10) (sub : ∀ x ∈ D, p x ⊆ P)
    (hs : H ⊆ D) (sh : 5 ≤ H.card) (small : ∀ x ∈ H, (p x).card ≤ 3)
    (hx : x ∈ H) (hy : y ∈ H) (e : x ≠ y) : 5 ≤ (p x ∪ p y).card := by
  by_contra! h
  let N := (H.erase x).erase y
  have hn : N.card ≥ 3 := by
    dsimp [N]
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.symm,hy⟩),card_erase_of_mem hx]
    omega
  let V := p x ∪ p y
  have v : V ⊆ P := union_subset (sub _ (hs hx)) (sub _ (hs hy))
  have q (z) (hz : z ∈ N) : z ∈ D ∧ p z ⊆ P \ V ∧ V.card=4 := by
    obtain ⟨ny,f⟩ := mem_erase.mp hz
    obtain ⟨nx,d⟩ := mem_erase.mp f
    have w : 7 ≤ (V ∪ p z).card := g _ (hs hx) _ (hs hy) _ (hs d) e nx.symm ny.symm
    have cv : V.card ≤ 4 := by unfold V; omega
    have := small z d
    have := card_union_le V (p z)
    have a := disjoint_card (A:=V) (B:=p z) (by omega)
    exact ⟨hs d,fun j hj => mem_sdiff.mpr ⟨sub _ (hs d) hj,fun hj' => disjoint_left.mp a hj' hj⟩,by omega⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := pick_three hn
  obtain ⟨di,si,c⟩ := q _ hi
  obtain ⟨dj,sj,_⟩ := q _ hj
  obtain ⟨dk,sk,_⟩ := q _ hk
  have a := (g _ di _ dj _ dk ij ik jk).trans (card_le_card (union_subset (union_subset si sj) sk))
  rw [card_sdiff_of_subset v] at a
  omega

theorem seven (g : three p D 7) (sd : D.card=7) (sp : P.card≤10)
    (sub : ∀ x ∈ D, p x ⊆ P) : 22 ≤ ∑ x ∈ D, (p x).card := by
  by_contra! tot
  have lo := seven_min g sd sp sub (by omega)
  let Q := D.filter fun x => (p x).card=2
  have cq : Q.card ≤ 2 := by
    by_contra! e
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := pick_three (A:=Q) (by omega)
    obtain ⟨dx,cx⟩ := mem_filter.mp hx
    obtain ⟨dy,cy⟩ := mem_filter.mp hy
    obtain ⟨dz,cz⟩ := mem_filter.mp hz
    have := g _ dx _ dy _ dz xy xz yz
    have := card_union_le (p x ∪ p y) (p z)
    have := card_union_le (p x) (p y)
    omega
  let S := D.filter fun x => (p x).card ≤ 3
  have ds : S ⊆ D := filter_subset _ _
  have es (x) (hx : x ∈ S) : (p x).card ≤ 3 := (mem_filter.mp hx).2
  have cnt : 7 ≤ Q.card + S.card := by
    have d (x) (hx : x ∈ D) : 4 ≤ (p x).card + (if (p x).card=2 then (1:ℕ) else 0)
        + if (p x).card≤3 then (1:ℕ) else 0 := by
      have := lo x hx
      split_ifs <;> omega
    have a := sum_le_sum d
    rw [sum_const,smul_eq_mul,sd,sum_add_distrib,sum_add_distrib,sum_boole,sum_boole] at a
    change 7 * 4 ≤ (∑ x ∈ D, (p x).card) + Q.card + S.card at a
    omega
  have lin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 5 ≤ (p x ∪ p y).card :=
    fun _ hx _ hy ne => separated g sp sub ds (by omega) es hx hy ne
  have cq' : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨dx,cx⟩ := mem_filter.mp hx
    obtain ⟨dy,cy⟩ := mem_filter.mp hy
    have := lin x (mem_filter.mpr ⟨dx,by omega⟩) y (mem_filter.mpr ⟨dy,by omega⟩) ne
    have := card_union_le (p x) (p y)
    omega
  by_cases h : Q.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨dx,cx⟩ := mem_filter.mp hx
    have sx : x ∈ S := mem_filter.mpr ⟨dx,by omega⟩
    obtain ⟨T,ts,ct⟩ := exists_subset_card_eq
      (show 5 ≤ (S.erase x).card by rw [card_erase_of_mem sx]; omega)
    have get (y) (hy : y ∈ T) : y ∈ S := (mem_erase.mp (ts hy)).2
    have e (y) (hy : y ∈ T) : (p y).card=3 ∧ p y ⊆ P \ p x := by
      have w := lin y (get y hy) x sx (mem_erase.mp (ts hy)).1
      have := es _ (get y hy)
      have := card_union_le (p y) (p x)
      have b := disjoint_card (A:=p y) (B:=p x) (by omega)
      exact ⟨by omega,fun j hj => mem_sdiff.mpr ⟨sub _ (ds (get _ hy)) hj,disjoint_left.mp b hj⟩⟩
    exact no_triples (restrict_three g (A:=T) (fun _ h => ds (get _ h)))
      (fun _ h => (e _ h).1) (fun _ h => (e _ h).2)
      (fun _ i _ j => lin _ (get _ i) _ (get _ j))
      (.inr ⟨ct,by rw [card_sdiff_of_subset (sub _ dx),cx]; omega⟩)
  · have u := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have same : S=D := eq_of_subset_of_card_le ds (by omega)
    have tri (x) (hx : x ∈ S) : (p x).card=3 := by
      have a := es x hx
      have b := lo _ (ds hx)
      by_contra! n
      exact h ⟨x,mem_filter.mpr ⟨ds hx,by omega⟩⟩
    exact no_triples (restrict_three g ds) tri (fun _ i => sub _ (ds i)) lin
      (.inl ⟨by rw [same,sd],sp⟩)

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
