import LeapsInBounds.Proofs.ZCutTouch

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


/-- Two intersecting pairs rule out their three points in all other pairs. -/
theorem shrink_pairs (g : three p D 5) (sub : ∀ x ∈ D, p x ⊆ P)
    (pair : ∀ x ∈ D, (p x).card=2) (sd : 3 ≤ D.card) (sp : P.card < D.card*2) :
    ∃ A ⊆ D, ∃ B : F, A.card+2=D.card ∧ B.card+3=P.card ∧ ∀ x ∈ A, p x ⊆ B := by
  have hit : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ ∃ j ∈ P, j ∈ p x ∧ j ∈ p y := by
    by_contra! n
    have s : ∑ x ∈ D, (p x ∩ P).card ≤ P.card :=
      thin (fun x hx y hy e j hj jx jy => n x hx y hy e j hj jx jy)
    have f (x) (hx : x ∈ D) : (p x ∩ P).card=2 := by rw [inter_eq_left.mpr (sub _ hx),pair _ hx]
    rw [sum_const_nat f] at s
    omega
  obtain ⟨x,hx,y,hy,e,j,_,jx,jy⟩ := hit
  let A := (D.erase x).erase y
  have a : A.card+2=D.card := by
    dsimp [A]
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.symm,hy⟩),card_erase_of_mem hx]
    omega
  let L := p x ∪ p y
  have v : L ⊆ P := union_subset (sub _ hx) (sub _ hy)
  have low : L.card ≤ 3 := by
    have i := card_pos.mpr (show (p x ∩ p y).Nonempty from ⟨j,mem_inter.mpr ⟨jx,jy⟩⟩)
    have c := card_union_add_card_inter (p x) (p y)
    rw [pair _ hx,pair _ hy] at c
    unfold L
    omega
  have r (z) (hz : z ∈ A) : z ∈ D ∧ L.card=3 ∧ p z ⊆ P \ L := by
    obtain ⟨ny,f⟩ := mem_erase.mp hz
    obtain ⟨nx,d⟩ := mem_erase.mp f
    have q : 5 ≤ (L ∪ p z).card := g _ hx _ hy _ d e nx.symm ny.symm
    have := card_union_le L (p z)
    have := pair _ d
    have u := disjoint_card (A:=L) (B:=p z) (by omega)
    exact ⟨d,by omega, fun i hi => mem_sdiff.mpr ⟨sub _ d hi,fun h => disjoint_left.mp u h hi⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  exact ⟨A,fun _ h => (r _ h).1,P \ L,a,
    by rw [card_sdiff_of_subset v]; have := (r _ hz).2.1;have := card_le_card v;omega,
    fun _ h => (r _ h).2.2⟩

theorem pairs_nine (g : four p D 6) (sub : ∀ x ∈ D, p x ⊆ P)
    (pair : ∀ x ∈ D, (p x).card=2) (sd : D.card=7) (sp : P.card=9) : False := by
  have f : three p D 5 := by
    intro x hx y hy z hz xy xz yz
    by_contra! e
    let L := p x ∪ p y ∪ p z
    have v : L ⊆ P := union_subset (union_subset (sub _ hx) (sub _ hy)) (sub _ hz)
    have low : L.card ≤ 4 := by unfold L; omega
    let R := ((D.erase x).erase y).erase z
    have n : R.card=4 := by
      have xh : y ∈ D.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
      have yh : z ∈ (D.erase x).erase y := mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,hz⟩⟩
      dsimp [R]
      rw [card_erase_of_mem yh,card_erase_of_mem xh,card_erase_of_mem hx,sd]
    have q (w) (hw : w ∈ R) : w ∈ D ∧ L.card=4 ∧ p w ⊆ P \ L := by
      obtain ⟨nz,f⟩ := mem_erase.mp hw
      obtain ⟨ny,b⟩ := mem_erase.mp f
      obtain ⟨nx,d⟩ := mem_erase.mp b
      have u : 6 ≤ (L ∪ p w).card := g _ hx _ hy _ hz _ d xy xz nx.symm yz ny.symm nz.symm
      have := pair _ d
      have := card_union_le L (p w)
      have h := disjoint_card (A:=L) (B:=p w) (by omega)
      exact ⟨d,by omega,fun i hi => mem_sdiff.mpr ⟨sub _ d hi,fun t => disjoint_left.mp h t hi⟩⟩
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := pick_three
      (show 3 ≤ (R.erase w).card by rw [card_erase_of_mem hw,n])
    obtain ⟨di,_,si⟩ := q i (mem_erase.mp hi).2
    obtain ⟨dj,_,sj⟩ := q j (mem_erase.mp hj).2
    obtain ⟨dk,_,sk⟩ := q k (mem_erase.mp hk).2
    obtain ⟨dw,cw,sw⟩ := q w hw
    have a := (g _ di _ dj _ dk _ dw ij ik (mem_erase.mp hi).1 jk (mem_erase.mp hj).1
      (mem_erase.mp hk).1).trans (card_le_card (union_subset (union_subset (union_subset si sj) sk) sw))
    rw [card_sdiff_of_subset v] at a
    omega
  obtain ⟨A,ad,B,aa,bb,s⟩ := shrink_pairs f sub pair (by omega) (by omega)
  obtain ⟨C,ca,U,cc,uu,t⟩ := shrink_pairs (restrict_three f ad) s
    (fun _ h => pair _ (ad h)) (by omega) (by omega)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := pick_three (show 3 ≤ C.card by omega)
  have a := (f _ (ad (ca hx)) _ (ad (ca hy)) _ (ad (ca hz)) xy xz yz).trans
    (card_le_card (union_subset (union_subset (t _ hx) (t _ hy)) (t _ hz)))
  omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
