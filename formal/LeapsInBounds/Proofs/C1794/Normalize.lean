module
public import LeapsInBounds.Proofs.C1794.Twins

/-! At least eleven singleton columns leave room for at most two
disjoint twin pairs. If there is a second pair, put its four remaining
positions last. -/
@[expose] public section
namespace C1794
open Finset
def tail4 : Trace := {3,4,5,6}

theorem align4 (s : Trace) (n : s.card = 4) :
    ∃ p : Equiv.Perm Pos, ∀ r ∈ tail4, p r ∈ s := by
  let A := (↑tail4 : Set Pos)
  let B := (↑s : Set Pos)
  have eq : Fintype.card A = Fintype.card B := by
    change Fintype.card ↥tail4 = Fintype.card ↥s
    rw [Fintype.card_coe,Fintype.card_coe,n]
    decide
  let z := Fintype.equivOfCardEq eq
  let u : ↥Aᶜ ≃ ↥Bᶜ := Fintype.equivOfCardEq (by rw [Fintype.card_compl_set,Fintype.card_compl_set,eq])
  obtain ⟨p,hp⟩ := (Equiv.Set.compl z).symm u
  refine ⟨p,?_⟩
  intro r hr
  have w : p r = (z ⟨r,hr⟩).val := hp ⟨r,hr⟩
  rw [w]
  exact (z ⟨r,hr⟩).property

theorem few {S : Matrix} (many : 11 ≤ (singles S).card)
    {x y : Point} (xy : x ≠ y) (tw : S x = S y)
    {e : Ordinary ↪ Point} (he : univ.map e = univ \ {x,y})
    {i j k l : Ordinary} (ij : i ≠ j) (kl : k ≠ l)
    (t : S (e i) = S (e j)) (u : S (e k) = S (e l)) :
    S (e i) = S (e k) := by
  by_contra ne
  have ik : i ≠ k := by rintro rfl; exact ne rfl
  have il : i ≠ l := by rintro rfl; exact ne u.symm
  have jk : j ≠ k := by rintro rfl; exact ne t
  have jl : j ≠ l := by rintro rfl; exact ne (t.trans u.symm)
  have ix (r : Ordinary) := (away he r).1
  have iy (r : Ordinary) := (away he r).2
  have no {z w : Point} (zw : z ≠ w) (eq : S z = S w) : z ∈ univ \ singles S :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => zw (single_iff.mp h w eq)⟩
  let d : Finset Point := {x,y,e i,e j,e k,e l}
  have sub : d ⊆ univ \ singles S := by
    simp only [d,insert_subset_iff,singleton_subset_iff]
    exact ⟨no xy tw,no xy.symm tw.symm,no (e.injective.ne ij) t,
      no (e.injective.ne ij.symm) t.symm,no (e.injective.ne kl) u,no (e.injective.ne kl.symm) u.symm⟩
  have n : d.card = 6 := by
    simp [d,xy,ix,iy,ij,ik,il,jk,jl,kl]
  have b := card_le_card sub
  rw [n,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  omega

theorem normalized {S : Matrix} (h : Link S) (many : 11 ≤ (singles S).card)
    {x y : Point} (xy : x ≠ y) (tw : S x = S y)
    {e : Ordinary ↪ Point} (he : univ.map e = univ \ {x,y}) :
    ∃ b : Pos ↪ Row, univ.map b = univ \ S x ∧
    ∀ i j, i ≠ j → S (e i) = S (e j) → part S e b i = tail4 := by
  obtain ⟨a,ha⟩ := indexSet (univ \ S x) (show (univ \ S x).card = 7 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.weight])
  by_cases ex : ∃ i j, i ≠ j ∧ S (e i) = S (e j)
  · obtain ⟨k,l,kl,t⟩ := ex
    obtain ⟨p,hp⟩ := align4 _ (h.back_weight xy tw he ha k)
    let b := p.toEmbedding.trans a
    have hb : univ.map b = univ \ S x := by
      rw [← ha,← map_map]
      simp
    refine ⟨b,hb,?_⟩
    intro i j ij u
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro r hr
      have m : a (p r) ∈ S (e k) := (mem_filter.mp (hp r hr)).2
      rw [← few many xy tw he ij kl u t] at m
      exact mem_filter.mpr ⟨mem_univ _,m⟩
    · rw [h.back_weight xy tw he hb i]
      decide
  exact ⟨a,ha,fun i j ij u => (ex ⟨i,j,ij,u⟩).elim⟩

end C1794
