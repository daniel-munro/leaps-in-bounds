module

public import LeapsInBounds.Proofs.BookRamsey518.Local

@[expose] public section

/-!
# Two-step walks around an edge of the local graph
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def ways (A : V → V → ℤ) (o x w : V) := ∑ v ∈ redCommon A o x, A v w
variable (h : Avoiding 4 17 A)
include h

theorem rev {i j : V} (e : A i j = 1) : A j i = 1 := (h.symm j i).trans e

theorem ways_card (o x w : V) :
    ways A o x w = (((redCommon A o x).filter (fun v => A v w = 1)).card:ℤ) := by
  have a := sum_const (s:=(redCommon A o x).filter (fun v => A v w = 1)) (1:ℤ)
  rw [nsmul_eq_mul,mul_one,sum_filter] at a
  rw [← a]
  apply sum_congr rfl; intro i _
  rcases h.binary i w with b|b <;> simp [b]

theorem via {o x w : V} (p : 0 < ways A o x w) :
    ∃ v ∈ redCommon A o x, A v w = 1 := by
  rw [ways_card h] at p
  obtain ⟨v,hv⟩ := card_pos.mp
    (show 0 < ((redCommon A o x).filter (fun v => A v w = 1)).card by omega)
  exact ⟨v,mem_filter.mp hv⟩

theorem misses {o x w : V} (cl : clearAt A o x) (ow : A o w = 1)
    (p : 0 < ways A o x w) : A x w = 0 := by
  obtain ⟨v,hv,vw⟩ := via h p
  rcases h.binary x w with b|b
  · exact b
  · have := cl _ hv w (mem_redCommon.mpr ⟨ow,b⟩); omega

theorem ways_limit {o x w : V} (hk : 18 ≤ deg A o) (ox : A o x = 1) (cl : clearAt A o x)
    (ow : A o w = 1) (ne : x ≠ w) : A x w + ways A o x w ≤ 1 := by
  by_cases p : 0 < ways A o x w
  · have xw := misses h cl ow p
    rw [xw,zero_add,ways_card h]
    by_contra! nn
    obtain ⟨v,hv,t,ht,vt⟩ := one_lt_card.mp (show
        1 < ((redCommon A o x).filter (fun v => A v w = 1)).card by omega)
    obtain ⟨hv,vw⟩ := mem_filter.mp hv
    obtain ⟨ht,tw⟩ := mem_filter.mp ht
    obtain ⟨ov,xv⟩ := mem_redCommon.mp hv
    obtain ⟨ot,xt⟩ := mem_redCommon.mp ht
    exact no4 h hk ox ov ow ot xv xt vw (rev h tw) xw (cl _ hv _ ht) ne vt
  · have := h.binary x w; omega

theorem cross {o x y w : V} (hk : 18 ≤ deg A o) (ox : A o x = 1) (oy : A o y = 1)
    (hr : restricted A o x) (xy : A x y = 1) (cx : clearAt A o x) (cy : clearAt A o y) (ow : A o w = 1)
    (px : 0 < ways A o x w) (py : 0 < ways A o y w) : False := by
  obtain ⟨z,hz,zw⟩ := via h px
  obtain ⟨t,ht,tw⟩ := via h py
  obtain ⟨oz,xz⟩ := mem_redCommon.mp hz
  obtain ⟨ot,yt⟩ := mem_redCommon.mp ht
  have xw := misses h cx ow px
  have yw := misses h cy ow py
  have xt := cy x (mem_redCommon.mpr ⟨ox,rev h xy⟩) t ht
  have zy := cx z hz y (mem_redCommon.mpr ⟨oy,xy⟩)
  have zny : z ≠ y := by intro a; rw [a] at zw; omega
  have xnt : x ≠ t := by intro a; rw [← a] at tw; omega
  have znt : z ≠ t := by intro a; rw [a] at xz; omega
  have xnw : x ≠ w := by intro a; rw [← a] at tw; have := rev h tw; omega
  have wny : w ≠ y := by intro a; rw [a] at zw; omega
  rcases h.binary z t with e|e
  · have wy : A w y = 0 := (h.symm w y).trans yw
    exact no5 h hk hr ox oz ow ot oy xz xy zw (rev h tw) (rev h yt) xw xt e zy wy xnw xnt znt zny wny
  · exact no4 h hk ox oz ot oy xz xy e (rev h yt) xt zy xnt zny

theorem ways_ext {o x w : V} (hk : 18 ≤ deg A o) (ox : A o x = 1)
    (cl : clearAt A o x) (ow : A o w = 1) :
    ways A o x w ≤ 1 + if x=w then common A o x - 1 else 0 := by
  split_ifs with ne
  · rw [ways_card h]
    have b := card_le_card (filter_subset (fun v => A v w = 1) (redCommon A o x))
    have c := card_redCommon h o x
    have d := h.red_cap o x ox
    omega
  · have := ways_limit h hk ox cl ow ne
    have b := h.binary x w
    omega

theorem ways_sum (o x : V) : (∑ w ∈ redNeighbors A o, ways A o x w) =
    ∑ z ∈ redCommon A o x, common A o z := by
  unfold ways
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  unfold redNeighbors common
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro w _
  rw [h.symm w z]
  rcases h.binary o w with e|e <;> simp [e]

theorem tree {o x y : V} (hk : 18 ≤ deg A o) (ox : A o x = 1) (oy : A o y = 1)
    (hr : restricted A o x) (xy : A x y = 1) (cx : clearAt A o x) (cy : clearAt A o y) :
    26-deg A o ≤ side A o x + side A o y + 3 * (b A o x + b A o y) := by
  have cxp : 1 ≤ common A o x := by
    have a := card_redCommon h o x
    have p := card_pos.mpr (show (redCommon A o x).Nonempty from ⟨y,mem_redCommon.mpr ⟨oy,xy⟩⟩)
    omega
  have cyp : 1 ≤ common A o y := by
    have a := card_redCommon h o y
    have p := card_pos.mpr (show (redCommon A o y).Nonempty from ⟨x,mem_redCommon.mpr ⟨ox,rev h xy⟩⟩)
    omega
  have pt (w : V) (ow : A o w = 1) :
      ways A o x w + ways A o y w ≤ 1 + (if x=w then common A o x - 1 else 0) + (if y=w then common A o y - 1 else 0) := by
    have b := ways_ext h hk ox cx ow
    have c := ways_ext h hk oy cy ow
    have d : ways A o x w ≤ 0 ∨ ways A o y w ≤ 0 := by
      by_contra! e; exact cross h hk ox oy hr xy cx cy ow e.1 e.2
    split_ifs at * <;> omega
  have s := sum_le_sum (s:=redNeighbors A o) fun w hw => pt w (mem_redNeighbors.mp hw)
  rw [sum_add_distrib,ways_sum h,ways_sum h,sum_add_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul,card_redNeighbors h,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_redNeighbors.mpr ox),
    ite_eq_left (mem_redNeighbors.mpr oy)] at s
  unfold side b
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_redCommon h,card_redCommon h]
  linarith only [s]

end LeapsInBounds.Proofs.BookRamsey518
