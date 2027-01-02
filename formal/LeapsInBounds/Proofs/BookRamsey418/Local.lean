module

public import LeapsInBounds.Proofs.BookRamsey418.Root
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Tree

@[expose] public section

/-!
# Labelled neighbourhoods and the two-page inequality
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}

abbrev I := Fin 16
abbrev Pattern := I → I → Bool
def ids : List I := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
theorem ids_all (i : I) : i ∈ ids := by fin_cases i <;> decide

def total {M : Type} [AddCommMonoid M] (f : I → M) := (ids.map f).sum

theorem total_eq {M : Type} [AddCommMonoid M] (f : I → M) :
    total f = ∑ i, f i := by
  have h : ids.Nodup := by decide
  have e : ids.toFinset = univ := by ext i; simp [ids_all]
  unfold total
  rw [← List.sum_toFinset _ h,e]

def q (G : Pattern) (i : I) : ℤ := total fun j => ((G i j).toNat : ℤ)
def apart (G : Pattern) (i j : I) : ℤ :=
  total fun v => ((G i v).toNat : ℤ) * (G j v).toNat
def short (G : Pattern) (i : I) : ℤ := 3 - q G i
def big (f : I → ℤ) := (ids.map f).foldr max 0
def need (G : Pattern) (i : I) : ℤ :=
  big fun j => if G i j then
    big fun k => if G i k && j != k then short G i + short G j + short G k else 0
  else 0
def price (G : Pattern) (i : I) : ℤ :=
  short G i * (short G i+4) + (10+2*short G i)*need G i

structure Label (A : V → V → ℤ) (o : V) (f : I → V) (G : Pattern) : Prop where
  one : Function.Injective f
  root : ∀ i, A o (f i) = 1
  edge : ∀ i j, A (f i) (f j) = ((G i j).toNat : ℤ)

theorem big_le {f : I → ℤ} {z : ℤ} (nz : 0 ≤ z) (a : ∀ j, f j ≤ z) : big f ≤ z := by
  unfold big
  generalize ids = l
  induction l with
  | nil => exact nz
  | cons x xs ih => exact max_le (a x) ih

theorem big_ge (f : I → ℤ) (j : I) : f j ≤ big f := by
  unfold big
  have m := ids_all j
  generalize ids = l at *
  induction l with
  | nil => simp at m
  | cons x xs ih =>
    rcases List.mem_cons.mp m with e|e
    · subst x; exact le_max_left _ _
    · exact le_max_of_le_right (ih e)

variable {o : V} {f : I → V} {G : Pattern}
    (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o) (L : Label A o f G)

include h hk L

theorem image_label : univ.image f = redNeighbors A o := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases mem_image.mp hx with ⟨i,_,rfl⟩
    exact mem_redNeighbors.mpr (L.root i)
  · rw [card_image_of_injective _ L.one,card_univ,Fintype.card_fin]
    have t := card_redNeighbors h o; omega

theorem label_sum (g : V → ℤ) : (∑ x ∈ redNeighbors A o, g x) = ∑ i, g (f i) := by
  rw [← image_label h hk L, sum_image L.one.injOn]

theorem at_label (g : V → ℤ) : (∑ x, A o x * g x) = ∑ i, g (f i) := by
  rw [← label_sum h hk L,redNeighbors,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rcases h.binary o x with p|p <;> simp [p]

theorem q_eq (i : I) : common A o (f i) = q G i := by
  rw [BookRamseyRow4.common_eq_cX h,BookRamseyRow4.cX,at_label h hk L (A (f i)),q,total_eq]
  exact sum_congr rfl fun j _ => L.edge i j

theorem q_bound (i : I) : 0 ≤ q G i ∧ q G i ≤ 3 := by
  rw [← q_eq h hk L]
  exact ⟨by rw [← card_redCommon h]; omega,h.red_cap _ _ (L.root i)⟩

theorem short_range (i : I) : 0 ≤ short G i ∧ short G i ≤ 3 := by
  have := q_bound h hk L i
  unfold short; omega

include cl

theorem need_le (i : I) : need G i ≤ gap A (f i) := by
  have nn := (small_gap h (f i)).1
  refine big_le nn fun j => ?_
  split_ifs with hj
  · refine big_le nn fun k => ?_
    split_ifs with hp
    · simp only [Bool.and_eq_true,bne_iff_ne] at hp
      have ij : A (f i) (f j) = 1 := by rw [L.edge,hj]; rfl
      have ik : A (f i) (f k) = 1 := by rw [L.edge,hp.1]; rfl
      have jk := cl _ (L.root i) _ (mem_redCommon.mpr ⟨L.root j,ij⟩) _
        (mem_redCommon.mpr ⟨L.root k,ik⟩)
      obtain ⟨_,_,r,s,t,u,v,w,x,e⟩ := BookRamseyRow4.two_page_slack (n:=18) h
        (L.root i) (L.root j) (L.root k) ij ik jk (L.one.ne hp.2)
      unfold short gap
      rw [← q_eq h hk L,← q_eq h hk L,← q_eq h hk L,
        BookRamseyRow4.common_eq_cX h, BookRamseyRow4.common_eq_cX h,
        BookRamseyRow4.common_eq_cX h]
      omega
    · exact nn
  · exact nn

theorem budget : (∑ i, price G i) ≤ 112 := by
  have t := BookRamseyRow4.cost_row 18 h o 7 (by omega)
  rw [hk,at_label h hk L] at t
  change _ ≤ 112 at t
  refine le_trans (sum_le_sum ?_) t
  intro i _
  rw [q_eq h hk L]
  have p := mul_le_mul_of_nonneg_left (need_le h hk cl L i)
    (show 0 ≤ 10+2*short G i by have := short_range h hk L i; omega)
  unfold price short BookRamseyRow4.costC
  unfold gap short at p
  push_cast
  linarith only [p]

end LeapsInBounds.Proofs.BookRamsey418
