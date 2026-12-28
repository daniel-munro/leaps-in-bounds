module
public import LeapsInBounds.Proofs.C1584.Eliminate

/-! Put the private rows in lexicographic order with 1 before 0.
This gives an actual labelling satisfying the tie filter at every step. -/
@[expose] public section
namespace C1584.Scan
open Finset Packed Matrix
set_option maxHeartbeats 1500000

def key (L : List Label) (b : Block) := L.map fun i => if i ∈ b then (0:ℕ) else 1

theorem keyInj (L : List Label) : Function.Injective (key (L ++ (univ : Block).toList)) := by
  intro b c eq
  ext i
  have h := List.map_inj_left.mp eq i (by simp)
  split_ifs at h <;> simp_all

theorem sortRows {U : Design} (hu : U.card = 8) (L : List Label) :
    ∃ s : J → Block, Function.Injective s ∧ univ.image s = U ∧
      Monotone (fun i => key (L ++ (univ : Block).toList) (s i)) := by
  let g := key (L ++ (univ : Block).toList)
  have inj : Function.Injective g := keyInj L
  let R := U.image g
  have cr : R.card = 8 := (card_image_of_injective _ inj).trans hu
  let e := R.orderEmbOfFin cr
  let s := fun i => Function.invFun g (e i)
  have left := Function.leftInverse_invFun inj
  have eq (i : J) : g (s i) = e i := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (orderEmbOfFin_mem R cr i)
    change g (Function.invFun g (e i)) = e i
    change g b = e i at hb
    rw [← hb,left]
  refine ⟨s,fun i j eq' => e.injective (by rw [← eq,← eq,eq']),?_,?_⟩
  · ext b
    constructor
    · intro hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      have a : g (s i) ∈ R := by rw [eq]; exact orderEmbOfFin_mem R cr i
      obtain ⟨c,hc,he⟩ := mem_image.mp a
      exact inj he ▸ hc
    · intro hb
      have a : g b ∈ R := mem_image_of_mem g hb
      rw [← map_orderEmbOfFin_univ R cr] at a
      obtain ⟨i,hi,he⟩ := mem_map.mp a
      exact mem_image.mpr ⟨i,hi,inj ((eq i).trans he)⟩
  · intro i j ij
    change g (s i) ≤ g (s j)
    rw [eq,eq]
    exact e.monotone ij

def rowOK (s : J → Block) (L tail : List Label) (u : List Item) :=
  ∀ n : ℕ, ∀ h : n < 7, (∀ j ∈ u, same j.2 n = true) →
    key (L ++ tail) (s ⟨n,by omega⟩) ≤ key (L ++ tail) (s ⟨n+1,by omega⟩)

theorem sortedCols (s : J → Block) (t : Label → Tag) (L tail : List Label)
    (u : List Item) (h : rowOK s L tail u) :
    ordered u (L.map fun i => (t i,privateCode s i)) := by
  induction L generalizing u with
  | nil => exact trivial
  | cons i L ih =>
    have keyLe (n : ℕ) (hn : n < 7) (he : ∀ j ∈ u, same j.2 n = true) :
        (if i ∈ s ⟨n,by omega⟩ then (0:ℕ) else 1) :: key (L ++ tail) (s ⟨n,by omega⟩) ≤
        (if i ∈ s ⟨n+1,by omega⟩ then 0 else 1) :: key (L ++ tail) (s ⟨n+1,by omega⟩) :=
      h n hn he
    rw [List.map_cons,ordered]
    constructor
    · intro n hn he yes
      have bd := List.mem_range.mp hn
      have a := (privateBit s i ⟨n+1,by omega⟩).mp yes
      apply (privateBit s i ⟨n,by omega⟩).mpr
      by_contra no
      have bad := keyLe n bd he
      rw [ite_eq_right no,ite_eq_left a] at bad
      exact (not_lt.mpr bad) (List.cons_lt_cons_of_lt (by decide : (0:ℕ) < 1))
    · apply ih
      intro n hn he
      have eq : (privateCode s i).testBit n = (privateCode s i).testBit (n+1) :=
        eq_of_beq (he _ (List.mem_cons_self ..))
      have sameRow : i ∈ s ⟨n,by omega⟩ ↔ i ∈ s ⟨n+1,by omega⟩ := by
        rw [← privateBit,← privateBit]
        exact iff_of_eq (congrArg (· = true) eq)
      have e := keyLe n hn (fun j hj => he _ (List.mem_cons_of_mem _ hj))
      simp only [sameRow] at e
      by_contra! lt
      exact (not_lt.mpr e) (List.Lex.cons lt)

theorem canonical {U : Design} (hu : U.card = 8) (L : List Label) (t : Label → Tag) :
    ∃ s : J → Block, Function.Injective s ∧ univ.image s = U ∧
      ordered [] (L.map fun i => (t i,privateCode s i)) := by
  obtain ⟨s,inj,im,h⟩ := sortRows hu L
  exact ⟨s,inj,im,sortedCols s t L (univ : Block).toList []
    (fun n hn _ => h (show (⟨n,by omega⟩ : J) ≤ ⟨n+1,by omega⟩ from Nat.le_succ n))⟩

end C1584.Scan
