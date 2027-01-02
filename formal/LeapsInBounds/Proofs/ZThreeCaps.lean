import LeapsInBounds.Proofs.ZThreeTen

/- Adapted from the MIT-licensed Leaps in Bounds projection proofs
by Aze-Sh, including the eleven-point encoding and witness tables.
The new packing bound covers 24 and 25 blocks. -/
namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

def cap (n k : ℕ) : ℕ :=
  if k ≤ 9 then (k.choose 3+8*(n-1))/3
  else if k=10 then (if n=25 then 97 else 100)
  else if k=11 then (if n=25 then 103 else 106)
  else if k=12 then (if n=25 then 110 else 113)
  else (if n=25 then 119 else 122) + (k-13)*9

theorem to12 (start : Strong [])
    (n : ℕ) (hn : n=25 ∨ n=26)
    (p : Pack X I B) (c : I.card=n-1) (l : 10 ≤ X.card) (r : X.card ≤ 12) :
    weight I B ≤ cap n X.card := by
  by_cases b : ∃ j ∈ I, 6 ≤ (B j).card
  · obtain ⟨j,mj,cj⟩ := b
    have u := wideSmall p mj (by omega)
    have v := (card_le_card (p.sub j mj)).trans r
    have t := card_le_card (p.sub j mj)
    generalize X.card = k at u l r t ⊢
    generalize (B j).card = m at u cj v t
    rw [c] at u
    rcases hn with rfl|rfl <;> interval_cases k <;> interval_cases m <;>
      norm_num [cap,Nat.choose] at u ⊢ <;> omega
  push Not at b
  have ss (i) (mi : i ∈ I) : (B i).card ≤ 5 := Nat.le_of_lt_succ (b i mi)
  have dd : X.card=10 ∨ X.card=11 ∨ X.card=12 := by omega
  rcases dd with e|e|e
  · rw [e]
    have k := tenStrong p e (by omega) (by omega) ss
    rcases hn with rfl|rfl <;> norm_num [cap] at c ⊢ <;> omega
  · have k := elNarrow start p e (by omega) ss
    rw [e]
    rcases hn with rfl|rfl <;> norm_num [cap] at c ⊢ <;> omega
  · have k := (small5 p e.le ss).1
    rw [e]
    rcases hn with rfl|rfl <;> norm_num [cap] at c ⊢ <;> omega

theorem bound (start : Strong [])
    (n : ℕ) (hn : n=25 ∨ n=26)
    (h : Pack X I B) (c : I.card=n-1) : weight I B ≤ cap n X.card := by
  by_cases sm : X.card ≤ 9
  · have z := smallK h sm
    rw [cap,ite_eq_left sm]
    omega
  by_cases big : 13 ≤ X.card
  · have u := grow h big (u:=cap n 13) (by
      intro Y D p e
      obtain ⟨x,mx,lo⟩ := exists_min_image Y (load I D) (card_pos.mp (by omega))
      have lower := sum_le_sum lo
      rw [sum_const,smul_eq_mul,loadTotal p.sub,e] at lower
      have sz : (Y.erase x).card=12 := by rw [card_erase_of_mem mx,e]
      have bd := to12 start n hn (packDelete p x) c (by omega) sz.le
      rw [sz] at bd
      have w := weightErase x I D
      rcases hn with rfl|rfl <;> norm_num [cap] at bd ⊢ <;> omega)
    rcases hn with rfl|rfl <;>
      simp [cap,sm,show X.card≠10 by omega,show X.card≠11 by omega,show X.card≠12 by omega] at u ⊢
    all_goals omega
  exact to12 start n hn h c (by omega) (by omega)

theorem reg25 (start : Strong []) :
    Bound 25 14 147 1 := by
  intro X I B h c
  have e := bound start 25 (by decide) h c
  have l : X.card ≤ 25 := (card_le_univ X).trans (by simp)
  generalize X.card=k at e l ⊢
  interval_cases k <;> norm_num [cap,Nat.choose] at e ⊢ <;> omega

theorem reg26 (start : Strong []) :
    Bound 26 14 150 1 := by
  intro X I B h c
  have e := bound start 26 (by decide) h c
  have l : X.card ≤ 26 := (card_le_univ X).trans (by simp)
  generalize X.card=k at e l ⊢
  interval_cases k <;> norm_num [cap,Nat.choose] at e ⊢ <;> omega

end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
