module
public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

/-!
A minimum symbol class in one coordinate is a transversal of the
minimum classes in every other coordinate if all such classes meet.
Counting other rows through a fixed row then limits the length.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.PairColumns
open Finset
set_option maxHeartbeats 1500000
variable {n M p : ℕ}

def cell (w : Fin M → Fin n → Fin 4) (i : Fin n) (s : Fin 4) :=
  univ.filter fun x => w x i = s

def small (w : Fin M → Fin n → Fin 4) (p : ℕ) (i : Fin n) :=
  univ.filter fun s => (cell w i s).card = p

theorem enough (w : Fin M → Fin n → Fin 4) (hm : M + p ≤ 4 * (p + 1))
    (h : ∀ i a, p ≤ (cell w i a).card) (i : Fin n) :
    p ≤ (small w p i).card := by
  have hs : ∑ a, (cell w i a).card = M := by
    unfold cell
    rw [sum_card_fiberwise_eq_card_filter (univ : Finset (Fin M)) univ (fun x => w x i)]
    simp
  have hu : 4 * (p + 1) ≤ M + (small w p i).card := by
    calc
      _ = ∑ _a : Fin 4, (p + 1) := by simp
      _ ≤ ∑ a : Fin 4, ((cell w i a).card + if (cell w i a).card = p then 1 else 0) := by
        refine sum_le_sum fun a _ => ?_
        have := h i a
        split <;> omega
      _ = _ := by rw [sum_add_distrib, hs, sum_boole]; rfl
  omega

theorem limited (w : Fin M → Fin n → Fin 4) (i₀ : Fin n) (hp : 2 ≤ p)
    (hm : M + p ≤ 4 * (p + 1)) (h : ∀ i a, p ≤ (cell w i a).card)
    (cross : ∀ i j, i ≠ j → ∀ a ∈ small w p i, ∀ b ∈ small w p j,
        ∃ r, w r i = a ∧ w r j = b) :
    n * (p - 1) ≤ 4 * p := by
  have many := enough w hm h
  have onto : ∀ i j, i ≠ j → ∀ a ∈ small w p i,
      small w p j = (cell w i a).image (fun r => w r j) := by
    intro i j hij a ha
    have H := (mem_filter.mp ha).2
    refine eq_of_subset_of_card_le ?_ (card_image_le.trans (H.le.trans (many j)))
    intro b hb
    obtain ⟨r, hi, hj⟩ := cross i j hij a ha b hb
    exact mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hi⟩, hj⟩
  have inheritSmall : ∀ i (r : Fin M), w r i ∈ small w p i →
      ∀ j, w r j ∈ small w p j := by
    intro i r hri j
    by_cases hij : i = j
    · exact hij ▸ hri
    rw [onto i j hij _ hri]
    exact mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < p) (many i₀))
  have hca := (mem_filter.mp ha).2
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (cell w i₀ a).card by omega)
  have hrs : ∀ i, w r i ∈ small w p i :=
    inheritSmall i₀ r (by rw [(mem_filter.mp hr).2]; exact ha)
  let S : Fin n → Finset (Fin M) := fun i => (cell w i (w r i)).erase r
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hne,hzi⟩ := mem_erase.mp hz
    have hzj := (mem_erase.mp hz').2
    have inj : Set.InjOn (fun u : Fin M => w u j) ↑(cell w i (w r i)) := by
      apply card_image_iff.mp
      rw [← onto i j hij _ (hrs i)]
      exact le_antisymm (by rw [onto i j hij _ (hrs i)]; exact card_image_le)
        (by rw [(mem_filter.mp (hrs i)).2]; exact many j)
    exact hne (inj hzi (mem_filter.mpr ⟨mem_univ _, rfl⟩) (mem_filter.mp hzj).2)
  have hcard : ∀ i, (S i).card = p - 1 := fun i => by
    change ((cell w i (w r i)).erase r).card = _
    have hrmem : r ∈ cell w i (w r i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [card_erase_of_mem hrmem, (mem_filter.mp (hrs i)).2]
  have sub : univ.biUnion S ⊆ univ.filter (fun z => w z i₀ ∈ small w p i₀) := by
    intro z hz
    obtain ⟨i, -, hzi⟩ := mem_biUnion.mp hz
    refine mem_filter.mpr ⟨mem_univ _, inheritSmall i z ?_ i₀⟩
    rw [(mem_filter.mp (mem_erase.mp hzi).2).2]
    exact hrs i
  calc
    _ = (univ.biUnion S).card := by rw [card_biUnion dis]; simp only [hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := card_le_card sub
    _ = ∑ a ∈ small w p i₀, (cell w i₀ a).card :=
      (sum_card_fiberwise_eq_card_filter univ (small w p i₀) (fun z => w z i₀)).symm
    _ = (small w p i₀).card * p := by
      calc
        _ = ∑ _a ∈ small w p i₀, p := sum_congr rfl fun _ ha => (mem_filter.mp ha).2
        _ = _ := by simp
    _ ≤ 4 * p := Nat.mul_le_mul_right p (by simpa using card_le_univ (small w p i₀))

end LeapsInBounds.Proofs.PairColumns
