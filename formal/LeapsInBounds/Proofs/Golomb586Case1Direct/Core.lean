/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.GolombWindowFive
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

abbrev Coord := Fin 29 → ℤ

structure Valid (x : Coord) : Prop where
  first : x 0 = 0
  last : x 28 = 585
  strict : ∀ i j : Fin 29, i < j → x i < x j
  unique : ∀ i j k l : Fin 29, i < j → k < l →
    x j - x i = x l - x k → i = k ∧ j = l

@[expose] def sumDist (x : Coord) (P : Finset (Fin 29 × Fin 29)) : ℤ :=
  ∑ p ∈ P, (x p.2 - x p.1)

theorem rank_sum_lower (x : Coord) (h : Valid x)
    (P : Finset (Fin 29 × Fin 29)) (hP : ∀ p ∈ P, p.1 < p.2) :
    (∑ k ∈ range P.card, (1 + (k : ℤ))) ≤ sumDist x P := by
  let d : Fin 29 × Fin 29 → ℤ := fun p => x p.2 - x p.1
  have hinj : Set.InjOn d P := by
    intro p hp q hq he
    obtain ⟨h1,h2⟩ := h.unique p.1 p.2 q.1 q.2 (hP p hp) (hP q hq) he
    exact Prod.ext h1 h2
  have hpos : ∀ y ∈ P.image d, (1 : ℤ) ≤ y := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have ht := h.strict p.1 p.2 (hP p hp)
    dsimp [d]
    omega
  have hb := Finset.sum_range_le_sum hpos
  rw [card_image_of_injOn hinj, sum_image hinj] at hb
  exact hb

theorem clash {x : Coord} (h : Valid x) {i j k l : Fin 29}
    {vi vj vk vl : ℤ} (hi : x i = vi) (hj : x j = vj)
    (hk : x k = vk) (hl : x l = vl) (hij : i < j) (hkl : k < l)
    (he : vj - vi = vl - vk) (hne : i ≠ k ∨ j ≠ l) : False := by
  have heq : x j - x i = x l - x k := by omega
  obtain ⟨h1,h2⟩ := h.unique i j k l hij hkl heq
  rcases hne with hn | hn
  · exact hn h1
  · exact hn h2

@[expose] def flip (i : Fin 29) : Fin 29 := ⟨28 - i.val, by omega⟩

theorem flip_injective : Function.Injective flip := by
  intro i j he
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val he
  change 28 - i.val = 28 - j.val at hv
  omega

theorem flip_lt (i j : Fin 29) (hij : i < j) : flip j < flip i := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  change 28 - j.val < 28 - i.val
  omega

@[expose] def mirror (x : Coord) : Coord := fun i => 585 - x (flip i)

theorem mirror_valid (x : Coord) (h : Valid x) : Valid (mirror x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 585 - x 28 = 0
    have hl := h.last
    omega
  · change 585 - x 0 = 585
    have hf := h.first
    omega
  · intro i j hij
    have ht := h.strict (flip j) (flip i) (flip_lt i j hij)
    change 585 - x (flip i) < 585 - x (flip j)
    omega
  · intro i j k l hij hkl he
    change (585 - x (flip j)) - (585 - x (flip i)) =
      (585 - x (flip l)) - (585 - x (flip k)) at he
    have hd : x (flip i) - x (flip j) = x (flip k) - x (flip l) := by omega
    obtain ⟨hjl,hik⟩ := h.unique (flip j) (flip i) (flip l) (flip k)
      (flip_lt i j hij) (flip_lt k l hkl) hd
    exact ⟨flip_injective hik, flip_injective hjl⟩

theorem valid_of_ruler {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (hlen : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585) :
    Valid (fun i => (s.orderEmbOfFin hs i : ℤ) - (s.orderEmbOfFin hs 0 : ℤ)) := by
  let a := s.orderEmbOfFin hs
  change Valid (fun i => (a i : ℤ) - (a 0 : ℤ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · have hle := a.monotone (by decide : (0 : Fin 29) ≤ 28)
    change a 28 - a 0 = 585 at hlen
    omega
  · intro i j hij
    have ht := a.strictMono hij
    change (a i : ℤ) - (a 0 : ℤ) < (a j : ℤ) - (a 0 : ℤ)
    omega
  · intro i j k l hij hkl he
    have ht1 := a.strictMono hij
    have ht2 := a.strictMono hkl
    change ((a j : ℤ) - (a 0 : ℤ)) - ((a i : ℤ) - (a 0 : ℤ)) =
      ((a l : ℤ) - (a 0 : ℤ)) - ((a k : ℤ) - (a 0 : ℤ)) at he
    have hnat : a j - a i = a l - a k := by omega
    obtain ⟨h1,h2⟩ := hg _ (s.orderEmbOfFin_mem hs i) _ (s.orderEmbOfFin_mem hs j)
      _ (s.orderEmbOfFin_mem hs k) _ (s.orderEmbOfFin_mem hs l) ht1 ht2 hnat
    exact ⟨a.injective h1, a.injective h2⟩

end LeapsInBounds.Proofs.Golomb586Case1Direct
