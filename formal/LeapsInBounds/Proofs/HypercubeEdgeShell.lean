module

public import LeapsInBounds.Proofs.HypercubeShell
public import LeapsInBounds.Proofs.HypercubeF1Cuts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Edges between complement shells

For a coil or snake `S ⊆ Q_n` with complement `Y`, write `s(x)` for the number of
`S`-neighbours of `x`. For an edge `x — flip x i` inside `Y` let
`φ(x, i) = #{j ≠ i : flip x j ∈ Y ∧ flip (flip x i) j ∈ Y}` (the `Y`-squares on the edge).

This file proves, for any `CubeSubgraph` (snakes keep the `ε₁` term):
- `phi_symm`, `phi_add_sDeg_le`, `phi_add_sDeg_flip_le`, `le_phi_add`: pointwise bounds on `φ`;
- `local_identity`: for `x ∈ Y`, with `k = |N(x) ∩ Y|`,
  `2r(x) + ∑_{i : flip x i ∈ Y} (s(flip x i) + φ(x, i)) + ε₁(x) + k = 2 s(x) + k²`
  (count the walks `x → flip x i → flip (flip x i) j` by where they land);
- `sum_edge_antisymm`: an antisymmetric function of the two shell degrees (and `φ`)
  sums to zero over the ordered `Y–Y` edges;
- public versions of the facts about `Y_{n-1}` and `Y_{n-2}` that `HypercubeF1Cuts` keeps
  private: `yn1_edge_balance`, `yn1_nbr_ne_full` (an edge between two vertices of
  `Y_{n-1}` traps `S`), `yn2_twoR_ge_two`, `yn2_corner_of_twoR_two`, plus `yn2_nbrs` and
  `phi_eq_of_yn2`.

The private lemmas `deg_S_flip_eq`, `yn1_balance`, `yn1_full_trap`, `yn2_exists_pair`,
`yn2_twoR_pos`, `Yn2R1Data` and `yn2_r1_data` below are copied unchanged from
`HypercubeF1Cuts` (by pinetail-a, formalizing Hashimoto 2026 and Byrnes, Harley and
Spinu 2026), because private declarations cannot be imported.
-/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset
open scoped Classical

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-! ### Copied from `HypercubeF1Cuts` (pinetail-a) -/

private lemma deg_S_flip_eq {v : Fin n → Bool} (hv : v ∈ G.S) :
    (Finset.univ.filter fun j : Fin n => flip v j ∈ G.S).card =
      if v ∈ G.E0 then 1 else 2 :=
  G.sDeg_of_mem_S hv

/-! ### `Y_{n-1}` balance identity and `3(n - 1)` closed-component obstruction -/

/-- Exact balance at `x ∈ Y_{n-1}` with unique `Y`-neighbor `w = flip x p`:
`2(n - 1) - ε_1(x) = twoR(x) + s*(w)` where `s*(w) = |{i ≠ p : flip x i ∈ S ∧ flip w i ∈ S}|`. -/
private lemma yn1_balance {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y) :
    2 * (n - 1) - G.eps1 x =
      G.twoR x + (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card := by
  have hxY : x ∈ G.Y := (Finset.mem_filter.mp hx).1
  have hxS : x ∉ G.S := G.mem_Y.mp hxY
  have hxs : G.sDeg x = n - 1 := (Finset.mem_filter.mp hx).2
  have hallS : ∀ i : Fin n, i ≠ p → flip x i ∈ G.S := by
    intro i hip
    by_contra hnot
    have hiY : flip x i ∈ G.Y := G.mem_Y.mpr hnot
    have hsub : ({p, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => flip x j ∈ G.Y) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hip.symm] at hc
    have hsy := G.sDeg_add_yDeg x
    change 2 ≤ G.yDeg x at hc
    omega
  let I := Finset.univ.erase p
  have hIcard : I.card = n - 1 := by simp [I]
  -- Sum sDeg(flip x i) over i ∈ I
  have hsum1 : ∑ i ∈ I, G.sDeg (flip x i) = 2 * (n - 1) - G.eps1 x := by
    have hterm : ∀ i ∈ I, G.sDeg (flip x i) + (if flip x i ∈ G.E0 then 1 else 0) = 2 := by
      intro i hi
      have hiS : flip x i ∈ G.S := hallS i (Finset.mem_erase.mp hi).1
      rw [G.sDeg_of_mem_S hiS]
      split <;> omega
    have hadd : ∑ i ∈ I, G.sDeg (flip x i) + ∑ i ∈ I, (if flip x i ∈ G.E0 then 1 else 0) = 2 * (n - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hIcard, Nat.mul_comm]
    have heps : ∑ i ∈ I, (if flip x i ∈ G.E0 then 1 else 0) = G.eps1 x := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · exact fun h => h.2
      · intro hE
        refine ⟨?_, hE⟩
        intro heq; subst heq
        exact (G.mem_Y.mp hp) (G.E0_sub hE)
    omega
  -- Split sDeg(flip x i) into j ∈ I \ {i} (gives twoR) and j = p (gives sStar)
  have hsum2 : ∑ i ∈ I, G.sDeg (flip x i) =
      G.twoR x + (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card := by
    have hsplit : ∀ i ∈ I, G.sDeg (flip x i) =
        (I.filter fun j => j ≠ i ∧ flip (flip x i) j ∈ G.S).card +
        (if flip (flip x p) i ∈ G.S then 1 else 0) := by
      intro i hi
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      unfold sDeg
      let A := Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S
      let A1 := I.filter fun j => j ≠ i ∧ flip (flip x i) j ∈ G.S
      by_cases hpi : flip (flip x p) i ∈ G.S
      · simp only [hpi, ↓reduceIte]
        have hpA : p ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [flip_comm]; exact hpi
        have hEq : A.erase p = A1 := by
          ext j
          simp only [A, A1, I, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hjp, hjS⟩
            refine ⟨hjp, ?_, hjS⟩
            intro hji; subst hji; rw [flip_self] at hjS; exact hxS hjS
          · rintro ⟨hjp, _, hjS⟩; exact ⟨hjp, hjS⟩
        change A.card = A1.card + 1; rw [← hEq]; exact (Finset.card_erase_add_one hpA).symm
      · simp only [hpi, ↓reduceIte, add_zero]
        congr 1
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · intro hjS
          have hjp : j ≠ p := by
            intro h; subst h; rw [flip_comm] at hjS; exact hpi hjS
          have hji : j ≠ i := by
            intro h; subst h; rw [flip_self] at hjS; exact hxS hjS
          exact ⟨hjp, hji, hjS⟩
        · rintro ⟨_, _, hjS⟩; exact hjS
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · unfold twoR
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun a _ => (a.1, a.2))
      · intro a ha
        simp only [I, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at ha ⊢
        exact ⟨ha.2.2.1.symm, hallS a.1 ha.1, hallS a.2 ha.2.1, ha.2.2.2⟩
      · intro a₁ _ a₂ _ heq
        cases a₁; cases a₂; simp_all
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hb1 : b.1 ≠ p := fun h => by subst h; exact (G.mem_Y.mp hp) hb.2.1
        have hb2 : b.2 ≠ p := fun h => by subst h; exact (G.mem_Y.mp hp) hb.2.2.1
        refine ⟨⟨b.1, b.2⟩, ?_, rfl⟩
        simp only [I, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
        exact ⟨hb1, hb2, hb.1.symm, hb.2.2.2⟩
    · rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  omega

/-- Closed-component obstruction for `Y_{n-1}`: if `x ∈ Y_{n-1}` with `ε_1(x) = 0`,
`w = flip x p ∈ Y` with `ε_1(w) = 0`, and `flip w i ∈ S` for all `i ≠ p`, then `|S| ≤ 3(n - 1)`. -/
private lemma yn1_full_trap {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y)
    (hepsX : G.eps1 x = 0) (hepsW : G.eps1 (flip x p) = 0)
    (hallW : ∀ i : Fin n, i ≠ p → flip (flip x p) i ∈ G.S) :
    G.S.card ≤ 3 * (n - 1) := by
  let w := flip x p
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  have hwS : w ∉ G.S := G.mem_Y.mp hp
  have hxs : G.sDeg x = n - 1 := (Finset.mem_filter.mp hx).2
  have hallX : ∀ i : Fin n, i ≠ p → flip x i ∈ G.S := by
    intro i hip
    by_contra hnot
    have hiY : flip x i ∈ G.Y := G.mem_Y.mpr hnot
    have hsub : ({p, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => flip x j ∈ G.Y) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hip.symm] at hc
    have hsy := G.sDeg_add_yDeg x
    change 2 ≤ G.yDeg x at hc
    omega
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  have hnoE0W : ∀ i : Fin n, flip w i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    change G.eps1 w = 0 at hepsW; omega
  let I := Finset.univ.erase p
  have hIcard : I.card = n - 1 := by simp [I]
  let W1 := I.image (flip x)
  let W2 := I.image (flip w)
  let W3 := (Finset.univ.filter fun q : Fin n × Fin n =>
    q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≠ q.2 ∧ flip (flip x q.1) q.2 ∈ G.S).image (fun q => flip (flip x q.1) q.2)
  let W4 := (Finset.univ.filter fun q : Fin n × Fin n =>
    q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≠ q.2 ∧ flip (flip w q.1) q.2 ∈ G.S).image (fun q => flip (flip w q.1) q.2)
  let T := (W1 ∪ W2) ∪ (W3 ∪ W4)
  have hW1_sub : W1 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hallX i (Finset.mem_erase.mp hi).1
  have hW2_sub : W2 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hallW i (Finset.mem_erase.mp hi).1
  have hW3_sub : W3 ⊆ G.S := by
    intro v hv; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hq).2.2.2.2
  have hW4_sub : W4 ⊆ G.S := by
    intro v hv; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hq).2.2.2.2
  have hTS : T ⊆ G.S := Finset.union_subset (Finset.union_subset hW1_sub hW2_sub) (Finset.union_subset hW3_sub hW4_sub)
  by_cases hn1 : n ≤ 1
  · have hwx : w ≠ x := flip_ne_self x p
    have h2 : ({x, w} : Finset _) ⊆ G.Y := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [exact (Finset.mem_filter.mp hx).1; exact hp]
    have hY2 : 2 ≤ G.Y.card := by
      have hc := Finset.card_le_card h2; rwa [Finset.card_pair hwx.symm] at hc
    have hss := G.shell_sum
    rw [G.sum_ym_eq_card_Y] at hss
    have hpow : 2 ^ n ≤ 2 := by
      match n, hn1 with
      | 0, _ => decide
      | 1, _ => decide
    omega
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hIne
  have hTne : T.Nonempty :=
    ⟨flip x i0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi0))⟩
  have hTclosed : ∀ v ∈ T, ∀ z ∈ G.S, Adj v z → z ∈ T := by
    intro v hv z hz hadj
    rcases Finset.mem_union.mp hv with hv12 | hv34
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
        by_cases hji : j = i
        · subst hji; rw [flip_self] at hz; exact absurd hz hxS
        · by_cases hjp : j = p
          · subst hjp; rw [flip_comm]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
          · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv2
        obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
        by_cases hji : j = i
        · subst hji; rw [flip_self] at hz; exact absurd hz hwS
        · by_cases hjp : j = p
          · rw [hjp, flip_comm, show flip w p = x from flip_self x p]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
          · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
    · rcases Finset.mem_union.mp hv34 with hv3 | hv4
      · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hv3
        have hq' := (Finset.mem_filter.mp hq).2
        have ha : flip x a ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'.1))
        have hb : flip x b ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'.2.1))
        exact G.all_nbrs_in_of_two_nbrs hTS hq'.2.2.2 ha hb (fun h => hq'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ b)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)) z hz hadj
      · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hv4
        have hq' := (Finset.mem_filter.mp hq).2
        have ha : flip w a ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq'.1))
        have hb : flip w b ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq'.2.1))
        exact G.all_nbrs_in_of_two_nbrs hTS hq'.2.2.2 ha hb (fun h => hq'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ b)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)) z hz hadj
  have hTeq : T = G.S := G.connected T hTS hTne hTclosed
  have hW1_card : W1.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2_card : W2.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  -- Each v ∈ W1 already has neighbor flip w i ∈ W2 (disjoint from W3!), so at most 1 neighbor in W3.
  -- Since each z ∈ W3 has 2 neighbors in W1, 2 * |W3| ≤ |W1|.
  have h2W3 : 2 * W3.card ≤ W1.card := by
    have h1 : 2 * W3.card ≤ ∑ z ∈ W3, (W1.filter (Adj z)).card := by
      calc 2 * W3.card = ∑ _z ∈ W3, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3, (W1.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hz
          have hq' := (Finset.mem_filter.mp hq).2
          have hsub : ({flip x a, flip x b} : Finset _) ⊆ W1.filter (Adj (flip (flip x a) b)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.1, adj_symm.mpr (adj_flip _ b)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hq'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3, (W1.filter (Adj z)).card = ∑ v ∈ W1, (W3.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W1, (W3.filter (Adj v)).card ≤ ∑ _v ∈ W1, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      -- flip w i ∈ S is adjacent to flip x i, and flip w i ∉ W3!
      have hwi_in : flip w i ∈ G.S.filter (Adj (flip x i)) :=
        Finset.mem_filter.mpr ⟨hallW i hip, by rw [show flip w i = flip (flip x i) p from flip_comm x p i]; exact adj_flip _ p⟩
      have hwi_not : flip w i ∉ W3 := by
        intro hmem
        obtain ⟨⟨a, b⟩, hq, heq⟩ := Finset.mem_image.mp hmem
        have hq' := (Finset.mem_filter.mp hq).2
        have hap : a ≠ p := (Finset.mem_erase.mp hq'.1).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hq'.2.1).1
        have := flip_eq_flip_iff hq'.2.2.1 hip.symm heq
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hap rfl; exact hbp rfl]
      have hsub : W3.filter (Adj (flip x i)) ⊆ (G.S.filter (Adj (flip x i))).erase (flip w i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hwi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip x i) (hallX i hip)
      have hne0 := hnoE0X i
      simp only [hne0, ↓reduceIte] at hdeg
      have her := Finset.card_erase_add_one hwi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- Symmetrically 2 * |W4| ≤ |W2|
  have h2W4 : 2 * W4.card ≤ W2.card := by
    have h1 : 2 * W4.card ≤ ∑ z ∈ W4, (W2.filter (Adj z)).card := by
      calc 2 * W4.card = ∑ _z ∈ W4, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W4, (W2.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hz
          have hq' := (Finset.mem_filter.mp hq).2
          have hsub : ({flip w a, flip w b} : Finset _) ⊆ W2.filter (Adj (flip (flip w a) b)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.1, adj_symm.mpr (adj_flip _ b)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hq'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W4, (W2.filter (Adj z)).card = ∑ v ∈ W2, (W4.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2, (W4.filter (Adj v)).card ≤ ∑ _v ∈ W2, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip w i)) :=
        Finset.mem_filter.mpr ⟨hallX i hip, by
          have : flip x i = flip (flip w i) p := by rw [flip_comm x p i, flip_self]
          rw [this]; exact adj_flip _ p⟩
      have hxi_not : flip x i ∉ W4 := by
        intro hmem
        obtain ⟨⟨a, b⟩, hq, heq⟩ := Finset.mem_image.mp hmem
        have hq' := (Finset.mem_filter.mp hq).2
        have hap : a ≠ p := (Finset.mem_erase.mp hq'.1).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hq'.2.1).1
        have heq' : flip (flip w a) b = flip (flip w p) i := by
          rw [show flip w p = x from flip_self x p]; exact heq
        have := flip_eq_flip_iff hq'.2.2.1 hip.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hap rfl; exact hbp rfl]
      have hsub : W4.filter (Adj (flip w i)) ⊆ (G.S.filter (Adj (flip w i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW4_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip w i) (hallW i hip)
      have hne0 := hnoE0W i
      simp only [hne0, ↓reduceIte] at hdeg
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  have hScard : G.S.card ≤ W1.card + W2.card + W3.card + W4.card := by
    rw [← hTeq]
    have h1 := Finset.card_union_le (W1 ∪ W2) (W3 ∪ W4)
    have h2 := Finset.card_union_le W1 W2
    have h3 := Finset.card_union_le W3 W4
    change T.card ≤ _ at h1
    omega
  omega

private lemma yn2_exists_pair (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) :
    ∃ p q : Fin n, p ≠ q ∧ flip x p ∈ G.Y ∧ flip x q ∈ G.Y ∧
      ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S := by
  have hxs : G.sDeg x = n - 2 := (Finset.mem_filter.mp hx).2
  have hsy := G.sDeg_add_yDeg x
  have hy2 : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y).card = 2 := by
    change G.yDeg x = 2; omega
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hy2
  refine ⟨p, q, hpq, ?_, ?_, ?_⟩
  · have : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · have : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · intro k hkp hkq
    by_contra hnot
    have : k ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_Y.mpr hnot⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> [exact hkp rfl; exact hkq rfl]

/-- Any `x ∈ Y_{n-2}` with `ε_1(x) = 0` and `twoR x = 0` traps `S` inside a closed component
of size at most `4(n - 2)`. Hence `4(n - 2) < |S|` implies `twoR x ≥ 2`. -/
private lemma yn2_twoR_pos (hn : 5 ≤ n) (hbig : 4 * (n - 2) < G.S.card)
    {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) :
    2 ≤ G.twoR x := by
  have heven := G.even_twoR x
  by_contra hlt
  have h0 : G.twoR x = 0 := by omega
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  obtain ⟨p, q, hpq, hpY, hqY, hallS⟩ := G.yn2_exists_pair (by omega) hx
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  let a := flip x p
  let b := flip x q
  have haS : a ∉ G.S := G.mem_Y.mp hpY
  have hbS : b ∉ G.S := G.mem_Y.mp hqY
  let I := (Finset.univ.erase p).erase q
  have hIcard : I.card = n - 2 := by
    have hqIn : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hqIn]; simp [Nat.sub_sub]
  have hnoII : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → flip (flip x i) j ∉ G.S := by
    intro i hi j hj hij hS
    have hi' := Finset.mem_erase.mp hi
    have hj' := Finset.mem_erase.mp hj
    have hpos : 0 < G.twoR x := Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij, hallS i (Finset.mem_erase.mp hi'.2).1 hi'.1,
       hallS j (Finset.mem_erase.mp hj'.2).1 hj'.1, hS⟩⟩
    omega
  -- For every i ∈ I, flip x i has deg 2 and no neighbor in I and x ∉ S, so BOTH flip a i and flip b i are in S!
  have hallAB : ∀ i ∈ I, flip a i ∈ G.S ∧ flip b i ∈ G.S := by
    intro i hi
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hiS : flip x i ∈ G.S := hallS i hip hiq
    have hsub : (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S) ⊆ {p, q} := by
      intro j hj
      have hjS : flip (flip x i) j ∈ G.S := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      by_cases hji : j = i
      · subst hji; rw [flip_self] at hjS; exact hxS hjS
      · exact hnoII i hi j (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩⟩) (fun h => hji h.symm) hjS
    have hdeg := G.sDeg_of_mem_S hiS
    simp only [hnoE0X i, ↓reduceIte] at hdeg
    have heq : (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S) = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact le_of_eq hdeg.symm)
    have hpMem : p ∈ Finset.univ.filter (fun j : Fin n => flip (flip x i) j ∈ G.S) := by rw [heq]; simp
    have hqMem : q ∈ Finset.univ.filter (fun j : Fin n => flip (flip x i) j ∈ G.S) := by rw [heq]; simp
    exact ⟨by rw [flip_comm]; exact (Finset.mem_filter.mp hpMem).2,
           by rw [flip_comm]; exact (Finset.mem_filter.mp hqMem).2⟩
  -- For every i ∈ I, flip (flip a i) q = flip (flip (flip x i) p) q ∉ S by no_four_cycle!
  have hnoC : ∀ i ∈ I, flip (flip a i) q ∉ G.S := by
    intro i hi
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h4 : 4 < G.S.card := by omega
    have h := G.no_four_cycle h4 hpq (hallS i hip hiq)
      (by rw [flip_comm]; exact (hallAB i hi).1) (by rw [flip_comm]; exact (hallAB i hi).2)
    simpa [a, flip_comm] using h
  let W1 := I.image (flip x)
  let W2a := I.image (flip a)
  let W2b := I.image (flip b)
  let W3a := (Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ∈ I ∧ r.2 ∈ I ∧ r.1 ≠ r.2 ∧ flip (flip a r.1) r.2 ∈ G.S).image (fun r => flip (flip a r.1) r.2)
  let W3b := (Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ∈ I ∧ r.2 ∈ I ∧ r.1 ≠ r.2 ∧ flip (flip b r.1) r.2 ∈ G.S).image (fun r => flip (flip b r.1) r.2)
  let T := (W1 ∪ (W2a ∪ W2b)) ∪ (W3a ∪ W3b)
  have hW1_sub : W1 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hallS i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have hW2a_sub : W2a ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (hallAB i hi).1
  have hW2b_sub : W2b ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (hallAB i hi).2
  have hW3a_sub : W3a ⊆ G.S := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hr).2.2.2.2
  have hW3b_sub : W3b ⊆ G.S := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hr).2.2.2.2
  have hTS : T ⊆ G.S := Finset.union_subset
    (Finset.union_subset hW1_sub (Finset.union_subset hW2a_sub hW2b_sub))
    (Finset.union_subset hW3a_sub hW3b_sub)
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hTne : T.Nonempty :=
    ⟨flip x i0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi0))⟩
  have hTclosed : ∀ v ∈ T, ∀ z ∈ G.S, Adj v z → z ∈ T := by
    intro v hv z hz hadj
    rcases Finset.mem_union.mp hv with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        have hia : flip a i ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
        have hib : flip b i ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
        have hne : flip a i ≠ flip b i := fun h => by
          have : flip (flip x i) p = flip (flip x i) q := by simpa [a, b, flip_comm] using h
          exact hpq (flip_inj_coord this)
        exact G.all_nbrs_in_of_two_nbrs hTS (hW1_sub hv1) hia hib hne
          (by rw [show flip a i = flip (flip x i) p from flip_comm x p i]; exact adj_flip _ p)
          (by rw [show flip b i = flip (flip x i) q from flip_comm x q i]; exact adj_flip _ q) z hz hadj
      · rcases Finset.mem_union.mp hv2 with hva | hvb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hva
          obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
          by_cases hji : j = i
          · subst hji; rw [flip_self] at hz; exact absurd hz haS
          · by_cases hjp : j = p
            · rw [hjp, flip_comm, show flip a p = x from flip_self x p]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
            · by_cases hjq : j = q
              · subst hjq; exact absurd hz (hnoC i hi)
              · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩⟩
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvb
          obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
          by_cases hji : j = i
          · subst hji; rw [flip_self] at hz; exact absurd hz hbS
          · by_cases hjq : j = q
            · rw [hjq, flip_comm, show flip b q = x from flip_self x q]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
            · by_cases hjp : j = p
              · rw [hjp] at hz
                have : flip (flip b i) p = flip (flip a i) q := by
                  simp only [a, b]; rw [flip_comm (flip x q) i p, flip_comm x q p, flip_comm (flip x p) q i]
                rw [this] at hz; exact absurd hz (hnoC i hi)
              · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩⟩
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
    · rcases Finset.mem_union.mp hv3 with hva | hvb
      · obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hva
        have hr' := (Finset.mem_filter.mp hr).2
        have h1 : flip a r1 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr'.1)))
        have h2 : flip a r2 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr'.2.1)))
        exact G.all_nbrs_in_of_two_nbrs hTS hr'.2.2.2 h1 h2 (fun h => hr'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ r2)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)) z hz hadj
      · obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hvb
        have hr' := (Finset.mem_filter.mp hr).2
        have h1 : flip b r1 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr'.1)))
        have h2 : flip b r2 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr'.2.1)))
        exact G.all_nbrs_in_of_two_nbrs hTS hr'.2.2.2 h1 h2 (fun h => hr'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ r2)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)) z hz hadj
  have hTeq : T = G.S := G.connected T hTS hTne hTclosed
  have hW1c : W1.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2ac : W2a.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2bc : W2b.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  -- 2 * |W3a| ≤ |W2a| since each flip a i already has neighbor flip x i ∉ W3a and deg_S ≤ 2
  have h2W3a : 2 * W3a.card ≤ W2a.card := by
    have h1 : 2 * W3a.card ≤ ∑ z ∈ W3a, (W2a.filter (Adj z)).card := by
      calc 2 * W3a.card = ∑ _z ∈ W3a, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3a, (W2a.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hz
          have hr' := (Finset.mem_filter.mp hr).2
          have hsub : ({flip a r1, flip a r2} : Finset _) ⊆ W2a.filter (Adj (flip (flip a r1) r2)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.1, adj_symm.mpr (adj_flip _ r2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hr'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3a, (W2a.filter (Adj z)).card = ∑ v ∈ W2a, (W3a.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2a, (W3a.filter (Adj v)).card ≤ ∑ _v ∈ W2a, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
      have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip a i)) :=
        Finset.mem_filter.mpr ⟨hallS i hip hiq, by
          have : flip x i = flip (flip a i) p := by rw [flip_comm x p i, flip_self]
          rw [this]; exact adj_flip _ p⟩
      have hxi_not : flip x i ∉ W3a := by
        intro hmem
        obtain ⟨⟨r1, r2⟩, hr, heq⟩ := Finset.mem_image.mp hmem
        have hr' := (Finset.mem_filter.mp hr).2
        have hr1p : r1 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr'.1).2).1
        have hr2p : r2 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr'.2.1).2).1
        have heq' : flip (flip a r1) r2 = flip (flip a p) i := by
          rw [show flip a p = x from flip_self x p]; exact heq
        have := flip_eq_flip_iff hr'.2.2.1 hip.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hr1p rfl; exact hr2p rfl]
      have hsub : W3a.filter (Adj (flip a i)) ⊆ (G.S.filter (Adj (flip a i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3a_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip a i) (hallAB i hi).1
      have hle2 : (G.S.filter (Adj (flip a i))).card ≤ 2 := by rw [hdeg]; split <;> omega
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- Symmetrically 2 * |W3b| ≤ |W2b|
  have h2W3b : 2 * W3b.card ≤ W2b.card := by
    have h1 : 2 * W3b.card ≤ ∑ z ∈ W3b, (W2b.filter (Adj z)).card := by
      calc 2 * W3b.card = ∑ _z ∈ W3b, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3b, (W2b.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hz
          have hr' := (Finset.mem_filter.mp hr).2
          have hsub : ({flip b r1, flip b r2} : Finset _) ⊆ W2b.filter (Adj (flip (flip b r1) r2)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.1, adj_symm.mpr (adj_flip _ r2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hr'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3b, (W2b.filter (Adj z)).card = ∑ v ∈ W2b, (W3b.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2b, (W3b.filter (Adj v)).card ≤ ∑ _v ∈ W2b, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
      have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip b i)) :=
        Finset.mem_filter.mpr ⟨hallS i hip hiq, by
          have : flip x i = flip (flip b i) q := by rw [flip_comm x q i, flip_self]
          rw [this]; exact adj_flip _ q⟩
      have hxi_not : flip x i ∉ W3b := by
        intro hmem
        obtain ⟨⟨r1, r2⟩, hr, heq⟩ := Finset.mem_image.mp hmem
        have hr' := (Finset.mem_filter.mp hr).2
        have hr1q : r1 ≠ q := (Finset.mem_erase.mp hr'.1).1
        have hr2q : r2 ≠ q := (Finset.mem_erase.mp hr'.2.1).1
        have heq' : flip (flip b r1) r2 = flip (flip b q) i := by
          rw [show flip b q = x from flip_self x q]; exact heq
        have := flip_eq_flip_iff hr'.2.2.1 hiq.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hr1q rfl; exact hr2q rfl]
      have hsub : W3b.filter (Adj (flip b i)) ⊆ (G.S.filter (Adj (flip b i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3b_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip b i) (hallAB i hi).2
      have hle2 : (G.S.filter (Adj (flip b i))).card ≤ 2 := by rw [hdeg]; split <;> omega
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  have hScard : G.S.card ≤ W1.card + W2a.card + W2b.card + W3a.card + W3b.card := by
    rw [← hTeq]
    have h1 := Finset.card_union_le (W1 ∪ (W2a ∪ W2b)) (W3a ∪ W3b)
    have h2 := Finset.card_union_le W1 (W2a ∪ W2b)
    have h3 := Finset.card_union_le W2a W2b
    have h4 := Finset.card_union_le W3a W3b
    change T.card ≤ _ at h1
    omega
  omega

/-- Detailed local structure of `x ∈ Y_{n-2}` with `ε_1(x) = 0` and `twoR x = 2`. -/
private structure Yn2R1Data (x : Fin n → Bool) where
  p : Fin n
  q : Fin n
  i0 : Fin n
  j0 : Fin n
  hpq : p ≠ q
  hi0j0 : i0 ≠ j0
  hi0p : i0 ≠ p
  hi0q : i0 ≠ q
  hj0p : j0 ≠ p
  hj0q : j0 ≠ q
  haY : flip x p ∈ G.Y
  hbY : flip x q ∈ G.Y
  hallS : ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S
  hpairS : flip (flip x i0) j0 ∈ G.S
  hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
    flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0)
  hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
    flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y
  hi0_xor : (flip (flip x p) i0 ∈ G.S ∧ flip (flip x q) i0 ∈ G.Y) ∨
            (flip (flip x p) i0 ∈ G.Y ∧ flip (flip x q) i0 ∈ G.S)
  hj0_xor : (flip (flip x p) j0 ∈ G.S ∧ flip (flip x q) j0 ∈ G.Y) ∨
            (flip (flip x p) j0 ∈ G.Y ∧ flip (flip x q) j0 ∈ G.S)
  hc_not_int : flip (flip x p) q ∉ G.S \ G.E0

/-- Construct `Yn2R1Data` for any `x ∈ Y_{n-2}` with `ε_1(x) = 0`, `twoR x = 2`, `8 < |S|`. -/
private lemma yn2_r1_data (hn : 2 ≤ n) (h8 : 8 < G.S.card) {x : Fin n → Bool}
    (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) (hr1 : G.twoR x = 2) :
    Nonempty (G.Yn2R1Data x) := by
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  obtain ⟨p, q, hpq, haY, hbY, hallS⟩ := G.yn2_exists_pair (by omega) hx
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  -- Extract the unique unordered pair {i0, j0} from twoR x = 2
  let Pset := Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ≠ r.2 ∧ flip x r.1 ∈ G.S ∧ flip x r.2 ∈ G.S ∧ flip (flip x r.1) r.2 ∈ G.S
  have hPcard : Pset.card = 2 := hr1
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < Pset.card)
  have hr0' := (Finset.mem_filter.mp hr0).2
  let i0 := r0.1
  let j0 := r0.2
  have hi0j0 : i0 ≠ j0 := hr0'.1
  have hr0_sym : (j0, i0) ∈ Pset := by
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi0j0.symm, hr0'.2.2.1, hr0'.2.1, by rw [flip_comm]; exact hr0'.2.2.2⟩
  have hPeq : Pset = {(i0, j0), (j0, i0)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact hr0; exact hr0_sym]
    · rw [Finset.card_pair (fun h => hi0j0 (congrArg Prod.fst h)), hPcard]
  have hi0p : i0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.1
  have hi0q : i0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.1
  have hj0p : j0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.2.1
  have hj0q : j0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.2.1
  have hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
      flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0) := by
    intro k l hkl hk hl hklS
    have hmem : (k, l) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hk, hl, hklS⟩
    rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> [exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩;
      exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩]
  -- For k ∉ {p, q, i0, j0}: both flip a k and flip b k are in S, and flip c k ∈ Y
  have hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
      flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y := by
    intro k hkp hkq hki hkj
    have hkS : flip x k ∈ G.S := hallS k hkp hkq
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) ⊆ {p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlk : l = k
      · subst hlk; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq k l (fun h => hlk h.symm) hkS (hallS l hnot.1 hnot.2) hlS with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hki rfl
        · exact hkj rfl
    have hdeg := G.sDeg_of_mem_S hkS
    simp only [hnoE0X k, ↓reduceIte] at hdeg
    have heq : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact le_of_eq hdeg.symm)
    have hpk : flip (flip x p) k ∈ G.S := by
      have : p ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hqk : flip (flip x q) k ∈ G.S := by
      have : q ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hck : flip (flip (flip x p) q) k ∈ G.Y := by
      apply G.mem_Y.mpr
      have h := G.no_four_cycle (by omega) hpq hkS (by rw [flip_comm]; exact hpk) (by rw [flip_comm]; exact hqk)
      simpa [flip_comm] using h
    exact ⟨hpk, hqk, hck⟩
  -- Helper for i0 and j0: flip x m has deg 2, already has neighbor flip (flip x m) m', so exactly one of {p, q}
  have hpair_xor : ∀ m m' : Fin n, (m = i0 ∧ m' = j0) ∨ (m = j0 ∧ m' = i0) →
      (flip (flip x p) m ∈ G.S ∧ flip (flip x q) m ∈ G.Y) ∨
      (flip (flip x p) m ∈ G.Y ∧ flip (flip x q) m ∈ G.S) := by
    intro m m' hmm'
    have hmp : m ≠ p := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmq : m ≠ q := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmne : m ≠ m' := by rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hi0j0; exact hi0j0.symm]
    have hmS : flip x m ∈ G.S := hallS m hmp hmq
    have hmm'S : flip (flip x m) m' ∈ G.S := by
      rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr0'.2.2.2
      · rw [flip_comm]; exact hr0'.2.2.2
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S) ⊆ {m', p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlm : l = m
      · subst hlm; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq m l (fun h => hlm h.symm) hmS (hallS l hnot.2.1 hnot.2.2) hlS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot.1 h2
          · exact hi0j0 h1.symm
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi0j0 h1
          · exact hnot.1 h2
    have hdeg := G.sDeg_of_mem_S hmS
    simp only [hnoE0X m, ↓reduceIte] at hdeg
    have hm'In : m' ∈ Finset.univ.filter (fun l : Fin n => flip (flip x m) l ∈ G.S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmm'S⟩
    have her : ((Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m').card = 1 := by
      have := Finset.card_erase_add_one hm'In; change (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).card = 2 at hdeg; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp her
    have hrIn : r ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' := by rw [hr]; simp
    have hr_sub : r ∈ ({m', p, q} : Finset _) := hsub (Finset.mem_erase.mp hrIn).2
    have hr_nem' : r ≠ m' := (Finset.mem_erase.mp hrIn).1
    have hrS : flip (flip x m) r ∈ G.S := (Finset.mem_filter.mp (Finset.mem_erase.mp hrIn).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, hr_nem', false_or] at hr_sub
    rcases hr_sub with rfl | rfl
    · left
      refine ⟨by rw [flip_comm]; exact hrS, G.mem_Y.mpr (fun hqS => ?_)⟩
      have hqm' : q ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0q.symm; exact hi0q.symm]
      have hqIn : q ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hqm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hqS⟩⟩
      rw [hr, Finset.mem_singleton] at hqIn
      exact hpq hqIn.symm
    · right
      refine ⟨G.mem_Y.mpr (fun hpS => ?_), by rw [flip_comm]; exact hrS⟩
      have hpm' : p ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0p.symm; exact hi0p.symm]
      have hpIn : p ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hpm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hpS⟩⟩
      rw [hr, Finset.mem_singleton] at hpIn
      exact hpq hpIn
  have hi0_xor := hpair_xor i0 j0 (Or.inl ⟨rfl, rfl⟩)
  have hj0_xor := hpair_xor j0 i0 (Or.inr ⟨rfl, rfl⟩)
  -- 8-cycle trap: c = flip (flip x p) q cannot lie in S \ E0!
  have hc_not_int : flip (flip x p) q ∉ G.S \ G.E0 := by
    intro hcMem
    let c := flip (flip x p) q
    have hcS : c ∈ G.S := (Finset.mem_sdiff.mp hcMem).1
    have hcE0 : c ∉ G.E0 := (Finset.mem_sdiff.mp hcMem).2
    -- Every neighbor of c in S must be flip c i0 or flip c j0
    have hcSub : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) ⊆ {i0, j0} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlp : l = p
      · rw [hlp] at hlS; rw [show flip c p = flip x q by simp [c, flip_comm, flip_self]] at hlS
        exact (G.mem_Y.mp hbY) hlS
      · by_cases hlq : l = q
        · rw [hlq] at hlS; rw [show flip c q = flip x p by simp [c, flip_self]] at hlS
          exact (G.mem_Y.mp haY) hlS
        · exact (G.mem_Y.mp (hotherAB l hlp hlq hnot.1 hnot.2).2.2) hlS
    have hcDeg := G.sDeg_of_mem_S hcS
    simp only [hcE0, ↓reduceIte] at hcDeg
    have hcEq : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) = {i0, j0} :=
      Finset.eq_of_subset_of_card_le hcSub (by rw [Finset.card_pair hi0j0]; exact le_of_eq hcDeg.symm)
    have hci0 : flip c i0 ∈ G.S := by
      have : i0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    have hcj0 : flip c j0 ∈ G.S := by
      have : j0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    -- Pick w0 ∈ {flip a i0, flip b i0} ∩ S and w2 ∈ {flip a j0, flip b j0} ∩ S
    let r1 : Fin n := if flip (flip x p) i0 ∈ G.S then p else q
    let r2 : Fin n := if flip (flip x p) j0 ∈ G.S then p else q
    let r1' : Fin n := if flip (flip x p) i0 ∈ G.S then q else p
    let r2' : Fin n := if flip (flip x p) j0 ∈ G.S then q else p
    have hw0S : flip (flip x r1) i0 ∈ G.S := by
      rcases hi0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r1, h1]
      · have hnot : flip (flip x p) i0 ∉ G.S := G.mem_Y.mp h1
        simp [r1, hnot, h2]
    have hw2S : flip (flip x r2) j0 ∈ G.S := by
      rcases hj0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r2, h1]
      · have hnot : flip (flip x p) j0 ∉ G.S := G.mem_Y.mp h1
        simp [r2, hnot, h2]
    have hc_r1 : flip (flip (flip x r1) i0) r1' = flip c i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp only [r1, r1', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) i0 q]
      · rw [flip_comm (flip x q) i0 p, flip_comm x q p]
    have hc_r2 : flip (flip (flip x r2) j0) r2' = flip c j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp only [r2, r2', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) j0 q]
      · rw [flip_comm (flip x q) j0 p, flip_comm x q p]
    have hr1_ne_r1' : r1 ≠ r1' := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, r1', h, hpq, hpq.symm]
    have hr2_ne_r2' : r2 ≠ r2' := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, r2', h, hpq, hpq.symm]
    have hr1_ne_j0 : r1 ≠ j0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, h, hj0p.symm, hj0q.symm]
    have hr2_ne_i0 : r2 ≠ i0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, h, hi0p.symm, hi0q.symm]
    have hr1'_ne_i0 : r1' ≠ i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1', h, hi0p.symm, hi0q.symm]
    have hr2'_ne_j0 : r2' ≠ j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2', h, hj0p.symm, hj0q.symm]
    -- The 8-cycle T
    let v0 := flip x i0
    let v1 := flip (flip x i0) j0
    let v2 := flip x j0
    let w0 := flip (flip x r1) i0
    let w2 := flip (flip x r2) j0
    let u0 := flip c i0
    let u2 := flip c j0
    let T : Finset (Fin n → Bool) := {v0, v1, v2, w0, w2, u0, u2, c}
    have hTS : T ⊆ G.S := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr0'.2.1
      · exact hr0'.2.2.2
      · exact hr0'.2.2.1
      · exact hw0S
      · exact hw2S
      · exact hci0
      · exact hcj0
      · exact hcS
    have hTne : T.Nonempty := ⟨v0, by simp [T]⟩
    have hTcard : T.card ≤ 8 := by
      have h1 := Finset.card_insert_le v0 ({v1, v2, w0, w2, u0, u2, c} : Finset _)
      have h2 := Finset.card_insert_le v1 ({v2, w0, w2, u0, u2, c} : Finset _)
      have h3 := Finset.card_insert_le v2 ({w0, w2, u0, u2, c} : Finset _)
      have h4 := Finset.card_insert_le w0 ({w2, u0, u2, c} : Finset _)
      have h5 := Finset.card_insert_le w2 ({u0, u2, c} : Finset _)
      have h6 := Finset.card_insert_le u0 ({u2, c} : Finset _)
      have h7 := Finset.card_insert_le u2 ({c} : Finset _)
      simp only [Finset.card_singleton] at h7
      change T.card ≤ _ at h1
      omega
    have hTclosed : ∀ z ∈ T, ∀ y ∈ G.S, Adj z y → y ∈ T := by
      intro z hz y hy hadj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz | hz | hz | hz
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.1 (a := v1) (b := w0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_j0 (flip_inj_coord (by simpa [v1, w0, flip_comm] using h)).symm)
          (adj_flip v0 j0) (by rw [show w0 = flip v0 r1 from flip_comm x r1 i0]; exact adj_flip v0 r1) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.2 (a := v0) (b := v2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip v0 j0)) (by change Adj v1 v2; rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_symm.mpr (adj_flip v2 i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.1 (a := v1) (b := w2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_i0 (flip_inj_coord (by have h1 : v1 = flip v2 i0 := flip_comm x i0 j0; have h2 : w2 = flip v2 r2 := flip_comm x r2 j0; rw [h1, h2] at h; exact h)).symm)
          (by rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_flip v2 i0)
          (by rw [show w2 = flip v2 r2 from flip_comm x r2 j0]; exact adj_flip v2 r2) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw0S (a := v0) (b := u0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_r1' (flip_inj_coord (by
            have h1 : v0 = flip w0 r1 := by simp [v0, w0, flip_comm, flip_self]
            have h2 : u0 = flip w0 r1' := hc_r1.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v0 = flip w0 r1 by simp [v0, w0, flip_comm, flip_self]]; exact adj_flip w0 r1)
          (by rw [show u0 = flip w0 r1' from hc_r1.symm]; exact adj_flip w0 r1') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw2S (a := v2) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_r2' (flip_inj_coord (by
            have h1 : v2 = flip w2 r2 := by simp [v2, w2, flip_comm, flip_self]
            have h2 : u2 = flip w2 r2' := hc_r2.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v2 = flip w2 r2 by simp [v2, w2, flip_comm, flip_self]]; exact adj_flip w2 r2)
          (by rw [show u2 = flip w2 r2' from hc_r2.symm]; exact adj_flip w2 r2') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hci0 (a := w0) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr1'_ne_i0 (flip_inj_coord (by
            have h1 : w0 = flip u0 r1' := by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]
            have h2 : c = flip u0 i0 := (flip_self c i0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u0 w0; rw [show w0 = flip u0 r1' by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]]; exact adj_flip u0 r1')
          (adj_symm.mpr (adj_flip c i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcj0 (a := w2) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr2'_ne_j0 (flip_inj_coord (by
            have h1 : w2 = flip u2 r2' := by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]
            have h2 : c = flip u2 j0 := (flip_self c j0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u2 w2; rw [show w2 = flip u2 r2' by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]]; exact adj_flip u2 r2')
          (adj_symm.mpr (adj_flip c j0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcS (a := u0) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_flip c i0) (adj_flip c j0) y hy hadj
    have hTeq := G.connected T hTS hTne hTclosed
    rw [hTeq] at hTcard
    omega
  exact ⟨⟨p, q, i0, j0, hpq, hi0j0, hi0p, hi0q, hj0p, hj0q, haY, hbY, hallS, hr0'.2.2.2,
    hpairUniq, hotherAB, hi0_xor, hj0_xor, hc_not_int⟩⟩


/-! ### The edge statistic `φ` -/

/-- `φ(x, i)`: the coordinates `j ≠ i` with `flip x j` and `flip (flip x i) j` both in `Y`. -/
@[expose] public def phi (x : Fin n → Bool) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin n =>
    j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y).card

public lemma phi_symm (x : Fin n → Bool) (i : Fin n) : G.phi (flip x i) i = G.phi x i := by
  unfold phi
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip_self]
  tauto

/-- If `flip x i ∈ Y`, then `φ(x, i) + s(x) + 1 ≤ n`. -/
public lemma phi_add_sDeg_le {x : Fin n → Bool} {i : Fin n} (hi : flip x i ∈ G.Y) :
    G.phi x i + G.sDeg x + 1 ≤ n := by
  have hsub : insert i (Finset.univ.filter fun j : Fin n =>
      j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y) ⊆
      Finset.univ.filter fun j : Fin n => flip x j ∈ G.Y := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hj | hj
    · rw [hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2.1⟩
  have hnot : i ∉ (Finset.univ.filter fun j : Fin n =>
      j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y) := by
    simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at h1
  have h2 := G.sDeg_add_yDeg x
  change G.phi x i + 1 ≤ G.yDeg x at h1
  omega

/-- If `x ∈ Y`, then `φ(x, i) + s(flip x i) + 1 ≤ n`. -/
public lemma phi_add_sDeg_flip_le {x : Fin n → Bool} (hx : x ∈ G.Y) (i : Fin n) :
    G.phi x i + G.sDeg (flip x i) + 1 ≤ n := by
  have h := G.phi_add_sDeg_le (x := flip x i) (i := i) (by rw [flip_self]; exact hx)
  rwa [G.phi_symm] at h

/-- Every `j ≠ i` is counted by `s(x)`, by `s(flip x i)` or by `φ(x, i)`. -/
public lemma le_phi_add (x : Fin n → Bool) (i : Fin n) :
    n ≤ G.phi x i + G.sDeg x + G.sDeg (flip x i) + 1 := by
  have hsub : Finset.univ.erase i ⊆
      ((Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y) ∪
      (Finset.univ.filter fun j : Fin n => flip x j ∈ G.S)) ∪
      (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases h1 : flip x j ∈ G.S
    · simp [h1]
    · by_cases h2 : flip (flip x i) j ∈ G.S
      · simp [h2]
      · simp [hji, h1, h2, G.mem_Y]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y) ∪
      (Finset.univ.filter fun j : Fin n => flip x j ∈ G.S))
    (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S)
  have h3 := Finset.card_union_le
    (Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y)
    (Finset.univ.filter fun j : Fin n => flip x j ∈ G.S)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have hi := i.isLt
  change _ ≤ G.phi x i + G.sDeg x at h3
  change _ ≤ _ + G.sDeg (flip x i) at h2
  omega

/-! ### The local identity -/

private lemma local_pt {x : Fin n → Bool} (hxS : x ∉ G.S) (i : Fin n) :
    (∑ j : Fin n, if i ≠ j ∧ flip x i ∈ G.S ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S
        then 1 else 0)
      + (if flip x i ∈ G.Y then G.sDeg (flip x i) + G.phi x i else 0)
      + (if flip x i ∈ G.E0 then 1 else 0)
      + (if flip x i ∈ G.Y then 1 else 0)
      + (∑ j : Fin n, if flip x i ∈ G.S ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.S
        then 1 else 0)
    = 2 * (if flip x i ∈ G.S then 1 else 0) + (if flip x i ∈ G.Y then G.yDeg x else 0)
      + (∑ j : Fin n, if flip x i ∈ G.Y ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S
        then 1 else 0) := by
  have hQii : flip (flip x i) i ∉ G.S := by rw [flip_self]; exact hxS
  have hsd : G.sDeg (flip x i) = ∑ j : Fin n, if flip (flip x i) j ∈ G.S then 1 else 0 := by
    unfold sDeg; rw [Finset.card_filter]
  by_cases hS : flip x i ∈ G.S
  · have hYi : flip x i ∉ G.Y := fun h => G.mem_Y.mp h hS
    have hdeg := G.sDeg_of_mem_S hS
    have hsplit : (∑ j : Fin n, if i ≠ j ∧ flip x i ∈ G.S ∧ flip x j ∈ G.S ∧
          flip (flip x i) j ∈ G.S then 1 else 0)
        + (∑ j : Fin n, if flip x i ∈ G.S ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.S
          then 1 else 0) = G.sDeg (flip x i) := by
      rw [hsd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hQii]
      · by_cases hj : flip x j ∈ G.S <;> simp [hij, hS, hj, G.mem_Y]
    have hD : (∑ j : Fin n, if flip x i ∈ G.Y ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S
        then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hYi h.1
    rw [hD]
    simp only [if_neg hYi, if_pos hS]
    split_ifs at hdeg ⊢ <;> omega
  · have hYi : flip x i ∈ G.Y := G.mem_Y.mpr hS
    have hE0 : flip x i ∉ G.E0 := fun h => hS (G.E0_sub h)
    have hA0 : (∑ j : Fin n, if i ≠ j ∧ flip x i ∈ G.S ∧ flip x j ∈ G.S ∧
        flip (flip x i) j ∈ G.S then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hS h.2.1
    have hC0 : (∑ j : Fin n, if flip x i ∈ G.S ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.S
        then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hS h.1
    have hph : G.phi x i = ∑ j : Fin n,
        if j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y then 1 else 0 := by
      unfold phi; rw [Finset.card_filter]
    have hy : G.yDeg x = ∑ j : Fin n, if flip x j ∈ G.Y then 1 else 0 := by
      unfold yDeg; rw [Finset.card_filter]
    have h1 : (∑ j : Fin n, if j = i then 1 else 0) = 1 := by simp
    have key : (∑ j : Fin n, ((if flip (flip x i) j ∈ G.S then 1 else 0)
        + (if j ≠ i ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.Y then 1 else 0)
        + (if j = i then 1 else 0))) =
        ∑ j : Fin n, ((if flip x j ∈ G.Y then 1 else 0)
        + (if flip x i ∈ G.Y ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S then 1 else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp [hQii, hYi, hS]
      · by_cases hj : flip x j ∈ G.S <;> by_cases hq : flip (flip x i) j ∈ G.S <;>
          simp [hij, hj, hq, hS, G.mem_Y]
    simp only [Finset.sum_add_distrib] at key
    rw [← hsd, ← hph, ← hy, h1] at key
    rw [hA0, hC0]
    simp only [if_pos hYi, if_neg hE0, if_neg hS]
    omega

/-- Local identity at `x ∈ Y` (with `k = |N(x) ∩ Y|` and `ε₁` the endpoint term):
`2r(x) + ∑_{i : flip x i ∈ Y} (s(flip x i) + φ(x, i)) + ε₁(x) + k = 2 s(x) + k²`. -/
public lemma local_identity {x : Fin n → Bool} (hx : x ∈ G.Y) :
    G.twoR x + (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        (G.sDeg (flip x i) + G.phi x i)) + G.eps1 x + G.yDeg x =
      2 * G.sDeg x + G.yDeg x * G.yDeg x := by
  have hxS : x ∉ G.S := G.mem_Y.mp hx
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun i _ => G.local_pt hxS i)
  simp only [Finset.sum_add_distrib] at hsum
  have hT : G.twoR x = ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ flip x i ∈ G.S ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S then 1 else 0 := by
    unfold twoR; rw [Finset.card_filter, Fintype.sum_prod_type]
  have hB : (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
      (G.sDeg (flip x i) + G.phi x i)) =
      ∑ i : Fin n, if flip x i ∈ G.Y then G.sDeg (flip x i) + G.phi x i else 0 :=
    Finset.sum_filter _ _
  have hE : G.eps1 x = ∑ i : Fin n, if flip x i ∈ G.E0 then 1 else 0 := by
    unfold eps1; rw [Finset.card_filter]
  have hY : G.yDeg x = ∑ i : Fin n, if flip x i ∈ G.Y then 1 else 0 := by
    unfold yDeg; rw [Finset.card_filter]
  have hS : G.sDeg x = ∑ i : Fin n, if flip x i ∈ G.S then 1 else 0 := by
    unfold sDeg; rw [Finset.card_filter]
  have h2S : (∑ i : Fin n, 2 * (if flip x i ∈ G.S then 1 else 0)) = 2 * G.sDeg x := by
    rw [← Finset.mul_sum, hS]
  have hYY : (∑ i : Fin n, if flip x i ∈ G.Y then G.yDeg x else 0) =
      G.yDeg x * G.yDeg x := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rfl
  have hCD : (∑ i : Fin n, ∑ j : Fin n,
      if flip x i ∈ G.S ∧ flip x j ∈ G.Y ∧ flip (flip x i) j ∈ G.S then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
      if flip x i ∈ G.Y ∧ flip x j ∈ G.S ∧ flip (flip x i) j ∈ G.S then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [flip_comm x j i]
    by_cases h1 : flip x i ∈ G.S <;> by_cases h2 : flip x j ∈ G.S <;>
      simp [h1, h2, G.mem_Y]
  generalize G.yDeg x * G.yDeg x = YY at hYY ⊢
  omega

/-! ### Antisymmetric edge sums vanish -/

/-- If `g b a p = -g a b p`, then `∑_{x ∈ Y} ∑_{i : flip x i ∈ Y} g(s(x), s(flip x i), φ(x, i)) = 0`. -/
public lemma sum_edge_antisymm (g : Nat → Nat → Nat → Int) (hg : ∀ a b p, g b a p = -g a b p) :
    ∑ x ∈ G.Y, ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
      g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) = 0 := by
  have h1 : ∀ x : Fin n → Bool,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i)) =
      ∑ i : Fin n, if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0 :=
    fun x => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h2 : (∑ x ∈ G.Y,
      if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0) =
      ∑ x : Fin n → Bool, if x ∈ G.Y then
        (if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h2]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun v => flip v i, fun v => flip v i, fun v => flip_self v i, fun v => flip_self v i⟩
  have h4 : ∀ x : Fin n → Bool,
      (if flip x i ∈ G.Y then (if flip (flip x i) i ∈ G.Y then
        g (G.sDeg (flip x i)) (G.sDeg (flip (flip x i) i)) (G.phi (flip x i) i) else 0) else 0) =
      -(if x ∈ G.Y then
        (if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0) else 0) := by
    intro x
    rw [flip_self, G.phi_symm]
    by_cases hx : x ∈ G.Y <;> by_cases hxi : flip x i ∈ G.Y <;>
      simp only [hx, hxi, ↓reduceIte, neg_zero]
    exact hg _ _ _
  have h5 : (∑ x : Fin n → Bool, if x ∈ G.Y then
        (if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0) else 0) =
      -(∑ x : Fin n → Bool, if x ∈ G.Y then
        (if flip x i ∈ G.Y then g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) else 0) else 0) := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => h4 x
  omega

/-! ### Public versions of the `Y_{n-1}` and `Y_{n-2}` facts -/

/-- For `x ∈ Y_{n-1}` with its `Y`-neighbour `flip x p`: `2(n-1) - ε₁(x) = 2r(x) + s(flip x p)`. -/
public lemma yn1_edge_balance {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y) :
    2 * (n - 1) - G.eps1 x = G.twoR x + G.sDeg (flip x p) := by
  have hb := G.yn1_balance hx hp
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  have hc : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card =
      G.sDeg (flip x p) := by
    unfold sDeg
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rw [flip_self] at h
      exact hxS h
  rw [hb, hc]

/-- Two adjacent vertices of `Y_{n-1}` (both with `ε₁ = 0`) trap `S`: `|S| ≤ 3(n-1)`.
So if `3(n-1) < |S|`, the `Y`-neighbour of `x ∈ Y_{n-1}` is not in `Y_{n-1}`. -/
public lemma yn1_nbr_ne_full {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y)
    (hepsX : G.eps1 x = 0) (hepsW : G.eps1 (flip x p) = 0) (hbig : 3 * (n - 1) < G.S.card) :
    G.sDeg (flip x p) ≠ n - 1 := by
  intro ht
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  have hsub : (Finset.univ.filter fun i : Fin n => flip (flip x p) i ∈ G.S) ⊆
      Finset.univ.erase p := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rw [Finset.mem_filter, flip_self] at hi
    exact hxS hi.2
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    change n - 1 ≤ G.sDeg (flip x p)
    omega)
  have hallW : ∀ i : Fin n, i ≠ p → flip (flip x p) i ∈ G.S := by
    intro i hip
    have hi : i ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hip, Finset.mem_univ _⟩
    rw [← heq] at hi
    exact (Finset.mem_filter.mp hi).2
  have := G.yn1_full_trap hx hp hepsX hepsW hallW
  omega

/-- For `x ∈ Y_{n-2}` with `ε₁(x) = 0` and `4(n-2) < |S|`, `n ≥ 5`: `r(x) ≥ 1`. -/
public lemma yn2_twoR_ge_two (hn : 5 ≤ n) (hbig : 4 * (n - 2) < G.S.card)
    {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) :
    2 ≤ G.twoR x :=
  G.yn2_twoR_pos hn hbig hx heps

/-- The two `Y`-neighbours of `x ∈ Y_{n-2}` are its only ones. -/
public lemma yn2_nbrs (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) {p q : Fin n}
    (hpq : p ≠ q) (hp : flip x p ∈ G.Y) (hq : flip x q ∈ G.Y) {k : Fin n}
    (hk : flip x k ∈ G.Y) : k = p ∨ k = q := by
  by_contra hne
  push_neg at hne
  have hsub : ({k, p, q} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => flip x j ∈ G.Y) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2]), Finset.card_pair hpq] at hc
  have hxs : G.sDeg x = n - 2 := (Finset.mem_filter.mp hx).2
  have hsy := G.sDeg_add_yDeg x
  change _ ≤ G.yDeg x at hc
  omega

/-- For `x ∈ Y_{n-2}` with `Y`-neighbours `flip x p`, `flip x q`:
`φ(x, p) = 1` if the corner `flip (flip x p) q` is in `Y`, else `0`. -/
public lemma phi_eq_of_yn2 (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2))
    {p q : Fin n} (hpq : p ≠ q) (hp : flip x p ∈ G.Y) (hq : flip x q ∈ G.Y) :
    G.phi x p = if flip (flip x p) q ∈ G.Y then 1 else 0 := by
  unfold phi
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨q, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hjp, hjY, _⟩
      rcases G.yn2_nbrs hn hx hpq hp hq hjY with h | h
      · exact absurd h hjp
      · exact h
    · rintro rfl
      exact ⟨hpq.symm, hq, hc⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨hjp, hjY, hc'⟩
    rcases G.yn2_nbrs hn hx hpq hp hq hjY with h | h
    · exact hjp h
    · rw [h] at hc'; exact hc hc'

/-- For `x ∈ Y_{n-2}` with `ε₁(x) = 0`, `r(x) = 1` and `8 < |S|`, the fourth corner
`flip (flip x p) q` of the square on the two `Y`-neighbours is not an interior vertex of `S`. -/
public lemma yn2_corner_of_twoR_two (hn : 2 ≤ n) (h8 : 8 < G.S.card) {x : Fin n → Bool}
    (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) (hr : G.twoR x = 2) {p q : Fin n}
    (hpq : p ≠ q) (hp : flip x p ∈ G.Y) (hq : flip x q ∈ G.Y) :
    flip (flip x p) q ∉ G.S \ G.E0 := by
  obtain ⟨d⟩ := G.yn2_r1_data hn h8 hx heps hr
  have hmem : ∀ k : Fin n, flip x k ∈ G.Y → k = d.p ∨ k = d.q := by
    intro k hk
    by_contra hne
    push_neg at hne
    exact (G.mem_Y.mp hk) (d.hallS k hne.1 hne.2)
  rcases hmem p hp with h1 | h1 <;> rcases hmem q hq with h2 | h2
  · exact absurd (h1.trans h2.symm) hpq
  · rw [h1, h2]; exact d.hc_not_int
  · rw [h1, h2, flip_comm]; exact d.hc_not_int
  · exact absurd (h1.trans h2.symm) hpq

end CubeSubgraph

end LeapsInBounds.Proofs.HypercubeShell
