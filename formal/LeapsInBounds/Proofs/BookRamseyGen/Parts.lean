module

public import LeapsInBounds.Proofs.BookRamseyGen.Pairs

/-!
# R(B_m, B_n) <= N, generic cell: vertex and pair parts of a row as sums over the graph

`sPart`: the state part of a row (keys `keyS a i` with weights depending on the state) equals a sum over the
vertices of class `a`. `pPartE`: the pair part (keys `keyP a b e t`, weights depending on `t`) equals a sum over
the ordered pairs of classes `a`, `b` and colour `e`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

omit [Cell] in
theorem list_fiber {ι κ : Type*} [DecidableEq κ] (l : List κ) (hl : l.Nodup) (s : Finset ι) (g : ι → κ)
    (hg : ∀ i ∈ s, g i ∈ l) (f : κ → ℤ) :
    (l.map (fun j => f j * (#(s.filter (fun i => g i = j)) : ℤ))).sum = ∑ i ∈ s, f (g i) := by
  rw [← List.sum_toFinset _ hl]
  rw [← sum_fiberwise_of_maps_to (t := l.toFinset) (g := g) (fun i hi => List.mem_toFinset.mpr (hg i hi))]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])]
  rw [sum_const, nsmul_eq_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sPart {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a : ℕ} (hlen : (p.states a).length ≤ 1000000)
    (f : List ℕ → ℤ) :
    (((p.idxStates a).map (fun x => (keyS a x.1, f x.2))).map (fun kc => kc.2 * cnt G p cl kc.1)).sum =
      ∑ u ∈ univ.filter (fun u => cl u = a), f (stOf G cl p.k u) := by
  simp only [Prof.idxStates, List.map_map]
  have step : ∀ x ∈ (p.states a).zipIdx, ((fun kc : ℕ × ℤ => kc.2 * cnt G p cl kc.1) ∘
      (fun x : ℕ × List ℕ => (keyS a x.1, f x.2)) ∘ (fun x : List ℕ × ℕ => (x.2, x.1))) x =
      ((fun s => f s * (#((univ.filter (fun u => cl u = a)).filter (fun u => stOf G cl p.k u = s)) : ℤ))
        ∘ Prod.fst) x := by
    intro x hx
    have hlt := List.snd_lt_of_mem_zipIdx hx
    have hget : (p.states a).getD x.2 [] = x.1 := by
      have := List.mem_zipIdx_iff_getElem?.mp hx
      simp [List.getD_eq_getElem?_getD, this]
    simp only [Function.comp]
    rw [cnt_keyS G p cl (by omega), NS, hget, filter_filter]
  rw [List.map_congr_left step, ← List.map_map, List.zipIdx_map_fst]
  apply list_fiber _ (states_nodup p a)
  intro u hu
  rw [(mem_filter.mp hu).2.symm]
  exact stOf_mem_states G F u

theorem tvals_le (p : Prof) {a b e t : ℕ} (ht : t ∈ p.tvals a b e) : t ≤ 15 := by
  unfold Prof.tvals at ht
  rw [List.mem_filter, List.mem_range] at ht
  have : p.cap a b e ≤ 15 := by
    unfold Prof.cap
    have hb : (if e = 1 then CR else CB) ≤ 15 := by
      have := Cell.m_le; have := Cell.n_le
      split_ifs <;> simp only [CR, CB] <;> omega
    cases p.r a <;> cases p.r b <;> simp only <;> omega
  omega

theorem tvals_nodup (p : Prof) (a b e : ℕ) : (p.tvals a b e).Nodup :=
  List.nodup_range.filter _

omit [LinearOrder V] in
theorem pPartE {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b e : ℕ} (hb : b < 16) (he : e < 2)
    (g : ℕ → ℤ) :
    (((p.tvals a b e).map (fun t => (keyP a b e t, g t))).map (fun kc => kc.2 * cnt G p cl kc.1)).sum =
      ∑ x ∈ univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = e),
        g (tN G x.1 x.2) := by
  rw [List.map_map]
  have step : ∀ t ∈ p.tvals a b e, ((fun kc : ℕ × ℤ => kc.2 * cnt G p cl kc.1) ∘
      (fun t => (keyP a b e t, g t))) t = g t * (#((univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧
        cl x.2 = b ∧ colN G x.1 x.2 = e)).filter (fun x => tN G x.1 x.2 = t)) : ℤ) := by
    intro t ht
    have := tvals_le p ht
    simp only [Function.comp]
    rw [cnt_keyP G p cl hb he (by omega), NP, filter_filter]
    congr 3
    ext x; simp only [and_assoc]
  rw [List.map_congr_left step]
  apply list_fiber _ (tvals_nodup p a b e)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  obtain ⟨ne, ha, hb', hc⟩ := hx
  have := pair_adm G F ne
  rwa [ha, hb', hc] at this

end LeapsInBounds.Proofs.BookRamseyGen
