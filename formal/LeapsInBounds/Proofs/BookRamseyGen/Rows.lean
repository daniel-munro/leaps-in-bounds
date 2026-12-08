module

public import LeapsInBounds.Proofs.BookRamseyGen.Count

/-!
# R(B_m, B_n) <= N, generic cell: the counts behind the variables, and row soundness

`cnt key` is the number of vertices / ordered pairs / ordered triples of the type that `key` encodes.
For every row family, `rowVal (p.row tag) = (p.row tag).2` on a graph that fits the profile.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def colN (u v : V) : ℕ := if G.Adj u v then 1 else 0
def tN (u v : V) : ℕ := (tdef G u v).toNat

def NS (p : Prof) (cl : V → ℕ) (a i : ℕ) : ℕ :=
  #(univ.filter (fun u => cl u = a ∧ stOf G cl p.k u = (p.states a).getD i []))

def NP (cl : V → ℕ) (a b e t : ℕ) : ℕ :=
  #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = e ∧ tN G x.1 x.2 = t))

def NY (cl : V → ℕ) (a b c e1 e2 e3 : ℕ) : ℕ :=
  #(univ.filter (fun x : V × V × V => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
    cl x.1 = a ∧ cl x.2.1 = b ∧ cl x.2.2 = c ∧
    colN G x.1 x.2.1 = e1 ∧ colN G x.1 x.2.2 = e2 ∧ colN G x.2.1 x.2.2 = e3))

/-- The count of the type encoded by `key` (inverse of `keyS`, `keyP`, `keyY`). -/
def cnt (p : Prof) (cl : V → ℕ) (key : ℕ) : ℤ :=
  if key % 3 = 0 then (NS G p cl (key / 3 / 1000000) (key / 3 % 1000000) : ℤ)
  else if key % 3 = 1 then
    let x := key / 3
    (NP G cl (x / 16 / 2 / 16) (x / 16 / 2 % 16) (x / 16 % 2) (x % 16) : ℤ)
  else
    let x := key / 3
    (NY G cl (x / 8 / 16 / 16) (x / 8 / 16 % 16) (x / 8 % 16) (x / 4 % 2) (x / 2 % 2) (x % 2) : ℤ)

omit [LinearOrder V] in
theorem cnt_keyS (p : Prof) (cl : V → ℕ) {a i : ℕ} (hi : i < 1000000) :
    cnt G p cl (keyS a i) = NS G p cl a i := by
  have h0 : keyS a i % 3 = 0 := by unfold keyS; omega
  have h1 : keyS a i / 3 / 1000000 = a := by unfold keyS; omega
  have h2 : keyS a i / 3 % 1000000 = i := by unfold keyS; omega
  simp only [cnt, h0, ite_true, h1, h2]

omit [LinearOrder V] in
theorem cnt_keyP (p : Prof) (cl : V → ℕ) {a b e t : ℕ} (hb : b < 16) (he : e < 2) (ht : t < 16) :
    cnt G p cl (keyP a b e t) = NP G cl a b e t := by
  have h0 : keyP a b e t % 3 = 1 := by unfold keyP; omega
  have da : keyP a b e t / 3 / 16 / 2 / 16 = a := by unfold keyP; omega
  have db : keyP a b e t / 3 / 16 / 2 % 16 = b := by unfold keyP; omega
  have de : keyP a b e t / 3 / 16 % 2 = e := by unfold keyP; omega
  have dt : keyP a b e t / 3 % 16 = t := by unfold keyP; omega
  simp only [cnt, h0, show (1 : ℕ) ≠ 0 from by decide, ite_false, ite_true, da, db, de, dt]

omit [LinearOrder V] in
theorem cnt_keyY (p : Prof) (cl : V → ℕ) {a b c e1 e2 e3 : ℕ} (hb : b < 16) (hc : c < 16) (h1 : e1 < 2)
    (h2 : e2 < 2) (h3 : e3 < 2) : cnt G p cl (keyY a b c e1 e2 e3) = NY G cl a b c e1 e2 e3 := by
  have h0 : keyY a b c e1 e2 e3 % 3 = 2 := by unfold keyY; omega
  have da : keyY a b c e1 e2 e3 / 3 / 8 / 16 / 16 = a := by unfold keyY; omega
  have db : keyY a b c e1 e2 e3 / 3 / 8 / 16 % 16 = b := by unfold keyY; omega
  have dc : keyY a b c e1 e2 e3 / 3 / 8 % 16 = c := by unfold keyY; omega
  have d1 : keyY a b c e1 e2 e3 / 3 / 4 % 2 = e1 := by unfold keyY; omega
  have d2 : keyY a b c e1 e2 e3 / 3 / 2 % 2 = e2 := by unfold keyY; omega
  have d3 : keyY a b c e1 e2 e3 / 3 % 2 = e3 := by unfold keyY; omega
  simp only [cnt, h0, show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, ite_false,
    da, db, dc, d1, d2, d3]

/-- Value of a row on the counts of the graph. -/
def rowVal (p : Prof) (cl : V → ℕ) (r : List (ℕ × ℤ) × ℤ) : ℤ :=
  (r.1.map (fun kc => kc.2 * cnt G p cl kc.1)).sum

theorem states_nodup (p : Prof) (a : ℕ) : (p.states a).Nodup :=
  (nodup_comps _ _).filter _

/-- Row `size a`: the states of class `a` partition the class. -/
theorem row_size {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a : ℕ} (ha : a < p.k)
    (hlen : (p.states a).length ≤ 1000000) : rowVal G p cl (p.row (.size a)) = (p.row (.size a)).2 := by
  simp only [rowVal, Prof.row, Prof.idxStates, List.map_map]
  have step : ∀ x ∈ (p.states a).zipIdx, ((fun kc : ℕ × ℤ => kc.2 * cnt G p cl kc.1) ∘
      (fun x : ℕ × List ℕ => (keyS a x.1, (1 : ℤ))) ∘ (fun x : List ℕ × ℕ => (x.2, x.1))) x =
      ((fun s => (#(univ.filter (fun u => cl u = a ∧ stOf G cl p.k u = s)) : ℤ)) ∘ Prod.fst) x := by
    intro x hx
    have hlt := List.snd_lt_of_mem_zipIdx hx
    have hget : (p.states a).getD x.2 [] = x.1 := by
      have := List.mem_zipIdx_iff_getElem?.mp hx
      simp [List.getD_eq_getElem?_getD, this]
    simp only [Function.comp, one_mul]
    rw [cnt_keyS G p cl (by omega), NS, hget]
  rw [List.map_congr_left step, ← List.map_map, List.zipIdx_map_fst]
  rw [← List.sum_toFinset _ (states_nodup p a)]
  rw [← F.hsz a ha]
  norm_cast
  rw [card_eq_sum_card_fiberwise (f := stOf G cl p.k) (t := (p.states a).toFinset)
    (s := univ.filter (fun u => cl u = a))]
  · apply sum_congr rfl
    intro s _
    rw [filter_filter]
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
    rw [Finset.mem_coe, List.mem_toFinset, ← hu]
    exact stOf_mem_states G F u

end LeapsInBounds.Proofs.BookRamseyGen
