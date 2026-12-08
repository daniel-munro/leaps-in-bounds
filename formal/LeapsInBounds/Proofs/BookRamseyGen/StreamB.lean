module

public import LeapsInBounds.Proofs.BookRamseyGen.TriB

/-!
# Book Ramsey cells: the upper bound from the streamed check

`allE` reaches the count vector of every graph of the cell (`allE_spec`), the leaf test `leafOK` then says that the
histogram is accepted by layer A, which is impossible (`closeA_sound`), or listed for layer B. So the cell's upper
bound follows once every listed histogram is excluded (`upper_of_split`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

theorem forceList_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceList l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [forceList, forceNat_eq, forceList_eq l]

theorem dotN_ge (m : ℕ) : ∀ (rest : List (ℕ × ℕ)) (ks : List ℕ), (∀ x ∈ rest, m ≤ x.1) →
    ks.length = rest.length → m * ks.sum ≤ dotN ks (rest.map Prod.fst)
  | [], [], _, _ => by simp [dotN]
  | x :: rest, k :: ks, hm, hl => by
    have ih := dotN_ge m rest ks (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (by simpa using hl)
    have h1 : m * k ≤ k * x.1 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (hm x List.mem_cons_self)
    simp only [List.sum_cons, List.map_cons, dotN, Nat.mul_add]
    omega
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- `allE` evaluates `ok` on every count vector within the budget. -/
theorem allE_spec (B : ℕ) (ok : List ℕ → ℕ → Bool) :
    ∀ (cms : List (ℕ × ℕ)) (ks : List ℕ) (left spent : ℕ) (pre : List ℕ),
      minsOK cms = true → ks.length = cms.length → ks.sum = left →
      spent + dotN ks (cms.map Prod.fst) ≤ B → allE B ok cms left spent pre = true →
      ok (ks.reverse ++ pre) (spent + dotN ks (cms.map Prod.fst)) = true
  | [], [], left, spent, pre, _, _, hsum, _, h => by
    simp only [List.sum_nil] at hsum
    subst hsum
    simpa [allE, dotN] using h
  | cm :: rest, k :: ks, left, spent, pre, hm, hlen, hsum, hB, h => by
    simp only [minsOK, Bool.and_eq_true, List.all_eq_true] at hm
    simp only [List.sum_cons] at hsum
    simp only [allE, List.all_eq_true, List.mem_range, forceNat_eq, Bool.or_eq_true] at h
    simp only [List.map_cons, dotN] at hB ⊢
    have hrest := dotN_ge cm.2 rest ks (fun x hx => Nat.le_of_ble_eq_true (hm.1 x hx)) (by simpa using hlen)
    have hsub : left - k = ks.sum := by omega
    have hkc : k * cm.1 = cm.1 * k := Nat.mul_comm _ _
    rcases h k (by omega) with hk | hk
    · have : Nat.ble (spent + cm.1 * k + cm.2 * (left - k)) B = true :=
        Nat.ble_eq_true_of_le (by rw [hsub]; omega)
      rw [this] at hk
      exact absurd hk (by decide)
    · have ih := allE_spec B ok rest ks (left - k) (spent + cm.1 * k) (k :: pre) hm.2 (by simpa using hlen)
        hsub.symm (by omega) hk
      have e1 : (k :: ks).reverse ++ pre = ks.reverse ++ (k :: pre) := by simp
      have e2 : spent + (k * cm.1 + dotN ks (rest.map Prod.fst)) = spent + cm.1 * k + dotN ks (rest.map Prod.fst) := by
        omega
      rw [e1, e2]
      exact ih
  | [], _ :: _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl

variable [Cell]
set_option linter.concreteInstances false

/-- The window, the costs, the budget and the parity bits are those of the cell. -/
def windowCheck (vals psN : List ℕ) (cms : List (ℕ × ℕ)) (M : ℤ) (B : ℕ) : Bool :=
  decide (vals.Pairwise (· < ·)) && decide ((B : ℤ) = NV * M) &&
    decide (cms.map Prod.fst = vals.map (fun d => (M - fN d).toNat)) && minsOK cms &&
    decide (psN = vals.map (fun d => (pN d).toNat)) && vals.all (fun d => decide (fN d ≤ M)) &&
    (List.range Cell.N).all (fun d => decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0)))

omit [Cell] in
theorem cost_sum (M : ℤ) (f : ℕ → ℤ) (nd : ℕ → ℕ) : ∀ vals : List ℕ, (∀ d ∈ vals, f d ≤ M) →
    (((vals.map (fun d => nd d * (M - f d).toNat)).sum : ℕ) : ℤ) =
      M * (((vals.map nd).sum : ℕ) : ℤ) - (vals.map (fun d => f d * (nd d : ℤ))).sum
  | [], _ => by simp
  | d :: vals, h => by
    have ih := cost_sum M f nd vals (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd := h d List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih, Int.toNat_of_nonneg (sub_nonneg.mpr hd)]
    ring

omit [Cell] in
theorem natCast_list_sum (g : ℕ → ℕ) (vals : List ℕ) :
    (((vals.map g).sum : ℕ) : ℤ) = (vals.map (fun d => (g d : ℤ))).sum := by
  rw [Nat.cast_list_sum, List.map_map]; rfl

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- If the streamed check passes and every histogram listed for layer B is impossible, then `R(B_m, B_n) ≤ N`. -/
theorem upper_of_split (vals psN ks : List ℕ) (cms : List (ℕ × ℕ)) (M : ℤ) (B : ℕ)
    (tabA tabB : List (List ℕ × List (List ℕ)))
    (hwin : windowCheck vals psN cms M B = true)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1))
    (hsplit : splitCheck vals psN ks cms B tabA tabB = true)
    (hB : ∀ hv, memB tabB (present2 vals hv) = true → NoHist vals hv) :
    LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  intro G
  classical
  by_contra hcon
  obtain ⟨red, blue⟩ := not_or.mp hcon
  simp only [windowCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at hwin
  obtain ⟨⟨⟨⟨⟨⟨hs, hBM⟩, hcms⟩, hmins⟩, hps⟩, hvM⟩, hwin⟩ := hwin
  have hnd : vals.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have tot := rhoAct_totalN G
  have nn : ∀ u, 0 ≤ rhoAct G u := rhoAct_nonneg G red blue
  have Snn : 0 ≤ ∑ u, fZ (G.degree u) := by rw [← tot]; exact sum_nonneg (fun u _ => nn u)
  have dlt : ∀ u, G.degree u < Cell.N := fun u => by simpa using G.degree_lt_card_verts u
  have deg : ∀ u, G.degree u ∈ vals := by
    intro u
    rcases (hwin _ (dlt u)).2 with h | h
    · exact h
    · exfalso
      have h' : fZ (G.degree u) + (NV - 1) * M < 0 := h
      have hsum := Finset.add_sum_erase univ (fun i => fZ (G.degree i)) (mem_univ u)
      have hle : ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ (NV - 1) * M := by
        calc ∑ i ∈ univ.erase u, fZ (G.degree i) ≤ ∑ i ∈ univ.erase u, M :=
              sum_le_sum fun i _ => (hwin _ (dlt i)).1
          _ = (NV - 1) * M := by
              rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (Fin.pos u), NV, Nat.cast_one]
      linarith
  set hv := vals.map (nDeg G) with hhv
  have hF := sum_fiber (fun u => G.degree u) vals hnd deg fN
  have hP := sum_fiber (fun u => G.degree u) vals hnd deg pN
  have hD := sum_fiber (fun u => G.degree u) vals hnd deg iN
  have h1 := sum_fiber (fun u => G.degree u) vals hnd deg (fun _ => 1)
  have hsum : hv.sum = Cell.N := by
    have e : ((hv.sum : ℕ) : ℤ) = (Cell.N : ℤ) := by
      rw [hhv, Nat.cast_list_sum, List.map_map]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h1
      rw [h1]; rfl
    exact_mod_cast e
  -- the cost of the histogram
  have hcost : ((dotN hv (cms.map Prod.fst) : ℕ) : ℤ) = (B : ℤ) - ∑ u, fZ (G.degree u) := by
    rw [hcms, hhv, dotN_map, cost_sum M fN (nDeg G) vals hvM, ← hhv, hsum, hBM, NV]
    have : (∑ u, fZ (G.degree u)) = (vals.map (fun k => fN k * (nDeg G k : ℤ))).sum := hF
    rw [this]; ring
  have hle : 0 + dotN hv (cms.map Prod.fst) ≤ B := by
    have : ((dotN hv (cms.map Prod.fst) : ℕ) : ℤ) ≤ (B : ℤ) := by rw [hcost]; linarith
    have := Int.ofNat_le.mp this
    omega
  have hleaf := allE_spec B (leafOK vals psN ks tabA tabB B) cms hv Cell.N 0 [] hmins
    (by rw [hhv, List.length_map, ← List.length_map (f := Prod.fst), hcms, List.length_map]) hsum hle hsplit
  simp only [List.append_nil, zero_add, leafOK, forceList_eq, forceNat_eq, List.reverse_reverse, zip_fst_snd] at hleaf
  -- the totals seen by the leaf test
  have hS : ((B - dotN hv (cms.map Prod.fst) : ℕ) : ℤ) = ∑ u, fZ (G.degree u) := by
    rw [Nat.cast_sub (by omega), hcost]; ring
  have hDD : ((dotN hv vals : ℕ) : ℤ) = ∑ u, (G.degree u : ℤ) := by
    have e : dotN (vals.map (nDeg G)) vals = (vals.map (fun d => nDeg G d * d)).sum := by
      have := dotN_map (nDeg G) (fun d => d) vals
      simpa using this
    rw [hhv, e, natCast_list_sum]
    have : (∑ u, (G.degree u : ℤ)) = (vals.map (fun k => iN k * (nDeg G k : ℤ))).sum := hD
    rw [this]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [iN]; push_cast; ring
  have hPP : ((dotN hv psN : ℕ) : ℤ) = ∑ u, parBit (G.degree u) := by
    rw [hps, hhv, dotN_map, natCast_list_sum]
    have : (∑ u, parBit (G.degree u)) = (vals.map (fun k => pN k * (nDeg G k : ℤ))).sum := hP
    rw [this]
    congr 1
    apply List.map_congr_left
    intro d _
    have : 0 ≤ pN d := by simp only [pN, parBit]; omega
    simp only [Nat.cast_mul, Int.toNat_of_nonneg this]; ring
  -- the parity conditions hold for a graph
  have c1 : Nat.beq ((B - dotN hv (cms.map Prod.fst)) % 2) 0 = true := by
    have := rhoAct_sum_even G
    rw [tot, ← hS] at this
    exact Nat.beq_eq_true_eq _ _ ▸ (by omega)
  have c2 : Nat.ble (dotN hv psN) (B - dotN hv (cms.map Prod.fst)) = true := by
    apply Nat.ble_eq_true_of_le
    have : (∑ u, parBit (G.degree u)) ≤ ∑ u, rhoAct G u := by
      refine sum_le_sum (fun u _ => ?_)
      have h1 := rhoAct_mod G u
      have h2 := nn u
      omega
    rw [tot, ← hS, ← hPP] at this
    exact_mod_cast this
  have c3 : Nat.beq (dotN hv vals % 2) 0 = true := by
    have := congrArg (Nat.cast : ℕ → ℤ) G.sum_degrees_eq_twice_card_edges
    push_cast at this
    rw [← hDD] at this
    exact Nat.beq_eq_true_eq _ _ ▸ (by omega)
  rw [c1, c2, c3] at hleaf
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hleaf
  rcases hleaf with hA | hBm
  · exact closeA_sound G vals hs deg red blue hc ks tabA _ _ hS hDD hA
  · refine hB hv hBm G red blue deg (fun i hi => ?_)
    simp [hhv, nDeg, List.getD_eq_getElem?_getD, hi]

end LeapsInBounds.Proofs.BookRamseyGen
