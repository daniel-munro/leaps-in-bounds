module

public import LeapsInBounds.Proofs.BookRamseyGen.Fit

/-!
# Book Ramsey cells: refined classes (degree, row deficit)

For two histograms the degree classes are too coarse; a vertex's class is then its degree together with its row
deficit `rho_u`. The class sizes are not known in advance: they are one of finitely many vectors, cut out by the
class totals and by the budget `∑_u rho_u = ∑_u f(d_u)` (`rhoAct_total`), and each vector has its own certificate.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

section Budget
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The budget: summing the row deficits turns every cross term into a per-vertex term. -/
theorem rhoAct_total : ∑ u, rhoAct G u = ∑ u, ((CR : ℤ) * degR G u +
    (2 * degR G u + CB + 2 - Fintype.card V) * ((Fintype.card V : ℤ) - 1 - degR G u) -
    degR G u * (degR G u - 1)) := by
  simp only [rhoAct_formula, sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ u, ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
      ∑ u, (2 * degR G u + CB + 2 - Fintype.card V) * ((Fintype.card V : ℤ) - 1 - degR G u) := by
    have e : ∀ u v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) =
        ab G u v * (degR G u + CB + 2 - Fintype.card V) + ab G u v * degR G v := by intros; ring
    simp only [e, sum_add_distrib]
    rw [sum_comm (f := fun u v => ab G u v * degR G v)]
    simp only [← sum_mul]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [show ∑ x, ab G x u = ∑ x, ab G u x from sum_congr rfl (fun x _ => ab_symm G x u), sum_ab]
    ring
  have h2 : ∑ u, ∑ w, ar G u w * (degR G w - 1) = ∑ w, degR G w * (degR G w - 1) := by
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← sum_mul, show ∑ x, ar G x w = degR G w from sum_congr rfl (fun x _ => ar_symm G x w)]
  rw [h1, h2, ← sum_add_distrib, ← sum_sub_distrib]

end Budget

/-- The budget function of the cell: `f(d) = CR d + (2 d + CB + 2 - N)(N - 1 - d) - d (d - 1)`. -/
def fZ (d : ℤ) : ℤ := (CR : ℤ) * d + (2 * d + CB + 2 - NV) * (NV - 1 - d) - d * (d - 1)

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem rhoAct_totalN : ∑ u, rhoAct G u = ∑ u, fZ (G.degree u) := by
  rw [rhoAct_total]
  apply sum_congr rfl; intro u _
  rw [degree_card]; simp only [fZ, NV, Fintype.card_fin]

/-- The refined key of a vertex: degree and row deficit. -/
def keyOf (u : Fin Cell.N) : ℕ × ℕ := (G.degree u, (rhoAct G u).toNat)

def cntK (k : ℕ × ℕ) : ℕ := #(univ.filter (fun u => keyOf G u = k))

/-- The refined classes (degree, deficit, size) of the keys in `K` that occur. -/
def vecOf (K : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (K.filter (fun k => 0 < cntK G k)).map (fun k => (k.1, k.2, cntK G k))

/-- The profile of refined classes: degrees, sizes, and fixed deficits. -/
def refProf (vec : List (ℕ × ℕ × ℕ)) : Prof :=
  ⟨vec.map (·.1), vec.map (·.2.2), vec.map (fun x => some x.2.1)⟩

def refKeys (vec : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := vec.map (fun x => (x.1, x.2.1))

def clRef (vec : List (ℕ × ℕ × ℕ)) (u : Fin Cell.N) : ℕ := (refKeys vec).idxOf (keyOf G u)

theorem refKeys_vecOf (K : List (ℕ × ℕ)) : refKeys (vecOf G K) = K.filter (fun k => 0 < cntK G k) := by
  simp [refKeys, vecOf, Function.comp_def]

theorem rhoAct_nonneg (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u : Fin Cell.N) : 0 ≤ rhoAct G u :=
  sum_nonneg (fun v _ => tdef_nonneg G red blue u v)

theorem fits_ref (K : List (ℕ × ℕ)) (hK : K.Nodup) (hmem : ∀ u, keyOf G u ∈ K) (hlen : K.length ≤ 15)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    Fits G (refProf (vecOf G K)) (clRef G (vecOf G K)) := by
  set L := K.filter (fun k => 0 < cntK G k) with hL
  have keys : refKeys (vecOf G K) = L := refKeys_vecOf G K
  have nd : L.Nodup := hK.filter _
  have lenv : (vecOf G K).length = L.length := by simp [vecOf, L]
  have hk : (refProf (vecOf G K)).k = L.length := by simp [refProf, Prof.k, lenv]
  have memL : ∀ u, keyOf G u ∈ L := by
    intro u
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨hmem u, card_pos.mpr ⟨u, by simp⟩⟩
  have hcl : ∀ v, clRef G (vecOf G K) v < (refProf (vecOf G K)).k := by
    intro v; rw [hk, clRef, keys]; exact List.idxOf_lt_length_iff.mpr (memL v)
  have getv : ∀ b (hb : b < L.length), (vecOf G K)[b]'(lenv ▸ hb) = (L[b].1, L[b].2, cntK G L[b]) := by
    intro b hb; simp [vecOf, L]
  have clL : ∀ v, clRef G (vecOf G K) v = L.idxOf (keyOf G v) := by intro v; rw [clRef, keys]
  have keyAt : ∀ v, L[L.idxOf (keyOf G v)]'(List.idxOf_lt_length_iff.mpr (memL v)) = keyOf G v :=
    fun v => List.getElem_idxOf _
  refine ⟨by rw [hk]; exact (List.length_filter_le _ _).trans hlen, hcl, ?_, ?_, by simp [NV], red, blue, ?_⟩
  · intro b hb
    rw [hk] at hb
    have iff : ∀ v, clRef G (vecOf G K) v = b ↔ keyOf G v = L[b] := by
      intro v; rw [clL]
      constructor
      · intro h; subst h; exact (keyAt v).symm
      · intro h; rw [h]; exact nd.idxOf_getElem b hb
    rw [filter_congr (fun v _ => iff v)]
    simp only [Prof.h, refProf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
      (lenv ▸ hb : b < (vecOf G K).length), Option.map_some, Option.getD_some, getv b hb]
    rfl
  · intro u
    have hu : L.idxOf (keyOf G u) < (vecOf G K).length := lenv ▸ List.idxOf_lt_length_iff.mpr (memL u)
    rw [degree_card, Prof.d, clL]
    simp only [refProf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu,
      Option.map_some, Option.getD_some, getv _ (lenv ▸ hu), keyAt]
    rfl
  · intro u r h
    have hu : L.idxOf (keyOf G u) < (vecOf G K).length := lenv ▸ List.idxOf_lt_length_iff.mpr (memL u)
    rw [Prof.r, clL] at h
    simp only [refProf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu,
      Option.map_some, Option.getD_some, getv _ (lenv ▸ hu), keyAt, Option.some.injEq] at h
    rw [← h, keyOf]; simp only
    exact (Int.toNat_of_nonneg (rhoAct_nonneg G red blue u)).symm

/-- A table of refined size vectors with checked certificates rules out every graph whose vector is listed. -/
theorem refined_close (table : List (List (ℕ × ℕ × ℕ) × Cert))
    (hok : ∀ x ∈ table, certOk (refProf x.1) [] x.2 = true) (K : List (ℕ × ℕ)) (hK : K.Nodup)
    (hmem : ∀ u, keyOf G u ∈ K) (hlen : K.length ≤ 15)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hin : vecOf G K ∈ table.map Prod.fst) : False := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp hin
  have ok := hok x hx
  rw [e] at ok
  exact cert_rules_out G (fits_ref G K hK hmem hlen red blue) ok

/-- Keys of the base profile: every vertex's (degree, deficit) is among those of the admissible base states. -/
theorem key_mem (vals hv : List ℕ) (K : List (ℕ × ℕ))
    (hdec : ∀ a < (profOf vals hv).k, ∀ s ∈ (profOf vals hv).states a,
      ((profOf vals hv).deg.getD a 0, ((profOf vals hv).rho a s).toNat) ∈ K)
    (F : Fits G (profOf vals hv) (clOf G vals hv)) (u : Fin Cell.N) : keyOf G u ∈ K := by
  have e := rhoAct_eq_prof G (profOf vals hv) (clOf G vals hv) F.hcl F.hsz F.hdeg F.hN u
  have hd := F.hdeg u
  rw [degree_card, Prof.d] at hd
  have hd' : G.degree u = (profOf vals hv).deg.getD (clOf G vals hv u) 0 := by exact_mod_cast hd
  rw [keyOf, hd', e]
  exact hdec _ (F.hcl u) _ (stOf_mem_states G F u)

/-- Sums over vertices regroup by key. -/
theorem sum_key (K : List (ℕ × ℕ)) (hK : K.Nodup) (hmem : ∀ u, keyOf G u ∈ K) (g : ℕ × ℕ → ℤ) :
    ∑ u, g (keyOf G u) = (K.map (fun k => g k * cntK G k)).sum := by
  rw [← List.sum_toFinset _ hK,
    ← sum_fiberwise_of_maps_to (g := keyOf G) (t := K.toFinset) (fun u _ => List.mem_toFinset.mpr (hmem u))]
  apply sum_congr rfl; intro k _
  rw [sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const, cntK, nsmul_eq_mul, mul_comm]

end LeapsInBounds.Proofs.BookRamseyGen
