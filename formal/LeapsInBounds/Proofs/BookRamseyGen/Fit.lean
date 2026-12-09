module

public import LeapsInBounds.Proofs.BookRamseyGen.Checker
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Book Ramsey cells: a graph fits the profile of its degree histogram

A histogram is a vector over a list `vals` of distinct degrees (the degree window of the cell); the classes of the
profile are the degrees with a positive count, in the order of `vals`, and a vertex's class is the index of its
degree. A checked certificate for that profile then rules the histogram out (`noHist_of_cert`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- Indices `i < vals.length` with a positive count. -/
def present (vals hv : List ℕ) : List ℕ := (List.range vals.length).filter (fun i => 0 < hv.getD i 0)

/-- The profile of a degree histogram over `vals` (classes = degrees with positive count, deficits free). -/
def profOf (vals hv : List ℕ) : Prof :=
  ⟨(present vals hv).map (fun i => vals.getD i 0), (present vals hv).map (fun i => hv.getD i 0),
    (present vals hv).map (fun _ => none)⟩

omit [Cell] in
theorem present_nodup (vals hv : List ℕ) : (present vals hv).Nodup := List.nodup_range.filter _

omit [Cell] in
theorem present_lt (vals hv : List ℕ) {i : ℕ} (h : i ∈ present vals hv) : i < vals.length := by
  simp only [present, List.mem_filter, List.mem_range] at h; exact h.1

omit [Cell] in
theorem profOf_deg_nodup (vals hv : List ℕ) (hnd : vals.Nodup) : (profOf vals hv).deg.Nodup := by
  refine (present_nodup vals hv).map_on ?_
  intro i hi j hj h
  have hi' := present_lt vals hv hi
  have hj' := present_lt vals hv hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.getD_some] at h
  exact (hnd.getElem_inj_iff).mp h

omit [Cell] in
theorem profOf_k (vals hv : List ℕ) : (profOf vals hv).k = (present vals hv).length := by
  simp [profOf, Prof.k]

omit [Cell] in
theorem present_length (vals hv : List ℕ) : (present vals hv).length ≤ vals.length :=
  (List.length_filter_le _ _).trans (by simp)

omit [Cell] in
theorem degree_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    degR G u = (G.degree u : ℤ) := by
  rw [degR_card, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- The class of a vertex: the index of its degree among the present degrees. -/
def clOf (vals hv : List ℕ) (u : Fin Cell.N) : ℕ := (profOf vals hv).deg.idxOf (G.degree u)

theorem fits_profOf (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (hdeg : ∀ u, G.degree u ∈ vals)
    (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) :
    Fits G (profOf vals hv) (clOf G vals hv) := by
  have nd := profOf_deg_nodup vals hv hnd
  -- every degree is present
  have mem : ∀ u, G.degree u ∈ (profOf vals hv).deg := by
    intro u
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hdeg u)
    simp only [profOf, List.mem_map]
    refine ⟨i, ?_, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]⟩
    simp only [present, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨hi, ?_⟩
    rw [← hcount _ hi]
    exact card_pos.mpr ⟨u, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]⟩
  have hcl : ∀ v, clOf G vals hv v < (profOf vals hv).k := fun v => List.idxOf_lt_length_iff.mpr (mem v)
  -- the class of `v` is `b` iff the degree of `v` is the `b`-th present degree
  have iff : ∀ v (b : ℕ) (hb : b < (profOf vals hv).deg.length),
      clOf G vals hv v = b ↔ G.degree v = (profOf vals hv).deg[b] := by
    intro v b hb
    constructor
    · intro h; subst h; exact (List.getElem_idxOf (hcl v)).symm
    · intro h; rw [clOf, h]; exact nd.idxOf_getElem b hb
  refine ⟨?_, hcl, ?_, ?_, by simp [NV], red, blue, ?_⟩
  · rw [profOf_k]; have := present_length vals hv; omega
  · intro b hb
    have hb' : b < (profOf vals hv).deg.length := hb
    rw [filter_congr (fun v _ => iff v b hb')]
    have hbp : b < (present vals hv).length := by simpa [profOf] using hb'
    have e : (profOf vals hv).deg[b] = vals.getD (present vals hv)[b] 0 := by simp [profOf]
    have hi : (present vals hv)[b] < vals.length := present_lt vals hv (List.getElem_mem hbp)
    rw [e, hcount _ hi]
    simp [Prof.h, profOf, List.getD_eq_getElem?_getD, hbp]
  · intro u
    have hu : (profOf vals hv).deg.idxOf (G.degree u) < (profOf vals hv).deg.length := hcl u
    rw [degree_card, Prof.d, clOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some,
      List.getElem_idxOf]
  · intro u r h
    rw [Prof.r, List.getD_eq_getElem?_getD] at h
    simp only [profOf, List.getElem?_map] at h
    have key : ∀ (o : Option ℕ), (o.map (fun _ => (none : Option ℕ))).getD none ≠ some r := by
      intro o; cases o <;> simp
    exact absurd h (key _)

/-- No graph of the cell (no red `B_m`, no blue `B_n`) has degree histogram `hv` over `vals`. -/
def NoHist (vals hv : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj], ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m →
    ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n → (∀ u, G.degree u ∈ vals) →
    (∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) → False

theorem noHist_of_cert (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) {c : Cert}
    (hc : certOk (profOf vals hv) [] c = true) : NoHist vals hv :=
  fun G _ red blue hdeg hcount => cert_rules_out G (fits_profOf G vals hv hnd hlen red blue hdeg hcount) hc

/-! ## Chaining lemmas for generated data -/

theorem noHist_nil {vals : List ℕ} : ∀ x ∈ ([] : List (List ℕ)), NoHist vals x := by simp

theorem noHist_cons {vals hv : List ℕ} {l : List (List ℕ)} (h1 : NoHist vals hv) (h2 : ∀ x ∈ l, NoHist vals x) :
    ∀ x ∈ hv :: l, NoHist vals x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact h2 x hx

/-- A certificate family: one function from histograms to certificates (for instance multipliers that are
polynomials in the class sizes), checked on every histogram of a group. -/
theorem noHist_of_family {vals : List ℕ} (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (fam : List ℕ → Cert)
    (group : List (List ℕ)) (hc : group.all (fun hv => certOk (profOf vals hv) [] (fam hv)) = true) :
    ∀ hv ∈ group, NoHist vals hv :=
  fun hv h => noHist_of_cert vals hv hnd hlen (List.all_eq_true.mp hc hv h)

theorem noHist_append {vals : List ℕ} {l1 l2 : List (List ℕ)} (h1 : ∀ x ∈ l1, NoHist vals x)
    (h2 : ∀ x ∈ l2, NoHist vals x) : ∀ x ∈ l1 ++ l2, NoHist vals x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- The histograms may be closed in any grouping: it suffices that the closed ones cover the list. -/
theorem noHist_of_cover {vals : List ℕ} (hists covered : List (List ℕ)) (h1 : ∀ x ∈ covered, NoHist vals x)
    (hsub : hists.all (fun x => covered.contains x) = true) : ∀ x ∈ hists, NoHist vals x := by
  intro x hx
  have := List.all_eq_true.mp hsub x hx
  exact h1 x (List.contains_iff_mem.mp this)

end LeapsInBounds.Proofs.BookRamseyGen
