module

public import LeapsInBounds.Proofs.BookRamseyGen.RefGen

/-!
# Book Ramsey cells: merged leaves and parametric certificate families

**Merged leaves.** The counts are invariant under the symmetries of their keys (a pair `(a, b)` read backwards, a
triple with its vertices permuted), so every key of a row may be replaced by the least key of its orbit before the
coefficients are merged. A merged leaf therefore needs no `psym` / `ysym` multipliers (`mleafOk`, `mcertOk`).

**Families.** One leaf whose multipliers are integer polynomials in the class sizes closes a whole group of
histograms: the polynomials are evaluated at a histogram (`evalParam`) and the resulting explicit leaf is checked
as usual, once per histogram of the group (`noHist_of_param`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The least key of the symmetry orbit of `key`. -/
def canonKey (key : ℕ) : ℕ :=
  if key % 3 = 1 then
    if key / 3 / 16 / 2 % 16 < key / 3 / 16 / 2 / 16 ∧ key / 3 / 16 / 2 / 16 < 16 then
      keyP (key / 3 / 16 / 2 % 16) (key / 3 / 16 / 2 / 16) (key / 3 / 16 % 2) (key / 3 % 16)
    else key
  else if key % 3 = 2 then
    if key / 3 / 8 / 16 / 16 < 16 then
      min key (min
        (keyY (key / 3 / 8 / 16 % 16) (key / 3 / 8 / 16 / 16) (key / 3 / 8 % 16)
          (key / 3 / 4 % 2) (key / 3 % 2) (key / 3 / 2 % 2)) (min
        (keyY (key / 3 / 8 / 16 / 16) (key / 3 / 8 % 16) (key / 3 / 8 / 16 % 16)
          (key / 3 / 2 % 2) (key / 3 / 4 % 2) (key / 3 % 2)) (min
        (keyY (key / 3 / 8 / 16 % 16) (key / 3 / 8 % 16) (key / 3 / 8 / 16 / 16)
          (key / 3 % 2) (key / 3 / 4 % 2) (key / 3 / 2 % 2)) (min
        (keyY (key / 3 / 8 % 16) (key / 3 / 8 / 16 / 16) (key / 3 / 8 / 16 % 16)
          (key / 3 / 2 % 2) (key / 3 % 2) (key / 3 / 4 % 2))
        (keyY (key / 3 / 8 % 16) (key / 3 / 8 / 16 % 16) (key / 3 / 8 / 16 / 16)
          (key / 3 % 2) (key / 3 / 2 % 2) (key / 3 / 4 % 2))))))
    else key
  else key

omit [Cell] in
theorem min_ind {P : ℕ → Prop} {x y : ℕ} (hx : P x) (hy : P y) : P (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [LinearOrder V] in
/-- The count of a key equals the count of its orbit representative. -/
theorem cnt_canon (p : Prof) (cl : V → ℕ) (key : ℕ) : cnt G p cl (canonKey key) = cnt G p cl key := by
  unfold canonKey
  have m2 : ∀ x : ℕ, x % 2 < 2 := fun x => Nat.mod_lt _ (by norm_num)
  have m16 : ∀ x : ℕ, x % 16 < 16 := fun x => Nat.mod_lt _ (by norm_num)
  split_ifs with h1 h2 h3 h4
  · have hk : cnt G p cl key = NP G cl (key / 3 / 16 / 2 / 16) (key / 3 / 16 / 2 % 16) (key / 3 / 16 % 2)
        (key / 3 % 16) := by
      simp [cnt, h1]
    rw [cnt_keyP G p cl h2.2 (m2 _) (m16 _), hk, NP_symm]
  · rfl
  · have hk : cnt G p cl key = NY G cl (key / 3 / 8 / 16 / 16) (key / 3 / 8 / 16 % 16) (key / 3 / 8 % 16)
        (key / 3 / 4 % 2) (key / 3 / 2 % 2) (key / 3 % 2) := by
      simp [cnt, h3]
    have s12 := NY_swap12 G cl
    have s23 := NY_swap23 G cl
    have mi : ∀ x y : ℕ, cnt G p cl x = cnt G p cl key → cnt G p cl y = cnt G p cl key →
        cnt G p cl (min x y) = cnt G p cl key :=
      fun x y hx hy => min_ind (P := fun k => cnt G p cl k = cnt G p cl key) hx hy
    refine mi _ _ rfl (mi _ _ ?_ (mi _ _ ?_ (mi _ _ ?_ (mi _ _ ?_ ?_))))
    · rw [cnt_keyY G p cl h4 (m16 _) (m2 _) (m2 _) (m2 _), hk]
      rw [s12]
    · rw [cnt_keyY G p cl (m16 _) (m16 _) (m2 _) (m2 _) (m2 _), hk]
      rw [s23]
    · rw [cnt_keyY G p cl (m16 _) h4 (m2 _) (m2 _) (m2 _), hk]
      rw [s23, s12]
    · rw [cnt_keyY G p cl h4 (m16 _) (m2 _) (m2 _) (m2 _), hk]
      rw [s12, s23]
    · rw [cnt_keyY G p cl (m16 _) h4 (m2 _) (m2 _) (m2 _), hk]
      rw [s12, s23, s12]
  · rfl
  · rfl

omit [LinearOrder V] in
theorem lval_canon (p : Prof) (cl : V → ℕ) (l : List (ℕ × ℤ)) :
    lval (cnt G p cl) (l.map (fun kc => (canonKey kc.1, kc.2))) = lval (cnt G p cl) l := by
  simp only [lval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro kc _
  simp only [Function.comp, cnt_canon]

end Graph

/-- A merged Farkas leaf: as `leafOk`, with every key replaced by its orbit representative. -/
def mleafOk (p : Prof) (bs : Bounds) (ys : List (Tag × Int)) : Bool :=
  let rowsL := ys.map (fun ty =>
    (msortF 20 ((p.row ty.1).1.map (fun kc => (canonKey kc.1, kc.2)))).map (fun kc => (kc.1, ty.2 * kc.2)))
  let cs := mergeKeys (mergeAll 30 rowsL)
  let rhs := sumAll 30 (ys.map (fun ty => ty.2 * (p.row ty.1).2))
  let lhs := sumAll 30 (cs.map (fun kc =>
    let bx := boxOf p bs kc.1
    max (kc.2 * (bx.1 : Int)) (kc.2 * (bx.2 : Int))))
  ys.all (fun ty => p.tagOk ty.1) && decide (lhs < rhs)

/-- A certificate tree whose leaves are merged leaves. -/
def mcertOk (p : Prof) : Bounds → Cert → Bool
  | bs, .leaf ys => mleafOk p bs ys
  | bs, .split key s le ge =>
      let bx := boxOf p bs key
      mcertOk p ((key, bx.1, min bx.2 s) :: bs) le && mcertOk p ((key, max bx.1 (s + 1), bx.2) :: bs) ge
  | bs, .empty => bs.any (fun x => decide (x.2.2 < x.2.1))

section Sound
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mleaf_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {bs : Bounds} (hv : Valid G p cl bs)
    {ys : List (Tag × ℤ)} (h : mleafOk p bs ys = true) : False := by
  unfold mleafOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hlt⟩ := h
  rw [sumAll_eq, sumAll_eq] at hlt
  set rowsL := ys.map (fun ty =>
    (msortF 20 ((p.row ty.1).1.map (fun kc => (canonKey kc.1, kc.2)))).map (fun kc => (kc.1, ty.2 * kc.2)))
    with hrows
  have rhs : (ys.map (fun ty => ty.2 * (p.row ty.1).2)).sum =
      lval (cnt G p cl) (mergeKeys (mergeAll 30 rowsL)) := by
    rw [mergeKeys_lval, lval_perm (cnt G p cl) (mergeAll_perm 30 rowsL), lval_flatten, hrows, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ty hty
    simp only [Function.comp]
    rw [lval_scale, lval_perm (cnt G p cl) (msortF_perm 20 _), lval_canon, ← row_sound G F ty.1 (hok ty hty)]
    rfl
  rw [rhs] at hlt
  have le : lval (cnt G p cl) (mergeKeys (mergeAll 30 rowsL)) ≤ ((mergeKeys (mergeAll 30 rowsL)).map (fun kc =>
      max (kc.2 * ((boxOf p bs kc.1).1 : ℤ)) (kc.2 * ((boxOf p bs kc.1).2 : ℤ)))).sum := by
    unfold lval
    apply List.sum_le_sum
    intro kc _
    obtain ⟨b1, b2⟩ := box_valid G F hv kc.1
    rcases le_total 0 kc.2 with hc | hc
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left b2 hc)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left b1 hc)
  exact absurd hlt (not_lt.mpr le)

theorem mcert_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) :
    ∀ (c : Cert) (bs : Bounds), Valid G p cl bs → mcertOk p bs c = true → False
  | .leaf _, _, hv, h => mleaf_sound G F hv h
  | .split key s le ge, bs, hv, h => by
    simp only [mcertOk, Bool.and_eq_true] at h
    obtain ⟨b1, b2⟩ := box_valid G F hv key
    by_cases hs : cnt G p cl key ≤ s
    · refine mcert_sound F le _ ?_ h.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [Nat.cast_min]; exact ⟨b1, le_min b2 hs⟩
      · exact hv x hx
    · refine mcert_sound F ge _ ?_ h.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [Nat.cast_max]
        refine ⟨max_le b1 (by push_cast; omega), b2⟩
      · exact hv x hx
  | .empty, bs, hv, h => by
    simp only [mcertOk, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx, hlt⟩ := h
    have := hv x hx
    omega

theorem mcert_rules_out {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {c : Cert} (h : mcertOk p [] c = true) :
    False :=
  mcert_sound G F c [] (by simp [Valid]) h

end Sound

theorem noHist_of_mcert (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) {c : Cert}
    (hc : mcertOk (profOf vals hv) [] c = true) : NoHist vals hv :=
  fun G _ red blue hdeg hcount => mcert_rules_out G (fits_profOf G vals hv hnd hlen red blue hdeg hcount) hc

/-- A family of merged certificates, checked on every histogram of a group. -/
theorem noHist_of_mfamily {vals : List ℕ} (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (fam : List ℕ → Cert)
    (group : List (List ℕ)) (hc : group.all (fun hv => mcertOk (profOf vals hv) [] (fam hv)) = true) :
    ∀ hv ∈ group, NoHist vals hv :=
  fun hv h => noHist_of_mcert vals hv hnd hlen (List.all_eq_true.mp hc hv h)

/-- A histogram whose refined size vectors all have checked merged certificates is impossible. -/
theorem ref_noHist_m (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (KG : List KGroup)
    (table : List (List (ℕ × ℕ × ℕ) × Cert))
    (hc : refCheck vals hv KG (fun v => (table.map Prod.fst).contains v) = true)
    (hok : ∀ x ∈ table, mcertOk (refProf x.1) [] x.2 = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨vec, hmem, F⟩ := ref_fits G vals hv hnd hlen KG _ hc red blue hdeg hcount
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
  exact mcert_rules_out G F (hok x hx)

/-- A histogram whose refined size vectors are all closed by one family of merged certificates is impossible. -/
theorem ref_noHist_fam (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (KG : List KGroup)
    (fam : List (ℕ × ℕ × ℕ) → Cert)
    (hc : refCheck vals hv KG (fun v => mcertOk (refProf v) [] (fam v)) = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨vec, h, F⟩ := ref_fits G vals hv hnd hlen KG _ hc red blue hdeg hcount
  exact mcert_rules_out G F h

theorem mtable_nil : ∀ x ∈ ([] : List (List (ℕ × ℕ × ℕ) × Cert)), mcertOk (refProf x.1) [] x.2 = true := by simp

theorem mtable_cons {vec : List (ℕ × ℕ × ℕ)} {c : Cert} {l : List (List (ℕ × ℕ × ℕ) × Cert)}
    (h1 : mcertOk (refProf vec) [] c = true) (h2 : ∀ x ∈ l, mcertOk (refProf x.1) [] x.2 = true) :
    ∀ x ∈ (vec, c) :: l, mcertOk (refProf x.1) [] x.2 = true := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact h2 x hx

/-! ## Parametric leaves -/

/-- `∏ x_i ^ e_i`. -/
def monoVal : List ℕ → List ℕ → ℤ
  | x :: xs, e :: es => (x : ℤ) ^ e * monoVal xs es
  | _, _ => 1

/-- The values of the monomials, each evaluated once. -/
def monoVals (xs : List ℕ) : List (List ℕ) → List ℤ
  | [] => []
  | e :: es => forceInt (monoVal xs e) (fun v => v :: monoVals xs es)

/-- A polynomial as a list of `(monomial index, coefficient)`. -/
def polyVal (mv : List ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (j, c) :: rest => c * mv.getD j 0 + polyVal mv rest

/-- The explicit multipliers of a parametric leaf; rows with multiplier zero are dropped. -/
def evalRows (mv : List ℤ) : List (Tag × List (ℕ × ℤ)) → List (Tag × ℤ)
  | [] => []
  | (t, poly) :: rest =>
      forceInt (polyVal mv poly) (fun v => if v = 0 then evalRows mv rest else (t, v) :: evalRows mv rest)

/-- The sizes of the classes of a histogram (its positive entries, in order). -/
def sizesOf (hv : List ℕ) : List ℕ := hv.filter (fun x => 0 < x)

/-- A parametric leaf evaluated at a histogram: the multipliers are polynomials in the class sizes. -/
def evalParam (monos : List (List ℕ)) (rows : List (Tag × List (ℕ × ℤ))) (hv : List ℕ) : Cert :=
  .leaf (evalRows (monoVals (sizesOf hv) monos) rows)

/-- A family for refined size vectors: a vector listed in `singles` takes its own certificate; otherwise the
parametric leaf of its key set `(degree, deficit), …` is evaluated at its class sizes. -/
def refFam (params : List (List (ℕ × ℕ) × List (List ℕ) × List (Tag × List (ℕ × ℤ))))
    (singles : List (List (ℕ × ℕ × ℕ) × Cert)) (vec : List (ℕ × ℕ × ℕ)) : Cert :=
  match singles.find? (fun x => x.1 == vec) with
  | some x => x.2
  | none =>
    match params.find? (fun x => x.1 == vec.map (fun t => (t.1, t.2.1))) with
    | some x => .leaf (evalRows (monoVals (vec.map (fun t => t.2.2)) x.2.1) x.2.2)
    | none => .empty

/-- One parametric merged leaf closes every histogram of its group. -/
theorem noHist_of_param {vals : List ℕ} (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (monos : List (List ℕ))
    (rows : List (Tag × List (ℕ × ℤ))) (group : List (List ℕ))
    (hc : group.all (fun hv => mcertOk (profOf vals hv) [] (evalParam monos rows hv)) = true) :
    ∀ hv ∈ group, NoHist vals hv :=
  noHist_of_mfamily hnd hlen (evalParam monos rows) group hc

end LeapsInBounds.Proofs.BookRamseyGen
