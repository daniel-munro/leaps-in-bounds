module

public import LeapsInBounds.Proofs.BookRamseyGen.Merged
public import LeapsInBounds.Proofs.BookRamseyGen.TriB

/-!
# Book Ramsey cells: two structural filters for merged leaves (layer B)

A merged Farkas leaf may use the box `[0, 0]` for the variables that the following two facts force to vanish
(`zeroKey`, `zeroKey_sound`); every other variable keeps its default box `[0, upper]`.

* **Red triangles.** Every red triangle has degree sum at most `N + 2r + 1` (`tri_deg_le`), so the count of red
  triangles on classes `(a, b, c)` with a larger degree sum is zero.
* **Heavy red edges, `r = 2`.** If `d_u + d_v > b + 5r` and the red edge `uv` has exactly `r = 2` common red
  neighbours `c, d`, then `u, v, c, d` span a red `K_4` (`common_red_clique`): the degrees of `c` and `d` are at
  most `N + 2r + 1 - d_u - d_v`, and the four degrees sum to at most `N + 8` (`k4_deg`). If the profile has no
  such classes (with multiplicities), the count of red pairs of deficit `0` on classes `(a, b)` is zero.

The leaf check with this box is `fleafOk` in `Fast.lean`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

/-! ## Matrix side: red `K_4` for `r = 2` -/

section Matrix
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

/-- With `r = 2`, a red edge has no three distinct common red neighbours. -/
theorem pair_excl (h : Avoiding 2 b A) {u v x y z : Fin N} (huv : A u v = 1)
    (hx : A u x = 1 ∧ A v x = 1) (hy : A u y = 1 ∧ A v y = 1) (hz : A u z = 1 ∧ A v z = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hc := h.red_cap u v huv
  rw [← card_redCommon h u v] at hc
  have hsub : ({x, y, z} : Finset (Fin N)) ⊆ redCommon A u v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_redCommon.mpr hx
    · exact mem_redCommon.mpr hy
    · exact mem_redCommon.mpr hz
  have h3 : ({x, y, z} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

/-- With `r = 2`, the degrees of a red `K_4` sum to at most `N + 8`: a vertex outside is red to at most one of
its four vertices. -/
theorem k4_deg (h : Avoiding 2 b A) {a c d e : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ (N : ℤ) + 8 := by
  have hca := (h.symm c a).trans hac
  have hda := (h.symm d a).trans had
  have hea := (h.symm e a).trans hae
  have hdc := (h.symm d c).trans hcd
  have hec := (h.symm e c).trans hce
  have hed := (h.symm e d).trans hde
  have point (x : Fin N) : A a x + A c x + A d x + A e x ≤ 1 + 2 * ind {a, c, d, e} x := by
    have la := h.loopless a
    have lc := h.loopless c
    have ld := h.loopless d
    have le := h.loopless e
    have ba := h.binary a x
    have bc := h.binary c x
    have bd := h.binary d x
    have be := h.binary e x
    by_cases hx : x ∈ ({a, c, d, e} : Finset (Fin N))
    · have hi : ind {a, c, d, e} x = 1 := by simp only [ind, hx, ite_true]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · have hi : ind {a, c, d, e} x = 0 := by simp only [ind, hx, ite_false]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨xa, xc, xd, xe⟩ := hx
      have nac : ¬ (A a x = 1 ∧ A c x = 1) := fun hh =>
        pair_excl h hac ⟨had, hcd⟩ ⟨hae, hce⟩ hh (red_ne h hde) (Ne.symm xd) (Ne.symm xe)
      have nad : ¬ (A a x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h had ⟨hac, hdc⟩ ⟨hae, hde⟩ hh (red_ne h hce) (Ne.symm xc) (Ne.symm xe)
      have nae : ¬ (A a x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hae ⟨hac, hec⟩ ⟨had, hed⟩ hh (red_ne h hcd) (Ne.symm xc) (Ne.symm xd)
      have ncd : ¬ (A c x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h hcd ⟨hca, hda⟩ ⟨hce, hde⟩ hh (red_ne h hae) (Ne.symm xa) (Ne.symm xe)
      have nce : ¬ (A c x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hce ⟨hca, hea⟩ ⟨hcd, hed⟩ hh (red_ne h had) (Ne.symm xa) (Ne.symm xd)
      have nde : ¬ (A d x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hde ⟨hda, hea⟩ ⟨hdc, hec⟩ hh (red_ne h hac) (Ne.symm xa) (Ne.symm xc)
      clear xa xc xd xe la lc ld le
      rcases ba with ba | ba <;> rcases bc with bc | bc <;> rcases bd with bd | bd <;>
        rcases be with be | be <;> omega
  have hsum : deg A a + deg A c + deg A d + deg A e = ∑ x, (A a x + A c x + A d x + A e x) := by
    simp only [deg, Finset.sum_add_distrib]
  have hle : (∑ x, (A a x + A c x + A d x + A e x)) ≤ ∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x) :=
    Finset.sum_le_sum (fun x _ => point x)
  have hcard : (({a, c, d, e} : Finset (Fin N)).card : ℤ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have hr : (∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x)) = (N : ℤ) + 2 * (({a, c, d, e} : Finset (Fin N)).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
    simp
  omega

end Matrix

variable [Cell]
set_option linter.concreteInstances false

/-! ## The filtered box -/

/-- The degree of class `a`. -/
def Prof.dn (p : Prof) (a : ℕ) : ℕ := p.deg.getD a 0

/-- Some classes `c, d` of the profile can complete a heavy red pair of classes `(a, b)` to a red `K_4`. -/
def fitOk (p : Prof) (a b : ℕ) : Bool :=
  (List.range p.k).any (fun c => (List.range p.k).any (fun d =>
    decide (p.dn a + p.dn b + p.dn c ≤ Cell.N + 2 * CR + 1) &&
    decide (p.dn a + p.dn b + p.dn d ≤ Cell.N + 2 * CR + 1) &&
    decide (p.dn a + p.dn b + p.dn c + p.dn d ≤ Cell.N + 8) &&
    [a, b, c, d].all (fun x => decide ([a, b, c, d].count x ≤ p.h x))))

/-- The variables forced to vanish: red triangles of too large a degree sum, and (for `r = 2`) heavy red pairs
of deficit `0` without a `K_4` fit. -/
def zeroKey (p : Prof) (key : ℕ) : Bool :=
  if key % 3 = 2 then
    decide (key / 3 % 8 = 7) &&
      decide (Cell.N + 2 * CR + 1 <
        p.dn (key / 3 / 8 / 16 / 16) + p.dn (key / 3 / 8 / 16 % 16) + p.dn (key / 3 / 8 % 16))
  else if key % 3 = 1 then
    decide (key / 3 % 32 = 16) && decide (CR = 2) &&
      decide (CB + 5 * CR < p.dn (key / 3 / 16 / 2 / 16) + p.dn (key / 3 / 16 / 2 % 16)) &&
      !fitOk p (key / 3 / 16 / 2 / 16) (key / 3 / 16 / 2 % 16)
  else false

section Sound
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [LinearOrder V] in
/-- Among distinct vertices, at most `h x` have class `x`. -/
theorem count_classes {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (l : List V) (hnd : l.Nodup) (x : ℕ) :
    List.count x (l.map cl) ≤ p.h x := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine le_trans (card_le_card (fun u hu => ?_)) (class_le G F x)
  simp only [List.mem_toFinset, List.mem_filter, Function.comp, beq_iff_eq] at hu
  exact mem_filter.mpr ⟨mem_univ u, hu.2⟩

end Sound

/-! ## Soundness of the two filters -/

section Zero
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] {p : Prof} {cl : Fin Cell.N → ℕ}

theorem dn_cl (F : Fits G p cl) (u : Fin Cell.N) : p.dn (cl u) = G.degree u := by
  have h := F.hdeg u
  rw [degree_card] at h
  have h' : ((G.degree u : ℕ) : ℤ) = ((p.dn (cl u) : ℕ) : ℤ) := h
  exact_mod_cast h'.symm

omit [DecidableRel G.Adj] in
theorem adj_of_colN [DecidableRel G.Adj] {u v : Fin Cell.N} (h : colN G u v = 1) : G.Adj u v := by
  by_contra hh
  simp [colN, hh] at h

/-- No red triangle on classes whose degrees sum to more than `N + 2r + 1`. -/
theorem zeroY (F : Fits G p cl) (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1)) {a b c : ℕ}
    (h : Cell.N + 2 * CR + 1 < p.dn a + p.dn b + p.dn c) : NY G cl a b c 1 1 1 = 0 := by
  rw [NY, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨u, v, w⟩ - ⟨-, -, -, rfl, rfl, rfl, e1, e2, e3⟩
  have a1 := adj_of_colN G e1
  have a2 := adj_of_colN G e2
  have a3 := adj_of_colN G e3
  have Av := avoiding_cell G F.red F.blue
  have t := tri_deg_le Av hc ((graphMatrix_one_iff G u v).mpr a1) ((graphMatrix_one_iff G v w).mpr a3)
    ((graphMatrix_one_iff G w u).mpr a2.symm)
  rw [deg_gm, deg_gm, deg_gm] at t
  have du := dn_cl G F u
  have dv := dn_cl G F v
  have dw := dn_cl G F w
  simp only at h
  omega

/-- For `r = 2`: no red pair of deficit `0` on a heavy pair of classes without a `K_4` fit. -/
theorem zeroP (F : Fits G p cl) {a b : ℕ} (h2 : CR = 2) (hh : CB + 5 * CR < p.dn a + p.dn b)
    (hf : fitOk p a b = false) : NP G cl a b 1 0 = 0 := by
  rw [NP, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨u, v⟩ - ⟨ne, rfl, rfl, e, t⟩
  simp only at ne e t hh hf
  have adj := adj_of_colN G e
  have ht : tdef G u v = 0 := by
    have nn := tdef_nonneg G F.red F.blue u v
    simp only [tN] at t
    omega
  have hcr := (counts_red G ne adj).1
  rw [ht, cRR_card] at hcr
  have hcard : #(univ.filter (fun w => G.Adj u w ∧ G.Adj v w)) = 2 := by
    have : ((CR : ℕ) : ℤ) = 2 := by exact_mod_cast h2
    omega
  obtain ⟨c, d, hcd, hset⟩ := card_eq_two.mp hcard
  have hc' : c ∈ univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by rw [hset]; simp
  have hd' : d ∈ univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by rw [hset]; simp
  simp only [mem_filter, mem_univ, true_and] at hc' hd'
  have Av := avoiding_cell G F.red F.blue
  have du := dn_cl G F u
  have dv := dn_cl G F v
  have dc := dn_cl G F c
  have dd := dn_cl G F d
  have muv := (graphMatrix_one_iff G u v).mpr adj
  have muc := (graphMatrix_one_iff G u c).mpr hc'.1
  have mvc := (graphMatrix_one_iff G v c).mpr hc'.2
  have mud := (graphMatrix_one_iff G u d).mpr hd'.1
  have mvd := (graphMatrix_one_iff G v d).mpr hd'.2
  have heavy : (CB : ℤ) + 5 * (CR : ℤ) < deg (graphMatrix G) u + deg (graphMatrix G) v := by
    rw [deg_gm, deg_gm]
    omega
  obtain ⟨clique, dbound⟩ := common_red_clique Av muv heavy
  have mcd := clique c d muc mvc mud mvd hcd
  have bc := dbound c muc mvc
  have bd := dbound d mud mvd
  have e2 : (CR : ℤ) = 2 := by exact_mod_cast h2
  have Av2 : Avoiding 2 (CB : ℤ) (graphMatrix G) := e2 ▸ Av
  have k4 := k4_deg Av2 muv muc mud mvc mvd mcd
  rw [deg_gm, deg_gm, deg_gm] at bc bd
  rw [deg_gm, deg_gm, deg_gm, deg_gm] at k4
  have hnd : ([u, v, c, d] : List (Fin Cell.N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨ne, G.ne_of_adj hc'.1, G.ne_of_adj hd'.1⟩, ⟨G.ne_of_adj hc'.2, G.ne_of_adj hd'.2⟩, hcd, not_false⟩
  have fit : fitOk p (cl u) (cl v) = true := by
    unfold fitOk
    rw [List.any_eq_true]
    refine ⟨cl c, List.mem_range.mpr (F.hcl c), ?_⟩
    rw [List.any_eq_true]
    refine ⟨cl d, List.mem_range.mpr (F.hcl d), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    intro x _
    exact count_classes G F [u, v, c, d] hnd x
  rw [fit] at hf
  exact absurd hf (by decide)

/-- The variables of `zeroKey` count nothing. -/
theorem zeroKey_sound (F : Fits G p cl) (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1))
    (key : ℕ) (h : zeroKey p key = true) : cnt G p cl key = 0 := by
  unfold zeroKey at h
  split_ifs at h with k2 k1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e : cnt G p cl key = NY G cl (key / 3 / 8 / 16 / 16) (key / 3 / 8 / 16 % 16) (key / 3 / 8 % 16)
        (key / 3 / 4 % 2) (key / 3 / 2 % 2) (key / 3 % 2) := by
      simp [cnt, k2]
    rw [e, show key / 3 / 4 % 2 = 1 by omega, show key / 3 / 2 % 2 = 1 by omega, show key / 3 % 2 = 1 by omega,
      zeroY G F hc h.2]
    rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have e : cnt G p cl key = NP G cl (key / 3 / 16 / 2 / 16) (key / 3 / 16 / 2 % 16) (key / 3 / 16 % 2)
        (key / 3 % 16) := by
      simp [cnt, k1]
    rw [e, show key / 3 / 16 % 2 = 1 by omega, show key / 3 % 16 = 0 by omega, zeroP G F h.1.1.2 h.1.2 h.2]
    rfl

end Zero

/-! ## Supports and tag numbers -/

/-- The profile of a support (its degrees) with given class sizes. -/
def supProf (sup sz : List ℕ) : Prof := ⟨sup, sz, sup.map (fun _ => none)⟩

omit [Cell] in
theorem present_map : ∀ vals hv : List ℕ,
    (present vals hv).map (fun i => (vals.getD i 0, hv.getD i 0)) = present2 vals hv
  | [], hv => by simp [present, present2]
  | d :: vals, [] => by simp [present, present2]
  | d :: vals, k :: hv => by
    have ih := present_map vals hv
    unfold present at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, present2]
    have e1 : ((fun i => decide (0 < (k :: hv).getD i 0)) ∘ Nat.succ) = (fun i => decide (0 < hv.getD i 0)) := by
      funext i
      simp
    rw [e1]
    cases k with
    | zero => simpa [Function.comp_def] using ih
    | succ k => simpa [Function.comp_def, Nat.beq] using ih

omit [Cell] in
theorem profOf_present2 (vals hv : List ℕ) :
    profOf vals hv = supProf ((present2 vals hv).map Prod.fst) ((present2 vals hv).map Prod.snd) := by
  rw [← present_map]
  simp [profOf, supProf, Function.comp_def]

/-- Tags as numbers: the family is `c % 8`, the arguments are the digits of `c / 8` (evaluated first). -/
def tagOf (c : ℕ) : Tag :=
  forceNat (c / 8) (fun x =>
    if c % 8 = 0 then .size x
    else if c % 8 = 1 then forceNat (x / 16) (fun a => forceNat (x % 16) (fun b => .pairs a b))
    else if c % 8 = 2 then forceNat (x / 16) (fun a => forceNat (x % 16) (fun b => .red a b))
    else if c % 8 = 3 then .rho x
    else if c % 8 = 4 then
      forceNat (x / 1024) (fun a => forceNat (x / 64 % 16) (fun b => forceNat (x / 2 % 2) (fun e1 =>
        forceNat (x / 4 % 16) (fun d => forceNat (x % 2) (fun e2 => .wedge a b e1 d e2)))))
    else if c % 8 = 5 then
      forceNat (x / 128) (fun a => forceNat (x / 8 % 16) (fun b => forceNat (x / 4 % 2) (fun e =>
        forceNat (x / 2 % 2) (fun e1 => forceNat (x % 2) (fun e2 => .page a b e e1 e2)))))
    else forceNat (x / 256) (fun a => forceNat (x / 16 % 16) (fun b => forceNat (x % 16) (fun d =>
      .triples a b d))))

end LeapsInBounds.Proofs.BookRamseyGen
