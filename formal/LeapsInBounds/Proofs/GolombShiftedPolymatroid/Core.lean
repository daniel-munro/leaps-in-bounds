namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core

/-!
# Shifted-Rank Small-Difference Polymatroid Hierarchy for Finite Golomb Rulers

This module formalizes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, zero external
dependencies) the general **Shifted-Rank Small-Difference Polymatroid Tree Verifier**
(`checkTree`) and its soundness theorem (`golombGapLowerBound_of_checkTree`).

At each node `(d, fgVec, ex)` of the branch-and-cut proof tree:
- Every unfixed adjacent gap `k` (`fgGet fgVec k = 0`) satisfies `d <= g k`.
- Every fixed adjacent gap `k` (`fgGet fgVec k = v > 0`) satisfies `g k = v` and `1 <= v < d`.
- Every excluded difference `x in ex` satisfies `pairVal g i j != x` for all `0 <= i < j < n`.
- Consequently, the set `P_free` of unfixed index pairs maps injectively into
  `N_{>= 1} \ (ex U V_fixed)`, so any subset `P subseteq P_free` satisfies the shifted-rank
  polymatroid inequality `sum_{(i,j) in P} pairVal g i j >= Phi_E(|P|)`.
-/

/-- Contiguous gap sum `g i + g (i + 1) + ... + g (i + len - 1)`. -/
def gapSum (g : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, len + 1 => g i + gapSum g (i + 1) len

/-- Pairwise mark difference `a_j - a_i = sum_{k=i}^{j-1} g k` for `i < j`. -/
def pairVal (g : Nat → Nat) (i j : Nat) : Nat :=
  gapSum g i (j - i)

/-- Predicate asserting that `g(0), ..., g(n - 2)` are the adjacent gaps of a valid `n`-mark
Golomb ruler: all `n - 1` adjacent gaps are positive integers, and all `n * (n - 1) / 2`
contiguous sub-sums `pairVal g i j` (`0 <= i < j < n`) are pairwise distinct. -/
def IsGolombGaps (n : Nat) (g : Nat → Nat) : Prop :=
  (∀ k < n - 1, 1 ≤ g k) ∧
  (∀ i1 j1 i2 j2, i1 < j1 → j1 < n → i2 < j2 → j2 < n →
    pairVal g i1 j1 = pairVal g i2 j2 → i1 = i2 ∧ j1 = j2)

/-- Lower bound `G(n) >= L` expressed on adjacent gap vectors. -/
def GolombGapLowerBound (n L : Nat) : Prop :=
  ∀ g : Nat → Nat, IsGolombGaps n g → L ≤ gapSum g 0 (n - 1)

/-! ## Basic `gapSum`, Reflection, and Subruler Lemmas -/

theorem gapSum_add (g : Nat → Nat) (i l1 l2 : Nat) :
    gapSum g i (l1 + l2) = gapSum g i l1 + gapSum g (i + l1) l2 := by
  induction l1 generalizing i with
  | zero => simp [gapSum]
  | succ l1 ih =>
    rw [Nat.succ_add, gapSum, gapSum, ih (i + 1)]
    have hidx : i + (l1 + 1) = i + 1 + l1 := by omega
    rw [hidx]
    omega

theorem gapSum_succ_right (g : Nat → Nat) (i len : Nat) :
    gapSum g i (len + 1) = gapSum g i len + g (i + len) := by
  have h := gapSum_add g i len 1
  simp only [gapSum, Nat.add_zero] at h
  exact h

theorem gapSum_pos_of_pos {n : Nat} {g : Nat → Nat}
    (hpos : ∀ k < n - 1, 1 ≤ g k) {i len : Nat} (hlen : 0 < len) (hbd : i + len ≤ n - 1) :
    1 ≤ gapSum g i len := by
  cases len with
  | zero => omega
  | succ l =>
    simp only [gapSum]
    have hi : 1 ≤ g i := hpos i (by omega)
    omega

/-- Reflected gap vector `g'(k) = g(n - 2 - k)`. -/
def revG (n : Nat) (g : Nat → Nat) (k : Nat) : Nat :=
  if k < n - 1 then g (n - 2 - k) else 0

theorem gapSum_revG {n : Nat} (g : Nat → Nat) (i len : Nat) (h : i + len ≤ n - 1) :
    gapSum (revG n g) i len = gapSum g (n - 1 - (i + len)) len := by
  induction len generalizing i with
  | zero => simp [gapSum]
  | succ len ih =>
    rw [gapSum]
    have hi_lt : i < n - 1 := by omega
    simp only [revG, hi_lt, ↓reduceIte]
    rw [ih (i + 1) (by omega)]
    have hidx1 : n - 1 - (i + 1 + len) = n - 1 - (i + (len + 1)) := by omega
    rw [hidx1]
    have hstep_len : n - 1 - (i + (len + 1)) + len = n - 2 - i := by omega
    rw [gapSum_succ_right g (n - 1 - (i + (len + 1))) len, hstep_len]
    omega

theorem pairVal_revG {n : Nat} (g : Nat → Nat) {i j : Nat} (hij : i < j) (hjn : j < n) :
    pairVal (revG n g) i j = pairVal g (n - 1 - j) (n - 1 - i) := by
  unfold pairVal
  rw [gapSum_revG g i (j - i) (by omega)]
  have h1 : n - 1 - (i + (j - i)) = n - 1 - j := by omega
  have h2 : (n - 1 - i) - (n - 1 - j) = j - i := by omega
  rw [h1, h2]

theorem isGolombGaps_revG {n : Nat} {g : Nat → Nat} (hg : IsGolombGaps n g) :
    IsGolombGaps n (revG n g) := by
  rcases hg with ⟨hpos, hinj⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [revG, hk, ↓reduceIte]
    exact hpos (n - 2 - k) (by omega)
  · intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
    rw [pairVal_revG g hi1 hj1, pairVal_revG g hi2 hj2] at heq
    have h := hinj (n - 1 - j1) (n - 1 - i1) (n - 1 - j2) (n - 1 - i2)
      (by omega) (by omega) (by omega) (by omega) heq
    omega

theorem subruler_isGolombGaps {n s i0 : Nat} {g : Nat → Nat}
    (hg : IsGolombGaps n g) (hs2 : 2 ≤ s) (hbd : i0 + (s - 1) ≤ n - 1) :
    IsGolombGaps s (fun k => g (i0 + k)) := by
  rcases hg with ⟨hpos, hinj⟩
  have hsum : ∀ i len, gapSum (fun k => g (i0 + k)) i len = gapSum g (i0 + i) len := by
    intro i len
    induction len generalizing i with
    | zero => rfl
    | succ len ih =>
      simp only [gapSum, ih (i + 1)]
      have : i0 + (i + 1) = i0 + i + 1 := by omega
      rw [this]
  refine ⟨?_, ?_⟩
  · intro k hk
    exact hpos (i0 + k) (by omega)
  · intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
    unfold pairVal at heq
    rw [hsum, hsum] at heq
    have heq' : pairVal g (i0 + i1) (i0 + j1) = pairVal g (i0 + i2) (i0 + j2) := by
      unfold pairVal
      have h1 : (i0 + j1) - (i0 + i1) = j1 - i1 := by omega
      have h2 : (i0 + j2) - (i0 + i2) = j2 - i2 := by omega
      rw [h1, h2]
      exact heq
    have h := hinj (i0 + i1) (i0 + j1) (i0 + i2) (i0 + j2)
      (by omega) (by omega) (by omega) (by omega) heq'
    omega

theorem subruler_gapSum_eq (g : Nat → Nat) (i0 i len : Nat) :
    gapSum (fun k => g (i0 + k)) i len = gapSum g (i0 + i) len := by
  induction len generalizing i with
  | zero => rfl
  | succ len ih =>
    simp only [gapSum, ih (i + 1)]
    have : i0 + (i + 1) = i0 + i + 1 := by omega
    rw [this]

/-! ## Shifted-Rank Sum `\Phi_E(q)` and Unblocked Injection Inequality -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseFirst x ys

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def NodupNat : List Nat → Prop
  | [] => True
  | x :: xs => memNat x xs = false ∧ NodupNat xs

/-- Sum the `q` smallest integers `>= x` that do not appear in `E`, using `fuel` steps. -/
def scanUnblocked (E : List Nat) (x q : Nat) : Nat → Option Nat
  | 0 =>
    match q with
    | 0 => some 0
    | _ + 1 => none
  | fuel + 1 =>
    match q with
    | 0 => some 0
    | q' + 1 =>
      if memNat x E then
        scanUnblocked E (x + 1) (q' + 1) fuel
      else
        match scanUnblocked E (x + 1) q' fuel with
        | none => none
        | some restSum => some (x + restSum)

private theorem listSum_eraseFirst {x : Nat} {xs : List Nat} (h : memNat x xs = true) :
    listSum xs = x + listSum (eraseFirst x xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [memNat] at h
    by_cases hxy : x == y
    · have heq : x = y := eq_of_beq hxy
      subst heq
      simp [eraseFirst, listSum]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      simp only [eraseFirst, hxy, Bool.false_eq_true, ↓reduceIte, listSum]
      have := ih h
      omega

private theorem length_eraseFirst {x : Nat} {xs : List Nat} (h : memNat x xs = true) :
    xs.length = (eraseFirst x xs).length + 1 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [memNat] at h
    by_cases hxy : x == y
    · simp [eraseFirst, hxy]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      simp only [eraseFirst, hxy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih h
      omega

private theorem mem_eraseFirst_sub {x v : Nat} {xs : List Nat}
    (hm : memNat v (eraseFirst x xs) = true) : memNat v xs = true := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
    simp only [eraseFirst] at hm
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte] at hm
      simp only [memNat]
      by_cases hvy : v == y
      · simp [hvy]
      · simp [hvy, hm]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, memNat] at hm
      simp only [memNat]
      by_cases hvy : v == y
      · simp [hvy]
      · simp only [hvy, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        exact ih hm

private theorem nodup_eraseFirst {x : Nat} {xs : List Nat}
    (hnd : NodupNat xs) :
    NodupNat (eraseFirst x xs) ∧ (memNat x xs = true → memNat x (eraseFirst x xs) = false) := by
  induction xs with
  | nil => exact ⟨ trivial, fun h => by cases h ⟩
  | cons y ys ih =>
    rcases hnd with ⟨hnoty, hnd_ys⟩
    rcases ih hnd_ys with ⟨hnd_er, hnot_er⟩
    by_cases hxy : x == y
    · have heq : x = y := eq_of_beq hxy
      subst heq
      simp only [eraseFirst, beq_self_eq_true, ↓reduceIte]
      exact ⟨hnd_ys, fun _ => hnoty⟩
    · simp only [eraseFirst, hxy, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨?_, hnd_er⟩, ?_⟩
      · cases hm : memNat y (eraseFirst x ys)
        · rfl
        · have := mem_eraseFirst_sub hm
          rw [this] at hnoty
          cases hnoty
      · intro hmem
        simp only [memNat, hxy, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        exact hnot_er hmem

/-- **Fundamental Shifted-Rank Polymatroid Lemma**: any duplicate-free list `vals` of at least `q`
integers `>= x` avoiding `E` has sum at least `scanUnblocked E x q fuel`. -/
theorem scanUnblocked_le_sum (E : List Nat) :
    ∀ (fuel x q out : Nat) (vals : List Nat),
      scanUnblocked E x q fuel = some out →
      NodupNat vals →
      q ≤ vals.length →
      (∀ v, memNat v vals = true → x ≤ v ∧ memNat v E = false) →
      out ≤ listSum vals := by
  intro fuel
  induction fuel with
  | zero =>
    intro x q out vals hscan _ _ _
    cases q with
    | zero =>
      simp only [scanUnblocked] at hscan
      injection hscan with h0
      omega
    | succ q' =>
      simp only [scanUnblocked] at hscan
      cases hscan
  | succ fuel ih =>
    intro x q out vals hscan hnd hlen hv
    cases q with
    | zero =>
      simp only [scanUnblocked] at hscan
      injection hscan with h0
      omega
    | succ q' =>
      simp only [scanUnblocked] at hscan
      by_cases hxE : memNat x E = true
      · rw [hxE] at hscan
        simp only [↓reduceIte] at hscan
        refine ih (x + 1) (q' + 1) out vals hscan hnd hlen ?_
        intro v hmv
        obtain ⟨hxv, hvE⟩ := hv v hmv
        have hne : v ≠ x := by
          intro heq
          subst heq
          rw [hxE] at hvE
          cases hvE
        exact ⟨by omega, hvE⟩
      · have hxEf : memNat x E = false := by
          cases h : memNat x E
          · rfl
          · exact absurd h hxE
        rw [hxEf] at hscan
        simp only [Bool.false_eq_true, ↓reduceIte] at hscan
        cases hsub : scanUnblocked E (x + 1) q' fuel with
        | none =>
          rw [hsub] at hscan
          cases hscan
        | some restSum =>
          rw [hsub] at hscan
          injection hscan with hout
          cases hmx : memNat x vals with
          | true =>
            have hsum_eq := listSum_eraseFirst hmx
            have hlen_eq := length_eraseFirst hmx
            obtain ⟨hnd_er, hnot_x⟩ := nodup_eraseFirst hnd
            have hnot_x' := hnot_x hmx
            have hih := ih (x + 1) q' restSum (eraseFirst x vals) hsub hnd_er (by omega) ?_
            · omega
            · intro v hmv
              have hmv_orig := mem_eraseFirst_sub hmv
              obtain ⟨hxv, hvE⟩ := hv v hmv_orig
              have hne : v ≠ x := by
                intro heq
                subst heq
                rw [hnot_x'] at hmv
                cases hmv
              exact ⟨by omega, hvE⟩
          | false =>
            cases vals with
            | nil =>
              simp at hlen
            | cons v0 vs =>
              rcases hnd with ⟨_, hnd_vs⟩
              have hv0_mem : memNat v0 (v0 :: vs) = true := by
                simp [memNat]
              obtain ⟨hxv0, _⟩ := hv v0 hv0_mem
              have hih := ih (x + 1) q' restSum vs hsub hnd_vs (by simp at hlen; omega) ?_
              · simp only [listSum]
                omega
              · intro v hmv
                have hmv_all : memNat v (v0 :: vs) = true := by
                  simp only [memNat]
                  by_cases hvv0 : v == v0
                  · simp [hvv0]
                  · simp [hvv0, hmv]
                obtain ⟨hxv, hvE⟩ := hv v hmv_all
                have hne : v ≠ x := by
                  intro heq
                  subst heq
                  rw [hmx] at hmv_all
                  cases hmv_all
                exact ⟨by omega, hvE⟩

/-! ## Fixed-Gap Vector Operations (`fgVec` of length `n - 1`) -/

def fgInit : Nat → List Nat
  | 0 => []
  | m + 1 => 0 :: fgInit m

def fgGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => fgGet xs k

def fgSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: fgSet xs k v

theorem fgInit_length (m : Nat) : (fgInit m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fgInit, ih]

theorem fgGet_fgInit (m k : Nat) : fgGet (fgInit m) k = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem fgSet_length (fg : List Nat) (r v : Nat) : (fgSet fg r v).length = fg.length := by
  induction fg generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases r with
    | zero => rfl
    | succ r' => simp [fgSet, ih]

theorem fgGet_fgSet_eq {fg : List Nat} {r v : Nat} (hr : r < fg.length) :
    fgGet (fgSet fg r v) r = v := by
  induction fg generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [List.length_cons] at hr
      exact ih (by omega)

theorem fgGet_fgSet_ne {fg : List Nat} {r k v : Nat} (hne : k ≠ r) :
    fgGet (fgSet fg r v) k = fgGet fg k := by
  induction fg generalizing r k with
  | nil => rfl
  | cons x xs ih =>
    cases r with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ k' => rfl
    | succ r' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih (by omega)

/-- Check reflection symmetry of `fgVec` across `0 .. m - 1`. -/
def checkFgSym (fgVec : List Nat) (m : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if fgGet fgVec k == fgGet fgVec (m - 1 - k) then
      checkFgSym fgVec m k
    else false

theorem checkFgSym_spec {fgVec : List Nat} {m cnt : Nat}
    (h : checkFgSym fgVec m cnt = true) :
    ∀ k < cnt, fgGet fgVec k = fgGet fgVec (m - 1 - k) := by
  induction cnt with
  | zero => intro k hk; omega
  | succ cnt ih =>
    simp only [checkFgSym] at h
    split at h
    · rename_i heq
      intro k hk
      by_cases hkc : k = cnt
      · subst hkc; exact eq_of_beq heq
      · exact ih h k (by omega)
    · cases h

/-- Return `some sum` if all `len` consecutive gaps starting at `i` are fixed (`> 0`), else `none`. -/
def fixedSpanSum (fgVec : List Nat) : Nat → Nat → Nat → Option Nat
  | _, 0, acc => some acc
  | i, len + 1, acc =>
    let v := fgGet fgVec i
    if v == 0 then none else fixedSpanSum fgVec (i + 1) len (acc + v)

theorem fixedSpanSum_add (fgVec : List Nat) (i len acc : Nat) :
    match fixedSpanSum fgVec i len 0 with
    | none => fixedSpanSum fgVec i len acc = none
    | some s => fixedSpanSum fgVec i len acc = some (acc + s) := by
  induction len generalizing i acc with
  | zero => simp [fixedSpanSum]
  | succ len ih =>
    simp only [fixedSpanSum]
    by_cases hv : fgGet fgVec i == 0
    · simp [hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h0 := ih (i + 1) (fgGet fgVec i)
      have h1 := ih (i + 1) (acc + fgGet fgVec i)
      cases hfs : fixedSpanSum fgVec (i + 1) len 0 with
      | none =>
        rw [hfs] at h0 h1
        rw [h0]
        exact h1
      | some s =>
        rw [hfs] at h0 h1
        rw [h0, h1]
        have : acc + fgGet fgVec i + s = acc + (fgGet fgVec i + s) := by omega
        rw [this]

/-- Collect values of all fixed pairs `(i, j)` (`0 <= i < j < n`) for row `i` across `j = jCur .. n - 1`. -/
def collectFixedRow (n : Nat) (fgVec : List Nat) (i : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | cnt + 1, acc =>
    let j := n - 1 - cnt
    let acc' :=
      match fixedSpanSum fgVec i (j - i) 0 with
      | none => acc
      | some v => v :: acc
    collectFixedRow n fgVec i cnt acc'

/-- Collect values of all fixed pairs `(i, j)` (`0 <= i < j < n`). -/
def collectAllFixed (n : Nat) (fgVec : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | cnt + 1, acc =>
    let i := n - 1 - (cnt + 1)
    collectAllFixed n fgVec cnt (collectFixedRow n fgVec i (cnt + 1) acc)

/-! ## Tree State Invariant -/

def StateHolds (n : Nat) (g : Nat → Nat) (d : Nat) (fgVec : List Nat) (ex : List Nat) : Prop :=
  1 ≤ d ∧
  fgVec.length = n - 1 ∧
  (∀ k < n - 1,
    (fgGet fgVec k = 0 ∧ d ≤ g k) ∨
    (0 < fgGet fgVec k ∧ fgGet fgVec k < d ∧ g k = fgGet fgVec k)) ∧
  (∀ x, memNat x ex = true → ∀ i j, i < j → j < n → pairVal g i j ≠ x)

theorem fixedSpanSum_eq_gapSum {n d : Nat} {g : Nat → Nat} {fgVec ex : List Nat}
    (hst : StateHolds n g d fgVec ex) :
    ∀ {i len val : Nat}, i + len ≤ n - 1 →
      fixedSpanSum fgVec i len 0 = some val →
      gapSum g i len = val := by
  rcases hst with ⟨_, _, hfg, _⟩
  intro i len
  induction len generalizing i with
  | zero =>
    intro val _ hfs
    simp only [fixedSpanSum] at hfs
    have h0 : 0 = val := Option.some.inj hfs
    simp [gapSum, ← h0]
  | succ len ih =>
    intro val hbd hfs
    simp only [fixedSpanSum] at hfs
    by_cases hv0 : fgGet fgVec i == 0
    · simp [hv0] at hfs
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hfs
      have hadd := fixedSpanSum_add fgVec (i + 1) len (fgGet fgVec i)
      cases hsub : fixedSpanSum fgVec (i + 1) len 0 with
      | none =>
        rw [hsub] at hadd
        rw [hadd] at hfs
        cases hfs
      | some s =>
        rw [hsub] at hadd
        rw [hadd] at hfs
        injection hfs with hval
        have hi_lt : i < n - 1 := by omega
        rcases hfg i hi_lt with ⟨hz, _⟩ | ⟨_, _, hgi⟩
        · exact absurd (beq_iff_eq.mpr hz) hv0
        · simp only [gapSum, hgi, ih (by omega) hsub]
          omega

private theorem mem_collectFixedRow_iff (n : Nat) (fgVec : List Nat) (i : Nat) :
    ∀ (cnt : Nat) (acc : List Nat) (v : Nat),
      cnt ≤ n - 1 - i →
      (memNat v (collectFixedRow n fgVec i cnt acc) = true ↔
        memNat v acc = true ∨
        ∃ j, n - cnt ≤ j ∧ j < n ∧ fixedSpanSum fgVec i (j - i) 0 = some v) := by
  intro cnt
  induction cnt with
  | zero =>
    intro acc v _
    simp only [collectFixedRow]
    constructor
    · intro h; exact Or.inl h
    · intro h
      rcases h with h | ⟨j, hj1, hj2, _⟩
      · exact h
      · omega
  | succ cnt ih =>
    intro acc v hbd
    simp only [collectFixedRow]
    let j0 := n - 1 - cnt
    rw [ih _ v (by omega)]
    constructor
    · intro h
      rcases h with hacc' | ⟨j, hj1, hj2, hfs⟩
      · cases hfs0 : fixedSpanSum fgVec i (j0 - i) 0 with
        | none =>
          rw [hfs0] at hacc'
          exact Or.inl hacc'
        | some v0 =>
          rw [hfs0] at hacc'
          simp only [memNat] at hacc'
          by_cases hvv0 : v == v0
          · have heq : v = v0 := eq_of_beq hvv0
            subst heq
            exact Or.inr ⟨j0, by omega, by omega, hfs0⟩
          · simp only [hvv0, Bool.false_eq_true, ↓reduceIte] at hacc'
            exact Or.inl hacc'
      · exact Or.inr ⟨j, by omega, hj2, hfs⟩
    · intro h
      rcases h with hacc | ⟨j, hj1, hj2, hfs⟩
      · left
        cases hfs0 : fixedSpanSum fgVec i (j0 - i) 0 with
        | none => exact hacc
        | some v0 =>
          simp only [memNat]
          by_cases hvv0 : v == v0
          · simp [hvv0]
          · simp [hvv0, hacc]
      · by_cases hjj0 : j = j0
        · subst hjj0
          left
          rw [hfs]
          simp [memNat]
        · exact Or.inr ⟨j, by omega, hj2, hfs⟩

private theorem collectAllFixed_complete (n : Nat) (fgVec : List Nat) :
    ∀ (cnt : Nat) (acc : List Nat) (v : Nat),
      cnt ≤ n - 1 →
      (∀ i j, n - 1 - cnt ≤ i → i < j → j < n →
        fixedSpanSum fgVec i (j - i) 0 = some v →
        memNat v (collectAllFixed n fgVec cnt acc) = true) := by
  intro cnt
  induction cnt with
  | zero =>
    intro acc v _ i j hi hj1 hj2 _
    omega
  | succ cnt ih =>
    intro acc v hbd i j hi hj1 hj2 hfs
    simp only [collectAllFixed]
    let i0 := n - 1 - (cnt + 1)
    by_cases hii0 : i = i0
    · subst hii0
      have hmem_row : memNat v (collectFixedRow n fgVec i0 (cnt + 1) acc) = true := by
        rw [mem_collectFixedRow_iff n fgVec i0 (cnt + 1) acc v (by omega)]
        exact Or.inr ⟨j, by omega, hj2, hfs⟩
      -- Monotonicity of collectAllFixed in acc:
      have hmono : ∀ (c : Nat) (a : List Nat), c ≤ n - 1 →
          memNat v a = true → memNat v (collectAllFixed n fgVec c a) = true := by
        intro c
        induction c with
        | zero => intro a _ hm; exact hm
        | succ c ihc =>
          intro a hc hm
          simp only [collectAllFixed]
          apply ihc _ (by omega)
          rw [mem_collectFixedRow_iff n fgVec (n - 1 - (c + 1)) (c + 1) a v (by omega)]
          exact Or.inl hm
      exact hmono cnt _ (by omega) hmem_row
    · exact ih _ v (by omega) i j (by omega) hj1 hj2 hfs

private theorem collectAllFixed_sound (n : Nat) (fgVec : List Nat) :
    ∀ (cnt : Nat) (acc : List Nat) (v : Nat),
      cnt ≤ n - 1 →
      memNat v (collectAllFixed n fgVec cnt acc) = true →
      memNat v acc = true ∨
      ∃ i j, i < j ∧ j < n ∧ fixedSpanSum fgVec i (j - i) 0 = some v := by
  intro cnt
  induction cnt with
  | zero =>
    intro acc v _ hm
    exact Or.inl hm
  | succ cnt ih =>
    intro acc v hbd hm
    simp only [collectAllFixed] at hm
    rcases ih _ v (by omega) hm with hrow | hex
    · rw [mem_collectFixedRow_iff n fgVec (n - 1 - (cnt + 1)) (cnt + 1) acc v (by omega)] at hrow
      rcases hrow with hacc | ⟨j, hj1, hj2, hfs⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨n - 1 - (cnt + 1), j, by omega, hj2, hfs⟩
    · exact Or.inr hex

/-! ## Free-Pair Row-Intervals `[i, lo, hi]` and Column Coverage -/

/-- Check that every pair `(i, lo + t)` for `t = 0 .. cnt - 1` is NOT completely fixed. -/
def checkFreeRowSpan (fgVec : List Nat) (i lo : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 =>
    match fixedSpanSum fgVec i ((lo + cnt) - i) 0 with
    | none => checkFreeRowSpan fgVec i lo cnt
    | some _ => false

/-- Check strictly ordered disjoint free-pair intervals `[(i, lo, hi), ...]`. -/
def checkFreeIntervalsAux (n : Nat) (fgVec : List Nat) (prevI prevHi : Nat) (first : Bool) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (i, lo, hi) :: rest =>
    let ordOk := if first then true else (Nat.blt prevI i || (prevI == i && Nat.blt prevHi lo))
    if ordOk && Nat.blt i lo && Nat.ble lo hi && Nat.blt hi n &&
       checkFreeRowSpan fgVec i lo (hi - lo + 1) then
      checkFreeIntervalsAux n fgVec i hi false rest
    else false

def checkFreeIntervals (n : Nat) (fgVec : List Nat) (ivs : List (Nat × Nat × Nat)) : Bool :=
  checkFreeIntervalsAux n fgVec 0 0 true ivs

/-- Total number of pairs in `ivs`. -/
def intervalsSizeGo : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (_, lo, hi) :: rest, acc => intervalsSizeGo rest (acc + (hi - lo + 1))

/-- Number of pairs in `ivs` covering gap `k` (`i <= k < j` with `lo <= j <= hi`). -/
def intervalsCovGo (k : Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (i, lo, hi) :: rest, acc =>
    let add :=
      if Nat.ble i k && Nat.blt k hi then
        let jStart := if Nat.blt (k + 1) lo then lo else k + 1
        hi + 1 - jStart
      else 0
    intervalsCovGo k rest (acc + add)

/-! ## Proof-Only Expansion of `ivs` to Connect `intervalsSizeGo` and `intervalsCovGo` -/

private def expandSpan (i lo : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | cnt + 1 => (i, lo + cnt) :: expandSpan i lo cnt

private def expandIntervals : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, lo, hi) :: rest => expandSpan i lo (hi - lo + 1) ++ expandIntervals rest

private def pairListVal (g : Nat → Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: ps => pairVal g i j :: pairListVal g ps

private theorem intervalsSizeGo_add (ivs : List (Nat × Nat × Nat)) (acc : Nat) :
    intervalsSizeGo ivs acc = acc + intervalsSizeGo ivs 0 := by
  induction ivs generalizing acc with
  | nil => simp [intervalsSizeGo]
  | cons iv rest ih =>
    rcases iv with ⟨i, lo, hi⟩
    simp only [intervalsSizeGo]
    rw [ih (acc + (hi - lo + 1)), ih (0 + (hi - lo + 1))]
    omega

private theorem intervalsCovGo_add (k : Nat) (ivs : List (Nat × Nat × Nat)) (acc : Nat) :
    intervalsCovGo k ivs acc = acc + intervalsCovGo k ivs 0 := by
  induction ivs generalizing acc with
  | nil => simp [intervalsCovGo]
  | cons iv rest ih =>
    rcases iv with ⟨i, lo, hi⟩
    simp only [intervalsCovGo]
    rw [ih (acc + _), ih (0 + _)]
    omega

private theorem expandSpan_length (i lo cnt : Nat) :
    (expandSpan i lo cnt).length = cnt := by
  induction cnt with
  | zero => rfl
  | succ cnt ih => simp [expandSpan, ih]

private theorem expandIntervals_length (ivs : List (Nat × Nat × Nat)) :
    (expandIntervals ivs).length = intervalsSizeGo ivs 0 := by
  induction ivs with
  | nil => rfl
  | cons iv rest ih =>
    rcases iv with ⟨i, lo, hi⟩
    simp only [expandIntervals, List.length_append, expandSpan_length, ih, intervalsSizeGo, Nat.zero_add]
    rw [intervalsSizeGo_add rest (hi - lo + 1)]

/-- Weighted gap sum `sum_{k=0}^{m-1} f(k) * g(k)`. -/
def weightedGapSum (g : Nat → Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => weightedGapSum g f m + f m * g m

private theorem gapSum_eq_weighted_ind (g : Nat → Nat) {i j m : Nat}
    (hij : i < j) (hjm : j ≤ m + 1) :
    pairVal g i j = weightedGapSum g (fun k => if i ≤ k ∧ k < j then 1 else 0) (m + 1) := by
  induction m generalizing j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    simp [pairVal, gapSum, weightedGapSum]
  | succ m ih =>
    by_cases hjm' : j ≤ m + 1
    · simp only [weightedGapSum]
      have hnot : ¬ (i ≤ m + 1 ∧ m + 1 < j) := by omega
      simp only [hnot, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      exact ih hij hjm'
    · have hjeq : j = m + 2 := by omega
      subst hjeq
      have hcond : i ≤ m + 1 ∧ m + 1 < m + 2 := by omega
      rw [weightedGapSum]
      simp only [hcond, and_self, ↓reduceIte, Nat.one_mul]
      by_cases him : i = m + 1
      · subst him
        have hzero : weightedGapSum g (fun k => if m + 1 ≤ k ∧ k < m + 2 then 1 else 0) (m + 1) = 0 := by
          have hgen : ∀ t, t ≤ m + 1 →
              weightedGapSum g (fun k => if m + 1 ≤ k ∧ k < m + 2 then 1 else 0) t = 0 := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ t iht =>
              intro htm
              simp only [weightedGapSum]
              have hn : ¬ (m + 1 ≤ t ∧ t < m + 2) := by omega
              simp [hn, iht (by omega)]
          exact hgen (m + 1) (Nat.le_refl (m + 1))
        rw [hzero]
        simp [pairVal, gapSum]
      · have hilt : i < m + 1 := by omega
        have hcong : ∀ t, t ≤ m + 1 →
            weightedGapSum g (fun k => if i ≤ k ∧ k < m + 2 then 1 else 0) t =
            weightedGapSum g (fun k => if i ≤ k ∧ k < m + 1 then 1 else 0) t := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro htm
            simp only [weightedGapSum, iht (by omega)]
            by_cases hit : i ≤ t
            · have h1 : i ≤ t ∧ t < m + 2 := by omega
              have h2 : i ≤ t ∧ t < m + 1 := by omega
              simp [h1, h2]
            · have h1 : ¬ (i ≤ t ∧ t < m + 2) := by omega
              have h2 : ¬ (i ≤ t ∧ t < m + 1) := by omega
              simp [h1, h2]
        rw [hcong (m + 1) (Nat.le_refl (m + 1)), ← ih hilt (Nat.le_refl (m + 1))]
        unfold pairVal
        have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
        rw [hsub, gapSum_succ_right]
        have hidx : i + (m + 1 - i) = m + 1 := by omega
        rw [hidx]

private theorem weightedGapSum_add (g f1 f2 : Nat → Nat) (m : Nat) :
    weightedGapSum g (fun k => f1 k + f2 k) m =
    weightedGapSum g f1 m + weightedGapSum g f2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [weightedGapSum, ih, Nat.add_mul]
    omega

private theorem weightedGapSum_zero (g : Nat → Nat) (m : Nat) :
    weightedGapSum g (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [weightedGapSum, ih]

private theorem weightedGapSum_congr (g f1 f2 : Nat → Nat) (m : Nat)
    (h : ∀ k < m, f1 k = f2 k) :
    weightedGapSum g f1 m = weightedGapSum g f2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [weightedGapSum, ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem listSum_pairListVal_append (g : Nat → Nat) (p1 p2 : List (Nat × Nat)) :
    listSum (pairListVal g (p1 ++ p2)) =
    listSum (pairListVal g p1) + listSum (pairListVal g p2) := by
  induction p1 with
  | nil => simp [pairListVal, listSum]
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [List.cons_append, pairListVal, listSum, ih]
    omega

private theorem expandSpan_sum_eq {n : Nat} (g : Nat → Nat) {i lo cnt : Nat}
    (hn : 2 ≤ n) (hilo : i < lo) (hbd : lo + cnt ≤ n) :
    listSum (pairListVal g (expandSpan i lo cnt)) =
    weightedGapSum g
      (fun k =>
        if i ≤ k ∧ k + 1 < lo + cnt then
          let jStart := if k + 1 < lo then lo else k + 1
          lo + cnt - jStart
        else 0)
      (n - 1) := by
  induction cnt with
  | zero =>
    simp only [expandSpan, pairListVal, listSum]
    symm
    refine (weightedGapSum_congr g _ (fun _ => 0) (n - 1) ?_).trans (weightedGapSum_zero g (n - 1))
    intro k _
    simp only [Nat.add_zero]
    by_cases h1 : i ≤ k
    · by_cases h2 : k + 1 < lo
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  | succ cnt ih =>
    simp only [expandSpan, pairListVal, listSum]
    rw [ih (by omega)]
    cases hm : n - 1 with
    | zero => omega
    | succ m =>
      have hp := gapSum_eq_weighted_ind g (i := i) (j := lo + cnt) (m := m) (by omega) (by omega)
      rw [hp, ← weightedGapSum_add]
      refine weightedGapSum_congr g _ _ (m + 1) ?_
      intro k _
      by_cases hik : i ≤ k
      · by_cases hklc : k < lo + cnt
        · by_cases hk1 : k + 1 < lo + cnt
          · by_cases hklo : k + 1 < lo
            · have h1 : i ≤ k ∧ k < lo + cnt := ⟨hik, hklc⟩
              have h2 : i ≤ k ∧ k + 1 < lo + cnt := ⟨hik, hk1⟩
              have h3 : i ≤ k ∧ k + 1 < lo + (cnt + 1) := ⟨hik, by omega⟩
              simp only [h1, h2, h3, hklo, and_self, ↓reduceIte]
              omega
            · have h1 : i ≤ k ∧ k < lo + cnt := ⟨hik, hklc⟩
              have h2 : i ≤ k ∧ k + 1 < lo + cnt := ⟨hik, hk1⟩
              have h3 : i ≤ k ∧ k + 1 < lo + (cnt + 1) := ⟨hik, by omega⟩
              simp only [h1, h2, h3, hklo, and_self, ↓reduceIte]
              omega
          · have hkeq : k + 1 = lo + cnt := by omega
            have h1 : i ≤ k ∧ k < lo + cnt := ⟨hik, hklc⟩
            have h2 : ¬ (k + 1 < lo + cnt) := by omega
            have h3 : i ≤ k ∧ k + 1 < lo + (cnt + 1) := ⟨hik, by omega⟩
            have hklo : ¬ (k + 1 < lo) := by omega
            simp only [h1, h2, h3, hklo, and_self, and_false, ↓reduceIte]
            omega
        · have h1 : ¬ (i ≤ k ∧ k < lo + cnt) := by omega
          have h2 : ¬ (i ≤ k ∧ k + 1 < lo + cnt) := by omega
          have h3 : ¬ (i ≤ k ∧ k + 1 < lo + (cnt + 1)) := by omega
          simp [h1, h2, h3]
      · have h1 : ¬ (i ≤ k ∧ k < lo + cnt) := by omega
        have h2 : ¬ (i ≤ k ∧ k + 1 < lo + cnt) := by omega
        have h3 : ¬ (i ≤ k ∧ k + 1 < lo + (cnt + 1)) := by omega
        simp [h1, h2, h3]

private theorem checkFreeRowSpan_spec {fgVec : List Nat} {i lo cnt : Nat}
    (h : checkFreeRowSpan fgVec i lo cnt = true) :
    ∀ p ∈ expandSpan i lo cnt, fixedSpanSum fgVec p.1 (p.2 - p.1) 0 = none := by
  induction cnt with
  | zero => intro p hp; cases hp
  | succ cnt ih =>
    simp only [checkFreeRowSpan] at h
    cases hfs : fixedSpanSum fgVec i (lo + cnt - i) 0 with
    | none =>
      rw [hfs] at h
      intro p hp
      simp only [expandSpan, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hfs
      · exact ih h p hmem
    | some _ =>
      rw [hfs] at h
      cases h

private theorem expandSpan_bounds_and_nodup {i lo cnt : Nat} (_hilo : i < lo) :
    (∀ p ∈ expandSpan i lo cnt, p.1 = i ∧ lo ≤ p.2 ∧ p.2 < lo + cnt) ∧
    (expandSpan i lo cnt).Pairwise (fun p1 p2 => p1 ≠ p2) := by
  induction cnt with
  | zero =>
    exact ⟨(by intro p hp; cases hp), List.Pairwise.nil⟩
  | succ cnt ih =>
    rcases ih with ⟨hbd, hpw⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [expandSpan, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hbd p hmem
        exact ⟨h1, h2, by omega⟩
    · simp only [expandSpan, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro p hp heq
      obtain ⟨_, _, h3⟩ := hbd p hp
      have : p.2 = lo + cnt := by rw [← heq]
      omega

private theorem expandIntervals_mem_after {n : Nat} {fgVec : List Nat}
    {prevI prevHi : Nat} {ivs : List (Nat × Nat × Nat)}
    (h : checkFreeIntervalsAux n fgVec prevI prevHi false ivs = true) :
    ∀ p ∈ expandIntervals ivs, prevI < p.1 ∨ (prevI = p.1 ∧ prevHi < p.2) := by
  induction ivs generalizing prevI prevHi with
  | nil => intro p hp; cases hp
  | cons iv rest ih =>
    rcases iv with ⟨i, lo, hi⟩
    simp only [checkFreeIntervalsAux, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hcond :
        ((Nat.blt prevI i || (prevI == i && Nat.blt prevHi lo)) &&
          Nat.blt i lo && Nat.ble lo hi && Nat.blt hi n &&
          checkFreeRowSpan fgVec i lo (hi - lo + 1)) = true
    · rw [hcond] at h
      simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hord, hilo⟩, hlohi⟩, _⟩, _⟩
      intro p hp
      simp only [expandIntervals, List.mem_append] at hp
      rcases hp with hspan | hrest
      · obtain ⟨hp1, _⟩ := expandSpan_bounds_and_nodup (cnt := hi - lo + 1) hilo
        obtain ⟨h1, h2, _⟩ := hp1 p hspan
        rcases hord with hlt | ⟨heq, hlt_hi⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
      · rcases ih h p hrest with hlt | ⟨heq, hlt_hi⟩
        · rcases hord with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)
        · rcases hord with h1 | ⟨h1, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
    · have hbf :
          ((Nat.blt prevI i || (prevI == i && Nat.blt prevHi lo)) &&
            Nat.blt i lo && Nat.ble lo hi && Nat.blt hi n &&
            checkFreeRowSpan fgVec i lo (hi - lo + 1)) = false := by
        cases hb : ((Nat.blt prevI i || (prevI == i && Nat.blt prevHi lo)) &&
          Nat.blt i lo && Nat.ble lo hi && Nat.blt hi n &&
          checkFreeRowSpan fgVec i lo (hi - lo + 1))
        · rfl
        · exact absurd hb hcond
      rw [hbf] at h
      simp at h

private theorem expandIntervals_spec {n : Nat} (hn : 2 ≤ n) (g : Nat → Nat) (fgVec : List Nat) :
    ∀ {prevI prevHi : Nat} {first : Bool} {ivs : List (Nat × Nat × Nat)},
      checkFreeIntervalsAux n fgVec prevI prevHi first ivs = true →
      (∀ p ∈ expandIntervals ivs, p.1 < p.2 ∧ p.2 < n ∧ fixedSpanSum fgVec p.1 (p.2 - p.1) 0 = none) ∧
      (expandIntervals ivs).Pairwise (fun p1 p2 => p1 ≠ p2) ∧
      listSum (pairListVal g (expandIntervals ivs)) =
        weightedGapSum g (fun k => intervalsCovGo k ivs 0) (n - 1) := by
  intro prevI prevHi first ivs
  induction ivs generalizing prevI prevHi first with
  | nil =>
    intro _
    refine ⟨(by intro p hp; cases hp), List.Pairwise.nil, ?_⟩
    simp only [expandIntervals, pairListVal, listSum, intervalsCovGo]
    symm
    exact weightedGapSum_zero g (n - 1)
  | cons iv rest ih =>
    rcases iv with ⟨i, lo, hi⟩
    intro h
    simp only [checkFreeIntervalsAux] at h
    let c := (if first then true else (Nat.blt prevI i || (prevI == i && Nat.blt prevHi lo))) &&
      Nat.blt i lo && Nat.ble lo hi && Nat.blt hi n &&
      checkFreeRowSpan fgVec i lo (hi - lo + 1)
    by_cases hcond : c = true
    · change (if c = true then checkFreeIntervalsAux n fgVec i hi false rest else false) = true at h
      rw [hcond] at h
      simp only [↓reduceIte] at h
      dsimp [c] at hcond
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨_, hilo⟩, hlohi⟩, hhin⟩, hfree⟩
      obtain ⟨hbd_r, hpw_r, hsum_r⟩ := ih h
      have hafter := expandIntervals_mem_after h
      obtain ⟨hspan_bd, hspan_pw⟩ := expandSpan_bounds_and_nodup (cnt := hi - lo + 1) hilo
      have hspan_free := checkFreeRowSpan_spec hfree
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [expandIntervals, List.mem_append] at hp
        rcases hp with hs | hr
        · obtain ⟨h1, h2, h3⟩ := hspan_bd p hs
          exact ⟨by omega, by omega, hspan_free p hs⟩
        · exact hbd_r p hr
      · simp only [expandIntervals]
        refine List.pairwise_append.mpr ⟨hspan_pw, hpw_r, ?_⟩
        intro p1 hp1 p2 hp2 heq
        obtain ⟨h1, _, h3⟩ := hspan_bd p1 hp1
        rcases hafter p2 hp2 with hlt | ⟨heq_i, hlt_hi⟩
        · subst heq; omega
        · subst heq; omega
      · simp only [expandIntervals]
        rw [listSum_pairListVal_append, hsum_r,
            expandSpan_sum_eq g hn hilo (by omega), ← weightedGapSum_add]
        refine weightedGapSum_congr g _ _ (n - 1) ?_
        intro k _
        simp only [intervalsCovGo, Nat.zero_add]
        rw [intervalsCovGo_add]
        have hcnt : lo + (hi - lo + 1) = hi + 1 := by omega
        by_cases hik : i ≤ k ∧ k < hi
        · have hb1 : (Nat.ble i k && Nat.blt k hi) = true := by
            simp [Nat.ble_eq, Nat.blt_eq, hik]
          have hc1 : i ≤ k ∧ k + 1 < lo + (hi - lo + 1) := by omega
          rw [hb1]
          simp only [hc1, ↓reduceIte, hcnt]
          by_cases hklo : k + 1 < lo
          · have hblo : Nat.blt (k + 1) lo = true := Nat.blt_eq.mpr hklo
            simp only [hklo, hblo, ↓reduceIte]
            rw [intervalsCovGo_add k rest (hi + 1 - lo)]
            have hk1 : k + 1 < hi + 1 := by omega
            simp [hk1]
          · have hblo : Nat.blt (k + 1) lo = false := by
              cases hb : Nat.blt (k + 1) lo
              · rfl
              · exact absurd (Nat.blt_eq.mp hb) hklo
            simp only [hklo, hblo, Bool.false_eq_true, ↓reduceIte]
            have hsub : hi + 1 - (k + 1) = hi - k := by omega
            rw [hsub, intervalsCovGo_add k rest (hi - k)]
            have hk1 : k + 1 < hi + 1 := by omega
            simp [hk1]
        · have hb1 : (Nat.ble i k && Nat.blt k hi) = false := by
            by_cases h1 : i ≤ k
            · have h2 : ¬ (k < hi) := fun hlt => hik ⟨h1, hlt⟩
              have hb : Nat.blt k hi = false := by
                cases hbk : Nat.blt k hi
                · rfl
                · exact absurd (Nat.blt_eq.mp hbk) h2
              simp [hb]
            · have hb : Nat.ble i k = false := by
                cases hbk : Nat.ble i k
                · rfl
                · exact absurd (Nat.ble_eq.mp hbk) h1
              simp [hb]
          have hc1 : ¬ (i ≤ k ∧ k + 1 < lo + (hi - lo + 1)) := by omega
          rw [hb1]
          simp [hc1]
    · change (if c = true then checkFreeIntervalsAux n fgVec i hi false rest else false) = true at h
      have hbf : c = false := by
        cases hb : c
        · rfl
        · exact absurd hb hcond
      rw [hbf] at h
      simp at h

private theorem nodupNat_pairListVal {n : Nat} {g : Nat → Nat} (hg : IsGolombGaps n g)
    {ps : List (Nat × Nat)}
    (hbd : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n)
    (hpw : ps.Pairwise (fun p1 p2 => p1 ≠ p2)) :
    NodupNat (pairListVal g ps) := by
  rcases hg with ⟨_, hinj⟩
  induction ps with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    obtain ⟨hne, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp0 := hbd (i, j) (List.mem_cons_self ..)
    have hbd' : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 < n :=
      fun q hq => hbd q (List.mem_cons_of_mem _ hq)
    refine ⟨?_, ih hbd' hpw'⟩
    -- Prove memNat (pairVal g i j) (pairListVal g rest) = false
    have hnot : ∀ q ∈ rest, pairVal g i j ≠ pairVal g q.1 q.2 := by
      intro q hq heq
      obtain ⟨hq1, hq2⟩ := hbd' q hq
      obtain ⟨hi, hj⟩ := hinj i j q.1 q.2 hp0.1 hp0.2 hq1 hq2 heq
      apply hne q hq
      cases q; simp at hi hj; subst hi; subst hj; rfl
    clear hpw hpw' hne ih hbd hbd' hp0
    induction rest with
    | nil => rfl
    | cons q qs ihq =>
      rcases q with ⟨qi, qj⟩
      simp only [pairListVal, memNat]
      have hneq0 := hnot (qi, qj) (List.mem_cons_self ..)
      have hb : (pairVal g i j == pairVal g qi qj) = false := beq_false_of_ne hneq0
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihq (fun q hq => hnot q (List.mem_cons_of_mem _ hq))

private theorem memNat_pairListVal {g : Nat → Nat} {ps : List (Nat × Nat)} {v : Nat}
    (hm : memNat v (pairListVal g ps) = true) :
    ∃ p ∈ ps, pairVal g p.1 p.2 = v := by
  induction ps with
  | nil => cases hm
  | cons p qs ih =>
    rcases p with ⟨i, j⟩
    simp only [pairListVal, memNat] at hm
    by_cases hv : v == pairVal g i j
    · exact ⟨(i, j), List.mem_cons_self .., (eq_of_beq hv).symm⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨q, hq, heq⟩ := ih hm
      exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩

/-! ## Dual Leaf Evaluation & Soundness -/

/-- Evaluate all weighted shifted-polymatroid cuts `[(w, ivs), ...]`. -/
def evalPolyCuts (n : Nat) (fgVec E : List Nat) :
    List (Nat × List (Nat × Nat × Nat)) → Option Nat
  | [] => some 0
  | (w, ivs) :: rest =>
    if checkFreeIntervals n fgVec ivs then
      let q := intervalsSizeGo ivs 0
      match scanUnblocked E 1 q (q + E.length + 2), evalPolyCuts n fgVec E rest with
      | some phiQ, some restSum => some (w * phiQ + restSum)
      | _, _ => none
    else none

/-- Lookup certified subruler lower bound for `s` marks in `subLbs`. -/
def lookupSubLb (s : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (s0, lb) :: rest => if s == s0 then lb else lookupSubLb s rest

/-- Evaluate all weighted subruler cuts `[(w, iStart, wLen, lbV), ...]`. -/
def evalSubCuts (n : Nat) (subLbs : List (Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → Option Nat
  | [] => some 0
  | (w, iStart, wLen, lbV) :: rest =>
    let sMarks := wLen + 1
    if Nat.ble 2 sMarks && Nat.blt sMarks n &&
       Nat.ble (iStart + wLen) (n - 1) &&
       Nat.ble lbV (lookupSubLb sMarks subLbs) then
      match evalSubCuts n subLbs rest with
      | some restSum => some (w * lbV + restSum)
      | none => none
    else none

/-- Total column coverage on gap `k` across `poly` cuts. -/
def totalColCovPoly (k : Nat) : List (Nat × List (Nat × Nat × Nat)) → Nat
  | [] => 0
  | (w, ivs) :: rest => w * intervalsCovGo k ivs 0 + totalColCovPoly k rest

/-- Total column coverage on gap `k` across `sub` cuts. -/
def totalColCovSub (k : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (w, iStart, wLen, _) :: rest =>
    (if Nat.ble iStart k && Nat.blt k (iStart + wLen) then w else 0) + totalColCovSub k rest

def totalColCov (k : Nat)
    (poly : List (Nat × List (Nat × Nat × Nat)))
    (sub : List (Nat × Nat × Nat × Nat)) : Nat :=
  totalColCovPoly k poly + totalColCovSub k sub

/-- Sum `sum_{k=0}^{m-1} (M - c_k) * (if fixed v then v else d)` in `Int`, returning `none`
if any unfixed gap has `c_k > M`. -/
def evalSlackCols (M d : Nat) (fgVec : List Nat)
    (poly : List (Nat × List (Nat × Nat × Nat)))
    (sub : List (Nat × Nat × Nat × Nat)) : Nat → Option Int
  | 0 => some 0
  | k + 1 =>
    let ck := totalColCov k poly sub
    let vk := fgGet fgVec k
    if vk == 0 then
      if Nat.ble ck M then
        match evalSlackCols M d fgVec poly sub k with
        | some restSum => some (restSum + ((M : Int) - (ck : Int)) * (d : Int))
        | none => none
      else none
    else
      match evalSlackCols M d fgVec poly sub k with
      | some restSum => some (restSum + ((M : Int) - (ck : Int)) * (vk : Int))
      | none => none

/-- Complete pure-kernel boolean check for a dual refutation leaf against `G(n) >= L`. -/
def checkDualLeaf (n L M d : Nat) (fgVec ex : List Nat)
    (subLbs : List (Nat × Nat))
    (poly : List (Nat × List (Nat × Nat × Nat)))
    (sub : List (Nat × Nat × Nat × Nat)) : Bool :=
  if L == 0 then
    true
  else if !(Nat.ble 2 n && Nat.blt 0 M) then
    false
  else
    let E := collectAllFixed n fgVec (n - 1) ex
    match evalPolyCuts n fgVec E poly, evalSubCuts n subLbs sub,
          evalSlackCols M d fgVec poly sub (n - 1) with
    | some rhsPoly, some rhsSub, some slackSum =>
      decide (((M : Int) * ((L - 1 : Nat) : Int)) < (rhsPoly : Int) + (rhsSub : Int) + slackSum)
    | _, _, _ => false

private theorem weightedGapSum_mul_left (g f : Nat → Nat) (w m : Nat) :
    w * weightedGapSum g f m = weightedGapSum g (fun k => w * f k) m := by
  induction m with
  | zero => simp [weightedGapSum]
  | succ m ih =>
    simp only [weightedGapSum, Nat.mul_add, ih, Nat.mul_assoc]

private theorem gapSum_eq_weighted_sub {n : Nat} (g : Nat → Nat) {iStart wLen : Nat}
    (_hn : 2 ≤ n) (hlen : 0 < wLen) (hbd : iStart + wLen ≤ n - 1) :
    gapSum g iStart wLen =
    weightedGapSum g (fun k => if iStart ≤ k ∧ k < iStart + wLen then 1 else 0) (n - 1) := by
  cases hm : n - 1 with
  | zero => omega
  | succ m =>
    have hp := gapSum_eq_weighted_ind g (i := iStart) (j := iStart + wLen) (m := m)
      (by omega) (by omega)
    unfold pairVal at hp
    have hsub : iStart + wLen - iStart = wLen := by omega
    rw [hsub] at hp
    exact hp

private theorem evalPolyCuts_sound {n d : Nat} (hn : 2 ≤ n) {g : Nat → Nat}
    (hg : IsGolombGaps n g) {fgVec ex : List Nat} (hst : StateHolds n g d fgVec ex)
    {poly : List (Nat × List (Nat × Nat × Nat))} {rhsPoly : Nat}
    (h : evalPolyCuts n fgVec (collectAllFixed n fgVec (n - 1) ex) poly = some rhsPoly) :
    rhsPoly ≤ weightedGapSum g (fun k => totalColCovPoly k poly) (n - 1) := by
  let E := collectAllFixed n fgVec (n - 1) ex
  induction poly generalizing rhsPoly with
  | nil =>
    simp only [evalPolyCuts] at h
    injection h with h0
    subst h0
    exact Nat.zero_le _
  | cons entry rest ih =>
    rcases entry with ⟨w, ivs⟩
    simp only [evalPolyCuts] at h
    split at h
    · rename_i hfree
      cases hsc : scanUnblocked E 1 (intervalsSizeGo ivs 0) (intervalsSizeGo ivs 0 + E.length + 2) with
      | none => rw [hsc] at h; cases h
      | some phiQ =>
        rw [hsc] at h
        cases hrest : evalPolyCuts n fgVec E rest with
        | none => rw [hrest] at h; cases h
        | some restSum =>
          rw [hrest] at h
          injection h with hout
          subst hout
          have hih := ih hrest
          obtain ⟨hbd, hpw, hsum_eq⟩ := expandIntervals_spec hn g fgVec hfree
          have hnd := nodupNat_pairListVal hg
            (fun p hp => ⟨(hbd p hp).1, (hbd p hp).2.1⟩) hpw
          have hlen_vals : (pairListVal g (expandIntervals ivs)).length = intervalsSizeGo ivs 0 := by
            have hl : ∀ ps, (pairListVal g ps).length = ps.length := by
              intro ps; induction ps with
              | nil => rfl
              | cons _ _ ihp => simp [pairListVal, ihp]
            rw [hl, expandIntervals_length]
          have hphi_le : phiQ ≤ listSum (pairListVal g (expandIntervals ivs)) := by
            refine scanUnblocked_le_sum E _ 1 (intervalsSizeGo ivs 0) phiQ _ hsc hnd (by omega) ?_
            intro v hmv
            obtain ⟨p, hp, rfl⟩ := memNat_pairListVal hmv
            obtain ⟨hp1, hp2, hpfree⟩ := hbd p hp
            refine ⟨?_, ?_⟩
            · exact gapSum_pos_of_pos hg.1 (by omega) (by omega)
            · cases hmE : memNat (pairVal g p.1 p.2) E
              · rfl
              · rcases collectAllFixed_sound n fgVec (n - 1) ex _ (Nat.le_refl _) hmE with hex | ⟨i0, j0, hi0, hj0, hfs0⟩
                · exact absurd rfl (hst.2.2.2 _ hex p.1 p.2 hp1 hp2)
                · have hval0 : pairVal g i0 j0 = pairVal g p.1 p.2 :=
                    fixedSpanSum_eq_gapSum hst (by omega) hfs0
                  obtain ⟨hei, hej⟩ := hg.2 i0 j0 p.1 p.2 hi0 hj0 hp1 hp2 hval0
                  subst hei; subst hej
                  rw [hpfree] at hfs0
                  cases hfs0
          rw [hsum_eq] at hphi_le
          have hw_le : w * phiQ ≤ w * weightedGapSum g (fun k => intervalsCovGo k ivs 0) (n - 1) :=
            Nat.mul_le_mul_left w hphi_le
          rw [weightedGapSum_mul_left] at hw_le
          have htot := Nat.add_le_add hw_le hih
          rw [← weightedGapSum_add] at htot
          exact htot
    · cases h

/-- Validity of `subLbs` dictionary of previously certified subruler bounds. -/
def SubLbsValid (subLbs : List (Nat × Nat)) : Prop :=
  ∀ s : Nat, 2 ≤ s → GolombGapLowerBound s (lookupSubLb s subLbs)

private theorem evalSubCuts_sound {n : Nat} (hn : 2 ≤ n) {g : Nat → Nat}
    (hg : IsGolombGaps n g) {subLbs : List (Nat × Nat)} (hsub_ok : SubLbsValid subLbs)
    {sub : List (Nat × Nat × Nat × Nat)} {rhsSub : Nat}
    (h : evalSubCuts n subLbs sub = some rhsSub) :
    rhsSub ≤ weightedGapSum g (fun k => totalColCovSub k sub) (n - 1) := by
  induction sub generalizing rhsSub with
  | nil =>
    simp only [evalSubCuts] at h
    injection h with h0
    subst h0
    exact Nat.zero_le _
  | cons entry rest ih =>
    rcases entry with ⟨w, iStart, wLen, lbV⟩
    simp only [evalSubCuts] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      rcases hcond with ⟨⟨⟨hs2, hsn⟩, hbd⟩, hlb⟩
      cases hrest : evalSubCuts n subLbs rest with
      | none => rw [hrest] at h; cases h
      | some restSum =>
        rw [hrest] at h
        injection h with hout
        subst hout
        have hih := ih hrest
        have hsub_gol := subruler_isGolombGaps (i0 := iStart) (s := wLen + 1) hg hs2 (by omega)
        have hlb_valid := hsub_ok (wLen + 1) hs2 _ hsub_gol
        simp only [Nat.add_sub_cancel] at hlb_valid
        rw [subruler_gapSum_eq] at hlb_valid
        simp only [Nat.add_zero] at hlb_valid
        have hle_gap : lbV ≤ gapSum g iStart wLen := Nat.le_trans hlb hlb_valid
        rw [gapSum_eq_weighted_sub g hn (by omega) hbd] at hle_gap
        have hw_le : w * lbV ≤
            w * weightedGapSum g (fun k => if iStart ≤ k ∧ k < iStart + wLen then 1 else 0) (n - 1) :=
          Nat.mul_le_mul_left w hle_gap
        rw [weightedGapSum_mul_left] at hw_le
        have htot := Nat.add_le_add hw_le hih
        rw [← weightedGapSum_add] at htot
        refine Nat.le_trans htot (Nat.le_of_eq (weightedGapSum_congr g _ _ (n - 1) ?_))
        intro k _
        simp only [totalColCovSub]
        by_cases hc : iStart ≤ k ∧ k < iStart + wLen
        · have hb : (Nat.ble iStart k && Nat.blt k (iStart + wLen)) = true := by
            simp [Nat.ble_eq, Nat.blt_eq, hc]
          simp [hc, hb]
        · have hb : (Nat.ble iStart k && Nat.blt k (iStart + wLen)) = false := by
            by_cases h1 : iStart ≤ k
            · have h2 : ¬ (k < iStart + wLen) := fun hlt => hc ⟨h1, hlt⟩
              have hbk : Nat.blt k (iStart + wLen) = false := by
                cases hbt : Nat.blt k (iStart + wLen)
                · rfl
                · exact absurd (Nat.blt_eq.mp hbt) h2
              simp [hbk]
            · have hbk : Nat.ble iStart k = false := by
                cases hbt : Nat.ble iStart k
                · rfl
                · exact absurd (Nat.ble_eq.mp hbt) h1
              simp [hbk]
          simp [hc, hb]
    · cases h

private theorem gapSum_zero_eq_weighted_one (g : Nat → Nat) (m : Nat) :
    gapSum g 0 m = weightedGapSum g (fun _ => 1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gapSum_succ_right, Nat.zero_add, ih]
    simp [weightedGapSum]

private theorem evalSlackCols_sound {n M d : Nat} {g : Nat → Nat} {fgVec ex : List Nat}
    (hst : StateHolds n g d fgVec ex)
    {poly : List (Nat × List (Nat × Nat × Nat))}
    {sub : List (Nat × Nat × Nat × Nat)} :
    ∀ {m : Nat} {slackSum : Int},
      m ≤ n - 1 →
      evalSlackCols M d fgVec poly sub m = some slackSum →
      (weightedGapSum g (fun k => totalColCov k poly sub) m : Int) + slackSum
        ≤ (M : Int) * (weightedGapSum g (fun _ => 1) m : Int) := by
  intro m
  induction m with
  | zero =>
    intro slackSum _ h
    simp only [evalSlackCols] at h
    injection h with h0
    subst h0
    simp [weightedGapSum]
  | succ k ih =>
    intro slackSum hk h
    simp only [evalSlackCols] at h
    rcases hst.2.2.1 k (by omega) with ⟨hz, hdg⟩ | ⟨hpos, _, hgev⟩
    · have hb0 : (fgGet fgVec k == 0) = true := beq_iff_eq.mpr hz
      rw [hb0] at h
      simp only [↓reduceIte] at h
      split at h
      · rename_i hck
        simp only [Nat.ble_eq] at hck
        cases hrest : evalSlackCols M d fgVec poly sub k with
        | none => rw [hrest] at h; cases h
        | some restSum =>
          rw [hrest] at h
          injection h with hout
          subst hout
          have hih := ih (by omega) hrest
          have hdiff_nonneg : (0 : Int) ≤ (M : Int) - (totalColCov k poly sub : Int) := by omega
          have hdg_z : (d : Int) ≤ (g k : Int) := Int.ofNat_le.mpr hdg
          have hmul : ((M : Int) - (totalColCov k poly sub : Int)) * (d : Int) ≤
              ((M : Int) - (totalColCov k poly sub : Int)) * (g k : Int) :=
            Int.mul_le_mul_of_nonneg_left hdg_z hdiff_nonneg
          have hw1 : (weightedGapSum g (fun k => totalColCov k poly sub) (k + 1) : Int) =
              (weightedGapSum g (fun k => totalColCov k poly sub) k : Int) +
              (totalColCov k poly sub : Int) * (g k : Int) := by
            simp [weightedGapSum, Int.natCast_add, Int.natCast_mul]
          have hw2 : (weightedGapSum g (fun _ => 1) (k + 1) : Int) =
              (weightedGapSum g (fun _ => 1) k : Int) + (g k : Int) := by
            simp [weightedGapSum, Int.natCast_add]
          rw [hw1, hw2]
          have hid :
              (totalColCov k poly sub : Int) * (g k : Int)
              + ((M : Int) - (totalColCov k poly sub : Int)) * (g k : Int)
              = (M : Int) * (g k : Int) := by grind
          have hmr : (M : Int) * ((weightedGapSum g (fun _ => 1) k : Int) + (g k : Int))
              = (M : Int) * (weightedGapSum g (fun _ => 1) k : Int) + (M : Int) * (g k : Int) := by
            grind
          omega
      · cases h
    · have hb0 : (fgGet fgVec k == 0) = false := beq_false_of_ne (by omega)
      rw [hb0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hrest : evalSlackCols M d fgVec poly sub k with
      | none => rw [hrest] at h; cases h
      | some restSum =>
        rw [hrest] at h
        injection h with hout
        subst hout
        have hih := ih (by omega) hrest
        rw [← hgev]
        have hw1 : (weightedGapSum g (fun k => totalColCov k poly sub) (k + 1) : Int) =
            (weightedGapSum g (fun k => totalColCov k poly sub) k : Int) +
            (totalColCov k poly sub : Int) * (g k : Int) := by
          simp [weightedGapSum, Int.natCast_add, Int.natCast_mul]
        have hw2 : (weightedGapSum g (fun _ => 1) (k + 1) : Int) =
            (weightedGapSum g (fun _ => 1) k : Int) + (g k : Int) := by
          simp [weightedGapSum, Int.natCast_add]
        rw [hw1, hw2]
        have hid :
            (totalColCov k poly sub : Int) * (g k : Int)
            + ((M : Int) - (totalColCov k poly sub : Int)) * (g k : Int)
            = (M : Int) * (g k : Int) := by grind
        have hmr : (M : Int) * ((weightedGapSum g (fun _ => 1) k : Int) + (g k : Int))
            = (M : Int) * (weightedGapSum g (fun _ => 1) k : Int) + (M : Int) * (g k : Int) := by
          grind
        omega

theorem checkDualLeaf_sound {n L M d : Nat} {g : Nat → Nat} {fgVec ex : List Nat}
    {subLbs : List (Nat × Nat)}
    {poly : List (Nat × List (Nat × Nat × Nat))}
    {sub : List (Nat × Nat × Nat × Nat)}
    (hg : IsGolombGaps n g) (hst : StateHolds n g d fgVec ex) (hsub_ok : SubLbsValid subLbs)
    (h : checkDualLeaf n L M d fgVec ex subLbs poly sub = true) :
    L ≤ gapSum g 0 (n - 1) := by
  unfold checkDualLeaf at h
  by_cases hL0 : L = 0
  · subst hL0; exact Nat.zero_le _
  · have hbL : (L == 0) = false := beq_false_of_ne hL0
    rw [hbL] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hnM : (Nat.ble 2 n && Nat.blt 0 M) = true
    · rw [hnM] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hnM
      rcases hnM with ⟨hn2, hMpos⟩
      cases hp : evalPolyCuts n fgVec (collectAllFixed n fgVec (n - 1) ex) poly with
      | none => rw [hp] at h; cases h
      | some rhsPoly =>
        rw [hp] at h
        cases hs : evalSubCuts n subLbs sub with
        | none => rw [hs] at h; cases h
        | some rhsSub =>
          rw [hs] at h
          cases hsl : evalSlackCols M d fgVec poly sub (n - 1) with
          | none => rw [hsl] at h; cases h
          | some slackSum =>
            rw [hsl] at h
            have hstrict : ((M : Int) * ((L - 1 : Nat) : Int)) <
                (rhsPoly : Int) + (rhsSub : Int) + slackSum := of_decide_eq_true h
            have hp_le := evalPolyCuts_sound hn2 hg hst hp
            have hs_le := evalSubCuts_sound hn2 hg hsub_ok hs
            have hsl_le := evalSlackCols_sound hst (Nat.le_refl _) hsl
            have hcov_add :
                weightedGapSum g (fun k => totalColCovPoly k poly) (n - 1) +
                weightedGapSum g (fun k => totalColCovSub k sub) (n - 1) =
                weightedGapSum g (fun k => totalColCov k poly sub) (n - 1) :=
              (weightedGapSum_add g _ _ (n - 1)).symm
            have hpoly_sub_z :
                (rhsPoly : Int) + (rhsSub : Int) ≤
                (weightedGapSum g (fun k => totalColCov k poly sub) (n - 1) : Int) := by
              have hnat : rhsPoly + rhsSub ≤ weightedGapSum g (fun k => totalColCov k poly sub) (n - 1) := by
                rw [← hcov_add]
                exact Nat.add_le_add hp_le hs_le
              exact_mod_cast hnat
            rw [← gapSum_zero_eq_weighted_one] at hsl_le
            have hlt_M :
                (M : Int) * ((L - 1 : Nat) : Int) < (M : Int) * (gapSum g 0 (n - 1) : Int) := by
              omega
            by_cases hgoal : L ≤ gapSum g 0 (n - 1)
            · exact hgoal
            · have hle_L1 : gapSum g 0 (n - 1) ≤ L - 1 := by omega
              have hmul_le : (M : Int) * (gapSum g 0 (n - 1) : Int) ≤
                  (M : Int) * ((L - 1 : Nat) : Int) :=
                Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle_L1) (by omega)
              omega
    · have hbf : (Nat.ble 2 n && Nat.blt 0 M) = false := by
        cases hb : (Nat.ble 2 n && Nat.blt 0 M)
        · rfl
        · exact absurd hb hnM
      rw [hbf] at h
      cases h

/-! ## Inductive Proof Tree `CertTree` and Full Soundness Theorem -/

/-- Check that no fixed pair `(i, j)` (`0 <= i < j < n`) has `fixedSpanSum == some d`. -/
def noFixedRowEq (n : Nat) (fgVec : List Nat) (i d : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 =>
    let j := n - 1 - cnt
    match fixedSpanSum fgVec i (j - i) 0 with
    | some v => if v == d then false else noFixedRowEq n fgVec i d cnt
    | none => noFixedRowEq n fgVec i d cnt

def noFixedPairEq (n : Nat) (fgVec : List Nat) (d : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 =>
    let i := n - 1 - (cnt + 1)
    if noFixedRowEq n fgVec i d (cnt + 1) then
      noFixedPairEq n fgVec d cnt
    else false

private theorem noFixedRowEq_spec {n : Nat} {fgVec : List Nat} {i d cnt : Nat}
    (hbd : cnt ≤ n - 1 - i) (h : noFixedRowEq n fgVec i d cnt = true) :
    ∀ j, n - cnt ≤ j → j < n → fixedSpanSum fgVec i (j - i) 0 ≠ some d := by
  induction cnt with
  | zero => intro j hj1 hj2; omega
  | succ cnt ih =>
    simp only [noFixedRowEq] at h
    let j0 := n - 1 - cnt
    intro j hj1 hj2 hfs
    by_cases hjj0 : j = j0
    · subst hjj0
      change (match fixedSpanSum fgVec i (j0 - i) 0 with
              | some v => if v == d then false else noFixedRowEq n fgVec i d cnt
              | none => noFixedRowEq n fgVec i d cnt) = true at h
      rw [hfs] at h
      simp at h
    · change (match fixedSpanSum fgVec i (j0 - i) 0 with
              | some v => if v == d then false else noFixedRowEq n fgVec i d cnt
              | none => noFixedRowEq n fgVec i d cnt) = true at h
      cases hfs0 : fixedSpanSum fgVec i (j0 - i) 0 with
      | none =>
        rw [hfs0] at h
        exact ih (by omega) h j (by omega) hj2 hfs
      | some v0 =>
        rw [hfs0] at h
        by_cases hvd : v0 == d
        · simp [hvd] at h
        · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (by omega) h j (by omega) hj2 hfs

private theorem noFixedPairEq_spec {n : Nat} {fgVec : List Nat} {d cnt : Nat}
    (hbd : cnt ≤ n - 1) (h : noFixedPairEq n fgVec d cnt = true) :
    ∀ i j, n - 1 - cnt ≤ i → i < j → j < n → fixedSpanSum fgVec i (j - i) 0 ≠ some d := by
  induction cnt with
  | zero => intro i j hi hj1 hj2; omega
  | succ cnt ih =>
    simp only [noFixedPairEq] at h
    split at h
    · rename_i hrow
      intro i j hi hj1 hj2
      by_cases hii0 : i = n - 1 - (cnt + 1)
      · subst hii0
        exact noFixedRowEq_spec (by omega) hrow j (by omega) hj2
      · exact ih (by omega) h i j (by omega) hj1 hj2
    · cases h

/-- Inductive certificate tree for `GolombGapLowerBound n L`. -/
inductive CertTree where
  | conflictEx (i j : Nat) : CertTree
  | conflictDup (i1 j1 i2 j2 : Nat) : CertTree
  | dual (M : Nat)
         (poly : List (Nat × List (Nat × Nat × Nat)))
         (sub : List (Nat × Nat × Nat × Nat)) : CertTree
  | advance (i j : Nat) (child : CertTree) : CertTree
  | branch (useSym : Bool) (exChild : CertTree) (gapChildren : List (Nat × CertTree)) : CertTree

def gapChildrenKeys : List (Nat × CertTree) → List Nat
  | [] => []
  | (r, _) :: rest => r :: gapChildrenKeys rest

/-- Check that every unfixed gap `r < m` (with `r <= m - 1 - r` when `useSym = true`) appears in `keys`. -/
def checkAllUnfixedCovered (m : Nat) (useSym : Bool) (fgVec keys : List Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let need := (fgGet fgVec r == 0) && (!useSym || Nat.ble r (m - 1 - r))
    if (!need || memNat r keys) then
      checkAllUnfixedCovered m useSym fgVec keys r
    else false

private theorem checkAllUnfixedCovered_spec {m : Nat} {useSym : Bool} {fgVec keys : List Nat}
    {cnt : Nat} (h : checkAllUnfixedCovered m useSym fgVec keys cnt = true) :
    ∀ r < cnt, fgGet fgVec r = 0 → (useSym = false ∨ r ≤ m - 1 - r) → memNat r keys = true := by
  induction cnt with
  | zero => intro r hr; omega
  | succ cnt ih =>
    simp only [checkAllUnfixedCovered] at h
    split at h
    · rename_i hok
      intro r hr hz hsym
      by_cases hrc : r = cnt
      · subst hrc
        have hb0 : (fgGet fgVec r == 0) = true := beq_iff_eq.mpr hz
        have hbs : (!useSym || Nat.ble r (m - 1 - r)) = true := by
          rcases hsym with hf | hle
          · simp [hf]
          · simp [Nat.ble_eq, hle]
        simp [hb0, hbs] at hok
        exact hok
      · exact ih h r (by omega) hz hsym
    · cases h

/-- Pure-kernel recursive verifier for a `CertTree`. -/
def checkTreeNode (n L d : Nat) (fgVec ex : List Nat) (subLbs : List (Nat × Nat)) :
    CertTree → Bool
  | .conflictEx i j =>
    Nat.blt i j && Nat.blt j n &&
    match fixedSpanSum fgVec i (j - i) 0 with
    | some v => memNat v ex
    | none => false
  | .conflictDup i1 j1 i2 j2 =>
    Nat.blt i1 j1 && Nat.blt j1 n &&
    Nat.blt i2 j2 && Nat.blt j2 n &&
    (!(i1 == i2 && j1 == j2)) &&
    match fixedSpanSum fgVec i1 (j1 - i1) 0, fixedSpanSum fgVec i2 (j2 - i2) 0 with
    | some v1, some v2 => v1 == v2
    | _, _ => false
  | .dual M poly sub =>
    checkDualLeaf n L M d fgVec ex subLbs poly sub
  | .advance i j child =>
    Nat.ble (i + 2) j && Nat.blt j n &&
    (fixedSpanSum fgVec i (j - i) 0 == some d) &&
    checkTreeNode n L (d + 1) fgVec ex subLbs child
  | .branch useSym exChild gapChildren =>
    (if useSym then checkFgSym fgVec (n - 1) (n - 1) else true) &&
    noFixedPairEq n fgVec d (n - 1) &&
    checkAllUnfixedCovered (n - 1) useSym fgVec (gapChildrenKeys gapChildren) (n - 1) &&
    checkTreeNode n L (d + 1) fgVec (d :: ex) subLbs exChild &&
    checkGapChildren n L d fgVec ex subLbs gapChildren
where
  checkGapChildren (n L d : Nat) (fgVec ex : List Nat) (subLbs : List (Nat × Nat)) :
      List (Nat × CertTree) → Bool
    | [] => true
    | (r, ch) :: rest =>
      Nat.blt r (n - 1) &&
      (fgGet fgVec r == 0) &&
      checkTreeNode n L (d + 1) (fgSet fgVec r d) ex subLbs ch &&
      checkGapChildren n L d fgVec ex subLbs rest

/-- Top-level tree check starting at `(d = 1, fgVec = 0^(n-1), ex = [])`. -/
def checkTree (n L : Nat) (subLbs : List (Nat × Nat)) (root : CertTree) : Bool :=
  if L == 0 then true
  else Nat.ble 2 n && checkTreeNode n L 1 (fgInit (n - 1)) [] subLbs root

private theorem stateHolds_revG {n d : Nat} {g : Nat → Nat} {fgVec ex : List Nat}
    (hst : StateHolds n g d fgVec ex)
    (hsym : checkFgSym fgVec (n - 1) (n - 1) = true) :
    StateHolds n (revG n g) d fgVec ex := by
  have hfg_sym := checkFgSym_spec hsym
  rcases hst with ⟨hd, hlen, hfg, hex⟩
  refine ⟨hd, hlen, ?_, ?_⟩
  · intro k hk
    have hks : fgGet fgVec k = fgGet fgVec (n - 2 - k) := by
      have := hfg_sym k hk
      have hidx : n - 1 - 1 - k = n - 2 - k := by omega
      rw [hidx] at this
      exact this
    simp only [revG, hk, ↓reduceIte]
    rcases hfg (n - 2 - k) (by omega) with ⟨hz, hge⟩ | ⟨hp, hlt, heq⟩
    · exact Or.inl ⟨by omega, hge⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro x hx i j hij hjn
    rw [pairVal_revG g hij hjn]
    exact hex x hx (n - 1 - j) (n - 1 - i) (by omega) (by omega)

private theorem gap_le_gapSum (g : Nat → Nat) :
    ∀ (mLen t u : Nat), t ≤ u → u < t + mLen → g u ≤ gapSum g t mLen := by
  intro mLen
  induction mLen with
  | zero => intro t u htu hlt; omega
  | succ l ihl =>
    intro t u htu hlt
    simp only [gapSum]
    by_cases hut : u = t
    · subst hut; omega
    · have := ihl (t + 1) u (by omega) (by omega)
      omega

private theorem gapSum_gt_d_of_unfixed {n d : Nat} {g : Nat → Nat}
    (hpos : ∀ k < n - 1, 1 ≤ g k) :
    ∀ {i len : Nat}, 2 ≤ len → i + len ≤ n - 1 →
      (∀ k, i ≤ k → k < i + len → g k ≠ d) →
      (∃ r, i ≤ r ∧ r < i + len ∧ d + 1 ≤ g r) →
      d + 1 ≤ gapSum g i len := by
  intro i len h2 hbd _ ⟨r, hr1, hr2, hrd⟩
  cases len with
  | zero => omega
  | succ len =>
    by_cases hri : r = i
    · subst hri
      simp only [gapSum]
      have hpos1 : 1 ≤ gapSum g (r + 1) len := gapSum_pos_of_pos hpos (by omega) (by omega)
      omega
    · simp only [gapSum]
      have hi_pos : 1 ≤ g i := hpos i (by omega)
      have hle := gap_le_gapSum g len (i + 1) r (by omega) (by omega)
      omega

private theorem lookup_gapChild_sound {n L d : Nat} {fgVec ex : List Nat}
    {subLbs : List (Nat × Nat)} :
    ∀ (r : Nat) (children : List (Nat × CertTree)),
      memNat r (gapChildrenKeys children) = true →
      checkTreeNode.checkGapChildren n L d fgVec ex subLbs children = true →
      ∃ ch, (r, ch) ∈ children ∧
            r < n - 1 ∧
            fgGet fgVec r = 0 ∧
            checkTreeNode n L (d + 1) (fgSet fgVec r d) ex subLbs ch = true := by
  intro r children
  induction children with
  | nil => intro hm; cases hm
  | cons entry rest ih =>
    rcases entry with ⟨r0, ch0⟩
    intro hm hchk
    simp only [checkTreeNode.checkGapChildren, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hr0, hz0⟩, hch0⟩, hrest⟩
    simp only [gapChildrenKeys, memNat] at hm
    by_cases hrr0 : r == r0
    · have heq : r = r0 := eq_of_beq hrr0
      subst heq
      exact ⟨ch0, List.mem_cons_self .., hr0, hz0, hch0⟩
    · simp only [hrr0, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨ch, hmem, hr, hz, hch⟩ := ih hm hrest
      exact ⟨ch, List.mem_cons_of_mem _ hmem, hr, hz, hch⟩

private theorem checkTreeNode_sound {n L : Nat} (hn2 : 2 ≤ n) (subLbs : List (Nat × Nat))
    (hsub_ok : SubLbsValid subLbs) :
    (t : CertTree) → (d : Nat) → (fgVec ex : List Nat) → (g : Nat → Nat) →
      IsGolombGaps n g →
      StateHolds n g d fgVec ex →
      checkTreeNode n L d fgVec ex subLbs t = true →
      L ≤ gapSum g 0 (n - 1)
  | .conflictEx i j, _, fgVec, ex, g, _, hst, hchk => by
    simp only [checkTreeNode, Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨hij, hjn⟩, hmem⟩
    cases hfs : fixedSpanSum fgVec i (j - i) 0 with
    | none => rw [hfs] at hmem; cases hmem
    | some v =>
      rw [hfs] at hmem
      have hval : pairVal g i j = v := fixedSpanSum_eq_gapSum hst (by omega) hfs
      exact False.elim (hst.2.2.2 v hmem i j hij hjn hval)
  | .conflictDup i1 j1 i2 j2, _, fgVec, ex, g, hg, hst, hchk => by
    simp only [checkTreeNode, Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hi1, hj1⟩, hi2⟩, hj2⟩, hneq_b⟩, hv⟩
    cases hfs1 : fixedSpanSum fgVec i1 (j1 - i1) 0 with
    | none => rw [hfs1] at hv; cases hv
    | some v1 =>
      rw [hfs1] at hv
      cases hfs2 : fixedSpanSum fgVec i2 (j2 - i2) 0 with
      | none => rw [hfs2] at hv; cases hv
      | some v2 =>
        rw [hfs2] at hv
        have hv12 : v1 = v2 := eq_of_beq hv
        have hp1 : pairVal g i1 j1 = v1 := fixedSpanSum_eq_gapSum hst (by omega) hfs1
        have hp2 : pairVal g i2 j2 = v2 := fixedSpanSum_eq_gapSum hst (by omega) hfs2
        obtain ⟨hei, hej⟩ := hg.2 i1 j1 i2 j2 hi1 hj1 hi2 hj2 (by omega)
        subst hei; subst hej
        simp at hneq_b
  | .dual M poly sub, _, _, _, _, hg, hst, hchk =>
    checkDualLeaf_sound hg hst hsub_ok hchk
  | .advance i j child, d, fgVec, ex, g, hg, hst, hchk => by
    simp only [checkTreeNode, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hij2, hjn⟩, hfs⟩, hch⟩
    have hp_eq : pairVal g i j = d := fixedSpanSum_eq_gapSum hst (by omega) hfs
    have hst' : StateHolds n g (d + 1) fgVec ex := by
      rcases hst with ⟨hd, hlen, hfg, hex⟩
      refine ⟨by omega, hlen, ?_, hex⟩
      intro k hk
      rcases hfg k hk with ⟨hz, hdg⟩ | ⟨hp, hlt, heq⟩
      · left
        refine ⟨hz, ?_⟩
        by_cases hged : g k = d
        · have hp_k : pairVal g k (k + 1) = d := by
            simp [pairVal, gapSum, hged]
          obtain ⟨hei, hej⟩ := hg.2 k (k + 1) i j (by omega) (by omega) (by omega) hjn (by omega)
          omega
        · omega
      · exact Or.inr ⟨hp, by omega, heq⟩
    exact checkTreeNode_sound hn2 subLbs hsub_ok child (d + 1) fgVec ex g hg hst' hch
  | .branch useSym exChild gapChildren, d, fgVec, ex, g, hg, hst, hchk => by
    simp only [checkTreeNode, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hsym_b, hnofix⟩, hcov⟩, hex_chk⟩, hgap_chk⟩
    have hstep_gap :
        ∀ (g0 : Nat → Nat) (r0 : Nat),
          IsGolombGaps n g0 →
          StateHolds n g0 d fgVec ex →
          r0 < n - 1 →
          fgGet fgVec r0 = 0 →
          g0 r0 = d →
          StateHolds n g0 (d + 1) (fgSet fgVec r0 d) ex := by
      intro g0 r0 hg0 hst0 hr0 hz0 hgr0
      rcases hst0 with ⟨hd0, hlen0, hfg0, hex0⟩
      refine ⟨by omega, by rw [fgSet_length, hlen0], ?_, hex0⟩
      intro k hk
      by_cases hkr0 : k = r0
      · subst hkr0
        right
        rw [fgGet_fgSet_eq (by omega)]
        exact ⟨by omega, by omega, hgr0⟩
      · rw [fgGet_fgSet_ne hkr0]
        rcases hfg0 k hk with ⟨hz, hdg⟩ | ⟨hp, hlt, heq⟩
        · left
          refine ⟨hz, ?_⟩
          by_cases hgkd : g0 k = d
          · have hpk : pairVal g0 k (k + 1) = d := by simp [pairVal, gapSum, hgkd]
            have hpr : pairVal g0 r0 (r0 + 1) = d := by simp [pairVal, gapSum, hgr0]
            obtain ⟨hei, _⟩ := hg0.2 k (k + 1) r0 (r0 + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            exact absurd hei hkr0
          · omega
        · exact Or.inr ⟨hp, by omega, heq⟩
    by_cases hex_unfixed : ∃ r < n - 1, fgGet fgVec r = 0 ∧ g r = d
    · obtain ⟨r, hr, hzr, hgr⟩ := hex_unfixed
      by_cases hsym_case : useSym = false ∨ r ≤ n - 2 - r
      · have hsym_r' : useSym = false ∨ r ≤ n - 1 - 1 - r := by
          rcases hsym_case with hf | hle
          · exact Or.inl hf
          · exact Or.inr (by omega)
        have hmem_key := checkAllUnfixedCovered_spec hcov r hr hzr hsym_r'
        exact checkGapChildren_sound hn2 subLbs hsub_ok gapChildren d fgVec ex g r
          hg (hstep_gap g r hg hst hr hzr hgr) hmem_key hgap_chk
      · have huse_true : useSym = true := by
          cases useSym
          · exact absurd (Or.inl rfl) hsym_case
          · rfl
        have hr_gt : n - 2 - r < r := by
          cases useSym
          · cases huse_true
          · simp at hsym_case; omega
        rw [huse_true] at hsym_b
        simp only [↓reduceIte] at hsym_b
        let g' := revG n g
        let r' := n - 2 - r
        have hg' : IsGolombGaps n g' := isGolombGaps_revG hg
        have hst_g' : StateHolds n g' d fgVec ex := stateHolds_revG hst hsym_b
        have hr'_lt : r' < n - 1 := by omega
        have hfg_sym := checkFgSym_spec hsym_b r' hr'_lt
        have hidx : n - 1 - 1 - r' = r := by omega
        rw [hidx] at hfg_sym
        have hzr' : fgGet fgVec r' = 0 := by omega
        have hgr' : g' r' = d := by
          dsimp [g', revG]
          simp only [hr'_lt, ↓reduceIte]
          have : n - 2 - r' = r := by omega
          rw [this]
          exact hgr
        have hmem_key' := checkAllUnfixedCovered_spec hcov r' hr'_lt hzr' (Or.inr (by omega))
        have hlen_g' : L ≤ gapSum g' 0 (n - 1) :=
          checkGapChildren_sound hn2 subLbs hsub_ok gapChildren d fgVec ex g' r'
            hg' (hstep_gap g' r' hg' hst_g' hr'_lt hzr' hgr') hmem_key' hgap_chk
        have hrev_tot : gapSum g' 0 (n - 1) = gapSum g 0 (n - 1) := by
          dsimp [g']
          rw [gapSum_revG g 0 (n - 1) (by omega)]
          simp
        omega
    · -- No unfixed gap equals `d`: hence every unfixed gap is `>= d + 1`, and `pairVal g i j != d`!
      have hall_gt : ∀ r < n - 1, fgGet fgVec r = 0 → d + 1 ≤ g r := by
        intro r hr hzr
        rcases hst.2.2.1 r hr with ⟨_, hdg⟩ | ⟨hp, _, _⟩
        · by_cases hgrd : g r = d
          · exact False.elim (hex_unfixed ⟨r, hr, hzr, hgrd⟩)
          · omega
        · omega
      have hno_d : ∀ i j, i < j → j < n → pairVal g i j ≠ d := by
        intro i j hij hjn heq
        by_cases hj1 : j = i + 1
        · subst hj1
          have hgi : g i = d := by
            unfold pairVal at heq
            have : i + 1 - i = 1 := by omega
            rw [this] at heq
            simp [gapSum] at heq
            exact heq
          rcases hst.2.2.1 i (by omega) with ⟨hz, _⟩ | ⟨_, hlt, heq_f⟩
          · have := hall_gt i (by omega) hz
            omega
          · omega
        · -- `j - i >= 2`: check whether `fixedSpanSum fgVec i (j - i) 0` is `some` or `none`!
          cases hfs : fixedSpanSum fgVec i (j - i) 0 with
          | some v =>
            have hv_eq : pairVal g i j = v := fixedSpanSum_eq_gapSum hst (by omega) hfs
            have hvd : v = d := by omega
            subst hvd
            exact noFixedPairEq_spec (Nat.le_refl _) hnofix i j (by omega) hij hjn hfs
          | none =>
            -- At least one gap `r` in `[i, j)` has `fgGet fgVec r = 0`!
            have hex_free : ∃ r, i ≤ r ∧ r < j ∧ fgGet fgVec r = 0 := by
              have hfind : ∀ s len, fixedSpanSum fgVec s len 0 = none →
                  ∃ r, s ≤ r ∧ r < s + len ∧ fgGet fgVec r = 0 := by
                intro s len
                induction len generalizing s with
                | zero => intro hn; simp [fixedSpanSum] at hn
                | succ l ihl =>
                  intro hn
                  simp only [fixedSpanSum] at hn
                  by_cases hv0 : fgGet fgVec s == 0
                  · exact ⟨s, by omega, by omega, eq_of_beq hv0⟩
                  · simp only [hv0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hn
                    have hadd := fixedSpanSum_add fgVec (s + 1) l (fgGet fgVec s)
                    cases hsub : fixedSpanSum fgVec (s + 1) l 0 with
                    | some sv =>
                      rw [hsub] at hadd
                      rw [hadd] at hn
                      cases hn
                    | none =>
                      obtain ⟨r, hr1, hr2, hrz⟩ := ihl (s + 1) hsub
                      exact ⟨r, by omega, by omega, hrz⟩
              obtain ⟨r, hr1, hr2, hrz⟩ := hfind i (j - i) hfs
              exact ⟨r, hr1, by omega, hrz⟩
            obtain ⟨r, hr1, hr2, hrz⟩ := hex_free
            have hrd1 : d + 1 ≤ g r := hall_gt r (by omega) hrz
            have hsum_gt : d + 1 ≤ gapSum g i (j - i) :=
              gapSum_gt_d_of_unfixed hg.1 (by omega) (by omega)
                (fun k hk1 hk2 => by
                  rcases hst.2.2.1 k (by omega) with ⟨hzk, _⟩ | ⟨_, hlt, heqf⟩
                  · have := hall_gt k (by omega) hzk; omega
                  · omega)
                ⟨r, hr1, by omega, hrd1⟩
            unfold pairVal at heq
            omega
      have hst_ex : StateHolds n g (d + 1) fgVec (d :: ex) := by
        rcases hst with ⟨hd, hlen, hfg, hex⟩
        refine ⟨by omega, hlen, ?_, ?_⟩
        · intro k hk
          rcases hfg k hk with ⟨hz, _⟩ | ⟨hp, hlt, heq⟩
          · exact Or.inl ⟨hz, hall_gt k hk hz⟩
          · exact Or.inr ⟨hp, by omega, heq⟩
        · intro x hx i j hij hjn
          simp only [memNat] at hx
          by_cases hxd : x == d
          · have heqx : x = d := eq_of_beq hxd
            subst heqx
            exact hno_d i j hij hjn
          · simp only [hxd, Bool.false_eq_true, ↓reduceIte] at hx
            exact hex x hx i j hij hjn
      exact checkTreeNode_sound hn2 subLbs hsub_ok exChild (d + 1) fgVec (d :: ex) g hg hst_ex hex_chk
where
  checkGapChildren_sound {n L : Nat} (hn2 : 2 ≤ n) (subLbs : List (Nat × Nat))
      (hsub_ok : SubLbsValid subLbs) :
      (children : List (Nat × CertTree)) → (d : Nat) → (fgVec ex : List Nat) →
      (g0 : Nat → Nat) → (r0 : Nat) →
      IsGolombGaps n g0 →
      StateHolds n g0 (d + 1) (fgSet fgVec r0 d) ex →
      memNat r0 (gapChildrenKeys children) = true →
      checkTreeNode.checkGapChildren n L d fgVec ex subLbs children = true →
      L ≤ gapSum g0 0 (n - 1)
    | [], _, _, _, _, _, _, _, hm, _ => by cases hm
    | (r, ch) :: rest, d, fgVec, ex, g0, r0, hg0, hst0, hm, hchk => by
      simp only [checkTreeNode.checkGapChildren, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨_, _⟩, hch⟩, hrest⟩
      simp only [gapChildrenKeys, memNat] at hm
      by_cases hrr0 : r0 == r
      · have heq : r0 = r := eq_of_beq hrr0
        subst heq
        exact checkTreeNode_sound hn2 subLbs hsub_ok ch (d + 1) (fgSet fgVec r0 d) ex g0 hg0 hst0 hch
      · simp only [hrr0, Bool.false_eq_true, ↓reduceIte] at hm
        exact checkGapChildren_sound hn2 subLbs hsub_ok rest d fgVec ex g0 r0 hg0 hst0 hm hrest

/-- **Main Soundness Theorem of the Shifted-Rank Polymatroid Tree Verifier**:
Whenever `checkTree n L subLbs root = true` and `SubLbsValid subLbs`, every `n`-mark Golomb
ruler has length `>= L` (`GolombGapLowerBound n L`). -/
theorem golombGapLowerBound_of_checkTree {n L : Nat} {subLbs : List (Nat × Nat)} {root : CertTree}
    (hsub_ok : SubLbsValid subLbs)
    (h : checkTree n L subLbs root = true) :
    GolombGapLowerBound n L := by
  unfold checkTree at h
  by_cases hL0 : L = 0
  · subst hL0
    intro _ _
    exact Nat.zero_le _
  · have hbL : (L == 0) = false := beq_false_of_ne hL0
    rw [hbL] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨hn2, hroot⟩
    intro g hg
    have hinit : StateHolds n g 1 (fgInit (n - 1)) [] := by
      refine ⟨Nat.le_refl 1, fgInit_length (n - 1), ?_, ?_⟩
      · intro k hk
        exact Or.inl ⟨fgGet_fgInit (n - 1) k, hg.1 k hk⟩
      · intro x hx
        cases hx
    exact checkTreeNode_sound hn2 subLbs hsub_ok root 1 (fgInit (n - 1)) [] g hg hinit hroot

/-- Structurally recursive pure-kernel GMP bit-stream decoder for row-interval lists (`fuel >= list length`):
  - `x = 0`: end of list;
  - `x % 2 = 1` (6-bit frame `1 + 2 * hi`): emits `(i, i + 1, (x / 2) % 32)` and advances to `(i + 1, x / 64)`;
  - `x % 2 = 0` (`x > 0`, 17-bit frame `2 * (1 + i0 + 32 * lo + 1024 * hi)`): emits `(i0, lo, hi)` and advances to `(i0 + 1, x / 131072)`. -/
def decPacked : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, i, x =>
    if x == 0 then []
    else if x % 2 == 1 then
      (i, i + 1, (x / 2) % 32) :: decPacked fuel (i + 1) (x / 64)
    else
      let w := (x / 2) % 65536 - 1
      let i0 := w % 32
      (i0, (w / 32) % 32, w / 1024) :: decPacked fuel (i0 + 1) (x / 131072)

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core


