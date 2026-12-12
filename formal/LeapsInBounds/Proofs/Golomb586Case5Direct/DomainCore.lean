/- Verification-only finite-domain replay. No search oracle, native_decide, or added axioms.
   Candidate for Lean 4.35.0; local compilation and final axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Core

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

abbrev Domains := List (List ℤ)

@[expose] def domGet : Domains → Nat → List ℤ
  | [], _ => []
  | a :: _, 0 => a
  | _ :: d, n + 1 => domGet d n

@[expose] def domSet : Domains → Nat → List ℤ → Domains
  | [], _, _ => []
  | _ :: d, 0, vs => vs :: d
  | a :: d, n + 1, vs => a :: domSet d n vs

@[expose] def domAt (d : Domains) (i : Fin 29) : List ℤ := domGet d i.val

@[expose] def Fits (x : Coord) (d : Domains) : Prop :=
  d.length = 29 ∧ ∀ i : Fin 29, x i ∈ domAt d i

theorem domSet_length (d : Domains) (n : Nat) (vs : List ℤ) :
    (domSet d n vs).length = d.length := by
  induction d generalizing n with
  | nil => rfl
  | cons a d ih =>
    cases n <;> simp [domSet, ih]

theorem domGet_set_eq (d : Domains) (n : Nat) (vs : List ℤ) (hn : n < d.length) :
    domGet (domSet d n vs) n = vs := by
  induction d generalizing n with
  | nil => simp at hn
  | cons a d ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change domGet (domSet d n vs) n = vs
      apply ih
      simpa using hn

theorem domGet_set_ne (d : Domains) (n m : Nat) (vs : List ℤ) (hm : m ≠ n) :
    domGet (domSet d n vs) m = domGet d m := by
  induction d generalizing n m with
  | nil => rfl
  | cons a d ih =>
    cases n with
    | zero =>
      cases m with
      | zero => exact (hm rfl).elim
      | succ m => rfl
    | succ n =>
      cases m with
      | zero => rfl
      | succ m =>
        change domGet (domSet d n vs) m = domGet d m
        apply ih
        intro he
        exact hm (congrArg Nat.succ he)

theorem fits_update {x : Coord} {d : Domains} (hf : Fits x d)
    (i : Fin 29) (vs : List ℤ) (hm : x i ∈ vs) :
    Fits x (domSet d i.val vs) := by
  have hi : i.val < d.length := by rw [hf.1]; exact i.isLt
  refine ⟨?_, ?_⟩
  · rw [domSet_length, hf.1]
  · intro j
    by_cases he : j = i
    · subst j
      simpa only [domAt, domGet_set_eq d i.val vs hi] using hm
    · have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
      simpa only [domAt, domGet_set_ne d i.val j.val vs hv] using hf.2 j

theorem fits_single {x : Coord} {d : Domains} {i : Fin 29} {v : ℤ}
    (hf : Fits x d) (hv : x i = v) : Fits x (domSet d i.val [v]) := by
  exact fits_update hf i [v] (by simp [hv])

@[expose] def over (f : Fin 29 → List ℤ) (i : Fin 29) (v : ℤ) : Fin 29 → List ℤ :=
  fun j => if j = i then [v] else f j

theorem over_fits {x : Coord} {f : Fin 29 → List ℤ} {i : Fin 29} {v : ℤ}
    (hf : ∀ k, x k ∈ f k) (hv : x i = v) : ∀ k, x k ∈ over f i v k := by
  intro j
  by_cases he : j = i
  · subst j
    simp [over, hv]
  · simpa [over, he] using hf j

@[expose] def firstVal : List ℤ → ℤ
  | [] => 0
  | a :: _ => a

theorem firstVal_eq_of_mem_single {z : ℤ} {vs : List ℤ} (hm : z ∈ vs)
    (hn : vs.length = 1) : z = firstVal vs := by
  cases vs with
  | nil => simp at hn
  | cons v vs =>
    cases vs with
    | nil => simpa [firstVal] using hm
    | cons w ws =>
      simp only [List.length_cons] at hn
      omega

-- A packed witness is four ordered-pair indices (five bits each).
-- The independent replay additionally checks the original encoding range.
-- Even malformed indices cannot make the Lean implication unsound: the
-- actual indices used below still have to satisfy all collision conditions.
@[expose] def unpack (w q : Nat) : Fin 29 :=
  ⟨(w / q % 32) % 29, Nat.mod_lt _ (by decide)⟩

@[expose] def clashCheck (f : Fin 29 → List ℤ) (w : Nat) : Bool :=
  let i := unpack w 32768
  let j := unpack w 1024
  let k := unpack w 32
  let l := unpack w 1
  decide ((f i).length = 1 ∧ (f j).length = 1 ∧
    (f k).length = 1 ∧ (f l).length = 1 ∧ i < j ∧ k < l ∧
    firstVal (f j) - firstVal (f i) = firstVal (f l) - firstVal (f k) ∧
    (i ≠ k ∨ j ≠ l))

theorem clashCheck_sound {x : Coord} (h : Valid x) {f : Fin 29 → List ℤ}
    (hf : ∀ k, x k ∈ f k) {w : Nat} (hc : clashCheck f w = true) : False := by
  unfold clashCheck at hc
  dsimp only at hc
  have hp := of_decide_eq_true hc
  rcases hp with ⟨hi, hj, hk, hl, hij, hkl, he, hne⟩
  exact clash h (firstVal_eq_of_mem_single (hf _) hi)
    (firstVal_eq_of_mem_single (hf _) hj)
    (firstVal_eq_of_mem_single (hf _) hk)
    (firstVal_eq_of_mem_single (hf _) hl) hij hkl he hne

@[expose] def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

theorem zipAll_mem {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (h : zipAll f as bs = true) {a : α} (ha : a ∈ as) :
    ∃ b : β, b ∈ bs ∧ f a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons a0 as ih =>
    cases bs with
    | nil => simp [zipAll] at h
    | cons b0 bs =>
      have hh : f a0 b0 = true ∧ zipAll f as bs = true := by
        simpa [zipAll] using h
      rcases List.mem_cons.mp ha with he | hm
      · subst a
        exact ⟨b0, by simp, hh.1⟩
      · obtain ⟨b, hb, hfb⟩ := ih hh.2 hm
        exact ⟨b, List.mem_cons.mpr (Or.inr hb), hfb⟩

theorem all_mem {α : Type} {f : α → Bool} {xs : List α}
    (h : xs.all f = true) {a : α} (ha : a ∈ xs) : f a = true := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hh : f b = true ∧ xs.all f = true := by simpa using h
    rcases List.mem_cons.mp ha with he | hm
    · subst a
      exact hh.1
    · exact ih hh.2 hm

-- Consecutive eliminations for the same variable/support variable are batched.
structure Group where
  i : Fin 29
  j : Option (Fin 29)
  entries : List (ℤ × List Nat)

@[expose] def entryCheck (d : Domains) (i : Fin 29) (j : Option (Fin 29))
    (e : ℤ × List Nat) : Bool :=
  let f := over (domAt d) i e.1
  match j with
  | none =>
    match e.2 with
    | [w] => clashCheck f w
    | _ => false
  | some k => zipAll (fun v w => clashCheck (over f k v) w) (domAt d k) e.2

theorem entryCheck_forbidden {x : Coord} (h : Valid x) {d : Domains}
    (hf : Fits x d) {i : Fin 29} {j : Option (Fin 29)} {e : ℤ × List Nat}
    (hc : entryCheck d i j e = true) : x i ≠ e.1 := by
  rcases e with ⟨v, ws⟩
  intro hv
  have hf' : ∀ k, x k ∈ over (domAt d) i v k := over_fits hf.2 hv
  cases j with
  | none =>
    cases ws with
    | nil => simp [entryCheck] at hc
    | cons w ws =>
      cases ws with
      | nil =>
        have hw : clashCheck (over (domAt d) i v) w = true := by
          simpa [entryCheck] using hc
        exact clashCheck_sound h hf' hw
      | cons w' ws => simp [entryCheck] at hc
  | some j =>
    have hz : zipAll (fun z w => clashCheck (over (over (domAt d) i v) j z) w)
        (domAt d j) ws = true := by simpa [entryCheck] using hc
    obtain ⟨w, _, hw⟩ := zipAll_mem hz (hf.2 j)
    have hf'' : ∀ k, x k ∈ over (over (domAt d) i v) j (x j) k :=
      over_fits hf' rfl
    exact clashCheck_sound h hf'' hw

@[expose] def groupCheck (d : Domains) (g : Group) : Bool :=
  g.entries.all (entryCheck d g.i g.j)

@[expose] def pruneD (d : Domains) (g : Group) : Domains :=
  domSet d g.i.val ((domAt d g.i).filter (fun v => decide (v ∉ g.entries.map Prod.fst)))

theorem groupCheck_sound {x : Coord} (h : Valid x) {d : Domains} (hf : Fits x d)
    {g : Group} (hc : groupCheck d g = true) : Fits x (pruneD d g) := by
  have hn : x g.i ∉ g.entries.map Prod.fst := by
    intro hm
    obtain ⟨e, he, hv⟩ := List.mem_map.mp hm
    have hh : entryCheck d g.i g.j e = true := all_mem hc he
    exact (entryCheck_forbidden h hf hh) hv.symm
  unfold pruneD
  apply fits_update hf
  exact List.mem_filter.mpr ⟨hf.2 _, by simpa using hn⟩

@[expose] def applyGroups : Domains → List Group → Option Domains
  | d, [] => some d
  | d, g :: gs => if groupCheck d g then applyGroups (pruneD d g) gs else none

theorem applyGroups_sound {x : Coord} (h : Valid x) {d d' : Domains}
    {gs : List Group} (hf : Fits x d) (hc : applyGroups d gs = some d') : Fits x d' := by
  induction gs generalizing d with
  | nil =>
    have he : d = d' := by simpa [applyGroups] using hc
    simpa [he] using hf
  | cons g gs ih =>
    by_cases hg : groupCheck d g = true
    · have hh : applyGroups (pruneD d g) gs = some d' := by
        simpa [applyGroups, hg] using hc
      exact ih (d := pruneD d g) (groupCheck_sound h hf hg) hh
    · simp [applyGroups, hg] at hc

inductive Cert where
  | empty (gs : List Group) (i : Fin 29)
  | collision (gs : List Group) (w : Nat)
  | split (gs : List Group) (i : Fin 29) (children : List Cert)

-- Fuel is only a conservative recursion bound. Running out of fuel rejects.
@[expose] def checkTree : Nat → Domains → Cert → Bool
  | 0, _, _ => false
  | n + 1, d, .empty gs i =>
    match applyGroups d gs with
    | none => false
    | some dd => decide (domAt dd i = [])
  | n + 1, d, .collision gs w =>
    match applyGroups d gs with
    | none => false
    | some dd => clashCheck (domAt dd) w
  | n + 1, d, .split gs i children =>
    match applyGroups d gs with
    | none => false
    | some dd => zipAll (fun v c => checkTree n (domSet dd i.val [v]) c) (domAt dd i) children

theorem checkTree_sound (n : Nat) {x : Coord} (h : Valid x) {d : Domains} {t : Cert}
    (hf : Fits x d) (hc : checkTree n d t = true) : False := by
  induction n generalizing d t with
  | zero => simp [checkTree] at hc
  | succ n ih =>
    cases t with
    | empty gs i =>
      cases he : applyGroups d gs with
      | none => simp [checkTree, he] at hc
      | some dd =>
        have hh : decide (domAt dd i = []) = true := by simpa [checkTree, he] using hc
        have hn : domAt dd i = [] := of_decide_eq_true hh
        have hm := (applyGroups_sound h hf he).2 i
        rw [hn] at hm
        simp at hm
    | collision gs w =>
      cases he : applyGroups d gs with
      | none => simp [checkTree, he] at hc
      | some dd =>
        have hh : clashCheck (domAt dd) w = true := by simpa [checkTree, he] using hc
        exact clashCheck_sound h (applyGroups_sound h hf he).2 hh
    | split gs i children =>
      cases he : applyGroups d gs with
      | none => simp [checkTree, he] at hc
      | some dd =>
        have hdd : Fits x dd := applyGroups_sound h hf he
        have hh : zipAll (fun v c => checkTree n (domSet dd i.val [v]) c)
            (domAt dd i) children = true := by simpa [checkTree, he] using hc
        obtain ⟨child, _, hchild⟩ := zipAll_mem hh (hdd.2 i)
        exact ih (d := domSet dd i.val [x i]) (t := child) (fits_single hdd rfl) hchild

end LeapsInBounds.Proofs.Golomb586Case5Direct

#print axioms LeapsInBounds.Proofs.Golomb586Case5Direct.checkTree_sound
