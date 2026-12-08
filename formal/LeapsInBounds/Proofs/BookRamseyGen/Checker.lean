module

public import LeapsInBounds.Proofs.BookRamseyGen.Page

/-!
# R(B_m, B_n) <= N, generic cell: soundness of the certificate checker

The list manipulations of `leafOk` (fuel merge sort, pairwise merges, merging equal keys, balanced sums) preserve
the value `∑ c * f key`; with row soundness and the box this gives the Farkas contradiction.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- Value of a list of `(key, coefficient)` under a count vector `f`. -/
def lval (f : ℕ → ℤ) (l : List (ℕ × ℤ)) : ℤ := (l.map (fun kc => kc.2 * f kc.1)).sum

omit [Cell] in
theorem lval_append (f : ℕ → ℤ) (l₁ l₂ : List (ℕ × ℤ)) : lval f (l₁ ++ l₂) = lval f l₁ + lval f l₂ := by
  simp [lval]

omit [Cell] in
theorem lval_perm (f : ℕ → ℤ) {l₁ l₂ : List (ℕ × ℤ)} (h : l₁.Perm l₂) : lval f l₁ = lval f l₂ :=
  (h.map _).sum_eq

omit [Cell] in
theorem mergeF_perm : ∀ (n : ℕ) (xs ys : List (ℕ × ℤ)), (mergeF n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [mergeF]
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeF
    split
    · exact (mergeF_perm n xs (y :: ys)).cons x
    · exact ((mergeF_perm n (x :: xs) ys).cons y).trans List.perm_middle.symm

omit [Cell] in
theorem msortF_perm : ∀ (n : ℕ) (l : List (ℕ × ℤ)), (msortF n l).Perm l
  | 0, l => by simp [msortF]
  | n + 1, l => by
    unfold msortF
    split
    · exact List.Perm.refl l
    · refine (mergeF_perm _ _ _).trans ?_
      refine ((msortF_perm n _).append (msortF_perm n _)).trans ?_
      rw [List.take_append_drop]

omit [Cell] in
theorem pairMerge_perm : ∀ (ls : List (List (ℕ × ℤ))), (pairMerge ls).flatten.Perm ls.flatten
  | [] => by simp [pairMerge]
  | [x] => by simp [pairMerge]
  | a :: b :: rest => by
    simp only [pairMerge, List.flatten_cons, ← List.append_assoc]
    exact (mergeF_perm _ a b).append (pairMerge_perm rest)

omit [Cell] in
theorem mergeAll_perm : ∀ (n : ℕ) (ls : List (List (ℕ × ℤ))), (mergeAll n ls).Perm ls.flatten
  | 0, ls => by simp [mergeAll]
  | _ + 1, [] => by simp [mergeAll]
  | _ + 1, [x] => by simp [mergeAll]
  | n + 1, a :: b :: rest => by
    unfold mergeAll
    exact (mergeAll_perm n _).trans (pairMerge_perm (a :: b :: rest))

omit [Cell] in
theorem mergeKeysAux_lval (f : ℕ → ℤ) : ∀ (k : ℕ) (c : ℤ) (rest : List (ℕ × ℤ)),
    lval f (mergeKeysAux k c rest) = c * f k + lval f rest
  | k, c, [] => by simp [mergeKeysAux, lval]
  | k, c, (k', c') :: rest => by
    unfold mergeKeysAux
    split
    · rename_i h; subst h
      rw [mergeKeysAux_lval f k (c + c') rest]
      simp [lval]; ring
    · rw [show lval f ((k, c) :: mergeKeysAux k' c' rest) = c * f k + lval f (mergeKeysAux k' c' rest) by
        simp [lval], mergeKeysAux_lval f k' c' rest]
      simp [lval]

omit [Cell] in
theorem mergeKeys_lval (f : ℕ → ℤ) (l : List (ℕ × ℤ)) : lval f (mergeKeys l) = lval f l := by
  cases l with
  | nil => simp [mergeKeys, lval]
  | cons kc rest => obtain ⟨k, c⟩ := kc; simp only [mergeKeys]; rw [mergeKeysAux_lval]; simp [lval]

omit [Cell] in
theorem pairSum_sum : ∀ (l : List ℤ), (pairSum l).sum = l.sum
  | [] => by simp [pairSum]
  | [x] => by simp [pairSum]
  | a :: b :: rest => by simp [pairSum, pairSum_sum rest]; ring

omit [Cell] in
theorem sumAll_eq : ∀ (n : ℕ) (l : List ℤ), sumAll n l = l.sum
  | 0, l => by simp [sumAll, List.sum_eq_foldl]
  | _ + 1, [] => by simp [sumAll]
  | _ + 1, [x] => by simp [sumAll]
  | n + 1, a :: b :: rest => by
    unfold sumAll
    rw [sumAll_eq n, pairSum_sum]

omit [Cell] in
theorem lval_scale (f : ℕ → ℤ) (y : ℤ) : ∀ (l : List (ℕ × ℤ)),
    lval f (l.map (fun kc => (kc.1, y * kc.2))) = y * lval f l
  | [] => by simp [lval]
  | kc :: rest => by
    have := lval_scale f y rest
    simp only [lval, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; ring

omit [Cell] in
theorem lval_flatten (f : ℕ → ℤ) : ∀ (ls : List (List (ℕ × ℤ))), lval f ls.flatten = (ls.map (lval f)).sum
  | [] => by simp [lval]
  | l :: ls => by rw [List.flatten_cons, lval_append, lval_flatten f ls]; simp

/-! ## Row soundness, the box, and the Farkas contradiction -/

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every row that passes `tagOk` is an identity of the counts. -/
theorem row_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (tag : Tag) (h : p.tagOk tag = true) :
    rowVal G p cl (p.row tag) = (p.row tag).2 := by
  have hk := F.hk
  cases tag with
  | size a =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_size G F h.1 h.2
  | pairs a b =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_pairs G F h.1 h.2
  | psym a b e t =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_psym G p cl h.1.1.1 h.1.1.2 h.1.2 h.2
  | red a b =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_red G F h.1 h.2
  | rho a =>
    simp only [Prof.tagOk, decide_eq_true_eq] at h
    exact row_rho G F h
  | wedge a b e1 c e2 =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_wedge G F h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | page a b e e1 e2 =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_page G F h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | triples a b c =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_triples G F h.1.1 h.1.2 h.2
  | ysym1 a b c e1 e2 e3 =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_ysym1 G p cl h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | ysym2 a b c e1 e2 e3 =>
    simp only [Prof.tagOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact row_ysym2 G p cl h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

omit [LinearOrder V] in
theorem class_le {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (a : ℕ) : #(univ.filter (fun v => cl v = a)) ≤ p.h a := by
  by_cases ha : a < p.k
  · have := F.hsz a ha; omega
  · have : univ.filter (fun v => cl v = a) = ∅ := by
      rw [filter_eq_empty_iff]; intro v _ hv; have := F.hcl v; omega
    rw [this]; simp

omit [LinearOrder V] in
/-- Every count lies in the default box `[0, upper]`. -/
theorem cnt_le_upper {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (key : ℕ) : cnt G p cl key ≤ p.upper key := by
  have mono2 : ∀ (a b : ℕ), #(univ.filter (fun v => cl v = a)) * (#(univ.filter (fun v => cl v = b)) -
      (if b = a then 1 else 0)) ≤ p.h a * p.bound a b := fun a b =>
    Nat.mul_le_mul (class_le G F a) (Nat.sub_le_sub_right (class_le G F b) _)
  unfold cnt Prof.upper
  split_ifs with h0 h1
  · simp only [Nat.cast_le]
    refine le_trans (card_le_card ?_) (class_le G F _)
    intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.1
  · simp only [Nat.cast_le]
    refine le_trans (card_le_card ?_) (le_trans (pairs_card cl (key / 3 / 16 / 2 / 16) (key / 3 / 16 / 2 % 16)).le
      (mono2 _ _))
    intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · simp only [Nat.cast_le]
    rw [show key / 3 / 2 / 2 / 2 = key / 3 / 8 by omega]
    refine le_trans (card_le_card ?_) (le_trans (triples_card cl (key / 3 / 8 / 16 / 16) (key / 3 / 8 / 16 % 16)
      (key / 3 / 8 % 16)).le ?_)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
    · exact Nat.mul_le_mul (mono2 _ _) (Nat.sub_le_sub_right (Nat.sub_le_sub_right (class_le G F _) _) _)

omit [LinearOrder V] in
theorem cnt_nonneg (p : Prof) (cl : V → ℕ) (key : ℕ) : 0 ≤ cnt G p cl key := by
  unfold cnt; split_ifs <;> positivity

/-- The branch bounds hold for the graph. -/
def Valid (p : Prof) (cl : V → ℕ) (bs : Bounds) : Prop :=
  ∀ x ∈ bs, (x.2.1 : ℤ) ≤ cnt G p cl x.1 ∧ cnt G p cl x.1 ≤ x.2.2

omit [LinearOrder V] in
theorem box_valid {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {bs : Bounds} (hv : Valid G p cl bs) (key : ℕ) :
    ((boxOf p bs key).1 : ℤ) ≤ cnt G p cl key ∧ cnt G p cl key ≤ (boxOf p bs key).2 := by
  unfold boxOf
  split
  · rename_i x lo hi heq
    have hp := List.find?_some heq
    have hm := List.mem_of_find?_eq_some heq
    simp only [decide_eq_true_eq] at hp
    have := hv _ hm
    simp only at this hp ⊢
    rw [hp] at this
    exact this
  · exact ⟨cnt_nonneg G p cl key, cnt_le_upper G F key⟩

theorem leaf_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {bs : Bounds} (hv : Valid G p cl bs)
    {ys : List (Tag × ℤ)} (h : leafOk p bs ys = true) : False := by
  unfold leafOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hlt⟩ := h
  rw [sumAll_eq, sumAll_eq] at hlt
  set f := cnt G p cl with hf
  set rowsL := ys.map (fun ty => (msortF 20 (p.row ty.1).1).map (fun kc => (kc.1, ty.2 * kc.2))) with hrows
  have rhs : (ys.map (fun ty => ty.2 * (p.row ty.1).2)).sum = lval f (mergeKeys (mergeAll 30 rowsL)) := by
    rw [mergeKeys_lval, lval_perm f (mergeAll_perm 30 rowsL), lval_flatten, hrows, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ty hty
    simp only [Function.comp]
    rw [lval_scale, lval_perm f (msortF_perm 20 _), ← row_sound G F ty.1 (hok ty hty)]
    rfl
  rw [rhs] at hlt
  have le : lval f (mergeKeys (mergeAll 30 rowsL)) ≤ ((mergeKeys (mergeAll 30 rowsL)).map (fun kc =>
      max (kc.2 * ((boxOf p bs kc.1).1 : ℤ)) (kc.2 * ((boxOf p bs kc.1).2 : ℤ)))).sum := by
    unfold lval
    apply List.sum_le_sum
    intro kc _
    obtain ⟨b1, b2⟩ := box_valid G F hv kc.1
    rcases le_total 0 kc.2 with hc | hc
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left b2 hc)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left b1 hc)
  exact absurd hlt (not_lt.mpr le)

theorem cert_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) :
    ∀ (c : Cert) (bs : Bounds), Valid G p cl bs → certOk p bs c = true → False
  | .leaf _, _, hv, h => leaf_sound G F hv h
  | .split key s le ge, bs, hv, h => by
    simp only [certOk, Bool.and_eq_true] at h
    obtain ⟨b1, b2⟩ := box_valid G F hv key
    by_cases hs : cnt G p cl key ≤ s
    · refine cert_sound F le _ ?_ h.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [Nat.cast_min]; exact ⟨b1, le_min b2 hs⟩
      · exact hv x hx
    · refine cert_sound F ge _ ?_ h.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [Nat.cast_max]
        refine ⟨max_le b1 (by push_cast; omega), b2⟩
      · exact hv x hx
  | .empty, bs, hv, h => by
    simp only [certOk, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx, hlt⟩ := h
    have := hv x hx
    omega

/-- A checked certificate for profile `p` rules out every graph fitting `p`. -/
theorem cert_rules_out {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {c : Cert} (h : certOk p [] c = true) : False :=
  cert_sound G F c [] (by simp [Valid]) h

end LeapsInBounds.Proofs.BookRamseyGen
