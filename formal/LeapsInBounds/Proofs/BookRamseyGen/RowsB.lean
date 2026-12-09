module

public import LeapsInBounds.Proofs.BookRamseyGen.RowsA

/-!
# R(B_m, B_n) <= N, generic cell: soundness of the rows `psym`, `ysym1`, `ysym2`, `triples`
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Cell] [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem colN_symm (u v : V) : colN G u v = colN G v u := by simp [colN, G.adj_comm]

omit [LinearOrder V] in
theorem tN_symm (u v : V) : tN G u v = tN G v u := by simp [tN, tdef_symm G u v]

omit [LinearOrder V] in
theorem NP_symm (cl : V → ℕ) (a b e t : ℕ) : NP G cl a b e t = NP G cl b a e t := by
  unfold NP
  apply card_equiv (Equiv.prodComm V V)
  intro x
  simp only [mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    colN_symm G x.1 x.2, tN_symm G x.1 x.2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨Ne.symm h1, h3, h2, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨Ne.symm h1, h3, h2, h4, h5⟩

omit [LinearOrder V] in
theorem row_psym (p : Prof) (cl : V → ℕ) {a b e t : ℕ} (ha : a < 16) (hb : b < 16) (he : e < 2)
    (ht : t < 16) : rowVal G p cl (p.row (.psym a b e t)) = (p.row (.psym a b e t)).2 := by
  simp only [rowVal, Prof.row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [cnt_keyP G p cl hb he ht, cnt_keyP G p cl ha he ht, NP_symm G cl a b e t]
  ring

/-- Swap the first two vertices of a triple. -/
def swap12 : V × V × V ≃ V × V × V where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swap the last two vertices of a triple. -/
def swap23 : V × V × V ≃ V × V × V where
  toFun x := (x.1, x.2.2, x.2.1)
  invFun x := (x.1, x.2.2, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Cell] [LinearOrder V] in
theorem NY_swap12 (cl : V → ℕ) (a b c e1 e2 e3 : ℕ) :
    NY G cl a b c e1 e2 e3 = NY G cl b a c e1 e3 e2 := by
  unfold NY
  apply card_equiv swap12
  intro x
  simp only [mem_filter, mem_univ, true_and, swap12, Equiv.coe_fn_mk, colN_symm G x.2.1 x.1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨Ne.symm h1, h3, h2, h5, h4, h6, h7, h9, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨Ne.symm h1, h3, h2, h5, h4, h6, h7, h9, h8⟩

omit [Cell] [LinearOrder V] in
theorem NY_swap23 (cl : V → ℕ) (a b c e1 e2 e3 : ℕ) :
    NY G cl a b c e1 e2 e3 = NY G cl a c b e2 e1 e3 := by
  unfold NY
  apply card_equiv swap23
  intro x
  simp only [mem_filter, mem_univ, true_and, swap23, Equiv.coe_fn_mk, colN_symm G x.2.2 x.2.1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h2, h1, Ne.symm h3, h4, h6, h5, h8, h7, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h2, h1, Ne.symm h3, h4, h6, h5, h8, h7, h9⟩

omit [LinearOrder V] in
theorem row_ysym1 (p : Prof) (cl : V → ℕ) {a b c e1 e2 e3 : ℕ} (ha : a < 16) (hb : b < 16) (hc : c < 16)
    (h1 : e1 < 2) (h2 : e2 < 2) (h3 : e3 < 2) :
    rowVal G p cl (p.row (.ysym1 a b c e1 e2 e3)) = (p.row (.ysym1 a b c e1 e2 e3)).2 := by
  simp only [rowVal, Prof.row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [cnt_keyY G p cl hb hc h1 h2 h3, cnt_keyY G p cl ha hc h1 h3 h2, NY_swap12 G cl a b c e1 e2 e3]
  ring

omit [LinearOrder V] in
theorem row_ysym2 (p : Prof) (cl : V → ℕ) {a b c e1 e2 e3 : ℕ} (hb : b < 16) (hc : c < 16)
    (h1 : e1 < 2) (h2 : e2 < 2) (h3 : e3 < 2) :
    rowVal G p cl (p.row (.ysym2 a b c e1 e2 e3)) = (p.row (.ysym2 a b c e1 e2 e3)).2 := by
  simp only [rowVal, Prof.row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [cnt_keyY G p cl hb hc h1 h2 h3, cnt_keyY G p cl hc hb h2 h1 h3, NY_swap23 G cl a b c e1 e2 e3]
  ring

omit [Cell] [LinearOrder V] in
theorem card_class_erase (cl : V → ℕ) (c : ℕ) (u : V) :
    #(univ.filter (fun w => cl w = c ∧ w ≠ u)) =
      #(univ.filter (fun w => cl w = c)) - (if cl u = c then 1 else 0) := by
  have : univ.filter (fun w => cl w = c ∧ w ≠ u) = (univ.filter (fun w => cl w = c)).erase u := by
    ext w; simp [and_comm]
  rw [this, card_erase_eq_ite]
  simp only [mem_filter, mem_univ, true_and]
  split_ifs <;> simp

omit [Cell] [LinearOrder V] in
theorem card_class_erase2 (cl : V → ℕ) (c : ℕ) {u v : V} (ne : u ≠ v) :
    #(univ.filter (fun w => cl w = c ∧ w ≠ u ∧ w ≠ v)) =
      #(univ.filter (fun w => cl w = c)) - (if cl u = c then 1 else 0) - (if cl v = c then 1 else 0) := by
  have : univ.filter (fun w => cl w = c ∧ w ≠ u ∧ w ≠ v) =
      (univ.filter (fun w => cl w = c ∧ w ≠ u)).erase v := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
  rw [this, card_erase_eq_ite, card_class_erase]
  simp only [mem_filter, mem_univ, true_and]
  by_cases hv : cl v = c <;> simp [hv, Ne.symm ne]

omit [Cell] [LinearOrder V] in
/-- Ordered triples of distinct vertices in classes `a`, `b`, `c`. -/
theorem triples_card (cl : V → ℕ) (a b c : ℕ) :
    #(univ.filter (fun x : V × V × V => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
      cl x.1 = a ∧ cl x.2.1 = b ∧ cl x.2.2 = c)) =
    #(univ.filter (fun v => cl v = a)) * (#(univ.filter (fun v => cl v = b)) - (if b = a then 1 else 0)) *
      (#(univ.filter (fun v => cl v = c)) - (if c = a then 1 else 0) - (if c = b then 1 else 0)) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have inner : ∀ u v : V, (∑ w : V, if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ cl u = a ∧ cl v = b ∧ cl w = c then 1 else 0) =
      if cl u = a ∧ cl v = b ∧ u ≠ v then
        #(univ.filter (fun v => cl v = c)) - (if c = a then 1 else 0) - (if c = b then 1 else 0) else 0 := by
    intro u v
    by_cases h : cl u = a ∧ cl v = b ∧ u ≠ v
    · rw [ite_eq_left h]
      obtain ⟨ha, hb, ne⟩ := h
      rw [← card_filter]
      rw [show univ.filter (fun w => u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ cl u = a ∧ cl v = b ∧ cl w = c) =
          univ.filter (fun w => cl w = c ∧ w ≠ u ∧ w ≠ v) from by
        ext w; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, h3, _, _, h6⟩; exact ⟨h6, Ne.symm h2, Ne.symm h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨ne, Ne.symm h2, Ne.symm h3, ha, hb, h1⟩]
      rw [card_class_erase2 cl c ne, ha, hb]
      simp only [@eq_comm _ a c, @eq_comm _ b c]
    · rw [ite_eq_right h]
      apply sum_eq_zero; intro w _
      rw [ite_eq_right]; rintro ⟨h1, _, _, h4, h5, _⟩; exact h ⟨h4, h5, h1⟩
  simp only [inner]
  have mid : ∀ u : V, (∑ v : V, if cl u = a ∧ cl v = b ∧ u ≠ v then
      #(univ.filter (fun v => cl v = c)) - (if c = a then 1 else 0) - (if c = b then 1 else 0) else 0) =
      if cl u = a then (#(univ.filter (fun v => cl v = b)) - (if b = a then 1 else 0)) *
        (#(univ.filter (fun v => cl v = c)) - (if c = a then 1 else 0) - (if c = b then 1 else 0)) else 0 := by
    intro u
    by_cases ha : cl u = a
    · rw [ite_eq_left ha, ← sum_filter, sum_const, smul_eq_mul]
      congr 1
      rw [show univ.filter (fun v => cl u = a ∧ cl v = b ∧ u ≠ v) = univ.filter (fun v => cl v = b ∧ v ≠ u)
        from by ext v; simp only [mem_filter, mem_univ, true_and]; constructor
                · rintro ⟨_, h2, h3⟩; exact ⟨h2, Ne.symm h3⟩
                · rintro ⟨h2, h3⟩; exact ⟨ha, h2, Ne.symm h3⟩]
      rw [card_class_erase, ha]
      simp only [@eq_comm _ a b]
    · rw [ite_eq_right ha]
      apply sum_eq_zero; intro v _; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact ha h1
  simp only [mid]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_assoc]

omit [Cell] [LinearOrder V] in
theorem NY_cast (cl : V → ℕ) (a b c e1 e2 e3 : ℕ) : (NY G cl a b c e1 e2 e3 : ℤ) =
    ∑ x : V × V × V, if (x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧ cl x.1 = a ∧ cl x.2.1 = b ∧ cl x.2.2 = c) ∧
      (colN G x.1 x.2.1 = e1 ∧ colN G x.1 x.2.2 = e2 ∧ colN G x.2.1 x.2.2 = e3) then 1 else 0 := by
  rw [NY, card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro x _
  split_ifs with h1 h2 h2 <;> simp_all [and_assoc]

omit [LinearOrder V] in
theorem row_triples {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b c : ℕ} (ha : a < p.k) (hb : b < p.k)
    (hc : c < p.k) : rowVal G p cl (p.row (.triples a b c)) = (p.row (.triples a b c)).2 := by
  have hk := F.hk
  have hb' : b < 16 := by omega
  have hc' : c < 16 := by omega
  simp only [rowVal, Prof.row, Prof.bits, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, one_mul]
  simp (disch := omega) only [cnt_keyY G p cl]
  simp only [NY_cast, ← sum_add_distrib, add_zero]
  have hszA : #(univ.filter (fun v => cl v = a)) = p.h a := by exact_mod_cast F.hsz a ha
  have hszB : #(univ.filter (fun v => cl v = b)) = p.h b := by exact_mod_cast F.hsz b hb
  have hszC : #(univ.filter (fun v => cl v = c)) = p.h c := by exact_mod_cast F.hsz c hc
  have T := triples_card cl a b c
  rw [hszA, hszB, hszC] at T
  rw [show p.h a * p.bound a b * (p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0)) =
    #(univ.filter (fun x : V × V × V => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
      cl x.1 = a ∧ cl x.2.1 = b ∧ cl x.2.2 = c)) from by rw [T]; rfl]
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro x _
  rcases colN_cases G x.1 x.2.1 with h1 | h1 <;> rcases colN_cases G x.1 x.2.2 with h2 | h2 <;>
    rcases colN_cases G x.2.1 x.2.2 with h3 | h3 <;> simp [h1, h2, h3]

end LeapsInBounds.Proofs.BookRamseyGen
