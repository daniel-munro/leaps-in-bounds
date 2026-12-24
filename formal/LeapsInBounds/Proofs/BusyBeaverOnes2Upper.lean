module

public import LeapsInBounds.Statements.BusyBeaver
public import LeapsInBounds.Proofs.BusyBeaver2Table
public import LeapsInBounds.Proofs.BusyBeaver2Upper
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# The two-state busy beaver ones function: `Σ(2) ≤ 4`

This reuses the two-state table of `BusyBeaver2Table` (ldy985's certificate,
Left to Solve PR 134) and its transport to the trusted machines in
`BusyBeaver2Upper`. By `BusyBeaver2Upper.upper`, a two-state machine that halts
does so within six steps. A second kernel check runs every one of the same
`13 ^ 4` tables for up to six steps and counts the 1s within twelve cells of the
head in each halted configuration: never more than four.

To transfer the count, the simulation of `BusyBeaver2Upper` is repeated here (its
lemmas are private there): the table tape at offset `i` is the machine's tape at
`head + i`. After `j` steps the head is within `j` cells of the origin and every
1 is less than `j` cells from it, so at a halt within six steps every 1 is within
twelve cells of the head. The numerical value `Σ(2) = 4` is due to Radó (1962).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BusyBeaverOnes2Upper

open LeapsInBounds.BusyBeaver
open LeapsInBounds.Proofs.BusyBeaver2Upper (asTable encode decode)
open Turing

/-! ### The table check -/

/-- The offsets `-12, …, 12` from the head. -/
def window : List ℤ := (List.range 25).map fun n : ℕ => (n : ℤ) - 12

theorem mem_window {j : ℤ} (h1 : -12 ≤ j) (h2 : j ≤ 12) : j ∈ window :=
  List.mem_map.2 ⟨(j + 12).toNat, List.mem_range.2 (by omega), by omega⟩

/-- The number of 1s within twelve cells of the head. -/
def tapeOnes (t : Tape Bool) : ℕ := window.countP fun i => t.nth i

/-- Every halted configuration of the table run within six steps has at most
four 1s within twelve cells of the head. -/
def onesOk (e : BusyBeaver2Table.Table) : Bool :=
  (List.range 7).all fun k =>
    match BusyBeaver2Table.Machine.multiStep (BusyBeaver2Table.mkM e) BusyBeaver2Table.init0 k with
    | none => true
    | some c => c.q.isSome || decide (tapeOnes c.tape ≤ 4)

def onesCheck : Bool :=
  BusyBeaver2Table.allE.all fun e1 => BusyBeaver2Table.allE.all fun e2 =>
    BusyBeaver2Table.allE.all fun e3 => BusyBeaver2Table.allE.all fun e4 =>
      onesOk (e1, e2, e3, e4)

set_option maxRecDepth 100000 in
theorem onesCheck_true : onesCheck = true := by decide +kernel

theorem onesOk_all (e : BusyBeaver2Table.Table) : onesOk e = true := by
  have h := onesCheck_true
  simp only [onesCheck, List.all_eq_true] at h
  exact h e.1 (BusyBeaver2Table.mem_allE _) e.2.1 (BusyBeaver2Table.mem_allE _)
    e.2.2.1 (BusyBeaver2Table.mem_allE _) e.2.2.2 (BusyBeaver2Table.mem_allE _)

/-! ### The simulation, as in `BusyBeaver2Upper` -/

private theorem decode_encode (start q : Fin 2) : decode start (encode start q) = q := by
  fin_cases start <;> fin_cases q <;> decide

private def Related (start : Fin 2) (c : Config 2) (t : BusyBeaver2Table.Cfg Bool Bool) : Prop :=
  t.q = c.state.map (encode start) ∧ ∀ i : ℤ, t.tape.nth i = c.tape (c.head + i)

private theorem step_related {M : Machine 2} {start q : Fin 2} {c : Config 2}
    {t : BusyBeaver2Table.Cfg Bool Bool} (hr : Related start c t) (hq : c.state = some q) :
    ∃ t', BusyBeaver2Table.Machine.step (asTable M start) t = some t' ∧ Related start (M.step c) t' := by
  rcases t with ⟨ts, tape⟩
  have hs : ts = some (encode start q) := hr.1.trans (by simp [hq])
  have ht : ∀ i : ℤ, tape.nth i = c.tape (c.head + i) := hr.2
  have hh : tape.head = c.tape c.head := by simpa using ht 0
  subst ts
  rcases he : M.δ q (c.tape c.head) with ⟨w, r, next⟩
  refine ⟨⟨next.map (encode start), (tape.write w).move (BusyBeaver2Table.dirOf r)⟩, ?_, ?_⟩
  · simp [BusyBeaver2Table.Machine.step, asTable, decode_encode, hh, he]
  · have hwrite (i : ℤ) :
        (tape.write w).nth i = Function.update c.tape c.head w (c.head + i) := by
      rw [Tape.write_nth]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rw [Function.update_of_ne (by omega : c.head + i ≠ c.head)]
        exact ht i
    constructor
    · simp [Machine.step, hq, he]
    · intro i
      cases r <;> simp [Machine.step, hq, he, BusyBeaver2Table.dirOf, hwrite] <;> congr 1 <;> omega

private theorem run_succ (M : Machine 2) (q : Fin 2) (n : ℕ) :
    M.run q (n+1) = M.step (M.run q n) := by
  unfold Machine.run
  rw [Function.iterate_succ', Function.comp_apply]

private theorem related_until_halt {M : Machine 2} {start : Fin 2} {k : ℕ} (h : M.HaltsIn start k)
    (j : ℕ) (hj : j ≤ k) :
    ∃ t, BusyBeaver2Table.Machine.multiStep (asTable M start) BusyBeaver2Table.init0 j = some t ∧
      Related start (M.run start j) t := by
  induction j with
  | zero =>
    refine ⟨BusyBeaver2Table.init0, rfl, ?_, ?_⟩
    · simp [BusyBeaver2Table.init0, BusyBeaver2Table.Machine.init, Machine.run, encode]
    · intro i
      cases i with
      | ofNat a => cases a <;> rfl
      | negSucc a => rfl
  | succ j ih =>
    obtain ⟨t, ht, hr⟩ := ih (by omega)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (h.2 j (by omega))
    obtain ⟨t', hstep, hr'⟩ := step_related hr hq
    exact ⟨t', by rw [BusyBeaver2Table.Machine.multiStep_succ, ht]; exact hstep, by rwa [run_succ]⟩

/-! ### Where the 1s can be -/

/-- After `j` steps the head is within `j` cells of the origin, and every 1 is
less than `j` cells from it. -/
theorem run_support (M : Machine 2) (q : Fin 2) (j : ℕ) :
    (-(j : ℤ) ≤ (M.run q j).head ∧ (M.run q j).head ≤ j) ∧
      ∀ i : ℤ, (M.run q j).tape i = true → -(j : ℤ) < i ∧ i < j := by
  induction j with
  | zero =>
    refine ⟨by simp [Machine.run], fun i hi => ?_⟩
    simp [Machine.run] at hi
  | succ j ih =>
    rw [run_succ]
    generalize M.run q j = c at ih ⊢
    obtain ⟨st, hd, tp⟩ := c
    obtain ⟨hh, ht⟩ := ih
    simp only at hh ht
    cases st with
    | none =>
      simp only [Machine.step]
      exact ⟨by omega, fun i hi => by have := ht i hi; omega⟩
    | some s =>
      rcases he : M.δ s (tp hd) with ⟨w, r, next⟩
      simp only [Machine.step, he]
      refine ⟨by cases r <;> simp <;> omega, fun i hi => ?_⟩
      by_cases hi' : i = hd
      · subst hi'
        omega
      · rw [Function.update_of_ne hi'] at hi
        have := ht i hi
        omega

/-- Every halting two-state machine leaves at most four 1s on the tape. -/
theorem upper : OnesUpperBound 2 4 := by
  intro M start k h
  have hk : k ≤ 6 := BusyBeaver2Upper.upper M start k h
  obtain ⟨t, ht, hr⟩ := related_until_halt h k le_rfl
  have hq : t.q = none := hr.1.trans (by simp [h.1])
  have hok := onesOk_all (BusyBeaver2Table.tableOf (asTable M start))
  simp only [onesOk, List.all_eq_true, List.mem_range, BusyBeaver2Table.mkM_tableOf] at hok
  have h4 := hok k (by omega)
  rw [ht] at h4
  simp only [hq, Option.isSome_none, Bool.false_or, decide_eq_true_eq] at h4
  obtain ⟨⟨hh1, hh2⟩, hsupp⟩ := run_support M start k
  set c := M.run start k
  let F : Finset ℤ := ((window.filter fun j => t.tape.nth j).map (· + c.head)).toFinset
  have hsub : {i : ℤ | c.tape i = true} ⊆ ↑F := by
    intro i hi
    have hi' : c.tape i = true := hi
    have hb := hsupp i hi'
    simp only [F, List.coe_toFinset, List.mem_map, List.mem_filter]
    refine ⟨i - c.head, ⟨mem_window (by omega) (by omega), ?_⟩, by omega⟩
    rw [hr.2, show c.head + (i - c.head) = i by omega]
    exact hi'
  calc c.ones = {i : ℤ | c.tape i = true}.ncard := rfl
    _ ≤ (F : Set ℤ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet F)
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ ((window.filter fun j => t.tape.nth j).map (· + c.head)).length := List.toFinset_card_le _
    _ = tapeOnes t.tape := by simp [tapeOnes, List.countP_eq_length_filter]
    _ ≤ 4 := h4

end LeapsInBounds.Proofs.BusyBeaverOnes2Upper
