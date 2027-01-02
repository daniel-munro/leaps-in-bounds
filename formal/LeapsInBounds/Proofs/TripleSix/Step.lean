module
public import LeapsInBounds.Proofs.TripleSix.Invariant


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


section
variable {s : State} {P T : List ℕ} {x : ℕ}

theorem first_live (h : At s P (x :: T)) :
    (options s (T.length+1)).testBit x = true := by
  have hx : x < 512 := (h.link.small x (by simp)).1
  have small (y : ℕ) (hy : y ∈ T) : y < 512 := (h.link.small y (by simp [hy])).1
  have low (y : ℕ) (hy : y ∈ x::T) : wt x ≤ wt y := by
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · exact key_mono (small y hy) (h.link.sorted _ _ _ rfl y hy)
  have e : wt x ≤ s.free / (T.length+1) := by
    rw [h.free,Nat.le_div_iff_mul_le (by omega)]
    exact minTotal low
  have top : s.free / (T.length+1) < 16 := by
    have a : (List.map wt (x::T)).sum ≤ 9*(T.length+1) :=
      maxTotal (T := x::T) (fun y hy => (h.link.small y (List.mem_append_right P hy)).1)
    rw [h.free,Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have adj : (symOK s.sym).testBit x = true := by
    apply bit_symOK h.sym hx
    intro j hj hs t
    obtain ⟨jp,hp⟩ := h.ties _ hj hs
    exact ⟨jp,h.link.adj _ _ _ rfl j jp hj hp t⟩
  have openRows : (allWords ^^^ touch (full s)).testBit x = true := by
    have one : wt (full s &&& x) = 0 := by
      rw [wt_sum (Nat.lt_of_le_of_lt Nat.and_le_right hx)]
      apply sum_eq_zero
      intro j hj
      obtain hj := mem_range.mp hj
      rw [Nat.testBit_and]
      split
      · rename_i ht
        rw [Bool.and_eq_true] at ht
        obtain ⟨f,g⟩ := ht
        have t := full_correct hj f
        have u := h.a j hj
        rw [usedAt_cons,ite_eq_left g] at u
        omega
      · rfl
    have no := Bool.eq_false_iff.mpr
      (show (touch (full s)).testBit x ≠ true from fun c => by
        have := (bit_touch (full_small s) hx).mp c
        omega)
    rw [Nat.testBit_xor,bit_allWords hx,no]
    rfl
  have req : (required (due s (T.length+1))).testBit x = true := by
    apply bit_required (due_small _ _) hx
    intro j hj g
    have t := due_correct hj g
    have u := h.a j hj
    have w := usedAt_le j T
    rw [usedAt_cons] at u
    cases e' : x.testBit j <;> simp [e'] at u ⊢
    omega
  have b := (bit_cap hx top).mpr e
  have live := h.live x (by simp)
  simp only [options, Nat.testBit_and, live, adj, b, openRows, req, Bool.and_true]

theorem keep_live {y mask m : ℕ} (hy : y < 512) (hm : m.testBit y = true)
    (valid : ∀ t : ℕ, mask.testBit t = true → t < 512 ∧ wt (t &&& y) < 2)
    (n : ℕ) : (forbidMore n mask m).testBit y = true := by
  induction n generalizing mask m with
  | zero => exact hm
  | succ n ih =>
    rw [forbidMore]
    by_cases empty : mask = 0
    · simp [empty,hm]
    simp only [beq_iff_eq,empty,↓reduceIte]
    split
    · rename_i a
      obtain ⟨small,ht⟩ := valid _ a
      have none : (twice (pick mask)).testBit y = false :=
        Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_gt ht ((bit_twice small hy).mp e))
      apply ih
      · rw [Nat.testBit_and,hm,Nat.testBit_xor,bit_allWords hy,none];rfl
      intro i hi
      by_cases w : pick mask = i
      · subst i
        simp [Nat.testBit_xor,a] at hi
      · exact valid i (by simpa [Nat.testBit_xor,Nat.testBit_two_pow,w] using hi)
    · exact hm

theorem charge_old (h : At s P (x::T)) {t y : ℕ} (hy : y ∈ T)
    (ht : t ∈ P) (lo : wt t = 3) (hit : 2 ≤ wt (x &&& t)) :
    wt (t &&& y) < 2 := by
  have r := paid h.link (List.mem_append_left _ ht) lo
  have g := bill_lower (t:=t) ht
  have w := bill_lower (t:=t) hy
  rw [Nat.and_self,lo] at g
  rw [bill_append,bill_cons] at r
  rw [Nat.and_comm] at hit
  omega

theorem charge_new (h : At s P (x::T)) {t y : ℕ} (hy : y ∈ T)
    (ht : t ∈ P) (lo : wt x = 3) (hit : 2 ≤ wt (x &&& t)) :
    wt (x &&& y) < 2 := by
  have r := paid h.link (t:=x) (by simp) lo
  have g := bill_lower (t:=x) ht
  have w := bill_lower (t:=x) hy
  rw [bill_append,bill_cons,Nat.and_self,lo] at r
  omega

theorem required_imp {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (h : (required x).testBit y = true) : x &&& y = x := by
  have e : required x = allHit x 9 := (checkedTables ⟨x,hx⟩).2.2.2.1
  rw [e] at h
  have aux : ∀ n ≤ 9, (allHit x n).testBit y = true →
      ∀ j < n, x.testBit j = true → y.testBit j = true := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      intro a j hj hz
      rw [allHit,Nat.testBit_and,Bool.and_eq_true] at a
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with z|z
      · subst j
        have b := a.2
        rw [ite_eq_left hz,bit_mark (by omega) hy] at b
        exact b
      · exact ih (by omega) a.1 j z hz
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases b : x.testBit j = true
  · have hm : j < 9 := by
      by_contra! hz
      have small : x < 2^j :=
        Nat.lt_of_lt_of_le (show x < 2^9 from hx) (Nat.pow_le_pow_right (by decide) hz)
      rw [Nat.testBit_lt_two_pow small] at b
      contradiction
    rw [aux _ le_rfl h j hm b,Bool.and_true]
  · simp [b]

theorem no_full (h : At s P (x::T)) (lo : wt x = 3) {y : ℕ} (hy : y ∈ T) :
    x &&& y ≠ x := by
  intro ht
  have r := paid h.link (t:=x) (by simp) lo
  have g := bill_lower (t:=x) hy
  rw [ht,lo] at g
  rw [bill_append,bill_cons,Nat.and_self,lo] at r
  omega

theorem continue_live (h : At s P (x::T)) (y : ℕ) (hy : y ∈ T) :
    (nextState s x).live.testBit y = true := by
  have hx : x < 512 := (h.link.small x (by simp)).1
  have hs : y < 512 := (h.link.small y (by simp [hy])).1
  have meet := h.link.pairs x (by simp) y (by simp [hy])
  have keyxy := h.link.sorted _ _ _ rfl y hy
  let H := s.triples &&& twice x
  have q (t : ℕ) (ht : H.testBit t = true) : t ∈ P ∧ wt t = 3 ∧ 2 ≤ wt (x &&& t) := by
    simp only [H,Nat.testBit_and,Bool.and_eq_true] at ht
    obtain ⟨a,b⟩ := ht
    obtain ⟨c,d⟩ := h.triples _ a
    exact ⟨c,d,(bit_twice hx (h.link.small t (by simp [c])).1).mp b⟩
  have keepH (t : ℕ) (ht : H.testBit t = true) : t < 512 ∧ wt (t &&& y) < 2 := by
    obtain ⟨c,d,e⟩ := q t ht
    exact ⟨(h.link.small t (by simp [c])).1, charge_old h hy c d e⟩
  have base : (s.live &&& touch x &&& later x).testBit y = true := by
    rw [Nat.testBit_and,Nat.testBit_and,h.live _ (by simp [hy]),
        (bit_touch hx hs).mpr meet,bit_later hx hs keyxy]; rfl
  unfold nextState
  apply keep_live hs
  · split
    · rename_i e
      have ne : (required x).testBit y = false :=
        Bool.eq_false_iff.mpr (fun w => no_full h (beq_iff_eq.mp e) hy (required_imp hx hs w))
      rw [Nat.testBit_and,Nat.testBit_xor,base,bit_allWords hs,ne];rfl
    · exact base
  · intro t ht
    split at ht
    · rename_i e
      rw [Bool.and_eq_true] at e
      obtain ⟨lo,hne⟩ := e
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
      rcases ht with hr|rfl
      · exact keepH _ hr
      have nz : H ≠ 0 := by simpa [H] using hne
      obtain ⟨a,_,b⟩ := q _ (Nat.testBit_log2 nz)
      exact ⟨hx,charge_new h hy a (beq_iff_eq.mp lo) b⟩
    · exact keepH _ ht

theorem advance (h : At s P (x::T)) : At (nextState s x) (P++[x]) T := by
  refine ⟨by simpa using h.link, ?_, ?_, ?_, ?_, continue_live h, ?_, ?_⟩
  · intro j hj
    have t := h.a j hj
    rw [usedAt_cons,← Nat.add_assoc] at t
    have b : value s j + (if x.testBit j then 1 else 0) ≤ 5 := by omega
    simp only [value,nextState,Nat.testBit_xor,Nat.testBit_and]
    rw [increment _ _ _ _ b]
    exact t
  · simp [nextState,h.free]
  · exact Nat.lt_of_le_of_lt Nat.and_le_left h.sym
  · intro j hj ht
    simp only [nextState,Nat.testBit_and,Nat.testBit_xor,bit511 hj,
      Bool.and_eq_true] at ht
    obtain ⟨p,u⟩ := h.ties _ hj ht.1
    have eq : x.testBit j = x.testBit (j-1) := by
      have c := ht.2
      rw [Nat.testBit_shiftLeft,decide_eq_true (show j ≥ 1 by omega),Bool.true_and] at c
      cases a : x.testBit j <;> cases b : x.testBit (j-1) <;> simp [a,b] at c ⊢
    refine ⟨p,?_⟩
    intro y hy
    obtain ha|ha := List.mem_append.mp hy
    · exact u _ ha
    · rw [List.mem_singleton.mp ha]; exact eq
  · intro t ht
    simp only [nextState] at ht
    split at ht
    · rename_i e
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
      rcases ht with hr | rfl
      · exact ⟨List.mem_append_left _ (h.triples _ hr).1,(h.triples _ hr).2⟩
      · exact ⟨by simp,beq_iff_eq.mp e⟩
    · exact ⟨List.mem_append_left _ (h.triples _ ht).1,(h.triples _ ht).2⟩
  · simp [encode,nextState,h.code,Nat.mul_comm]
end
