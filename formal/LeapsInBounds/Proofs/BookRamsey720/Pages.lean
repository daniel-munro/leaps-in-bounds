module

public import LeapsInBounds.Proofs.BookRamsey720.Root

@[expose] public section

/-!
# Six pages force a low degree among the common neighbours
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V}

private theorem contact_term (h : Avoiding 6 19 A) (e : A o v = 1)
    (q : common A o v = 6) (x : V) :
    let r := contacts A (redCommon A o v) x
    28*(A o x + A v x) - 8*(A o x*r + A v x*r) +
      (if x ∈ redCommon A o v then 6*r-26 else 0) +
      (if x = o then 20 else 0) + (if x = v then 20 else 0) ≤ (r-5)*(r-6) := by
  let s := redCommon A o v
  have card : (s.card:ℤ) = 6 := (card_redCommon h o v).trans q
  have a : contacts A s o = 6 := by
    have t : ∑ y ∈ s, A o y = ∑ _ ∈ s, (1:ℤ) :=
      sum_congr rfl fun _ hy => (mem_redCommon.mp hy).1
    rw [contacts,t,sum_const,nsmul_eq_mul,card,mul_one]
  have b : contacts A s v = 6 := by
    have t : ∑ y ∈ s, A v y = ∑ _ ∈ s, (1:ℤ) :=
      sum_congr rfl fun _ hy => (mem_redCommon.mp hy).2
    rw [contacts,t,sum_const,nsmul_eq_mul,card,mul_one]
  have ne := red_ne h e
  dsimp only
  by_cases xo : x = o
  · subst x
    simp [mem_redCommon, flip h e, h.loopless, ne, show contacts A (redCommon A o v) o = 6 from a]
  by_cases xv : x = v
  · subst x
    simp [mem_redCommon, e, h.loopless, ne.symm, show contacts A (redCommon A o v) v = 6 from b]
  have g := BookRamseyRow4.quad_ge (contacts A (redCommon A o v) x) 0
  have t := BookRamseyRow4.quad_ge (contacts A (redCommon A o v) x) 1
  have u := BookRamseyRow4.quad_ge (contacts A (redCommon A o v) x) 5
  rcases h.binary o x with ox|ox <;> rcases h.binary v x with vx|vx <;>
    simp only [mem_redCommon, ox, vx, xo, xv, and_self] <;> norm_num <;> linarith only [g,t,u]

private theorem total (h : Avoiding 6 19 A) (e : A o v = 1)
    (q : common A o v = 6) :
    let s := redCommon A o v
    28*(deg A o + deg A v) - 692 + 6 * ∑ i ∈ s, contacts A s i ≤
      ∑ i, (contacts A s i-5)*(contacts A s i-6) := by
  let s := redCommon A o v
  have sc : (s.card:ℤ) = 6 := (card_redCommon h o v).trans q
  have u (a : V) (a1 : ∀ x ∈ s, A a x = 1) : ∑ x, A a x * contacts A s x ≤ 36 := by
    rw [contacts_dot]
    have b := sum_le_sum (s:=s) fun x hx => h.red_cap a x (a1 x hx)
    rwa [sum_const, nsmul_eq_mul, sc, show (6:ℤ)*6 = 36 from rfl] at b
  have a := u o (fun _ h => (mem_redCommon.mp h).1)
  have b := u v (fun _ h => (mem_redCommon.mp h).2)
  have d : ∑ i, (if i ∈ s then 6*contacts A s i - 26 else 0) =
      6 * ∑ i ∈ s, contacts A s i - 156 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, sc]
    ring
  have z := sum_le_sum (s:=univ) fun i _ => contact_term h e q i
  change _ ≤ ∑ i, (contacts A s i-5)*(contacts A s i-6) at z
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true,
    show (∑ i, A o i) = deg A o from rfl, show (∑ i, A v i) = deg A v from rfl] at z
  dsimp only
  unfold s at a b d
  linarith only [z, a, b, d]

/-- At degree sum 48 or more, six pages cannot all have degree at least 17. -/
theorem six_pages (h : Avoiding 6 19 A) (e : A o v = 1)
    (large : 48 ≤ deg A o + deg A v) (bound : ∀ x, A o x = 1 → 17 ≤ deg A x) :
    1 ≤ D A o v := by
  by_contra! small
  have q : common A o v = 6 := by have := dn h o v; have := red h e; omega
  let s := redCommon A o v
  have sc : (s.card:ℤ) = 6 := (card_redCommon h o v).trans q
  have per (i : V) (hi : i ∈ s) :
      (2*deg A i-34)*(s.card-1:ℤ) + (40-2*deg A i)*contacts A s i - 2*5*deg A i ≤
      6*contacts A s i - 170 := by
    rw [sc]
    have hn : 0 ≤ contacts A s i := sum_nonneg fun j _ => nonneg h i j
    nlinarith [bound i (mem_redCommon.mp hi).1]
  have allp := sum_le_sum per
  conv_rhs at allp => rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sc]
  have u := rounded s h 5
  have l := total h e q
  simp only [show ∀ z : ℤ, z-5-1 = z-6 from fun _ => by ring] at u
  dsimp only at l
  unfold s at allp u
  linarith only [allp, u, l, large]

end LeapsInBounds.Proofs.BookRamsey720
