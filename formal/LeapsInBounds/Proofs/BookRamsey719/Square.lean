module

public import LeapsInBounds.Proofs.BookRamsey719.Local

@[expose] public section

/-!
# An exterior count excludes every four-cycle
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V}

/-- A bound for the number of two-step walks in the neighbourhood of the root. -/
theorem interior (h : Avoiding 6 18 A) (ho : deg A o = 23) {s : Finset V}
    (hs : s ⊆ good A o) (t : ℤ) :
    (∑ i ∈ redNeighbors A o, contacts A s i * (contacts A s i - 1)) ≤
      12*(s.card:ℤ)*(s.card-1:ℤ) - 7*∑ i ∈ s, contacts A s i -
        2*t*16*s.card + 29*t*(t+1) := by
  let f := fun i => phi t (contacts A s i)
  let U := redNeighbors A o
  have no : o ∉ U := by simp [U,h.loopless]
  have wo : contacts A s o = (s.card:ℤ) := by
    have z := sum_congr (s₁:=s) rfl (fun i hi => (mem_good.mp (hs hi)).1)
    rw [sum_const,nsmul_eq_mul,mul_one] at z
    exact z
  have lo : f o + ∑ i ∈ U, f i ≤ ∑ i, f i := by
    rw [← sum_insert no]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => phi_nn _ _
  have a := lo.trans (rounded s h t)
  have q : (∑ i ∈ U, contacts A s i) = (s.card:ℤ)*6 := by
    rw [nei_sum h, contacts_dot]
    rw [sum_congr rfl (fun i hi => (mem_good.mp (hs hi)).2.2),sum_const,nsmul_eq_mul]
  have uc : (U.card:ℤ) = 23 := (card_redNeighbors h o).trans ho
  have fp (i : V) : f i = contacts A s i*(contacts A s i-1)-2*t*contacts A s i+t*(t+1) := by
    dsimp [f,phi]; ring
  have zy (x : V) (hx : x ∈ s) :
      (2*deg A x-33)*(s.card-1:ℤ)+(39-2*deg A x)*contacts A s x-2*t*deg A x =
      (13*(s.card-1:ℤ)-2*t*23) - 7*contacts A s x := by
    rw [(mem_good.mp (hs hx)).2.1]; ring
  rw [sum_congr rfl zy,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a
  rw [sum_congr rfl (fun i _ => fp i),sum_add_distrib,sum_sub_distrib,← mul_sum,q,
    sum_const,nsmul_eq_mul,uc,fp,wo] at a
  unfold U at a
  linarith only [a]

theorem no_square (h : Avoiding 6 18 A) (ho : deg A o = 23) {a b c d : V}
    (ha : a ∈ good A o) (hb : b ∈ good A o) (hc : c ∈ good A o) (hd : d ∈ good A o)
    (ab : A a b = 1) (bc : A b c = 1) (cd : A c d = 1) (da : A d a = 1)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  let s : Finset V := {a,b,c,d}
  have nab := red_ne h ab
  have nbc := red_ne h bc
  have ncd := red_ne h cd
  have nad := (red_ne h da).symm
  have sc : s.card = 4 := by simp [s,nab,nbc,ncd,nad,ac,bd]
  have hs : s ⊆ good A o := by
    intro i hi
    simp only [s,mem_insert,mem_singleton] at hi
    rcases hi with ei|ei|ei|ei <;> subst i <;> assumption
  have sub : s ⊆ redNeighbors A o := hs.trans (filter_subset _ _)
  have u := interior h ho hs 2
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun x => contacts A s x * (contacts A s x - 1)) sub
    (fun i _ _ => by simpa using BookRamseyRow4.quad_ge (contacts A s i) 0)
  have z : (∑ i ∈ s, (2:ℤ)) ≤ ∑ i ∈ s, contacts A s i * (contacts A s i-1) +
      7*∑ i ∈ s, contacts A s i - 14*s.card := by
    rw [mul_sum,← sum_add_distrib,
      show 14*(s.card:ℤ) = ∑ _ ∈ s, (14:ℤ) by rw [sum_const,nsmul_eq_mul,mul_comm],
      ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have lo : 2 ≤ contacts A s i := by
      simp only [s,mem_insert,mem_singleton] at hi
      rcases hi with ei|ei|ei|ei <;> subst i <;>
        simp [contacts,s,nab,nbc,ncd,nad,ac,bd,h.loopless,ab,bc,cd,da,flip h ab,flip h bc,
          flip h cd,flip h da] <;> have := nonneg h a c <;> have := nonneg h c a <;>
          have := nonneg h b d <;> have := nonneg h d b <;> omega
    nlinarith only [lo,sq_nonneg (contacts A s i - 2)]
  rw [sum_const,nsmul_eq_mul,sc] at z
  rw [sc] at u
  norm_num at u z
  linarith only [u,v,z]
end LeapsInBounds.Proofs.BookRamsey719
