module

public import LeapsInBounds.Proofs.BookRamsey718.Root

@[expose] public section

/-!
# A two-step count on the pages of an edge
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V} {q : ℤ}

def phi (t z : ℤ) := (z-t)*(z-t-1)

theorem phi_nn (t z : ℤ) : 0 ≤ phi t z := by
  unfold phi
  linarith only [BookRamseyRow4.quad_ge (z-t) 0]

def pages (A : Graph) (o v : V) := redCommon A o v

def chargeAt (A : Graph) (o v : V) (t u : ℤ) (x : V) : ℤ :=
  if x = o ∨ x = v ∨ x ∈ pages A o v then 0 else
  phi (if A o x = 1 ∨ A v x = 1 then t else u) (contacts A (pages A o v) x)

def fine (A : Graph) (o v : V) (t u : ℤ) := ∑ x, chargeAt A o v t u x

def gaps (A : Graph) (o v : V) := ∑ x ∈ pages A o v, (D A o x + D A v x)

def missing (A : Graph) (o v : V) (k : ℤ) := ∑ x ∈ pages A o v, loss A k x

def tax (A : Graph) (s : Finset V) (k t u : ℤ) (x : V) :=
  let r := contacts A s x
  (38-2*k+4*t-2*u+2*loss A k x)*r - r*(r-1)

def budgetE (k q d t u : ℤ) :=
  let b := u*(u+1)-t*(t+1)
  q*((2*k-32)*(q-1)-2*u*k) + 51*u*(u+1) - b*d + 24*(u-t)*q -
    q*(u*(u+1)-2*b) - 2*(phi u q-b+2*(u-t)*q)

theorem charge_nn (A : Graph) (o v : V) (t u : ℤ) (x : V) : 0 ≤ chargeAt A o v t u x := by
  unfold chargeAt
  split
  · exact le_rfl
  exact phi_nn _ _

theorem fine_nn (A : Graph) (o v : V) (t u : ℤ) : 0 ≤ fine A o v t u :=
  sum_nonneg fun x _ => charge_nn A o v t u x

theorem gaps_nn (h : Avoiding 6 17 A) (o v : V) : 0 ≤ gaps A o v :=
  sum_nonneg fun x _ => add_nonneg (dn h o x) (dn h v x)

theorem endpoints (h : Avoiding 6 17 A) (oq : common A o v = q) :
    contacts A (pages A o v) o = q ∧ contacts A (pages A o v) v = q := by
  let s := pages A o v
  have sc : (s.card:ℤ) = q := (card_redCommon h o v).trans oq
  have z : (∑ _ ∈ s, (1:ℤ)) = q := by rw [sum_const, nsmul_eq_mul, sc, mul_one]
  exact ⟨(sum_congr rfl fun _ hy => (mem_redCommon.mp hy).1).trans z,
    (sum_congr rfl fun _ hy => (mem_redCommon.mp hy).2).trans z⟩

private theorem distribution (h : Avoiding 6 17 A) (e : A o v = 1) (oq : common A o v = q)
    (t u : ℤ) (x : V) :
    let r := contacts A (pages A o v) x
    let b := u*(u+1)-t*(t+1)
    phi u r = chargeAt A o v t u x + b*(A o x + A v x) -
      2*(u-t)*(A o x*r + A v x*r) +
      (if x ∈ pages A o v then phi u r-2*b+4*(u-t)*r else 0) +
      (if x = o then phi u q-b+2*(u-t)*q else 0) +
      (if x = v then phi u q-b+2*(u-t)*q else 0) := by
  have ne := red_ne h e
  obtain ⟨a,b⟩ := endpoints h oq
  dsimp only
  by_cases xo : x = o
  · subst x
    simp [chargeAt,a,h.loopless,flip h e,ne,show o ∉ pages A o v by simp [pages,h.loopless]]
  by_cases xv : x = v
  · subst x
    simp [chargeAt,b,h.loopless,e,ne.symm,show v ∉ pages A o v by simp [pages,h.loopless]]
  rcases h.binary o x with ox|ox <;> rcases h.binary v x with vx|vx <;>
    simp [chargeAt,pages,phi,xo,xv,ox,vx] <;> ring

private theorem distribution_sum (h : Avoiding 6 17 A) (e : A o v = 1) (oq : common A o v = q)
    (t u : ℤ) :
    let s := pages A o v
    let b := u*(u+1)-t*(t+1)
    (∑ i, phi u (contacts A s i)) =
      fine A o v t u + b*(deg A o + deg A v) - 2*(u-t)*(12*q - gaps A o v) +
      (∑ i ∈ s, (phi u (contacts A s i)-2*b+4*(u-t)*contacts A s i)) +
      2*(phi u q-b+2*(u-t)*q) := by
  let s := pages A o v
  have sc : (s.card:ℤ) = q := (card_redCommon h o v).trans oq
  have z : ∑ i, (A o i * contacts A s i + A v i * contacts A s i) = 12*q - gaps A o v := by
    rw [sum_add_distrib,contacts_dot,contacts_dot,← sum_add_distrib]
    have eq (i) (hi : i ∈ s) : common A o i + common A v i = 12-(D A o i + D A v i) := by
      obtain ⟨a,b⟩ := mem_redCommon.mp hi
      rw [red h a, red h b]; ring
    rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,sc,mul_comm q]
    rfl
  dsimp only
  rw [sum_congr rfl (fun i _ => distribution h e oq t u i)]
  unfold s at z
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, z, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ o), ite_eq_left (mem_univ v),sum_add_distrib]
  unfold fine deg
  ring

theorem edge_budget (h : Avoiding 6 17 A) (e : A o v = 1) (oq : common A o v = q)
    (k t u : ℤ) :
    fine A o v t u + 2*(u-t)*gaps A o v ≤ budgetE k q (deg A o + deg A v) t u +
      2*(u-q+1)*missing A o v k + ∑ i ∈ pages A o v, tax A (pages A o v) k t u i := by
  let s := pages A o v
  have sc : (s.card:ℤ) = q := (card_redCommon h o v).trans oq
  let b := u*(u+1)-t*(t+1)
  let f := fun i => phi u (contacts A s i)-2*b+4*(u-t)*contacts A s i
  let w := fun x => (2*deg A x-32)*(q-1)+(38-2*deg A x)*contacts A s x-2*u*deg A x
  have r : (∑ i, phi u (contacts A s i)) ≤ (∑ i ∈ s, w i) + 51*u*(u+1) := by
    simpa only [phi,w,sc] using rounded s h u
  have xp (x) : w x - f x = ((2*k-32)*(q-1)-2*u*k-(u*(u+1)-2*b)) +
      2*(u-q+1)*loss A k x + tax A s k t u x := by
    simp only [w, f, tax, phi, loss]
    ring
  have fs := sum_congr (s₁:=s) rfl (fun x _ => xp x)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sc,← mul_sum] at fs
  have dist : (∑ i, phi u (contacts A s i)) =
      fine A o v t u + b*(deg A o + deg A v) - 2*(u-t)*(12*q - gaps A o v) +
      ∑ i ∈ s, f i + 2*(phi u q-b+2*(u-t)*q) := distribution_sum h e oq t u
  change _ ≤ _ + 2*(u-q+1)*(∑ i ∈ s, loss A k i) + ∑ i ∈ s, tax A s k t u i
  unfold budgetE
  dsimp only
  unfold b at fs dist
  linarith only [r,fs,dist]
end LeapsInBounds.Proofs.BookRamsey718
