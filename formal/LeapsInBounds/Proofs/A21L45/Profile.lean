import LeapsInBounds.Statements.BinaryCode

namespace A21L45
/- All counts here are ORDERED (sums of degrees). No parity assumption
   on those counts, no imported table and no SDP certificates. -/
set_option maxHeartbeats 3000000

structure Profile where
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  h : ℤ
  A : ℤ
  B : ℤ
  f : ℤ
  T : ℤ

namespace Profile
variable (p : Profile)

def n := 46-p.e-p.h
def F := 5*p.e + 16*p.n - 5*p.d - p.c

def FarCost (A t : ℤ) : Prop := ∀ y : ℤ, (46-2*y)^2 ≤ A → 0 ≤ y → t ≤ y

/-- These conditions will be derived from the code; not enumerator input. -/
structure Rules : Prop where
  nonnegE : 0 ≤ p.e
  nonnegH : 0 ≤ p.h
  sizeH : p.h ≤ 46
  first : p.A = 3036-4*(p.b+2*p.c+3*p.d+4*p.e+5*p.h)
  second : p.A+p.B = 16*(p.c+3*p.d+6*p.e+10*p.h)-8004
  pairs : 400 ≤ p.B
  tilt : 584 ≤ p.B+5*p.A
  nonnegF : 0 ≤ p.f
  nonnegT : 0 ≤ p.T
  charge : p.f ≤ p.F
  cost : ∀ t : ℤ, FarCost p.A t → 2*p.T+4*p.e+t*p.h ≤ 2*p.b

theorem price {A t : ℤ} (h : A < (48-2*t)^2) (ht : t ≤ 24) : FarCost A t := by
  intro y hy _
  by_contra bad
  have p : 48-2*t ≤ 46-2*y := by omega
  have hn : 0 ≤ 48-2*t := by omega
  have hm := mul_self_le_mul_self hn p
  simp only [sq] at *
  omega

/-- Eliminate the distance moments without dividing by a variable. -/
theorem cut (r : p.Rules) (t : ℤ) (ht : FarCost p.A t) :
    15*p.A + 7*p.B + 48*p.f + 32*p.T + 48*p.e + (16*t-192)*p.h ≤ 3588 := by
  have u := r.cost t ht
  have v := r.charge
  unfold F n at v
  have := r.first
  have := r.second
  rw [sub_mul, mul_assoc]
  omega

theorem coverage (r : p.Rules) :
    10 ≤ p.d - 2*p.n ∧ 48*p.f + 24*p.T + 9*p.A < 540 := by
  have := r.nonnegE
  have := r.nonnegH
  have := r.sizeH
  have := r.pairs
  have := r.tilt
  have := r.nonnegF
  have := r.nonnegT
  have := r.first
  have := r.second
  have h0 := p.cut r 0 (fun _ _ hy => hy)
  have h1 := p.cut r 10 (price (by norm_num; omega) (by decide))
  have hx := p.cut r 16 (price (by norm_num; omega) (by decide))
  have h2 := p.cut r 19 (price (by norm_num; omega) (by decide))
  have h3 := r.cost 19 (price (by norm_num; omega) (by decide))
  have hj : 528 ≤ p.c+3*p.d+6*p.e+10*p.h := by omega
  have ha : p.A ≤ 44 := by omega
  have hc : 48*p.f + 24*p.T + 9*p.A < 540 := by omega
  refine ⟨?_,hc⟩
  unfold n
  omega
end Profile

/-- Ten degree-three rows have H-sum at least 140−8f−4T;
    positivity of the squared residual from three times the column sums
    gives the opposite inequality. This replaces both root-based tests. -/
theorem noProfile (p : Profile) (r : p.Rules)
    (ten : 10 ≤ p.d - 2*p.n → 540 ≤ 48*p.f + 24*p.T + 9*p.A) : False := by
  obtain ⟨h,k⟩ := p.coverage r
  exact (not_le.mpr k) (ten h)
end A21L45