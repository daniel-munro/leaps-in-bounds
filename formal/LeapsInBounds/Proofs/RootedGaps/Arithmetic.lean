module
public import LeapsInBounds.Proofs.RootedGaps.Bridge
/-! A bounded verifier for the triangular calculation. Packed integers are only
a source of candidate digits. Every digit used is checked against its own
defining recurrence, so correctness does not assume a carry bound. -/
@[expose] public section
namespace Gaps.Audit
open Finset
open LeapsInBounds.Folding LeapsInBounds.Proofs.MapFoldingCatalan
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
def below (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i b => b && p i) n
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i b => b + f i) n
def choose (n k : ℕ) := n.descFactorial k / k.factorial
def cat (i : ℕ) := choose (2*i) i / (i+1)
def base := 2^320
def digit (x i : ℕ) := (x >>> (320*i)) % base
def seed : ℕ := total 64 (fun i => (cat i ^ 2) <<< (320*i))
def row (k : ℕ) : ℕ := Nat.rec 1 (fun _ x => (x*seed) % (2^(320*64))) k
def val (k j : ℕ) := digit (row k) j
def step (k j : ℕ) := val (k+1) j == total (j+1) (fun i => cat i ^ 2 * val k (j-i))

lemma below_sound {n : ℕ} {p : ℕ → Bool} (h : below n p = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (below n p && p n) = true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact ih h.1 h'
    · exact h.2

lemma total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [range_zero,sum_empty]; rfl
  | succ n ih =>
    rw [sum_range_succ,← ih]; rfl

lemma choose_eq (n k) : choose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm
lemma cat_eq (i) : cat i = catalan i := by
  rw [cat,choose_eq,catalan_eq_centralBinom_div,Nat.centralBinom]

def rowsOK (R : ℕ) := below 64 (fun j => val 0 j == (if j = 0 then 1 else 0)) &&
  below R (fun k => below 64 (step k))

theorem val_eq {R : ℕ} (h : rowsOK R = true) (k j) (hk : k ≤ R) (hj : j < 64) :
    val k j = Dpow k j := by
  rw [rowsOK,Bool.and_eq_true] at h
  induction k generalizing j with
  | zero =>
    rw [Dpow]
    exact eq_of_beq (below_sound h.1 j hj)
  | succ k ih =>
    have e := eq_of_beq (below_sound (below_sound h.2 k hk) j hj)
    rw [e,total_eq,Dpow,Fin.sum_univ_eq_sum_range (fun i => catalan i ^ 2 * Dpow k (j-i))]
    apply sum_congr rfl
    intro i _
    rw [cat_eq,ih (j-i) (by omega) (by omega)]

def parity (m : ℕ) (odd : Bool) : ℕ := if odd then m%2 else 0

def unfiltered (m : ℕ) (odd ban : Bool) (r : ℕ) : ℕ :=
  if odd then
    let a := (r-m)/2
    choose r m * (cat a * ((if ban then choose a m * 2^m else choose (r-m) m) * cat a))
  else
    cat (r/2) * ((if ban then choose (r/2) (2*m) * 2^(2*m) else choose r (2*m)) *
      cat ((r-2*m)/2)) * choose (2*m) m

theorem raw_exact {m r : ℕ} {odd ban : Bool} (hm : 0 < m) (hr : 2*m ≤ r)
    (hp : r%2 = parity m odd) :
    Nat.card (All m odd ban r) = unfiltered m odd ban r := by
  cases odd <;> simp only [parity,unfiltered,Bool.false_eq_true,ite_false,ite_true,cat_eq,choose_eq] at *
  · exact even_count hm (by omega) (by omega)
  · exact odd_count hm (by omega)

def next (m : ℕ) (odd ban : Bool) (x r : ℕ) : ℕ :=
  if r < 2*m then 0 else
    unfiltered m odd ban r * m / r -
    total r (fun k => if (r-k)%2 = 0 then digit x k * val k ((r-k)/2) else 0)

def coreOK (m : ℕ) (odd ban : Bool) (x R : ℕ) :=
  below (R+1) (fun r => if r%2 = parity m odd then digit x r == next m odd ban x r else true)

theorem core_exact {m x R : ℕ} {odd ban : Bool}
    (hm : 0 < m) (hl : R ≤ 126) (hv : rowsOK 126 = true) (hc : coreOK m odd ban x R = true)
    (r : ℕ) (hr : r ≤ R) (hp : r%2 = parity m odd) :
    Nat.card (Core m odd ban r) = digit x r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have he := below_sound hc r (Nat.lt_succ_of_le hr)
    simp only [ite_eq_left hp,beq_iff_eq] at he
    rw [he,next]
    split
    · rename_i h
      exact Nat.card_eq_zero.mpr (.inl ⟨fun c => by
        have hu := c.property.1.1.union
        have hd := card_le_univ (c.val.F ∪ c.val.L)
        rw [hu,Fintype.card_fin] at hd
        omega⟩)
    · rename_i h
      have ht := rooting m odd ban r
      rw [raw_exact hm (by omega) hp] at ht
      rw [core_step,ht,Nat.mul_div_cancel_left _ (by omega : 0 < r),total_eq]
      refine congrArg (fun y : ℕ => Nat.card (Rooted m odd ban r) - y) ?_
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      split
      · rename_i eh
        have e : r = k + 2*((r-k)/2) := by omega
        have hst : Nat.card (Stratum m odd ban k r) =
            Nat.card (Core m odd ban k) * Dpow k ((r-k)/2) :=
          (congrArg (fun t => Nat.card (Stratum m odd ban k t)) e).trans (stratum_card _ _ _ _ _)
        rw [hst,ih k hk (by omega) (by omega),val_eq hv k _ (by omega) (by omega)]
      · exact stratum_zero (by rintro ⟨j,e⟩; omega)

/-- Generate a candidate table; the checker is independent of this generator. -/
def table (m : ℕ) (odd ban : Bool) (R : ℕ) : ℕ := Nat.rec 0 (fun r x =>
  if r%2 = parity m odd then x + (next m odd ban x r <<< (320*r)) else x) (R+1)

def proposed (m N S x : ℕ) (odd : Bool) :=
  let U := N * digit x N / m
  if odd then U*S else U * (2^m*S) / choose (2*m) m

theorem certify {m n S x R : ℕ} {odd ban : Bool}
    (hm : 0 < m) (hn : 0 < n) (ho : odd = decide (n%2 = 0)) (hb : ban = true → 2 ≤ n)
    (hs : StampUpperBound m S) (hl : R ≤ 126) (hN : m*(n+1) ≤ R)
    (hp : (m*(n+1))%2 = parity m odd)
    (hv : rowsOK 126 = true) (hc : coreOK m odd ban x R = true) :
    UpperBound m (n+1) (proposed m (m*(n+1)) S x odd) := by
  have he := unrooting m odd ban (m*(n+1))
  rw [core_exact hm hl hv hc _ hN hp] at he
  unfold proposed
  dsimp only
  rw [← he,Nat.mul_div_cancel _ hm]
  cases odd
  · simp only [Bool.false_eq_true,ite_false,choose_eq]
    unfold UpperBound
    apply (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega : m ≤ 2*m))).2
    exact oriented_bound hm hn (by simpa using ho.symm) hb hs
  · exact labelled_bound hm hn ho hb hs

end Gaps.Audit
