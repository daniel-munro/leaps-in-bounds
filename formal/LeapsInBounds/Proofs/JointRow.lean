import LeapsInBounds.Proofs.JointFive

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000


/- Every record certifies a lower bound on twice the number of non-green edges.
   Pack the bound in 24 bits, then a slope in 12 bits (offset by 64),
   then an intercept. The checker works with the decoded integers. -/

structure Row where
  prev : ℕ
  start : ℕ
  len : ℕ
  data : ℕ
  extra : ℕ

def Row.entry (p : Row) (n : ℕ) :=
  if p.start ≤ n ∧ n < p.start + p.len then
    (p.data >>> (64*(n-p.start))) % (2^64)
  else 0

def goal (x : ℕ) := x % (2^24)
def slope (x : ℕ) := (x >>> 24) % (2^12)
def intercept (x : ℕ) := x >>> 36
def Row.get (p : Row) (n : ℕ) :=
  let w := goal (p.entry n)
  if w = 0 then
    if p.extra = 0 then n * (n-p.prev)
    else max (n * (n-p.prev)) (10*n-20*p.extra)
  else w

def All (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && All f m

theorem each {f : ℕ → Bool} {m i : ℕ} (pass : All f m = true) (hi : i < m) :
    f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [All,Bool.and_eq_true] at pass
    by_cases e : i = m
    · exact e.symm ▸ pass.1
    exact ih pass.2 (by omega)

def test (prev : Row) (r h l n : ℕ) (x : ℕ) : Bool :=
  let w := goal x
  let a := slope x
  let u := intercept x
  let lo := n - r
  let hi := min (n-1) h
  decide (w % 2 = 0 ∧ a < n+64 ∧ (n+64-a)*(w-2) < n*u) &&
    All (fun i =>
      let d := lo + i
      decide ((a+3*l)*d+u ≤ prev.get (n-1-d) + 2*d*d + 64*d)) (hi+1-lo)

def check (prev p : Row) (h l : ℕ) :=
  All (fun i =>
    let n := p.start+i
    let x := p.entry n
    goal x == 0 || test prev p.prev h l n x) p.len

def Sound (b k : ℕ) (p : Row) : Prop := ∀ n, Need b k n (p.get n)

variable {b k n r h : ℕ} {p prev : Row}

theorem bounds {V : Type} [DecidableEq V] {c : V → V → Fin 3} {S : Finset V}
    (old : Bound ![3,b,k] r) (sy : ∀ x y, c x y = c y x)
    (ok : Free c S ![3,b,k+1]) (sn : #S = n) {x : V} (hx : x ∈ S) :
    n-r ≤ degree c S x ∧ degree c S x ≤ n-1 ∧
    #(nbhd c S 2 x) = n-1-degree c S x := by
  have t : #(nbhd c S 2 x) < r := by
    by_contra! e
    obtain ⟨i,T,u,v,w⟩ := old V c sy _ e
    exact lower sy ok hx i T u v w
  have l := size c hx
  omega

theorem fallback (old : Bound ![3,b,k] r) (n : ℕ) :
    Need b (k+1) n ((n:ℤ) * ↑(n-r)) := by
  intro V _ c sy S sn ok
  have t := sum_le_sum (s := S) (fun _ hx =>
    Int.ofNat_le.mpr (bounds old sy ok sn hx).1)
  rw [sum_const,nsmul_eq_mul,sn] at t
  exact t

theorem certify (hb : b = 2 ∨ b = 3) (old : Bound ![3,b,k] r) (cap : Limit b (k+1) h)
    (prior : Sound b k prev) {x : ℕ} (pass : test prev r h (loss b k) n x = true) :
    Need b (k+1) n (goal x) := by
  intro V _ c sy S sn ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨even,small,cut⟩,table⟩ := pass
  have point : ∀ y ∈ S, ((slope x:ℤ)+3*loss b k) * degree c S y + intercept x ≤
      vol c (nbhd c S 2 y) + 2 * (degree c S y:ℤ) * degree c S y + 64 * degree c S y := by
    intro y hy
    obtain ⟨lo,hi,eq⟩ := bounds old sy ok sn hy
    have l := cap V c sy S ok y hy
    have q := each table (i := degree c S y - (n-r)) (by omega)
    have m := of_decide_eq_true q
    rw [Nat.add_sub_of_le lo] at m
    have w := prior _ V c sy _ eq (lower sy ok hy)
    have u := Int.ofNat_le.mpr m
    push_cast at u
    exact le_trans u (add_le_add_left (add_le_add_left w _) _)
  have v := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sn,sum_add_distrib,← mul_sum] at v
  have g := count sy ok hb
  rw [sn] at g
  change ((slope x:ℤ)+3*loss b k) * vol c S + (n:ℤ)*intercept x ≤
    _ + 64 * vol c S at v
  have le : (n:ℤ) * intercept x ≤ ((n:ℤ)+64-slope x) * vol c S := by
    linarith
  by_contra! bad
  obtain ⟨i,e⟩ := parity sy S
  have high : vol c S ≤ ((goal x - 2 : ℕ) : ℤ) := by omega
  have a := Int.ofNat_lt.mpr cut
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt small)] at a
  push_cast at a
  exact (not_lt_of_ge (le.trans (mul_le_mul_of_nonneg_left high (by omega)))) a

theorem row (hb : b = 2 ∨ b = 3) (old : Bound ![3,b,k] p.prev) (cap : Limit b (k+1) h)
    (adv : p.extra ≠ 0 → b = 2 ∧ p.extra = k ∧ k ≤ 8)
    (prior : Sound b k prev) (pass : check prev p h (loss b k) = true) : Sound b (k+1) p := by
  intro n
  unfold Row.get
  dsimp only
  by_cases w : goal (p.entry n) = 0
  · rw [ite_eq_left w]
    split
    · rw [Nat.cast_mul]
      exact fallback old n
    · rename_i pos
      obtain ⟨rfl,s,hk⟩ := adv pos
      rw [s]
      intro V _ c sy S sn ok
      have l := five_need hk n V c sy S sn ok
      have g := fallback old n V c sy S sn ok
      rw [Nat.cast_max,Nat.cast_mul]
      exact max_le g l
  rw [ite_eq_right w]
  have seg : p.start ≤ n ∧ n < p.start+p.len := by
    by_contra q
    simp [Row.entry,q,goal] at w
  have v := each pass (i := n - p.start) (by omega)
  dsimp only at v
  rw [Nat.add_sub_of_le seg.1,Bool.or_eq_true,beq_iff_eq] at v
  exact certify hb old cap prior (v.resolve_left w)

theorem blank (old : Bound ![3,b,k] r) : Sound b (k+1) ⟨r,0,0,0,0⟩ := by
  intro n
  simpa [Row.get,Row.entry,goal] using fallback old n

end LeapsInBounds.Proofs.JointDegree
