module

public import LeapsInBounds.Proofs.BookRamsey719.Surplus

@[expose] public section

/-!
# A necessary inequality for every integer assignment on the good neighbours
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {n : ℕ} {o : V} {f : ℕ → V}

/-- A labelling by the integers from zero up to n, with values elsewhere ignored. -/
structure Naming (A : Graph) (o : V) (n : ℕ) (f : ℕ → V) : Prop where
  into : ∀ i, i < n → f i ∈ good A o
  inj : ∀ i, i < n → ∀ j, j < n → f i = f j → i = j
  onto : ∀ x ∈ good A o, ∃ i, i < n ∧ f i = x

abbrev Array2 := ℕ → ℕ → ℤ
def link (A : Graph) (f : ℕ → V) : Array2 := fun i j => A (f i) (f j)
def productAt (n : ℕ) (B : Array2) (w : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range n, B i j * w j
def energy (n : ℕ) (B : Array2) (w : ℕ → ℤ) :=
  12*(∑ i ∈ range n, w i)^2 +
    ∑ i ∈ range n, (10*(w i)^2 - 7*w i*productAt n B w i - (productAt n B w i)^2)
def dot (k : ℕ) (X : Array2) (i j : ℕ) := ∑ t ∈ range k, X t i * X t j

def Admissible (n : ℕ) (B : Array2) :=
  ∀ (k : ℕ) (X : Array2) (c : ℤ), 0 ≤ c →
    (∀ i < n, ∀ j < n, -c ≤ dot k X i j) →
    0 ≤ (∑ t ∈ range k, energy n B (X t)) + c*(8*n-76)

theorem Naming.sum (b : Naming A o n f) (g : V → ℤ) :
    (∑ i ∈ range n, g (f i)) = ∑ x ∈ good A o, g x := by
  refine sum_bij (fun i _ => f i) (fun i hi => b.into i (mem_range.mp hi))
    (fun i hi j hj => b.inj i (mem_range.mp hi) j (mem_range.mp hj)) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨i,h,e⟩ := b.onto x hx
  exact ⟨i,mem_range.mpr h,e⟩

theorem Naming.card (b : Naming A o n f) : (good A o).card = n := by
  have z := b.sum (fun _ => 1)
  simpa using z.symm

def bilinear (n : ℕ) (T : Array2) (w : ℕ → ℤ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, w i * w j * T i j

private theorem form (n : ℕ) (B E T : Array2) (w : ℕ → ℤ)
    (cap : ∀ i < n, ∀ j < n,
      T i j = 13 - 7*B i j - E i j + (if i = j then 10 else 0)) :
    bilinear n T w = energy n B w - bilinear n E w + (∑ i ∈ range n, w i)^2 +
      ∑ i ∈ range n, (productAt n B w i)^2 := by
  have pt (i) (hi : i ∈ range n) (j) (hj : j ∈ range n) :
      w i*w j*T i j = 13*(w i*w j)-7*w i*(B i j*w j) - w i*w j*E i j +
      (if i = j then 10*(w i)^2 else 0) := by
    rw [cap i (mem_range.mp hi) j (mem_range.mp hj)]
    split_ifs with h
    · subst j; ring
    ring
  unfold bilinear energy productAt
  rw [sum_congr rfl (fun i hi => sum_congr rfl (pt i hi))]
  have diag (i) (hi : i ∈ range n) :
      (∑ j ∈ range n, if i = j then 10*(w i)^2 else 0) = 10*(w i)^2 := by
    rw [sum_ite_eq,ite_eq_left hi]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_congr rfl diag,← sum_mul, ← mul_sum]
  ring

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23) (b : Naming A o n f)
include h b

omit b in
theorem common_form (w : ℕ → ℤ) :
    bilinear n (fun i j => common A (f i) (f j)) w =
      ∑ x, (∑ i ∈ range n, A x (f i)*w i)^2 := by
  unfold bilinear
  have pt (i j) : w i*w j*common A (f i) (f j) =
      ∑ x, A x (f i)*w i*(A x (f j)*w j) := by
    rw [common, mul_sum]
    exact sum_congr rfl fun x _ => by rw [h.symm (f i) x]; ring
  simp_rw [pt]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sq,sum_mul_sum]

theorem gram_one (w : ℕ → ℤ) :
    bilinear n (fun i j => D A (f i) (f j)) w ≤ energy n (link A f) w := by
  let r (x) := ∑ i ∈ range n, A x (f i)*w i
  have nr : o ∉ good A o := fun z => red_ne h (mem_good.mp z).1 rfl
  have ey : r o = ∑ i ∈ range n, w i := by
    exact sum_congr rfl fun i hi => by rw [(mem_good.mp (b.into i (mem_range.mp hi))).1,one_mul]
  have lo : (r o)^2 + ∑ i ∈ range n, (productAt n (link A f) w i)^2 ≤ ∑ x, (r x)^2 := by
    change _ + (∑ i ∈ range n,(r (f i))^2) ≤ _
    rw [b.sum fun i => (r i)^2,← sum_insert (f:=fun i => (r i)^2) nr]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
  rw [ey] at lo
  have cap (i) (hi : i < n) (j) (hj : j < n) :
      common A (f i) (f j) = 13 - 7*link A f i j - D A (f i) (f j) +
        (if i = j then 10 else 0) := by
    have ai := (mem_good.mp (b.into i hi)).2.1
    have aj := (mem_good.mp (b.into j hj)).2.1
    have e : (f i = f j) ↔ i = j := ⟨b.inj i hi j hj, congrArg f⟩
    unfold D deficit link
    rw [ai,aj]
    simp only [e]
    norm_num
    ring
  have u := form n (link A f) (fun i j => D A (f i) (f j)) (fun i j => common A (f i) (f j)) w cap
  have q := common_form (f:=f) (n:=n) h w
  unfold r at lo
  linarith only [q,u,lo]

include mx ho

theorem slack_sum : (∑ i ∈ range n, ∑ j ∈ range n, D A (f i) (f j)) ≤ 8*n - (76:ℤ) := by
  have w (i) : (∑ j ∈ range n, D A (f i) (f j)) = ∑ x ∈ good A o, D A (f i) x :=
    b.sum (D A (f i))
  rw [sum_congr rfl (fun i _ => w i), b.sum (fun a => ∑ x ∈ good A o, D A a x)]
  have u : unused A (good A o) ≤ unused A (redNeighbors A o) := by
    refine le_trans (b:=∑ i ∈ good A o, ∑ j ∈ redNeighbors A o, D A i j) ?_ ?_
    · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (good_sub A o) fun j _ _ => dn h i j
    exact sum_le_sum_of_subset_of_nonneg (good_sub A o) fun i _ _ => sum_nonneg fun j _ => dn h i j
  have q := local_bound h mx ho
  rw [b.card] at q
  exact u.trans (by linarith only [q,sn h o])

theorem gram : Admissible n (link A f) := by
  intro k X c hc valid
  let E := fun i j => D A (f i) (f j)
  have z := sum_le_sum (s:=range k) fun t _ => gram_one h b (X t)
  have lo (i) (hi : i ∈ range n) (j) (hj : j ∈ range n) :
      -c*E i j ≤ (∑ t ∈ range k, X t i * X t j * E i j) := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (valid i (mem_range.mp hi) j (mem_range.mp hj)) (dn h _ _)
  have a := sum_le_sum fun i hi => sum_le_sum (lo i hi)
  have z' : (∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range k, X t i * X t j * E i j) =
      ∑ t ∈ range k, bilinear n E (X t) := by
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    rfl
  rw [z'] at a
  simp only [← mul_sum] at a
  have u := mul_le_mul_of_nonneg_left (slack_sum h mx ho b) hc
  unfold E at a
  linarith! only [z,a,u]
end LeapsInBounds.Proofs.BookRamsey719
