module

public import LeapsInBounds.Proofs.B315.Costs

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Flags
set_option maxHeartbeats 2500000

/-! Counts of ordered samples without replacement by their incidence masks. -/
namespace Sample

abbrev Hist := ℕ → ℤ
def hist (m : V → ℕ) (s : Finset V) : Hist :=
  fun j => ∑ x ∈ s, if m x = j then (1:ℤ) else 0
def takeOne (v : Hist) (i : ℕ) : Hist := fun j => v j - if i=j then 1 else 0

variable {m : V → ℕ} {s : Finset V} {n : ℕ}

theorem taken {x : V} (hx : x ∈ s) : hist m (s.erase x) = takeOne (hist m s) (m x) := by
  funext j
  exact eq_sub_iff_add_eq.mpr (sum_erase_add _ _ hx)

theorem distSum (bd : ∀ x, m x < n) (s : Finset V) (f : ℕ → ℤ) :
    ∑ x ∈ s, f (m x) = total (fun j => hist m s j * f j) n := by
  simp only [total_range,hist,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=range n)]
  exact sum_congr rfl fun x _ => by simp [bd]

theorem reduceSum (bd : ∀ x, m x < n) {f : V → ℤ} {g : ℕ → ℤ}
    (e : ∀ x ∈ s, f x = g (m x)) :
    ∑ x ∈ s, f x = total (fun j => hist m s j * g j) n :=
  (sum_congr rfl e).trans (distSum bd s g)

def draw (n : ℕ) (v : Hist) (f : ℕ → Hist → ℤ) :=
  total (fun i => v i * f i (takeOne v i)) n

def draw3 (n : ℕ) (v : Hist) (f : ℕ → ℕ → ℕ → ℤ) :=
  draw n v fun i u => draw n u fun j w => total (fun k => w k * f i j k) n

def draw4 (n : ℕ) (v : Hist) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  draw n v fun i u => draw3 n u (f i)

theorem draw3_eq (bd : ∀ x, m x < n) (s : Finset V) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, ∑ z ∈ (s.erase x).erase y, f (m x) (m y) (m z)) =
      draw3 n (hist m s) f := by
  unfold draw3 draw
  apply reduceSum bd
  intro x hx
  rw [←taken hx]
  apply reduceSum bd
  intro y hy
  rw [←taken hy]
  exact distSum bd _ _

theorem draw4_eq (bd : ∀ x, m x < n) (s : Finset V) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, ∑ z ∈ (s.erase x).erase y,
      ∑ a ∈ ((s.erase x).erase y).erase z, f (m x) (m y) (m z) (m a)) =
      draw4 n (hist m s) f := by
  unfold draw4 draw
  apply reduceSum bd
  intro x hx
  rw [←taken hx]
  exact draw3_eq bd _ _

variable {t : ℕ} {A : M} {u : Fin t → V} {H : Mat t}

def bins (A : M) (u : Fin t → V) := hist (mask A u) (spare u)
theorem bins_nn (A : M) (u : Fin t → V) (j : ℕ) : 0 ≤ bins A u j := by
  unfold bins hist
  apply sum_nonneg
  intro x _
  split <;> decide

theorem bins_sum (h : Avoid A) (hu : Fits A H u) :
    total (bins A u) (2^t) = (34:ℤ)-t := by
  have e := distSum (fun x => (mask_spec h u x).1) (spare u) (fun _ => 1)
  simpa [bins,spare_card hu.1] using e.symm

theorem bins_deg (h : Avoid A) (hu : Fits A H u) (i : Fin t) :
    ∑ k, H i k + total (fun j => bins A u j * cell j i) (2^t) = deg A (u i) := by
  rw [←degreePartition h hu i,distSum (fun x => (mask_spec h u x).1) (spare u) (fun j => cell j i)]
  rfl

theorem bins_common (h : Avoid A) (hu : Fits A H u) (i j : Fin t) :
    ∑ k, H i k * H j k + total (fun z => bins A u z * (cell z i * cell z j)) (2^t) =
      common A (u i) (u j) := by
  have old : ∑ x ∈ univ.image u, A (u i) x * A (u j) x = ∑ k, H i k * H j k := by
    rw [sum_image hu.1.injOn]
    exact sum_congr rfl fun k _ => by rw [hu.2,hu.2]
  have new : ∑ x ∈ spare u, A (u i) x * A (u j) x =
      total (fun z => bins A u z * (cell z i * cell z j)) (2^t) := by
    apply reduceSum (fun x => (mask_spec h u x).1)
    exact fun x _ => by rw [(mask_spec h u x).2,(mask_spec h u x).2,h.symm _ x,h.symm (u j) x]
  rw [←old,←new,add_comm]
  unfold spare common
  rw [sum_sdiff (subset_univ (univ.image u))]
  exact sum_congr rfl fun x _ => by rw [h.symm (u j) x]

end Sample

/-! Computing the histograms for ordered pairs and triangles.
The last vertex in the prefix is the marked one, so the high bit of each
mask corresponds to the first degree shown in the formulas. -/
namespace Sample

def pairBins (e a b c : ℤ) : Hist
  | 0 => 32-a-b+2*e+c
  | 1 => b-e-c
  | 2 => a-e-c
  | 3 => c
  | _ => 0

def triBins (a b c u v w k : ℤ) : Hist
  | 0 => 34-a-b-c+u+v+w-k
  | 1 => c-u-v+k
  | 2 => b-u-w+k
  | 3 => u-1-k
  | 4 => a-v-w+k
  | 5 => v-1-k
  | 6 => w-1-k
  | 7 => k
  | _ => 0

variable {A : M} {t : ℕ} {p : Fin t → V} {H : Mat t}

theorem bins_zero (h : Avoid A) (p : Fin t → V) (j : ℕ) (hj : 2^t ≤ j) :
    bins A p j = 0 := by
  unfold bins hist
  apply sum_eq_zero
  exact fun x _ => ite_eq_right (ne_of_lt (lt_of_lt_of_le (mask_spec h p x).1 hj))

def pairMat (e : ℤ) : Mat 2 := fun i j => if i=j then 0 else e
def triMat : Mat 3 := fun i j => if i=j then 0 else 1

theorem pair_bins (h : Avoid A) {p : Fin 2 → V} {e : ℤ} (hp : Fits A (pairMat e) p) :
    bins A p = pairBins e (deg A (p 1)) (deg A (p 0)) (common A (p 1) (p 0)) := by
  have h0 := bins_sum h hp
  have h1 := bins_deg h hp 0
  have h2 := bins_deg h hp 1
  have h3 := bins_common h hp 1 0
  norm_num [Fin.sum_univ_succ,pairMat,total,cell] at h0 h1 h2 h3
  funext j
  by_cases hj : j < 4
  · interval_cases j <;> simp only [pairBins] <;> linarith only [h0,h1,h2,h3]
  rw [bins_zero h p j (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
  rw [Nat.add_comm]
  rfl

theorem tri_bins (h : Avoid A) {p : Fin 3 → V} (hp : Fits A triMat p) :
    bins A p = triBins (deg A (p 2)) (deg A (p 1)) (deg A (p 0))
      (common A (p 1) (p 0)) (common A (p 2) (p 0)) (common A (p 2) (p 1)) (bins A p 7) := by
  have h0 := bins_sum h hp
  have h1 := bins_deg h hp 0
  have h2 := bins_deg h hp 1
  have h3 := bins_deg h hp 2
  have h4 := bins_common h hp 1 0
  have h5 := bins_common h hp 2 0
  have h6 := bins_common h hp 2 1
  norm_num [Fin.sum_univ_succ,triMat,total,cell] at h0 h1 h2 h3 h4 h5 h6
  funext j
  by_cases hj : j < 8
  · interval_cases j <;> simp only [triBins] <;> linarith only [h0,h1,h2,h3,h4,h5,h6]
  rw [bins_zero h p j (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ j by omega)
  rw [Nat.add_comm]
  rfl

end Sample

/-! Functions of the ordered masks of an extension. The same tables are
used in the local calculation and the six-vertex calculation. -/
namespace Sample

def entry (w i : ℕ) : ℤ := (((w >>> (64*i)) % 18446744073709551616 : ℕ) : ℤ) - 9223372036854775808
def byteAt (w i : ℕ) : ℕ := (w >>> (8*i)) % 256

structure Rates where
  key4 : ℕ
  key3 : ℕ
  blue : ℕ
  red : ℕ
  face : ℕ

def Rates.p (r : Rates) (e : ℤ) (x y z a : ℕ) :=
  entry (if e=0 then r.blue else r.red) (byteAt r.key4 (x+4*(y+4*(z+4*a))))
def Rates.t (r : Rates) (x y z : ℕ) :=
  entry r.face (byteAt r.key3 (x+8*(y+8*z)))

abbrev Family := ℤ → Rates

def pay2 (r : Rates) (e : ℤ) (v : Hist) := draw4 4 v (r.p e)
def pay3 (r : Rates) (v : Hist) := draw3 8 v r.t
def lift4 (f : ℕ → ℕ → ℕ → ℕ → ℤ) (x y z a : ℕ) :=
  f x (y/2) (z/2/2) (a/2/2/2)
noncomputable def bill2 (A : M) (S : Finset V) (r : Rates) (e : ℤ) :=
  pick A S (pairMat e) fun p => pay2 r e (bins A p)
noncomputable def bill3 (A : M) (S : Finset V) (r : Rates) :=
  pick A S triMat fun p => pay3 r (bins A p)
noncomputable def bill (A : M) (S : Finset V) (r : Rates) :=
  bill2 A S r 0 + bill2 A S r 1 + bill3 A S r

variable {A : M} {S : Finset V} {r : Rates}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)} {i : ℕ}

theorem bill2_eq (h : Avoid A) (S : Finset V) (r : Rates) (e : ℤ) :
    bill2 A S r e = four A S (pairMat e) (lift4 (r.p e)) := by
  rw [Sample.four_eq h S _ (by decide)]
  unfold bill2
  congr 1
  funext p
  simp only [lift4,mask_cons h]
  exact (draw4_eq (n:=4) (fun x => (mask_spec h p x).1) (spare p) _).symm

theorem bill3_eq (h : Avoid A) (S : Finset V) (r : Rates) :
    bill3 A S r = ∑ i ∈ range (2^3), ∑ j ∈ range (2^(3+1)), ∑ k ∈ range (2^(3+2)),
      r.t i (j/2) (k/2/2) * cnt A S (ins (ins (ins triMat i) j) k) := by
  rw [three h S _ (by decide)]
  unfold bill3
  congr 1
  funext p
  exact (draw3_eq (n:=8) (fun x => (mask_spec h p x).1) (spare p) _).symm

/-- A certificate packet with an upper bound on its represented expression. -/
def Bounded (F : ℕ → ℤ) (p : Packet) (x : ℤ) :=
  ∃ y, y ≤ x ∧ Represents F p y

theorem Bounded.add {w : ℕ → ℤ} {p q : Packet} {x y : ℤ}
    (a : Bounded w p x) (b : Bounded w q y) : Bounded w (plus p q) (x+y) := by
  obtain ⟨u,h1,t⟩ := a
  obtain ⟨v,h2,s⟩ := b
  exact ⟨u+v,add_le_add h1 h2,t.plus s⟩

def extension2 (e : ℤ) (r : Rates) (l : List (ℕ × ℕ)) (x y z a : ℕ) :=
  pairTerms 34 2 l x y z a + lift4 (r.p e) x y z a

theorem pair_packet (h : Avoid A) (s2 : Stage S 2 xs ys es) (s3 : Stage S 3 ys zs fs)
    (s4 : Stage S 4 zs ws gs) (s5 : Stage S 5 ws vs hs)
    (hi : i < xs.length) (e : ℤ) (matchE : matrix 2 (get xs i) = pairMat e)
    (r : Rates) (l : List (ℕ × ℕ)) :
    Bounded (F A S 6 vs) (fourPack 2 fs gs hs (es[i]?.getD []) (extension2 e r l))
      (-bill2 A S r e) := by
  refine ⟨_,?_,pack_four h s2 s3 s4 s5 hi (extension2 e r l)⟩
  rw [bill2_eq h,matchE]
  have pos := pair_nn_sum h S (pairMat e) l (by decide) (by decide)
  unfold four at *
  simp only [extension2,add_mul,sum_add_distrib]
  omega

theorem face_packet (h : Avoid A) (s3 : Stage S 3 ys zs fs) (s4 : Stage S 4 zs ws gs)
    (s5 : Stage S 5 ws vs hs) (hi : i < ys.length) (matchT : matrix 3 (get ys i) = triMat)
    (r : Rates) :
    Bounded (F A S 6 vs) (triplePack 3 gs hs (fs[i]?.getD []) r.t) (-bill3 A S r) := by
  refine ⟨_,?_,pack_three h s3 s4 s5 hi r.t⟩
  rw [bill3_eq h,matchT]
  simp only [neg_mul,sum_neg_distrib]
  exact le_rfl

theorem unmarked_pair (h : Avoid A) (s2 : Stage S 2 xs ys es) (s3 : Stage S 3 ys zs fs)
    (s4 : Stage S 4 zs ws gs) (s5 : Stage S 5 ws vs hs) (hi : i < xs.length)
    (l : List (ℕ × ℕ)) :
    Nonpos (F A S 6 vs) (fourPack 2 fs gs hs (es[i]?.getD []) (pairTerms 34 2 l)) :=
  ⟨_,neg_nonpos.mpr (pair_nn_sum h S _ l (by decide) (by decide)),pack_four h s2 s3 s4 s5 hi _⟩

end Sample

/-! Sum over the five possible degrees of the marked vertex. -/
namespace Sample

def mark (A : M) (d : ℤ) := univ.filter fun i => deg A i = d

variable {n : ℕ} {A : M}

theorem mark_pin (A : M) (d : ℤ) (u : Fin (n+1) → V) :
    pinned (mark A d) u ↔ deg A (u (Fin.last n)) = d := by
  constructor
  · exact fun a => (mem_filter.mp (a (Fin.last n) rfl)).2
  intro q i hi
  have e : i = Fin.last n := Fin.ext (by simp; omega)
  exact mem_filter.mpr ⟨mem_univ _,e.symm ▸ q⟩

theorem five (g : Range A) (H : Mat (n+1)) (f : ℤ → (Fin (n+1) → V) → ℤ) :
    pick A (mark A 9) H (f 9) + pick A (mark A 10) H (f 10) +
      pick A (mark A 11) H (f 11) + pick A (mark A 12) H (f 12) +
      pick A (mark A 13) H (f 13) = select A H (fun u => f (deg A (u (Fin.last n))) u) := by
  classical
  unfold pick select
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [mark_pin]
  have hlo := g.low (u (Fin.last n))
  have hhi := g.high (u (Fin.last n))
  interval_cases d : deg A (u (Fin.last n)) <;> simp

theorem five_F (g : Range A) (xs : List ℕ) (i : ℕ) :
    F A (mark A 9) 6 xs i + F A (mark A 10) 6 xs i + F A (mark A 11) 6 xs i +
      F A (mark A 12) 6 xs i + F A (mark A 13) 6 xs i = F A univ 6 xs i := by
  by_cases q : i=0
  · simp [F,q]
  simp only [F,ite_eq_right q,cnt_all]
  exact five (n:=5) g (matrix 6 (get xs (i-1))) fun _ _ => 1

noncomputable def allPair (A : M) (f : Family) (e : ℤ) :=
  select A (pairMat e) fun p => pay2 (f (deg A (p 1))) e (bins A p)
noncomputable def allFace (A : M) (f : Family) :=
  select A triMat fun p => pay3 (f (deg A (p 2))) (bins A p)

theorem five_bill (g : Range A) (f : Family) :
    bill A (mark A 9) (f 9) + bill A (mark A 10) (f 10) + bill A (mark A 11) (f 11) +
      bill A (mark A 12) (f 12) + bill A (mark A 13) (f 13) =
      allPair A f 0 + allPair A f 1 + allFace A f := by
  have pairs (e : ℤ) : bill2 A (mark A 9) (f 9) e + bill2 A (mark A 10) (f 10) e +
      bill2 A (mark A 11) (f 11) e + bill2 A (mark A 12) (f 12) e +
      bill2 A (mark A 13) (f 13) e = allPair A f e :=
    five (n:=1) g _ (fun d p => pay2 (f d) e (bins A p))
  have faces : bill3 A (mark A 9) (f 9) + bill3 A (mark A 10) (f 10) +
      bill3 A (mark A 11) (f 11) + bill3 A (mark A 12) (f 12) +
      bill3 A (mark A 13) (f 13) = allFace A f :=
    five (n:=2) g _ (fun d p => pay3 (f d) (bins A p))
  rw [←pairs,←pairs,←faces]
  unfold bill
  abel

end Sample

/-! Symmetrizing functions on ordered embeddings. -/
namespace Sample

variable {A : M} {n : ℕ} {H : Mat n}

theorem sel_eq {f g : (Fin n → V) → ℤ} (q : ∀ p, Fits A H p → f p = g p) :
    select A H f = select A H g := by
  unfold select
  apply sum_congr rfl
  intro p _
  split
  · exact q p ‹_›
  rfl

theorem sel_add (A : M) (H : Mat n) (f g : (Fin n → V) → ℤ) :
    select A H (fun p => f p + g p) = select A H f + select A H g := by
  unfold select
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split <;> simp

theorem sel_perm (A : M) (f : (Fin n → V) → ℤ) (e : Equiv.Perm (Fin n))
    (he : ∀ i j, H (e i) (e j) = H i j) :
    select A H (fun p => f (p ∘ e)) = select A H f := by
  classical
  unfold select
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ ?_
  intro p
  have iff : Fits A H p ↔ Fits A H (p ∘ e) := by
    constructor
    · exact fun q => ⟨q.1.comp e.injective,fun i j => (q.2 _ _).trans (he i j)⟩
    intro q
    constructor
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      exact fun r => congrArg e (q.1 r)
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact (q.2 i j).trans (he i j).symm
  rw [if_congr iff rfl rfl]
  rfl

theorem sel_pair (A : M) (e : ℤ) (f : V → V → ℤ)
    (q : ∀ p, Fits A (pairMat e) p → 0 ≤ f (p 1) (p 0) + f (p 0) (p 1)) :
    0 ≤ select A (pairMat e) (fun p => f (p 1) (p 0)) := by
  have s := sel_perm (H:=pairMat e) A (fun p => f (p 1) (p 0)) (Equiv.swap 0 1)
    (fun i j => by simp [pairMat])
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at s
  have r := select_nn (A:=A) (H:=pairMat e) (f:=fun p => f (p 1) (p 0) + f (p 0) (p 1)) q
  rw [sel_add,s] at r
  linarith only [r]

theorem swap01 (A : M) (f : V → V → V → ℤ) :
    select A triMat (fun p => f (p 2) (p 0) (p 1)) =
      select A triMat (fun p => f (p 2) (p 1) (p 0)) := by
  have t := sel_perm (H:=triMat) A (fun p => f (p 2) (p 1) (p 0)) (Equiv.swap 0 1)
    (fun i j => by simp [triMat])
  simpa [Equiv.swap_apply_def] using t

theorem swap12 (A : M) (f : V → V → V → ℤ) :
    select A triMat (fun p => f (p 1) (p 2) (p 0)) =
      select A triMat (fun p => f (p 2) (p 1) (p 0)) := by
  have t := sel_perm (H:=triMat) A (fun p => f (p 2) (p 1) (p 0)) (Equiv.swap 1 2)
    (fun i j => by simp [triMat])
  simpa [Equiv.swap_apply_def] using t

def sixWays {α : Type} (f : α → α → α → ℤ) (a b c : α) :=
  f a b c + f a c b + f b a c + f b c a + f c a b + f c b a

theorem sel_face (A : M) (f : V → V → V → ℤ)
    (q : ∀ p, Fits A triMat p → 0 ≤ sixWays f (p 2) (p 1) (p 0)) :
    0 ≤ select A triMat (fun p => f (p 2) (p 1) (p 0)) := by
  have w := select_nn (A:=A) (H:=triMat) (f:=fun p => sixWays f (p 2) (p 1) (p 0)) q
  have j := swap12 A (fun a b c => f a c b)
  have k := swap01 A (fun a b c => f b a c)
  have s := swap01 A (fun a b c => f b c a)
  simp only [sixWays,sel_add] at w
  rw [s,k,j,swap01,swap12] at w
  omega

end Sample

namespace Sample

def parts (a b c d : Packet) := plus (plus (plus (plus blank a) b) c) d

theorem split4 {f : ℕ → Packet} {a b c d : Packet} (u : f 0 = a) (v : f 1 = b)
    (w : f 2 = c) (x : f 3 = d) : combine f 4 = parts a b c d := by
  rw [←u,←v,←w,←x]
  rfl

end Sample

end LeapsInBounds.Proofs.B315
