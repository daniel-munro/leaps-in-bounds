module

public import LeapsInBounds.Proofs.B315.Root

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Flags
set_option maxHeartbeats 2500000

/-! One-vertex extensions with page and degree budgets. -/
namespace Sample

variable {t z i : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)}

structure Band where
  lo : ℤ
  hi : ℤ
  first : ℤ
  last : ℤ

structure Within (A : M) (S : Finset V) (c : Band) : Prop where
  all : ∀ v, c.lo ≤ deg A v ∧ deg A v ≤ c.hi
  root : ∀ v ∈ S, c.first ≤ deg A v ∧ deg A v ≤ c.last

structure TestD where
  i : ℕ
  upper : Bool
  a : ℕ

def debit (t z : ℕ) (c : Band) (e : TestD) (x : ℕ) : ℤ :=
  let m := total (fun k => atBit t z e.i k) t + ((34:ℤ)-t)*cell x e.i
  let low := if e.i+1=t then c.first else c.lo
  let high := if e.i+1=t then c.last else c.hi
  (e.a:ℤ) * (if e.upper then high - m else m - low)

def charges (t z : ℕ) (c : Band) (x : ℕ) : List TestD → ℤ
  | [] => 0
  | e::l => debit t z c e x + charges t z c x l

theorem degreePartition (h : Avoid A) {u : Fin t → V} (hu : Fits A H u) (i : Fin t) :
    ∑ k, H i k + ∑ x ∈ spare u, cell (mask A u x) i = deg A (u i) := by
  have old : ∑ x ∈ univ.image u, A (u i) x = ∑ k, H i k := by
    rw [sum_image hu.1.injOn]
    exact sum_congr rfl fun j _ => hu.2 i j
  have new : ∑ x ∈ spare u, A (u i) x = ∑ x ∈ spare u, cell (mask A u x) i := by
    exact sum_congr rfl fun x _ => (h.symm _ _).trans ((mask_spec h u x).2 i).symm
  rw [←old,←new,add_comm]
  exact sum_sdiff (subset_univ _)

variable {c : Band}

theorem debit_nn (h : Avoid A) (bounds : Within A S c) (pos : 0 < t)
    (e : TestD) (ok : e.i < t) :
    0 ≤ ∑ x ∈ range (2^t), debit t z c e x * cnt A S (ins (matrix t z) x) := by
  rw [one h S _ pos]
  apply pick_nn
  intro u hu marked
  let i : Fin t := ⟨e.i,ok⟩
  have card := spare_card hu.1
  norm_num at card
  have ii : total (fun k => atBit t z e.i k) t = ∑ k, matrix t z i k := by
    rw [total_range,← Fin.sum_univ_eq_sum_range]
    rfl
  have part := degreePartition h hu i
  rw [←ii] at part
  change total _ t + ∑ x ∈ spare u, cell (mask A u x) e.i = _ at part
  have rangeu : (if e.i+1=t then c.first else c.lo) ≤ deg A (u i) ∧
      deg A (u i) ≤ (if e.i+1=t then c.last else c.hi) := by
    by_cases eq : e.i+1 = t
    · simp only [ite_eq_left eq]
      exact bounds.root _ (marked i eq)
    simp only [ite_eq_right eq]
    exact bounds.all _
  have nn : 0 ≤ (34:ℤ)-t := by omega
  simp only [debit,← mul_sum]
  apply mul_nonneg (Int.natCast_nonneg _)
  cases e.upper <;> simp only [Bool.false_eq_true,ite_true,ite_false,sum_sub_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card]
  · rw [← part] at rangeu
    linarith only [mul_nonneg nn (sub_nonneg.mpr rangeu.1)]
  · rw [← part] at rangeu
    linarith only [mul_nonneg nn (sub_nonneg.mpr rangeu.2)]

theorem charge_nn (h : Avoid A) (bounds : Within A S c) (pos : 0 < t)
    (l : List TestD) (ok : l.all (fun e => decide (e.i < t)) = true) :
    0 ≤ ∑ x ∈ range (2^t), charges t z c x l * cnt A S (ins (matrix t z) x) := by
  induction l with
  | nil => simp [charges]
  | cons e l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [charges,add_mul,sum_add_distrib]
    exact add_nonneg (debit_nn h bounds pos e (of_decide_eq_true ok.1)) (ih ok.2)

theorem page_nn (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t)
    {i j : Fin t} (ne : i ≠ j) :
    0 ≤ ∑ x ∈ range (2^t), pageRow 34 2 14 H i j x * cnt A S (ins H x) := by
  rw [one h S _ pos]
  refine pick_nn fun u hu _ => ?_
  have rem := remaining h hu ne
  have sz := spare_card hu.1
  have w := mul_le_mul_of_nonneg_left rem (show 0 ≤ (↑(34:ℕ):ℤ) - t by omega)
  simp only [pageRow,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,sz]
  exact sub_nonneg.mpr w

theorem pageCost_mark (h : Avoid A) (S : Finset V) (pos : 0 < t) {l : List Cap}
    (ok : admissible t l = true) :
    0 ≤ ∑ x ∈ range (2^t), pageCost 34 t 2 14 z x l * cnt A S (ins (matrix t z) x) := by
  induction l with
  | nil => simp [pageCost]
  | cons e l ih =>
    have eh := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have et : admissible t l = true := List.all_eq_true.mpr
      fun a ha => List.all_eq_true.mp ok a (by simp [ha])
    let i : Fin t := ⟨e.i,by omega⟩
    let j : Fin t := ⟨e.j,eh.2⟩
    have ne : i ≠ j := fun eq => eh.1.ne (congrArg Fin.val eq)
    have row := mul_nonneg (Int.natCast_nonneg e.a) (page_nn h S (matrix t z) pos ne)
    have eq (x : ℕ) : coeff 34 t 2 14 z e x = (e.a:ℤ) * pageRow 34 2 14 (matrix t z) i j x := by
      unfold pageRow slack
      rw [←used_eq]
      rfl
    simp only [pageCost,eq,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih et)

def onePack (t : ℕ) (ed : List ℕ) (f : ℕ → ℤ) :=
  combine (fun x => put (index (get ed x)) (-f x)) (2^t)

theorem pack_one (h : Avoid A) (e : Stage S t xs ys es) (hi : i < xs.length)
    (f : ℕ → ℤ) :
    Represents (F A S (t+1) ys) (onePack t (es[i]?.getD []) f)
      (∑ x ∈ range (2^t), -f x * cnt A S (ins (matrix t (get xs i)) x)) := by
  apply Represents.combine
  intro x hx
  rw [(e.first h hi hx).read]
  exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [F])

def basicPack (t : ℕ) (xs : List ℕ) (es : List (List ℕ)) (c : Band)
    (i : ℕ) (caps : List Cap) (tests : List TestD) :=
  onePack t (es[i]?.getD []) fun x => pageCost 34 t 2 14 (get xs i) x caps + charges t (get xs i) c x tests

theorem basics_ok (h : Avoid A) (bounds : Within A S c) (e : Stage S t xs ys es)
    (hi : i < xs.length) (caps : List Cap) (tests : List TestD)
    (ok : admissible t caps = true) (okd : tests.all (fun a => decide (a.i < t)) = true) :
    Nonpos (F A S (t+1) ys) (basicPack t xs es c i caps tests) := by
  unfold basicPack
  refine ⟨_,?_,pack_one h e hi _⟩
  simp only [neg_mul,sum_neg_distrib,add_mul,sum_add_distrib]
  apply neg_nonpos.mpr
  exact add_nonneg (pageCost_mark h S e.pos ok) (charge_nn h bounds e.pos tests okd)

end Sample

/-! Two-vertex extensions and sums of squares on a restricted first vertex. -/
namespace Sample

variable {t z i q : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)}

theorem pack_last (a : Ref A S H xs q) (h : Avoid A)
    (e : Stage S t xs ys es) (f : ℕ → ℤ) :
    Represents (F A S (t+1) ys) (lastPack t es q f)
      (∑ x ∈ range (2^t), -f x * cnt A S (ins H x)) := by
  unfold lastPack
  by_cases no : index q=0
  · have hz x (hx : x ∈ range (2^t)) : -f x * cnt A S (ins H x) = 0 := by
      rw [a.last h e (mem_range.mp hx),ite_eq_left no]
      simp [F]
    rw [ite_eq_left no,sum_eq_zero hz]
    exact Represents.blank _
  rw [ite_eq_right no]
  apply Represents.combine
  intro x hx
  rw [a.last h e hx,ite_eq_right no]
  exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [F])

def twoPack (t : ℕ) (fs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → ℤ) :=
  combine (fun x => lastPack (t+1) fs (get ed x) (f x)) (2^t)

theorem pack_two (h : Avoid A) (e : Stage S t xs ys es) (v : Stage S (t+1) ys zs fs)
    (hi : i < xs.length) (f : ℕ → ℕ → ℤ) :
    Represents (F A S (t+2) zs) (twoPack t fs (es[i]?.getD []) f)
      (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
        -f x y * cnt A S (ins (ins (matrix t (get xs i)) x) y)) := by
  apply Represents.combine
  intro x hx
  exact pack_last (e.first h hi hx) h v (f x)

theorem square_nn (h : Avoid A) (S : Finset V) (H : Mat t) (w : ℕ → ℤ) (pos : 0 < t)
    (lt : t < 34) :
    0 ≤ (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)),
      squareRow 34 t w i (j/2) * cnt A S (ins (ins H i) j)) := by
  rw [two h S H pos]
  refine pick_nn fun u hu _ => ?_
  have sz := spare_card hu.1
  have eq := sum_square (spare u) (fun x => w (mask A u x))
  rw [sz] at eq
  unfold squareRow
  rw [eq]
  exact mul_nonneg (by omega) (sq_nonneg _)

theorem score_pos (h : Avoid A) (S : Finset V) (H : Mat t) (l : List (ℕ × ℕ))
    (pos : 0 < t) (lt : t < 34) :
    0 ≤ (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      score 34 t x (y/2) l * cnt A S (ins (ins H x) y)) := by
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    obtain ⟨a,w⟩ := a
    simp only [score,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (square_nn h S H _ pos lt)) ih

def squares (t : ℕ) (es fs : List (List ℕ)) (i : ℕ) (l : List (ℕ × ℕ)) :=
  twoPack t fs (es[i]?.getD []) (fun x y => score 34 t x (y/2) l)

theorem square_ok (h : Avoid A) (e : Stage S t xs ys es) (v : Stage S (t+1) ys zs fs)
    (hi : i < xs.length) (l : List (ℕ × ℕ)) :
    Nonpos (F A S (t+2) zs) (squares t es fs i l) := by
  unfold squares
  refine ⟨_,?_,pack_two h e v hi _⟩
  simp only [neg_mul,sum_neg_distrib]
  have := e.small
  exact neg_nonpos.mpr (score_pos h S _ _ e.pos (by omega))

theorem compact {w : ℕ → ℤ} {p : Packet} {v : ℤ × ℕ}
    (a : Nonpos w p) (e : toPair p = v) : Nonpos w (fromPair v) := by
  rw [←e]
  exact a

end Sample

/-! Estimate the entire degree sum on two extensions of a fixed prefix. -/
namespace Sample

variable {t z i : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)}

theorem two_full (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t)
    (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), f i j * cnt A S (ins (ins H i) j)) =
      pick A S H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        f (mask A u x) (mask A (extend x u) y) := by
  have inner (i : ℕ) := one h S (ins H i) (by omega) (f i)
  simp only [inner]
  rw [pick_expand h S H pos (fun i v => ∑ y ∈ spare v, f i (mask A v y))]
  simp only [spare_cons]

def hits (t x : ℕ) := total (fun i => cell x i) t
def interior (t z : ℕ) := total (fun i => total (fun j => atBit t z i j) t) t

theorem mass_part (h : Avoid A) {u : Fin t → V} (hu : Fits A (matrix t z) u) :
    mass A = interior t z + 2 * (∑ x ∈ spare u, hits t (mask A u x)) +
      ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x, A x y := by
  let old := univ.image u
  let fresh := spare u
  have split (f : V → ℤ) : ∑ x, f x = ∑ x ∈ old, f x + ∑ x ∈ fresh, f x := by
    rw [add_comm]
    exact (sum_sdiff (subset_univ _)).symm
  have inter : (∑ x ∈ old, ∑ y ∈ old, A x y) = interior t z := by
    simp only [old,sum_image hu.1.injOn,hu.2,interior,total_range,
      ←Fin.sum_univ_eq_sum_range,matrix]
  have out (x : V) : ∑ y ∈ old, A x y = hits t (mask A u x) := by
    rw [hits,total_range,←Fin.sum_univ_eq_sum_range]
    unfold old
    rw [sum_image hu.1.injOn]
    exact sum_congr rfl fun i _ => ((mask_spec h u x).2 i).symm
  have back : (∑ x ∈ old, ∑ y ∈ fresh, A x y) = ∑ y ∈ fresh, hits t (mask A u y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [←out]
    exact sum_congr rfl fun x _ => h.symm _ _
  have rest : (∑ x ∈ fresh, ∑ y ∈ fresh, A x y) =
      ∑ x ∈ fresh, ∑ y ∈ fresh.erase x, A x y := by
    refine sum_congr rfl fun x hx => ?_
    rw [sum_erase_eq_sub hx,h.loopless,sub_zero]
  unfold mass
  rw [split]
  have ds (x : V) : deg A x = ∑ y ∈ old, A x y + ∑ y ∈ fresh, A x y := split _
  simp only [ds,sum_add_distrib]
  rw [inter,back,rest]
  simp only [out]
  unfold fresh
  ring

def estimate (t z x y : ℕ) : ℤ :=
  interior t z + 2*((34:ℤ)-t)*hits t x + ((34:ℤ)-t)*((33:ℤ)-t)*cell y 0

theorem estimator (h : Avoid A) {u : Fin t → V} (hu : Fits A (matrix t z) u) (B : ℤ) :
    (∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        (estimate t z (mask A u x) (mask A (extend x u) y) - B)) =
      ((34:ℤ)-t)*((33:ℤ)-t)*(mass A - B) := by
  have sz := spare_card hu.1
  norm_num at sz
  have pt (x : V) (hx : x ∈ spare u) :
      (∑ y ∈ (spare u).erase x, (estimate t z (mask A u x) (mask A (extend x u) y) - B)) =
        ((33:ℤ)-t)*(interior t z + 2*(34-t)*hits t (mask A u x) - B) +
          ((34:ℤ)-t)*((33:ℤ)-t)*∑ y ∈ (spare u).erase x, A x y := by
    have eq (y : V) : cell (mask A (extend x u) y) 0 = A x y := by
      simpa [extend,h.symm y x] using (mask_spec h (extend x u) y).2 0
    have n : (((spare u).erase x).card:ℤ) = 33 - t := by
      have := card_erase_add_one hx
      omega
    simp only [estimate,eq,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,n,←mul_sum]
    ring
  rw [sum_congr rfl pt,mass_part h hu]
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sz]
  ring

def mtest (t z : ℕ) (B : ℤ) (up : Bool) (w : ℕ) (x y : ℕ) :=
  (w:ℤ) * (if up then -(estimate t z x y - B) else estimate t z x y - B)

theorem mtest_nn (h : Avoid A) (S : Finset V) (pos : 0 < t) (lt : t < 34)
    (B : ℤ) (up : Bool) (w : ℕ) (bound : if up then mass A ≤ B else B ≤ mass A) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      mtest t z B up w x y * cnt A S (ins (ins (matrix t z) x) y) := by
  rw [two_full h S _ pos]
  apply pick_nn
  intro u hu _
  have scale : 0 ≤ ((34:ℤ)-t)*((33:ℤ)-t) := mul_nonneg (by omega) (by omega)
  simp only [mtest,←mul_sum]
  apply mul_nonneg (Int.natCast_nonneg _)
  cases up
  · simp only [Bool.false_eq_true,ite_false,estimator h hu] at bound ⊢
    exact mul_nonneg scale (sub_nonneg.mpr bound)
  simp only [ite_true,sum_neg_distrib,estimator h hu] at bound ⊢
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos scale (sub_nonpos.mpr bound))

def mpack (t : ℕ) (xs : List ℕ) (es fs : List (List ℕ)) (i : ℕ)
    (B : ℤ) (up : Bool) (w : ℕ) : Packet :=
  twoPack t fs (es[i]?.getD []) (mtest t (get xs i) B up w)

theorem mass_ok (h : Avoid A) (e : Stage S t xs ys es) (v : Stage S (t+1) ys zs fs)
    (hi : i < xs.length) (B : ℤ) (up : Bool) (w : ℕ)
    (bound : if up then mass A ≤ B else B ≤ mass A) :
    Nonpos (F A S (t+2) zs) (mpack t xs es fs i B up w) := by
  unfold mpack
  refine ⟨_,?_,pack_two h e v hi _⟩
  simp only [neg_mul,sum_neg_distrib]
  have := e.small
  exact neg_nonpos.mpr (mtest_nn h S e.pos (by omega) B up w bound)

end Sample

/-! Page slack times a square, now with an arbitrary permitted root set.
The combinatorial identity sum_loc and coefficient encodings are from
BookRamseyMore.Triples and Extra. -/
namespace Sample

variable {t z i : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs ws : List ℕ} {es fs gs : List (List ℕ)}

theorem three (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t)
    (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)),
      f i (j/2) (k/2/2) * cnt A S (ins (ins (ins H i) j) k)) =
      pick A S H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        ∑ z ∈ ((spare u).erase x).erase y, f (mask A u x) (mask A u y) (mask A u z) := by
  have inner (i : ℕ) := two h S (ins H i) (by omega) (fun j k => f i (j/2) (k/2))
  simp only [inner]
  rw [pick_expand h S H pos (fun i v => ∑ y ∈ spare v, ∑ z ∈ (spare v).erase y,
    f i (mask A v y/2) (mask A v z/2))]
  simp only [spare_cons,mask_cons h]

theorem marked_loc (h : Avoid A) (S : Finset V) (H : Mat t) (w : ℕ → ℤ)
    {i j : Fin t} (ne : i ≠ j) (pos : 0 < t) (lt : t+2 ≤ 34) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ z ∈ range (2^(t+2)),
      loc ((↑(34:ℕ):ℤ)-t) (slack 2 14 H i j)
        (fun u => hit (H i j) (cell u i) (cell u j)) w x (y/2) (z/2/2) *
        cnt A S (ins (ins (ins H x) y) z) := by
  rw [three h S H pos]
  apply pick_nn
  intro u hu _
  rw [←spare_card hu.1, sum_loc]
  have card := spare_card hu.1
  exact mul_nonneg
    (mul_nonneg (by omega) (sub_nonneg.mpr (remaining h hu ne)))
    (mul_nonneg (by omega) (sq_nonneg _))

theorem markLocal_nn (h : Avoid A) (S : Finset V) (pos : 0 < t)
    (lt : t+2 ≤ 34) {l : List (Cap × ℕ)} (ok : admissible t (l.map Prod.fst) = true) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ u ∈ range (2^(t+2)),
      localSum 34 t 2 14 z l x (y/2) (u/2/2) *
        cnt A S (ins (ins (ins (matrix t z) x) y) u) := by
  induction l with
  | nil => simp [localSum]
  | cons a l ih =>
    obtain ⟨e,w⟩ := a
    have he := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl : admissible t (l.map Prod.fst) = true := List.all_eq_true.mpr
      fun u hu => List.all_eq_true.mp ok u (by simp [hu])
    let i : Fin t := ⟨e.i,by omega⟩
    let j : Fin t := ⟨e.j,he.2⟩
    have ne : i ≠ j := fun eq => he.1.ne (congrArg Fin.val eq)
    have row := mul_nonneg (Int.natCast_nonneg e.a) (marked_loc h S (matrix t z) (weight w) ne pos lt)
    rw [←room_eq] at row
    simp only [localSum,localCharge,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih hl)

theorem pack_three (h : Avoid A) (e : Stage S t xs ys es) (e' : Stage S (t+1) ys zs fs)
    (e'' : Stage S (t+2) zs ws gs) (hi : i < xs.length) (f : ℕ → ℕ → ℕ → ℤ) :
    Represents (F A S (t+3) ws) (triplePack t fs gs (es[i]?.getD []) f)
      (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ z ∈ range (2^(t+2)),
        -f x (y/2) (z/2/2) * cnt A S (ins (ins (ins (matrix t (get xs i)) x) y) z)) := by
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  exact pack_last ((e.first h hi hx).next h e' hy) h e'' (fun z => f x (y/2) (z/2/2))

theorem local_term (h : Avoid A) (e : Stage S t xs ys es) (e' : Stage S (t+1) ys zs fs)
    (e'' : Stage S (t+2) zs ws gs) (hi : i < xs.length) (l : List (Cap × ℕ))
    (ok : admissible t (l.map Prod.fst) = true) :
    Nonpos (F A S (t+3) ws)
      (triplePack t fs gs (es[i]?.getD []) (localSum 34 t 2 14 (get xs i) l)) := by
  refine ⟨_,?_,pack_three h e e' e'' hi (localSum 34 t 2 14 (get xs i) l)⟩
  simp only [neg_mul,sum_neg_distrib]
  have := e.small
  exact neg_nonpos.mpr (markLocal_nn h S e.pos (by omega) ok)

end Sample

/-! Paired squares for marked frequencies. Adapted from BookRamseyMore.Quartets,
Series and Extra, with the mark retained on the final prefix vertex. -/
namespace Sample

variable {t i : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

noncomputable def four (A : M) (S : Finset V) (H : Mat t) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  ∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)), ∑ l ∈ range (2^(t+3)),
    f i j k l * cnt A S (ins (ins (ins (ins H i) j) k) l)

theorem four_eq (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t)
    (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    four A S H f =
      pick A S H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        ∑ z ∈ ((spare u).erase x).erase y, ∑ a ∈ (((spare u).erase x).erase y).erase z,
          f (mask A u x) (mask A (extend x u) y)
            (mask A (extend y (extend x u)) z)
            (mask A (extend z (extend y (extend x u))) a) := by
  let g' i j (v : Fin (t+2) → V) := ∑ z ∈ spare v, ∑ a ∈ (spare v).erase z,
    f i j (mask A v z) (mask A (extend z v) a)
  let g'' i (v : Fin (t+1) → V) := ∑ y ∈ spare v, g' i (mask A v y) (extend y v)
  have h2 i j := two_full h S (ins (ins H i) j) (by omega) (f i j)
  have h3 i : (∑ j ∈ range (2^(t+1)), pick A S (ins (ins H i) j) (g' i j)) =
      pick A S (ins H i) (g'' i) := pick_expand h S _ (by omega) (g' i)
  simp only [four,h2]
  rw [show (fun i => ∑ j ∈ range (2^(t+1)), pick A S (ins (ins H i) j) (g' i j)) =
    (fun i => pick A S (ins H i) (g'' i)) from funext h3]
  rw [pick_expand h S H pos g'']
  simp only [g'',g',spare_cons]

theorem pair_nn (h : Avoid A) (S : Finset V) (H : Mat t) (w : ℕ → ℤ)
    (pos : 0 < t) (le : t+3 ≤ 34) : 0 ≤ four A S H (quartet 34 t w) := by
  rw [four_eq h S H pos]
  apply pick_nn
  intro u hu _
  have sz := spare_card hu.1
  have a := pair_square (spare u) (links A u w) (links_symm h u w)
  simp only [sz,links] at a
  simp only [quartet,mask_cons h,mask_link h]
  rw [a]
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) (sq_nonneg _)

theorem pair_nn_sum (h : Avoid A) (S : Finset V) (H : Mat t)
    (l : List (ℕ × ℕ)) (pos : 0 < t) (lt : t+3 ≤ 34) :
    0 ≤ four A S H (pairTerms 34 t l) := by
  induction l with
  | nil => simp [four,pairTerms]
  | cons a l ih =>
    obtain ⟨a,w⟩ := a
    have z := mul_nonneg (Int.natCast_nonneg a) (pair_nn h S H (weight w) pos lt)
    unfold four at *
    simp only [pairTerms,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg z ih

theorem pack_four (h : Avoid A) (e : Stage S t xs ys es) (e' : Stage S (t+1) ys zs fs)
    (e'' : Stage S (t+2) zs ws gs) (e''' : Stage S (t+3) ws vs hs)
    (hi : i < xs.length) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    Represents (F A S (t+4) vs) (fourPack t fs gs hs (es[i]?.getD []) f)
      (-four A S (matrix t (get xs i)) f) := by
  simp only [four,←sum_neg_distrib,←neg_mul]
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  apply Represents.combine
  intro z hz
  exact pack_last (((e.first h hi hx).next h e' hy).next h e'' hz) h e''' (f x y z)

end Sample

end LeapsInBounds.Proofs.B315
