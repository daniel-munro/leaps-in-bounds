module

import LeapsInBounds.Proofs.B315.Checks
public import LeapsInBounds.Proofs.B315.Prices
public import LeapsInBounds.Proofs.B315.Charts

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Flags
set_option maxHeartbeats 2500000

/-! A single linear function bounds the marked expressions for every
degree. Add it over all marks then drop the marked label. -/
namespace Sample
variable {A : M} {S : Finset V} {r : Rates} {w : ℕ}

def relabelOK (g h p : ℕ) :=
  loop (fun i => decide (digit p i < 6) &&
    loop (fun j => decide (digit p i = digit p j → i = j) &&
      decide (atBit 6 g (digit p i) (digit p j) = atBit 6 h i j)) 6) 6

theorem matched {g h p : ℕ} (q : relabelOK g h p = true) : Match (matrix 6 g) (matrix 6 h) p := by
  have a (i : Fin 6) := (Bool.and_eq_true _ _).mp (loop_get q i.isLt)
  have b (i j : Fin 6) := (Bool.and_eq_true _ _).mp (loop_get (a i).2 j.isLt)
  exact ⟨fun i => of_decide_eq_true (a i).1,
    fun i j e => Fin.ext (of_decide_eq_true (b i j).1 e),
    fun i j => of_decide_eq_true (b i j).2⟩

def renameOK (codes : List ℕ) :=
  loop (fun i => let c := get codes i
    decide (index c < 65535) && relabelOK (get R6 i) (get U6 (index c)) (permCode c)) 418

theorem forgetRoot {codes : List ℕ} (ok : renameOK codes = true) (i : ℕ) (hi : i < 418) :
    F A univ 6 R6 (i+1) = F A univ 6 U6 (index (get codes i)+1) := by
  have q := matched ((Bool.and_eq_true _ _).mp (loop_get ok hi)).2
  simp only [F,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,cnt_all]
  exact q.count_eq

noncomputable def pool (A : M) (S : Finset V) (w : ℕ) :=
  ∑ i ∈ range 418, entry w i * F A S 6 R6 (i+1)
def poolPack (w : ℕ) := combine (fun i => put (i+1) (entry w i)) 418
def refund (codes : List ℕ) (w : ℕ) :=
  combine (fun i => put (index (get codes i)+1) (-entry w i)) 418

theorem pool_ok (A : M) (S : Finset V) (w : ℕ) :
    Represents (F A S 6 R6) (poolPack w) (pool A S w) :=
  Represents.combine fun i hi => Represents.put _ (by omega) (by simp [F])

theorem five_pool (g : Range A) (w : ℕ) :
    pool A (mark A 9) w + pool A (mark A 10) w + pool A (mark A 11) w +
      pool A (mark A 12) w + pool A (mark A 13) w = pool A univ w := by
  unfold pool
  simp only [←sum_add_distrib,←mul_add,five_F g]

theorem refund_ok {codes : List ℕ} (ok : renameOK codes = true) (w : ℕ) :
    Represents (F A univ 6 U6) (refund codes w) (-pool A univ w) := by
  simp only [pool,←sum_neg_distrib,←neg_mul]
  apply Represents.combine
  intro i hi
  rw [forgetRoot ok i hi]
  apply Represents.put _ _ (by simp [F])
  have q : index (get codes i) < 65535 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (loop_get ok hi)).1
  omega

def costs (base blue red face : Packet) := plus base (plus (plus blue red) face)

theorem dominate {base blue red face : Packet} (a : Nonpos (F A S 6 R6) base)
    (b : Bounded (F A S 6 R6) blue (-bill2 A S r 0))
    (c : Bounded (F A S 6 R6) red (-bill2 A S r 1))
    (d : Bounded (F A S 6 R6) face (-bill3 A S r))
    (ok : approved (plus (costs base blue red face) (poolPack w)) = true) :
    bill A S r ≤ pool A S w := by
  obtain ⟨x,hx,ax⟩ := a
  obtain ⟨y,hy,ay⟩ := (b.add c).add d
  have q := ((ax.plus ay).plus (pool_ok A S w)).read (Fnn _ _ _ _) ok
  unfold bill
  omega

theorem within_mark (g : Range A) (d : ℤ) : Within A (mark A d) ⟨9,13,d,d⟩ := by
  refine ⟨fun v => ⟨g.low v,g.high v⟩,?_⟩
  intro i hi
  have e := (mem_filter.mp hi).2
  exact ⟨e.ge,e.le⟩

end Sample

end LeapsInBounds.Proofs.B315
