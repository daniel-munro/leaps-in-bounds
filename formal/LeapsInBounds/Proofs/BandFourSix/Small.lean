module
public import LeapsInBounds.Proofs.BandFourSix.Core
public import LeapsInBounds.Proofs.BandThreeSeven.Split
public import LeapsInBounds.Proofs.BandTwoEndBounds

/-! A common way to certify the auxiliary rectangle counts. The first
three ranks fix the initial reversal, then each block is an explicit
consecutive segment of the same frontier, checked in the kernel. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven LeapsInBounds.Proofs.BoundaryBand.TwoEnds
set_option maxHeartbeats 500000

def rest (m n : ℕ) := schedule (rules m n) 3 (m*n-3)
def program (m n : ℕ) := (rest m n).map (·.map packRule)
def starts (m n d : ℕ) := frontier ((program m n).take d) 3 4224 262144
def one (m n d x : ℕ) := core ((program m n).drop d) (3+d) x (262144*64^d)
def batch (m n d : ℕ) (xs : List ℕ) := (xs.map (one m n d)).sum

private theorem initial (a m n : ℕ) (ss q : List (List Rule))
    (h : a = m*n*countInsertions ss [0])
    (e : ss = []::[]::q) (size : q.length+3 ≤ 64) :
    a = m*n*(2*countGaps (q.map (·.map packRule)) 3 4224 262144) := by
  have hu := countGaps_cardinality q [0,2,1] (by change 3 + q.length ≤ 64; omega) (by simp)
  rw [length_insertions] at hu
  rw [h,e,first_two]
  exact congrArg (fun x => m*n*(2*x)) hu.symm

private theorem cutList (u : List (List Rule)) (d : ℕ) (e : (u.take d).length=d) :
    countGaps u 3 4224 262144 =
      ((frontier (u.take d) 3 4224 262144).map
      fun x => core (u.drop d) (3+d) x (262144*64^d)).sum := by
  have h := countGaps_split (u.take d) (u.drop d) 3 4224 262144
  rw [List.take_append_drop,e] at h
  simp only [core_eq,sparse_eq,quick_eq,maskedCount_eq]
  exact h

theorem close (m n d v : ℕ) (parts : List (List ℕ × ℕ))
    (he : schedule (rules (m+1) (n+1)) 1 ((m+1)*(n+1)-1)=[]::[]::rest (m+1) (n+1))
    (hw : (rest (m+1) (n+1)).length + 3 ≤ 64)
    (hd : ((program (m+1) (n+1)).take d).length = d)
    (hcat : starts (m+1) (n+1) d = parts.flatMap Prod.fst)
    (hc : BlockCounts (batch (m+1) (n+1) d) parts)
    (hs : 2*(parts.map Prod.snd).sum=v) : H n m = v := by
  have hr := initial (count (n+1) (m+1)) (m+1) (n+1) _ _
    ((MapFoldingTranspose.count_transpose (n+1) (m+1)).trans
      (count_by_insertion (m+1) (n+1) (Nat.mul_pos (by omega) (by omega)))) he hw
  have h := cutList (program (m+1) (n+1)) d hd
  change countGaps (program (m+1) (n+1)) 3 4224 262144 =
    ((starts (m+1) (n+1) d).map (one (m+1) (n+1) d)).sum at h
  rw [hcat,sum_blocks (one (m+1) (n+1) d) parts hc] at h
  apply H_exact_of_count
  rw [Nat.mul_comm (n+1) (m+1)]
  exact hr.trans (congrArg ((m+1)*(n+1)*·) ((congrArg (2*·) h).trans hs))
end LeapsInBounds.Proofs.BandFourSix.Small
