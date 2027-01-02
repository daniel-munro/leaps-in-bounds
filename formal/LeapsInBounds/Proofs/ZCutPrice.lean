import LeapsInBounds.Proofs.ZCutTen
import LeapsInBounds.Proofs.ZCutHigh

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}

def fee : ℕ → ℕ → ℤ
  | 9, n => 11176 + 297*n
  | 10, n => 9112 + 51*f10 n
  | 11, n => 3363 + 762*n
  | 12, n => 1857 + 824*n
  | 13, n => 2089 + f13 n
  | 14, n => 172 + 60*f14 n
  | 15, n => 980 + 710*n
  | 16, n => 945 + 665*n
  | 17, n => 904 + 626*n
  | _, _ => 0

theorem corner_price (d e : ℕ) (h : 9 ≤ d) (h' : d≤17) (t : 9≤e) (t' : e≤17) :
    21840 ≤ fee d (e-1) + fee e (d-1) := by
  interval_cases d <;> interval_cases e <;> decide

theorem price_bound (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (d : ℕ) (b : B.card=d) (h : 9 ≤ d) (h' : d≤17) :
    ∑ j ∈ B, fee d (marked (flipBoard M) A j).card ≤ 136821 := by
  interval_cases d
  · have e := prior cl a (by omega)
    rw [b] at e
    change mass M A B ≤ 122 at e
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega
  · have e := ten_cost cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum]
    omega
  · have e := prior cl a (by omega)
    rw [b] at e
    change mass M A B ≤ 131 at e
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega
  · have e := base139 cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega
  · have e := thirteen_cost cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b]
    omega
  · have e := fourteen_cost cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum]
    omega
  · have e := prior cl a (by omega)
    rw [b] at e
    change mass M A B ≤ 172 at e
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega
  · have e := last16 cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega
  · have e := last17 cl a b
    simp only [fee,sum_add_distrib,sum_const,nsmul_eq_mul,b,← mul_sum,← as_sum,mass_flip]
    omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
