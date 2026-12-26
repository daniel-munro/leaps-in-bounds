/- Ported from K. Hashimoto, kissing-spherical-lean4 v1.0.0 (MIT), Zenodo 10.5281/zenodo.24816068; MIT notice in Defs.lean -/
module
public import LeapsInBounds.Proofs.KissingNumber10Upper552.BV3.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.Real.Sqrt
set_option Elab.async false
@[expose] public section
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
open scoped BigOperators
open Finset
local notation "QG"=>homogGegenbauer
local notation "ES"=>EuclideanSpace ℝ
local notation "ip"=>inner ℝ
@[simp] theorem homogGegenbauer_zero (n:ℕ) (x N:ℝ):QG n 0 x N=1:=rfl
@[simp] theorem homogGegenbauer_one (n:ℕ) (x N:ℝ):QG n 1 x N=x:=rfl
theorem homogGegenbauer_add_two (n r:ℕ) (x N:ℝ) :
    QG n (r+2) x N =
      (((2*(r:ℝ)+(n:ℝ))*x*QG n (r+1) x N -
          ((r:ℝ)+1)*N*QG n r x N) /
        ((r:ℝ)+(n:ℝ)-1)):=rfl
theorem hG_dpos {n:ℕ} (hn:2≤ n) (r:ℕ) :
    (0:ℝ)<(r:ℝ)+(n:ℝ)-1:=by
  have hn':(2:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
  have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
  linarith
theorem hG_rec {n:ℕ} (hn:2≤ n) (r:ℕ) (x N:ℝ) :
    ((r:ℝ)+(n:ℝ)-1)*QG n (r+2) x N =
      (2*(r:ℝ)+(n:ℝ))*x*QG n (r+1) x N -
        ((r:ℝ)+1)*N*QG n r x N:=by
  rw [homogGegenbauer_add_two]
  have hne:((r:ℝ)+(n:ℝ)-1)≠0:=ne_of_gt (hG_dpos hn r)
  exact mul_div_cancel₀ _ hne
theorem homogGegenbauer_one_one {n:ℕ} (hn:2≤ n) :
    ∀ k:ℕ,QG n k 1 1=1
  | 0=>rfl
  | 1=>rfl
  | r+2=>by
      have hne:((r:ℝ)+(n:ℝ)-1)≠0:=ne_of_gt (hG_dpos hn r)
      apply mul_left_cancel₀ hne
      rw [hG_rec hn r 1 1,homogGegenbauer_one_one hn (r+1),
          homogGegenbauer_one_one hn r]
      ring
theorem gegenbauer_one {n:ℕ} (hn:2≤ n) (k:ℕ):gegenbauer n k 1=1 :=
  homogGegenbauer_one_one hn k
def HasHarmonicFeatureMap (n k:ℕ):Prop :=
  ∃ (d:ℕ) (Φ:ES (Fin n)→ Fin d→ℝ),
    ∀ x y:ES (Fin n),
      QG n k (ip x y) (‖x‖^2*‖y‖^2) =
        ∑ l:Fin d,Φ x l*Φ y l
def chebPair:ℕ→ℝ→ℝ→ℝ × ℝ
  | 0,_,_=>(1,0)
  | k+1,a,b =>
      (a*(chebPair k a b).1-b*(chebPair k a b).2,
       b*(chebPair k a b).1+a*(chebPair k a b).2)
def chebDot (k:ℕ) (a0 a1 b0 b1:ℝ):ℝ :=
  (chebPair k a0 a1).1*(chebPair k b0 b1).1+(chebPair k a0 a1).2*(chebPair k b0 b1).2
def chebCross (k:ℕ) (a0 a1 b0 b1:ℝ):ℝ :=
  (chebPair k a0 a1).2*(chebPair k b0 b1).1-(chebPair k a0 a1).1*(chebPair k b0 b1).2
theorem chebDot_succ (k:ℕ) (a0 a1 b0 b1:ℝ) :
    chebDot (k+1) a0 a1 b0 b1 =
      (a0*b0+a1*b1)*chebDot k a0 a1 b0 b1 -
        (a1*b0-a0*b1)*chebCross k a0 a1 b0 b1:=by
  simp only [chebDot,chebCross,chebPair]
  ring
theorem chebCross_succ (k:ℕ) (a0 a1 b0 b1:ℝ) :
    chebCross (k+1) a0 a1 b0 b1 =
      (a1*b0-a0*b1)*chebDot k a0 a1 b0 b1 +
        (a0*b0+a1*b1)*chebCross k a0 a1 b0 b1:=by
  simp only [chebDot,chebCross,chebPair]
  ring
theorem homogGegenbauer_two_eq_chebDot :
    ∀ k:ℕ,∀ a0 a1 b0 b1:ℝ,
      QG 2 k (a0*b0+a1*b1) ((a0^2+a1^2)*(b0^2+b1^2)) =
        chebDot k a0 a1 b0 b1
  | 0,a0,a1,b0,b1=>by simp [chebDot,chebPair]
  | 1,a0,a1,b0,b1=>by simp [chebDot,chebPair]
  | r+2,a0,a1,b0,b1=>by
      have hne:((r:ℝ)+((2:ℕ):ℝ)-1)≠0 :=
        ne_of_gt (hG_dpos (le_refl 2) r)
      apply mul_left_cancel₀ hne
      rw [hG_rec (le_refl 2) r,
          homogGegenbauer_two_eq_chebDot (r+1) a0 a1 b0 b1,
          homogGegenbauer_two_eq_chebDot r a0 a1 b0 b1,
          chebDot_succ (r+1),chebDot_succ r,chebCross_succ r]
      push_cast
      ring
theorem hasHarmonicFeatureMap_two (k:ℕ):HasHarmonicFeatureMap 2 k:=by
  refine ⟨2,fun x i=>if i=0 then (chebPair k (x 0) (x 1)).1 else (chebPair k (x 0) (x 1)).2,?_⟩
  intro x y
  have hinner:ip x y=x 0*y 0+x 1*y 1:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    simp [mul_comm]
  have hx:‖x‖^2=x 0^2+x 1^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp
  have hy:‖y‖^2=y 0^2+y 1^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp
  rw [hinner,hx,hy,homogGegenbauer_two_eq_chebDot,Fin.sum_univ_two]
  simp [chebDot]
theorem hG_shift {m:ℕ} (hm:2≤ m) :
    ∀ r:ℕ,∀ x N:ℝ,
      ((m:ℝ)-1)*(2*(r:ℝ)+(m:ℝ)+2)*QG m (r+2) x N =
        ((r:ℝ)+(m:ℝ))*((r:ℝ)+(m:ℝ)+1)*QG (m+2) (r+2) x N -
          ((r:ℝ)+1)*((r:ℝ)+2)*N*QG (m+2) r x N
  | 0,x,N=>by
      have hm2:2≤ m+2:=by omega
      have h0:=hG_rec hm 0 x N
      have h2:=hG_rec hm2 0 x N
      simp only [Nat.zero_add,Nat.cast_zero,homogGegenbauer_zero,homogGegenbauer_one] at h0 h2 ⊢
      push_cast at h0 h2 ⊢
      linear_combination (2+(m:ℝ))*h0-(m:ℝ)*h2
  | 1,x,N=>by
      have hm2:2≤ m+2:=by omega
      have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
      have h_m0:=hG_rec hm 0 x N
      have h_m1:=hG_rec hm 1 x N
      have h_M0:=hG_rec hm2 0 x N
      have h_M1:=hG_rec hm2 1 x N
      simp only [Nat.zero_add,Nat.cast_zero,Nat.cast_one,
                 homogGegenbauer_zero,homogGegenbauer_one] at h_m0 h_m1 h_M0 h_M1 ⊢
      push_cast at h_m0 h_m1 h_M0 h_M1 ⊢
      have dm:(m:ℝ)≠0:=by linarith
      apply mul_left_cancel₀ dm
      linear_combination
        ((m:ℝ)-1)*((m:ℝ)+4)*h_m1 +
          ((m:ℝ)+2)*((m:ℝ)+4)*x*h_m0 -
          (m:ℝ)*((m:ℝ)+1)*h_M1 -
          (m:ℝ)*((m:ℝ)+4)*x*h_M0
  | r+2,x,N=>by
      have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
      have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have hm2:2≤ m+2:=by omega
      have ih0:=hG_shift hm r x N
      have ih1:((m:ℝ)-1)*(2*((r:ℝ)+1)+(m:ℝ)+2)*QG m (r+3) x N =
          ((r:ℝ)+1+(m:ℝ))*((r:ℝ)+1+(m:ℝ)+1)*QG (m+2) (r+3) x N -
            ((r:ℝ)+1+1)*((r:ℝ)+1+2)*N*QG (m+2) (r+1) x N:=by
        simpa [Nat.add_assoc] using hG_shift hm (r+1) x N
      have h_mr2:((r:ℝ)+2+(m:ℝ)-1)*QG m (r+4) x N =
          (2*((r:ℝ)+2)+(m:ℝ))*x*QG m (r+3) x N -
            ((r:ℝ)+2+1)*N*QG m (r+2) x N:=by
        simpa [Nat.add_assoc] using hG_rec hm (r+2) x N
      have h_Mr0:=hG_rec hm2 r x N
      have h_Mr2:((r:ℝ)+2+((m+2:ℕ):ℝ)-1)*QG (m+2) (r+4) x N =
          (2*((r:ℝ)+2)+((m+2:ℕ):ℝ))*x*QG (m+2) (r+3) x N -
            ((r:ℝ)+2+1)*N*QG (m+2) (r+2) x N:=by
        simpa [Nat.add_assoc] using hG_rec hm2 (r+2) x N
      change ((m:ℝ)-1)*(2*((r+2:ℕ):ℝ)+(m:ℝ)+2)*QG m (r+4) x N =
        (((r+2:ℕ):ℝ)+(m:ℝ))*(((r+2:ℕ):ℝ)+(m:ℝ)+1) *
            QG (m+2) (r+4) x N -
          (((r+2:ℕ):ℝ)+1)*(((r+2:ℕ):ℝ)+2)*N*QG (m+2) (r+2) x N
      set mr:ℝ:=(m:ℝ)
      set rr:ℝ:=(r:ℝ)
      have d_pos :
          ((rr+mr+1)*(2*rr+mr+2)*(2*rr+mr+4))≠0 :=
        ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      apply mul_left_cancel₀ d_pos
      push_cast at ih0 h_Mr0 h_Mr2 ⊢
      linear_combination
        (mr-1)*(mr+2*rr+2)*(mr+2*rr+4)*(mr+2*rr+6)*h_mr2 +
          x*(mr+2*rr+2)*(mr+2*rr+4)*(mr+2*rr+6)*ih1 -
          N*(rr+3)*(mr+2*rr+4)*(mr+2*rr+6)*ih0 +
          N*(rr+2)*(rr+3)*(mr+2*rr+4)*(mr+2*rr+6)*h_Mr0 -
          (mr+rr+1)*(mr+rr+2)*(mr+2*rr+2)*(mr+2*rr+4)*h_Mr2
theorem hG_msq {M:ℕ} (hM:3≤ M) :
    ∀ r:ℕ,∀ x N:ℝ,
      (2*(r:ℝ)+(M:ℝ))*(N-x^2)*QG (M+2) r x N =
        ((M:ℝ)-1)*(N*QG M r x N-QG M (r+2) x N)
  | 0,x,N=>by
      have hM2:2≤ M:=by omega
      have h0:=hG_rec hM2 0 x N
      simp only [Nat.zero_add,Nat.cast_zero,homogGegenbauer_zero,homogGegenbauer_one] at h0 ⊢
      linear_combination h0
  | 1,x,N=>by
      have hM2:2≤ M:=by omega
      have hM':(3:ℝ)≤(M:ℝ):=Nat.ofNat_le_cast.mpr hM
      have h0:=hG_rec hM2 0 x N
      have h1:((1:ℝ)+(M:ℝ)-1)*QG M 3 x N =
          (2*(1:ℝ)+(M:ℝ))*x*QG M 2 x N-(1+1)*N*x:=by
        simpa using hG_rec hM2 1 x N
      simp only [Nat.zero_add,Nat.cast_zero,Nat.cast_one,
                 homogGegenbauer_zero,homogGegenbauer_one] at h0 ⊢
      change (2*(1:ℝ)+(M:ℝ))*(N-x^2)*x=((M:ℝ)-1)*(N*x-QG M 3 x N)
      have dM:(M:ℝ)≠0:=by linarith
      apply mul_left_cancel₀ dM
      linear_combination ((M:ℝ)-1)*h1+x*((M:ℝ)+2)*h0
  | r+2,x,N=>by
      have hM':(3:ℝ)≤(M:ℝ):=Nat.ofNat_le_cast.mpr hM
      have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have hM2:2≤ M:=by omega
      have hM2_2:2≤ M+2:=by omega
      have ih0:=hG_msq hM r x N
      have ih1:(2*((r:ℝ)+1)+(M:ℝ))*(N-x^2)*QG (M+2) (r+1) x N =
          ((M:ℝ)-1)*(N*QG M (r+1) x N-QG M (r+3) x N):=by
        simpa [Nat.add_assoc] using hG_msq hM (r+1) x N
      have h_M2_r:=hG_rec hM2_2 r x N
      have h_Mr0:=hG_rec hM2 r x N
      have h_Mr2:((r:ℝ)+2+(M:ℝ)-1)*QG M (r+4) x N =
          (2*((r:ℝ)+2)+(M:ℝ))*x*QG M (r+3) x N -
            ((r:ℝ)+2+1)*N*QG M (r+2) x N:=by
        simpa [Nat.add_assoc] using hG_rec hM2 (r+2) x N
      change (2*((r+2:ℕ):ℝ)+(M:ℝ))*(N-x^2)*QG (M+2) (r+2) x N =
        ((M:ℝ)-1)*(N*QG M (r+2) x N-QG M (r+4) x N)
      set Mr:ℝ:=(M:ℝ)
      set rr:ℝ:=(r:ℝ)
      have d_pos:((rr+Mr+1)*(2*rr+Mr)*(2*rr+Mr+2))≠0 :=
        ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      apply mul_left_cancel₀ d_pos
      push_cast at ih0 h_M2_r h_Mr0 ⊢
      linear_combination
        (Mr+2*rr)*(N-x^2)*(Mr+2*rr+2)*(Mr+2*rr+4)*h_M2_r +
          x*(Mr+2*rr)*(Mr+2*rr+2)*(Mr+2*rr+4)*ih1 -
          N*(rr+1)*(Mr+2*rr+2)*(Mr+2*rr+4)*ih0 +
          (Mr-1)*(Mr+2*rr)*(Mr+2*rr+2)*h_Mr2 -
          N*(Mr-1)*(Mr+2*rr+2)*(Mr+2*rr+4)*h_Mr0
noncomputable def cAdd (n K:ℕ):ℕ→ℝ
  | 0=>1
  | 1=>((K:ℝ)*((K:ℝ)+(n:ℝ)-2)) / ((n:ℝ)-1)
  | r+2 =>
      cAdd n K (r+1) *
        ((((n:ℝ)+(r:ℝ)-2)*((K:ℝ)-((r:ℝ)+1)) *
            ((K:ℝ)+(r:ℝ)+(n:ℝ)-1)) /
          (((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1)*(2*(r:ℝ)+(n:ℝ)+1)))
@[simp] theorem cAdd_zero (n K:ℕ):cAdd n K 0=1:=rfl
theorem cAdd_one (n K:ℕ) :
    cAdd n K 1=((K:ℝ)*((K:ℝ)+(n:ℝ)-2)) / ((n:ℝ)-1):=rfl
theorem cAdd_add_two (n K r:ℕ) :
    cAdd n K (r+2) =
      cAdd n K (r+1) *
        ((((n:ℝ)+(r:ℝ)-2)*((K:ℝ)-((r:ℝ)+1)) *
            ((K:ℝ)+(r:ℝ)+(n:ℝ)-1)) /
          (((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1)*(2*(r:ℝ)+(n:ℝ)+1))):=rfl
theorem cAdd_add_two_eq {n:ℕ} (hn:3≤ n) (K r:ℕ) :
    (((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1)*(2*(r:ℝ)+(n:ℝ)+1)) *
        cAdd n K (r+2) =
      (((n:ℝ)+(r:ℝ)-2)*((K:ℝ)-((r:ℝ)+1)) *
          ((K:ℝ)+(r:ℝ)+(n:ℝ)-1))*cAdd n K (r+1):=by
  have hn':(3:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
  have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
  have hden:(((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1)*(2*(r:ℝ)+(n:ℝ)+1))≠0 :=
    ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  rw [cAdd_add_two,← mul_assoc,mul_comm _ (cAdd n K (r+1)),mul_assoc,
      mul_div_cancel₀ _ hden]
  ring
theorem cAdd_pos {n:ℕ} (hn:3≤ n) (K:ℕ) :
    ∀ j:ℕ,j≤ K→0< cAdd n K j
  | 0,_=>zero_lt_one
  | 1,hj=>by
      rw [cAdd_one]
      have hn':(3:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
      have hK':(1:ℝ)≤(K:ℝ):=Nat.one_le_cast.mpr hj
      exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  | r+2,hj=>by
      rw [cAdd_add_two]
      have ih:=cAdd_pos hn K (r+1) (by omega)
      have hn':(3:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
      have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have hj':((r:ℝ)+2)≤(K:ℝ):=by exact_mod_cast hj
      have hnum:0<((n:ℝ)+(r:ℝ)-2)*((K:ℝ)-((r:ℝ)+1)) *
          ((K:ℝ)+(r:ℝ)+(n:ℝ)-1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hden:0<((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1) *
          (2*(r:ℝ)+(n:ℝ)+1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      exact mul_pos ih (div_pos hnum hden)
theorem cAdd_nonneg {n:ℕ} (hn:3≤ n) (K j:ℕ) (hj:j≤ K):0≤ cAdd n K j :=
  le_of_lt (cAdd_pos hn K j hj)
theorem cAdd_succ_K {n:ℕ} (hn:3≤ n) (K:ℕ) :
    ∀ j:ℕ,
      ((K:ℝ)+1-(j:ℝ))*((K:ℝ)+(n:ℝ)-2)*cAdd n (K+1) j =
        ((K:ℝ)+1)*((K:ℝ)+(j:ℝ)+(n:ℝ)-2)*cAdd n K j
  | 0=>by
      simp only [cAdd_zero,Nat.cast_zero]
      ring
  | 1=>by
      have hn':(3:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
      have d1:(n:ℝ)-1≠0:=by linarith
      apply mul_left_cancel₀ d1
      have h1:((n:ℝ)-1)*cAdd n (K+1) 1 =
          ((K+1:ℕ):ℝ)*(((K+1:ℕ):ℝ)+(n:ℝ)-2):=by
        rw [cAdd_one]; exact mul_div_cancel₀ _ d1
      have h0:((n:ℝ)-1)*cAdd n K 1=(K:ℝ)*((K:ℝ)+(n:ℝ)-2):=by
        rw [cAdd_one]; exact mul_div_cancel₀ _ d1
      push_cast at h1 ⊢
      linear_combination ((K:ℝ)*((K:ℝ)+(n:ℝ)-2))*h1 -
        (((K:ℝ)+1)*((K:ℝ)+1+(n:ℝ)-2))*h0
  | r+2=>by
      have hn':(3:ℝ)≤(n:ℝ):=Nat.ofNat_le_cast.mpr hn
      have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have ih:=cAdd_succ_K hn K (r+1)
      have h_kp1:=cAdd_add_two_eq hn (K+1) r
      have h_k0:=cAdd_add_two_eq hn K r
      set D:ℝ:=((r:ℝ)+2)*(2*(r:ℝ)+(n:ℝ)-1)*(2*(r:ℝ)+(n:ℝ)+1)
      have hD:D≠0:=ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      apply mul_left_cancel₀ hD
      push_cast at ih h_kp1 h_k0 ⊢
      dsimp only [D]
      linear_combination
        ((K:ℝ)+1-((r:ℝ)+2))*((K:ℝ)+(n:ℝ)-2)*h_kp1 +
          ((n:ℝ)+(r:ℝ)-2)*((K:ℝ)+1-((r:ℝ)+2)) *
            ((K:ℝ)+(r:ℝ)+(n:ℝ))*ih -
          ((K:ℝ)+1)*((K:ℝ)+((r:ℝ)+2)+(n:ℝ)-2)*h_k0
theorem cAdd_diag_step {m:ℕ} (hm:2≤ m) (r:ℕ) :
    (((r:ℝ)+(m:ℝ))*(2*(r:ℝ)+(m:ℝ)))*cAdd (m+1) (r+2) (r+2) =
      ((2*(r:ℝ)+(m:ℝ)+1)*((r:ℝ)+(m:ℝ)-1))*cAdd (m+1) (r+1) (r+1):=by
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
  have hn3:3≤ m+1:=by omega
  have hsucc:(((r+1:ℕ):ℝ)+1-((r+1:ℕ):ℝ))*(((r+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) *
      cAdd (m+1) (r+2) (r+1) =
    (((r+1:ℕ):ℝ)+1)*(((r+1:ℕ):ℝ)+((r+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) *
      cAdd (m+1) (r+1) (r+1):=cAdd_succ_K hn3 (r+1) (r+1)
  have hstep:=cAdd_add_two_eq hn3 (r+2) r
  push_cast at hsucc hstep ⊢
  have d0:((r:ℝ)+2)*(2*(r:ℝ)+(m:ℝ)+2)*((r:ℝ)+(m:ℝ))≠0 :=
    ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  apply mul_left_cancel₀ d0
  linear_combination
    ((r:ℝ)+(m:ℝ))^2*hstep +
      ((m:ℝ)+(r:ℝ))*((m:ℝ)+(r:ℝ)-1)*((m:ℝ)+2*(r:ℝ)+2)*hsucc
noncomputable def upCoeff (m:ℕ):ℕ→ℝ
  | 0=>1
  | r+1=>((r:ℝ)+(m:ℝ)-1) / (2*(r:ℝ)+(m:ℝ))
noncomputable def downCoeff (m:ℕ):ℕ→ℝ
  | 0=>0
  | r+1=>((r:ℝ)+1) / (2*(r:ℝ)+(m:ℝ))
theorem mul_B_QG {m:ℕ} (hm:2≤ m) :
    ∀ j:ℕ,∀ B S:ℝ,
      B*QG m j B S =
        upCoeff m j*QG m (j+1) B S +
          downCoeff m j*S*QG m (j-1) B S
  | 0,B,S=>by simp [upCoeff,downCoeff]
  | r+1,B,S=>by
      have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
      have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have hrec:=hG_rec hm r B S
      simp only [upCoeff,downCoeff,Nat.add_sub_cancel]
      have d1:(2*(r:ℝ)+(m:ℝ))≠0:=by linarith
      apply mul_left_cancel₀ d1
      have h_up:(2*(r:ℝ)+(m:ℝ))*(((r:ℝ)+(m:ℝ)-1) / (2*(r:ℝ)+(m:ℝ))) =
          (r:ℝ)+(m:ℝ)-1:=mul_div_cancel₀ _ d1
      have h_dn:(2*(r:ℝ)+(m:ℝ))*(((r:ℝ)+1) / (2*(r:ℝ)+(m:ℝ))) =
          (r:ℝ)+1:=mul_div_cancel₀ _ d1
      linear_combination -hrec-QG m (r+2) B S*h_up-S*QG m r B S*h_dn
noncomputable def addSummand (m:ℕ) (x0 y0 B Nx Ny:ℝ) (K j:ℕ):ℝ :=
  cAdd (m+1) K j *
    QG (m+1+2*j) (K-j) x0 (x0^2+Nx) *
    QG (m+1+2*j) (K-j) y0 (y0^2+Ny) *
    QG m j B (Nx*Ny)
noncomputable def radialPair (m K j:ℕ) (x0 y0 Nx Ny:ℝ):ℝ :=
  cAdd (m+1) K j *
    QG (m+1+2*j) (K-j) x0 (x0^2+Nx) *
    QG (m+1+2*j) (K-j) y0 (y0^2+Ny)
theorem add_coeff_zero {m:ℕ} (hm:2≤ m) (k:ℕ) (x0 y0 Nx Ny:ℝ) :
    ((k:ℝ)+((m+1:ℕ):ℝ)-1)*radialPair m (k+2) 0 x0 y0 Nx Ny =
      (2*(k:ℝ)+((m+1:ℕ):ℝ))*(x0*y0*radialPair m (k+1) 0 x0 y0 Nx Ny +
          downCoeff m 1*(Nx*Ny)*radialPair m (k+1) 1 x0 y0 Nx Ny) -
        ((k:ℝ)+1)*((x0^2+Nx)*(y0^2+Ny))*radialPair m k 0 x0 y0 Nx Ny:=by
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hk':(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
  have hm1_3:3≤ m+1:=by omega
  have hm1_2:2≤ m+1:=by omega
  simp only [radialPair,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,cAdd_zero,one_mul,
             Nat.add_sub_cancel,cAdd_one,downCoeff]
  have hx_rec:=hG_rec hm1_2 k x0 (x0^2+Nx)
  have hy_rec:=hG_rec hm1_2 k y0 (y0^2+Ny)
  have hx_sub:=hG_msq hm1_3 k x0 (x0^2+Nx)
  have hy_sub:=hG_msq hm1_3 k y0 (y0^2+Ny)
  rw [add_sub_cancel_left (x0^2) Nx] at hx_sub
  rw [add_sub_cancel_left (y0^2) Ny] at hy_sub
  set mr:ℝ:=(m:ℝ)
  set kr:ℝ:=(k:ℝ)
  set Ux:=QG (m+1) (k+2) x0 (x0^2+Nx)
  set Uy:=QG (m+1) (k+2) y0 (y0^2+Ny)
  set Mx:=QG (m+1) (k+1) x0 (x0^2+Nx)
  set My:=QG (m+1) (k+1) y0 (y0^2+Ny)
  set Lx:=QG (m+1) k x0 (x0^2+Nx)
  set Ly:=QG (m+1) k y0 (y0^2+Ny)
  set Sx:=QG (m+1+2*1) k x0 (x0^2+Nx)
  set Sy:=QG (m+1+2*1) k y0 (y0^2+Ny)
  have dm:mr≠0:=by linarith
  have hc1:mr*(((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) /
      (((m+1:ℕ):ℝ)-1))=(kr+1)*(kr+mr):=by
    have hd:(((m+1:ℕ):ℝ)-1)=mr:=by push_cast; ring
    rw [hd,mul_div_cancel₀ _ dm]
    push_cast; ring
  have hd1:mr*(((0:ℝ)+1) / (2*(0:ℝ)+mr))=1:=by
    have hd:(2*(0:ℝ)+mr)=mr:=by ring
    rw [hd,mul_div_cancel₀ _ dm]; ring
  push_cast at hx_rec hy_rec hx_sub hy_sub ⊢
  have d_all:(mr^2*(2*kr+mr+1))≠0 :=
    ne_of_gt (mul_pos (sq_pos_of_ne_zero dm) (by linarith))
  apply mul_left_cancel₀ d_all
  have hc1':mr*((kr+1)*(kr+1+(mr+1)-2) / (mr+1-1))=(kr+1)*(kr+mr):=by
    simpa using hc1
  have h_quot :
      mr^2*((0+1) / (2*0+mr)*(Nx*Ny) *
        ((kr+1)*(kr+1+(mr+1)-2) / (mr+1-1)*Sx*Sy)) =
      (kr+1)*(kr+mr)*(Nx*Sx)*(Ny*Sy):=by
    calc
      mr^2*((0+1) / (2*0+mr)*(Nx*Ny) *
          ((kr+1)*(kr+1+(mr+1)-2) / (mr+1-1)*Sx*Sy))
        = (mr*((0+1) / (2*0+mr))) *
            (mr*((kr+1)*(kr+1+(mr+1)-2) / (mr+1-1))) *
            (Nx*Sx)*(Ny*Sy):=by ring
      _=1*((kr+1)*(kr+mr))*(Nx*Sx)*(Ny*Sy):=by rw [hd1,hc1']
      _=_:=by ring
  have hx_prod:(2*kr+(mr+1))*(Nx*Sx)=mr*((x0^2+Nx)*Lx-Ux):=by
    linear_combination hx_sub
  have hy_prod:(2*kr+(mr+1))*(Ny*Sy)=mr*((y0^2+Ny)*Ly-Uy):=by
    linear_combination hy_sub
  have hx_m:(2*kr+(mr+1))*(x0*Mx)=(kr+mr)*Ux+(kr+1)*(x0^2+Nx)*Lx:=by
    linear_combination -hx_rec
  have hy_m:(2*kr+(mr+1))*(y0*My)=(kr+mr)*Uy+(kr+1)*(y0^2+Ny)*Ly:=by
    linear_combination -hy_rec
  calc
    mr^2*(2*kr+mr+1)*((kr+(mr+1)-1)*(Ux*Uy))
      = mr^2*(2*kr+mr+1)*(kr+mr)*Ux*Uy:=by ring
    _=mr^2*(((2*kr+(mr+1))*(x0*Mx))*((2*kr+(mr+1))*(y0*My))) +
          (kr+1)*(kr+mr)*((2*kr+(mr+1))*(Nx*Sx)) *
            ((2*kr+(mr+1))*(Ny*Sy)) -
          mr^2*(2*kr+mr+1)*((kr+1)*((x0^2+Nx)*(y0^2+Ny))*(Lx*Ly)):=by
        rw [hx_m,hy_m,hx_prod,hy_prod]
        ring
    _=mr^2*(2*kr+mr+1) *
          ((2*kr+(mr+1))*(x0*y0*(Mx*My) +
            (0+1) / (2*0+mr)*(Nx*Ny) *
              ((kr+1)*(kr+1+(mr+1)-2) / (mr+1-1)*Sx*Sy)) -
            (kr+1)*((x0^2+Nx)*(y0^2+Ny))*(Lx*Ly)):=by
        have h_mid :
            (kr+1)*(kr+mr)*((2*kr+(mr+1))*(Nx*Sx)) *
                ((2*kr+(mr+1))*(Ny*Sy)) =
              (2*kr+mr+1)*(2*kr+(mr+1)) *
                ((kr+1)*(kr+mr)*(Nx*Sx)*(Ny*Sy)):=by ring
        rw [h_mid,← h_quot]
        ring
theorem poly_interior_identity (mr rr tr Ux Vx Uy Vy c0:ℝ) :
    c0*(Ux*Uy*(mr+2*rr)*(rr+tr+3)*(mr+2*rr+tr+1) *
        (mr+2*rr+tr+2)*(mr+2*rr+2*tr+3)^2) =
      c0*((mr+2*rr)*(tr+2)*(mr+2*rr+tr+1)*(mr+2*rr+2*tr+3) *
            ((tr+mr+2*rr+2)*Ux+(tr+1)*Vx) *
            ((tr+mr+2*rr+2)*Uy+(tr+1)*Vy) +
          (rr+1)*(mr+2*rr+2*tr+3) *
            (((tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Ux-(tr+1)*(tr+2)*Vx) *
              ((tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Uy-(tr+1)*(tr+2)*Vy)) +
          (tr+1)*(tr+2)*(mr+rr-1)*(mr+2*rr+tr+1)*(mr+2*rr+tr+2) *
            (mr+2*rr+2*tr+3)*(Vx-Ux)*(Vy-Uy) -
          (mr+2*rr)*(tr+1)*(tr+2)*(mr+rr+tr) *
            (mr+2*rr+2*tr+3)^2*Vx*Vy):=by
  ring
theorem upCoeff_mul_cAdd_eq {m:ℕ} (hm:2≤ m) (r t:ℕ) :
    let k:=r+1+t
    ((t:ℝ)+2)*((m:ℝ)+2*(r:ℝ)+(t:ℝ)+1) *
        (upCoeff m r*cAdd (m+1) (k+1) r) =
      ((r:ℝ)+1)*(2*(r:ℝ)+(m:ℝ))*cAdd (m+1) (k+1) (r+1):=by
  intro k
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have ht':(0:ℝ)≤(t:ℝ):=Nat.cast_nonneg t
  have hn3:3≤ m+1:=by omega
  rcases r with _ | r0
  · simp only [upCoeff,cAdd_zero,mul_one,Nat.cast_zero,Nat.zero_add,cAdd_one,k]
    have dm:(m:ℝ)≠0:=by linarith
    apply mul_left_cancel₀ dm
    have hd:(((m+1:ℕ):ℝ)-1)=(m:ℝ):=by push_cast; ring
    have hc:(m:ℝ)*(((1+t+1:ℕ):ℝ)*(((1+t+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) /
        (((m+1:ℕ):ℝ)-1))=((t:ℝ)+2)*((m:ℝ)+(t:ℝ)+1):=by
      rw [hd,mul_div_cancel₀ _ dm]; push_cast; ring
    linear_combination -(m:ℝ)*hc
  · simp only [upCoeff]
    have hr0:(0:ℝ)≤(r0:ℝ):=Nat.cast_nonneg r0
    have hstep:=cAdd_add_two_eq hn3 (k+1) r0
    have d_up:(2*(r0:ℝ)+(m:ℝ))≠0:=by linarith
    have h_up:(2*(r0:ℝ)+(m:ℝ))*(((r0:ℝ)+(m:ℝ)-1) / (2*(r0:ℝ)+(m:ℝ))) =
        (r0:ℝ)+(m:ℝ)-1:=mul_div_cancel₀ _ d_up
    have d_extra:((2*(r0:ℝ)+(m:ℝ))*(2*(r0:ℝ)+(m:ℝ)+2))≠0 :=
      ne_of_gt (mul_pos (by linarith) (by linarith))
    apply mul_left_cancel₀ d_extra
    dsimp only [k] at hstep ⊢
    rw [show r0+1+1=r0+2 from rfl]
    rw [show r0+1+1+t+1=r0+2+t+1 from rfl] at hstep ⊢
    push_cast at hstep ⊢
    linear_combination
      ((t:ℝ)+2)*((m:ℝ)+2*((r0:ℝ)+1)+(t:ℝ)+1) *
        (2*(r0:ℝ)+(m:ℝ)+2)*cAdd (m+1) (r0+2+t+1) (r0+1)*h_up -
      (2*(r0:ℝ)+(m:ℝ)+2)*hstep
theorem downCoeff_mul_cAdd_eq {m:ℕ} (hm:2≤ m) (r t:ℕ) :
    let k:=r+1+t
    ((2*(r:ℝ)+(m:ℝ))*(2*(r:ℝ)+(m:ℝ)+2)^2) *
        (downCoeff m (r+2)*cAdd (m+1) (k+1) (r+2)) =
      ((m:ℝ)+(r:ℝ)-1)*((t:ℝ)+1)*((m:ℝ)+2*(r:ℝ)+(t:ℝ)+2) *
        cAdd (m+1) (k+1) (r+1):=by
  intro k
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
  have hn3:3≤ m+1:=by omega
  simp only [show r+2=(r+1)+1 from rfl,downCoeff]
  have hstep:=cAdd_add_two_eq hn3 (k+1) r
  have d_dn:(2*((r+1:ℕ):ℝ)+(m:ℝ))≠0:=by push_cast; linarith
  have h_dn:(2*((r+1:ℕ):ℝ)+(m:ℝ)) *
      ((((r+1:ℕ):ℝ)+1) / (2*((r+1:ℕ):ℝ)+(m:ℝ)))=((r:ℝ)+2):=by
    rw [mul_div_cancel₀ _ d_dn]; push_cast; ring
  dsimp only [k] at hstep ⊢
  push_cast at hstep h_dn ⊢
  linear_combination
    ((2*(r:ℝ)+(m:ℝ))*(2*(r:ℝ)+(m:ℝ)+2) *
      cAdd (m+1) (r+1+t+1) (r+1+1))*h_dn+hstep
set_option maxHeartbeats 800000 in
theorem add_coeff_interior_algebra
    (mr rr tr x0 y0 Nx Ny Ux Uy Mx My Lx Ly Px Py Sx Sy c0 c_kp1 c_km1 up_c dn_c:ℝ)
    (hm:2≤ mr) (hr:0≤ rr) (ht:0≤ tr)
    (hc_kp1:(tr+2)*(mr+rr+tr+1)*c_kp1 =
      (rr+tr+3)*(mr+2*rr+tr+2)*c0)
    (hc_km1:(tr+1)*(mr+rr+tr)*c0 =
      (rr+tr+2)*(mr+2*rr+tr+1)*c_km1)
    (hc_up:(tr+2)*(mr+2*rr+tr+1)*up_c =
      (rr+1)*(2*rr+mr)*c0)
    (hc_dn:(2*rr+mr)*(2*rr+mr+2)^2*dn_c =
      (mr+rr-1)*(tr+1)*(mr+2*rr+tr+2)*c0)
    (hx1:(tr+mr+2*rr+2)*Ux =
      (mr+2*rr+2*tr+3)*x0*Mx-(tr+1)*(x0^2+Nx)*Lx)
    (hy1:(tr+mr+2*rr+2)*Uy =
      (mr+2*rr+2*tr+3)*y0*My-(tr+1)*(y0^2+Ny)*Ly)
    (hx2:(mr+2*rr)*(mr+2*rr+2*tr+3)*Px =
      (tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Ux-(tr+1)*(tr+2)*(x0^2+Nx)*Lx)
    (hy2:(mr+2*rr)*(mr+2*rr+2*tr+3)*Py =
      (tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Uy-(tr+1)*(tr+2)*(y0^2+Ny)*Ly)
    (hx3:(mr+2*rr+2*tr+3)*Nx*Sx =
      (2*rr+mr+2)*((x0^2+Nx)*Lx-Ux))
    (hy3:(mr+2*rr+2*tr+3)*Ny*Sy =
      (2*rr+mr+2)*((y0^2+Ny)*Ly-Uy)) :
    (mr+rr+tr+1)*(c_kp1*Ux*Uy) =
      (2*(rr+1+tr)+(mr+1)) *
          (x0*y0*(c0*Mx*My)+up_c*Px*Py+dn_c*(Nx*Ny)*Sx*Sy) -
        (rr+tr+2)*((x0^2+Nx)*(y0^2+Ny))*(c_km1*Lx*Ly):=by
  set Vx:ℝ:=(x0^2+Nx)*Lx
  set Vy:ℝ:=(y0^2+Ny)*Ly
  set D1:ℝ:=tr+2
  set D2:ℝ:=mr+2*rr+tr+1
  set D3:ℝ:=mr+2*rr
  set D4:ℝ:=mr+2*rr+2*tr+3
  set E3:ℝ:=2*rr+mr+2
  have hD_pos:(D1*D2*D3*D4^2)≠0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (sq_pos_of_ne_zero (by linarith)))
  have hE1:(mr+rr+tr+1)≠0:=by linarith
  have hE3:E3≠0:=by dsimp only [E3]; linarith
  have hD3:D3≠0:=by dsimp only [D3]; linarith
  apply mul_left_cancel₀ hD_pos
  have h_lhs :
      (D1*D2*D3*D4^2)*((mr+rr+tr+1)*(c_kp1*Ux*Uy)) =
        c0*(Ux*Uy*(mr+2*rr)*(rr+tr+3)*(mr+2*rr+tr+1) *
          (mr+2*rr+tr+2)*(mr+2*rr+2*tr+3)^2):=by
    dsimp only [D1,D2,D3,D4]
    linear_combination Ux*Uy*(mr+2*rr+tr+1)*(mr+2*rr)*(mr+2*rr+2*tr+3)^2*hc_kp1
  have h_t1 :
      (D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(x0*y0*(c0*Mx*My))) =
        c0*((mr+2*rr)*(tr+2)*(mr+2*rr+tr+1)*(mr+2*rr+2*tr+3) *
          ((tr+mr+2*rr+2)*Ux+(tr+1)*Vx) *
          ((tr+mr+2*rr+2)*Uy+(tr+1)*Vy)):=by
    have hx1':D4*(x0*Mx)=(tr+mr+2*rr+2)*Ux+(tr+1)*Vx:=by
      dsimp only [D4,Vx]; linear_combination -hx1
    have hy1':D4*(y0*My)=(tr+mr+2*rr+2)*Uy+(tr+1)*Vy:=by
      dsimp only [D4,Vy]; linear_combination -hy1
    calc
      (D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(x0*y0*(c0*Mx*My)))
        = c0*D1*D2*D3*(2*(rr+1+tr)+(mr+1))*(D4*(x0*Mx))*(D4*(y0*My)):=by ring
      _=_:=by rw [hx1',hy1']; dsimp only [D1,D2,D3,D4]; ring
  have h_t2 :
      (D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(up_c*Px*Py)) =
        c0*((rr+1)*(mr+2*rr+2*tr+3) *
          (((tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Ux-(tr+1)*(tr+2)*Vx) *
            ((tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Uy-(tr+1)*(tr+2)*Vy))):=by
    apply mul_left_cancel₀ hD3
    have hx2':D3*D4*Px =
        (tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Ux-(tr+1)*(tr+2)*Vx:=by
      dsimp only [D3,D4,Vx]; linear_combination hx2
    have hy2':D3*D4*Py =
        (tr+mr+1+2*rr)*(tr+mr+2+2*rr)*Uy-(tr+1)*(tr+2)*Vy:=by
      dsimp only [D3,D4,Vy]; linear_combination hy2
    have hc_up':D1*D2*up_c=(rr+1)*(2*rr+mr)*c0:=hc_up
    calc
      D3*((D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(up_c*Px*Py)))
        = (2*(rr+1+tr)+(mr+1))*(D1*D2*up_c)*(D3*D4*Px)*(D3*D4*Py):=by ring
      _=_:=by rw [hc_up',hx2',hy2']; dsimp only [D3]; ring
  have h_t3 :
      (D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(dn_c*(Nx*Ny)*Sx*Sy)) =
        c0*((tr+1)*(tr+2)*(mr+rr-1)*(mr+2*rr+tr+1) *
          (mr+2*rr+tr+2)*(mr+2*rr+2*tr+3)*(Vx-Ux)*(Vy-Uy)):=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hE3)
    have hx3':D4*(Nx*Sx)=E3*(Vx-Ux):=by dsimp only [D4,E3,Vx]; linear_combination hx3
    have hy3':D4*(Ny*Sy)=E3*(Vy-Uy):=by dsimp only [D4,E3,Vy]; linear_combination hy3
    have hc_dn':(D3*E3^2)*dn_c=(mr+rr-1)*(tr+1)*(mr+2*rr+tr+2)*c0:=by
      have:D3*E3^2=(2*rr+mr)*(2*rr+mr+2)^2:=by dsimp only [D3,E3]; ring
      rw [this]; exact hc_dn
    calc
      E3^2*((D1*D2*D3*D4^2)*((2*(rr+1+tr)+(mr+1))*(dn_c*(Nx*Ny)*Sx*Sy)))
        = D1*D2*(2*(rr+1+tr)+(mr+1))*((D3*E3^2)*dn_c) *
            (D4*(Nx*Sx))*(D4*(Ny*Sy)):=by ring
      _=_:=by rw [hc_dn',hx3',hy3']; dsimp only [D1,D2,E3]; ring
  have h_t4 :
      (D1*D2*D3*D4^2)*((rr+tr+2)*((x0^2+Nx)*(y0^2+Ny))*(c_km1*Lx*Ly)) =
        c0*((mr+2*rr)*(tr+1)*(tr+2)*(mr+rr+tr) *
          (mr+2*rr+2*tr+3)^2*Vx*Vy):=by
    dsimp only [D1,D2,D3,D4,Vx,Vy]
    linear_combination -(tr+2)*(mr+2*rr)*(mr+2*rr+2*tr+3)^2 *
      (x0^2+Nx)*Lx*(y0^2+Ny)*Ly*hc_km1
  have h_poly:=poly_interior_identity mr rr tr Ux Vx Uy Vy c0
  linear_combination h_lhs-h_t1-h_t2-h_t3+h_t4+h_poly
theorem add_coeff_interior {m:ℕ} (hm:2≤ m) (r t:ℕ) (x0 y0 Nx Ny:ℝ) :
    (((r+1+t:ℕ):ℝ)+((m+1:ℕ):ℝ)-1)*radialPair m (r+1+t+2) (r+1) x0 y0 Nx Ny =
      (2*((r+1+t:ℕ):ℝ)+((m+1:ℕ):ℝ)) *
          (x0*y0*radialPair m (r+1+t+1) (r+1) x0 y0 Nx Ny +
            upCoeff m r*radialPair m (r+1+t+1) r x0 y0 Nx Ny +
            downCoeff m (r+2)*(Nx*Ny)*radialPair m (r+1+t+1) (r+2) x0 y0 Nx Ny) -
        (((r+1+t:ℕ):ℝ)+1)*((x0^2+Nx)*(y0^2+Ny)) *
          radialPair m (r+1+t) (r+1) x0 y0 Nx Ny:=by
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
  have ht':(0:ℝ)≤(t:ℝ):=Nat.cast_nonneg t
  have hn3:3≤ m+1:=by omega
  have hM3:3≤ m+1+2*(r+1):=by omega
  have hM2:2≤ m+1+2*(r+1):=by omega
  have hm_sub:2≤ m+1+2*r:=by omega
  have hs1:r+1+t+2-(r+1)=t+2:=by omega
  have hs2:r+1+t+1-(r+1)=t+1:=by omega
  have hs3:r+1+t-(r+1)=t:=by omega
  have hs4:r+1+t+1-r=t+2:=by omega
  have hs5:r+1+t+1-(r+2)=t:=by omega
  have hM_prev:m+1+2*r+2=m+1+2*(r+1):=by omega
  have hM_next:m+1+2*(r+2)=m+1+2*(r+1)+2:=by omega
  simp only [radialPair,hs1,hs2,hs3,hs4,hs5,hM_next]
  have hc_kp1_raw:=cAdd_succ_K hn3 (r+1+t+1) (r+1)
  have hc_km1_raw:=cAdd_succ_K hn3 (r+1+t) (r+1)
  have hc_up_raw:=upCoeff_mul_cAdd_eq hm r t
  have hc_dn_raw:=downCoeff_mul_cAdd_eq hm r t
  have hx1:=hG_rec hM2 t x0 (x0^2+Nx)
  have hy1:=hG_rec hM2 t y0 (y0^2+Ny)
  have hx2:=hG_shift hm_sub t x0 (x0^2+Nx)
  have hy2:=hG_shift hm_sub t y0 (y0^2+Ny)
  rw [hM_prev] at hx2 hy2
  have hx3:=hG_msq hM3 t x0 (x0^2+Nx)
  have hy3:=hG_msq hM3 t y0 (y0^2+Ny)
  rw [add_sub_cancel_left (x0^2) Nx] at hx3
  rw [add_sub_cancel_left (y0^2) Ny] at hy3
  have key:=add_coeff_interior_algebra
    (m:ℝ) (r:ℝ) (t:ℝ) x0 y0 Nx Ny
    (QG (m+1+2*(r+1)) (t+2) x0 (x0^2+Nx))
    (QG (m+1+2*(r+1)) (t+2) y0 (y0^2+Ny))
    (QG (m+1+2*(r+1)) (t+1) x0 (x0^2+Nx))
    (QG (m+1+2*(r+1)) (t+1) y0 (y0^2+Ny))
    (QG (m+1+2*(r+1)) t x0 (x0^2+Nx))
    (QG (m+1+2*(r+1)) t y0 (y0^2+Ny))
    (QG (m+1+2*r) (t+2) x0 (x0^2+Nx))
    (QG (m+1+2*r) (t+2) y0 (y0^2+Ny))
    (QG (m+1+2*(r+1)+2) t x0 (x0^2+Nx))
    (QG (m+1+2*(r+1)+2) t y0 (y0^2+Ny))
    (cAdd (m+1) (r+1+t+1) (r+1))
    (cAdd (m+1) (r+1+t+2) (r+1))
    (cAdd (m+1) (r+1+t) (r+1))
    (upCoeff m r*cAdd (m+1) (r+1+t+1) r)
    (downCoeff m (r+2)*cAdd (m+1) (r+1+t+1) (r+2))
    hm' hr' ht'
    (by push_cast at hc_kp1_raw; linear_combination hc_kp1_raw)
    (by push_cast at hc_km1_raw; linear_combination hc_km1_raw)
    hc_up_raw hc_dn_raw
    (by push_cast at hx1; linear_combination hx1)
    (by push_cast at hy1; linear_combination hy1)
    (by push_cast at hx2; linear_combination hx2)
    (by push_cast at hy2; linear_combination hy2)
    (by push_cast at hx3; linear_combination hx3)
    (by push_cast at hy3; linear_combination hy3)
  push_cast
  linear_combination key
theorem add_coeff_subtop {m:ℕ} (hm:2≤ m) (k:ℕ) (x0 y0 Nx Ny:ℝ) :
    ((k:ℝ)+((m+1:ℕ):ℝ)-1)*radialPair m (k+2) (k+1) x0 y0 Nx Ny =
      (2*(k:ℝ)+((m+1:ℕ):ℝ)) *
        (x0*y0*radialPair m (k+1) (k+1) x0 y0 Nx Ny +
          upCoeff m k*radialPair m (k+1) k x0 y0 Nx Ny):=by
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hk':(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
  have hn3:3≤ m+1:=by omega
  simp only [radialPair,show k+2-(k+1)=1 by omega,Nat.sub_self,
             show k+1-k=1 by omega,homogGegenbauer_zero,homogGegenbauer_one,mul_one]
  have h1:=cAdd_succ_K hn3 (k+1) (k+1)
  have hc_prev:upCoeff m k*cAdd (m+1) (k+1) k =
      ((k:ℝ)+1)*cAdd (m+1) (k+1) (k+1):=by
    rcases k with _ | r
    · simp only [upCoeff,cAdd_zero,cAdd_one,Nat.zero_add,Nat.cast_zero,mul_one]
      have dm:(((m+1:ℕ):ℝ)-1)≠0:=by push_cast; linarith
      apply mul_left_cancel₀ dm
      have hdiv:(((m+1:ℕ):ℝ)-1)*(((1:ℕ):ℝ)*(((1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) /
          (((m+1:ℕ):ℝ)-1))=((1:ℕ):ℝ)*(((1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) :=
        mul_div_cancel₀ _ dm
      linear_combination -hdiv
    · have hr':(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
      have hstep:=cAdd_add_two_eq hn3 (r+2) r
      simp only [upCoeff]
      rw [show r+1+1=r+2 from rfl]
      have d_up:(2*(r:ℝ)+(m:ℝ))≠0:=by linarith
      have h_up:(2*(r:ℝ)+(m:ℝ))*(((r:ℝ)+(m:ℝ)-1) / (2*(r:ℝ)+(m:ℝ))) =
          (r:ℝ)+(m:ℝ)-1:=mul_div_cancel₀ _ d_up
      have d_all:((2*(r:ℝ)+(m:ℝ))*(2*(r:ℝ)+(m:ℝ)+2))≠0 :=
        ne_of_gt (mul_pos (by linarith) (by linarith))
      apply mul_left_cancel₀ d_all
      push_cast at hstep ⊢
      linear_combination
        (2*(r:ℝ)+(m:ℝ)+2)*cAdd (m+1) (r+2) (r+1)*h_up-hstep
  have h1':(((k+1:ℕ):ℝ)+1-((k+1:ℕ):ℝ))*(((k+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) *
      cAdd (m+1) (k+2) (k+1) =
    (((k+1:ℕ):ℝ)+1)*(((k+1:ℕ):ℝ)+((k+1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) *
      cAdd (m+1) (k+1) (k+1):=h1
  push_cast at h1' ⊢
  linear_combination x0*y0*h1'-(2*(k:ℝ)+((m:ℝ)+1))*x0*y0*hc_prev
theorem add_coeff_top {m:ℕ} (hm:2≤ m) (k:ℕ) (x0 y0 Nx Ny:ℝ) :
    ((k:ℝ)+((m+1:ℕ):ℝ)-1)*radialPair m (k+2) (k+2) x0 y0 Nx Ny =
      (2*(k:ℝ)+((m+1:ℕ):ℝ)) *
        (upCoeff m (k+1)*radialPair m (k+1) (k+1) x0 y0 Nx Ny):=by
  have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
  have hk':(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
  simp only [radialPair,Nat.sub_self,homogGegenbauer_zero,mul_one,upCoeff]
  have hdiag:=cAdd_diag_step hm k
  have d_up:(2*(k:ℝ)+(m:ℝ))≠0:=by linarith
  have h_up:(2*(k:ℝ)+(m:ℝ))*(((k:ℝ)+(m:ℝ)-1) / (2*(k:ℝ)+(m:ℝ))) =
      (k:ℝ)+(m:ℝ)-1:=mul_div_cancel₀ _ d_up
  apply mul_left_cancel₀ d_up
  push_cast at hdiag ⊢
  linear_combination hdiag-(2*(k:ℝ)+(m:ℝ)+1)*cAdd (m+1) (k+1) (k+1)*h_up
theorem homogGegenbauer_addition {m:ℕ} (hm:2≤ m) :
    ∀ k:ℕ,∀ x0 y0 B Nx Ny:ℝ,
      QG (m+1) k (x0*y0+B) ((x0^2+Nx)*(y0^2+Ny)) =
        ∑ j∈range (k+1),addSummand m x0 y0 B Nx Ny k j
  | 0,x0,y0,B,Nx,Ny=>by
      simp [addSummand]
  | 1,x0,y0,B,Nx,Ny=>by
      rw [sum_range_succ,sum_range_one]
      simp only [addSummand,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,Nat.sub_self,
                 cAdd_zero,cAdd_one,homogGegenbauer_zero,homogGegenbauer_one,one_mul,mul_one]
      have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
      have dm:(((m+1:ℕ):ℝ)-1)≠0:=by push_cast; linarith
      apply mul_left_cancel₀ dm
      have hc1:(((m+1:ℕ):ℝ)-1)*(((1:ℕ):ℝ)*(((1:ℕ):ℝ)+((m+1:ℕ):ℝ)-2) /
          (((m+1:ℕ):ℝ)-1))=(((m+1:ℕ):ℝ)-1):=by
        rw [mul_div_cancel₀ _ dm]; push_cast; ring
      linear_combination -B*hc1
  | k+2,x0,y0,B,Nx,Ny=>by
      have hm':(2:ℝ)≤(m:ℝ):=Nat.ofNat_le_cast.mpr hm
      have hk':(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
      have hm1_2:2≤ m+1:=by omega
      set P:ℕ→ℝ:=fun j=>QG m j B (Nx*Ny)
      set R:ℕ→ℕ→ℝ:=fun K j=>radialPair m K j x0 y0 Nx Ny
      have ih1:=homogGegenbauer_addition hm (k+1) x0 y0 B Nx Ny
      have ih0:=homogGegenbauer_addition hm k x0 y0 B Nx Ny
      have hden:((k:ℝ)+((m+1:ℕ):ℝ)-1)≠0 :=
        ne_of_gt (hG_dpos hm1_2 k)
      apply mul_left_cancel₀ hden
      rw [hG_rec hm1_2 k (x0*y0+B) ((x0^2+Nx)*(y0^2+Ny)),
          ih1,ih0]
      have h_expand_1 :
          (x0*y0+B)*(∑ j∈range (k+2),addSummand m x0 y0 B Nx Ny (k+1) j) =
            (∑ j∈range (k+2),x0*y0*R (k+1) j*P j) +
              (∑ j∈range (k+2),upCoeff m j*R (k+1) j*P (j+1)) +
              (∑ j∈range (k+2),downCoeff m j*(Nx*Ny)*R (k+1) j*P (j-1)):=by
        rw [add_mul,mul_sum,mul_sum,add_assoc]
        congr 1
        · refine sum_congr rfl fun j _=>?_
          simp only [addSummand,R,P,radialPair]; ring
        · rw [← sum_add_distrib]
          refine sum_congr rfl fun j _=>?_
          have hb:=mul_B_QG hm j B (Nx*Ny)
          simp only [addSummand,R,P,radialPair]
          calc
            B*(cAdd (m+1) (k+1) j *
                  QG (m+1+2*j) (k+1-j) x0 (x0^2+Nx) *
                  QG (m+1+2*j) (k+1-j) y0 (y0^2+Ny) *
                  QG m j B (Nx*Ny))
              = (cAdd (m+1) (k+1) j *
                  QG (m+1+2*j) (k+1-j) x0 (x0^2+Nx) *
                  QG (m+1+2*j) (k+1-j) y0 (y0^2+Ny)) *
                (B*QG m j B (Nx*Ny)):=by ring
            _=_:=by rw [hb]; ring
      have h_down_shift :
          (∑ j∈range (k+2),downCoeff m j*(Nx*Ny)*R (k+1) j*P (j-1)) =
            ∑ j∈range (k+1),downCoeff m (j+1)*(Nx*Ny)*R (k+1) (j+1)*P j:=by
        rw [sum_range_succ']
        simp [downCoeff]
      rw [show k+1+1=k+2 from rfl,show k+2+1=k+3 from rfl,
          mul_assoc (2*(k:ℝ)+((m+1:ℕ):ℝ)),h_expand_1,h_down_shift]
      have split_lhs :
          (∑ j∈range (k+3),addSummand m x0 y0 B Nx Ny (k+2) j) =
            R (k+2) 0*P 0 +
              (∑ r∈range k,R (k+2) (r+1)*P (r+1)) +
              R (k+2) (k+1)*P (k+1) +
              R (k+2) (k+2)*P (k+2):=by
        rw [show k+3=(k+2)+1 from rfl,sum_range_succ,
            show k+2=(k+1)+1 from rfl,sum_range_succ,
            sum_range_succ']
        simp only [addSummand,R,P,radialPair]
        ring
      have split_xy :
          (∑ j∈range (k+2),x0*y0*R (k+1) j*P j) =
            x0*y0*R (k+1) 0*P 0 +
              (∑ r∈range k,x0*y0*R (k+1) (r+1)*P (r+1)) +
              x0*y0*R (k+1) (k+1)*P (k+1):=by
        rw [show k+2=(k+1)+1 from rfl,sum_range_succ,sum_range_succ']
        ring
      have split_up :
          (∑ j∈range (k+2),upCoeff m j*R (k+1) j*P (j+1)) =
            (∑ r∈range k,upCoeff m r*R (k+1) r*P (r+1)) +
              upCoeff m k*R (k+1) k*P (k+1) +
              upCoeff m (k+1)*R (k+1) (k+1)*P (k+2):=by
        rw [show k+2=(k+1)+1 from rfl,sum_range_succ,sum_range_succ]
      have split_dn :
          (∑ j∈range (k+1),downCoeff m (j+1)*(Nx*Ny)*R (k+1) (j+1)*P j) =
            downCoeff m 1*(Nx*Ny)*R (k+1) 1*P 0 +
              (∑ r∈range k,downCoeff m (r+2)*(Nx*Ny)*R (k+1) (r+2)*P (r+1)):=by
        rw [sum_range_succ']
        ring
      have split_k0 :
          (∑ j∈range (k+1),addSummand m x0 y0 B Nx Ny k j) =
            R k 0*P 0+(∑ r∈range k,R k (r+1)*P (r+1)):=by
        rw [sum_range_succ']
        simp only [addSummand,R,P,radialPair]
        ring
      rw [split_lhs,split_xy,split_up,split_dn,split_k0]
      have h_int :
          ((k:ℝ)+((m+1:ℕ):ℝ)-1)*(∑ r∈range k,R (k+2) (r+1)*P (r+1)) =
            (2*(k:ℝ)+((m+1:ℕ):ℝ)) *
                ((∑ r∈range k,x0*y0*R (k+1) (r+1)*P (r+1)) +
                  (∑ r∈range k,upCoeff m r*R (k+1) r*P (r+1)) +
                  (∑ r∈range k,downCoeff m (r+2)*(Nx*Ny)*R (k+1) (r+2)*P (r+1))) -
              ((k:ℝ)+1)*((x0^2+Nx)*(y0^2+Ny)) *
                (∑ r∈range k,R k (r+1)*P (r+1)):=by
        rw [mul_sum,← sum_add_distrib,← sum_add_distrib,
            mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun r hr=>?_
        have hrk:r< k:=mem_range.mp hr
        obtain ⟨t,rfl⟩:∃ t,k=r+1+t:=⟨k-(r+1),by omega⟩
        have hint:=add_coeff_interior hm r t x0 y0 Nx Ny
        dsimp only [R] at *
        linear_combination P (r+1)*hint
      have h0:=add_coeff_zero hm k x0 y0 Nx Ny
      have hsub:=add_coeff_subtop hm k x0 y0 Nx Ny
      have htop:=add_coeff_top hm k x0 y0 Nx Ny
      dsimp only [R] at h_int ⊢
      linear_combination -(P 0*h0+h_int+P (k+1)*hsub+P (k+2)*htop)
noncomputable def initVec {m:ℕ} (x:ES (Fin (m+1))) :
    ES (Fin m) :=
  WithLp.toLp 2 (fun i:Fin m=>x i.castSucc)
theorem inner_split_last {m:ℕ} (x y:ES (Fin (m+1))) :
    ip x y=x (Fin.last m)*y (Fin.last m)+ip (initVec x) (initVec y):=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,dotProduct,Fin.sum_univ_castSucc]
  simp only [initVec,WithLp.ofLp_toLp,star_trivial]
  ring
theorem norm_sq_split_last {m:ℕ} (x:ES (Fin (m+1))) :
    ‖x‖^2=x (Fin.last m)^2+‖initVec x‖^2:=by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
  simp only [initVec,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  ring
theorem hasHarmonicFeatureMap_succ {m:ℕ} (hm:2≤ m)
    (ih:∀ j:ℕ,HasHarmonicFeatureMap m j) (k:ℕ) :
    HasHarmonicFeatureMap (m+1) k:=by
  choose d Φ hΦ using ih
  let idxType:=Σ j:Fin (k+1),Fin (d j.1)
  let equiv:=Fintype.equivFin idxType
  let ψ:ES (Fin (m+1))→ idxType→ℝ:=fun x p =>
    Real.sqrt (cAdd (m+1) k p.1.1) *
      QG (m+1+2*p.1.1) (k-p.1.1) (x (Fin.last m)) (‖x‖^2) *
      Φ p.1.1 (initVec x) p.2
  refine ⟨Fintype.card idxType,fun x idx=>ψ x (equiv.symm idx),?_⟩
  intro x y
  have h_equiv:(∑ idx:Fin (Fintype.card idxType),ψ x (equiv.symm idx)*ψ y (equiv.symm idx)) =
      ∑ p:idxType,ψ x p*ψ y p :=
    Equiv.sum_comp equiv.symm (fun p=>ψ x p*ψ y p)
  rw [h_equiv,Fintype.sum_sigma]
  rw [inner_split_last x y,norm_sq_split_last x,norm_sq_split_last y,
      homogGegenbauer_addition hm k (x (Fin.last m)) (y (Fin.last m))
        (ip (initVec x) (initVec y)) (‖initVec x‖^2) (‖initVec y‖^2),
      ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j_fin _=>?_
  set j:ℕ:=j_fin.1
  have hj:j≤ k:=Nat.lt_succ_iff.mp j_fin.2
  have hn3:3≤ m+1:=by omega
  have hc_nonneg:0≤ cAdd (m+1) k j:=cAdd_nonneg hn3 k j hj
  rw [addSummand,← norm_sq_split_last x,← norm_sq_split_last y,hΦ j (initVec x) (initVec y),mul_sum]
  refine sum_congr rfl fun l _=>?_
  dsimp only [ψ]
  have hsq:Real.sqrt (cAdd (m+1) k j)*Real.sqrt (cAdd (m+1) k j)=cAdd (m+1) k j :=
    Real.mul_self_sqrt hc_nonneg
  calc
    cAdd (m+1) k j *
          QG (m+1+2*j) (k-j) (x (Fin.last m)) (‖x‖^2) *
          QG (m+1+2*j) (k-j) (y (Fin.last m)) (‖y‖^2) *
          (Φ j (initVec x) l*Φ j (initVec y) l)
      = (Real.sqrt (cAdd (m+1) k j)*Real.sqrt (cAdd (m+1) k j)) *
          QG (m+1+2*j) (k-j) (x (Fin.last m)) (‖x‖^2) *
          QG (m+1+2*j) (k-j) (y (Fin.last m)) (‖y‖^2) *
          (Φ j (initVec x) l*Φ j (initVec y) l):=by rw [hsq]
    _=_:=by ring
theorem hasHarmonicFeatureMap_of_two_le {n:ℕ} (hn:2≤ n) :
    ∀ k:ℕ,HasHarmonicFeatureMap n k:=by
  induction n,hn using Nat.le_induction with
  | base=>exact hasHarmonicFeatureMap_two
  | succ m hm ih=>exact hasHarmonicFeatureMap_succ hm ih
theorem gegenbauer_weighted_sum_nonneg {n m:ℕ} (hn:2≤ n) (k:ℕ)
    (x:Fin m→ ES (Fin n)) (hx:∀ i,‖x i‖=1) (w:Fin m→ℝ) :
    0≤∑ i:Fin m,∑ j:Fin m,w i*w j*gegenbauer n k (ip (x i) (x j)):=by
  rcases hasHarmonicFeatureMap_of_two_le hn k with ⟨d,Φ,hΦ⟩
  have hterm:∀ i j:Fin m,
      w i*w j*gegenbauer n k (ip (x i) (x j)) =
        ∑ l:Fin d,(w i*Φ (x i) l)*(w j*Φ (x j) l):=by
    intro i j
    have hnorm:‖x i‖^2*‖x j‖^2=1:=by rw [hx i,hx j]; ring
    rw [gegenbauer,← hnorm,hΦ (x i) (x j),mul_sum]
    exact sum_congr rfl fun l _=>by ring
  simp_rw [hterm]
  calc
    0≤∑ l:Fin d,(∑ i:Fin m,w i*Φ (x i) l)^2 :=
      sum_nonneg fun l _=>sq_nonneg _
    _=∑ l:Fin d,∑ i:Fin m,∑ j:Fin m,(w i*Φ (x i) l)*(w j*Φ (x j) l):=by
      refine sum_congr rfl fun l _=>?_
      rw [sq,sum_mul]
      exact sum_congr rfl fun i _=>mul_sum ..
    _=∑ i:Fin m,∑ l:Fin d,∑ j:Fin m,(w i*Φ (x i) l)*(w j*Φ (x j) l) :=
      sum_comm
    _=∑ i:Fin m,∑ j:Fin m,∑ l:Fin d,(w i*Φ (x i) l)*(w j*Φ (x j) l) :=
      sum_congr rfl fun _ _=>sum_comm
theorem gegenbauer_sum_nonneg {n m:ℕ} (hn:2≤ n) (k:ℕ)
    (x:Fin m→ ES (Fin n)) (hx:∀ i,‖x i‖=1) :
    0≤∑ i:Fin m,∑ j:Fin m,gegenbauer n k (ip (x i) (x j)):=by
  simpa using gegenbauer_weighted_sum_nonneg hn k x hx (fun _=>1)
end LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
end
