/- Ported from K. Hashimoto, kissing-spherical-lean4 v1.0.0 (MIT), Zenodo 10.5281/zenodo.24816068; MIT notice in Defs.lean -/
module
public import LeapsInBounds.Proofs.KissingNumber10Upper552.BV3.ThreePointBound
@[expose] public section
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
open scoped BigOperators
open Finset
local notation "ES"=>EuclideanSpace ℝ
local notation "ip"=>inner ℝ
theorem psd2_quad_nonneg {b00 b01 b11:ℝ} (hb00:0≤ b00) (hb11:0≤ b11)
    (hb:b01^2≤ b00*b11) (m:ℝ):0≤ b00+2*m*b01+m^2*b11:=by
  rcases eq_or_lt_of_le hb11 with h0 | hpos
  · subst h0
    have hb01:b01=0:=by nlinarith [sq_nonneg b01]
    subst hb01
    linarith
  · by_contra hneg0
    have hneg:b00+2*m*b01+m^2*b11<0:=not_le.mp hneg0
    have h1:b11*(b00+2*m*b01+m^2*b11)<0:=mul_neg_of_pos_of_neg hpos hneg
    nlinarith [sq_nonneg (b01+m*b11)]
theorem threePointSym_tri_of_sorted {n d r:ℕ} (D:ℕ→ Fin r→ℝ) (g:ℕ→ Fin r→ℝ→ℝ)
    (c s:ℝ)
    (h_tri:∀ u v t:ℝ,-1≤ u→ u≤ s→-1≤ v→ v≤ s→-1≤ t→ t≤ s →
      0≤1+2*u*v*t-u^2-v^2-t^2→ u≤ v→ v≤ t →
      c+threePointSym n d r D g u v t≤0) :
    ∀ u v t:ℝ,-1≤ u→ u≤ s→-1≤ v→ v≤ s→-1≤ t→ t≤ s →
      0≤1+2*u*v*t-u^2-v^2-t^2 →
      c+threePointSym n d r D g u v t≤0:=by
  intro u v t hu1 hu2 hv1 hv2 ht1 ht2 hG
  have p1:=threePointSym_perm_12 n d r D g u v t
  have p2:=threePointSym_perm_23 n d r D g u v t
  have p3:=threePointSym_perm_13 n d r D g u v t
  have p4:threePointSym n d r D g v t u=threePointSym n d r D g u v t:=by
    rw [threePointSym_perm_12 n d r D g t v u,threePointSym_perm_13]
  have p5:threePointSym n d r D g t u v=threePointSym n d r D g u v t:=by
    rw [threePointSym_perm_12 n d r D g u t v,threePointSym_perm_23]
  rcases le_total u v with huv | hvu <;> rcases le_total v t with hvt | htv <;>
    rcases le_total u t with hut | htu
  · linarith [h_tri u v t hu1 hu2 hv1 hv2 ht1 ht2 hG huv hvt]
  · linarith [h_tri u v t hu1 hu2 hv1 hv2 ht1 ht2 hG huv hvt]
  · linarith [h_tri u t v hu1 hu2 ht1 ht2 hv1 hv2 (by linarith) hut htv]
  · linarith [h_tri t u v ht1 ht2 hu1 hu2 hv1 hv2 (by linarith) htu huv]
  · linarith [h_tri v u t hv1 hv2 hu1 hu2 ht1 ht2 (by linarith) hvu hut]
  · linarith [h_tri v t u hv1 hv2 ht1 ht2 hu1 hu2 (by linarith) hvt htu]
  · linarith [h_tri t v u ht1 ht2 hv1 hv2 hu1 hu2 (by linarith) htv hvu]
  · linarith [h_tri t v u ht1 ht2 hv1 hv2 hu1 hu2 (by linarith) htv hvu]
theorem sphericalCode_card_le_of_threePoint_b {n d r:ℕ} (hn:3≤ n) (s:ℝ)
    (a:ℕ→ℝ) (ha:∀ l,l≤2*d→0≤ a l)
    (D:ℕ→ Fin r→ℝ) (hD:∀ k,k≤ d→∀ c:Fin r,0≤ D k c)
    (g:ℕ→ Fin r→ℝ→ℝ) (b00 b01 b11:ℝ)
    (hb00:0≤ b00) (hb11:0≤ b11) (hb:b01^2≤ b00*b11)
    (h_uni:∀ u:ℝ,-1≤ u→ u≤ s →
      1+(∑ l∈range (2*d+1),a l*gegenbauer n l u)+2*b01+b11 +
        3*threePointSym n d r D g u u 1≤0)
    (h_tri:∀ u v t:ℝ,-1≤ u→ u≤ s→-1≤ v→ v≤ s→-1≤ t→ t≤ s →
      0≤1+2*u*v*t-u^2-v^2-t^2 →
      b11+threePointSym n d r D g u v t≤0)
    {M:ℕ} (x:Fin M→ ES (Fin n)) (hx:IsSphericalCode s x) :
    (M:ℝ)≤1+(∑ l∈range (2*d+1),a l)+b00 +
      ∑ c:Fin r,D 0 c*(g 0 c 1)^2:=by
  have hn2:2≤ n:=by omega
  set A_sum:ℝ:=∑ l∈range (2*d+1),a l
  set F0_sum:ℝ:=∑ c:Fin r,D 0 c*(g 0 c 1)^2
  set B:ℝ:=1+A_sum+b00+F0_sum
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have hA_nn:0≤ A_sum:=sum_nonneg fun l hl =>
      ha l (Nat.lt_succ_iff.mp (mem_range.mp hl))
    have hF0_nn:0≤ F0_sum:=sum_nonneg fun c _ =>
      mul_nonneg (hD 0 (Nat.zero_le d) c) (sq_nonneg _)
    simp only [Nat.cast_zero]
    linarith
  · have hM_real:(0:ℝ)<(M:ℝ):=Nat.cast_pos.mpr hM_pos
    set f2:ℝ→ℝ:=fun u=>∑ l∈range (2*d+1),a l*gegenbauer n l u
    set K:ℝ→ℝ→ℝ→ℝ:=threePointSym n d r D g
    have hf2_one:f2 1=A_sum:=by
      dsimp only [f2,A_sum]
      refine sum_congr rfl fun l _=>?_
      rw [gegenbauer_one hn2 l,mul_one]
    have hK_one:K 1 1 1=F0_sum:=threePointSym_diag n d r D g
    set S2:ℝ:=∑ i3:Fin M,∑ j:Fin M,f2 (ip (x j) (x i3))
    have hS2_nn:0≤ S2:=by
      have hswap:S2=∑ l∈range (2*d+1),
          a l*(∑ i3:Fin M,∑ j:Fin M,gegenbauer n l (ip (x j) (x i3))):=by
        dsimp only [S2,f2]
        trans ∑ i3:Fin M,∑ l∈range (2*d+1),
            ∑ j:Fin M,a l*gegenbauer n l (ip (x j) (x i3))
        · exact sum_congr rfl fun _ _=>sum_comm
        · rw [sum_comm]
          refine sum_congr rfl fun l _=>?_
          rw [mul_sum]
          exact sum_congr rfl fun i3 _=>(mul_sum ..).symm
      rw [hswap]
      refine sum_nonneg fun l hl=>?_
      have hld:l≤2*d:=Nat.lt_succ_iff.mp (mem_range.mp hl)
      have hsym_geg:(∑ i3:Fin M,∑ j:Fin M,gegenbauer n l (ip (x j) (x i3))) =
          ∑ i3:Fin M,∑ j:Fin M,gegenbauer n l (ip (x i3) (x j)):=by
        refine sum_congr rfl fun i3 _=>sum_congr rfl fun j _=>?_
        rw [real_inner_comm (x i3) (x j)]
      rw [hsym_geg]
      exact mul_nonneg (ha l hld) (gegenbauer_sum_nonneg hn2 l x hx.1)
    set S3:ℝ:=∑ i3:Fin M,∑ i1:Fin M,∑ i2:Fin M,
      K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))
    have hS3_nn:0≤ S3:=by
      have hcomm:S3=∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,
          K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)):=by
        calc
          S3=∑ i1:Fin M,∑ i3:Fin M,∑ i2:Fin M,
              K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)) :=
                sum_comm
          _=_:=sum_congr rfl fun _ _=>sum_comm
      rw [hcomm]
      exact threePointSym_triple_sum_nonneg hn D hD g x hx.1
    set bq:ℝ:=b00+2*((M:ℝ)-1)*b01+((M:ℝ)-1)^2*b11
    have hbq:0≤ bq:=psd2_quad_nonneg hb00 hb11 hb ((M:ℝ)-1)
    have h_anchor:∀ i3:Fin M,
        (∑ j:Fin M,f2 (ip (x j) (x i3))) +
        (∑ i1:Fin M,∑ i2:Fin M,
          K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)))+bq ≤
        B-(M:ℝ):=by
      intro i3
      have hdiag:ip (x i3) (x i3)=1:=by
        rw [real_inner_self_eq_norm_sq,hx.1 i3,one_pow]
      have hcard:((univ.erase i3:Finset (Fin M)).card:ℝ)=(M:ℝ)-1:=by
        rw [card_erase_of_mem (mem_univ i3),card_fin]
        have hM1:1≤ M:=hM_pos
        rw [Nat.cast_sub hM1,Nat.cast_one]
      have h2_split:(∑ j:Fin M,f2 (ip (x j) (x i3))) =
          A_sum+∑ j∈univ.erase i3,f2 (ip (x j) (x i3)):=by
        rw [← add_sum_erase _ _ (mem_univ i3),hdiag,hf2_one]
      have h3_split1 :
          (∑ i1:Fin M,∑ i2:Fin M,
            K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))) =
          F0_sum +
          (∑ j∈univ.erase i3,K 1 (ip (x j) (x i3)) (ip (x j) (x i3))) +
          ∑ i1∈univ.erase i3,∑ i2:Fin M,
            K (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)):=by
        rw [← add_sum_erase _ _ (mem_univ i3)]
        have hi1_eq :
            (∑ i2:Fin M,K (ip (x i3) (x i3)) (ip (x i2) (x i3)) (ip (x i3) (x i2))) =
            F0_sum+∑ j∈univ.erase i3,K 1 (ip (x j) (x i3)) (ip (x j) (x i3)):=by
          rw [← add_sum_erase _ _ (mem_univ i3),hdiag,hK_one]
          congr 1
          refine sum_congr rfl fun j _=>?_
          rw [real_inner_comm (x j) (x i3)]
        rw [hi1_eq,add_assoc]
      have h3_split2 :
          (∑ j∈univ.erase i3,∑ i2:Fin M,
            K (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2))) =
          (∑ j∈univ.erase i3,
            (K (ip (x j) (x i3)) 1 (ip (x j) (x i3)) +
             K (ip (x j) (x i3)) (ip (x j) (x i3)) 1)) +
          ∑ j∈univ.erase i3,∑ i2∈(univ.erase i3).erase j,
            K (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2)):=by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj=>?_
        rw [← add_sum_erase _ _ (mem_univ i3),
            ← add_sum_erase _ _ hj]
        have hjj:ip (x j) (x j)=1:=by
          rw [real_inner_self_eq_norm_sq,hx.1 j,one_pow]
        rw [hdiag,hjj,add_assoc]
      have h_dist_nonpos :
          (∑ j∈univ.erase i3,∑ i2∈(univ.erase i3).erase j,
            (b11+K (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2)))) ≤
            0:=by
        refine sum_nonpos fun j hj=>sum_nonpos fun i2 hi2=>?_
        have hji3:j≠i3:=ne_of_mem_erase hj
        have hi2j:i2≠j:=ne_of_mem_erase hi2
        have hi2i3:i2≠i3:=ne_of_mem_erase (mem_of_mem_erase hi2)
        exact h_tri
          (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2))
          (neg_one_le_inner_of_norm_eq_one (hx.1 j) (hx.1 i3)) (hx.2 j i3 hji3)
          (neg_one_le_inner_of_norm_eq_one (hx.1 i2) (hx.1 i3)) (hx.2 i2 i3 hi2i3)
          (neg_one_le_inner_of_norm_eq_one (hx.1 j) (hx.1 i2)) (hx.2 j i2 hi2j.symm)
          (three_point_gram_det_nonneg (x j) (x i2) (x i3) (hx.1 j) (hx.1 i2) (hx.1 i3))
      have h_b11_count :
          (∑ j∈univ.erase i3,∑ _i2∈(univ.erase i3).erase j,b11) =
            ((M:ℝ)-1)*((M:ℝ)-2)*b11:=by
        have hrow:∀ j∈(univ.erase i3:Finset (Fin M)),
            (∑ _i2∈(univ.erase i3).erase j,b11)=((M:ℝ)-2)*b11:=by
          intro j hj
          rw [sum_const,nsmul_eq_mul]
          have h1:=card_erase_add_one hj
          have h2:(((univ.erase i3).erase j).card:ℝ)+1 =
              ((univ.erase i3:Finset (Fin M)).card:ℝ):=by exact_mod_cast h1
          rw [hcard] at h2
          congr 1
          linarith
        rw [sum_congr rfl hrow,sum_const,nsmul_eq_mul,hcard]
        ring
      have h_dist_split :
          (∑ j∈univ.erase i3,∑ i2∈(univ.erase i3).erase j,
            (b11+K (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2)))) =
          (∑ j∈univ.erase i3,∑ _i2∈(univ.erase i3).erase j,b11) +
          ∑ j∈univ.erase i3,∑ i2∈(univ.erase i3).erase j,
            K (ip (x j) (x i3)) (ip (x i2) (x i3)) (ip (x j) (x i2)):=by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _=>sum_add_distrib
      have h_pair_bound :
          (∑ j∈univ.erase i3,f2 (ip (x j) (x i3))) +
          (∑ j∈univ.erase i3,K 1 (ip (x j) (x i3)) (ip (x j) (x i3))) +
          (∑ j∈univ.erase i3,
            (K (ip (x j) (x i3)) 1 (ip (x j) (x i3)) +
             K (ip (x j) (x i3)) (ip (x j) (x i3)) 1)) ≤
          ((M:ℝ)-1)*(-1-2*b01-b11):=by
        rw [← sum_add_distrib,← sum_add_distrib]
        calc
          (∑ j∈univ.erase i3,
              (f2 (ip (x j) (x i3)) +
               K 1 (ip (x j) (x i3)) (ip (x j) (x i3)) +
               (K (ip (x j) (x i3)) 1 (ip (x j) (x i3)) +
                K (ip (x j) (x i3)) (ip (x j) (x i3)) 1)))
            ≤ ∑ _j∈univ.erase i3,(-1-2*b01-b11:ℝ):=by
                refine sum_le_sum fun j hj=>?_
                have hji3:j≠i3:=ne_of_mem_erase hj
                set u:=ip (x j) (x i3)
                have hk1:K 1 u u=K u u 1:=by
                  dsimp only [K]
                  rw [threePointSym_perm_13]
                have hk2:K u 1 u=K u u 1:=by
                  dsimp only [K]
                  rw [threePointSym_perm_23]
                have hu_uni:=h_uni u
                  (neg_one_le_inner_of_norm_eq_one (hx.1 j) (hx.1 i3))
                  (hx.2 j i3 hji3)
                dsimp only [f2,K] at *
                linarith
          _=((M:ℝ)-1)*(-1-2*b01-b11):=by
                rw [sum_const,nsmul_eq_mul,hcard]
      rw [h2_split,h3_split1,h3_split2]
      rw [h_dist_split,h_b11_count] at h_dist_nonpos
      dsimp only [B,bq]
      linarith
    have h_tot:S2+S3+(M:ℝ)*bq≤(M:ℝ)*(B-(M:ℝ)):=by
      have hsum:=sum_le_sum (s:=(univ:Finset (Fin M)))
        fun i3 (_:i3∈univ)=>h_anchor i3
      rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hsum
      dsimp only [S2,S3]
      linarith
    have hMbq:0≤(M:ℝ)*bq:=mul_nonneg hM_real.le hbq
    nlinarith
theorem upperBound_of_threePoint_b {n d r K : ℕ} (hn : 3 ≤ n)
    (a : ℕ → ℝ) (ha : ∀ l, l ≤ 2 * d → 0 ≤ a l)
    (D : ℕ → Fin r → ℝ) (hD : ∀ k, k ≤ d → ∀ c : Fin r, 0 ≤ D k c)
    (g : ℕ → Fin r → ℝ → ℝ) (b00 b01 b11 : ℝ)
    (hb00 : 0 ≤ b00) (hb11 : 0 ≤ b11) (hb : b01 ^ 2 ≤ b00 * b11)
    (h_uni : ∀ u : ℝ, -1 ≤ u → u ≤ 1 / 2 →
      1 + (∑ l ∈ Finset.range (2 * d + 1), a l * gegenbauer n l u) + 2 * b01 + b11 +
        3 * threePointSym n d r D g u u 1 ≤ 0)
    (h_tri : ∀ u v t : ℝ, -1 ≤ u → u ≤ 1 / 2 → -1 ≤ v → v ≤ 1 / 2 → -1 ≤ t → t ≤ 1 / 2 →
      0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 → u ≤ v → v ≤ t →
      b11 + threePointSym n d r D g u v t ≤ 0)
    (h_strict : 1 + (∑ l ∈ Finset.range (2 * d + 1), a l) + b00 +
        (∑ c : Fin r, D 0 c * (g 0 c 1) ^ 2) < (K : ℝ) + 1) :
    LeapsInBounds.KissingNumber.UpperBound n K := by
  intro M x hx
  have hcode:IsSphericalCode (1 / 2:ℝ) x :=
    (isKissingConfiguration_iff_isSphericalCode_half x).mp hx
  have h_tri':=threePointSym_tri_of_sorted D g b11 (1 / 2:ℝ) h_tri
  have hle:=sphericalCode_card_le_of_threePoint_b hn (1 / 2:ℝ) a ha D hD g b00 b01 b11
    hb00 hb11 hb h_uni h_tri' x hcode
  have hlt:(M:ℝ)<((K+1:ℕ):ℝ):=by push_cast; linarith
  have hnat:M< K+1:=Nat.cast_lt.mp hlt
  omega
end LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
end
