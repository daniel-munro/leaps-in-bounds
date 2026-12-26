/- Ported from K. Hashimoto, kissing-spherical-lean4 v1.0.0 (MIT), Zenodo 10.5281/zenodo.24816068; MIT notice in Defs.lean -/
module
public import LeapsInBounds.Proofs.KissingNumber10Upper552.BV3.HarmonicPsd
@[expose] public section
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
open scoped BigOperators
open Finset
local notation "QG"=>homogGegenbauer
local notation "ES"=>EuclideanSpace ℝ
local notation "ip"=>inner ℝ
theorem homogGegenbauer_zero_zero_of_pos (n:ℕ) :
    ∀ {k:ℕ},1≤ k→ QG n k 0 0=0
  | 0,hk=>absurd hk (by omega)
  | 1,_=>rfl
  | r+2,_=>by
      rw [homogGegenbauer_add_two]
      ring
theorem homogGegenbauer_self_sq {n:ℕ} (hn:2≤ n) :
    ∀ (k:ℕ) (c:ℝ),QG n k c (c^2)=c^k
  | 0,_=>by simp
  | 1,_=>by simp
  | r+2,c=>by
      have hne:((r:ℝ)+(n:ℝ)-1)≠0:=ne_of_gt (hG_dpos hn r)
      apply mul_left_cancel₀ hne
      rw [hG_rec hn r c (c^2),
          homogGegenbauer_self_sq hn (r+1) c,
          homogGegenbauer_self_sq hn r c]
      ring
noncomputable def eLast (m:ℕ):ES (Fin (m+1)) :=
  WithLp.toLp 2 (fun i=>if i=Fin.last m then (1:ℝ) else 0)
theorem inner_eLast {m:ℕ} (x:ES (Fin (m+1))) :
    ip x (eLast m)=x (Fin.last m):=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_castSucc]
  simp [eLast,WithLp.ofLp_toLp,star_trivial,Fin.castSucc_ne_last]
theorem norm_eLast (m:ℕ):‖eLast m‖=1:=by
  have hsq:‖eLast m‖^2=1:=by
    rw [← real_inner_self_eq_norm_sq,inner_eLast]
    simp [eLast]
  have hnn:0≤‖eLast m‖:=norm_nonneg _
  nlinarith
noncomputable def householderLast {m:ℕ}
    (e x:ES (Fin (m+1))):ES (Fin (m+1)) :=
  let w:=e-eLast m
  if ‖w‖=0 then x else x-((2*ip x w) / (‖w‖^2)) • w
theorem householderLast_inner {m:ℕ}
    (e x y:ES (Fin (m+1))) :
    ip (householderLast e x) (householderLast e y)=ip x y:=by
  unfold householderLast
  dsimp only
  split_ifs with hw0
  · rfl
  · set w:ES (Fin (m+1)):=e-eLast m
    have hwnz:‖w‖^2≠0:=pow_ne_zero 2 hw0
    have hww:ip w w=‖w‖^2:=real_inner_self_eq_norm_sq w
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
               RCLike.conj_to_real,hww]
    rw [real_inner_comm w y]
    field_simp [hwnz]
    ring
theorem householderLast_norm_sq {m:ℕ}
    (e x:ES (Fin (m+1))) :
    ‖householderLast e x‖^2=‖x‖^2:=by
  rw [← real_inner_self_eq_norm_sq,householderLast_inner,real_inner_self_eq_norm_sq]
theorem householderLast_self {m:ℕ} {e:ES (Fin (m+1))}
    (he:‖e‖=1):householderLast e e=eLast m:=by
  unfold householderLast
  dsimp only
  split_ifs with hw0
  · exact sub_eq_zero.mp (norm_eq_zero.mp hw0)
  · set w:ES (Fin (m+1)):=e-eLast m
    have hwnz:‖w‖^2≠0:=pow_ne_zero 2 hw0
    have hw_sq:‖w‖^2=2-2*ip e (eLast m):=by
      dsimp only [w]
      rw [norm_sub_sq_real,he,norm_eLast]
      ring
    have hew:2*ip e w=‖w‖^2:=by
      dsimp only [w]
      rw [inner_sub_right,real_inner_self_eq_norm_sq,he,hw_sq]
      ring
    rw [hew,div_self hwnz,one_smul]
    dsimp only [w]
    abel
noncomputable def orthoProj {m:ℕ} (e x:ES (Fin (m+1))) :
    ES (Fin m) :=
  initVec (householderLast e x)
theorem orthoProj_inner {m:ℕ} {e:ES (Fin (m+1))} (he:‖e‖=1)
    (x y:ES (Fin (m+1))) :
    ip (orthoProj e x) (orthoProj e y) =
      ip x y-ip x e*ip y e:=by
  have hx_last:(householderLast e x) (Fin.last m)=ip x e:=by
    rw [← inner_eLast,← householderLast_self he,householderLast_inner]
  have hy_last:(householderLast e y) (Fin.last m)=ip y e:=by
    rw [← inner_eLast,← householderLast_self he,householderLast_inner]
  have hsplit:=inner_split_last (householderLast e x) (householderLast e y)
  rw [householderLast_inner,hx_last,hy_last] at hsplit
  dsimp only [orthoProj]
  linarith
theorem orthoProj_norm_sq {m:ℕ} {e:ES (Fin (m+1))} (he:‖e‖=1)
    (x:ES (Fin (m+1))) :
    ‖orthoProj e x‖^2=‖x‖^2-(ip x e)^2:=by
  have hx_last:(householderLast e x) (Fin.last m)=ip x e:=by
    rw [← inner_eLast,← householderLast_self he,householderLast_inner]
  have hsplit:=norm_sq_split_last (householderLast e x)
  rw [householderLast_norm_sq,hx_last] at hsplit
  dsimp only [orthoProj]
  linarith
@[simp] theorem threePointZonal_zero_deg (n:ℕ) (u v t:ℝ) :
    threePointZonal n 0 u v t=1:=rfl
theorem threePointZonal_one_left_of_pos (n:ℕ) {k:ℕ} (hk:1≤ k) (v:ℝ) :
    threePointZonal n k 1 v v=0:=by
  unfold threePointZonal
  have h1:v-1*v=0:=by ring
  have h2:(1-1^2)*(1-v^2)=0:=by ring
  rw [h1,h2]
  exact homogGegenbauer_zero_zero_of_pos (n-1) hk
theorem threePointZonal_pair_sum_nonneg {n M:ℕ} (hn:3≤ n) (k:ℕ)
    (x:Fin M→ ES (Fin n)) (hx:∀ i,‖x i‖=1)
    (z:ES (Fin n)) (hz:‖z‖=1) (g:ℝ→ℝ) :
    0≤∑ i1:Fin M,∑ i2:Fin M,
      g (ip (x i1) z)*g (ip (x i2) z) *
        threePointZonal n k (ip (x i1) z) (ip (x i2) z) (ip (x i1) (x i2)):=by
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
  have hm:2≤ m:=by omega
  rcases hasHarmonicFeatureMap_of_two_le hm k with ⟨d_f,Φ,hΦ⟩
  have hterm:∀ i1 i2:Fin M,
      g (ip (x i1) z)*g (ip (x i2) z) *
        threePointZonal (m+1) k (ip (x i1) z) (ip (x i2) z) (ip (x i1) (x i2)) =
      ∑ l:Fin d_f,
        (g (ip (x i1) z)*Φ (orthoProj z (x i1)) l) *
          (g (ip (x i2) z)*Φ (orthoProj z (x i2)) l):=by
    intro i1 i2
    unfold threePointZonal
    simp only [Nat.add_sub_cancel]
    have h_in:=orthoProj_inner hz (x i1) (x i2)
    have h_n1:=orthoProj_norm_sq hz (x i1)
    have h_n2:=orthoProj_norm_sq hz (x i2)
    rw [hx i1,one_pow] at h_n1
    rw [hx i2,one_pow] at h_n2
    rw [← h_in,← h_n1,← h_n2,hΦ (orthoProj z (x i1)) (orthoProj z (x i2)),mul_sum]
    exact sum_congr rfl fun l _=>by ring
  simp_rw [hterm]
  have hswap :
      (∑ i1:Fin M,∑ i2:Fin M,∑ l:Fin d_f,
        (g (ip (x i1) z)*Φ (orthoProj z (x i1)) l) *
          (g (ip (x i2) z)*Φ (orthoProj z (x i2)) l)) =
      ∑ l:Fin d_f,
        (∑ i1:Fin M,g (ip (x i1) z)*Φ (orthoProj z (x i1)) l) *
          (∑ i2:Fin M,g (ip (x i2) z)*Φ (orthoProj z (x i2)) l):=by
    trans ∑ i1:Fin M,∑ l:Fin d_f,∑ i2:Fin M,
        (g (ip (x i1) z)*Φ (orthoProj z (x i1)) l) *
          (g (ip (x i2) z)*Φ (orthoProj z (x i2)) l)
    · exact sum_congr rfl fun _ _=>sum_comm
    · rw [sum_comm]
      refine sum_congr rfl fun l _=>?_
      rw [sum_mul]
      exact sum_congr rfl fun i1 _=>(mul_sum ..).symm
  rw [hswap]
  exact sum_nonneg fun l _=>mul_self_nonneg _
theorem threePointSym_perm_12 (n d r:ℕ) (D:ℕ→ Fin r→ℝ) (g:ℕ→ Fin r→ℝ→ℝ)
    (u v t:ℝ):threePointSym n d r D g v u t=threePointSym n d r D g u v t:=by
  unfold threePointSym
  ring
theorem threePointSym_perm_23 (n d r:ℕ) (D:ℕ→ Fin r→ℝ) (g:ℕ→ Fin r→ℝ→ℝ)
    (u v t:ℝ):threePointSym n d r D g u t v=threePointSym n d r D g u v t:=by
  unfold threePointSym
  ring
theorem threePointSym_perm_13 (n d r:ℕ) (D:ℕ→ Fin r→ℝ) (g:ℕ→ Fin r→ℝ→ℝ)
    (u v t:ℝ):threePointSym n d r D g t v u=threePointSym n d r D g u v t:=by
  unfold threePointSym
  ring
theorem threePointSym_diag (n d r:ℕ) (D:ℕ→ Fin r→ℝ) (g:ℕ→ Fin r→ℝ→ℝ) :
    threePointSym n d r D g 1 1 1=∑ c:Fin r,D 0 c*(g 0 c 1)^2:=by
  have hraw:threePointRaw n d r D g 1 1 1=∑ c:Fin r,D 0 c*(g 0 c 1)^2:=by
    unfold threePointRaw
    rw [sum_range_succ']
    have hrest:∑ k∈range d,∑ c:Fin r,
        D (k+1) c*g (k+1) c 1*g (k+1) c 1*threePointZonal n (k+1) 1 1 1=0:=by
      refine sum_eq_zero fun k _=>sum_eq_zero fun c _=>?_
      rw [threePointZonal_one_left_of_pos n (by omega:1≤ k+1) 1]
      ring
    rw [hrest,zero_add]
    refine sum_congr rfl fun c _=>?_
    rw [threePointZonal_zero_deg]
    ring
  unfold threePointSym
  rw [hraw]
  ring
theorem triple_sum_perm_nonneg {M:ℕ} (H:Fin M→ Fin M→ Fin M→ℝ)
    (hH:0≤∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3) :
    0≤∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,
      (H i1 i2 i3+H i2 i1 i3+H i1 i3 i2+H i3 i1 i2+H i2 i3 i1+H i3 i2 i1) / 6:=by
  have s213:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i2 i1 i3) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    rw [sum_comm]
  have s132:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i3 i2) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    exact sum_congr rfl fun _ _=>sum_comm
  have s312:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i3 i1 i2) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    calc
      (∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i3 i1 i2)
        = ∑ i1:Fin M,∑ i3:Fin M,∑ i2:Fin M,H i3 i1 i2 :=
            sum_congr rfl fun _ _=>sum_comm
      _=∑ i3:Fin M,∑ i1:Fin M,∑ i2:Fin M,H i3 i1 i2:=sum_comm
  have s231:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i2 i3 i1) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    calc
      (∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i2 i3 i1)
        = ∑ i2:Fin M,∑ i1:Fin M,∑ i3:Fin M,H i2 i3 i1:=sum_comm
      _=∑ i2:Fin M,∑ i3:Fin M,∑ i1:Fin M,H i2 i3 i1 :=
            sum_congr rfl fun _ _=>sum_comm
  have s321:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i3 i2 i1) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    calc
      (∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i3 i2 i1)
        = ∑ i1:Fin M,∑ i3:Fin M,∑ i2:Fin M,H i3 i2 i1 :=
            sum_congr rfl fun _ _=>sum_comm
      _=∑ i3:Fin M,∑ i1:Fin M,∑ i2:Fin M,H i3 i2 i1:=sum_comm
      _=∑ i3:Fin M,∑ i2:Fin M,∑ i1:Fin M,H i3 i2 i1 :=
            sum_congr rfl fun _ _=>sum_comm
  have hsum :
      (∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,
        (H i1 i2 i3+H i2 i1 i3+H i1 i3 i2+H i3 i1 i2+H i2 i3 i1+H i3 i2 i1) / 6) =
      ∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    simp only [div_eq_mul_inv,← sum_mul]
    simp only [sum_add_distrib,s213,s132,s312,s231,s321]
    ring
  linarith
theorem threePointSym_triple_sum_nonneg {n d r M:ℕ} (hn:3≤ n)
    (D:ℕ→ Fin r→ℝ) (hD:∀ k,k≤ d→∀ c:Fin r,0≤ D k c)
    (g:ℕ→ Fin r→ℝ→ℝ)
    (x:Fin M→ ES (Fin n)) (hx:∀ i,‖x i‖=1) :
    0≤∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,
      threePointSym n d r D g
        (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)):=by
  set H:Fin M→ Fin M→ Fin M→ℝ:=fun i1 i2 i3 =>
    threePointRaw n d r D g
      (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))
  have hH_nonneg:0≤∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3:=by
    have hswap:(∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3) =
        ∑ i3:Fin M,∑ k∈range (d+1),∑ c:Fin r,
          D k c*(∑ i1:Fin M,∑ i2:Fin M,
            g k c (ip (x i1) (x i3))*g k c (ip (x i2) (x i3)) *
              threePointZonal n k
                (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))):=by
      calc
        (∑ i1:Fin M,∑ i2:Fin M,∑ i3:Fin M,H i1 i2 i3)
          = ∑ i1:Fin M,∑ i3:Fin M,∑ i2:Fin M,H i1 i2 i3 :=
              sum_congr rfl fun _ _=>sum_comm
        _=∑ i3:Fin M,∑ i1:Fin M,∑ i2:Fin M,H i1 i2 i3:=sum_comm
        _=_:=by
              refine sum_congr rfl fun i3 _=>?_
              dsimp only [H,threePointRaw]
              trans ∑ i1:Fin M,∑ k∈range (d+1),∑ i2:Fin M,∑ c:Fin r,
                  D k c*g k c (ip (x i1) (x i3))*g k c (ip (x i2) (x i3)) *
                    threePointZonal n k
                      (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))
              · exact sum_congr rfl fun _ _=>sum_comm
              · rw [sum_comm]
                refine sum_congr rfl fun k _=>?_
                trans ∑ i1:Fin M,∑ c:Fin r,∑ i2:Fin M,
                    D k c*g k c (ip (x i1) (x i3))*g k c (ip (x i2) (x i3)) *
                      threePointZonal n k
                        (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2))
                · exact sum_congr rfl fun _ _=>sum_comm
                · rw [sum_comm]
                  refine sum_congr rfl fun c _=>?_
                  rw [mul_sum]
                  refine sum_congr rfl fun i1 _=>?_
                  rw [mul_sum]
                  exact sum_congr rfl fun i2 _=>by ring
    rw [hswap]
    refine sum_nonneg fun i3 _=>sum_nonneg fun k hk =>
      sum_nonneg fun c _=>?_
    have hkd:k≤ d:=Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact mul_nonneg (hD k hkd c) (threePointZonal_pair_sum_nonneg hn k x hx (x i3) (hx i3) (g k c))
  have hsym_eq:∀ i1 i2 i3:Fin M,
      threePointSym n d r D g
        (ip (x i1) (x i3)) (ip (x i2) (x i3)) (ip (x i1) (x i2)) =
      (H i1 i2 i3+H i2 i1 i3+H i1 i3 i2+H i3 i1 i2+H i2 i3 i1+H i3 i2 i1) / 6:=by
    intro i1 i2 i3
    dsimp only [H,threePointSym]
    have c12:ip (x i2) (x i1)=ip (x i1) (x i2):=real_inner_comm (x i1) (x i2)
    have c13:ip (x i3) (x i1)=ip (x i1) (x i3):=real_inner_comm (x i1) (x i3)
    have c23:ip (x i3) (x i2)=ip (x i2) (x i3):=real_inner_comm (x i2) (x i3)
    rw [c12,c13,c23]
    ring
  simp_rw [hsym_eq]
  exact triple_sum_perm_nonneg H hH_nonneg
end LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
end
