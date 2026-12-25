/-
Ported from K. Hashimoto, kissing-spherical-lean4 v1.0.0 (MIT), Zenodo 10.5281/zenodo.24816068
(modified: trusted KissingNumber definitions, Lean 4.36 port, 2x2 b block, trimmed).

MIT License

Copyright (c) 2026 Katsutoshi Hashimoto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module
public import LeapsInBounds.Statements.KissingNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
open scoped BigOperators
local notation "ES"=>EuclideanSpace ℝ
local notation "ip"=>inner ℝ
def IsSphericalCode {n m:ℕ} (s:ℝ) (x:Fin m→ ES (Fin n)):Prop :=
  (∀ i,‖x i‖=1)∧∀ i j,i≠j→ ip (x i) (x j)≤ s
theorem neg_one_le_inner_of_norm_eq_one {n:ℕ} {u v:ES (Fin n)}
    (hu:‖u‖=1) (hv:‖v‖=1):-1≤ ip u v:=by
  have hcs:|ip u v|≤‖u‖*‖v‖:=abs_real_inner_le_norm u v
  rw [hu,hv,mul_one] at hcs
  exact (abs_le.mp hcs).1
theorem one_le_dist_iff_inner_le_half {n:ℕ} {u v:ES (Fin n)}
    (hu:‖u‖=1) (hv:‖v‖=1) :
    1≤ dist u v↔ip u v≤(1 / 2:ℝ):=by
  rw [dist_eq_norm]
  have hnonneg:(0:ℝ)≤‖u-v‖:=norm_nonneg _
  have hsq:(1:ℝ)≤‖u-v‖↔(1:ℝ)^2≤‖u-v‖^2:=by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hsq,norm_sub_sq_real,hu,hv]
  constructor <;> intro h <;> linarith
theorem isKissingConfiguration_iff_isSphericalCode_half {n m:ℕ}
    (x:Fin m→ ES (Fin n)) :
    LeapsInBounds.KissingNumber.IsKissingConfiguration x↔IsSphericalCode (1 / 2:ℝ) x:=by
  unfold LeapsInBounds.KissingNumber.IsKissingConfiguration
  constructor
  · rintro ⟨hunit,hdist⟩
    refine ⟨hunit,fun i j hij=>?_⟩
    exact (one_le_dist_iff_inner_le_half (hunit i) (hunit j)).mp (hdist i j hij)
  · rintro ⟨hunit,hinner⟩
    refine ⟨hunit,fun i j hij=>?_⟩
    exact (one_le_dist_iff_inner_le_half (hunit i) (hunit j)).mpr (hinner i j hij)
theorem three_point_gram_det_nonneg {n:ℕ} (x y z:ES (Fin n))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) :
    0≤1+2*ip x z*ip y z*ip x y
          - (ip x z)^2-(ip y z)^2-(ip x y)^2:=by
  set u:ℝ:=ip x z
  set v:ℝ:=ip y z
  set t:ℝ:=ip x y
  set xp:ES (Fin n):=x-u • z
  set yp:ES (Fin n):=y-v • z
  have hxp_sq:‖xp‖^2=1-u^2:=by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        inner_smul_right,hx,hz]
    ring
  have hyp_sq:‖yp‖^2=1-v^2:=by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        inner_smul_right,hy,hz]
    ring
  have hxpyp:ip xp yp=t-u*v:=by
    simp only [xp,yp,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
               RCLike.conj_to_real]
    have hzz:ip z z=1:=by
      rw [real_inner_self_eq_norm_sq,hz,one_pow]
    have hzy:ip z y=v:=by rw [real_inner_comm]
    rw [hzz,hzy]
    ring
  have hcs:(ip xp yp)^2≤‖xp‖^2*‖yp‖^2:=by
    have h1:|ip xp yp|≤‖xp‖*‖yp‖:=abs_real_inner_le_norm xp yp
    have h2:|ip xp yp|^2≤(‖xp‖*‖yp‖)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs,mul_pow] at h2
  rw [hxpyp,hxp_sq,hyp_sq] at hcs
  linarith
noncomputable def homogGegenbauer (n : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, x, _ => x
  | r + 2, x, N =>
      (((2 * (r : ℝ) + (n : ℝ)) * x * homogGegenbauer n (r + 1) x N -
          ((r : ℝ) + 1) * N * homogGegenbauer n r x N) /
        ((r : ℝ) + (n : ℝ) - 1))
noncomputable def gegenbauer (n k : ℕ) (t : ℝ) : ℝ := homogGegenbauer n k t 1
noncomputable def threePointZonal (n k : ℕ) (u v t : ℝ) : ℝ :=
  homogGegenbauer (n - 1) k (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2))
noncomputable def threePointRaw (n d r : ℕ) (D : ℕ → Fin r → ℝ) (g : ℕ → Fin r → ℝ → ℝ)
    (u v t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ c : Fin r, D k c * g k c u * g k c v * threePointZonal n k u v t
noncomputable def threePointSym (n d r : ℕ) (D : ℕ → Fin r → ℝ) (g : ℕ → Fin r → ℝ → ℝ)
    (u v t : ℝ) : ℝ :=
  (threePointRaw n d r D g u v t + threePointRaw n d r D g v u t +
   threePointRaw n d r D g u t v + threePointRaw n d r D g t u v +
   threePointRaw n d r D g v t u + threePointRaw n d r D g t v u) / 6
end LeapsInBounds.Proofs.KissingNumber10Upper552.BV3
end
