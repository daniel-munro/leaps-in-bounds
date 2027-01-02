import LeapsInBounds.Proofs.JointDelete

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000

variable {V : Type} [DecidableEq V] {c : V → V → Fin 3} {S : Finset V} {k b : ℕ}
variable {x y z : V}

/- The 5n - 10α edge bound in the range used below.
   See the function f₁ in Backelin, arXiv:1410.1843, §2.
   For α ≤ 8 parity and the order suffice in the cubic case. -/
def Strong (c : V → V → Fin 3) (S : Finset V) (k : ℕ) :=
  10 * (#S:ℤ) ≤ vol c S + 20*k ∧
  (∀ x ∈ S, degree c S x ≤ 1 → 10 * (#S:ℤ) + 2 ≤ vol c S + 20*k)

theorem first (sy : ∀ x y, c x y = c y x) (hx : x ∈ S) :
    degree c S x ≤ removed c S x := by
  rw [← Nat.mul_one (degree c S x)]
  apply from_remove
  intro y hy
  exact card_pos.mpr ⟨x,reverse_mem sy hx hy⟩

theorem large {d : ℕ} (e : 4 ≤ d) : 5*d ≤ d*d + 5 := by
  nlinarith

theorem step5 (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k+2])
    (small : k+1 ≤ 8)
    (child : ∀ x ∈ S, Strong c (nbhd c S 2 x) k) : Strong c S (k+1) := by
  have next : ∀ x ∈ S, 10 * (#S:ℤ) + 2 * removed c S x ≤
      vol c S + 20 * ((k:ℤ)+1) + 10 * degree c S x - 10 := by
    intro x hx
    have v := (child x hx).1
    have e := del sy ok hx
    have t := size c hx
    omega
  have tiny : ∀ x ∈ S, degree c S x ≤ 1 →
      10 * (#S:ℤ) + 2 ≤ vol c S + 20 * (↑(k+1 : ℕ) : ℤ) := by
    intro x hx dx
    have t := next x hx
    have e := first sy hx
    omega
  refine ⟨?_,tiny⟩
  by_contra! bad
  have ge : ∀ x ∈ S, 2 ≤ degree c S x := by
    intro x hx
    have t := tiny x hx
    omega
  have less : ∀ x ∈ S, removed c S x + 5 < 5 * degree c S x := by
    intro x hx
    have p := next x hx
    omega
  have at2 : ∀ x ∈ S, degree c S x = 2 → ∀ y ∈ joint c S x, degree c S y = 2 := by
    intro x hx dx y hy
    have l := less x hx
    exact rigid (d := 2) (fun z hz => ge z (mem_filter.mp hz).1) (by omega) hy
  have three : ∀ x ∈ S, 3 ≤ degree c S x := by
    intro x hx
    have z := ge x hx
    by_contra! h
    have e : degree c S x = 2 := by omega
    obtain ⟨u,a,b⟩ := low_step sy ok hx e at2
    have k' := (child x hx).2 u a b
    have v := del sy ok hx
    have t := size c hx
    have rr : degree c S x * 2 ≤ removed c S x :=
      from_remove (fun y hy => ge y (mem_filter.mp hy).1)
    omega
  have at3 : ∀ x ∈ S, degree c S x = 3 → ∀ y ∈ joint c S x, degree c S y = 3 := by
    intro x hx dx y hy
    have l := less x hx
    exact rigid (d := 3) (fun z hz => three z (mem_filter.mp hz).1) (by omega) hy
  have regular : ∀ x ∈ S, degree c S x = 3 := by
    intro x hx
    by_contra ne
    let H := S.filter (fun y => degree c S y ≠ 3)
    obtain ⟨y,hy,m⟩ := exists_min_image H (degree c S) ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
    obtain ⟨ys,q⟩ := mem_filter.mp hy
    have l : 4 ≤ degree c S y := by have := three y ys;omega
    have r : degree c S y * degree c S y ≤ removed c S y := by
      apply from_remove
      intro z hz
      have zs := (mem_filter.mp hz).1
      refine m z (mem_filter.mpr ⟨zs,?_⟩)
      exact fun e => q (at3 z zs e y (reverse_mem sy ys hz))
    have a := large l
    have b := less y ys
    omega
  have e : vol c S = (#S:ℤ)*3 := by
    have u : ∀ x ∈ S, (degree c S x:ℤ) = 3 := by
      intro x hx
      rw [regular x hx]
      rfl
    rw [vol,sum_congr rfl u,sum_const,nsmul_eq_mul]
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hS
  have dx := regular x hx
  have t := next x hx
  have rr : degree c S x * 3 ≤ removed c S x :=
    from_remove (fun y hy => three y (mem_filter.mp hy).1)
  have u := limitTwo (k+1) V c sy S ok x hx
  obtain ⟨i,hi⟩ := parity sy S
  omega

theorem five (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k+1]) (small : k ≤ 8) :
    Strong c S k := by
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply ok 2 {x} (singleton_subset_iff.mpr hx) (card_singleton x)
      simp
    simp [h,Strong,vol]
  | succ k ih =>
    apply step5 sy ok small
    exact fun x hx => ih (lower sy ok hx) (by omega)

theorem five_need {k : ℕ} (small : k ≤ 8) (n : ℕ) :
    Need 2 (k+1) n (↑(10*n-20*k : ℕ)) := by
  intro V _ c sy S sn ok
  have h := (five sy ok small).1
  have v : 0 ≤ vol c S := sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

end LeapsInBounds.Proofs.JointDegree
