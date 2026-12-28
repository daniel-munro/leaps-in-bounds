module
public import LeapsInBounds.Proofs.EvenDetPairs
import Mathlib.Tactic.LinearCombination

/-!
# The third moment in the minimal case

If all triangle products are positive the two blocks have rank one.
Taking a diagonal entry in the square of the other Gram matrix then
writes 2n-2 as a sum of two integer squares. Otherwise at least one
negative triangle is incident with each vertex of one parity class.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 1800000
variable {n : ℕ} {M : Mat n} {s t : Finset (Fin n)}

def Good (M : Mat n) (s : Finset (Fin n)) :=
  ∃ u : Fin n → ℤ, ∀ j ∈ s, ∀ k ∈ s, R M j k = 2*u j*u k
def lost (M : Mat n) (s : Finset (Fin n)) (i j k : Fin n) :=
  (if j ∈ club s i ∧ k ∈ club s i then (8:ℤ) else 0) - R M i j * R M j k * R M k i
def loss (M : Mat n) (s : Finset (Fin n)) (i : Fin n) := ∑ j, ∑ k, lost M s i j k

theorem small_entry {x : ℤ} (hx : x^2 = 4) : x = 2 ∨ x = -2 := by
  have h : (x-2)*(x+2) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with e|e <;> omega

theorem Flat.inside (f : Flat M s) {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    R M i j = 2 ∨ R M i j = -2 := by
  apply small_entry
  simpa [ideal,club,hi,hj] using f i j

theorem Flat.outside (f : Flat M s) {i j : Fin n} (h : j ∉ club s i) :
    R M i j = 0 := by
  have a := f i j
  simp [ideal,h] at a
  exact a

theorem in_club {i j k : Fin n} (hj : j ∈ club s i) (hk : k ∈ club s i) :
    k ∈ club s j := by
  by_cases h : i ∈ s
  · simp [club,h] at hj hk
    simp [club,hj,hk]
  · simp [club,h] at hj hk
    simp [club,hj,hk]

theorem lost_nn (f : Flat M s) (i j k : Fin n) : 0 ≤ lost M s i j k := by
  unfold lost
  by_cases a : j ∈ club s i
  · by_cases b : k ∈ club s i
    · have c := in_club a b
      have h (x y : Fin n) (e : y ∈ club s x) : R M x y = 2 ∨ R M x y = -2 :=
        small_entry (by simpa [ideal,e] using f x y)
      rw [ite_eq_left ⟨a,b⟩,flip M k i]
      rcases h i j a with u|u <;> rcases h j k c with v|v <;> rcases h i k b with w|w <;>
        rw [u,v,w] <;> decide
    · rw [flip M k i,f.outside b]
      simp [b]
  · rw [f.outside a]
    simp [a]

theorem loss_nn (f : Flat M s) (i : Fin n) : 0 ≤ loss M s i :=
  sum_nonneg fun j _ => sum_nonneg fun k _ => lost_nn f i j k

theorem bad_axis (h : Split M s) (f : Flat M s) (g : ¬Good M s)
    {i : Fin n} (hi : i ∈ s) : 32 ≤ loss M s i := by
  have fail : ¬ ∀ j ∈ s, ∀ k ∈ s, R M j k = 2*(R M i j / 2)*(R M i k / 2) :=
    fun a => g ⟨fun j => R M i j / 2,a⟩
  push Not at fail
  obtain ⟨j,hj,k,hk,ne⟩ := fail
  have jk : j ≠ k := by
    intro e; subst k; apply ne
    have d : R M j j = 2 := by simp [R,diagonal h.sign]
    rw [d]
    rcases f.inside hi hj with a|a <;> rw [a] <;> decide
  have hjk : lost M s i j k = 16 := by
    simp only [lost,club,ite_eq_left hi, ite_eq_left (And.intro hj hk),flip M k i]
    rcases f.inside hi hj with a|a <;> rcases f.inside hj hk with b|b <;>
      rcases f.inside hi hk with c|c <;> simp [a,b,c] at ne ⊢
  have hkj : lost M s i k j = 16 := by
    rw [← hjk]
    unfold lost
    simp only [club,ite_eq_left hi,hj,hk,and_self,ite_true]
    rw [flip M k j,flip M j i,flip M k i]
    ring
  have l (x y : Fin n) : lost M s i x y ≤ ∑ z, lost M s i x z :=
    single_le_sum (f:=lost M s i x) (fun z _ => lost_nn f i x z) (mem_univ y)
  have e : ∑ x ∈ ({j,k} : Finset (Fin n)), ∑ y, lost M s i x y ≤ loss M s i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sum_nonneg fun y _ => lost_nn f i x y)
  rw [sum_pair jk] at e
  linarith [l j k,l k j]

theorem deficit (h : Split M s) (f : Flat M s) (g : ¬ Good M s) :
    third M + 16*(n:ℤ) ≤ 2*(n:ℤ)^3 := by
  have l : (32:ℤ)*s.card ≤ ∑ i, loss M s i := by
    calc
      _ = ∑ _i ∈ s, (32:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ s, loss M s i := sum_le_sum fun _ hi => bad_axis h f g hi
      _ ≤ ∑ i, loss M s i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => loss_nn f i
  have per (i : Fin n) :
      (∑ j, ∑ k, if j ∈ club s i ∧ k ∈ club s i then (8:ℤ) else 0) = 2*(n:ℤ)^2 := by
    have row (j : Fin n) :
        (∑ k, if j ∈ club s i ∧ k ∈ club s i then (8:ℤ) else 0) =
        if j ∈ club s i then 8*((club s i).card:ℤ) else 0 := by
      by_cases hj : j ∈ club s i
      · simp only [hj,true_and, ite_true, ← sum_filter,filter_mem_eq_inter,univ_inter,
          sum_const,nsmul_eq_mul]
        ring
      · simp [hj]
    simp_rw [row]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have e : (2:ℤ)*(club s i).card = n := by exact_mod_cast h.room i
    rw [← e]
    ring
  have e : (2:ℤ)*s.card = n := by exact_mod_cast h.half
  simp only [loss,lost,sum_sub_distrib,per,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at l
  unfold third
  linarith

def vector (s : Finset (Fin n)) (u : Fin n → ℤ) (j : Fin n) : ℤ :=
  if j ∈ s then u j else 0

theorem combine (f : Flat M s) (g : Good M s) (g' : Good M sᶜ) :
    ∃ a b : Fin n → ℤ, ∀ j k, R M j k = 2*a j*a k + 2*b j*b k := by
  obtain ⟨u,hu⟩ := g
  obtain ⟨v,hv⟩ := g'
  refine ⟨vector s u,vector sᶜ v,?_⟩
  intro j k
  by_cases hj : j ∈ s <;> by_cases hk : k ∈ s
  · simp [vector,hj,hk,hu j hj k hk]
  · have a : k ∉ club s j := by simp [club,hj,hk]
    simp [vector,hj,hk,f.outside a]
  · have a : k ∉ club s j := by simp [club,hj,hk]
    simp [vector,hj,hk,f.outside a]
  · have a := hv j (mem_compl.mpr hj) k (mem_compl.mpr hk)
    simp [vector,hj,hk,a]

theorem sum_two (ht : Split Mᵀ t) (ft : Flat Mᵀ t)
    (a b : Fin n → ℤ) (repr : ∀ j k, R M j k = 2*a j*a k + 2*b j*b k)
    (i : Fin n) : ∃ u v : ℤ, u^2+v^2 = 2*(n:ℤ)-2 := by
  let w : Fin n → ℤ := Mᵀ i
  refine ⟨∑ j, w j*a j, ∑ j, w j*b j, ?_⟩
  have lhs : ∑ j, corr Mᵀ i j ^ 2 = (n:ℤ)^2-4+2*n := by
    rw [norm_row ht.sign]
    unfold Flat at ft
    simp_rw [ft]
    rw [ht.baseline]
  have exp := exchange Mᵀ i
  rw [transpose_transpose, lhs] at exp
  have term (j k : Fin n) : Mᵀ i j * Mᵀ i k * corr M j k =
      2*(w j*a j)*(w k*a k) + 2*(w j*b j)*(w k*b k) +
      if j = k then (n:ℤ)-2 else 0 := by
    have e := repr j k
    unfold R at e
    rw [sub_eq_iff_eq_add.mp e]
    dsimp only [w]
    by_cases h : j=k
    · subst k
      simp only [ite_true]
      have sq := sqsign ht.sign i j
      linear_combination ((n:ℤ)-2)*sq
    · simp only [ite_eq_right h]
      ring
  simp_rw [term] at exp
  simp only [sum_add_distrib,← Finset.mul_sum, ←Finset.sum_mul, sum_ite_eq,mem_univ,
    ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at exp
  linarith

theorem discrete (h : Split M s) (ht : Split Mᵀ t) (hn : 1 ≤ n)
    (ns : ∀ u v : ℤ, u^2+v^2 ≠ 2*(n:ℤ)-2) :
    (second M = 2*(n:ℤ)^2 ∧ third M + 16*n ≤ 2*(n:ℤ)^3) ∨
    2*(n:ℤ)^2+16 ≤ second M := by
  rcases h.dichotomy with ⟨f,e⟩|e
  · left
    refine ⟨e,?_⟩
    by_cases g : Good M s
    · by_cases g' : Good M sᶜ
      · obtain ⟨a,b,hb⟩ := combine f g g'
        rcases ht.dichotomy with ⟨ft,_⟩|et
        · obtain ⟨u,v,r⟩ := sum_two ht ft a b hb ⟨0,hn⟩
          exact False.elim (ns u v r)
        · rw [moment_swap h.sign,e] at et
          omega
      · exact deficit h.dual f.dual g'
    · exact deficit h f g
  · exact Or.inr e

end LeapsInBounds.Proofs.EvenDet
