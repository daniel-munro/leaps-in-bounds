import LeapsInBounds.Proofs.Z35Rooted

/-! Both surviving lists consist of degrees 5, 6 and 7. The deficiency
identity forces every line to meet each heavy line on its own side. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {M : Grid}

def Common (M : Grid) : Prop := ∀ i,
  (wt M i = 5 ∧ hit M i = 3) ∨
  (wt M i = 6 ∧ (hit M i = 1 ∨ hit M i = 2)) ∨
  (wt M i = 7 ∧ (hit M i = 0 ∨ hit M i = 1))

theorem fromSix (a : Within M six) : Common M := by
  intro i
  have x := a i
  simp only [six,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at x
  omega

theorem fromNine (a : Within M nine) : Common M := by
  intro i
  have x := a i
  simp only [nine,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at x
  omega

def small (M : Grid) : ℤ := ∑ i, light M i
def sharedOnes (M : Grid) : ℤ := ∑ i, heavy M i * hit M i

theorem total (a : Common M) : (ones M:ℤ) = 210 + pop M - small M := by
  have w (i : Ix) : wt M i = 6 + heavy M i - light M i := by
    rcases a i with e|e|e <;> simp [light,heavy,e.1,lo,hi]
  rw [←weight_sum]
  simp_rw [w]
  rw [sum_sub_distrib,sum_add_distrib]
  simp [small,pop,Ix]

theorem totLight (b : Common M) :
    ∑ i, light M i * hit M i = 3*small M := by
  rw [small,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases b i with e|e|e <;> simp [light,lo,e.1,e.2]

theorem debt (a : Common M) (b : Common (flipBoard M)) :
    lost M = 3*small (flipBoard M) - sharedOnes (flipBoard M) - pop M := by
  have zz (i : Ix) : (5*wt M i-34)*heavy M i = heavy M i := by
    rcases a i with e|e|e <;> simp [heavy,hi,e.1]
  have z (j : Ix) :
      (wt (flipBoard M) j - 6)*hit (flipBoard M) j =
       heavy (flipBoard M) j * hit (flipBoard M) j -
       light (flipBoard M) j * hit (flipBoard M) j := by
    rcases b j with e|e|e <;> simp [heavy,light,hi,lo,e.1]
  have u := miss_account M
  simp only [zz,z,sum_sub_distrib,totLight b] at u
  unfold pop sharedOnes
  linarith

theorem six_zero (a : Within M six) : sharedOnes M = 0 := by
  apply sum_eq_zero
  intro i _
  have x := a i
  simp only [six,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at x
  rcases x with e|e|e|e <;> simp [heavy,hi,e.1,e.2]

theorem nine_total (a : Within M nine) :
    ∑ i, hit M i = 70 - 2*pop M + small M + sharedOnes M := by
  have e (i : Ix) :
      hit M i = 2 - 2*heavy M i + light M i + heavy M i*hit M i := by
    have z := a i
    simp only [nine,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at z
    rcases z with r|r|r|r <;> simp [heavy,light,lo,hi,r.1,r.2]
  rw [sum_congr rfl (fun i _ => e i)]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,Ix,Nat.cast_ofNat,pop,small,sharedOnes]
  norm_num

theorem closed6 (H : Candidate M) (rh : pop M = 6) (ck : pop (flipBoard M) = 6)
    (a : Within M six) (b : Within (flipBoard M) six) :
    lost M = 0 ∧ small (flipBoard M) = 2 := by
  have c := total (fromSix b)
  rw [count_flip] at c
  have u := debt (fromSix a) (fromSix b)
  have l := H.large
  have r := loss_ok H
  rw [six_zero b] at u
  omega

theorem closed9 (H : Candidate M) (rh : pop M = 9) (ck : pop (flipBoard M) = 9)
    (a : Within M nine) (b : Within (flipBoard M) nine) :
    lost M = 0 ∧ sharedOnes (flipBoard M) = 6 := by
  have c := total (fromNine b)
  rw [count_flip] at c
  have u := debt (fromNine a) (fromNine b)
  have g (i : Ix) : wt M i * heavy M i = 7*heavy M i := by
    rcases fromNine a i with e|e|e <;> simp [heavy,hi,e.1]
  have v : (∑ j, hit (flipBoard M) j) = ∑ i, wt M i*heavy M i := hit_sum _
  simp_rw [g] at v
  rw [nine_total b,←mul_sum] at v
  change _ = 7 * pop M at v
  have l := H.large
  have r := loss_ok H
  omega

theorem touches (H : Candidate M) (a : lost M = 0) (i : Ix) :
    load M (hit (flipBoard M)) i = pop M + (wt M i - 1)*heavy M i := by
  have p := miss_ok H i
  have q := miss_le H i
  unfold missed allowance at p q
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
