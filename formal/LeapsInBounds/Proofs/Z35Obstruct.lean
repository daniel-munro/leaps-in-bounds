import LeapsInBounds.Proofs.Z35EndTypes

/-! The two extremal cases in Section 5.1 of J. Gan, expressed as
inequalities on loads. For six heavy lines use a pair count among
the deficient columns. For nine use the shortfall on heavy columns
of load zero. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {M : Grid}
def lowHit (M : Grid) := load M (light (flipBoard M))
def mixed (M : Grid) (i : Ix) := heavy M i * hit M i

private theorem need2 (H : Candidate M) (rh : pop M = 6) (z : lost M = 0)
    (b : Within (flipBoard M) six) (i : Ix)
    (w : wt M i = 5 ∧ hit M i = 3) : 2 ≤ lowHit M i := by
  have c (j : Ix) (_ : j ∈ adj M i) :
      hit (flipBoard M) j ≤ 2 - 2*heavy (flipBoard M) j + light (flipBoard M) j := by
    have r := b j
    simp only [six,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at r
    rcases r with e|e|e|e <;> simp [heavy,light,hi,lo,e.1,e.2]
  have v := sum_le_sum c
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  change load M (hit (flipBoard M)) i ≤ wt M i*2 - 2*hit M i + lowHit M i at v
  have e : heavy M i = 0 := by simp [heavy,w.1,hi]
  rw [touches H z,rh,e,mul_zero,w.1,w.2] at v
  omega

theorem exclude6 (H : Candidate M) (rh : pop M = 6) (ck : pop (flipBoard M) = 6) :
    False := by
  obtain ⟨a,b⟩ := casen6_6 H rh ck
  obtain ⟨z,v⟩ := closed6 H rh ck a b
  have u : small M = 2 := (closed6 (reverse H) ck rh b a).2
  have f (i : Ix) (_ : i ∈ univ) :
      2*light M i ≤ lowHit M i*lowHit M i - lowHit M i := by
    rcases fromSix a i with e|e|e
    · have w := need2 H rh z b i e
      have t := linear_lower (lowHit M i) 1
      have q : light M i = 1 := by simp [light,lo,e.1]
      omega
    · have q : light M i = 0 := by simp [light,lo,e.1]
      linarith only [q,linear_lower (lowHit M i) 0]
    · have q : light M i = 0 := by simp [light,lo,e.1]
      linarith only [q,linear_lower (lowHit M i) 0]
  let F := flipBoard M
  have g (i : Ix) :
      ((deg (flipBoard M) i : ℤ)-1)*light F i*(light F i-1) = 0 := by
    unfold light lo
    split <;> ring
  have x := pair_price H (light F) (lp F) (show ∑ j, light F j ≤ 2 from v.le)
  simp only [g,add_zero,←mul_sum] at x
  have y := (sum_le_sum f).trans x
  rw [←mul_sum] at y
  change 2*small M ≤ (2-1)*small (flipBoard M) at y
  omega

private theorem demand (H : Candidate M) (rh : pop M = 9) (z : lost M = 0)
    (a : Common M) (b : Within (flipBoard M) nine) (i : Ix) :
    3*light M i ≤ light M i * load M (mixed (flipBoard M)) i := by
  have c (j : Ix) (_ : j ∈ adj M i) :
      hit (flipBoard M) j ≤ 3 - 3*heavy (flipBoard M) j + mixed (flipBoard M) j := by
    have r := b j
    simp only [nine,List.mem_cons,List.not_mem_nil,or_false,typ,Prod.mk.injEq] at r
    rcases r with e|e|e|e <;> simp [mixed,heavy,hi,e.1,e.2]
  have v := sum_le_sum c
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  change load M (hit (flipBoard M)) i ≤ wt M i*3 - 3*hit M i +
    load M (mixed (flipBoard M)) i at v
  rcases a i with w|w|w
  · have e : heavy M i = 0 := by simp [heavy,w.1,hi]
    rw [touches H z,rh,e,mul_zero,w.1,w.2] at v
    simp only [light,w.1,lo,show (5:ℤ) ≤ 5 by decide,ite_true,mul_one,one_mul]
    omega
  · simp [light,lo,w.1]
  · simp [light,lo,w.1]

private theorem supply (H : Candidate M) (b : Common M) (i : Ix) :
    mixed M i * lowHit M i ≤ heavy M i * lowHit M i + mixed M i - heavy M i := by
  have t : heavy M i ≤ heavy M i * lowHit M i := low_meet H i
  rcases b i with e|e|e
  · simp [mixed,heavy,e.1,hi]
  · simp [mixed,heavy,e.1,hi]
  · rcases e.2 with g|g
    · unfold mixed
      rw [g,mul_zero,zero_mul]
      omega
    · simp [mixed,g]

theorem exclude9 (H : Candidate M) (rh : pop M = 9) (ck : pop (flipBoard M) = 9) :
    False := by
  obtain ⟨a,b⟩ := casen9_9 H rh ck
  obtain ⟨z,v⟩ := closed9 H rh ck a b
  have r := sum_le_sum (s:=univ) (fun i _ => demand H rh z (fromNine a) b i)
  rw [←mul_sum,transport] at r
  have q := sum_le_sum (s:=univ) (fun i _ => supply (reverse H) (fromNine b) i)
  rw [sum_sub_distrib,sum_add_distrib] at q
  have y := r.trans q
  have t : (∑ j, heavy (flipBoard M) j * lowHit (flipBoard M) j) = 3 * small M :=
    (transport M (light M) (heavy (flipBoard M))).symm.trans (totLight (fromNine a))
  rw [t] at y
  change 3*small M ≤ 3*small M + sharedOnes (flipBoard M) - pop (flipBoard M) at y
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
