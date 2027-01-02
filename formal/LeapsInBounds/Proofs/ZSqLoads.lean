import LeapsInBounds.Proofs.ZEdgeCaps

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {n e : ℕ} {M : Board n} {i k : Fin n}

/-- A candidate counterexample with at least e marked entries. -/
structure Dense (e : ℕ) (M : Board n) : Prop where
  free : ¬HasAllOnes 2 M
  large : (e:ℤ) ≤ ones M

theorem reverse (h : Dense e M) : Dense e (flipBoard M) := by
  refine ⟨?_,by rw [count_flip];exact h.large⟩
  rintro ⟨X,Y,p,q,full⟩
  exact h.free ⟨Y,X,q,p,fun i a j b => full j b i a⟩

def edges (M : Board n) (f : Fin n → Fin n → ℤ) :=
  ∑ i, ∑ j ∈ adj M i, f i j

theorem swap (M : Board n) (f : Fin n → Fin n → ℤ) :
    edges M f = edges (flipBoard M) (fun j i => f i j) := by
  simp only [edges,adj,sum_filter]
  rw [sum_comm]
  rfl

theorem first (M : Board n) (f : Fin n → ℤ) :
    edges M (fun i _ => f i) = ∑ i, (deg M i:ℤ)*f i := by
  simp only [edges,sum_const,nsmul_eq_mul,deg]

theorem last (M : Board n) (f : Fin n → ℤ) :
    edges M (fun _ j => f j) = ∑ j, (deg (flipBoard M) j:ℤ)*f j := by
  rw [swap,first]

theorem common (h : Dense e M) (u : i ≠ k) :
    ((adj M i).filter fun j => M k j = true).card ≤ 1 := by
  by_contra! bad
  obtain ⟨j,hj,l,hl,ne⟩ := one_lt_card.mp bad
  refine h.free ⟨{i,k},{j,l},by simp [u],by simp [ne],?_⟩
  rw [mem_filter,mem_adj] at hj hl
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hj.1
  · exact hl.1
  · exact hj.2
  · exact hl.2

def load (M : Board n) (w : Fin n → ℤ) (i : Fin n) := ∑ j ∈ adj M i, w j

theorem charge (h : Dense e M) (i : Fin n) (w : Fin n → ℤ) (p : ∀ j, 0 ≤ w j) :
    load M (load (flipBoard M) w) i ≤ ((deg M i:ℤ)-1)*w i + ∑ k, w k := by
  have r (j : Fin n) : load (flipBoard M) w j = ∑ k, if M k j = true then w k else 0 := by
    unfold load adj
    rw [sum_filter]
    rfl
  rw [load]
  simp_rw [r]
  rw [sum_comm]
  have a (k : Fin n) (_ : k ∈ univ) :
      (∑ j ∈ adj M i, if M k j = true then w k else 0) ≤
      (if k=i then ((deg M i:ℤ)-1)*w i else 0) + w k := by
    have t : (∑ j ∈ adj M i, if M k j = true then w k else 0) =
       (↑((adj M i).filter fun j => M k j = true).card:ℤ)*w k := by
      rw [← nsmul_eq_mul,← sum_const]
      rw [sum_filter]
    rw [t]
    by_cases z : k=i
    · subst k
      have r : ((adj M i).filter fun j => M i j = true) = adj M i := by
        ext; simp [mem_adj]
      rw [r,ite_eq_left rfl]
      unfold deg
      exact le_of_eq (by ring)
    · rw [ite_eq_right z,zero_add]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (↑((adj M i).filter fun j => M k j = true).card:ℤ) ≤ 1 from
          by exact_mod_cast common h (Ne.symm z)) (p k)
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using sum_le_sum a

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
