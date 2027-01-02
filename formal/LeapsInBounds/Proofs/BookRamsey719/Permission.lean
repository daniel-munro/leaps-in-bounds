module

public import LeapsInBounds.Proofs.BookRamsey719.Partial

@[expose] public section

/-!
# No true edge is discarded by the row constraints
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {n m i j g : ℕ} {B : Array2}

variable (l : Layout n m B) (p : Partial B n i j g)
include l p

theorem safe (ij : i < j) (jn : j < n) (e : B i j = 1) :
    clear g (rowBits g i) (rowBits g j) = true := by
  have hn := l.bound
  have hi : i < n := by omega
  have bi : i < 17 := by omega
  have bj : j < 17 := by omega
  refine clear_of (small_row _ _) (small_row _ _) ?_ ?_
  · intro u iu ju
    obtain ⟨un,a⟩ := mem_adj.mp (p.read i bi u iu).1
    have b := (mem_adj.mp (p.read j bj u ju).1).2
    rw [l.tri i j u hi jn un e a] at b
    contradiction
  intro u v ju iv uv
  obtain ⟨a,s⟩ := p.read i bi v iv
  obtain ⟨vn,f⟩ := mem_adj.mp a
  obtain ⟨un,d⟩ := mem_adj.mp (p.read j bj u ju).1
  have z := ((p u (by omega) v (by omega)).mp uv).2.2.1
  refine l.four i j u v hi jn un vn e d z ((l.symm _ _).trans f) ?_ ?_
  · rintro rfl
    rw [p.missing ij bj] at ju; contradiction
  unfold Seen at s
  omega

theorem tied (ij : i+1 < j) (jn : j < n) (ne : j ≠ m) (e : B i j = 1) :
    rowBits g (j-1) ≠ rowBits g j := by
  intro q
  have hn := l.bound
  have bj : j < 17 := by omega
  have val (x : ℕ) (a : x < i) (k : ℕ) (c : i < k) (d : k < n) :
      (rowBits g k).testBit x = true ↔ B x k = 1 := by
    rw [row_bit,p k (by omega) x (by omega),l.symm k x]
    unfold Seen
    simp [a,d,show x < 17 by omega,show x < n by omega]
  have eq (x) (a : x < i) : B x (j-1) = B x j := by
    have u := val x a (j-1) (by omega) (by omega)
    rw [q,val x a j (by omega) jn] at u
    have s := l.bit x (j-1)
    have t := l.bit x j
    omega
  have d : prescribed m (j-1) = prescribed m j := by
    unfold prescribed
    split_ifs <;> omega
  have z := l.order i (j-1) j (by omega) (by omega) jn d eq
  have f := l.bit i (j-1)
  have a : (rowBits g (j-1)).testBit i = true := by
    rw [row_bit,p (j-1) (by omega) i (by omega),l.symm (j-1) i]
    unfold Seen
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  rw [q,p.missing (by omega) bj] at a
  contradiction

theorem allowed_of (ij : i < j) (jn : j < n) (e : B i j = 1) :
    allowed n m i j g = true := by
  have hn := l.bound
  have hi : i < n := by omega
  unfold allowed
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨⟨⟨?_,l.room i hi _ ?_⟩,l.room j jn _ ?_⟩,safe l p ij jn e⟩
  · by_cases z : j = i+1 ∨ j = m
    · exact Or.inl z
    exact Or.inr (tied l p (by omega) jn (by omega) e)
  · intro k hk
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq] at hk
    rcases hk with a|rfl
    · exact (p.read i (by omega) k a).1
    exact mem_adj.mpr ⟨jn,e⟩
  intro k hk
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq] at hk
  rcases hk with a|rfl
  · exact (p.read j (by omega) k a).1
  exact mem_adj.mpr ⟨hi,(l.symm _ _).trans e⟩
end LeapsInBounds.Proofs.BookRamsey719
