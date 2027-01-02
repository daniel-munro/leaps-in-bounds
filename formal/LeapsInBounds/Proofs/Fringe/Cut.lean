import LeapsInBounds.Proofs.Fringe.Price
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {M : Grid} {A B T : List Kind} {p : Price} {h k : ℤ}

def applicable (p : Price) (A B : List Kind) : Bool :=
  decide (signs p) && A.all (fun t => decide (0 ≤ row p t)) &&
    B.all (fun t => decide (0 ≤ col p t ∧ 0 ≤ col p t + link p t))

def keeps (p : Price) (h k : ℤ) (t : Kind) : Bool :=
  decide (row p t ≤ bound p h k + bonus p h t)

def checks (p : Price) (h k : ℤ) (A B T : List Kind) : Bool :=
  applicable p A B && A.all (fun t => !(keeps p h k t) || decide (t ∈ T))

structure Valid (p : Price) (M : Grid) : Prop where
  sign : signs p
  base : ∀ i, 0 ≤ row p (typ M i)
  plain : ∀ j, 0 ≤ col p (typ (flipBoard M) j)
  special : ∀ j, 0 ≤ col p (typ (flipBoard M) j) + link p (typ (flipBoard M) j)

theorem available (a : Within M A) (b : Within (flipBoard M) B)
    (u : applicable p A B = true) : Valid p M := by
  simp only [applicable,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at u
  exact ⟨u.1.1,fun i => u.1.2 _ (a i),fun j => (u.2 _ (b j)).1,fun j => (u.2 _ (b j)).2⟩

theorem enough (H : Candidate M) (u : Valid p M) :
    0 ≤ bound p (pop M) (pop (flipBoard M)) := by
  refine le_trans ?_ (account H u.sign)
  exact add_nonneg (add_nonneg (sum_nonneg (fun i _ => u.base i))
    (sum_nonneg (fun j _ => u.plain j))) (mul_nonneg u.sign.2.1.2.2.1 (loss_ok H))

theorem supported (H : Candidate M) (u : Valid p M) (i : Ix) :
    keeps p (pop M) (pop (flipBoard M)) (typ M i) = true := by
  have a : row p (typ M i) ≤ ∑ j, row p (typ M j) :=
    single_le_sum (fun j _ => u.base j) (mem_univ i)
  have b : 0 ≤ (∑ j, col p (typ (flipBoard M) j)) +
      ∑ j ∈ adj M i, link p (typ (flipBoard M) j) := by
    rw [adj, sum_filter, ←sum_add_distrib]
    apply sum_nonneg
    intro j _
    split
    · exact u.special j
    · rw [add_zero]
      exact u.plain j
  unfold keeps
  exact decide_eq_true (by linarith only [a,b,account H u.sign,linked H u.sign i])

theorem cut (H : Candidate M) (rh : pop M = h) (ck : pop (flipBoard M) = k)
    (a : Within M A) (b : Within (flipBoard M) B) (p : Price)
    (ok : checks p h k A B T = true) : Within M T := by
  intro i
  simp only [checks,Bool.and_eq_true] at ok
  obtain ⟨u,v⟩ := ok
  have r := supported H (available a b u) i
  rw [rh,ck] at r
  have x := List.all_eq_true.mp v _ (a i)
  simpa only [r, Bool.not_true, Bool.false_or, decide_eq_true_eq] using x

def both (ps : List Price) (h k : ℤ) : Bool :=
  ps.all (fun p => decide (0 ≤ bound p h k ∧ 0 ≤ bound p k h))

theorem scan (H : Candidate M) (ps : List Price)
    (u : ps.all (fun p => applicable p allKinds allKinds) = true) :
    both ps (pop M) (pop (flipBoard M)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have a := List.all_eq_true.mp u p hp
  exact decide_eq_true ⟨enough H (available (initial H) (initial (reverse H)) a),
    enough (reverse H) (available (initial (reverse H)) (initial H) a)⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
