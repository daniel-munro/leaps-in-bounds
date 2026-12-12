module

public import LeapsInBounds.Proofs.T14.Cycles
public import LeapsInBounds.Proofs.T14.Distance
public import LeapsInBounds.Proofs.T14.Partition

/-!
# Fourteen unit disks in an equilateral triangle

Payan (1997) established this instance of the Erdős–Oler conjecture.
Here the subdivision into sixteen small triangles leaves just two
unassigned cells. Among the rest there must be a cycle, possibly
with turns that bypass an intermediate cell regardless of its occupancy. Summing strict inequalities
around the cycle gives the contradiction.
-/

namespace LeapsInBounds.Proofs.CircleInTriangleFourteen
open LeapsInBounds.CircleInTriangle T14

public theorem lower : RadicalLowerBound 14 [(8,1),(2,3)] 1 := by
  intro s p pack
  norm_num [radical]
  by_contra! h
  obtain ⟨r,q,pos,nn,sum,sep⟩ := parameters pack (by linarith)
  choose labels loc using fun i => partition (q i) pos (nn i) (sum i)
  have inj : Function.Injective labels := by
    intro i j eq
    by_contra ne
    have a := loc i
    rw [eq] at a
    obtain ⟨t,lt | lt⟩ := sep i j ne
    · linarith only [lt,(a t).2,(loc j t).1]
    · linarith only [lt,(a t).1,(loc j t).2]
  let rep := Function.invFun labels
  have inv : ∀ i, rep (labels i) = i := Function.leftInverse_invFun inj
  have back (i : Fin 16) (hi : Hit labels i) : labels (rep i) = i := by
    obtain ⟨j,rfl⟩ := hi
    rw [inv]
  refine impossible (r := r) ⟨fun i => q (rep i), pos, ?_, fun i _ => sum (rep i), ?_⟩ inj
  · intro i hi
    have hm := loc (rep i)
    rwa [back i hi] at hm
  · intro i j hi hj ne
    apply sep
    intro eq
    exact ne ((back i hi).symm.trans ((congrArg labels eq).trans (back j hj)))

end LeapsInBounds.Proofs.CircleInTriangleFourteen
