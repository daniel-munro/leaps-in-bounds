import LeapsInBounds.Proofs.ZCutTouch

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


def vacant (M : Large) (P : F) (i : I) : F := P \ adj M i

def marked (M : Large) (P : F) (i : I) : F := P ∩ adj M i

theorem vac_sub (M : Large) (P : F) (i : I) : vacant M P i ⊆ P := sdiff_subset

theorem mk_sub (M : Large) (P : F) (i : I) : marked M P i ⊆ P := inter_subset_left

@[simp] theorem in_vac : j ∈ vacant M P i ↔ j ∈ P ∧ M i j ≠ true := by simp [vacant,mem_adj]

@[simp] theorem in_mk : j ∈ marked M P i ↔ j ∈ P ∧ M i j = true := by simp [marked,mem_adj]

theorem line (M : Large) (P : F) (i : I) : (vacant M P i).card + (marked M P i).card = P.card :=
  card_sdiff_add_card_inter P (adj M i)

theorem as_sum (M : Large) (A B : F) :
    mass M A B = ∑ i ∈ A, ((marked M B i).card : ℤ) := by
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole]
  have q : (B.filter fun j => M i j = true) = marked M B i := by ext; simp
  rw [q]

theorem full_sum (M : Large) (A B : F) :
    (↑(∑ i ∈ A, (vacant M B i).card) : ℤ) + mass M A B = (A.card:ℤ) * B.card := by
  rw [as_sum,Nat.cast_sum,← sum_add_distrib]
  have e (i : I) (_ : i ∈ A) :
      ((vacant M B i).card : ℤ) + (marked M B i).card = B.card := by exact_mod_cast line M B i
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

theorem erase_mass (M : Large) (A B : F) (h : x ∈ A) :
    mass M (A.erase x) B = mass M A B - (marked M B x).card := by
  rw [as_sum,as_sum,← sum_erase_add A _ h,add_sub_cancel_right]

theorem sub_mass {m n : ℕ} (c : ClearRect M m n A B) (d : D ⊆ A) (e : P ⊆ B) :
    ClearRect M m n D P :=
  fun _ h _ l => c _ (Subset.trans h d) _ (Subset.trans l e)

theorem turn {m n : ℕ} (c : ClearRect M m n A B) :
    ClearRect (flipBoard M) n m B A :=
  fun _ h _ l cx cy ok => c _ l _ h cy cx fun i a j b => ok j b i a

theorem pick {m n : ℕ} (cl : ClearRect M (m+1) n A B) (h : x ∈ A) :
    ClearRect M m n (A.erase x) (marked M B x) := by
  intro D d P e cd cp ok
  have nx : x ∉ D := fun t => (mem_erase.mp (d t)).1 rfl
  apply cl (insert x D) (insert_subset h (Subset.trans d (erase_subset _ _)))
    P (Subset.trans e (mk_sub _ _ _)) (by rw [card_insert_of_notMem nx,cd]) cp
  intro i hi j hj
  rcases mem_insert.mp hi with rfl | k
  · exact (in_mk.mp (e hj)).2
  · exact ok i k j hj

theorem is_free {n : ℕ} (cl : ClearRect M n n A B) : clear M n A B := cl

theorem is_rect {n : ℕ} (cl : clear M n A B) : ClearRect M n n A B := cl

theorem no_seed {m n : ℕ} (cl : ClearRect M m n A B) (e : D ⊆ A) (size : D.card=m)
    (f : ∀ x ∈ D, vacant M B x ⊆ P) : B.card < P.card + n := by
  by_contra! bad
  obtain ⟨C,c,h⟩ := exists_subset_card_eq (show n ≤ (B \ P).card by
    have := card_sdiff_add_card_inter B P
    have := card_le_card (inter_subset_right (s₁:=B) (s₂:=P))
    omega)
  apply cl D e C (Subset.trans c sdiff_subset) size h
  intro i hi j hj
  by_contra t
  obtain ⟨jb,jp⟩ := mem_sdiff.mp (c hj)
  exact jp (f _ hi (in_vac.mpr ⟨jb,t⟩))

theorem triples {n k : ℕ} (cl : ClearRect M 3 n A B) (h : k+n ≤ B.card+1) :
    three (vacant M B) A k := by
  intro x hx y hy z hz xy xz yz
  have a := no_seed (P:=vacant M B x ∪ vacant M B y ∪ vacant M B z) cl
    (D:={x,y,z}) (by simp [insert_subset_iff,hx,hy,hz]) (by simp [xy,xz,yz])
    (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact Subset.trans subset_union_left subset_union_left
      · exact Subset.trans subset_union_right subset_union_left
      · exact subset_union_right)
  omega

theorem quads {n k : ℕ} (cl : ClearRect M 4 n A B) (h : k+n ≤ B.card+1) :
    four (vacant M B) A k := by
  intro x hx y hy z hz w hw xy xz xw yz yw zw
  have a := no_seed (P:=vacant M B x ∪ vacant M B y ∪ vacant M B z ∪ vacant M B w) cl
    (D:={x,y,z,w}) (by simp [insert_subset_iff,hx,hy,hz,hw]) (by simp [xy,xz,xw,yz,yw,zw])
    (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact Subset.trans (Subset.trans subset_union_left subset_union_left) subset_union_left
      · exact Subset.trans (Subset.trans subset_union_right subset_union_left) subset_union_left
      · exact Subset.trans subset_union_right subset_union_left
      · exact subset_union_right)
  omega

theorem grow_face (M : Large) (A B : F) {n : ℕ} {u v : ℤ} (a : A.card=n+1)
    (h : ∀ x ∈ A, mass M (A.erase x) B ≤ u)
    (t : ((n:ℤ)+1)*u < n*(v+1)) : mass M A B ≤ v := by
  have e (x) (hx : x ∈ A) : mass M A B ≤ u + (marked M B x).card := by
    have := h x hx
    rw [erase_mass _ _ _ hx] at this
    omega
  have d := sum_le_sum e
  rw [sum_add_distrib,← as_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,a] at d
  push_cast at d
  by_contra! bad
  have := Int.mul_le_mul_of_nonneg_left (show v+1 ≤ mass M A B by omega) (Int.natCast_nonneg n)
  linarith

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
