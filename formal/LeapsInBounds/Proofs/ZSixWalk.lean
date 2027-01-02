import LeapsInBounds.Proofs.ZSixMask

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

def separated : List ℕ → Bool
  | [] => true
  | x::xs => (bucket x).all (fun a => xs.all (fun y => !a.testBit y)) && separated xs

theorem heads_ok : separated heads = true := by decide +kernel

theorem heads_in : heads.all (labels.contains ·) = true := by decide +kernel

theorem inside_labels {x : ℕ} (m : x ∈ heads) : x ∈ labels :=
  List.contains_iff_mem.mp (List.all_eq_true.mp heads_in _ m)

theorem follow {S : Finset ℕ} (c : clean S) (xs : List ℕ)
    (d : separated xs) (f : ∀ x ∈ xs, ∃ b ∈ bucket x, b ∈ S)
    (Q : List ℕ) (u : ℕ) (a : ∀ b ∈ Q, b ∈ S)
    (t : ∀ x ∈ xs, ∀ b ∈ Q, b.testBit x = false)
    (q : S.card = Q.toFinset.card + xs.length)
    (r : ∀ z, u.testBit z → ∃ y ∈ Q, y.testBit z) :
    ∃ R ∈ run xs Q u, R.toFinset = S := by
  induction xs generalizing Q u with
  | nil =>
    refine ⟨Q,by simp [run],eq_of_subset_of_card_le ?_ (by simpa using q.le)⟩
    exact fun x hx => a x (List.mem_toFinset.mp hx)
  | cons x xs ih =>
    rw [separated,Bool.and_eq_true] at d
    obtain ⟨b,m,hb⟩ := f x List.mem_cons_self
    have ne (v : ℕ) (hv : v ∈ Q) : v ≠ b := by
      intro e;subst v
      have k := t x List.mem_cons_self b hv
      have w := (List.mem_filter.mp m).2
      simp [k] at w
    have g : u &&& b = 0 := by
      apply disjoint_bits
      intro z zu zb
      obtain ⟨y,my,zy⟩ := r z zu
      have v := congrArg (fun n : ℕ => n.testBit z) (c y (a y my) b hb (ne y my))
      simp [Nat.testBit_and,zy,zb] at v
    have e : S.card = (b::Q).toFinset.card + xs.length := by
      have o : b ∉ Q.toFinset := fun he => ne b (List.mem_toFinset.mp he) rfl
      rw [List.toFinset_cons,card_insert_of_notMem o]
      rw [List.length_cons] at q
      omega
    obtain ⟨R,k,eq⟩ := ih d.2 (fun v mv => f v (List.mem_cons_of_mem x mv)) (b::Q)
      (u ||| b) (by
        intro v h
        rcases List.mem_cons.mp h with rfl | h
        · exact hb
        exact a v h)
      (by
        intro v mv y my
        rcases List.mem_cons.mp my with rfl|h
        · simpa using (List.all_eq_true.mp (List.all_eq_true.mp d.1 _ m) v mv)
        exact t v (List.mem_cons_of_mem x mv) y h) e
      (by
        intro z hz
        rw [Nat.testBit_or,Bool.or_eq_true] at hz
        rcases hz with l|j
        · obtain ⟨y,my,ey⟩ := r z l
          exact ⟨y,List.mem_cons_of_mem b my,ey⟩
        exact ⟨b,List.mem_cons_self,j⟩)
    exact ⟨R,List.mem_flatMap.mpr ⟨b,m,by rw [ite_eq_left g];exact k⟩,eq⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
