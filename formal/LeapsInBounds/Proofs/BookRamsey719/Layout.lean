module

public import LeapsInBounds.Proofs.BookRamsey719.Indexes

@[expose] public section

/-!
# Degree and distance restrictions on the labelled graph
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {f : ℕ → V} {n m : ℕ}

def adj (B : Array2) (n i : ℕ) := (range n).filter fun j => B i j = 1

theorem mem_adj {B : Array2} {i j : ℕ} : j ∈ adj B n i ↔ j < n ∧ B i j = 1 := by
  simp [adj]

/-- All constraints used in the ordered search. -/
structure Layout (n m : ℕ) (B : Array2) : Prop where
  bound : n ≤ 17
  symm : ∀ i j, B i j = B j i
  diag : ∀ i, B i i = 0
  bit : ∀ i j, B i j = 0 ∨ B i j = 1
  degree : ∀ i < n, (adj B n i).card = prescribed m i
  room : ∀ i < n, ∀ v : ℕ, (∀ j, v.testBit j = true → j ∈ adj B n i) →
    capacity n m i v = true
  tri : ∀ i j k, i < n → j < n → k < n → B i j = 1 → B i k = 1 → B j k = 0
  four : ∀ i j k l, i < n → j < n → k < n → l < n →
    B i j = 1 → B j k = 1 → B k l = 1 → B l i = 1 → i ≠ k → j ≠ l → False
  order : ∀ i j k, i < j → j < k → k < n → prescribed m j = prescribed m k →
    (∀ x < i, B x j = B x k) → B i k ≤ B i j

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23)
  (ho : deg A o = 23) (b : Naming A o n f) (d : Degrees A o n m f)
include h b

theorem adj_sum (i : ℕ) (g : V → ℤ) :
    (∑ j ∈ adj (link A f) n i, g (f j)) =
      ∑ x ∈ good A o, A (f i) x * g x := by
  rw [← b.sum (fun x => A (f i) x * g x),adj,sum_filter]
  exact sum_congr rfl fun j _ => by rcases h.binary (f i) (f j) with a|a <;> simp [link,a]

include d

theorem adj_degree (i : ℕ) (hi : i < n) :
    (adj (link A f) n i).card = prescribed m i := by
  have e := adj_sum h b i (fun _ => 1)
  have q := d i hi
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  exact Int.ofNat_inj.mp (e.trans q)

include mx ho

theorem adj_high (i : ℕ) (hi : i < n) :
    3*prescribed m i + ((adj (link A f) n i).filter (fun j => j < m)).card < n := by
  have a := (adj_sum h b i (count A o)).trans_le (dist_budget h mx ho (b.into i hi))
  have r (j) (hj : j ∈ adj (link A f) n i) :
      count A o (f j) = 3 + if j < m then 1 else 0 := by
    rw [d j (mem_adj.mp hj).1,prescribed]
    split <;> norm_num
  rw [sum_congr rfl r,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,
    adj_degree h b d i hi,b.card] at a
  omega

theorem adj_room (mn : m ≤ n) (bound : n ≤ 17)
    (i : ℕ) (hi : i < n) (v : ℕ)
    (sub : ∀ j, v.testBit j = true → j ∈ adj (link A f) n i) :
    capacity n m i v = true := by
  let t := (range 17).filter (fun j => v.testBit j)
  have st : t ⊆ adj (link A f) n i := fun j w => sub j (mem_filter.mp w).2
  have whole := card_le_card st
  rw [adj_degree h b d i hi] at whole
  have p := card_le_card (filter_subset_filter (fun j => j < m) st)
  have r := adj_high h mx ho b d i hi
  have e : t.filter (fun j => j < m) = (range m).filter (fun j => v.testBit j) := by
    ext j
    simp only [t,mem_filter,mem_range]
    exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨by omega,z.2⟩,z.1⟩⟩
  have z := card_filter_add_card_filter_not (s:=t) (fun j => j < m)
  have u : (t.filter (fun j => ¬j < m)).card ≤ (threes A o (f i)).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨hj,jm⟩ := mem_filter.mp hj
      obtain ⟨jn,e⟩ := mem_adj.mp (st hj)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨b.into j jn,e⟩,by
        rw [d j jn,prescribed,ite_eq_right jm]; norm_num⟩
    intro j hj k hk
    exact b.inj j (mem_adj.mp (st (mem_filter.mp hj).1)).1 k
      (mem_adj.mp (st (mem_filter.mp hk).1)).1
  have two := two_threes h mx ho (b.into i hi)
  have three := three_threes h mx ho (b.into i hi)
  rw [d i hi,b.card] at two three
  rw [e] at p z
  unfold capacity
  simp only [pc_eq v (le_refl 17),pc_eq v (mn.trans bound),Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]
  unfold t at whole z u
  exact ⟨⟨⟨whole,by omega⟩, by omega⟩,by omega⟩

theorem layout (ord : Ordered A o n f) (p : possible n m = true) : Layout n m (link A f) := by
  obtain ⟨_,bn,mn,_⟩ := of_decide_eq_true p
  refine ⟨bn,fun _ _ => h.symm _ _,fun _ => h.loopless _,fun _ _ => h.binary _ _,
    adj_degree h b d, adj_room h mx ho b d mn bn,?_,?_,?_⟩
  · intro i j k a c e
    exact no_triangle h mx ho (b.into i a) (b.into j c) (b.into k e)
  · intro i j k l a c e g ij jk kl li ik jl
    exact no_square h ho (b.into i a) (b.into j c) (b.into k e) (b.into l g)
      ij jk kl li (fun z => ik (b.inj i a k e z)) (fun z => jl (b.inj j c l g z))
  intro i j k ij jk kn eq
  exact ord.initial i j k ij jk kn (by rw [d j (by omega),d k kn,eq])
end LeapsInBounds.Proofs.BookRamsey719
