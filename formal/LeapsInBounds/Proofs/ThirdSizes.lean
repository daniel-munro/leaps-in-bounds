module
public import LeapsInBounds.Proofs.ThirdFormula

/-!
Use lists of block sizes padded by zeros. A list is smooth if its positive
entries differ by at most one. Its length and sum determine it up to
permutation once we know how many positive entries it has.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

def mult (u : ℝ) (L : List ℕ) := (L.map (q u)).prod
def part (u : ℝ) (L : List ℕ) := (L.map (r u)).sum
def value (u : ℝ) (L : List ℕ) := mult u L * (1 - part u L)

theorem value_perm (u : ℝ) {L M : List ℕ} (p : L.Perm M) : value u L = value u M := by
  unfold value mult part
  rw [(p.map _).prod_eq, (p.map _).sum_eq]

theorem list_formula {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {n : ℕ}
    (hn : 3 < (n:ℝ)) (hc : Fintype.card I = n) (h : Pattern n A) :
    ∃ L : List ℕ, L.length = n ∧ L.sum = n ∧ A.det = value ((n:ℝ)-3) L := by
  obtain ⟨b,hb,ha⟩ := det_formula hn h
  refine ⟨univ.toList.map b,by simp [hc],by rw [sum_map_toList, hb,hc],?_⟩
  simp only [value,mult,part,List.map_map,prod_map_toList,sum_map_toList,Function.comp_apply,ha]

def smooth (L : List ℕ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, 0 < a → b ≤ a+1

def levels (a z k l : ℕ) : List ℕ :=
  List.replicate z 0 ++ (List.replicate k a ++ List.replicate l (a+1))

def balanced (n s : ℕ) : List ℕ := levels (n/s) (n-s) (s-n%s) (n%s)

theorem by_levels {L : List ℕ} {a : ℕ}
    (h : ∀ b ∈ L, b = 0 ∨ b = a ∨ b = a+1) :
    ∃ z k l, L.Perm (levels a z k l) := by
  induction L with
  | nil => exact ⟨0,0,0,List.Perm.refl _⟩
  | cons b tail ih =>
    obtain ⟨z,k,l,p⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rcases h b (by simp) with rfl|rfl|rfl
    · exact ⟨z+1,k,l,p.cons _⟩
    · refine ⟨z,k+1,l,(p.cons _).trans ?_⟩
      simp only [levels,List.replicate_succ,List.cons_append]
      exact List.perm_middle.symm
    · refine ⟨z,k,l+1,(p.cons _).trans ?_⟩
      simp only [levels,List.replicate_succ,← List.append_assoc]
      exact List.perm_middle.symm

theorem levels_sizes {n a z k l : ℕ} {L : List ℕ}
    (ha : 0 < a) (hm : a ∈ L) (p : L.Perm (levels a z k l))
    (hl : L.length = n) (hs : L.sum = n) :
    ∃ s, 0 < s ∧ s ≤ n ∧ L.Perm (balanced n s) := by
  have hk : 0 < k := by
    have he := p.mem_iff.mp hm
    by_contra! hz
    have h0 : k = 0 := by omega
    simp [levels,h0,List.mem_replicate,ha.ne'] at he
  have len := p.length_eq
  have sm := p.sum_eq
  simp [levels,hl] at len
  simp [levels,hs,List.sum_replicate] at sm
  have eq : n = a * (k+l) + l := by rw [sm]; ring
  have hd : n / (k+l) = a :=
    Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
  have hr : n % (k+l) = l := by
    rw [Nat.mod_eq_sub_mul_div,hd,mul_comm (k+l)]
    omega
  refine ⟨k+l,by omega,by omega,?_⟩
  unfold balanced
  rw [hd, hr,show n-(k+l) = z by omega,show k+l-l = k by omega]
  exact p

theorem smooth_shape {n : ℕ} {L : List ℕ} (hn : 0 < n) (hl : L.length = n)
    (hs : L.sum = n) (hb : smooth L) :
    ∃ s, 0 < s ∧ s ≤ n ∧ L.Perm (balanced n s) := by
  have hpos : ∃ a : ℕ, a ∈ L ∧ 0 < a := by
    by_contra! he
    have hz : L.sum = 0 := by
      clear hs hl hb
      induction L with
      | nil => rfl
      | cons a l ih =>
        rw [List.sum_cons, Nat.eq_zero_of_le_zero (he a (by simp)),zero_add]
        exact ih (fun t ht => he _ (List.mem_cons_of_mem _ ht))
    omega
  let a := Nat.find hpos
  have ha : a ∈ L ∧ 0 < a := Nat.find_spec hpos
  have step (b : ℕ) (hm : b ∈ L) : b = 0 ∨ b = a ∨ b = a+1 := by
    by_cases h : b = 0
    · exact Or.inl h
    have hle : a ≤ b := Nat.find_min' hpos ⟨hm,Nat.pos_of_ne_zero h⟩
    have ht := hb _ ha.1 _ hm ha.2
    omega
  obtain ⟨z,k,l,p⟩ := by_levels step
  exact levels_sizes ha.2 ha.1 p hl hs

theorem pair_exists {L : List ℕ} (h : ¬smooth L) :
    ∃ a b : ℕ, ∃ t : List ℕ, 0 < a ∧ a+2 ≤ b ∧ L.Perm (a :: b :: t) := by
  unfold smooth at h
  push Not at h
  obtain ⟨a,ha,b,hb,hp,hg⟩ := h
  have hn : b ≠ a := by omega
  have hy := List.perm_cons_erase ((List.mem_erase_of_ne hn).mpr hb)
  exact ⟨a,b,_,hp,by omega,(List.perm_cons_erase ha).trans (hy.cons _)⟩

end LeapsInBounds.Proofs.Third
