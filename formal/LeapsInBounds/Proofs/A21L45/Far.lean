import LeapsInBounds.Proofs.A21L45.Incidence
namespace A21L45
open Finset
set_option maxHeartbeats 2000000
variable {x : Code} {i j : R}

def same (x : Code) (i j : R) := univ.filter fun k => x i k = x j k

theorem same_size (x : Code) (i j : R) : ((same x i j).card : ℤ) = 21-D x i j := by
  have h (a b : Bool) : (if a=b then (1:ℤ) else 0) = 1-bit (a ^^ b) := by cases a <;> cases b <;> decide
  unfold same D dist; rw [← sum_boole]; simp [h,sum_sub_distrib]

theorem enough (g : Good x) (q : Finset J) (nq : q.card = 3) (S : Finset R)
    (fixed : ∀ a ∈ S, ∀ b ∈ S, ∀ k ∈ q, x a k = x b k) : (S.card : ℤ) ≤ 10 := by
  by_contra h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 11 ≤ S.card by omega)
  let u := fun j => ∑ a ∈ T, X x a j
  have upper : ∑ j, u j ^ 2 ≤ 341 := by
    simp only [u,sq,sum_mul_sum]; rw [sum_comm]
    have hh (a : R) (ha : a ∈ T) : ∑ j, ∑ b ∈ T, X x a j * X x b j ≤ 31 := by
      rw [sum_comm]
      calc
        _ ≤ ∑ b ∈ T, (1 + if a=b then (20:ℤ) else 0) := by
          apply sum_le_sum; intro b _; change dot x a b ≤ _; rw [dot_dist]; split
          · subst b; rw [Dself]; omega
          · rename_i ne; have := (g a b ne).1; omega
        _ = 31 := by simp [sum_add_distrib,ha,sz]
    exact (sum_le_sum hh).trans (by simp [sz])
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have col (j : J) (m : j ∈ q) : (121:ℤ) ≤ u j ^ 2 := by
    have id : u j = ∑ _ ∈ T, sg (x a j) := by
      apply sum_congr rfl; intro b hb; unfold X; rw [fixed b (sub hb) a (sub ha) j m]
    rw [id]; cases e : x a j <;> norm_num [sz,sg,bit]
  have hh := sum_le_sum col
  have k := sum_le_sum_of_subset_of_nonneg (f := fun j => u j ^ 2) (subset_univ q) (fun j _ _ => sq_nonneg _)
  simp [nq] at hh; omega

theorem pair_identity (x : Code) (i j a : R) :
    D x i a + D x j a = D x i j + 2*(∑ k ∈ same x i j, bit (x i k ^^ x a k)) := by
  unfold D dist same; rw [sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro k _; cases x i k <;> cases x j k <;> cases x a k <;> decide

theorem at18 (g : Good x) (e : D x i j = 18) :
    4 ≤ deg x 12 i + deg x 12 j ∧ deg x 14 i + deg x 14 j ≤ 10 := by
  have sz : (same x i j).card = 3 := by have := same_size x i j; omega
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp sz
  let w := fun (r : J) (v : R) => x i r ^^ x v r
  let I := fun (p q r : Bool) (v : R) => if w a v = p ∧ w b v = q ∧ w c v = r then (1:ℤ) else 0
  have bound (p q r : Bool) : ∑ v, I p q r v ≤ 10 := by
    unfold I; rw [sum_boole]; apply enough g _ sz
    intro u hu v hv z hz; rw [eq] at hz
    obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hu).2
    obtain ⟨ka,kb,kc⟩ := (mem_filter.mp hv).2
    simp only [mem_insert,mem_singleton] at hz
    have cancel (k : J) (he : w k u = w k v) : x u k = x v k := by
      unfold w at he; cases h : x i k <;> simp [h] at he <;> exact he
    rcases hz with h|h|h
    · subst z; exact cancel a (ha.trans ka.symm)
    · subst z; exact cancel b (hb.trans kb.symm)
    · subst z; exact cancel c (hc.trans kc.symm)
  have local18 (u v : ℤ) (p q r : Bool) (hu : 10 ≤ u ∧ u%2=0) (hv : 10 ≤ v ∧ v%2=0)
      (h : u+v = 18+2*(bit p+(bit q+bit r))) :
      (if u=14 then (1:ℤ) else 0) + (if v=14 then 1 else 0) ≤ (if p=true ∧ q=true ∧ r=true then 1 else 0) ∧
      1 ≤ (if u=12 then (1:ℤ) else 0) + (if v=12 then 1 else 0) +
        (if p=true ∧ q=true ∧ r=true then 1 else 0) + (if p=true ∧ q=false ∧ r=false then 1 else 0) +
        (if p=false ∧ q=true ∧ r=false then 1 else 0) + (if p=false ∧ q=false ∧ r=true then 1 else 0) := by
    cases p <;> cases q <;> cases r <;> simp [bit] at h ⊢ <;> split_ifs <;> omega
  have rows (v : R) : E x 14 i v + E x 14 j v ≤ I true true true v ∧
      1 ≤ (if i=v then (1:ℤ) else 0) + (if j=v then 1 else 0) + E x 12 i v + E x 12 j v +
        I true true true v + I true false false v + I false true false v + I false false true v := by
    have ne : i ≠ j := by rintro rfl; rw [Dself] at e; omega
    by_cases u : i=v
    · subst v; unfold I E; rw [Dsymm x j i]; simp [Dself,e,Ne.symm ne,w]
    by_cases z : j=v
    · subst v; unfold I E; simp [Dself,e,ne,w]; split_ifs <;> omega
    have h := pair_identity x i j v
    rw [e,eq] at h
    simp only [sum_insert (show a ∉ ({b,c} : Finset J) by simp [ab,ac]),sum_insert (show b ∉ ({c} : Finset J) by simp [bc]),sum_singleton] at h
    change D x i v + D x j v = 18+2*(bit (w a v)+(bit (w b v)+bit (w c v))) at h
    rw [ite_eq_right u,ite_eq_right z,zero_add,zero_add]
    exact local18 _ _ _ _ _ (g i v u) (g j v z) h
  have k := sum_le_sum (s := univ) (fun v _ => (rows v).1)
  have l := sum_le_sum (s := univ) (fun v _ => (rows v).2)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at k l
  have := bound true true true; have := bound true false false
  have := bound false true false; have := bound false false true
  unfold deg; omega

theorem at20 (g : Good x) (e : D x i j = 20) :
    deg x 14 i + deg x 14 j = 0 ∧ ∀ u, Profile.FarCost (A x) u → u ≤ deg x 12 i + deg x 12 j := by
  have sz : (same x i j).card = 1 := by have := same_size x i j; omega
  obtain ⟨a,eq⟩ := card_eq_one.mp sz
  have bit_eq : x i a = x j a := (mem_filter.mp (show a ∈ same x i j by simp [eq])).2
  have z (v : R) : E x 14 i v + E x 14 j v = 0 ∧ E x 12 i v + E x 12 j v = bit (x i a ^^ x v a) := by
    by_cases u : i=v
    · subst v; unfold E; rw [Dsymm x j i]; simp [Dself,e,bit]
    by_cases w : j=v
    · subst v; simp [E,Dself,e,bit,bit_eq]
    have h := pair_identity x i j v; rw [e,eq,sum_singleton] at h
    have := g i v u; have := g j v w; have := bit_bounds (x i a ^^ x v a)
    unfold E; split_ifs <;> omega
  constructor
  · unfold deg; rw [← sum_add_distrib]; exact sum_eq_zero fun v _ => (z v).1
  intro u hu; unfold deg; rw [← sum_add_distrib]; simp_rw [fun v => (z v).2]
  apply hu
  · have hh : (s x a)^2 ≤ A x := single_le_sum (f := fun j => (s x j)^2) (fun j _ => sq_nonneg _) (mem_univ a)
    have id (p q : Bool) : 1-2*bit (p ^^ q) = sg p * sg q := by cases p <;> cases q <;> decide
    have l : 46-2*(∑ v, bit (x i a ^^ x v a)) = sg (x i a) * s x a := by
      calc
        _ = ∑ v, (1-2*bit (x i a ^^ x v a)) := by simp [sum_sub_distrib,← mul_sum]
        _ = _ := by simp only [id,← mul_sum,s,X]
    rw [l,mul_pow,show sg (x i a)^2 = 1 by cases x i a <;> decide,one_mul]; exact hh
  · exact sum_nonneg fun v _ => (bit_bounds _).1

theorem farFacts (g : Good x) : Far x := ⟨fun _ _ => at18 g, fun _ _ => at20 g⟩
end A21L45