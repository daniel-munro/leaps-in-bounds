module
public import LeapsInBounds.Proofs.ThirdBoost

/-!
If no improvement is possible, neighbours at entry 3 are twins.
This gives a partition, possibly with unused labels. A finite maximization
is sufficient because none of the improvements introduces any entry except 3.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℝ} {S : Set ℝ} {A : Matrix I I ℝ}

def Pattern (n : ℝ) (A : Matrix I I ℝ) : Prop :=
  ∃ f : I → I, ∀ i j, A i j = (if i = j then n - 3 else 0) +
    (if f i = f j then 4 else 0) - 1

theorem no_flaw (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) = n)
    (h : Good n S A) (hno : ¬Boost n S I A.det) (i j : I) (hij : i ≠ j) :
    ¬(A i j ≤ -5 ∨ 5 ≤ A i j ∨ (A i j = 3 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ (A i k - A j k)^2 = 16)) := by
  let J := {t // t ≠ i}
  let j' : J := ⟨j,hij.symm⟩
  let K := {t // t ≠ j'}
  let e : (Fin 2 ⊕ K) ≃ I := (duo K).symm.trans
    (((Equiv.refl Unit).sumCongr (pivot j')).trans (pivot i))
  have e0 : e (.inl 0) = i := rfl
  have e1 : e (.inl 1) = j := rfl
  have ep : ((Fintype.card (Unit ⊕ K)) : ℝ) ≤ n := by
    have eq := Fintype.card_congr e
    rw [← hd]
    norm_cast
    rw [← eq, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  have hg := h.sub e.injective
  have hp := peel_pair hg
  have hf : flaw ((A.submatrix e e) (.inl 0) (.inl 1))
      (fun k => (A.submatrix e e) (.inl 0) (.inr k))
      (fun k => (A.submatrix e e) (.inl 1) (.inr k)) →
      Boost n S I A.det := by
    intro bad
    have he := hp ▸ hg
    have hv := (boost_pair hn hs ep he bad).sub e.symm
    rw [← hp, det_submatrix_equiv_self] at hv
    exact hv
  intro bad
  apply hno
  apply hf
  simp only [flaw,submatrix_apply,e0,e1]
  rcases bad with hl|hl|⟨hl,k,ki,kj,ek⟩
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · let t : K := ⟨⟨k,ki⟩,fun he => kj (congrArg Subtype.val he)⟩
    exact Or.inr (Or.inr ⟨hl,t,ek⟩)

theorem pattern_of_no_boost (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) = n)
    (h : Good n S A) (hno : ¬Boost n S I A.det) : Pattern n A := by
  have nf := no_flaw hn hs hd h hno
  have small (i j : I) (ne : i ≠ j) : A i j = -1 ∨ A i j = 3 := by
    rcases (h.entry i j ne).2 with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact (nf i j ne (Or.inl e)).elim
    · exact (nf i j ne (Or.inr (Or.inl e))).elim
  let R (i j : I) : Prop := i = j ∨ A i j = 3
  have rs {i j : I} (hr : R i j) : R j i := by
    rcases hr with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr ((h.symm i j).trans eq)
  have rt {i j k : I} (hij : R i j) (hjk : R j k) : R i k := by
    by_cases hi : i = j
    · exact hi.symm ▸ hjk
    by_cases hj : j = k
    · exact hj ▸ hij
    by_cases hk : i = k
    · exact Or.inl hk
    rcases small i k hk with he|he
    · have h1 := Or.resolve_left hij hi
      have h2 := Or.resolve_left hjk hj
      exact (nf i j hi (Or.inr (Or.inr ⟨h1,k,Ne.symm hk,Ne.symm hj,by rw [he,h2]; norm_num⟩))).elim
    · exact Or.inr he
  let C (i : I) : Set I := {j | R i j}
  have hC (i : I) : (C i).Nonempty := ⟨i,Or.inl rfl⟩
  let f (i : I) := (hC i).some
  have hf (i : I) : R i (f i) := (hC i).some_mem
  have classify (i j : I) : f i = f j ↔ R i j := by
    constructor
    · intro eq
      have hi := hf i
      rw [eq] at hi
      exact rt hi (rs (hf j))
    · intro hr
      have eq : C i = C j := Set.ext fun _ =>
        ⟨fun h' => rt (rs hr) h',fun h' => rt hr h'⟩
      unfold f Set.Nonempty.some
      congr 1
      rw [eq]
  refine ⟨f,fun i j => ?_⟩
  by_cases eq : i = j
  · subst j
    simp [h.diag]
    ring
  rcases small i j eq with he|he
  · have ne : f i ≠ f j := fun hh => by
      have := Or.resolve_left ((classify i j).mp hh) eq
      linarith
    simp [eq,ne,he]
  · have hf' : f i = f j := (classify i j).mpr (Or.inr he)
    norm_num [he,eq,hf']

theorem max_pattern (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) = n)
    (hsf : S.Finite) (h : Good n S A) :
    ∃ C : Matrix I I ℝ, Pattern n C ∧ A.det ≤ C.det := by
  classical
  let T : Set ℝ := insert n S
  have ht : T.Finite := hsf.insert n
  have hfin : {C : Matrix I I ℝ | Good n S C}.Finite := by
    have hw : {f : I → ℝ | ∀ i, f i ∈ T}.Finite := Set.Finite.pi' fun _ => ht
    have hy : {f : I → I → ℝ | ∀ i j, f i j ∈ T}.Finite :=
      Set.Finite.pi' (t := fun _ => {f : I → ℝ | ∀ i, f i ∈ T}) fun _ => hw
    apply (hy.image (Matrix.of : (I → I → ℝ) → Matrix I I ℝ)).subset
    intro C hc
    change Good n S C at hc
    refine ⟨fun i j => C i j,?_,rfl⟩
    intro i j
    by_cases he : i = j
    · simp [he,T,hc.diag]
    · exact Set.mem_insert_of_mem _ (hc.entry i j he).1
  obtain ⟨C,hC,hmax⟩ := hfin.toFinset.exists_max_image Matrix.det
    ⟨A,hfin.mem_toFinset.mpr h⟩
  have hg : Good n S C := hfin.mem_toFinset.mp hC
  refine ⟨C,pattern_of_no_boost hn hs hd hg ?_,hmax _ (hfin.mem_toFinset.mpr h)⟩
  rintro ⟨D,hD,hb⟩
  have ha := hmax D (hfin.mem_toFinset.mpr hD)
  have hp : 0 < n := by linarith
  have hi := mul_le_mul_of_nonneg_left ha (show 0 ≤ n^3 by positivity)
  linarith [hg.pd.det_pos]

end LeapsInBounds.Proofs.Third
