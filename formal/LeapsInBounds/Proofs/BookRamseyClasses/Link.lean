module
public import LeapsInBounds.Proofs.BookRamseyClasses.Walk
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover
@[expose] public section
open Finset LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamseyClasses
set_option maxRecDepth 100000
variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool)
def form (a : Vec) {t : ℕ} (ψ : Fin t → V) : ℤ := a 0 + ∑ w ∈ out ψ, a (blk c adj ψ w + 1)
def polyOf (items : List Tri) : Poly :=
  { q0 := qform items 0 0
    q1 := fun e => qform items 0 (e + 1) + qform items (e + 1) 0 + qform items (e + 1) (e + 1)
    q2 := fun e e' => qform items (e + 1) (e' + 1) }
theorem polyOf_cons (q : Tri) (items : List Tri) {t : ℕ} (ψ : Fin t → V) :
    (polyOf (q :: items)).val c adj ψ
      = q.y * form c adj q.a ψ * form c adj q.b ψ + (polyOf items).val c adj ψ := by
  set a := q.a with ha
  set b := q.b with hb
  set y := q.y with hy
  have e0 : ∀ i j, qform (q :: items) i j = y * a i * b j + qform items i j := fun i j => rfl
  have key : y * form c adj a ψ * form c adj b ψ
      = y * a 0 * b 0
        + (∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
            + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1)))
        + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
            y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
    have sq : ∀ f g : V → ℤ, (∑ w ∈ out ψ, f w) * (∑ w ∈ out ψ, g w)
        = (∑ w ∈ out ψ, f w * g w) + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w, f w * g w' := by
      intro f g
      rw [sum_mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w hw => (add_sum_erase _ (fun w' => f w * g w') hw).symm
    have s := sq (fun w => a (blk c adj ψ w + 1)) (fun w => b (blk c adj ψ w + 1))
    have e1 : ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1)
        = y * ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w' _ => by ring
    have e2 : ∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
          + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1))
        = y * a 0 * (∑ w ∈ out ψ, b (blk c adj ψ w + 1))
          + y * b 0 * (∑ w ∈ out ψ, a (blk c adj ψ w + 1))
          + y * ∑ w ∈ out ψ, a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [e1, e2]
    unfold form
    linear_combination y * s
  rw [key]
  unfold polyOf Poly.val
  dsimp only
  simp only [e0, sum_add_distrib]
  ring
theorem polyOf_nonneg (items : List Tri) {t : ℕ} (ψ : Fin t → V)
    (h : ∀ q ∈ items, 0 ≤ q.y * form c adj q.a ψ * form c adj q.b ψ) :
    0 ≤ (polyOf items).val c adj ψ := by
  induction items with
  | nil => simp [polyOf, qform, Poly.val]
  | cons q items ih =>
    rw [polyOf_cons]
    exact add_nonneg (h q (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
def blocks (z : ℕ) (C : Case) : List Block :=
  (List.range (z - 1)).flatMap fun t =>
    (List.range (2 ^ tri t)).map fun s => ⟨t, s, polyOf (C.items t s)⟩
theorem value_blocks (z : ℕ) (C : Case) (H : ℕ) : value z C.M (blocks z C) H = valueQ z C H := by
  have level : ∀ t, (((List.range (2 ^ tri t)).map fun s =>
        (⟨t, s, polyOf (C.items t s)⟩ : Block)).map fun B => B.value z C.M H).sum
      = ((phisL z t).map (tv z C C.M H t)).sum := by
    intro t
    simp only [Function.comp_def, List.map_map, Block.value]
    rw [sum_swap, ← phisL_eq z t, List.map_map]
    congr 1
    refine List.map_congr_left fun φ _ => ?_
    simp only [Function.comp_apply]
    rw [sum_range_single _ _ (sub_lt t _ H) (fun s =>
      alpha0 C.M t * (polyOf (C.items t s)).q0
        + alpha1 z C.M t * (∑ a ∈ out φ, (polyOf (C.items t s)).q1 (extH t φ a H))
        + alpha2 z C.M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            (polyOf (C.items t s)).q2 (extH t φ a H) (extH t φ b H))),
      sub_eq_codeL]
    unfold tv termQ polyOf
    dsimp only
    simp only [extH_eq]
    congr 1
    · congr 2
      rw [sum_out φ (fun a => qform (C.items t (codeL H (toL φ) [] 0)) 0 (extL H (toL φ) a + 1)
          + qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1) 0
          + qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1)
              (extL H (toL φ) a + 1)), List.map_map]
      rfl
    · congr 1
      rw [← pairs_eq (fun e e' => qform (C.items t (codeL H (toL φ) [] 0)) (e + 1) (e' + 1))
        (extL H (toL φ)) _ (nodup_restL z (toL φ)), ← sum_out φ (fun a => ((restL z (toL φ)).map
          fun b => if b = a then 0 else
            qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1)
              (extL H (toL φ) b + 1)).sum)]
      exact sum_congr rfl fun a ha => sum_out_erase φ a ha (fun b =>
        qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a.val + 1) (extL H (toL φ) b + 1))
  unfold value blocks valueQ
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => level t
def Excluded (z : ℕ) (C : Case) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool),
    (∀ x y, adj x y = adj y x) → Fintype.card V = C.M →
    (univ.filter fun x => c x = true).card = C.k →
    (∀ t, t + 2 ≤ z → ∀ ψ : Fin t → V, Function.Injective ψ → ∀ q ∈ C.items t (code c adj t ψ),
      0 ≤ q.y * form c adj q.a ψ * form c adj q.b ψ) → False
theorem excluded {z : ℕ} (hz : z ≤ 6) (m : Moves z) (reps : List ℕ) (f : full z reps = true)
    (C : Case) (ok : ∀ H ∈ reps, valueQ z C H ≤ C.bnd.getD (redsL z H) 0)
    (neg : cb C.k (C.M : ℤ) z (fun i => C.bnd.getD i 0) < 0) : Excluded z C := by
  intro V _ _ c adj hsym hM hk nn
  have mem : ∀ B ∈ blocks z C, B.t + 2 ≤ z ∧ ∃ s, B = ⟨B.t, s, polyOf (C.items B.t s)⟩ := by
    intro B hB
    obtain ⟨t, ht, hB⟩ := List.mem_flatMap.mp hB
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
    have := List.mem_range.mp ht
    exact ⟨show t + 2 ≤ z by omega, s, rfl⟩
  refine contradiction_k c adj hsym hz (blocks z C) (fun B hB => (mem B hB).1) ?_
    (fun i => C.bnd.getD i 0) ?_ ?_
  · intro B hB
    obtain ⟨ht, s, e⟩ := mem B hB
    rw [e]
    refine sum_nonneg fun ψ hψ => ?_
    dsimp only
    split
    · next h =>
      refine polyOf_nonneg c adj _ ψ fun q hq => ?_
      exact nn B.t ht ψ (mem_inj.mp hψ) q (h ▸ hq)
    · exact le_refl _
  · intro g _
    obtain ⟨σ, hσ, mem⟩ := cover_of m reps f c adj hsym g
    have bij := Finite.injective_iff_bijective.mp hσ
    have same := value_perm c adj hsym C.M (blocks z C) g (Equiv.ofBijective σ bij)
    have cnt : redsH z (code c adj z (g ∘ σ)) = redsH z (code c adj z g) := by
      rw [redsH_code c adj hsym, redsH_code c adj hsym]
      unfold reds
      refine card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨mem_univ _, hi.2⟩
      · intro a _ b _ h
        exact hσ h
      · intro b hb
        obtain ⟨a, rfl⟩ := bij.2 b
        rw [mem_filter] at hb
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩
    have e : ⇑(Equiv.ofBijective σ bij) = σ := rfl
    rw [e] at same
    rw [hM, ← same, ← cnt, redsH_eq, value_blocks]
    exact ok _ mem
  · rw [hk, hM]
    exact neg
theorem excluded_of_packed {z : ℕ} (hz : 2 ≤ z) (hz6 : z ≤ 6) (m : Moves z) (reps : List ℕ)
    (f : full z reps = true) (B M : ℕ) (hS : shiftTot z ≤ 3000) (hB : 33 ≤ B) (cs : List Case)
    (hcs : cs.length ≤ 64) (ok : cs.all (caseOk z B M) = true) (k n : ℕ)
    (h : ∀ j < n, packedOk z B M cs ((reps.drop (k * j)).take k) = true)
    (big : reps.length ≤ k * n) (C : Case) (hC : C ∈ cs)
    (neg : cb C.k (C.M : ℤ) z (fun i => C.bnd.getD i 0) < 0) : Excluded z C := by
  refine excluded hz6 m reps f C (fun H hH => ?_) neg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hH
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have dm := Nat.div_add_mod i k
  have md := Nat.mod_lt i kpos
  have jlt : i / k < n := by
    rw [Nat.div_lt_iff_lt_mul kpos, Nat.mul_comm]
    omega
  refine repsOk_of_packed z B M hz hS hB cs hcs ok _ (h (i / k) jlt) C hC _ ?_
  rw [List.mem_iff_getElem]
  have len : i % k < ((reps.drop (k * (i / k))).take k).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i % k, len, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  congr 1
theorem shift5 : shiftTot 5 ≤ 3000 := by decide +kernel
theorem shift6 : shiftTot 6 ≤ 3000 := by decide +kernel
end LeapsInBounds.Proofs.BookRamseyClasses
