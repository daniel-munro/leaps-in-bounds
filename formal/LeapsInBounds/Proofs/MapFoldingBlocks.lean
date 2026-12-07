module

public import LeapsInBounds.Statements.Folding
public import LeapsInBounds.Proofs.MapFoldingTranspose
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingBlocks

open Folding

/-! ## Step 1: Sub-rectangle cell embedding and order-preserving rank map -/

/-- Embed the cells of an `r × s` sub-rectangle at offset `(r0, c0)` into an `m × n` map. -/
def embedCell {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n) :
    Fin r × Fin s ↪ Fin m × Fin n where
  toFun p := (⟨r0 + p.1.val, by omega⟩, ⟨c0 + p.2.val, by omega⟩)
  inj' p q h := by
    have h1 : r0 + p.1.val = r0 + q.1.val := congrArg (fun x => x.1.val) h
    have h2 : c0 + p.2.val = c0 + q.2.val := congrArg (fun x => x.2.val) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The set of levels occupied by the cells of the sub-rectangle. -/
def blockLevels {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) : Finset (Fin (m * n)) :=
  Finset.univ.image (fun p => ℓ (embedCell r0 c0 hr hc p))

theorem card_blockLevels {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) :
    (blockLevels r0 c0 hr hc ℓ).card = r * s := by
  unfold blockLevels
  have hinj : Function.Injective (fun p => ℓ (embedCell r0 c0 hr hc p)) :=
    ℓ.injective.comp (embedCell r0 c0 hr hc).injective
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- The strictly monotone equivalence from `Fin (r * s)` to the block's level set. -/
noncomputable def levelOrderIso {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) :
    Fin (r * s) ≃o blockLevels r0 c0 hr hc ℓ :=
  (blockLevels r0 c0 hr hc ℓ).orderIsoOfFin (card_blockLevels r0 c0 hr hc ℓ)

/-- Restrict a map folding to a sub-rectangle by ranking its cells' levels in `Fin (r * s)`. -/
noncomputable def restrictEquiv {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) : Fin r × Fin s ≃ Fin (r * s) :=
  let e1 : Fin r × Fin s ≃ blockLevels r0 c0 hr hc ℓ :=
    Equiv.ofBijective
      (fun p => ⟨ℓ (embedCell r0 c0 hr hc p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
      ⟨fun p q h => (embedCell r0 c0 hr hc).injective (ℓ.injective (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
         exact ⟨p, rfl⟩⟩
  e1.trans (levelOrderIso r0 c0 hr hc ℓ).symm.toEquiv

theorem levelOrderIso_restrictEquiv {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) (p : Fin r × Fin s) :
    ((levelOrderIso r0 c0 hr hc ℓ) (restrictEquiv r0 c0 hr hc ℓ p)).val =
      ℓ (embedCell r0 c0 hr hc p) := by
  simp [restrictEquiv]
  rfl

/-! ## Step 2: Parity preservation and `Cross` preservation under strictly monotone maps -/

theorem parity_add_iff (k a b : ℕ) : (k + a) % 2 = (k + b) % 2 ↔ a % 2 = b % 2 := by
  omega

theorem cross_strictMono_iff {f : ℕ → ℕ} (hf : StrictMono f) (a b c d : ℕ) :
    Cross (f a) (f b) (f c) (f d) ↔ Cross a b c d := by
  unfold Cross
  rw [← hf.monotone.map_min, ← hf.monotone.map_min, ← hf.monotone.map_max, ← hf.monotone.map_max]
  simp only [hf.lt_iff_lt]

theorem cross_restrict_iff {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    (ℓ : Fin m × Fin n ≃ Fin (m * n)) (a b c d : Fin r × Fin s) :
    Cross (restrictEquiv r0 c0 hr hc ℓ a).val (restrictEquiv r0 c0 hr hc ℓ b).val
          (restrictEquiv r0 c0 hr hc ℓ c).val (restrictEquiv r0 c0 hr hc ℓ d).val ↔
    Cross (ℓ (embedCell r0 c0 hr hc a)).val (ℓ (embedCell r0 c0 hr hc b)).val
          (ℓ (embedCell r0 c0 hr hc c)).val (ℓ (embedCell r0 c0 hr hc d)).val := by
  let g : Fin (r * s) → Fin (m * n) := fun x => (levelOrderIso r0 c0 hr hc ℓ x).val
  have hg : StrictMono g := fun x y hxy => (levelOrderIso r0 c0 hr hc ℓ).strictMono hxy
  have hval : ∀ p, (ℓ (embedCell r0 c0 hr hc p)).val = (g (restrictEquiv r0 c0 hr hc ℓ p)).val :=
    fun p => congrArg Fin.val (levelOrderIso_restrictEquiv r0 c0 hr hc ℓ p).symm
  rw [hval a, hval b, hval c, hval d]
  unfold Cross
  have hlt : ∀ x y : Fin (r * s), (g x).val < (g y).val ↔ x.val < y.val := fun x y => by
    change g x < g y ↔ x < y
    exact hg.lt_iff_lt
  have hle : ∀ x y : Fin (r * s), (g x).val ≤ (g y).val ↔ x.val ≤ y.val := fun x y => by
    change g x ≤ g y ↔ x ≤ y
    exact hg.le_iff_le
  have hmin : ∀ x y : Fin (r * s), min (g x).val (g y).val = (g (min x y)).val := fun x y => by
    by_cases h : x ≤ y
    · rw [min_eq_left h, min_eq_left ((hle x y).mpr h)]
    · have h' : y ≤ x := le_of_not_ge h
      rw [min_eq_right h', min_eq_right ((hle y x).mpr h')]
  have hmax : ∀ x y : Fin (r * s), max (g x).val (g y).val = (g (max x y)).val := fun x y => by
    by_cases h : x ≤ y
    · rw [max_eq_right h, max_eq_right ((hle x y).mpr h)]
    · have h' : y ≤ x := le_of_not_ge h
      rw [max_eq_left h', max_eq_left ((hle y x).mpr h')]
  have hmin' : ∀ x y : Fin (r * s), min x.val y.val = (min x y).val := fun x y => by
    by_cases h : x ≤ y
    · rw [min_eq_left h, min_eq_left (show x.val ≤ y.val from h)]
    · have h' : y ≤ x := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (show y.val ≤ x.val from h')]
  have hmax' : ∀ x y : Fin (r * s), max x.val y.val = (max x y).val := fun x y => by
    by_cases h : x ≤ y
    · rw [max_eq_right h, max_eq_right (show x.val ≤ y.val from h)]
    · have h' : y ≤ x := le_of_not_ge h
      rw [max_eq_left h', max_eq_left (show y.val ≤ x.val from h')]
  simp only [hmin, hmax, hmin', hmax', hlt]

/-! ## Step 3: Restriction preserves `IsFolding` -/

theorem isFolding_restrict {m n r s : ℕ} (r0 c0 : ℕ) (hr : r0 + r ≤ m) (hc : c0 + s ≤ n)
    {ℓ : Fin m × Fin n ≃ Fin (m * n)} (hℓ : IsFolding ℓ) :
    IsFolding (restrictEquiv r0 c0 hr hc ℓ) := by
  constructor
  · intro a b c d hab hcol hcd hcol' hpar hcross
    have hcross' := (cross_restrict_iff r0 c0 hr hc ℓ a b c d).mp hcross
    exact hℓ.1 (embedCell r0 c0 hr hc a) (embedCell r0 c0 hr hc b)
      (embedCell r0 c0 hr hc c) (embedCell r0 c0 hr hc d)
      (by show r0 + b.1.val = r0 + a.1.val + 1; omega)
      (by show (⟨c0 + b.2.val, _⟩ : Fin n) = ⟨c0 + a.2.val, _⟩; exact Fin.ext (by simp [hcol]))
      (by show r0 + d.1.val = r0 + c.1.val + 1; omega)
      (by show (⟨c0 + d.2.val, _⟩ : Fin n) = ⟨c0 + c.2.val, _⟩; exact Fin.ext (by simp [hcol']))
      (by show (r0 + a.1.val) % 2 = (r0 + c.1.val) % 2; exact (parity_add_iff r0 a.1.val c.1.val).mpr hpar)
      hcross'
  · intro a b c d hab hrow hcd hrow' hpar hcross
    have hcross' := (cross_restrict_iff r0 c0 hr hc ℓ a b c d).mp hcross
    exact hℓ.2 (embedCell r0 c0 hr hc a) (embedCell r0 c0 hr hc b)
      (embedCell r0 c0 hr hc c) (embedCell r0 c0 hr hc d)
      (by show c0 + b.2.val = c0 + a.2.val + 1; omega)
      (by show (⟨r0 + b.1.val, _⟩ : Fin m) = ⟨r0 + a.1.val, _⟩; exact Fin.ext (by simp [hrow]))
      (by show c0 + d.2.val = c0 + c.2.val + 1; omega)
      (by show (⟨r0 + d.1.val, _⟩ : Fin m) = ⟨r0 + c.1.val, _⟩; exact Fin.ext (by simp [hrow']))
      (by show (c0 + a.2.val) % 2 = (c0 + c.2.val) % 2; exact (parity_add_iff c0 a.2.val c.2.val).mpr hpar)
      hcross'

/-! ## Step 4: Horizontal and vertical binary-split counting inequalities -/

private theorem orderIsoOfFin_val_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {S T : Finset α} (hST : S = T) (hS : S.card = k) (hT : T.card = k) (i : Fin k) :
    (S.orderIsoOfFin hS i).val = (T.orderIsoOfFin hT i).val := by
  subst hST
  rfl

private theorem blockLevels_second_eq_compl {m₁ m₂ n : ℕ}
    (hr₁ : 0 + m₁ ≤ m₁ + m₂) (hr₂ : m₁ + m₂ ≤ m₁ + m₂) (hc : 0 + n ≤ n)
    (ℓ : Fin (m₁ + m₂) × Fin n ≃ Fin ((m₁ + m₂) * n)) :
    blockLevels m₁ 0 hr₂ hc ℓ = (blockLevels 0 0 hr₁ hc ℓ)ᶜ := by
  ext y
  simp only [Finset.mem_compl, blockLevels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩ ⟨p, hp⟩
    have hcell := ℓ.injective hp
    have hrow : 0 + p.1.val = m₁ + q.1.val := congrArg (fun x => x.1.val) hcell
    omega
  · intro hnot
    let p := ℓ.symm y
    have hrow_ge : m₁ ≤ p.1.val := by
      by_contra hlt
      push Not at hlt
      apply hnot
      refine ⟨(⟨p.1.val, hlt⟩, p.2), ?_⟩
      have hemb : embedCell 0 0 hr₁ hc (⟨p.1.val, hlt⟩, p.2) = p :=
        Prod.ext (Fin.ext (by simp [embedCell])) (Fin.ext (by simp [embedCell]))
      rw [hemb, Equiv.apply_symm_apply]
    refine ⟨(⟨p.1.val - m₁, by omega⟩, p.2), ?_⟩
    have hemb : embedCell m₁ 0 hr₂ hc (⟨p.1.val - m₁, by omega⟩, p.2) = p :=
      Prod.ext (Fin.ext (by simp [embedCell]; omega)) (Fin.ext (by simp [embedCell]))
    rw [hemb, Equiv.apply_symm_apply]

private theorem nat_card_finset_card_eq (N k : ℕ) :
    Nat.card {S : Finset (Fin N) // S.card = k} = Nat.choose N k := by
  have e : {S : Finset (Fin N) // S.card = k} ≃
      ↥((Finset.univ : Finset (Fin N)).powersetCard k) :=
    { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
      invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_fin]

/-- Horizontal binary split: splitting `m₁ + m₂` rows into `m₁` rows and `m₂` rows. -/
theorem count_hsplit (m₁ m₂ n : ℕ) :
    count (m₁ + m₂) n ≤ Nat.choose ((m₁ + m₂) * n) (m₁ * n) * count m₁ n * count m₂ n := by
  have hr₁ : 0 + m₁ ≤ m₁ + m₂ := by omega
  have hr₂ : m₁ + m₂ ≤ m₁ + m₂ := le_rfl
  have hc : 0 + n ≤ n := by omega
  let φ : {ℓ : Fin (m₁ + m₂) × Fin n ≃ Fin ((m₁ + m₂) * n) // IsFolding ℓ} →
      {S : Finset (Fin ((m₁ + m₂) * n)) // S.card = m₁ * n} ×
      {ℓ₁ : Fin m₁ × Fin n ≃ Fin (m₁ * n) // IsFolding ℓ₁} ×
      {ℓ₂ : Fin m₂ × Fin n ≃ Fin (m₂ * n) // IsFolding ℓ₂} :=
    fun ⟨ℓ, hℓ⟩ =>
      (⟨blockLevels 0 0 hr₁ hc ℓ, card_blockLevels 0 0 hr₁ hc ℓ⟩,
       ⟨restrictEquiv 0 0 hr₁ hc ℓ, isFolding_restrict 0 0 hr₁ hc hℓ⟩,
       ⟨restrictEquiv m₁ 0 hr₂ hc ℓ, isFolding_restrict m₁ 0 hr₂ hc hℓ⟩)
  have hφ : Function.Injective φ := by
    rintro ⟨ℓ, hℓ⟩ ⟨ℓ', hℓ'⟩ heq
    have hS : blockLevels 0 0 hr₁ hc ℓ = blockLevels 0 0 hr₁ hc ℓ' :=
      congrArg (fun x => x.1.val) heq
    have h1 : restrictEquiv 0 0 hr₁ hc ℓ = restrictEquiv 0 0 hr₁ hc ℓ' :=
      congrArg (fun x => x.2.1.val) heq
    have h2 : restrictEquiv m₁ 0 hr₂ hc ℓ = restrictEquiv m₁ 0 hr₂ hc ℓ' :=
      congrArg (fun x => x.2.2.val) heq
    have hS₂ : blockLevels m₁ 0 hr₂ hc ℓ = blockLevels m₁ 0 hr₂ hc ℓ' := by
      rw [blockLevels_second_eq_compl hr₁ hr₂ hc ℓ, blockLevels_second_eq_compl hr₁ hr₂ hc ℓ', hS]
    apply Subtype.ext
    ext p
    by_cases hp : p.1.val < m₁
    · let q : Fin m₁ × Fin n := (⟨p.1.val, hp⟩, p.2)
      have hemb : embedCell 0 0 hr₁ hc q = p :=
        Prod.ext (Fin.ext (by simp [embedCell, q])) (Fin.ext (by simp [embedCell, q]))
      have hℓp := levelOrderIso_restrictEquiv 0 0 hr₁ hc ℓ q
      have hℓ'p := levelOrderIso_restrictEquiv 0 0 hr₁ hc ℓ' q
      rw [hemb] at hℓp hℓ'p
      rw [← hℓp, ← hℓ'p, h1]
      exact congrArg Fin.val (orderIsoOfFin_val_eq hS _ _ _)
    · let q : Fin m₂ × Fin n := (⟨p.1.val - m₁, by omega⟩, p.2)
      have hemb : embedCell m₁ 0 hr₂ hc q = p :=
        Prod.ext (Fin.ext (by simp [embedCell, q]; omega)) (Fin.ext (by simp [embedCell, q]))
      have hℓp := levelOrderIso_restrictEquiv m₁ 0 hr₂ hc ℓ q
      have hℓ'p := levelOrderIso_restrictEquiv m₁ 0 hr₂ hc ℓ' q
      rw [hemb] at hℓp hℓ'p
      rw [← hℓp, ← hℓ'p, h2]
      exact congrArg Fin.val (orderIsoOfFin_val_eq hS₂ _ _ _)
  calc count (m₁ + m₂) n
      = Nat.card {ℓ : Fin (m₁ + m₂) × Fin n ≃ Fin ((m₁ + m₂) * n) // IsFolding ℓ} := rfl
    _ ≤ Nat.card ({S : Finset (Fin ((m₁ + m₂) * n)) // S.card = m₁ * n} ×
                  {ℓ₁ : Fin m₁ × Fin n ≃ Fin (m₁ * n) // IsFolding ℓ₁} ×
                  {ℓ₂ : Fin m₂ × Fin n ≃ Fin (m₂ * n) // IsFolding ℓ₂}) :=
        Nat.card_le_card_of_injective φ hφ
    _ = Nat.card {S : Finset (Fin ((m₁ + m₂) * n)) // S.card = m₁ * n} *
        (Nat.card {ℓ₁ : Fin m₁ × Fin n ≃ Fin (m₁ * n) // IsFolding ℓ₁} *
         Nat.card {ℓ₂ : Fin m₂ × Fin n ≃ Fin (m₂ * n) // IsFolding ℓ₂}) := by
        rw [Nat.card_prod, Nat.card_prod]
    _ = Nat.choose ((m₁ + m₂) * n) (m₁ * n) * count m₁ n * count m₂ n := by
        rw [nat_card_finset_card_eq, mul_assoc]
        rfl

/-- Vertical binary split: splitting `n₁ + n₂` columns into `n₁` columns and `n₂` columns. -/
theorem count_vsplit (m n₁ n₂ : ℕ) :
    count m (n₁ + n₂) ≤ Nat.choose (m * (n₁ + n₂)) (m * n₁) * count m n₁ * count m n₂ := by
  rw [MapFoldingTranspose.count_transpose m (n₁ + n₂),
      MapFoldingTranspose.count_transpose m n₁,
      MapFoldingTranspose.count_transpose m n₂,
      Nat.mul_comm m (n₁ + n₂), Nat.mul_comm m n₁]
  exact count_hsplit n₁ n₂ m

/-! ## Step 5: Recursive guillotine partition combinators for `UpperBound` -/

theorem choose_eq_of_mul_factorial {N k c : ℕ} (hk : k ≤ N)
    (h : c * (k.factorial * (N - k).factorial) = N.factorial) :
    Nat.choose N k = c := by
  have hpos : 0 < k.factorial * (N - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - k))
  have hch : Nat.choose N k * (k.factorial * (N - k).factorial) = N.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hk
  exact Nat.eq_of_mul_eq_mul_right hpos (hch.trans h.symm)

theorem upperBound_transpose {m n B : ℕ} (h : UpperBound m n B) : UpperBound n m B := by
  unfold UpperBound at h ⊢
  rw [MapFoldingTranspose.count_transpose]
  exact h

theorem upperBound_hsplit {m₁ m₂ n B₁ B₂ B c : ℕ}
    (h1 : UpperBound m₁ n B₁) (h2 : UpperBound m₂ n B₂)
    (hc : c * ((m₁ * n).factorial * (m₂ * n).factorial) = ((m₁ + m₂) * n).factorial)
    (hB : c * B₁ * B₂ ≤ B) :
    UpperBound (m₁ + m₂) n B := by
  have hk : m₁ * n ≤ (m₁ + m₂) * n := Nat.mul_le_mul_right n (Nat.le_add_right m₁ m₂)
  have hsub : (m₁ + m₂) * n - m₁ * n = m₂ * n := by
    rw [Nat.add_mul, Nat.add_sub_cancel_left]
  have hch : Nat.choose ((m₁ + m₂) * n) (m₁ * n) = c :=
    choose_eq_of_mul_factorial hk (by rwa [hsub])
  calc count (m₁ + m₂) n
      ≤ Nat.choose ((m₁ + m₂) * n) (m₁ * n) * count m₁ n * count m₂ n := count_hsplit m₁ m₂ n
    _ = c * count m₁ n * count m₂ n := by rw [hch]
    _ ≤ c * B₁ * B₂ := Nat.mul_le_mul (Nat.mul_le_mul_left c h1) h2
    _ ≤ B := hB

theorem upperBound_vsplit {m n₁ n₂ B₁ B₂ B c : ℕ}
    (h1 : UpperBound m n₁ B₁) (h2 : UpperBound m n₂ B₂)
    (hc : c * ((m * n₁).factorial * (m * n₂).factorial) = (m * (n₁ + n₂)).factorial)
    (hB : c * B₁ * B₂ ≤ B) :
    UpperBound m (n₁ + n₂) B := by
  have hk : m * n₁ ≤ m * (n₁ + n₂) := Nat.mul_le_mul_left m (Nat.le_add_right n₁ n₂)
  have hsub : m * (n₁ + n₂) - m * n₁ = m * n₂ := by
    rw [Nat.mul_add, Nat.add_sub_cancel_left]
  have hch : Nat.choose (m * (n₁ + n₂)) (m * n₁) = c :=
    choose_eq_of_mul_factorial hk (by rwa [hsub])
  calc count m (n₁ + n₂)
      ≤ Nat.choose (m * (n₁ + n₂)) (m * n₁) * count m n₁ * count m n₂ := count_vsplit m n₁ n₂
    _ = c * count m n₁ * count m n₂ := by rw [hch]
    _ ≤ c * B₁ * B₂ := Nat.mul_le_mul (Nat.mul_le_mul_left c h1) h2
    _ ≤ B := hB

end LeapsInBounds.Proofs.MapFoldingBlocks
