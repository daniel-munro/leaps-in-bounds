module
public import LeapsInBounds.Proofs.BookRamseyRooted.Codes
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamseyClasses
def half (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (if n = a then 0 else half a b n) ||| (if n = b then 0 else half a b n <<< 2 ^ n)
theorem testBit_half (a b n x : ℕ) : (half a b n).testBit x
    = decide (x < 2 ^ n ∧ (a < n → x.testBit a = true) ∧ (b < n → x.testBit b = false)) := by
  induction n generalizing x with
  | zero =>
    have : (1 : ℕ) = 2 ^ 0 := rfl
    rw [half, this, Nat.testBit_two_pow, decide_eq_decide]
    exact ⟨fun h => ⟨by omega, by omega, by omega⟩, fun h => by omega⟩
  | succ n ih =>
    have big : ∀ i, x < 2 ^ n → n ≤ i → x.testBit i = false := fun i h hi =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
    have low : ∀ i < n, x.testBit i = (x - 2 ^ n).testBit i ∨ ¬ 2 ^ n ≤ x := fun i hi => by
      by_cases h : 2 ^ n ≤ x
      · left
        conv_lhs => rw [show x = 2 ^ n + (x - 2 ^ n) by omega]
        rw [Nat.testBit_two_pow_add_gt hi]
      · exact Or.inr h
    have p : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have z : ∀ y, (0 : ℕ).testBit y = false := Nat.zero_testBit
    have top : 2 ^ n ≤ x → x < 2 ^ (n + 1) → x.testBit n = true := fun h h' => by
      conv_lhs => rw [show x = 2 ^ n + (x - 2 ^ n) by omega]
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
      rfl
    rw [half, Nat.testBit_or]
    rcases Nat.lt_or_ge x (2 ^ n) with h | h
    · have e : (if n = b then 0 else half a b n <<< 2 ^ n).testBit x = false := by
        split
        · exact z _
        · rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
      have x1 : x < 2 ^ (n + 1) := by omega
      rw [e, Bool.or_false]
      split
      · next q =>
        subst q
        rw [z, eq_comm, decide_eq_false_iff_not]
        intro c
        rw [big n h le_rfl] at c
        exact absurd (c.2.1 (by omega)) (by simp)
      · next q =>
        rw [ih, decide_eq_decide]
        constructor
        · rintro ⟨_, ca, cb⟩
          refine ⟨x1, fun _ => ca (by omega), fun hb => ?_⟩
          rcases Nat.lt_or_ge b n with l | l
          · exact cb l
          · exact big b h l
        · rintro ⟨_, ca, cb⟩
          exact ⟨h, fun _ => ca (by omega), fun _ => cb (by omega)⟩
    · have e : (if n = a then 0 else half a b n).testBit x = false := by
        split
        · exact z _
        · rw [ih, decide_eq_false_iff_not]; omega
      rw [e, Bool.false_or]
      split
      · next q =>
        subst q
        rw [z, eq_comm, decide_eq_false_iff_not]
        rintro ⟨x1, _, c⟩
        exact absurd (c (by omega)) (by rw [top h x1]; simp)
      · next q =>
        rw [Nat.testBit_shiftLeft, decide_eq_true (show x ≥ 2 ^ n from h), Bool.true_and, ih,
          decide_eq_decide]
        have same : ∀ i < n, (x - 2 ^ n).testBit i = x.testBit i := fun i hi =>
          ((low i hi).resolve_right (fun c => c h)).symm
        constructor
        · rintro ⟨x1, ca, cb⟩
          have x2 : x < 2 ^ (n + 1) := by omega
          refine ⟨x2, fun ha => ?_, fun hb => ?_⟩
          · rcases Nat.lt_or_ge a n with l | l
            · rw [← same a l]; exact ca l
            · rw [show a = n by omega]; exact top h x2
          · have l : b < n := by omega
            rw [← same b l]; exact cb l
        · rintro ⟨x2, ca, cb⟩
          refine ⟨by omega, fun l => ?_, fun l => ?_⟩
          · rw [same a l]; exact ca (by omega)
          · rw [same b l]; exact cb (by omega)
theorem xor_two_pow (a : ℕ) : ∀ x : ℕ, x.testBit a = false → x ^^^ 2 ^ a = x + 2 ^ a := by
  induction a with
  | zero =>
    intro x h
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at h
    have h1 := Nat.xor_mod_two_eq (m := x) (n := 1)
    have h2 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
    rw [pow_zero]
    omega
  | succ a ih =>
    intro x h
    rw [Nat.testBit_succ] at h
    have h1 := Nat.xor_mod_two_eq (m := x) (n := 2 ^ (a + 1))
    have h2 : (x ^^^ 2 ^ (a + 1)) / 2 = x / 2 + 2 ^ a := by
      rw [Nat.xor_div_two, show 2 ^ (a + 1) / 2 = 2 ^ a by rw [pow_succ]; omega, ih _ h]
    have h3 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; omega
    omega
def swapBit (a b x : ℕ) : ℕ := if x.testBit a = x.testBit b then x else x ^^^ 2 ^ a ^^^ 2 ^ b
theorem testBit_swapBit (a b x i : ℕ) :
    (swapBit a b x).testBit i = x.testBit (if i = a then b else if i = b then a else i) := by
  unfold swapBit
  split
  · next h =>
    split
    · next e => rw [e, h]
    · split
      · next e => rw [e, h]
      · rfl
  · next h =>
    have n : a ≠ b := fun e => h (by rw [e])
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases ea : i = a
    · subst ea
      rw [if_pos rfl, decide_eq_true rfl, decide_eq_false (Ne.symm n)]
      revert h
      cases x.testBit i <;> cases x.testBit b <;> simp
    · rw [if_neg ea, decide_eq_false (Ne.symm ea)]
      by_cases eb : i = b
      · subst eb
        rw [if_pos rfl, decide_eq_true rfl]
        revert h
        cases x.testBit i <;> cases x.testBit a <;> simp
      · rw [if_neg eb, decide_eq_false (Ne.symm eb)]
        simp
theorem swapBit_lt {a b x n : ℕ} (ha : a < n) (hb : b < n) (hx : x < 2 ^ n) :
    swapBit a b x < 2 ^ n := by
  unfold swapBit
  split
  · exact hx
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) ha))
      (Nat.pow_lt_pow_right (by norm_num) hb)
def dswap (n a b S : ℕ) : ℕ :=
  let h := half a b n
  let d := 2 ^ b - 2 ^ a
  (S ^^^ (S &&& (h ||| h <<< d))) ||| (S &&& h) <<< d ||| (S >>> d) &&& h
theorem testBit_dswap (n a b S x : ℕ) (ab : a < b) (hb : b < n) (hx : x < 2 ^ n) :
    (dswap n a b S).testBit x = S.testBit (swapBit a b x) := by
  have le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (le_of_lt ab)
  have mem : ∀ y, (half a b n).testBit y = true
      ↔ y < 2 ^ n ∧ y.testBit a = true ∧ y.testBit b = false := fun y => by
    rw [testBit_half, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, h.2.1 (by omega), h.2.2 hb⟩, fun h => ⟨h.1, fun _ => h.2.1,
      fun _ => h.2.2⟩⟩
  have up : ∀ y, y.testBit a = true → y.testBit b = false →
      swapBit a b y = y + (2 ^ b - 2 ^ a) := fun y ya yb => by
    have z : (y ^^^ 2 ^ a).testBit a = false := by
      rw [Nat.testBit_xor, ya, Nat.testBit_two_pow_self]; rfl
    have z' : (y ^^^ 2 ^ a).testBit b = false := by
      rw [Nat.testBit_xor, yb, Nat.testBit_two_pow_of_ne (by omega)]; rfl
    have e := xor_two_pow a _ z
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
    rw [swapBit, if_neg (by rw [ya, yb]; simp), xor_two_pow b _ z']
    omega
  have inv : swapBit a b (swapBit a b x) = x := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_swapBit, testBit_swapBit]
    congr 1
    split_ifs <;> omega
  have down : (2 ^ b - 2 ^ a ≤ x ∧ (half a b n).testBit (x - (2 ^ b - 2 ^ a)) = true)
      ↔ (x.testBit a = false ∧ x.testBit b = true) := by
    constructor
    · rintro ⟨l, h⟩
      obtain ⟨_, ya, yb⟩ := (mem _).mp h
      have e := up _ ya yb
      rw [Nat.sub_add_cancel l] at e
      rw [← e, testBit_swapBit, testBit_swapBit, if_pos rfl, if_neg (by omega), if_pos rfl]
      exact ⟨yb, ya⟩
    · rintro ⟨xa, xb⟩
      have ya : (swapBit a b x).testBit a = true := by rw [testBit_swapBit, if_pos rfl, xb]
      have yb : (swapBit a b x).testBit b = false := by
        rw [testBit_swapBit, if_neg (by omega), if_pos rfl, xa]
      have e := up _ ya yb
      rw [inv] at e
      have ylt : swapBit a b x < 2 ^ n := by omega
      have q : x - (2 ^ b - 2 ^ a) = swapBit a b x := by omega
      exact ⟨by omega, (mem _).mpr (q ▸ ⟨ylt, ya, yb⟩)⟩
  unfold dswap
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have low : (half a b n).testBit x = (x.testBit a && !x.testBit b) := by
    rw [Bool.eq_iff_iff, mem]
    simp
    exact fun _ _ => hx
  have high : (decide (x ≥ 2 ^ b - 2 ^ a) && (half a b n).testBit (x - (2 ^ b - 2 ^ a)))
      = (!x.testBit a && x.testBit b) := by
    rw [Bool.eq_iff_iff]
    simpa using down
  have mid : (decide (x ≥ 2 ^ b - 2 ^ a)
        && (S.testBit (x - (2 ^ b - 2 ^ a)) && (half a b n).testBit (x - (2 ^ b - 2 ^ a))))
      = (S.testBit (x - (2 ^ b - 2 ^ a)) && (!x.testBit a && x.testBit b)) := by
    rw [← high]
    cases S.testBit (x - (2 ^ b - 2 ^ a)) <;> simp
  rw [mid, high, low]
  cases xa : x.testBit a <;> cases xb : x.testBit b
  · simp [swapBit, xa, xb]
  · have e := up (swapBit a b x) (by rw [testBit_swapBit, if_pos rfl, xb])
      (by rw [testBit_swapBit, if_neg (by omega), if_pos rfl, xa])
    rw [inv] at e
    rw [show x - (2 ^ b - 2 ^ a) = swapBit a b x by omega]
    simp
  · rw [up x xa xb, Nat.add_comm x]
    simp
  · simp [swapBit, xa, xb]
def Fine (z : ℕ) (reps : List ℕ) (x : ℕ) : Prop :=
  ∀ (V : Type) (c : V → Bool) (adj : V → V → Bool), (∀ u v, adj u v = adj v u) →
    ∀ g : Fin z → V, code c adj z g = x →
      ∃ σ : Fin z → Fin z, Function.Injective σ ∧ code c adj z (g ∘ σ) ∈ reps
def Inv (z : ℕ) (reps : List ℕ) (S : ℕ) : Prop :=
  ∀ x < 2 ^ tri z, S.testBit x = true → Fine z reps x
def pairs (z i : ℕ) : List (ℕ × ℕ) :=
  (pos i i, pos (i + 1) (i + 1)) :: (List.range z).filterMap fun x =>
    if x = i ∨ x = i + 1 then none else some (pos i x, pos (i + 1) x)
def step (z i S : ℕ) : ℕ :=
  S ||| (pairs z i).foldr (fun q T => dswap (tri z) q.1 q.2 T) S
theorem testBit_fold (n : ℕ) (l : List (ℕ × ℕ)) (S : ℕ) (hl : ∀ q ∈ l, q.1 < q.2 ∧ q.2 < n) :
    ∀ x < 2 ^ n, (l.foldr (fun q T => dswap n q.1 q.2 T) S).testBit x
      = S.testBit (l.foldl (fun y q => swapBit q.1 q.2 y) x) := by
  induction l with
  | nil => intro x _; rfl
  | cons q l ih =>
    intro x hx
    obtain ⟨ab, hb⟩ := hl q (List.mem_cons_self ..)
    have lt : swapBit q.1 q.2 x < 2 ^ n := swapBit_lt (by omega) hb hx
    rw [List.foldr_cons, testBit_dswap n q.1 q.2 _ x ab hb hx,
      ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ lt]
    rfl
theorem foldl_lt (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.1 < q.2 ∧ q.2 < n) :
    ∀ y < 2 ^ n, l.foldl (fun y q => swapBit q.1 q.2 y) y < 2 ^ n := by
  induction l with
  | nil => exact fun y h => h
  | cons q l ih =>
    intro y hy
    obtain ⟨ab, qb⟩ := hl q (List.mem_cons_self ..)
    exact ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ (swapBit_lt (by omega) qb hy)
def Moves (z : ℕ) : Prop :=
  (∀ i : Fin z, (i : ℕ) + 1 < z → (∀ q ∈ pairs z i, q.1 < q.2 ∧ q.2 < tri z) ∧
    ∀ a b : Fin z, (pairs z i).foldr (fun q p => if p = q.1 then q.2 else if p = q.2 then q.1 else p)
        (pos a b)
      = pos (if (a : ℕ) = i then i + 1 else if (a : ℕ) = i + 1 then i else a)
          (if (b : ℕ) = i then i + 1 else if (b : ℕ) = i + 1 then i else b)) ∧
  ∀ p < tri z, ∃ a b : Fin z, pos (a : ℕ) b = p
theorem testBit_foldl (l : List (ℕ × ℕ)) (x p : ℕ) :
    (l.foldl (fun y q => swapBit q.1 q.2 y) x).testBit p
      = x.testBit (l.foldr (fun q p => if p = q.1 then q.2 else if p = q.2 then q.1 else p) p) := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => rw [List.foldl_cons, ih, testBit_swapBit]; rfl
theorem inv_step {z : ℕ} (m : Moves z) (reps : List ℕ) (i : ℕ) (hi : i + 1 < z) (S : ℕ)
    (h : Inv z reps S) : Inv z reps (step z i S) := by
  intro x hx hb V c adj hsym g hg
  unfold step at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact h x hx hb V c adj hsym g hg
  set τ : Equiv.Perm (Fin z) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ with hτ
  obtain ⟨ok, mv⟩ := m.1 ⟨i, by omega⟩ hi
  have τv : ∀ a : Fin z, (τ a : ℕ)
      = if (a : ℕ) = i then i + 1 else if (a : ℕ) = i + 1 then i else a := by
    intro a
    rw [hτ, Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  have e : (pairs z i).foldl (fun y q => swapBit q.1 q.2 y) x = code c adj z (g ∘ τ) := by
    refine Nat.eq_of_testBit_eq fun p => ?_
    have l1 := foldl_lt (tri z) _ ok x hx
    have l2 : code c adj z (g ∘ τ) < 2 ^ tri z := code_lt c adj z _
    rcases Nat.lt_or_ge p (tri z) with hp | hp
    · obtain ⟨a, b, rfl⟩ := m.2 p hp
      have k := mv a b
      rw [← τv a, ← τv b] at k
      rw [testBit_foldl, k, ← hg, testBit_code c adj hsym, testBit_code c adj hsym]
      simp only [Function.comp_apply, τ.injective.eq_iff]
    · have q : 2 ^ tri z ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l1 q),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le l2 q)]
  rw [testBit_fold _ _ _ ok x hx, e] at hb
  obtain ⟨σ, hσ, mem⟩ := h _ (code_lt c adj z _) hb V c adj hsym (g ∘ τ) rfl
  exact ⟨τ ∘ σ, τ.injective.comp hσ, mem⟩
def maskOf : List ℕ → ℕ
  | [] => 0
  | r :: l => maskOf l ||| 2 ^ r
theorem mem_of_testBit_maskOf (l : List ℕ) (x : ℕ) (h : (maskOf l).testBit x = true) : x ∈ l := by
  induction l with
  | nil => simp [maskOf] at h
  | cons r l ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h ▸ List.mem_cons_self ..
def word : ℕ → List ℕ
  | 0 => []
  | n + 1 => List.range n ++ word n
def full (z : ℕ) (reps : List ℕ) : Bool :=
  (word z).foldr (step z) (maskOf reps) == 2 ^ 2 ^ tri z - 1
theorem word_lt (z : ℕ) : ∀ i ∈ word z, i + 1 < z := by
  induction z with
  | zero => simp [word]
  | succ n ih =>
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · have := List.mem_range.mp h; omega
    · have := ih i h; omega
theorem cover_of {z : ℕ} (m : Moves z) (reps : List ℕ) (f : full z reps = true)
    {V : Type} (c : V → Bool) (adj : V → V → Bool) (hsym : ∀ x y, adj x y = adj y x)
    (g : Fin z → V) :
    ∃ σ : Fin z → Fin z, Function.Injective σ ∧ code c adj z (g ∘ σ) ∈ reps := by
  have start : Inv z reps (maskOf reps) := fun x _ hb V c adj _ g hg =>
    ⟨id, Function.injective_id, by
      rw [Function.comp_id, hg]; exact mem_of_testBit_maskOf _ _ hb⟩
  have all : ∀ l : List ℕ, (∀ i ∈ l, i + 1 < z) → Inv z reps (l.foldr (step z) (maskOf reps)) := by
    intro l
    induction l with
    | nil => exact fun _ => start
    | cons i l ih =>
      intro hl
      exact inv_step m reps i (hl i (List.mem_cons_self ..)) _
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  have lt : code c adj z g < 2 ^ tri z := code_lt c adj z g
  refine all (word z) (word_lt z) _ lt ?_ V c adj hsym g rfl
  rw [eq_of_beq f, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt
end LeapsInBounds.Proofs.BookRamseyClasses
