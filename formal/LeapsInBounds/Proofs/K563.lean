import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Fin
import Std
import Lean.Elab.Term

/-!
# The quinary covering bound K₅(6,3) ≥ 20

Two disjoint layers in different coordinates induce a mixed covering in
four dimensions. We exclude two possible distributions of the radii by
integer weight tests and finite branching. An incidence count then shows
that every covering of size 20 is balanced. This rules out size 19, since
any two distinct one-word extensions would have to be balanced.

The last theorem is `LeapsInBounds.Proofs.K563.lower_6_3`.
-/

section
namespace K563
abbrev Sym := Fin 5
abbrev Dir := Fin 6
abbrev Word := Dir → Sym
abbrev Code := Finset Word
def layer (C : Code) (i : Dir) (a : Sym) : Code := C.filter (fun x => x i = a)
def Minimum (C : Code) (k : ℕ) : Prop := ∀ i a, k ≤ (layer C i a).card
def Balanced (C : Code) : Prop := ∀ i a, (layer C i a).card = 4
def PairBound (C : Code) (k : ℕ) : Prop :=
  ∀ (i j : Dir) (a b : Sym), i ≠ j → Disjoint (layer C i a) (layer C j b) →
    k ≤ (layer C i a).card + (layer C j b).card
abbrev W4 := Fin 4 → Sym
def Mixed (big small : List W4) : Prop :=
  ∀ x : W4, (∃ y ∈ big, hammingDist x y ≤ 2) ∨ (∃ y ∈ small, hammingDist x y ≤ 1)
def freq (rows : List W4) (j : Fin 4) (a : Sym) : ℕ :=
  (rows.filter (fun x => x j == a)).length
def NoMixed (b s k : ℕ) : Prop :=
  ∀ big small : List W4, big.length = b → small.length = s →
    (∀ j a, k ≤ freq (big ++ small) j a) → ¬ Mixed big small
end K563
end

/-! Projection onto the four coordinates complementary to two disjoint layers. -/

section
namespace K563
open Finset

/-- Puncture the code, retaining a row for each original word. -/
noncomputable def project (f : Fin 4 ↪ Dir) (C : Code) : List W4 :=
  C.toList.map (fun x k => x (f k))

theorem project_length (f : Fin 4 ↪ Dir) (C : Code) :
    (project f C).length = C.card := by
  simp [project]

theorem project_freq (f : Fin 4 ↪ Dir) (C : Code) (k : Fin 4) (a : Sym) :
    freq (project f C) k a = (layer C (f k) a).card := by
  unfold freq project
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (C.nodup_toList.filter _)]
  congr 1
  ext x
  simp [layer]

theorem project_total_freq (f : Fin 4 ↪ Dir) {C U : Code} (sub : U ⊆ C)
    (k : Fin 4) (a : Sym) :
    freq (project f U ++ project f (C \ U)) k a = (layer C (f k) a).card := by
  have hd : Disjoint (layer U (f k) a) (layer (C \ U) (f k) a) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff
  rw [show ∀ A B, freq (A ++ B) k a = freq A k a + freq B k a by
        intro A B; simp [freq],
      project_freq, project_freq, ← card_union_of_disjoint hd]
  unfold layer
  rw [← filter_union, union_sdiff_of_subset sub]

theorem fourDirections {i j : Dir} (ij : i ≠ j) :
    ∃ f : Fin 4 ↪ Dir, ∀ k, f k ≠ i ∧ f k ≠ j := by
  let T := univ \ ({i,j} : Finset Dir)
  have h : T.card = 4 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ij]
    rfl
  let e := (equivFinOfCardEq h).symm
  refine ⟨⟨fun k => (e k).val, fun _ _ q => e.injective (Subtype.ext q)⟩, ?_⟩
  intro k
  have ht := (e k).property
  change (e k).val ≠ i ∧ (e k).val ≠ j
  simpa only [T, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] using ht

/-- Mismatches at discarded coordinates consume part of the covering radius. -/
theorem dist_project_bound {n : ℕ} (f : Fin n ↪ Dir) (T : Finset Dir)
    (outside : ∀ k, f k ∉ T) (x y : Word) (bad : ∀ j ∈ T, x j ≠ y j) :
    hammingDist (fun k => x (f k)) (fun k => y (f k)) + T.card ≤ hammingDist x y := by
  let A := univ.filter (fun k => x (f k) ≠ y (f k))
  have hd : Disjoint (A.image f) T := by
    refine disjoint_left.mpr ?_
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact outside k
  change A.card + T.card ≤ (univ.filter (fun j => x j ≠ y j)).card
  rw [← card_image_of_injective A f.injective, ← card_union_of_disjoint hd]
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ j, ?_⟩
  rcases mem_union.mp hj with hm | hm
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hk).2
  · exact bad j hm

/-- The big centers may include any additional rows. This also handles
    a small layer union by enlarging some radius-one balls. -/
theorem projection {C U : Code} (cov : LeapsInBounds.CoveringCode.IsCovering 3 C)
    {i j : Dir} {a b : Sym} (ij : i ≠ j) (dj : Disjoint (layer C i a) (layer C j b))
    (inc : layer C i a ∪ layer C j b ⊆ U) (_sub : U ⊆ C) :
    ∃ f : Fin 4 ↪ Dir, (∀ k, f k ≠ i ∧ f k ≠ j) ∧
      Mixed (project f U) (project f (C \ U)) := by
  obtain ⟨f, hf⟩ := fourDirections ij
  refine ⟨f, hf, ?_⟩
  intro w
  let x : Word := fun d =>
    if d = i then a else if d = j then b else w (Function.invFun f d)
  have xi : x i = a := by simp [x]
  have xj : x j = b := by simp [x, Ne.symm ij]
  have xf : (fun k => x (f k)) = w := by
    funext k
    simp [x, (hf k).1, (hf k).2, Function.leftInverse_invFun f.injective k]
  obtain ⟨y, hy, D⟩ := cov x
  have bound (T : Finset Dir) (ho : ∀ k, f k ∉ T) (bad : ∀ d ∈ T, x d ≠ y d) :
      hammingDist w (fun k => y (f k)) + T.card ≤ 3 := by
    have l := dist_project_bound f T ho x y bad
    rw [xf] at l
    exact l.trans D
  by_cases u : y ∈ U
  · left
    refine ⟨fun k => y (f k), List.mem_map.mpr ⟨y,mem_toList.mpr u,rfl⟩, ?_⟩
    have miss : x i ≠ y i ∨ x j ≠ y j := by
      by_cases hi : x i = y i
      · right
        intro hj
        exact disjoint_left.mp dj (mem_filter.mpr ⟨hy,hi.symm.trans xi⟩)
          (mem_filter.mpr ⟨hy,hj.symm.trans xj⟩)
      · exact Or.inl hi
    rcases miss with m | m
    · have h := bound {i} (fun k => by simpa using (hf k).1) (by simpa using m)
      rw [card_singleton] at h
      omega
    · have h := bound {j} (fun k => by simpa using (hf k).2) (by simpa using m)
      rw [card_singleton] at h
      omega
  · right
    refine ⟨fun k => y (f k),
      List.mem_map.mpr ⟨y, mem_toList.mpr (mem_sdiff.mpr ⟨hy,u⟩), rfl⟩, ?_⟩
    have h := bound {i,j} (by intro k; simpa using hf k) (by
      intro d hd eq
      apply u
      apply inc
      rcases mem_insert.mp hd with rfl | hj
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,eq.symm.trans xi⟩))
      · obtain rfl := mem_singleton.mp hj
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,eq.symm.trans xj⟩)))
    rw [card_pair ij] at h
    omega

theorem pairBound {C : Code} (size : C.card = 20)
    (cov : LeapsInBounds.CoveringCode.IsCovering 3 C) {b k : ℕ} (hb : b ≤ 20)
    (lo : Minimum C k) (h : NoMixed b (20-b) k) : PairBound C (b+1) := by
  intro i j a d ij dj
  by_contra! bad
  have sub : layer C i a ∪ layer C j d ⊆ C :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hs : (layer C i a ∪ layer C j d).card ≤ b := by
    rw [card_union_of_disjoint dj]
    omega
  obtain ⟨U, inc, hu, sz⟩ := exists_subsuperset_card_eq sub hs (size.symm ▸ hb)
  obtain ⟨f, _, mix⟩ := projection cov ij dj inc hu
  refine h _ _ ?_ ?_ ?_ mix
  · rw [project_length, sz]
  · rw [project_length, card_sdiff_of_subset hu, size, sz]
  · intro k a
    rw [project_total_freq f hu]
    exact lo _ _
end K563
end

/-! # Balance from lower bounds for two disjoint layers

Suppose the minimum layer size is s = 2 or 3. Every column has s layers
of size below five, at least s-1 of size s. An s-layer meets each of
the s small layers in every other direction exactly once.

Averaging over an s-layer gives a row on more than s minimum layers.
They intersect pairwise only there. A minimum layer in a direction
outside this family would need too many rows. Thus all six directions
occur, and a second small layer parallel to the first must contain at
least five rows, again impossible.
-/

section
namespace K563
namespace Balance
open Finset

theorem totals (C : Code) (i : Dir) : ∑ a, (layer C i a).card = C.card := by
  simp only [layer, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp

/-- The symbols occurring less than k times in one column. -/
def few (C : Code) (i : Dir) (k : ℕ) : Finset Sym :=
  univ.filter (fun a => (layer C i a).card < k)

def mins (C : Code) (i : Dir) (s : ℕ) : Finset Sym :=
  univ.filter (fun a => (layer C i a).card = s)

/-- A minimum layer sees all sufficiently small symbols of another column. -/
theorem sees {C : Code} {i j : Dir} {a : Sym} {s k t : ℕ}
    (p : PairBound C t) (h : (layer C i a).card = s) (hk : s + k ≤ t)
    (hij : i ≠ j) :
    few C j k ⊆ (layer C i a).image (fun x => x j) := by
  intro b hb
  have hsmall : (layer C j b).card < k := (mem_filter.mp hb).2
  have nd : ¬Disjoint (layer C i a) (layer C j b) := by
    intro hd
    have := p i j a b hij hd
    omega
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp nd
  exact mem_image.mpr ⟨x, hx, (mem_filter.mp hy).2⟩

/-- Count the deficit from k in a column with lower bound s. -/
theorem deficit {C : Code} (size : C.card = 20) {s : ℕ}
    (mn : Minimum C s) (i : Dir) (k : ℕ) :
    5 * k ≤ 20 + (k-s) * (few C i k).card := by
  have H : ∑ _a : Sym, k ≤
      ∑ a : Sym, ((layer C i a).card + (k-s) * (if (layer C i a).card < k then 1 else 0)) := by
    apply sum_le_sum
    intro a _
    have := mn i a
    split <;> simp <;> omega
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    totals, size, ← mul_sum, sum_boole, Nat.cast_id, few] using H

theorem other (i : Dir) : ∃ j : Dir, j ≠ i := by
  obtain ⟨j, _, hj⟩ := exists_mem_ne (s := univ) (by simp [Dir]) i
  exact ⟨j, hj⟩

theorem minimum_two {C : Code} (size : C.card = 20) (p : PairBound C 7) :
    Minimum C 2 := by
  intro i a
  obtain ⟨j,hj⟩ := other i
  have d := deficit size (s := 0) (fun _ _ => Nat.zero_le _) j 6
  by_contra h
  have hsub := sees (i := i) (a := a) (k := 6) p rfl (by omega) hj.symm
  have hle := (card_le_card hsub).trans card_image_le
  omega

variable {C : Code} {s : ℕ}

/-- Each column has at least s small layers. -/
theorem small_lower (size : C.card = 20) (mn : Minimum C s) (hs : s = 2 ∨ s = 3)
    (i : Dir) : s ≤ (few C i 5).card := by
  have := deficit size mn i 5
  rcases hs with rfl|rfl <;> omega

/-- When a minimum layer exists in another column, at least s-1 of the
small layers must themselves be minimum. -/
theorem many_mins (size : C.card = 20) (mn : Minimum C s)
    (p : PairBound C (s+5)) (hs : s = 2 ∨ s = 3)
    {i : Dir} {a : Sym} (h : (layer C i a).card = s)
    (j : Dir) (hij : i ≠ j) : s - 1 ≤ (mins C j s).card := by
  have hsub := sees (k := 5) p h (le_refl _) hij
  have upper : (few C j 5).card ≤ s := ((card_le_card hsub).trans card_image_le).trans h.le
  have H : ∑ _a : Sym, (5:ℕ) ≤ ∑ b : Sym,
      ((layer C j b).card + (4-s) * (if (layer C j b).card < 5 then 1 else 0)
        + (if (layer C j b).card = s then 1 else 0)) := by
    apply sum_le_sum
    intro b _
    have := mn j b
    split <;> split <;> simp <;> omega
  have H' : 5 * 5 ≤ 20 + (4-s) * (few C j 5).card + (mins C j s).card := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      totals, size, ← mul_sum, sum_boole, Nat.cast_id, few, mins] using H
  rcases hs with rfl|rfl <;> omega

theorem inj (size : C.card = 20) (mn : Minimum C s) (p : PairBound C (s+5))
    (hs : s = 2 ∨ s = 3) {i j : Dir} {a : Sym}
    (h : (layer C i a).card = s) (hij : i ≠ j) :
    Set.InjOn (fun x : Word => x j) ↑(layer C i a) := by
  have hsub := sees (k := 5) p h (le_refl _) hij
  exact card_image_iff.mp (le_antisymm card_image_le
    ((h.le.trans (small_lower size mn hs j)).trans (card_le_card hsub)))

/-- Directions in which x lies on a minimum layer. -/
def through (C : Code) (s : ℕ) (x : Word) : Finset Dir :=
  univ.filter (fun i => (layer C i (x i)).card = s)

/-- A small layer missing x must meet the minimum layers through x in
different words (except for its own direction). -/
theorem through_bound (size : C.card = 20) (mn : Minimum C s)
    (p : PairBound C (s+5)) (hs : s = 2 ∨ s = 3) {x : Word} (hx : x ∈ C)
    (j : Dir) (b : Sym) (hb : (layer C j b).card < 5) (hne : b ≠ x j) :
    ((through C s x).erase j).card ≤ (layer C j b).card := by
  let T := (through C s x).erase j
  have meet : ∀ i ∈ T, ∃ y ∈ layer C j b, y i = x i := by
    intro i hi
    obtain ⟨hij,ht⟩ := mem_erase.mp hi
    have h : (layer C i (x i)).card = s := (mem_filter.mp ht).2
    have hsub := sees (k := 5) p h (le_refl _) hij
    obtain ⟨y, hy, h'⟩ := mem_image.mp (hsub (mem_filter.mpr ⟨mem_univ b, hb⟩))
    exact ⟨y, mem_filter.mpr ⟨(mem_filter.mp hy).1, h'⟩, (mem_filter.mp hy).2⟩
  choose! f hf hsf using meet
  apply card_le_card_of_injOn f (fun _ hi => hf _ hi)
  intro i hi k hk he
  by_contra hik
  have h : (layer C i (x i)).card = s :=
    (mem_filter.mp (mem_erase.mp hi).2).2
  have hy : f i ∈ layer C i (x i) :=
    mem_filter.mpr ⟨(mem_filter.mp (hf i hi)).1, hsf i hi⟩
  have hxy : f i = x :=
    inj size mn p hs h hik hy (mem_filter.mpr ⟨hx,rfl⟩) (by
      change f i k = x k
      rw [he]
      exact hsf k hk)
  exact hne (((mem_filter.mp (hf i hi)).2).symm.trans (congrArg (fun y : Word => y j) hxy))

theorem through_le (size : C.card = 20) (mn : Minimum C s)
    (p : PairBound C (s+5)) (hs : s = 2 ∨ s = 3)
    (many : ∀ i, s-1 ≤ (mins C i s).card)
    (x : Word) (hx : x ∈ C) : (through C s x).card ≤ s := by
  by_contra h
  have all : ∀ i : Dir, i ∈ through C s x := by
    intro i
    by_contra hnot
    have pos : 0 < (mins C i s).card := by have := many i; omega
    obtain ⟨b,hb⟩ := card_pos.mp pos
    have mb : (layer C i b).card = s := (mem_filter.mp hb).2
    have ne : b ≠ x i := by
      intro e
      rw [e] at mb
      exact hnot (mem_filter.mpr ⟨mem_univ _, mb⟩)
    have ht := through_bound size mn p hs hx i b (by omega) ne
    rw [erase_eq_of_notMem hnot] at ht
    omega
  have full : through C s x = univ := by
    exact eq_univ_of_forall all
  have hmany : 1 < (few C 0 5).card := by have := small_lower size mn hs 0; omega
  obtain ⟨b,hb,hne⟩ := exists_mem_ne hmany (x 0)
  have sm : (layer C 0 b).card < 5 := (mem_filter.mp hb).2
  have ht := through_bound size mn p hs hx 0 b sm hne
  rw [card_erase_of_mem (all 0), full, card_univ, Fintype.card_fin] at ht
  omega

theorem no_min (size : C.card = 20) (mn : Minimum C s)
    (p : PairBound C (s+5)) (hs : s = 2 ∨ s = 3)
    (i : Dir) (a : Sym) (h : (layer C i a).card = s) : False := by
  have many : ∀ j, s-1 ≤ (mins C j s).card := by
    intro j
    by_cases hij : i = j
    · subst j
      obtain ⟨k,hk⟩ := other i
      have n := many_mins size mn p hs h k hk.symm
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (mins C k s).card by omega)
      have mb : (layer C k b).card = s := (mem_filter.mp hb).2
      exact many_mins size mn p hs mb i hk
    exact many_mins size mn p hs h j hij
  -- Count incidences of the rows of the chosen minimum layer with minimum layers.
  have lower (j : Dir) :
      s - 1 ≤ ∑ x ∈ layer C i a, if (layer C j (x j)).card = s then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      have e := sum_const_nat (s := layer C i a)
        (f := fun x : Word => if (layer C i (x i)).card = s then 1 else 0)
        (m := 1) (by
          intro x hx
          rw [(mem_filter.mp hx).2, ite_eq_left h])
      rw [e, h]
      omega
    rw [sum_boole, Nat.cast_id]
    apply (many j).trans
    apply card_le_card_of_surjOn (fun x : Word => x j)
    intro b hb
    have mb : (layer C j b).card = s := (mem_filter.mp hb).2
    have hsub := sees (k := 5) p h (le_refl _) hij
    obtain ⟨x, hx, hxj⟩ := mem_image.mp (hsub
      (mem_filter.mpr ⟨mem_univ _, show (layer C j b).card < 5 by omega⟩))
    exact ⟨x, mem_filter.mpr ⟨hx, by rw [hxj]; exact mb⟩, hxj⟩
  have total : ∑ _j : Dir, (s-1) ≤ ∑ _x ∈ layer C i a, s := by
    apply (sum_le_sum (fun j _ => lower j)).trans
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [sum_boole, Nat.cast_id]
    exact through_le size mn p hs many x (mem_filter.mp hx).1
  rw [sum_const, card_univ, Fintype.card_fin, sum_const, h, smul_eq_mul, smul_eq_mul] at total
  rcases hs with rfl|rfl <;> omega

end Balance

theorem balance {C : Code} (size : C.card = 20) (p : PairBound C 7)
    (q : Minimum C 3 → PairBound C 8) : Balanced C := by
  have h2 := Balance.minimum_two size p
  have h3 : Minimum C 3 := by
    intro i a
    have h := h2 i a
    by_contra n
    exact Balance.no_min size h2 p (Or.inl rfl) i a (by omega)
  have h4 : Minimum C 4 := by
    intro i a
    have h := h3 i a
    by_contra n
    exact Balance.no_min size h3 (q h3) (Or.inr rfl) i a (by omega)
  intro i a
  have h := h4 i a
  by_contra n
  have t : ∑ _b : Sym, (4:ℕ) < ∑ b : Sym, (layer C i b).card :=
    Finset.sum_lt_sum (fun b _ => h4 i b) ⟨a,Finset.mem_univ _,by omega⟩
  rw [Balance.totals, size, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at t
  omega

end K563
end

/-! Words in four coordinates and the encoding of five-row matrices. -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563
abbrev Symbol := Fin 5
structure Word4 where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
deriving Repr, DecidableEq, Inhabited

def delta (x y : Symbol) : Nat := if x = y then 0 else 1
def dist4 (x y : Word4) : Nat :=
  delta x.a y.a + delta x.b y.b + delta x.c y.c + delta x.d y.d
abbrev Five := Fin 5 → Fin 5
namespace Shapes
abbrev Matrix := Fin 4 → Five
def ren (f : Five) (i : Symbol) : Symbol :=
  if f i = f 0 then 0 else if f i = f 1 then 1 else if f i = f 2 then 2 else
    if f i = f 3 then 3 else 4
def colNum (f : Five) : Nat :=
  (((((f 0).val * 5 + (f 1).val) * 5 + (f 2).val) * 5 + (f 3).val) * 5 + (f 4).val)
def score (A : Matrix) : Nat :=
  ((colNum (A 0) * 3125 + colNum (A 1)) * 3125 + colNum (A 2)) * 3125 + colNum (A 3)
def move (A : Matrix) (r : Five) (c : Fin 4 → Fin 4) : Matrix :=
  fun j => ren (A (c j) ∘ r)
def Minimal (A : Matrix) : Prop :=
  ∀ (r : Symbol ≃ Symbol) (c : Fin 4 ≃ Fin 4), score A ≤ score (move A r c)
def row (A : Matrix) (i : Symbol) : Word4 := ⟨A 0 i,A 1 i,A 2 i,A 3 i⟩
end Shapes
namespace Shapes
def fees (h : Fin 4 → Symbol → Nat) (x : Word4) : Nat :=
  h 0 x.a + h 1 x.b + h 2 x.c + h 3 x.d
def lines (w : Word4 → Nat) (x : Word4) : Nat :=
  (∑ a, w ⟨a,x.b,x.c,x.d⟩) + (∑ b, w ⟨x.a,b,x.c,x.d⟩) +
  (∑ c, w ⟨x.a,x.b,c,x.d⟩) + (∑ d, w ⟨x.a,x.b,x.c,d⟩)
end Shapes
namespace Shapes

/-- Extend a bijection of the used symbols to a permutation of the alphabet. -/
theorem permOfSameFibers (f g : Five) (hf : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ e : Symbol ≃ Symbol, ∀ i, e (f i) = g i := by
  have aux (S : Finset Symbol) : ∃ e : Symbol ≃ Symbol, ∀ i ∈ S, e (f i) = g i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨e,h⟩ := ih
      let t := Equiv.swap (e (f i)) (g i)
      refine ⟨e.trans t,?_⟩
      intro j hj
      rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Equiv.swap_apply_left _ _
      by_cases eq : f j = f i
      · rw [eq,(hf j i).mp eq]
        exact Equiv.swap_apply_left _ _
      have ne₁ : e (f j) ≠ e (f i) := fun x => eq (e.injective x)
      have ne₂ : e (f j) ≠ g i := by rw [h j hj]; exact mt (hf j i).mpr eq
      exact (Equiv.swap_apply_of_ne_of_ne ne₁ ne₂).trans (h j hj)
  obtain ⟨e,h⟩ := aux Finset.univ
  exact ⟨e,fun i => h i (Finset.mem_univ _)⟩

theorem ren_fibers (f : Five) (i j : Symbol) :
    f i = f j ↔ ren f i = ren f j := by
  have hit (k : Symbol) : f (ren f k) = f k := by
    unfold ren
    split
    · exact Eq.symm (by assumption)
    split
    · exact Eq.symm (by assumption)
    split
    · exact Eq.symm (by assumption)
    split
    · exact Eq.symm (by assumption)
    · have ns : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
        exact ⟨fun e => (by subst k; contradiction),fun e => (by subst k; contradiction),
          fun e => (by subst k; contradiction),fun e => (by subst k; contradiction)⟩
      have aux : ∀ t : Symbol, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 → t = 4 := by decide
      rw [aux k ns]
  constructor
  · intro h
    simp only [ren,h]
  · intro h
    exact (hit i).symm.trans ((congrArg f h).trans (hit j))

theorem ren_perm (f : Five) :
    ∃ e : Symbol ≃ Symbol, ∀ i, e (f i) = ren f i :=
  permOfSameFibers f (ren f) (ren_fibers f)

theorem ren_comp (f r : Five) : ren (ren f ∘ r) = ren (f ∘ r) := by
  ext i
  have eq (x y : Symbol) : (ren f ∘ r) x = (ren f ∘ r) y ↔ (f ∘ r) x = (f ∘ r) y :=
    (ren_fibers f (r x) (r y)).symm
  simp only [ren,eq]

end Shapes
end K563
end

/-! Double counting for mixed coverings of H(4,5).
The lists retain multiplicities even when some projected words coincide. -/

section
namespace K563

def pt (a b c d : Sym) : W4 := ![a,b,c,d]

def gain (r : ℕ) (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (y : W4) : ℕ :=
  (∑ a, ∑ b, ∑ c, ∑ d,
    if hammingDist (pt a b c d) y ≤ r then w (pt a b c d) else 0) +
  ∑ j, h j (y j)

private def supply (L : List W4) (r : ℕ) (w : W4 → ℕ) (x : W4) :=
  (L.map fun y => if hammingDist x y ≤ r then w x else 0).sum

private theorem supply_one {L : List W4} {r : ℕ} (w : W4 → ℕ) (x : W4)
    (hit : ∃ y ∈ L, hammingDist x y ≤ r) :
    w x ≤ supply L r w x := by
  obtain ⟨y, hy, hd⟩ := hit
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨y, hy, ite_eq_left hd⟩)

private theorem layer_charge (L : List W4) (y : W4) (j : Fin 4) (a : Sym) (t : ℕ) :
    freq (y :: L) j a * t = (if y j = a then t else 0) + freq L j a * t := by
  by_cases he : y j = a
  · simp [freq, he, Nat.add_mul, Nat.add_comm]
  · simp [freq, he]

private theorem total_le (L : List W4) (r : ℕ) (w : W4 → ℕ)
    (h : Fin 4 → Sym → ℕ) (cap : ℕ) (lim : ∀ y ∈ L, gain r w h y ≤ cap) :
    (∑ a, ∑ b, ∑ c, ∑ d, supply L r w (pt a b c d)) +
      (∑ j, ∑ a, freq L j a * h j a) ≤ L.length * cap := by
  induction L with
  | nil => simp [supply, freq]
  | cons y L ih =>
    have hy := lim y List.mem_cons_self
    have hl := ih (fun z hz => lim z (List.mem_cons_of_mem _ hz))
    simp only [supply, List.map_cons, List.sum_cons, layer_charge, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.length_cons, Nat.succ_mul]
    rw [Nat.add_add_add_comm, Nat.add_comm (L.length * cap)]
    exact Nat.add_le_add hy hl

/-- Any completion by large centers B and small centers S must supply the
point and layer demands left by the fixed large centers F. -/
theorem weight_le (F B S : List W4) (k : ℕ) (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ)
    (b s : ℕ) (cov : Mixed (F ++ B) S) (lo : ∀ j a, k ≤ freq ((F ++ B) ++ S) j a)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → w x = 0)
    (big : ∀ y ∈ B, gain 2 w h y ≤ b) (small : ∀ y ∈ S, gain 1 w h y ≤ s) :
    (∑ a, ∑ b, ∑ c, ∑ d, w (pt a b c d)) +
    (∑ j, ∑ a, (k - freq F j a) * h j a) ≤ B.length * b + S.length * s := by
  have points (x : W4) : w x ≤ supply B 2 w x + supply S 1 w x := by
    rcases cov x with ⟨y, hy, hd⟩ | hs
    · rcases List.mem_append.mp hy with hf | hb
      · rw [zero y hf x hd]
        exact Nat.zero_le _
      · exact (supply_one w x ⟨y, hb, hd⟩).trans (Nat.le_add_right _ _)
    · exact (supply_one w x hs).trans (Nat.le_add_left _ _)
  have layers (j : Fin 4) (a : Sym) :
      (k - freq F j a) * h j a ≤ freq B j a * h j a + freq S j a * h j a := by
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    have hh := lo j a
    simp only [freq, List.filter_append, List.length_append] at hh ⊢
    omega
  apply le_trans _ (Nat.add_le_add (total_le B 2 w h b big) (total_le S 1 w h s small))
  rw [Nat.add_add_add_comm]
  apply Nat.add_le_add
  · simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => points (pt a b c d)
  · simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => layers j a

end K563
end

/-! Normalizing five prescribed large centers by Hamming isometries. -/

section
namespace K563
open Shapes

def rows (A : Matrix) : List W4 :=
  [fun j => A j 0, fun j => A j 1, fun j => A j 2, fun j => A j 3, fun j => A j 4]

theorem mem_rows (x : W4) (A : Matrix) :
    x ∈ rows A ↔ ∃ i : Sym, x = fun j => A j i := by
  simp [rows, Sym, Fin.exists_fin_succ]

/-- Choose row and column orders minimizing the score after symbol renaming.
The indexing permutations do not require distinct rows. -/
theorem minimize_rows (A : Matrix) :
    ∃ (r : Sym ≃ Sym) (c : Fin 4 ≃ Fin 4),
      Minimal (move A r c) ∧ (∀ j, ren (move A r c j) = move A r c j) := by
  classical
  let p (n : ℕ) := ∃ (r : Sym ≃ Sym) (c : Fin 4 ≃ Fin 4), score (move A r c) = n
  have ok : ∃ n, p n := ⟨_, Equiv.refl _, Equiv.refl _, rfl⟩
  obtain ⟨r, c, h⟩ := Nat.find_spec ok
  refine ⟨r, c, ?_, ?_⟩
  · intro s t
    have eq : move (move A r c) s t = move A (s.trans r) (t.trans c) := by
      funext j
      exact ren_comp (A (c (t j)) ∘ r) s
    rw [h, eq]
    exact Nat.find_min' ok ⟨_, _, rfl⟩
  · intro j
    exact ren_comp (A (c j) ∘ r) id

def transform (c : Fin 4 ≃ Fin 4) (s : Fin 4 → Sym ≃ Sym) (x : W4) : W4 :=
  fun j => s j (x (c j))

theorem transform_dist (c : Fin 4 ≃ Fin 4) (s : Fin 4 → Sym ≃ Sym) (x y : W4) :
    hammingDist (transform c s x) (transform c s y) = hammingDist x y := by
  simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter, transform,
    ne_eq, Equiv.apply_eq_iff_eq]
  exact c.sum_comp (fun j => if x j ≠ y j then (1 : ℕ) else 0)

theorem transform_surj (c : Fin 4 ≃ Fin 4) (s : Fin 4 → Sym ≃ Sym) :
    Function.Surjective (transform c s) := by
  intro y
  refine ⟨fun i => (s (c.symm i)).symm (y (c.symm i)), ?_⟩
  funext j
  simp [transform]

/-- Move the five fixed rows, applying the same isometry to all other centers. -/
theorem normalize_mixed (A : Matrix) (B S : List W4) (cov : Mixed (rows A ++ B) S)
    (r : Sym ≃ Sym) (c : Fin 4 ≃ Fin 4) :
    ∃ s : Fin 4 → Sym ≃ Sym, Mixed (rows (move A r c) ++ B.map (transform c s))
      (S.map (transform c s)) := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice
    (fun j => ren_perm (A (c j) ∘ r))
  refine ⟨s, ?_⟩
  intro w
  obtain ⟨x, rfl⟩ := transform_surj c s w
  rcases cov x with ⟨y, hy, hd⟩ | ⟨y, hy, hd⟩
  · left
    refine ⟨transform c s y, List.mem_append.mpr ?_, (transform_dist c s x y).le.trans hd⟩
    rcases List.mem_append.mp hy with ha | hb
    · left
      obtain ⟨i, rfl⟩ := (mem_rows y A).mp ha
      obtain ⟨k, rfl⟩ := r.surjective i
      exact (mem_rows _ _).mpr ⟨k, funext fun j => hs j k⟩
    · exact Or.inr (List.mem_map_of_mem hb)
  · exact Or.inr ⟨_, List.mem_map_of_mem hy, (transform_dist c s x y).le.trans hd⟩

/-- It suffices to exclude a single extra large center over each normalized matrix. -/
theorem six_normalize
    (reject : ∀ A : Matrix, Minimal A → (∀ j, ren (A j) = A j) →
      ∀ (y : W4) (S : List W4), S.length = 14 → ¬ Mixed (rows A ++ [y]) S) :
    NoMixed 6 14 0 := by
  intro big S len count _ cov
  obtain ⟨a, _, rfl, h5⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨b, _, rfl, h4⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨c, _, rfl, h3⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨d, _, rfl, h2⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e, _, rfl, h1⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h1
  let A : Matrix := fun j => ![a j, b j, c j, d j, e j]
  obtain ⟨r, t, hm, hn⟩ := minimize_rows A
  obtain ⟨s, h⟩ := normalize_mixed A [y] S cov r t
  exact reject _ hm hn (transform t s y) _ (by rw [List.length_map, count]) h

end K563
end

/-! Express both mixed ball sums in terms of the coordinate-line operator. -/

section
namespace K563
open Shapes

def packWord (x : W4) : Word4 := ⟨x 0, x 1, x 2, x 3⟩

theorem dist_pack (x y : W4) :
    hammingDist x y = dist4 (packWord y) (packWord x) := by
  calc
    hammingDist x y = ∑ i : Fin 4, delta (y i) (x i) := by
      simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x i = y i
      · simp [h, delta]
      · simp [h, Ne.symm h, delta]
    _ = dist4 (packWord y) (packWord x) := by
      simp [Fin.sum_univ_succ, dist4, packWord, Nat.add_assoc]

private def hit (r : ℕ) (w : Word4 → ℕ) (x y : Word4) :=
  if dist4 x y ≤ r then w y else 0

private theorem gain_eq (r : ℕ) (w : Word4 → ℕ) (y : W4) :
    gain r (w ∘ packWord) (fun _ _ => 0) y =
      ∑ a, ∑ b, ∑ c, ∑ d, hit r w (packWord y) ⟨a,b,c,d⟩ := by
  simp only [gain, dist_pack, Function.comp_apply, Finset.sum_const_zero, add_zero]
  rfl

private theorem one_eq (w : Word4 → ℕ) (x : Word4) (a b c d : Symbol) :
    hit 1 w x ⟨a,b,c,d⟩ +
    (if x.d=d ∧ x.c=c ∧ x.b=b ∧ x.a=a then 3*w x else 0) =
    (if x.d = d ∧ x.c = c ∧ x.b = b then w ⟨a,x.b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.c = c ∧ x.a = a then w ⟨x.a,b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.b = b ∧ x.a = a then w ⟨x.a,x.b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.b = b ∧ x.a = a then w ⟨x.a,x.b,x.c,d⟩ else 0) := by
  by_cases ha : x.a = a <;> by_cases hb : x.b = b <;>
    by_cases hc : x.c = c <;> by_cases hd : x.d = d <;>
      simp [hit,dist4,delta,ha,hb,hc,hd]
  have ex : x = ⟨a,b,c,d⟩ := by rw [← ha,← hb,← hc,← hd]
  rw [ex]
  omega

theorem gain_one (w : Word4 → ℕ) (y : W4) :
    gain 1 (w ∘ packWord) (fun _ _ => 0) y + 3 * w (packWord y) =
      lines w (packWord y) := by
  have H := congrArg (fun G : Symbol → Symbol → Symbol → Symbol → ℕ =>
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d) (funext fun a => funext fun b => funext fun c =>
      funext fun d => one_eq w (packWord y) a b c d)
  rw [gain_eq]
  simpa [Finset.sum_add_distrib, ite_and, lines] using H

private def planes (w : Word4 → Nat) (x : Word4) :=
  (∑ a, ∑ b, w ⟨a,b,x.c,x.d⟩) +
  (∑ a, ∑ c, w ⟨a,x.b,c,x.d⟩) +
  (∑ a, ∑ d, w ⟨a,x.b,x.c,d⟩) +
  (∑ b, ∑ c, w ⟨x.a,b,c,x.d⟩) +
  (∑ b, ∑ d, w ⟨x.a,b,x.c,d⟩) +
  (∑ c, ∑ d, w ⟨x.a,x.b,c,d⟩)

private theorem lines_lines (v : Word4 → Nat) (x : Word4) :
    lines (lines v) x = 5 * lines v x + 2 * planes v x := by
  simp only [lines,planes,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Finset.sum_comm (f := fun b a => v ⟨a,b,x.c,x.d⟩),
    Finset.sum_comm (f := fun c a => v ⟨a,x.b,c,x.d⟩),
    Finset.sum_comm (f := fun d a => v ⟨a,x.b,x.c,d⟩),
    Finset.sum_comm (f := fun c b => v ⟨x.a,b,c,x.d⟩),
    Finset.sum_comm (f := fun d b => v ⟨x.a,b,x.c,d⟩),
    Finset.sum_comm (f := fun d c => v ⟨x.a,x.b,c,d⟩)]
  omega

private theorem two_eq (w : Word4 → ℕ) (x : Word4) (a b c d : Symbol) :
    hit 2 w x ⟨a,b,c,d⟩ + 2 * hit 1 w x ⟨a,b,c,d⟩ +
    (if x.d=d ∧ x.c=c ∧ x.b=b ∧ x.a=a then 3*w x else 0) =
    (if x.d = d ∧ x.c = c then w ⟨a,b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.b = b then w ⟨a,x.b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.b = b then w ⟨a,x.b,x.c,d⟩ else 0) +
    (if x.d = d ∧ x.a = a then w ⟨x.a,b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.a = a then w ⟨x.a,b,x.c,d⟩ else 0) +
    (if x.b = b ∧ x.a = a then w ⟨x.a,x.b,c,d⟩ else 0) := by
  by_cases ha : x.a = a <;> by_cases hb : x.b = b <;>
    by_cases hc : x.c = c <;> by_cases hd : x.d = d <;>
      simp [hit,dist4,delta,ha,hb,hc,hd]
  · have ex : x = ⟨a,b,c,d⟩ := by rw [← ha,← hb,← hc,← hd]
    rw [ex]
    omega
  all_goals omega

theorem gain_two (w : Word4 → ℕ) (y : W4) :
    2 * gain 2 (w ∘ packWord) (fun _ _ => 0) y + 9 * lines w (packWord y) =
      lines (lines w) (packWord y) + 6 * w (packWord y) := by
  have H := congrArg (fun G : Symbol → Symbol → Symbol → Symbol → ℕ =>
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d) (funext fun a => funext fun b => funext fun c =>
      funext fun d => two_eq w (packWord y) a b c d)
  have hs : gain 2 (w ∘ packWord) (fun _ _ => 0) y +
      2 * gain 1 (w ∘ packWord) (fun _ _ => 0) y + 3 * w (packWord y) =
      planes w (packWord y) := by
    rw [gain_eq, gain_eq]
    simpa [Finset.sum_add_distrib, ite_and, ← Finset.mul_sum, planes] using H
  rw [lines_lines]
  have h := gain_one w y
  omega

end K563
end

/-! Packed arithmetic on 625 fields, one per word in four coordinates. -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563
namespace Packed

/-! ### Arithmetic in 48-bit fields

The weights are stored in successive fields of a natural number.
The identities below reduce the operations on the whole number
to the corresponding operations on individual weights. -/

def dig (z i : Nat) := z >>> (48*i) &&& 281474976710655

theorem dig_zero (i : Nat) : dig 0 i = 0 := by simp [dig]

theorem dig_eq (z i : Nat) : dig z i = z / 281474976710656^i % 281474976710656 := by
  unfold dig
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 48

theorem dig_lt (a i : Nat) : dig a i < 281474976710656 := by
  rw [dig_eq]
  exact Nat.mod_lt _ (by decide)

theorem dig_first (a : Nat) : dig a 0 = a % 281474976710656 := by simp [dig_eq]

theorem dig_right (z k i : Nat) : dig (z >>> (48*k)) i = dig z (i+k) := by
  unfold dig
  rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (48*i)]

theorem dig_succ (a i : Nat) : dig a (i+1) = dig (a / 281474976710656) i := by
  rw [← dig_right, Nat.shiftRight_eq_div_pow]

theorem dig_left (z k i : Nat) :
    dig (z <<< (48*k)) i = if k ≤ i then dig z (i-k) else 0 := by
  rw [dig_eq, Nat.shiftLeft_eq, Nat.pow_mul]
  change z * 281474976710656^k / 281474976710656^i % 281474976710656 = _
  by_cases h : k ≤ i
  · rw [ite_eq_left h,dig_eq,show 281474976710656^i = 281474976710656^(i-k) * 281474976710656^k by
      rw [← Nat.pow_add,Nat.sub_add_cancel h], Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  · rw [ite_eq_right h, show 281474976710656^k = 281474976710656^(k-i-1) * 281474976710656 * 281474976710656^i by
      rw [← Nat.pow_succ, ← Nat.pow_add, show (k-i-1).succ + i = k by omega],
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), ← Nat.mul_assoc,
      Nat.mul_mod_left]

theorem dig_and (a b i : Nat) : dig (a &&& b) i = dig a i &&& dig b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dig,Nat.testBit_and,Nat.testBit_shiftRight]
  cases Nat.testBit 281474976710655 j <;> simp

theorem dig_or (a b i : Nat) : dig (a ||| b) i = dig a i ||| dig b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dig,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
  cases Nat.testBit 281474976710655 j <;> simp

theorem dig_mask (n i : Nat) :
    dig (2^(48*n)-1) i = if i < n then 281474976710655 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold dig
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show 281474976710655 = 2^48-1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases a : i < n
  · rw [ite_eq_left a,Nat.testBit_two_pow_sub_one]
    by_cases b : j < 48
    · simp [b,show 48*i+j < 48*n by omega]
    · simp [b]
  · simp [a,show ¬48*i+j < 48*n by omega]

theorem dig_add {a b : Nat} (h : ∀ i, dig a i + dig b i < 281474976710656) (i : Nat) :
    dig (a+b) i = dig a i + dig b i := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [dig_first] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0
    rw [dig_first,dig_first] at h0
    rw [dig_succ, dig_succ, dig_succ, Nat.add_div (by decide),
      ite_eq_right (Nat.not_le.mpr h0), Nat.add_zero]
    exact ih fun j => by rw [← dig_succ,← dig_succ]; exact h _

theorem dig_mul (z k : Nat) (h : ∀ i, dig z i * k < 281474976710656) (i : Nat) :
    dig (z*k) i = dig z i * k := by
  induction k generalizing i with
  | zero => simp [dig_zero]
  | succ k ih =>
    have hk (j : Nat) : dig z j * k < 281474976710656 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ k)) (h j)
    have eq := ih hk
    have lo (j : Nat) : dig (z*k) j + dig z j < 281474976710656 := by
      rw [eq,← Nat.mul_succ]
      exact h j
    rw [Nat.mul_succ,Nat.mul_succ,dig_add lo,eq]

theorem le_of_dig_le {a b : Nat} (h : ∀ i, dig b i ≤ dig a i) : b ≤ a := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · omega
    have aux : b / 281474976710656 ≤ a / 281474976710656 := by
      apply ih _ (show b / 281474976710656 < b by omega)
      intro j
      rw [← dig_succ,← dig_succ]
      exact h _
    have h0 := h 0
    rw [dig_first,dig_first] at h0
    omega

theorem dig_sub {a b : Nat} (h : ∀ i, dig b i ≤ dig a i) (i : Nat) :
    dig (a-b) i = dig a i - dig b i := by
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [dig_first] at h0 ⊢
    have := le_of_dig_le h
    omega
  | succ i ih =>
    have h0 := h 0
    rw [dig_first,dig_first] at h0
    have := le_of_dig_le h
    rw [dig_succ, dig_succ, dig_succ,show (a-b)/281474976710656 = a/281474976710656 - b/281474976710656 by omega]
    exact ih fun j => by rw [← dig_succ,← dig_succ]; exact h _

private theorem dig_mod_aux (n z : Nat) (h : z < 281474976710656^n) :
    z % 281474976710655 ≤ ∑ i ∈ Finset.range n, dig z i := by
  induction n generalizing z with
  | zero => simp at h; subst z; simp
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have lo := ih (z / 281474976710656) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    rw [Finset.sum_range_succ']
    simp only [dig_succ,dig_first]
    have eq : z % 281474976710655 = (z / 281474976710656 % 281474976710655 + z % 281474976710656) % 281474976710655 := by
      rw [Nat.mod_add_mod]
      have cut : z = z/281474976710656 + z%281474976710656 + 281474976710655*(z/281474976710656) := by omega
      exact (congrArg (fun x => x % 281474976710655) cut).trans (Nat.add_mul_mod_self_left _ _ _)
    rw [eq]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_right lo _)

set_option exponentiation.threshold 1024 in
theorem dig_mod (z : Nat) (h : z < 2^(48*625)) :
    z % 281474976710655 ≤ ∑ i ∈ Finset.range 625, dig z i := by
  rw [Nat.pow_mul] at h
  exact dig_mod_aux _ _ h

end Packed

namespace Packed

def ones : Nat := (2^30000-1)/281474976710655
def idx (x : Word4) : Nat := 125*x.a.val + 25*x.b.val + 5*x.c.val + x.d.val
def atW (z : Nat) (x : Word4) := dig z (idx x)
def band (s t : Nat) := (2^(48*s)-1) * ((2^30000-1)/(2^(240*s)-1)) <<< (48*(s*t))

theorem idx_lt (x : Word4) : idx x < 625 := by
  unfold idx
  have := x.a.isLt
  have := x.b.isLt
  have := x.c.isLt
  have := x.d.isLt
  omega

theorem dig_full (x : Nat) (h : x < 281474976710656) : x &&& 281474976710655 = x := by
  exact (Nat.and_two_pow_sub_one_eq_mod x 48).trans (Nat.mod_eq_of_lt h)

theorem band_eq (s t i : Nat) (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125)
    (ht : t < 5) (hi : i < 625) :
    dig (band s t) i = if i / s % 5 = t then 281474976710655 else 0 := by
  have small : ∀ (u : Fin 4) (t : Fin 5) (i : Fin 625),
      dig (band (5^u.val) t.val) i.val =
      if i.val / (5^u.val) % 5 = t.val then 281474976710655 else 0 := by decide +kernel
  rcases hs with rfl|rfl|rfl|rfl
  · exact small 0 ⟨_,ht⟩ ⟨_,hi⟩
  · exact small 1 ⟨_,ht⟩ ⟨_,hi⟩
  · exact small 2 ⟨_,ht⟩ ⟨_,hi⟩
  · exact small 3 ⟨_,ht⟩ ⟨_,hi⟩

end Packed

namespace Packed

/-! ### Four line sums in parallel

For stride s we first sum five fields spaced s positions apart.
Only the sum at the first field of each line is retained. The shifts
in copyLine duplicate this sum at all five positions. -/

def window (z s : Nat) : Nat :=
  let y := z + (z >>> (48*s))
  y + (y >>> (48*(2*s))) + (z >>> (48*(4*s)))

private theorem window_eq (z s : Nat) (hz : ∀ i, dig z i ≤ 335544300) (i : Nat) :
    dig (window z s) i = ∑ a : Symbol, dig z (i + a.val*s) := by
  let y := z + (z >>> (48*s))
  have two (k : Nat) : dig y k = dig z k + dig z (k+s) := by
    have bound (j : Nat) : dig z j + dig (z >>> (48*s)) j < 281474976710656 := by
      rw [dig_right]
      have := hz j
      have := hz (j+s)
      omega
    unfold y; rw [dig_add bound,dig_right]
  have cap (k : Nat) : dig y k ≤ 671088600 := by
    rw [two]
    exact Nat.add_le_add (hz _) (hz _)
  let t := y + (y >>> (48*(2*s)))
  have four (k : Nat) : dig t k = dig y k + dig y (k+2*s) := by
    have bound (j : Nat) : dig y j + dig (y >>> (48*(2*s))) j < 281474976710656 := by
      rw [dig_right]
      have := cap j
      have := cap (j+2*s)
      omega
    unfold t
    rw [dig_add bound,dig_right]
  have bound (j : Nat) : dig t j + dig (z >>> (48*(4*s))) j < 281474976710656 := by
    rw [four,dig_right]
    have := cap j
    have := cap (j+2*s)
    have := hz (j+4*s)
    omega
  change dig (t + (z >>> (48*(4*s)))) i = _
  rw [dig_add bound,dig_right,four,two,two]
  simp [Fin.sum_univ_succ, Nat.add_assoc, show 2*s+s = 3*s by omega]

def copyLine (y s : Nat) : Nat :=
  let t := y &&& band s 0
  (t ||| (t <<< (48*(s*1))) ||| (t <<< (48*(s*2))) |||
     (t <<< (48*(s*3))) ||| (t <<< (48*(s*4)))) &&& (2^(48*625)-1)

private theorem copyLine_eq (y s : Nat) (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125)
    (i : Nat) (hi : i < 625) :
    dig (copyLine y s) i = dig y (i - s*(i/s%5)) := by
  let t := y &&& band s 0
  have localEq (a : Nat) (ha : a < 5) :
      dig (t <<< (48*(s*a))) i =
      if i/s%5 = a then dig y (i-s*a) else 0 := by
    have char : (s*a ≤ i ∧ (i-s*a)/s%5 = 0) ↔ i/s%5 = a := by
      rcases hs with rfl|rfl|rfl|rfl <;> omega
    rw [dig_left]
    by_cases step : s*a ≤ i
    · rw [ite_eq_left step]
      unfold t
      rw [dig_and,band_eq _ _ _ hs (by decide) (by omega)]
      by_cases eq : i/s%5 = a
      · rw [ite_eq_left eq,ite_eq_left (char.mpr eq).2,dig_full _ (dig_lt _ _)]
      · rw [ite_eq_right eq,ite_eq_right (fun f => eq (char.mp ⟨step,f⟩)),Nat.and_zero]
    · rw [ite_eq_right step, ite_eq_right (fun f => step (char.mpr f).1)]
  have start : dig t i = if i/s%5 = 0 then dig y i else 0 := by
    simpa using localEq 0 (by decide)
  change dig ((t ||| (t <<< (48*(s*1))) ||| (t <<< (48*(s*2))) |||
     (t <<< (48*(s*3))) ||| (t <<< (48*(s*4)))) &&& (2^(48*625)-1)) i = _
  rw [dig_and, dig_mask, ite_eq_left hi,dig_full _ (dig_lt _ _)]
  simp only [dig_or,start,localEq 1 (by decide),localEq 2 (by decide),
    localEq 3 (by decide),localEq 4 (by decide)]
  have cases : i/s%5 = 0 ∨ i/s%5 = 1 ∨ i/s%5 = 2 ∨ i/s%5 = 3 ∨ i/s%5 = 4 := by omega
  rcases cases with h|h|h|h|h <;> simp [h]

def lineSum (z s : Nat) := copyLine (window z s) s

private theorem lineSum_eq (z s : Nat) (hz : ∀ i, dig z i ≤ 335544300)
    (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125) (i : Nat) (hi : i < 625) :
    dig (lineSum z s) i = ∑ a : Symbol, dig z (i - s*(i/s%5) + a.val*s) := by
  rw [lineSum,copyLine_eq _ _ hs _ hi,window_eq _ _ hz]

private theorem lineSum_bound (z s : Nat) (hz : ∀ i, dig z i ≤ 335544300)
    (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125) (i : Nat) :
    dig (lineSum z s) i ≤ 1677721500 := by
  by_cases hi : i < 625
  · rw [lineSum_eq _ _ hz hs _ hi]
    exact (Finset.sum_le_sum (g := fun _ => 335544300) (fun a _ => hz _)).trans
      (by rw [Finset.sum_const,Finset.card_fin,smul_eq_mul])
  · unfold lineSum copyLine
    rw [dig_and, dig_mask, ite_eq_right hi, Nat.and_zero]
    exact Nat.zero_le _

def packedLines (z : Nat) : Nat :=
  lineSum z 125 + lineSum z 25 + lineSum z 5 + lineSum z 1

private theorem dig_lines (z : Nat) (hz : ∀ i, dig z i ≤ 335544300) (i : Nat) :
    dig (packedLines z) i = dig (lineSum z 125) i + dig (lineSum z 25) i +
      dig (lineSum z 5) i + dig (lineSum z 1) i := by
  have cap (j : Nat) := And.intro (lineSum_bound z 125 hz (by decide) j)
    (And.intro (lineSum_bound z 25 hz (by decide) j) (And.intro (lineSum_bound z 5 hz (by decide) j)
      (lineSum_bound z 1 hz (by decide) j)))
  have a (j : Nat) : dig (lineSum z 125) j + dig (lineSum z 25) j < 281474976710656 := by
    have := cap j
    omega
  have b (j : Nat) : dig (lineSum z 125 + lineSum z 25) j + dig (lineSum z 5) j < 281474976710656 := by
    rw [dig_add a]
    have := cap j
    omega
  have c (j : Nat) : dig (lineSum z 125 + lineSum z 25 + lineSum z 5) j +
      dig (lineSum z 1) j < 281474976710656 := by
    rw [dig_add b,dig_add a]
    have := cap j
    omega
  rw [packedLines,dig_add c,dig_add b,dig_add a]

theorem packedLines_small (z : Nat) (hz : ∀ i, dig z i ≤ 16777215) (i : Nat) :
    dig (packedLines z) i ≤ 335544300 := by
  have hi (j : Nat) : dig z j ≤ 335544300 := (hz j).trans (by decide)
  have bound (s : Nat) (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125) :
      dig (lineSum z s) i ≤ 83886075 := by
    by_cases lt : i < 625
    · rw [lineSum_eq _ _ hi hs _ lt]
      exact (Finset.sum_le_sum (g := fun _ => 16777215) (fun a _ => hz _)).trans
        (by rw [Finset.sum_const,Finset.card_fin,smul_eq_mul])
    · unfold lineSum copyLine
      rw [dig_and, dig_mask, ite_eq_right lt, Nat.and_zero]
      exact Nat.zero_le _
  rw [dig_lines z hi]
  have := bound 125 (by decide)
  have := bound 25 (by decide)
  have := bound 5 (by decide)
  have := bound 1 (by decide)
  omega

theorem packedLines_bound (z : Nat) (hz : ∀ i, dig z i ≤ 335544300) (i : Nat) :
    dig (packedLines z) i ≤ 6710886000 := by
  rw [dig_lines z hz]
  have := lineSum_bound z 125 hz (by decide) i
  have := lineSum_bound z 25 hz (by decide) i
  have := lineSum_bound z 5 hz (by decide) i
  have := lineSum_bound z 1 hz (by decide) i
  omega

theorem packedLines_eq (z : Nat) (hz : ∀ i, dig z i ≤ 335544300) (x : Word4) :
    atW (packedLines z) x = Shapes.lines (atW z) x := by
  unfold atW Shapes.lines
  rw [dig_lines z hz,lineSum_eq _ _ hz (by decide) _ (idx_lt x),
    lineSum_eq _ _ hz (by decide) _ (idx_lt x),lineSum_eq _ _ hz (by decide) _ (idx_lt x),
    lineSum_eq _ _ hz (by decide) _ (idx_lt x)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (dig z)
    simp only [idx]
    have := x.a.isLt
    have := x.b.isLt
    have := x.c.isLt
    have := x.d.isLt
    omega

end Packed

namespace Packed
open Shapes

set_option exponentiation.threshold 1024 in
theorem digitOnes (i : Nat) : dig ones i = if i < 625 then 1 else 0 := by
  split
  next h =>
    have t : ∀ i : Fin 625, dig ones i.val = 1 := by decide +kernel
    exact t ⟨i,h⟩
  next h =>
    have low : ones < 281474976710656^625 := by decide +kernel
    have le : ones < 281474976710656^i :=
      low.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [dig_eq,Nat.div_eq_of_lt le]

theorem broadcast (u i : Nat) (h : u < 281474976710656) :
    dig (ones*u) i = if i < 625 then u else 0 := by
  rw [dig_mul _ _ (by intro j; rw [digitOnes]; split <;> simp_all), digitOnes]
  split <;> simp

theorem coords (x : Word4) :
    idx x / 125 % 5 = x.a.val ∧ idx x / 25 % 5 = x.b.val ∧
    idx x / 5 % 5 = x.c.val ∧ idx x / 1 % 5 = x.d.val := by
  have := x.a.isLt
  have := x.b.isLt
  have := x.c.isLt
  have := x.d.isLt
  unfold idx
  omega

def plane (x : Word4) : Nat :=
  let a := band 125 x.a.val
  let b := band 25 x.b.val
  let c := band 5 x.c.val
  let d := band 1 x.d.val
  (a &&& b) ||| ((a ||| b) &&& (c ||| d)) ||| (c &&& d)

theorem plane_eq (y x : Word4) : atW (plane y) x =
    if dist4 y x ≤ 2 then 281474976710655 else 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := coords x
  simp only [atW,plane,dig_or,dig_and,
    band_eq 125 _ _ (by decide) y.a.isLt (idx_lt x),
    band_eq 25 _ _ (by decide) y.b.isLt (idx_lt x),
    band_eq 5 _ _ (by decide) y.c.isLt (idx_lt x),
    band_eq 1 _ _ (by decide) y.d.isLt (idx_lt x),ha,hb,hc,hd,Fin.val_inj]
  by_cases a : y.a = x.a <;> by_cases b : y.b = x.b <;>
    by_cases c : y.c = x.c <;> by_cases d : y.d = x.d <;>
    simp [dist4,delta,a,b,c,d,eq_comm (a:=x.a),eq_comm (a:=x.b),
      eq_comm (a:=x.c),eq_comm (a:=x.d)]

def layerWeight (n : Nat) (j : Fin 4) (t : Symbol) := (n >>> (24*(5*j.val+t.val))) % 16777216
def colWeight (s : Nat) (h : Symbol → Nat) : Nat :=
  let v (t : Symbol) := (ones * h t) &&& band s t.val
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4

theorem col_eq (s : Nat) (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125) (h : Symbol → Nat)
    (hh : ∀ t, h t < 16777216) (i : Nat) (hi : i < 625) (a : Symbol) (ha : i/s%5 = a.val) :
    dig (colWeight s h) i = h a := by
  have e (t : Symbol) : dig ((ones * h t) &&& band s t.val) i = if a = t then h t else 0 := by
    rw [dig_and, broadcast _ _ (by have := hh t; omega), band_eq _ _ _ hs t.isLt hi, ha,
      ite_eq_left hi]
    simp only [Fin.val_inj]
    split
    · exact dig_full _ (by have := hh t; omega)
    · simp
  simp only [colWeight,dig_or,e]
  have t : ∀ b : Symbol, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by decide
  rcases t a with rfl|rfl|rfl|rfl|rfl <;> simp

theorem col_bound (s : Nat) (hs : s = 1 ∨ s = 5 ∨ s = 25 ∨ s = 125) (h : Symbol → Nat)
    (hh : ∀ t, h t < 16777216) (i : Nat) : dig (colWeight s h) i ≤ 16777215 := by
  by_cases hi : i < 625
  · let t : Symbol := ⟨i/s%5, Nat.mod_lt _ (by decide)⟩
    rw [col_eq _ hs _ hh i hi t rfl]
    exact Nat.le_of_lt_succ (hh t)
  · have e (t : Symbol) : dig ((ones * h t) &&& band s t.val) i = 0 := by
      rw [dig_and, broadcast _ _ (by have := hh t; omega), ite_eq_right hi, Nat.zero_and]
    simp only [colWeight,dig_or,e]; decide

def packedFees (n : Nat) : Nat :=
  colWeight 125 (layerWeight n 0) + colWeight 25 (layerWeight n 1) +
  colWeight 5 (layerWeight n 2) + colWeight 1 (layerWeight n 3)

theorem feesFacts (n : Nat) :
    (∀ i, dig (packedFees n) i ≤ 67108860) ∧
    (∀ x, atW (packedFees n) x = fees (layerWeight n) x) := by
  have lh (j t) : layerWeight n j t < 16777216 := Nat.mod_lt _ (by decide)
  let a := colWeight 125 (layerWeight n 0)
  let b := colWeight 25 (layerWeight n 1)
  let c := colWeight 5 (layerWeight n 2)
  let d := colWeight 1 (layerWeight n 3)
  have ba : ∀ i, dig a i ≤ 16777215 := col_bound 125 (by decide) _ (lh 0)
  have bb : ∀ i, dig b i ≤ 16777215 := col_bound 25 (by decide) _ (lh 1)
  have bc : ∀ i, dig c i ≤ 16777215 := col_bound 5 (by decide) _ (lh 2)
  have bd : ∀ i, dig d i ≤ 16777215 := col_bound 1 (by decide) _ (lh 3)
  have ab := dig_add (a:=a) (b:=b) (by intro i; have := ba i; have := bb i; omega)
  have abc := dig_add (a:=a+b) (b:=c) (by intro i;rw [ab];have := ba i;have := bb i;have := bc i;omega)
  have e (i) : dig (packedFees n) i = dig a i + dig b i + dig c i + dig d i := by
    change dig (a+b+c+d) i = _
    rw [dig_add (a:=a+b+c) (b:=d) (by intro j;rw [abc,ab];have := ba j;have := bb j;have := bc j;have := bd j;omega),abc,ab]
  constructor
  · intro i;rw [e]; have := ba i;have := bb i; have := bc i;have := bd i;omega
  intro x
  obtain ⟨aa,ab,ac,ad⟩ := coords x
  unfold atW
  rw [e]
  unfold a b c d
  rw [col_eq 125 (by decide) _ (lh 0) _ (idx_lt x) _ aa,
    col_eq 25 (by decide) _ (lh 1) _ (idx_lt x) _ ab,
    col_eq 5 (by decide) _ (lh 2) _ (idx_lt x) _ ac,
    col_eq 1 (by decide) _ (lh 3) _ (idx_lt x) _ ad]
  rfl

end Packed

namespace Packed

private theorem blockSum (f : Nat → Nat) (n m : Nat) :
    (∑ i ∈ Finset.range (n*m), f i) =
    ∑ j : Fin n, ∑ k ∈ Finset.range m, f (j.val*m + k) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range m, f (j*m+k))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ _ n, ih]

theorem weight_total (z : Nat) (h : z < 2^(48*625)) :
    z % 281474976710655 ≤ ∑ a, ∑ b, ∑ c, ∑ d, atW z ⟨a,b,c,d⟩ := by
  apply (dig_mod z h).trans_eq
  rw [blockSum (dig z) 5 125]
  apply Finset.sum_congr rfl
  intro a _
  rw [blockSum _ 5 25]
  apply Finset.sum_congr rfl
  intro b _
  rw [blockSum _ 5 5]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro d _
  unfold atW
  apply congrArg (dig z)
  simp only [idx]
  omega

end Packed

namespace Packed
open Shapes

/-! ### Checking a pair of weight vectors

Each point weight occupies the low 24 bits of a 48-bit field.
The positive and negative terms in the formula for twice the gain
are computed in parallel. Bit 40 of each field tests the cap. -/

def crop (u : Nat) := u &&& (ones*16777215)

def guards (g r cap : Nat) :=
  (ones * (1099511627776+2*cap) - (g &&& (2^(48*625)-1)) + r) &&& (ones * 1099511627776)

theorem crop_small (u i : Nat) : dig (crop u) i ≤ 16777215 := by
  rw [crop,dig_and]
  apply Nat.and_le_right.trans
  rw [broadcast _ _ (by decide)]
  split <;> decide
theorem guard_bound (g r cap : Nat) (hc : cap < 4294967296)
    (hg : ∀ i, dig g i ≤ 10000000000)
    (hr : ∀ i, dig r i ≤ 4000000000)
    (test : guards g r cap = ones * 1099511627776) (x : Word4) :
    atW g x ≤ 2*cap + atW r x := by
  let cost := g &&& (2^(48*625)-1)
  let high := ones * (1099511627776 + 2*cap)
  have co (i : Nat) : dig cost i = if i < 625 then dig g i else 0 := by
    rw [show cost = g &&& (2^(48*625)-1) from rfl,dig_and,dig_mask]
    split
    · exact dig_full _ (dig_lt _ _)
    · exact Nat.and_zero _
  have hi (i : Nat) : dig high i = if i < 625 then 1099511627776 + 2*cap else 0 :=
    broadcast _ _ (by omega)
  have ok (i : Nat) : dig cost i ≤ dig high i := by
    rw [co,hi]
    have := hg i
    split <;> omega
  have add := dig_add (a:=high-cost) (b:=r) (by
    intro i
    rw [dig_sub ok,hi]
    have := hr i
    split <;> omega)
  have eq := congrArg (fun n => dig n (idx x)) test
  change dig ((high - cost + r) &&& (ones*1099511627776)) (idx x) =
    dig (ones*1099511627776) (idx x) at eq
  rw [dig_and,broadcast _ _ (by decide),ite_eq_left (idx_lt x)] at eq
  have big := eq.ge.trans Nat.and_le_left
  rw [add,dig_sub ok,hi,co,ite_eq_left (idx_lt x),ite_eq_left (idx_lt x)] at big
  have := hg (idx x)
  unfold atW
  omega

end Packed
end K563
end

/-! One unrestricted large center and fourteen small centers remain.
Only the final caps, support and strict inequality enter the inference. -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563.Six
open Shapes Packed
def blocked (A : Matrix) : Nat :=
  plane (row A 0) ||| plane (row A 1) ||| plane (row A 2) ||| plane (row A 3) ||| plane (row A 4)

def verify (A : Matrix) (u cap : Nat) : Bool :=
  let a := crop u
  let l := packedLines a
  let total := a % 281474976710655
  let b := total - (14*cap + 1)
  decide (cap < 4294967296) && decide (14*cap < total) && decide (b < 4294967296) &&
  (a &&& blocked A == 0) &&
  (guards (l*2) (a*6) cap == ones*1099511627776) &&
  (guards (packedLines l + a*6) (l*9) b == ones*1099511627776)
def clip (t : Nat) : Nat :=
  t &&& (((t >>> 47) &&& ones) * 140737488355327)

-- Multiplication by 1 + X + X² + X³ + X⁴ sums lines and copies the sums.
def mulLine (z s : Nat) :=
  let q := ((1 <<< (240*s))-1) / ((1 <<< (48*s))-1)
  (((z*q) >>> (192*s)) &&& band s 0) * q

def fastLines (z : Nat) :=
  mulLine z 1 + mulLine z 5 + mulLine z 25 + z % (2^6000-1) * ((2^30000-1)/(2^6000-1))

-- The update rule is only a search heuristic. Its output is checked by verify.
def pairMax (z s : Nat) : Nat :=
  z + clip (ones * 140737488355328 + (z >>> (48*s)) - z)

def peak (z : Nat) : Nat :=
  let z := pairMax z 512
  let z := pairMax z 256
  let z := pairMax z 128
  let z := pairMax z 64
  let z := pairMax z 32
  let z := pairMax z 16
  let z := pairMax z 8
  let z := pairMax z 4
  let z := pairMax z 2
  let z := pairMax z 1
  z &&& 281474976710655

def smallCap (w : Nat) := peak (fastLines w - 3*w)

def iterate (mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _,w,_ => w
  | n+1, t,w,prev =>
    let l := fastLines w
    let g := l - 3*w
    let f := (fastLines l + 6*w - 9*l) >>> 1
    let c := ((w % 281474976710655) + 14 * peak g - peak f) / 2
    let d := (w % 281474976710655) - c
    let r := clip (ones * (140737488355328 + 2048 - c) + 14*g)
    let s := clip (ones * (140737488355328 + 2048 - d) + f)
    let e := r % 281474976710655
    let j := s % 281474976710655
    let a := (256*j + (e+j)/2) / (e+j)
    let b := 256-a
    let u := ((r*(14*a)) >>> 8) &&& (ones*1099511627775)
    let v := ((s*b) >>> 8) &&& (ones*1099511627775)
    let p := fastLines v
    let cost := (fastLines (u*2+p) + 6*v - 6*u - 9*p) >>> 1
    let total := (a*e+b*j)/512
    let beta := 255*t/(t+3)
    let next := (clip (ones*(140737488355328+total) + w*((256+beta)*16) -
      prev*(beta*16) - cost) >>> 12) &&& mask
    iterate mask n (t+1) next w

def propose (A : Matrix) (n : Nat) : Nat :=
  let mask := ((ones*281474976710655) ^^^ blocked A) &&& (ones*16777215)
  let initial := mask &&& (ones*65536)
  iterate mask n 0 initial initial

def go (A : Matrix) (n : Nat) : Bool :=
  verify A n (n >>> 30000)

end K563.Six
end

/-! Soundness of a simultaneous test on all 625 centers.
The proposal recurrence does not occur in the proof. -/
section
set_option maxHeartbeats 0
namespace K563.Six
open Shapes Packed

theorem blocked_eq (A : Matrix) (j : Symbol) (x : Word4) (h : dist4 (row A j) x ≤ 2) :
    atW (blocked A) x = 281474976710655 := by
  have p : dig (plane (row A j)) (idx x) = 281474976710655 := (plane_eq _ _).trans (ite_eq_left h)
  suffices dig (plane (row A j)) (idx x) ≤ dig (blocked A) (idx x) by
    have := dig_lt (blocked A) (idx x)
    unfold atW
    omega
  have cases5 : ∀ i : Symbol, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  simp only [blocked,dig_or]
  rcases cases5 j with rfl|rfl|rfl|rfl|rfl
  · exact Nat.left_le_or.trans (Nat.left_le_or.trans (Nat.left_le_or.trans Nat.left_le_or))
  · exact Nat.right_le_or.trans (Nat.left_le_or.trans (Nat.left_le_or.trans Nat.left_le_or))
  · exact Nat.right_le_or.trans (Nat.left_le_or.trans Nat.left_le_or)
  · exact Nat.right_le_or.trans Nat.left_le_or
  · exact Nat.right_le_or

theorem caps (u b s : Nat) (hu : ∀ i, dig u i ≤ 16777215)
    (hb : b < 4294967296) (hs : s < 4294967296)
    (sm : guards (packedLines u * 2) (u * 6) s = ones*1099511627776)
    (bg : guards (packedLines (packedLines u) + u * 6) (packedLines u * 9) b =
      ones*1099511627776) (y : W4) :
    gain 1 (atW u ∘ packWord) (fun _ _ => 0) y ≤ s ∧
    gain 2 (atW u ∘ packWord) (fun _ _ => 0) y ≤ b := by
  have lu := packedLines_small u hu
  have llu := packedLines_bound _ lu
  have a := dig_mul u 6 (by intro i; have := hu i; omega)
  have d := dig_mul (packedLines u) 2 (by intro i; have := lu i; omega)
  have e := dig_mul (packedLines u) 9 (by intro i; have := lu i; omega)
  have z := dig_add (a:=packedLines (packedLines u)) (b:=u*6)
    (by intro i; rw [a]; have := hu i; have := llu i; omega)
  have one := guard_bound _ _ _ hs
    (by intro i; rw [d]; have := lu i; omega)
    (by intro i; rw [a]; have := hu i; omega) sm (packWord y)
  have two := guard_bound _ _ _ hb
    (by intro i; rw [z,a]; have := hu i; have := llu i; omega)
    (by intro i; rw [e]; have := lu i; omega) bg (packWord y)
  have l := packedLines_eq u (by intro i; have := hu i; omega)
  have ll := packedLines_eq _ lu (packWord y)
  rw [show atW (packedLines u) = lines (atW u) from funext l] at ll
  have g1 := gain_one (atW u) y
  have g2 := gain_two (atW u) y
  rw [← l] at g1
  rw [← l, ← ll] at g2
  unfold atW at g1 g2 one two ⊢
  rw [d,a] at one
  rw [z,a,e] at two
  omega

theorem sound (A : Matrix) (u s : Nat) (ok : verify A u s = true)
    (y : W4) (S : List W4) (len : S.length = 14) :
    ¬ Mixed (rows A ++ [y]) S := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hs,hd⟩,hb⟩,hz⟩,sm⟩,bg⟩ := ok
  let a := crop u
  let b := a % 281474976710655 - (14*s+1)
  have cs := caps a b s (crop_small _) hb hs sm bg
  have zero : ∀ v ∈ rows A, ∀ x, hammingDist x v ≤ 2 → (atW a ∘ packWord) x = 0 := by
    intro v hv x hit
    obtain ⟨j,rfl⟩ := (mem_rows v A).mp hv
    rw [dist_pack] at hit
    have hh : dig (blocked A) (idx (packWord x)) = 281474976710655 :=
      blocked_eq A j (packWord x) hit
    have h := congrArg (fun n => dig n (idx (packWord x))) hz
    change dig (a &&& blocked A) (idx (packWord x)) = dig 0 (idx (packWord x)) at h
    rw [dig_and,hh,dig_full _ (dig_lt _ _),dig_zero] at h
    exact h
  intro cov
  have bound := weight_le (rows A) [y] S 0 (atW a ∘ packWord) (fun _ _ => 0)
    b s cov (by intros; exact Nat.zero_le _) zero
    (fun v _ => (cs v).2) (fun v _ => (cs v).1)
  simp only [len,List.length_singleton,mul_zero,Finset.sum_const_zero,Nat.add_zero,one_mul] at bound
  have low := weight_total a
    (lt_of_le_of_lt (show a ≤ ones*16777215 from Nat.and_le_right) (by decide +kernel))
  have fail : a % 281474976710655 ≤ b + 14*s := low.trans bound
  change 14*s < a % 281474976710655 at hd
  unfold b at fail
  omega

end K563.Six
end

/-! # Branching on a remaining large center

Choose a large center with maximum gain, breaking ties by the smallest
rank. Only the chosen copy is removed, so repeated centers are allowed.
-/

section
namespace K563

/-- Completion of F by b allowed large and m unrestricted small centers. -/
def Possible (F : List W4) (P : W4 → Prop) (b m k : ℕ) : Prop :=
  ∃ B S : List W4, B.length = b ∧ S.length = m ∧ (∀ z ∈ B, P z) ∧
    Mixed (F ++ B) S ∧ ∀ j a, k ≤ freq ((F ++ B) ++ S) j a

def demand (F : List W4) (k : ℕ) (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) : ℕ :=
  (∑ a, ∑ b, ∑ c, ∑ d, w (pt a b c d)) +
  (∑ j, ∑ a, (k - freq F j a) * h j a)

/-- Admissible centers after selecting y. A constant rank disables tie breaking. -/
def afterChoice (P : W4 → Prop) (g rank : W4 → ℕ) (y z : W4) : Prop :=
  P z ∧ (g z < g y ∨ (g z = g y ∧ rank y ≤ rank z))

/-- Every completion has a branch satisfying both the threshold and the tie rule. -/
theorem choose_gain {F : List W4} {P : W4 → Prop} {b m k : ℕ}
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (rank : W4 → ℕ) (s : ℕ)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → w x = 0)
    (small : ∀ y, gain 1 w h y ≤ s)
    (possible : Possible F P (b+1) m k) :
    ∃ y, P y ∧ demand F k w h ≤ (b+1) * gain 2 w h y + m * s ∧
      Possible (F ++ [y]) (afterChoice P (gain 2 w h) rank y) b m k := by
  classical
  obtain ⟨B,S,lenB,lenS,allowed,cov,lo⟩ := possible
  let g := gain 2 w h
  have ne : B.toFinset.Nonempty := by
    cases B with
    | nil => simp at lenB
    | cons z B => exact ⟨z, List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨u,hu,top⟩ := Finset.exists_max_image B.toFinset g ne
  let T := B.toFinset.filter (fun z => g z = g u)
  obtain ⟨y,hy,first⟩ := Finset.exists_min_image T rank
    ⟨u, Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
  have mem := List.mem_toFinset.mp hy
  have high (z : W4) (hz : z ∈ B) : g z ≤ g y :=
    (top z (List.mem_toFinset.mpr hz)).trans ey.ge
  have bound := weight_le F B S k w h (g y) s cov lo zero high (fun z _ => small z)
  rw [lenB,lenS] at bound
  have perm : B.Perm (y :: B.erase y) := List.perm_cons_erase mem
  have same : (F ++ B).Perm ((F ++ [y]) ++ B.erase y) := by
    rw [← List.append_cons]
    exact perm.append_left F
  refine ⟨y, allowed y mem, bound, B.erase y, S, ?_, lenS, ?_, ?_, ?_⟩
  · have := perm.length_eq
    rw [List.length_cons, lenB] at this
    exact Nat.succ.inj this.symm
  · intro z hz
    have hz' := List.mem_of_mem_erase hz
    refine ⟨allowed z hz', ?_⟩
    rcases (high z hz').lt_or_eq with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,first z (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hz',eq.trans ey⟩)⟩
  · intro x
    rcases cov x with ⟨z,hz,hd⟩ | hsmall
    · exact Or.inl ⟨z, same.mem_iff.mp hz, hd⟩
    · exact Or.inr hsmall
  · intro j a
    have e := ((same.append_right S).filter (fun x => x j == a)).length_eq
    exact (lo j a).trans e.le

/-- One rejection rule handles both the two-center and one-center stages of
the seven-large, thirteen-small calculation, with b = 1 and 0 respectively. -/
theorem reject_gain {F : List W4} {P : W4 → Prop} {b m k : ℕ}
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (rank : W4 → ℕ) (s : ℕ)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → w x = 0)
    (small : ∀ y, gain 1 w h y ≤ s)
    (children : ∀ y, P y → demand F k w h ≤ (b+1) * gain 2 w h y + m * s →
      ¬ Possible (F ++ [y]) (afterChoice P (gain 2 w h) rank y) b m k) :
    ¬ Possible F P (b+1) m k := by
  intro possible
  obtain ⟨y,hy,threshold,next⟩ := choose_gain w h rank s zero small possible
  exact children y hy threshold next

/-- Stop without branching if even a full complement of maximum-gain
centers cannot meet demand. With b = 0 no large-center bound is needed. -/
theorem reject_weight {F : List W4} {P : W4 → Prop} {b m k : ℕ}
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (r s : ℕ)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → w x = 0)
    (big : 0 < b → ∀ y, P y → gain 2 w h y ≤ r)
    (small : ∀ y, gain 1 w h y ≤ s)
    (gap : b * r + m * s < demand F k w h) :
    ¬ Possible F P b m k := by
  rintro ⟨B,S,lenB,lenS,allowed,cov,lo⟩
  have cap (y : W4) (hy : y ∈ B) : gain 2 w h y ≤ r := by
    apply big _ y (allowed y hy)
    rw [← lenB]
    exact List.length_pos_of_mem hy
  have bound := weight_le F B S k w h r s cov lo zero cap (fun z _ => small z)
  rw [lenB,lenS] at bound
  exact Nat.not_lt_of_le bound gap

end K563
end

/-! Choosing five large centers with maximum total pairwise distance.
All tests refer to row occurrences, so a projection may contain repetitions. -/

section
namespace K563

def distSum (x : W4) (F : List W4) : ℕ :=
  (F.map (fun y => hammingDist x y)).sum

/-- Each unordered pair of row positions is counted once. -/
def pairScore : List W4 → ℕ
  | [] => 0
  | x :: F => distSum x F + pairScore F

theorem distSum_perm (x : W4) {F G : List W4} (h : F.Perm G) :
    distSum x F = distSum x G :=
  (h.map (fun y => hammingDist x y)).sum_eq

theorem pairScore_perm {F G : List W4} (h : F.Perm G) : pairScore F = pairScore G := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [pairScore, pairScore, distSum_perm x h, ih]
  | swap x y l =>
    simp only [pairScore, distSum, List.map_cons, List.sum_cons]
    rw [hammingDist_comm y x]
    omega
  | trans _ _ ih jh => exact ih.trans jh

theorem pairScore_append_le (F G : List W4) : pairScore F ≤ pairScore (F ++ G) := by
  rw [pairScore_perm List.perm_append_comm]
  induction G with
  | nil => exact le_rfl
  | cons x G ih =>
    rw [List.cons_append, pairScore]
    exact ih.trans (Nat.le_add_left _ _)

def MaxFive (L F : List W4) : Prop :=
  ∀ A B : List W4, A.length = 5 → L.Perm (A ++ B) → pairScore A ≤ pairScore F

theorem MaxFive.sublist {L F A : List W4} (best : MaxFive L F)
    (hs : A.Sublist L) (len : A.length = 5) : pairScore A ≤ pairScore F := by
  obtain ⟨B, h⟩ := hs.exists_perm_append
  exact best A B len h

/-- Subtracting the distance from y to the removed row z gives exactly
    the sum of the four new distances. -/
def Eligible (F : List W4) (y : W4) : Prop :=
  ∀ z ∈ F, distSum y F ≤ distSum z F + hammingDist y z

theorem Eligible.replace {F R : List W4} {y z : W4} (ok : Eligible F y)
    (hz : F.Perm (z :: R)) : distSum y R ≤ distSum z R := by
  have h := ok z (hz.mem_iff.mpr List.mem_cons_self)
  rw [distSum_perm y hz, distSum_perm z hz] at h
  simp only [distSum, List.map_cons, List.sum_cons, hammingDist_self] at h ⊢
  omega

theorem MaxFive.eligible {L F B : List W4} (best : MaxFive L F)
    (len : F.length = 5) (perm : L.Perm (F ++ B)) {y : W4} (hy : y ∈ B) :
    Eligible F y := by
  intro z hz
  let R := F.erase z
  let S := B.erase y
  have p : F.Perm (z :: R) := List.perm_cons_erase hz
  have q : B.Perm (y :: S) := List.perm_cons_erase hy
  have swap : L.Perm ((y :: R) ++ z :: S) := by
    refine (perm.trans (p.append q)).trans ?_
    rw [List.cons_append, List.cons_append]
    exact (List.perm_middle.cons z).trans
      ((List.Perm.swap y z (R ++ S)).trans (List.perm_middle.symm.cons y))
  have len' : (y :: R).length = 5 := p.length_eq.symm.trans len
  have h := best _ _ len' swap
  rw [pairScore_perm p, pairScore, pairScore] at h
  rw [distSum_perm y p, distSum_perm z p]
  simp only [distSum, List.map_cons, List.sum_cons, hammingDist_self] at h ⊢
  omega

/-- Applies to seven or eight large centers, and also to six. -/
theorem selectFive (L : List W4) (len : 5 ≤ L.length) :
    ∃ F B : List W4, L.Perm (F ++ B) ∧ F.length = 5 ∧ MaxFive L F ∧
      ∀ y ∈ B, Eligible F y := by
  classical
  let p (t : ℕ) := ∃ A B : List W4, A.length = 5 ∧ L.Perm (A ++ B) ∧ pairScore A = t
  have bound {A B : List W4} (h : L.Perm (A ++ B)) : pairScore A ≤ pairScore L :=
    (pairScore_append_le A B).trans (pairScore_perm h).ge
  have hp : L.Perm (L.take 5 ++ L.drop 5) := by rw [List.take_append_drop]
  have h0 : p (pairScore (L.take 5)) :=
    ⟨_,_, by rw [List.length_take, min_eq_left len], hp, rfl⟩
  obtain ⟨F,B,hf,perm,score⟩ := Nat.findGreatest_spec (bound hp) h0
  have best : MaxFive L F := by
    intro A D ha hd
    rw [score]
    exact Nat.le_findGreatest (bound hd) ⟨_,_,ha,hd,rfl⟩
  exact ⟨F,B,perm,hf,best,fun _ h => best.eligible hf perm h⟩

theorem selectSeven (L : List W4) (len : L.length = 7) :
    ∃ (F : List W4) (x y : W4), L.Perm (F ++ [x,y]) ∧ F.length = 5 ∧
      MaxFive L F ∧ Eligible F x ∧ Eligible F y := by
  obtain ⟨F,B,perm,hf,best,ok⟩ := selectFive L (by omega)
  have h := perm.length_eq
  rw [List.length_append] at h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp (show B.length = 2 by omega)
  exact ⟨F,x,y,perm,hf,best,ok x (by simp),ok y (by simp)⟩

/-- The single replacement tests survive normalization of the five rows. -/
theorem Eligible.perm {F G : List W4} {y : W4} (ok : Eligible F y)
    (reorder : F.Perm G) : Eligible G y := by
  intro z hz
  rw [← distSum_perm y reorder, ← distSum_perm z reorder]
  exact ok z (reorder.mem_iff.mpr hz)

theorem distSum_map (g : W4 → W4)
    (iso : ∀ x y, hammingDist (g x) (g y) = hammingDist x y)
    (x : W4) (F : List W4) : distSum (g x) (F.map g) = distSum x F := by
  simp [distSum, Function.comp_def, iso]

theorem Eligible.map {F : List W4} {y : W4} (ok : Eligible F y) (g : W4 → W4)
    (iso : ∀ x y, hammingDist (g x) (g y) = hammingDist x y) :
    Eligible (F.map g) (g y) := by
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  rw [distSum_map g iso, distSum_map g iso, iso]
  exact ok z hz

end K563
end

/-! # Two remaining large centers and thirteen small centers

The large-center mask may include extra centers. Its 48 bits must all
be set at every eligible center. Small centers remain unrestricted.
-/
section
set_option maxHeartbeats 0
namespace K563.Seven
open Shapes Packed

def verify (A : Matrix) (mask u s : Nat) : Bool :=
  let a := crop u
  let l := packedLines a
  let total := a % 281474976710655
  let b := (total - (13*s + 1)) / 2
  decide (s < 4294967296) && decide (13*s < total) && decide (b < 4294967296) &&
  (a &&& Six.blocked A == 0) &&
  (guards (l*2) (a*6) s == ones*1099511627776) &&
  (guards ((packedLines l + a*6) &&& mask) (l*9) b == ones*1099511627776)

theorem caps (mask u b s : Nat) (hu : ∀ i, dig u i ≤ 16777215)
    (hb : b < 4294967296) (hs : s < 4294967296)
    (sm : guards (packedLines u * 2) (u * 6) s = ones*1099511627776)
    (bg : guards ((packedLines (packedLines u) + u * 6) &&& mask) (packedLines u * 9) b =
      ones*1099511627776) (y : W4) :
    gain 1 (atW u ∘ packWord) (fun _ _ => 0) y ≤ s ∧
    (atW mask (packWord y) = 281474976710655 →
      gain 2 (atW u ∘ packWord) (fun _ _ => 0) y ≤ b) := by
  have lu := packedLines_small u hu
  have llu := packedLines_bound _ lu
  have a := dig_mul u 6 (by intro i; have := hu i; omega)
  have d := dig_mul (packedLines u) 2 (by intro i; have := lu i; omega)
  have e := dig_mul (packedLines u) 9 (by intro i; have := lu i; omega)
  have z := dig_add (a:=packedLines (packedLines u)) (b:=u*6)
    (by intro i; rw [a]; have := hu i; have := llu i; omega)
  have one := guard_bound _ _ _ hs
    (by intro i; rw [d]; have := lu i; omega)
    (by intro i; rw [a]; have := hu i; omega) sm (packWord y)
  have two := guard_bound _ _ _ hb (by
    intro i
    rw [dig_and]
    apply Nat.and_le_left.trans
    rw [z,a]
    have := hu i
    have := llu i
    omega)
    (by intro i; rw [e]; have := lu i; omega) bg (packWord y)
  have l := packedLines_eq u (by intro i; have := hu i; omega)
  have ll := packedLines_eq _ lu (packWord y)
  rw [show atW (packedLines u) = lines (atW u) from funext l] at ll
  have g1 := gain_one (atW u) y
  have g2 := gain_two (atW u) y
  rw [← l] at g1
  rw [← l, ← ll] at g2
  unfold atW at g1 g2 one two ⊢
  rw [d,a] at one
  constructor
  · omega
  · intro hm
    rw [dig_and,hm,dig_full _ (dig_lt _ _),z,a,e] at two
    omega

theorem sound (A : Matrix) (mask u s : Nat) (ok : verify A mask u s = true)
    (hm : ∀ y : W4, Eligible (rows A) y → atW mask (packWord y) = 281474976710655) :
    ¬ Possible (rows A) (Eligible (rows A)) 2 13 3 := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hs,hd⟩,hb⟩,hz⟩,sm⟩,bg⟩ := ok
  let a := crop u
  let b := (a % 281474976710655 - (13*s+1)) / 2
  have cs := caps mask a b s (crop_small _) hb hs sm bg
  have zero : ∀ v ∈ rows A, ∀ x, hammingDist x v ≤ 2 → (atW a ∘ packWord) x = 0 := by
    intro v hv x hit
    obtain ⟨j,rfl⟩ := (mem_rows v A).mp hv
    rw [dist_pack] at hit
    have hh : dig (Six.blocked A) (idx (packWord x)) = 281474976710655 :=
      Six.blocked_eq A j (packWord x) hit
    have h := congrArg (fun n => dig n (idx (packWord x))) hz
    change dig (a &&& Six.blocked A) (idx (packWord x)) = dig 0 (idx (packWord x)) at h
    rw [dig_and,hh,dig_full _ (dig_lt _ _),dig_zero] at h
    exact h
  apply reject_weight (atW a ∘ packWord) (fun _ _ => 0) b s zero
    (fun _ y hy => (cs y).2 (hm y hy)) (fun y => (cs y).1)
  simp only [demand,mul_zero,Finset.sum_const_zero,Nat.add_zero]
  have low := weight_total a
    (lt_of_le_of_lt (show a ≤ ones*16777215 from Nat.and_le_right) (by decide +kernel))
  apply lt_of_lt_of_le _ low
  change 13*s < a % 281474976710655 at hd
  unfold b
  omega

end K563.Seven
end

/-! Twice the gains for both radii, including the four layer charges.
Only the low 625 lanes of each subtrahend are needed. This prevents
a high input lane from causing truncated natural subtraction. -/

section
set_option maxHeartbeats 0
namespace K563.Tail
open Shapes Packed

def g1 (u n : Nat) : Nat :=
  (packedLines u * 2 + packedFees n * 2) - ((u * 6) &&& (2^(48*625)-1))

def g2 (u n : Nat) : Nat :=
  (packedLines (packedLines u) + u * 6 + packedFees n * 2) -
    ((packedLines u * 9) &&& (2^(48*625)-1))

private theorem word_at (i : Nat) (hi : i < 625) :
    ∃ y : W4, idx (packWord y) = i := by
  refine ⟨pt ⟨i/125,by omega⟩ ⟨i/25%5,by omega⟩ ⟨i/5%5,by omega⟩ ⟨i%5,by omega⟩,?_⟩
  change 125*(i/125)+25*(i/25%5)+5*(i/5%5)+i%5 = i
  omega

private theorem subFacts (a b : Nat) (f : W4 → Nat)
    (ha : ∀ i, dig a i ≤ 10000000000)
    (eq : ∀ y, atW a (packWord y) = f y + atW b (packWord y)) :
    (∀ i, dig (a - (b &&& (2^(48*625)-1))) i ≤ 10000000000) ∧
    ∀ y, atW (a - (b &&& (2^(48*625)-1))) (packWord y) = f y := by
  have h (i : Nat) : dig (b &&& (2^(48*625)-1)) i ≤ dig a i := by
    rw [dig_and,dig_mask]
    split
    next hi =>
      rw [dig_full _ (dig_lt _ _)]
      obtain ⟨y,rfl⟩ := word_at i hi
      have e := eq y
      unfold atW at e
      omega
    next => rw [Nat.and_zero]; exact Nat.zero_le _
  constructor
  · intro i
    rw [dig_sub h]
    exact (Nat.sub_le _ _).trans (ha i)
  · intro y
    have e := eq y
    unfold atW at e ⊢
    rw [dig_sub h,dig_and,dig_mask,ite_eq_left (idx_lt _),dig_full _ (dig_lt _ _),e]
    omega

private theorem charge (r u n : Nat) (y : W4) :
    gain r (atW u ∘ packWord) (layerWeight n) y =
    gain r (atW u ∘ packWord) (fun _ _ => 0) y + atW (packedFees n) (packWord y) := by
  rw [(feesFacts n).2]
  simp only [gain, Finset.sum_const_zero, Nat.add_zero]
  apply congrArg (_ + ·)
  simp [Fin.sum_univ_succ, fees, packWord, Nat.add_assoc]

private theorem facts (u n : Nat) (hu : ∀ i, dig u i ≤ 16777215) :
    ((∀ i, dig (g1 u n) i ≤ 10000000000) ∧
      ∀ y, atW (g1 u n) (packWord y) = 2 * gain 1 (atW u ∘ packWord) (layerWeight n) y) ∧
    ((∀ i, dig (g2 u n) i ≤ 10000000000) ∧
      ∀ y, atW (g2 u n) (packWord y) = 2 * gain 2 (atW u ∘ packWord) (layerWeight n) y) := by
  have lu := packedLines_small u hu
  have llu := packedLines_bound _ lu
  have fe := (feesFacts n).1
  have a := dig_mul u 6 (by intro i; have := hu i; omega)
  have d := dig_mul (packedLines u) 2 (by intro i; have := lu i; omega)
  have e := dig_mul (packedLines u) 9 (by intro i; have := lu i; omega)
  have t := dig_mul (packedFees n) 2 (by intro i; have := fe i; omega)
  have z := dig_add (a:=packedLines (packedLines u)) (b:=u*6)
    (by intro i; rw [a]; have := hu i; have := llu i; omega)
  have one := dig_add (a:=packedLines u * 2) (b:=packedFees n * 2)
    (by intro i; rw [d,t]; have := lu i; have := fe i; omega)
  have two := dig_add (a:=packedLines (packedLines u) + u*6) (b:=packedFees n * 2)
    (by intro i; rw [z,a,t]; have := llu i; have := hu i; have := fe i; omega)
  have l := packedLines_eq u (by intro i; have := hu i; omega)
  constructor
  · apply subFacts
    · intro i
      rw [one,d,t]
      have := lu i
      have := fe i
      omega
    · intro y
      rw [charge]
      have h := gain_one (atW u) y
      rw [← l] at h
      unfold atW at h ⊢
      rw [one,d,t,a]
      omega
  · apply subFacts
    · intro i
      rw [two,z,a,t]
      have := llu i
      have := hu i
      have := fe i
      omega
    · intro y
      rw [charge]
      have h := gain_two (atW u) y
      have ll := packedLines_eq _ lu (packWord y)
      rw [show atW (packedLines u) = lines (atW u) from funext l] at ll
      rw [← l,← ll] at h
      unfold atW at h ⊢
      rw [two,z,a,t,e]
      omega

theorem g1_eq (u n : Nat) (hu : ∀ i, dig u i ≤ 16777215) (y : W4) :
    atW (g1 u n) (packWord y) = 2 * gain 1 (atW u ∘ packWord) (layerWeight n) y :=
  (facts u n hu).1.2 y

theorem g2_eq (u n : Nat) (hu : ∀ i, dig u i ≤ 16777215) (y : W4) :
    atW (g2 u n) (packWord y) = 2 * gain 2 (atW u ∘ packWord) (layerWeight n) y :=
  (facts u n hu).2.2 y

theorem g1_bound (u n : Nat) (hu : ∀ i, dig u i ≤ 16777215) (i : Nat) :
    dig (g1 u n) i ≤ 10000000000 := (facts u n hu).1.1 i

theorem g2_bound (u n : Nat) (hu : ∀ i, dig u i ≤ 16777215) (i : Nat) :
    dig (g2 u n) i ≤ 10000000000 := (facts u n hu).2.1 i

end K563.Tail
end

/-! Single-row replacements tested in parallel on all 625 words. -/
section
namespace K563.Seven
open Shapes Packed

def lane (s : ℕ) (a : Symbol) := band s a.val &&& ones

def agree (x : Word4) :=
  lane 125 x.a + lane 25 x.b + lane 5 x.c + lane 1 x.d

private theorem lane_le (s : ℕ) (a : Symbol) (i : ℕ) : dig (lane s a) i ≤ dig ones i := by
  rw [lane,dig_and]
  exact Nat.and_le_right

private theorem agree_eq (x : Word4) (i : ℕ) :
    dig (agree x) i = dig (lane 125 x.a) i + dig (lane 25 x.b) i +
      dig (lane 5 x.c) i + dig (lane 1 x.d) i := by
  have aux (j : ℕ) : dig ones j ≤ 1 := by rw [digitOnes]; split <;> decide
  have ab := dig_add (a:=lane 125 x.a) (b:=lane 25 x.b) (by
    intro j; have := aux j; have := lane_le 125 x.a j; have := lane_le 25 x.b j; omega)
  have abc := dig_add (a:=lane 125 x.a + lane 25 x.b) (b:=lane 5 x.c) (by
    intro j; rw [ab]; have := aux j; have := lane_le 125 x.a j; have := lane_le 25 x.b j
    have := lane_le 5 x.c j; omega)
  unfold agree
  rw [dig_add (a:=lane 125 x.a + lane 25 x.b + lane 5 x.c) (b:=lane 1 x.d) (by
    intro j; rw [abc,ab]; have := aux j; have := lane_le 125 x.a j; have := lane_le 25 x.b j
    have := lane_le 5 x.c j; have := lane_le 1 x.d j; omega),abc,ab]

private theorem agree_le (x : Word4) (i : ℕ) : dig (agree x) i ≤ dig (ones*4) i := by
  rw [agree_eq,broadcast _ _ (by decide)]
  have a := lane_le 125 x.a i
  have b := lane_le 25 x.b i
  have c := lane_le 5 x.c i
  have d := lane_le 1 x.d i
  rw [digitOnes] at a b c d
  split <;> simp_all only [ite_true,ite_false] <;> omega

private theorem hits (x y : Word4) : atW (agree x) y + dist4 x y = 4 := by
  obtain ⟨ha,hb,hc,hd⟩ := coords y
  simp only [atW,agree_eq,lane,dig_and,digitOnes,ite_eq_left (idx_lt y),
    band_eq 125 _ _ (by decide) x.a.isLt (idx_lt y),
    band_eq 25 _ _ (by decide) x.b.isLt (idx_lt y),
    band_eq 5 _ _ (by decide) x.c.isLt (idx_lt y),
    band_eq 1 _ _ (by decide) x.d.isLt (idx_lt y),ha,hb,hc,hd,Fin.val_inj]
  by_cases a : x.a = y.a <;> by_cases b : x.b = y.b <;>
    by_cases c : x.c = y.c <;> by_cases d : x.d = y.d <;>
    simp [dist4,delta,a,b,c,d,eq_comm (a:=y.a),eq_comm (a:=y.b),
      eq_comm (a:=y.c),eq_comm (a:=y.d)]

def distances (x : W4) := ones * 4 - agree (packWord x)

private theorem distances_le (x : W4) (i : ℕ) :
    dig (distances x) i ≤ dig (ones*4) i := by
  rw [distances,dig_sub (agree_le _)]
  exact Nat.sub_le _ _

private theorem distances_eq (x y : W4) :
    atW (distances x) (packWord y) = hammingDist y x := by
  have h := hits (packWord x) (packWord y)
  unfold atW at h ⊢
  rw [distances,dig_sub (agree_le _),broadcast _ _ (by decide),
    ite_eq_left (idx_lt _),dist_pack]
  omega

def total : List W4 → ℕ
  | [] => 0
  | x :: F => distances x + total F

private theorem total_spec (F : List W4) (h : F.length ≤ 5) :
    (∀ i, dig (total F) i ≤ dig (ones*4) i * F.length) ∧
    (∀ y, atW (total F) (packWord y) = distSum y F) := by
  induction F with
  | nil => simp [total,atW,dig_zero,distSum]
  | cons x F ih =>
    rw [List.length_cons] at h
    obtain ⟨hl,he⟩ := ih (by omega)
    have add := dig_add (a:=distances x) (b:=total F) (by
      intro i
      have hx := distances_le x i
      have hf := hl i
      rw [broadcast _ _ (by decide)] at hx hf
      split at hx <;> simp_all only [ite_true,ite_false] <;> omega)
    constructor
    · intro i
      rw [total,add,List.length_cons,Nat.mul_succ]
      have := hl i
      have := distances_le x i
      omega
    · intro y
      rw [distSum,List.map_cons,List.sum_cons,total,atW,add]
      exact congrArg₂ Nat.add (distances_eq x y) (he y)

def bitFive (v : ℕ) := (v >>> 5) &&& ones

private theorem bitFive_le (v i : ℕ) : dig (bitFive v) i ≤ 1 := by
  rw [bitFive,dig_and,digitOnes]
  exact Nat.and_le_right.trans (by split <;> decide)

private theorem bitFive_on (v i : ℕ) (hi : i < 625)
    (lo : 32 ≤ dig v i) (up : dig v i < 64) : dig (bitFive v) i = 1 := by
  have hon : (dig v i).testBit 5 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    change dig v i / 32 % 2 = 1
    omega
  rw [bitFive,dig_and,digitOnes,ite_eq_left hi,Nat.and_one_is_mod]
  apply of_decide_eq_true; rw [← Nat.testBit_zero]
  simp only [dig,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_zero] at hon ⊢
  rw [Nat.add_comm 5]
  exact hon

def comparison (t : ℕ) (z : W4) :=
  bitFive (ones * (32 + atW t (packWord z)) - t + distances z)

def tests (t : ℕ) : List W4 → ℕ
  | [] => ones
  | z :: F => comparison t z &&& tests t F

private theorem compare_on (A : Matrix) (z y : W4)
    (ok : distSum y (rows A) ≤ distSum z (rows A) + hammingDist y z) :
    atW (comparison (total (rows A)) z) (packWord y) = 1 := by
  let t := total (rows A)
  obtain ⟨hl,he⟩ := total_spec (rows A) (by simp [rows])
  have bound (i : ℕ) : dig t i ≤ if i < 625 then 20 else 0 := by
    have h := hl i
    rw [broadcast _ _ (by decide)] at h
    change dig t i ≤ _ * 5 at h
    split <;> simp_all only [ite_true,ite_false]
  let k := 32 + atW t (packWord z)
  have hk : 32 ≤ k ∧ k ≤ 52 := by
    have hb := bound (idx (packWord z))
    rw [ite_eq_left (idx_lt _)] at hb
    unfold k atW
    omega
  have good (i : ℕ) : dig t i ≤ dig (ones*k) i := by
    rw [broadcast _ _ (by omega)]
    have h := bound i
    split at h <;> simp_all only [ite_true,ite_false]; omega
  have add := dig_add (a:=ones*k-t) (b:=distances z) (by
    intro i
    rw [dig_sub good,broadcast _ _ (by omega)]
    have hd := distances_le z i
    rw [broadcast _ _ (by decide)] at hd
    split at hd <;> simp_all only [ite_true,ite_false] <;> omega)
  have spec : dig (ones*k - t + distances z) (idx (packWord y)) =
      k - distSum y (rows A) + hammingDist y z := by
    rw [add,dig_sub good,broadcast _ _ (by omega),ite_eq_left (idx_lt _)]
    change k - atW (total (rows A)) (packWord y) + atW (distances z) (packWord y) = _
    rw [he,distances_eq]
  have eq : k = 32 + distSum z (rows A) := congrArg (32 + ·) (he z)
  have hd := distances_le z (idx (packWord y))
  rw [broadcast _ _ (by decide),ite_eq_left (idx_lt _)] at hd
  change atW (distances z) (packWord y) ≤ 4 at hd
  rw [distances_eq] at hd
  apply bitFive_on (ones*k - t + distances z) _ (idx_lt _)
  · rw [spec]; omega
  · rw [spec]; omega

private theorem tests_le (t : ℕ) (F : List W4) (i : ℕ) :
    dig (tests t F) i ≤ 1 := by
  cases F with
  | nil => rw [tests,digitOnes]; split <;> decide
  | cons z F =>
    rw [tests,dig_and]
    exact Nat.and_le_left.trans (bitFive_le _ _)

def allowed (A : Matrix) : Nat :=
  tests (total (rows A)) (rows A) * 281474976710655

theorem allowed_eq (A : Matrix) (y : W4) (ok : Eligible (rows A) y) :
    atW (allowed A) (packWord y) = 281474976710655 := by
  have all (F : List W4) (sub : ∀ z ∈ F, z ∈ rows A) :
      dig (tests (total (rows A)) F) (idx (packWord y)) = 1 := by
    induction F with
    | nil => rw [tests,digitOnes,ite_eq_left (idx_lt _)]
    | cons z F ih =>
      have test := compare_on A z y (ok z (sub z List.mem_cons_self))
      unfold atW at test
      rw [tests,dig_and,test,ih (fun j hj => sub j (List.mem_cons_of_mem z hj)),Nat.and_self]
  unfold atW allowed
  rw [dig_mul _ _ (by intro i; have := tests_le (total (rows A)) (rows A) i; omega),
    all _ (fun _ h => h),one_mul]

end K563.Seven
end

/-! Packed masks for thresholds and radius-one balls. -/
section
namespace K563.Tail
open Shapes Packed

/-- Crop the 625 gains to 40 bits each, add the threshold offset and
broadcast the comparison bit throughout each 48-bit field. -/
def geMask (g t : Nat) : Nat :=
  ((((g &&& (ones * 1099511627775)) + ones * (1099511627776 - t)) >>> 40) &&& ones) *
    281474976710655

/-- Three or four coordinates agree. -/
def single (y : W4) : Nat :=
  let z := packWord y
  let a := band 125 z.a.val
  let b := band 25 z.b.val
  let c := band 5 z.c.val
  let d := band 1 z.d.val
  ((a &&& b) &&& (c ||| d)) ||| ((a ||| b) &&& (c &&& d))

private theorem bit40 (v i : Nat) (hi : i < 625) :
    dig ((v >>> 40) &&& ones) i = dig v i / 1099511627776 % 2 := by
  rw [dig_and,digitOnes,ite_eq_left hi,Nat.and_one_is_mod]
  have eq : (dig (v >>> 40) i).testBit 0 = (dig v i).testBit 40 := by
    simp only [dig,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_zero]
    rw [Nat.add_comm 40]
    rfl
  rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at eq
  change decide (dig (v >>> 40) i % 2 = 1) = decide (dig v i / 1099511627776 % 2 = 1) at eq
  by_cases h : dig (v >>> 40) i % 2 = 1
  · rw [decide_eq_true h] at eq
    exact h.trans (of_decide_eq_true eq.symm).symm
  · have h' : dig v i / 1099511627776 % 2 ≠ 1 := by
      intro e
      exact h (of_decide_eq_true (eq.trans (decide_eq_true e)))
    omega

theorem geMask_eq (g t : Nat) (x : Word4)
    (ht : t < 1099511627776) (hg : atW g x < 1099511627776) :
    atW (geMask g t) x = if t ≤ atW g x then 281474976710655 else 0 := by
  let cropped := g &&& (ones * 1099511627775)
  let off := ones * (1099511627776 - t)
  have add := dig_add (a := cropped) (b := off) (by
    intro i
    have h : dig cropped i ≤ dig (ones * 1099511627775) i := by
      unfold cropped
      rw [dig_and]
      exact Nat.and_le_right
    unfold off
    rw [broadcast _ _ (by decide)] at h
    rw [broadcast _ _ (by omega)]
    split at h <;> simp_all only [ite_true,ite_false] <;> omega)
  have exactDigit : dig cropped (idx x) = atW g x := by
    unfold cropped
    rw [dig_and,broadcast _ _ (by decide),ite_eq_left (idx_lt x)]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 40).trans (Nat.mod_eq_of_lt hg)
  have guard (i : Nat) : dig (((cropped+off) >>> 40) &&& ones) i ≤ 1 := by
    rw [dig_and,digitOnes]
    exact Nat.and_le_right.trans (by split <;> decide)
  change dig ((((cropped+off) >>> 40) &&& ones)*281474976710655) (idx x) = _
  rw [dig_mul _ _ (by intro i; have := guard i; omega),bit40 _ _ (idx_lt x),
    add,exactDigit]
  unfold off
  rw [broadcast _ _ (by omega),ite_eq_left (idx_lt x)]
  split <;> omega

theorem single_eq (y x : W4) :
    atW (single y) (packWord x) = if hammingDist x y ≤ 1 then 281474976710655 else 0 := by
  rw [dist_pack]
  generalize packWord x = a
  obtain ⟨ha,hb,hc,hd⟩ := coords a
  simp only [atW,single,dig_or,dig_and,
    band_eq 125 _ _ (by decide) (packWord y).a.isLt (idx_lt a),
    band_eq 25 _ _ (by decide) (packWord y).b.isLt (idx_lt a),
    band_eq 5 _ _ (by decide) (packWord y).c.isLt (idx_lt a),
    band_eq 1 _ _ (by decide) (packWord y).d.isLt (idx_lt a),ha,hb,hc,hd,Fin.val_inj]
  generalize packWord y = b
  by_cases s : b.a = a.a <;> by_cases t : b.b = a.b <;>
    by_cases u : b.c = a.c <;> by_cases v : b.d = a.d <;>
    simp [dist4,delta,s,t,u,v,eq_comm (a:=a.a),eq_comm (a:=a.b),
      eq_comm (a:=a.c),eq_comm (a:=a.d)]

end K563.Tail
end

/-! Sparse enumeration of candidate centers in a packed mask. -/
section
namespace K563.Tail
open Shapes Packed

def decode (i : Nat) : W4 :=
  pt ⟨i / 125 % 5, Nat.mod_lt _ (by decide)⟩ ⟨i / 25 % 5, Nat.mod_lt _ (by decide)⟩
     ⟨i / 5 % 5, Nat.mod_lt _ (by decide)⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩

theorem decode_idx (x : W4) : decode (idx (packWord x)) = x := by
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  have h2 := (x 2).isLt
  have h3 := (x 3).isLt
  funext j
  match j with
  | 0 => apply Fin.ext; change (idx (packWord x) / 125 % 5) = (x 0).val; dsimp only [idx,packWord]; omega
  | 1 => apply Fin.ext; change (idx (packWord x) / 25 % 5) = (x 1).val; dsimp only [idx,packWord]; omega
  | 2 => apply Fin.ext; change (idx (packWord x) / 5 % 5) = (x 2).val; dsimp only [idx,packWord]; omega
  | 3 => apply Fin.ext; change (idx (packWord x) % 5) = (x 3).val; dsimp only [idx,packWord]; omega

/-- Retain precisely the fields with index below k. -/
def below (z k : Nat) := z &&& ((1 <<< (48*k)) - 1)

private theorem below_keep {z k i : Nat} (h : i < k)
    (mark : dig z i = 281474976710655) : dig (below z k) i = 281474976710655 := by
  rw [below, Nat.shiftLeft_eq, Nat.one_mul, dig_and, dig_mask, ite_eq_left h, mark]
  rfl

/-- Bisect nonempty intervals of 48-bit fields. -/
def scan (z : Nat) : Nat → Nat → List Nat
  | 0, j => if dig z j == 0 then [] else [j]
  | n+1, j =>
    if below z (j+2^(n+1)) >>> (48*j) == 0 then []
    else scan z n j ++ scan z n (j+2^n)

private theorem scan_mem (n z i j : Nat) (lo : j ≤ i) (hi : i < j+2^n)
    (mark : dig z i = 281474976710655) : i ∈ scan z n j := by
  induction n generalizing j with
  | zero =>
    rw [Nat.pow_zero] at hi
    have e : j = i := by omega
    subst j
    rw [scan,mark]
    simp
  | succ n ih =>
    have ne : (below z (j + 2^(n+1)) >>> (48*j) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h
      have hx := below_keep hi mark
      rw [dig,show 48*i = 48*j + 48*(i-j) by omega,Nat.shiftRight_add,h] at hx
      simp at hx
    rw [scan,ne]
    rw [Nat.pow_succ] at hi
    by_cases e : i < j + 2^n
    · exact List.mem_append.mpr (Or.inl (ih j lo e))
    · exact List.mem_append.mpr (Or.inr (ih (j+2^n) (by omega) (by omega)))

def picks (mask : Nat) : List Nat := scan (below mask 625) 10 0

theorem mem_picks (mask : Nat) (x : W4) (h : atW mask (packWord x) = 281474976710655) :
    idx (packWord x) ∈ picks mask :=
  scan_mem _ _ _ _ (Nat.zero_le _) ((idx_lt _).trans_le (by decide)) (below_keep (idx_lt _) h)

end K563.Tail
end

/-! Restrictions on the last two large centers in a mixed covering. -/

section
namespace K563.Tail
open Shapes Packed

/-- Keep gains at most the first gain and sufficient to reach the joint threshold. -/
def secondMask (mask g i t : Nat) : Nat :=
  (mask &&& geMask g (t - dig g i)) &&&
    ((ones * 281474976710655) ^^^ geMask g (dig g i + 1))

private theorem dig_xor (a b i : Nat) : dig (a ^^^ b) i = dig a i ^^^ dig b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dig,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases Nat.testBit 281474976710655 j <;> simp

private theorem second_ok (mask g i t : Nat) (x : Word4)
    (hm : atW mask x = 281474976710655) (ht : t < 1099511627776)
    (hi : dig g i ≤ 10000000000) (le : atW g x ≤ dig g i)
    (sum : t ≤ dig g i + atW g x) :
    atW (secondMask mask g i t) x = 281474976710655 := by
  have low := geMask_eq g (t - dig g i) x (by omega) (by omega)
  have high := geMask_eq g (dig g i + 1) x (by omega) (by omega)
  rw [ite_eq_left (by omega)] at low
  rw [ite_eq_right (by omega)] at high
  unfold atW at hm low high ⊢
  rw [secondMask, dig_and, dig_and, dig_xor, low, high, hm,
    broadcast _ _ (by decide), ite_eq_left (idx_lt x)]
  rfl

/-- The two gains contribute separately, even if the centers coincide. -/
private theorem joint {F S : List W4} {y z : W4} {k s : ℕ}
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → w x = 0)
    (small : ∀ y, gain 1 w h y ≤ s)
    (cov : Mixed ((F ++ [y]) ++ [z]) S)
    (lo : ∀ j a, k ≤ freq (((F ++ [y]) ++ [z]) ++ S) j a) :
    demand F k w h ≤ gain 2 w h y + gain 2 w h z + S.length * s := by
  let w' : W4 → ℕ := fun x => if hammingDist x y ≤ 2 then 0 else w x
  have mono (r : ℕ) (p : W4) : gain r w' h p ≤ gain r w h p := by
    apply Nat.add_le_add _ le_rfl
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
    unfold w'
    split_ifs <;> omega
  have zero' (p : W4) (hp : p ∈ F ++ [y]) (x : W4) (hd : hammingDist x p ≤ 2) :
      w' x = 0 := by
    rcases List.mem_append.mp hp with hf | hy
    · simp [w',zero p hf x hd]
    · obtain rfl := List.mem_singleton.mp hy
      simp [w',hd]
  have bound : demand (F ++ [y]) k w' h ≤ gain 2 w h z + S.length * s := by
    have a := weight_le (F ++ [y]) [z] S k w' h (gain 2 w h z) s cov lo zero'
      (fun p hp => (List.mem_singleton.mp hp).symm ▸ mono 2 z)
      (fun p _ => (mono 1 p).trans (small p))
    simpa only [List.length_singleton, Nat.one_mul, demand] using a
  rw [Nat.add_assoc]
  apply le_trans _ (Nat.add_le_add le_rfl bound)
  unfold demand gain
  rw [Nat.add_add_add_comm]
  apply Nat.add_le_add
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
    unfold w'
    split <;> simp
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have col : h j (y j) = ∑ a, if y j = a then h j a else 0 := by simp
    rw [col, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases he : y j = a
    · rw [ite_eq_left he, Nat.add_comm (h j a), ← Nat.succ_mul]
      apply Nat.mul_le_mul_right
      simp only [freq, List.filter_append, List.length_append]
      simp [he]
      omega
    · simp [freq, he]

/-- Choose the larger gain first. The second must meet the remaining
threshold without exceeding the first. Both gains are stored doubled. -/
theorem pair_step {F : List W4} {P : W4 → Prop}
    (u n s mask t : Nat) (hu : ∀ i, dig u i ≤ 16777215)
    (zero : ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → (atW u ∘ packWord) x = 0)
    (small : ∀ y, gain 1 (atW u ∘ packWord) (layerWeight n) y ≤ s)
    (allowed : ∀ y, P y → atW mask (packWord y) = 281474976710655)
    (ht : t < 1099511627776)
    (budget : t + 26*s ≤ 2*demand F 3 (atW u ∘ packWord) (layerWeight n) ∨ t = 0)
    (children : ∀ i ∈ picks (mask &&& geMask (g2 u n) ((t+1)/2)),
      ¬ Possible (F ++ [decode i])
        (fun y => atW (secondMask mask (g2 u n) i t) (packWord y) = 281474976710655)
        1 13 3) : ¬ Possible F P 2 13 3 := by
  intro possible
  obtain ⟨y,hy,th,B,S,lenB,lenS,ok,cov,lo⟩ :=
    choose_gain (b := 1) (atW u ∘ packWord) (layerWeight n) (fun _ => 0) s zero small possible
  have top := g2_bound u n hu (idx (packWord y))
  have eq := g2_eq u n hu y
  have mem : idx (packWord y) ∈ picks (mask &&& geMask (g2 u n) ((t+1)/2)) := by
    apply mem_picks
    have sel := geMask_eq (g2 u n) ((t+1)/2) (packWord y) (by omega)
      (by unfold atW; omega)
    rw [ite_eq_left (by omega)] at sel
    have hm := allowed y hy
    unfold atW at sel hm ⊢
    rw [dig_and, hm, sel]
    rfl
  apply children _ mem
  rw [decode_idx]
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp lenB
  refine ⟨[z],S,rfl,lenS,?_,cov,lo⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨hz,le⟩ := ok p List.mem_cons_self
  have both := joint (atW u ∘ packWord) (layerWeight n) zero small cov lo
  rw [lenS] at both
  apply second_ok _ _ _ _ _ (allowed p hz) ht top
  · change atW (g2 u n) (packWord p) ≤ atW (g2 u n) (packWord y)
    rw [g2_eq u n hu, eq]
    omega
  · change t ≤ atW (g2 u n) (packWord y) + atW (g2 u n) (packWord p)
    rw [eq, g2_eq u n hu]
    omega

end K563.Tail
end

/-! Small-ball stage. F and S are fixed large and small centers.
The condition Q may encode additional restrictions on the final list. -/
section
namespace K563

def Hole (F S : List W4) (x : W4) : Prop :=
  (∀ y ∈ F, 2 < hammingDist x y) ∧ (∀ y ∈ S, 1 < hammingDist x y)

def Extend (F S : List W4) (m k : ℕ) (Q : List W4 → Prop) : Prop :=
  ∃ R : List W4, R.length = m ∧ Mixed F (S ++ R) ∧
    (∀ j a, k ≤ freq (F ++ (S ++ R)) j a) ∧ Q (S ++ R)

theorem last_big {F : List W4} {P : W4 → Prop} {m k : ℕ}
    (h : Possible F P 0 m k) : Extend F [] m k (fun _ => True) := by
  obtain ⟨B,R,hb,hr,_,cov,lo⟩ := h
  have he := List.eq_nil_of_length_eq_zero hb
  subst B
  simp only [List.append_nil] at cov lo
  exact ⟨R,hr,cov,lo,trivial⟩

private def paid (R : List W4) (w : W4 → ℕ) (x : W4) :=
  (R.map fun y => if hammingDist x y ≤ 1 then w x else 0).sum

private theorem account (R : List W4) (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) :
    (∑ a, ∑ b, ∑ c, ∑ d, paid R w (pt a b c d)) +
    (∑ j, ∑ a, freq R j a * h j a) = (R.map (gain 1 w h)).sum := by
  induction R with
  | nil => simp [paid, freq]
  | cons y R ih =>
    have add (j : Fin 4) (a : Sym) :
        freq (y :: R) j a * h j a =
        (if y j = a then h j a else 0) + freq R j a * h j a := by
      by_cases he : y j = a
      · simp [freq, he, Nat.add_mul, Nat.add_comm]
      · simp [freq, he]
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [paid,List.map_cons,List.sum_cons,add,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Nat.add_add_add_comm]
    rfl

theorem small_demand {F S R : List W4} (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ)
    {k : ℕ} (cov : Mixed F (S ++ R)) (lo : ∀ j a, k ≤ freq (F ++ (S ++ R)) j a)
    (supp : ∀ x, w x ≠ 0 → Hole F S x) :
    demand (F ++ S) k w h ≤ (R.map (gain 1 w h)).sum := by
  have point (x : W4) : w x ≤ paid R w x := by
    by_cases e : w x = 0
    · rw [e]; exact Nat.zero_le _
    have hx := supp x e
    rcases cov x with ⟨y,hy,hd⟩ | ⟨y,hy,hd⟩
    · exact False.elim (Nat.not_lt_of_le hd (hx.1 y hy))
    rcases List.mem_append.mp hy with hs | hr
    · exact False.elim (Nat.not_lt_of_le hd (hx.2 y hs))
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨y,hr,ite_eq_left hd⟩)
  rw [← account]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => point (pt a b c d)
  · apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro a _
    apply Nat.mul_le_mul_right
    have hh := lo j a
    simp only [freq,List.filter_append,List.length_append] at hh ⊢
    omega

private theorem capped (R : List W4) (g : W4 → ℕ) (s : ℕ)
    (h : ∀ y ∈ R, g y ≤ s) : (R.map g).sum ≤ R.length * s := by
  induction R with
  | nil => simp
  | cons y R ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (R.length * s)]
    exact Nat.add_le_add (h y List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem small_reject {F S : List W4} {m k : ℕ} {Q : List W4 → Prop}
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (s : ℕ)
    (supp : ∀ x, w x ≠ 0 → Hole F S x)
    (cap : ∀ y, gain 1 w h y ≤ s)
    (gap : m * s < demand (F ++ S) k w h) : ¬ Extend F S m k Q := by
  rintro ⟨R,rfl,cov,lo,_⟩
  exact Nat.not_lt_of_le ((small_demand w h cov lo supp).trans
    (capped _ _ s fun z _ => cap z)) gap

theorem small_branch {F S : List W4} {m k : ℕ} {Q : List W4 → Prop}
    (perm : ∀ U V, List.Perm U V → Q U → Q V)
    (w : W4 → ℕ) (h : Fin 4 → Sym → ℕ) (s : ℕ) (x : W4)
    (hole : Hole F S x) (supp : ∀ z, w z ≠ 0 → Hole F S z)
    (cap : ∀ y, gain 1 w h y ≤ s)
    (children : ∀ y, hammingDist x y ≤ 1 →
      demand (F ++ S) k w h ≤ gain 1 w h y + m * s → ¬ Extend F (S ++ [y]) m k Q) :
    ¬ Extend F S (m+1) k Q := by
  rintro ⟨R,hr,cov,lo,hq⟩
  rcases cov x with ⟨y,hy,hd⟩ | ⟨y,hy,hd⟩
  · exact Nat.not_lt_of_le hd (hole.1 y hy)
  rcases List.mem_append.mp hy with hs | hy
  · exact Nat.not_lt_of_le hd (hole.2 y hs)
  have rp : R.Perm (y :: R.erase y) := List.perm_cons_erase hy
  have len : (R.erase y).length = m := by
    have := rp.length_eq
    rw [List.length_cons,hr] at this
    exact Nat.succ.inj this.symm
  have lim := small_demand w h cov lo supp
  rw [(rp.map (gain 1 w h)).sum_eq,List.map_cons,List.sum_cons] at lim
  have rem := capped (R.erase y) (gain 1 w h) s (fun z _ => cap z)
  rw [len] at rem
  apply children y hd (lim.trans (Nat.add_le_add_left rem _))
  have sp : (S ++ R).Perm ((S ++ [y]) ++ R.erase y) := by
    rw [← List.append_cons]
    exact rp.append_left S
  refine ⟨R.erase y,len,?_,?_,perm _ _ sp hq⟩
  · intro z
    rcases cov z with hbig | ⟨a,ha,haz⟩
    · exact Or.inl hbig
    exact Or.inr ⟨a,sp.mem_iff.mp ha,haz⟩
  · intro j a
    have eq := ((sp.append_left F).filter (fun z : W4 => z j == a)).length_eq
    exact (lo j a).trans eq.le
end K563
end

/-! Certificate checks for the small-ball stage. -/
section
namespace K563.Tail
open Shapes Packed

def layerBill (F : List W4) (n : Nat) (j : Fin 4) : Nat :=
  let g (a : Sym) := (3 - freq F j a) * layerWeight n j a
  g 0 + (g 1 + (g 2 + (g 3 + g 4)))

def measure (F : List W4) (u n : Nat) : Nat :=
  u % 281474976710655 + if n = 0 then 0 else
    layerBill F n 0 + (layerBill F n 1 + (layerBill F n 2 + layerBill F n 3))

theorem measure_le (F : List W4) (u n : Nat) (h : u ≤ ones*16777215) :
    measure F u n ≤ demand F 3 (atW u ∘ packWord) (layerWeight n) := by
  unfold measure demand
  refine Nat.add_le_add (weight_total u (lt_of_le_of_lt h (by decide +kernel))) ?_
  split
  · exact Nat.zero_le _
  · simp only [layerBill, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
    exact le_rfl

def valid (u n s : Nat) : Bool :=
  decide (s < 4294967296) && (geMask (g1 u n) (2*s+1) == 0)

theorem valid_le (u n s : Nat) (hu : ∀ i, dig u i ≤ 16777215)
    (ok : valid u n s = true) (y : W4) :
    gain 1 (atW u ∘ packWord) (layerWeight n) y ≤ s := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have hg : atW (g1 u n) (packWord y) < 1099511627776 :=
    lt_of_le_of_lt (g1_bound u n hu _) (by decide)
  have hx := geMask_eq (g1 u n) (2*s+1) (packWord y) (by omega) hg
  rw [ok.2, show atW 0 (packWord y) = 0 from dig_zero _, g1_eq u n hu y] at hx
  split at hx <;> omega

def barriers : List W4 → Nat
  | [] => 0
  | y :: F => plane (packWord y) ||| barriers F

def walls : List W4 → Nat
  | [] => 0
  | y :: S => single y ||| walls S

private theorem clear (u p : Nat) (x : W4) (hz : u &&& p = 0)
    (hn : (atW u ∘ packWord) x ≠ 0) : atW p (packWord x) ≠ 281474976710655 := by
  intro hp
  have he := congrArg (fun a => dig a (idx (packWord x))) hz
  unfold atW at hp
  rw [dig_and, dig_zero, hp, dig_full _ (dig_lt _ _)] at he
  exact hn he

theorem supported (F S : List W4) (u : Nat) (hz : u &&& (barriers F ||| walls S) = 0) :
    ∀ x, (atW u ∘ packWord) x ≠ 0 → Hole F S x := by
  intro x hn
  rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hz
  obtain ⟨hf, hs⟩ := hz
  constructor
  · induction F with
    | nil => simp
    | cons y F ih =>
      rw [barriers, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hf
      have h := clear _ _ x hf.1 hn
      rw [plane_eq, ← dist_pack] at h
      exact List.forall_mem_cons.mpr ⟨by simpa using h, ih hf.2⟩
  · induction S with
    | nil => simp
    | cons y S ih =>
      rw [walls, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hs
      have h := clear _ _ x hs.1 hn
      rw [single_eq] at h
      exact List.forall_mem_cons.mpr ⟨by simpa using h, ih hs.2⟩

end K563.Tail
end

/-! Small-ball trees. A proposal supplies point and layer weights only.
The checker verifies their support and gain bound at each node and derives
the entire ordered list of necessary children from the split point. -/
section
namespace K563.Tail
open Shapes Packed

abbrev Generator := List W4 → List W4 → Nat → Nat → Nat × Nat

inductive Tree where
  | leaf (code : Nat)
  | split (code i : Nat) (children : List Tree)

def walk (f : Nat → Tree → Bool) : List Nat → List Tree → Bool
  | [], [] => true
  | j :: js, t :: ts => f j t && walk f js ts
  | _, _ => false

private theorem walk_mem {f : Nat → Tree → Bool} {js : List Nat} {ts : List Tree}
    (ok : walk f js ts = true) {j : Nat} (hj : j ∈ js) : ∃ t, f j t = true := by
  induction js generalizing ts with
  | nil => simp at hj
  | cons i js ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [walk, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 hj

def options (u n d r : Nat) (x : W4) : List Nat :=
  picks (single x &&& geMask (g1 u n) (2*(d-r)))

private theorem in_options (u n d r : Nat) (x y : W4)
    (hu : ∀ i, dig u i ≤ 16777215) (hx : hammingDist x y ≤ 1)
    (hy : d ≤ gain 1 (atW u ∘ packWord) (layerWeight n) y + r) :
    idx (packWord y) ∈ options u n d r x := by
  have g : atW (g1 u n) (packWord y) < 1099511627776 :=
    Nat.lt_of_le_of_lt (g1_bound _ _ hu _) (by decide)
  have a : 2*(d-r) ≤ atW (g1 u n) (packWord y) := by
    rw [g1_eq u n hu y]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr hy)
  apply mem_picks
  have z := single_eq x y
  rw [hammingDist_comm y x,ite_eq_left hx] at z
  have w := geMask_eq _ _ _ (Nat.lt_of_le_of_lt a g) g
  rw [ite_eq_left a] at w
  unfold atW at z w ⊢
  rw [dig_and,z,w]
  rfl

def cap (u n : Nat) : Nat := Six.peak (below (g1 u n) 625) / 2

/-- For a leaf the largest allowed cap is known directly from the demand.
No maximum over the gains is needed. -/
def checkLeaf (F S : List W4) (m : Nat) (pair : Nat × Nat) : Bool :=
  let u := crop pair.1
  let n := pair.2
  let d := measure (F ++ S) u n
  let s := if m == 0 then 4294967295 else (d-1)/m
  (u &&& (barriers F ||| walls S) == 0) && valid u n s && decide (m*s < d)

private theorem leaf_sound {F S : List W4} {m : Nat} {pair : Nat × Nat}
    (ok : checkLeaf F S m pair = true) : ¬ Extend F S m 3 (fun _ => True) := by
  simp only [checkLeaf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨hz,hv⟩,hd⟩ := ok
  exact small_reject _ _ _ (supported _ _ _ hz)
    (valid_le _ _ _ (crop_small _) hv)
    (Nat.lt_of_lt_of_le hd (measure_le _ _ _ Nat.and_le_right))

def marker (x : W4) := 1 <<< (48 * idx (packWord x))

private theorem marker_ne (x : W4) : (atW (marker x) ∘ packWord) x ≠ 0 := by
  simp only [Function.comp_apply,marker,atW,dig_left,Nat.le_refl,ite_true,Nat.sub_self]
  decide

def checkSplit (F S : List W4) (m : Nat) (pair : Nat × Nat) (x : W4)
    (ts : List Tree) (go : Nat → Tree → Bool) : Bool :=
  let u := crop pair.1
  let n := pair.2
  let d := measure (F ++ S) u n
  let s := cap u n
  let forbidden := barriers F ||| walls S
  (marker x &&& forbidden == 0) && (u &&& forbidden == 0) && valid u n s &&
    walk go (options u n d (m*s) x) ts

private theorem split_sound {F S : List W4} {m : Nat} {pair : Nat × Nat} {x : W4}
    {ts : List Tree} {go : Nat → Tree → Bool}
    (ok : checkSplit F S m pair x ts go = true)
    (recOK : ∀ j t, go j t = true → ¬ Extend F (S ++ [decode j]) m 3 (fun _ => True)) :
    ¬ Extend F S (m+1) 3 (fun _ => True) := by
  simp only [checkSplit, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨hx,hz⟩,hv⟩,hw⟩ := ok
  apply small_branch (fun _ _ _ _ => trivial) _ _ _ x
    (supported _ _ _ hx x (marker_ne x)) (supported _ _ _ hz)
    (valid_le _ _ _ (crop_small _) hv)
  intro y hy hgain
  have low := measure_le (F ++ S) (crop pair.1) pair.2 Nat.and_le_right
  have hy' := in_options _ _ _ _ _ _ (crop_small _) hy (low.trans hgain)
  obtain ⟨t,ht⟩ := walk_mem hw hy'
  have := recOK _ t ht
  rw [decode_idx] at this
  exact this

def check (gen : Generator) (F S : List W4) (m : Nat) (t : Tree) : Bool :=
  match t with
  | .leaf code => checkLeaf F S m (gen F S m code)
  | .split code i ts =>
    match m with
    | 0 => false
    | r+1 => checkSplit F S r (gen F S (r+1) code) (decode i) ts
        (fun j t' => check gen F (S ++ [decode j]) r t')
termination_by structural m

theorem check_sound {gen : Generator} {F S : List W4} {m : Nat} {t : Tree}
    (ok : check gen F S m t = true) : ¬ Extend F S m 3 (fun _ => True) := by
  induction m generalizing S t with
  | zero =>
    cases t with
    | leaf c => rw [check] at ok; exact leaf_sound ok
    | split c i ts => rw [check] at ok; contradiction
  | succ m ih =>
    cases t with
    | leaf c => rw [check] at ok; exact leaf_sound ok
    | split c i ts =>
      rw [check] at ok
      exact split_sound ok (fun _ _ h => ih h)

end K563.Tail
end

/-! The final large center and continuation by small-ball certificates. -/
section
namespace K563.Tail
open Shapes Packed

/-- The first 625 fields hold point weights. Layer weights follow them. -/
def unpack (code : Nat) : Nat × Nat := (crop code, code >>> 30000)

def finalGen : Generator := fun _ _ _ code => unpack code

def lastWalk (F : List W4) (z : Nat) (kids : List Tree) : Bool :=
  if kids.isEmpty then z == 0 else
    walk (fun i kid => check finalGen (F ++ [decode i]) [] 13 kid) (picks z) kids

/-- A small-ball tree is required only for an allowed last center
whose gain can supply the demand left after thirteen small balls. -/
def lastCheck (F : List W4) (mask s code : Nat) (kids : List Tree) : Bool :=
  let (u,n) := unpack code
  let t := 2 * (measure F u n - 13*s)
  valid u n s && (u &&& (barriers F ||| walls []) == 0) &&
    decide (t < 1099511627776) && lastWalk F (mask &&& geMask (g2 u n) t) kids

theorem supported_big {F : List W4} {u : Nat}
    (hz : u &&& (barriers F ||| walls []) = 0) :
    ∀ y ∈ F, ∀ x, hammingDist x y ≤ 2 → (atW u ∘ packWord) x = 0 := by
  intro y hy x hd
  by_contra hn
  exact Nat.not_lt_of_le hd ((supported F [] u hz x hn).1 y hy)

private theorem walk_has {f : Nat → Tree → Bool} {ids : List Nat} {kids : List Tree}
    (ok : walk f ids kids = true) {i : Nat} (hi : i ∈ ids) : ∃ kid, f i kid = true := by
  induction ids generalizing kids with
  | nil => simp at hi
  | cons j ids ih =>
    cases kids with
    | nil => contradiction
    | cons k kids =>
      rw [walk, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hi with rfl | h
      · exact ⟨k,ok.1⟩
      · exact ih ok.2 h

private theorem lastWalk_sound {F : List W4} {z : Nat} {kids : List Tree} {y : W4}
    (ok : lastWalk F z kids = true) (hy : atW z (packWord y) = 281474976710655) :
    ¬ Extend (F ++ [y]) [] 13 3 (fun _ => True) := by
  unfold lastWalk at ok
  split at ok
  · rw [beq_iff_eq] at ok
    rw [ok, atW, dig_zero] at hy
    contradiction
  · obtain ⟨kid,hk⟩ := walk_has ok (mem_picks _ _ hy)
    rw [decode_idx] at hk
    exact check_sound hk

theorem last_sound {F : List W4} {mask s code : Nat} {kids : List Tree}
    (ok : lastCheck F mask s code kids = true) :
    ¬ Possible F (fun y => atW mask (packWord y) = 281474976710655) 1 13 3 := by
  simp only [lastCheck, unpack, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨hv,hz⟩,ht⟩,hw⟩ := ok
  let u := crop code
  let n := code >>> 30000
  let t := 2 * (measure F u n - 13*s)
  apply reject_gain (b := 0) (atW u ∘ packWord) (layerWeight n) (fun _ => 0) s
    (supported_big hz) (valid_le u n s (crop_small _) hv)
  intro y hy hgain next
  have hg : atW (g2 u n) (packWord y) < 1099511627776 :=
    Nat.lt_of_le_of_lt (g2_bound u n (crop_small _) _) (by decide)
  have high : t ≤ atW (g2 u n) (packWord y) := by
    rw [g2_eq u n (crop_small _) y]
    have h := measure_le F u n Nat.and_le_right
    unfold t
    omega
  have mark := geMask_eq (g2 u n) t (packWord y) (of_decide_eq_true ht) hg
  rw [ite_eq_left high] at mark
  apply lastWalk_sound hw _ (last_big next)
  unfold atW at hy mark ⊢
  rw [dig_and,hy,mark]
  rfl

end K563.Tail
end

/-! Exhaustion of normalized five-row matrices by column prefixes. -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563
namespace Shapes

/-! ### A checked search over normalized matrices

Each column records the first row index for each symbol. The search
uses all 52 possible columns, with repeated rows allowed. -/
def column (x y z t : Symbol) : Five := fun i =>
  match i.val with | 0 => 0 | 1 => x | 2 => y | 3 => z | _ => t

def columns : List Five :=
  [column 0 0 0 0,
   column 0 0 0 4,
   column 0 0 3 0,
   column 0 0 3 3,
   column 0 0 3 4,
   column 0 2 0 0,
   column 0 2 0 2,
   column 0 2 0 4,
   column 0 2 2 0,
   column 0 2 2 2,
   column 0 2 2 4,
   column 0 2 3 0,
   column 0 2 3 2,
   column 0 2 3 3,
   column 0 2 3 4,
   column 1 0 0 0,
   column 1 0 0 1,
   column 1 0 0 4,
   column 1 0 1 0,
   column 1 0 1 1,
   column 1 0 1 4,
   column 1 0 3 0,
   column 1 0 3 1,
   column 1 0 3 3,
   column 1 0 3 4,
   column 1 1 0 0,
   column 1 1 0 1,
   column 1 1 0 4,
   column 1 1 1 0,
   column 1 1 1 1,
   column 1 1 1 4,
   column 1 1 3 0,
   column 1 1 3 1,
   column 1 1 3 3,
   column 1 1 3 4,
   column 1 2 0 0,
   column 1 2 0 1,
   column 1 2 0 2,
   column 1 2 0 4,
   column 1 2 1 0,
   column 1 2 1 1,
   column 1 2 1 2,
   column 1 2 1 4,
   column 1 2 2 0,
   column 1 2 2 1,
   column 1 2 2 2,
   column 1 2 2 4,
   column 1 2 3 0,
   column 1 2 3 1,
   column 1 2 3 2,
   column 1 2 3 3,
   column 1 2 3 4]

theorem col_cases : ∀ x y z t : Symbol,
    ren (column x y z t) = column x y z t →
    column x y z t ∈ columns := by decide +kernel

theorem covers_columns (f : Five) (hf : ren f = f) : f ∈ columns := by
  have z : f 0 = 0 := by simpa [ren] using (congrFun hf 0).symm
  have repr : column (f 1) (f 2) (f 3) (f 4) = f := by
    funext i
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
      exact (by decide : ∀ j : Symbol, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) _
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact z.symm
    all_goals rfl
  rw [← repr]
  exact col_cases _ _ _ _ (by rw [repr,hf])

/-- A prefix need not be extended once we have a smaller image of it.
The small tables code candidate permutations, checked for injectivity. -/

def rp (v : Fin 120) (i : Fin 5) : Fin 5 :=
  Fin.ofNat 5 ((1456810550362312582867086326728129084239175258294244282977200032170120480168545607248621492813699709663692943187181176879701954509800478529269374323641818556518541776224937740254574215644943193092543506103121249523411856907845171728298868644762528084919073211227372308774929865900191436449221135391782403252545762818850902310317981015059621996901376232012956780107059116238821867625975920687606351026963291138051862921001333014545746701856472872121491144353466815256996414470303052669004207715175605815648184132155298674806547980266156344968 >>> (3*(5*v.val+i.val))) &&& 7)

theorem rp_inj : ∀ v : Fin 120, ∀ i j, rp v i = rp v j → i = j := by decide +kernel

def cp (v : Fin 24) (i : Fin 4) : Fin 4 :=
  Fin.ofNat 4 ((10093336199636272809795221934809497900656774755556953639495625721810204555566738343560 >>> (3*(4*v.val+i.val))) &&& 7)

theorem cp_inj : ∀ v : Fin 24, ∀ i j, cp v i = cp v j → i = j := by decide +kernel

def firstScore (n : Nat) (A : Matrix) : Nat :=
  match n with
  | 0 => 0
  | 1 => colNum (A 0)
  | 2 => colNum (A 0)*3125 + colNum (A 1)
  | 3 => (colNum (A 0)*3125 + colNum (A 1))*3125 + colNum (A 2)
  | _ => score A

theorem firstScore_mono (A B : Matrix) (h : score A ≤ score B) (n : Nat) :
    firstScore n A ≤ firstScore n B := by
  have bnd (f : Five) : colNum f ≤ 3124 := by
    have w (i : Symbol) : (f i).val < 5 := (f i).isLt
    have p := w 0
    have q := w 1
    have r := w 2
    have s := w 3
    have t := w 4
    unfold colNum
    omega
  have low {x y z t : ℕ} (h : x*3125 + z ≤ y*3125 + t) (ht : t ≤ 3124) : x ≤ y := by omega
  have h3 := low h (bnd _)
  have h2 := low h3 (bnd _)
  have h1 := low h2 (bnd _)
  match n with
  | 0 => exact le_rfl
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => exact h

def agrees (n : Nat) (A B : Matrix) : Prop := ∀ j : Fin 4, j.val < n → A j = B j

theorem full_eq {A B : Matrix} (h : agrees 4 A B) : A = B :=
  funext (fun j => h j j.isLt)

theorem firstScore_eq {n : Nat} {A B : Matrix} (h : agrees n A B) :
    firstScore n A = firstScore n B := by
  match n with
  | 0 => rfl
  | 1 => simp only [firstScore,h 0 (by decide)]
  | 2 => simp only [firstScore,h 0 (by decide),h 1 (by decide)]
  | 3 => simp only [firstScore,h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  | m + 4 => rw [show A = B by funext j; exact h j (by omega)]

def smaller (n : ℕ) (B : Matrix) (w : ℕ) : Bool :=
  let r := rp (Fin.ofNat 120 (w/24))
  let c := cp (Fin.ofNat 24 w)
  decide (∀ j : Fin 4, j.val < n → (c j).val < n) &&
  decide (firstScore n (move B r c) < firstScore n B)

theorem smaller_false {A B : Matrix} {n w : ℕ} (hm : Minimal A) (h : agrees n A B)
    (hs : smaller n B w = true) : False := by
  let i := Fin.ofNat 120 (w/24)
  let k := Fin.ofNat 24 w
  let r : Symbol ≃ Symbol := Equiv.ofBijective (rp i)
    ⟨fun x y => rp_inj i x y,Finite.injective_iff_surjective.mp fun x y => rp_inj i x y⟩
  let c : Fin 4 ≃ Fin 4 := Equiv.ofBijective (cp k)
    ⟨fun x y => cp_inj k x y,Finite.injective_iff_surjective.mp fun x y => cp_inj k x y⟩
  have hc : ∀ j : Fin 4, j.val < n → (c j).val < n :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
  have ht : firstScore n (move B r c) < firstScore n B :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2
  have h' : agrees n (move A r c) (move B r c) := by
    intro j hj
    simp only [move,h _ (hc j hj)]
  rw [← firstScore_eq h,← firstScore_eq h'] at ht
  exact Nat.not_lt_of_ge (firstScore_mono _ _ (hm r c) n) ht

/-- Read a low-to-high bit stream. The leading bit 0 detects
a decreasing pair of columns. Bits 11 encode a reducing permutation
in the next twelve bits. Bits 10 request descent into the subtree. -/
def reject (n : ℕ) (B : Matrix) (w : ℕ) : Bool :=
  if w % 2 = 0 then
    decide (0 < n ∧ n ≤ 4 ∧ colNum (B (Fin.ofNat 4 (n-1))) < colNum (B (Fin.ofNat 4 (n-2))))
  else smaller n B (w / 4 % 4096)

theorem ordered (A : Matrix) (hm : Minimal A) (hn : ∀ j, ren (A j) = A j) :
    ∀ n : Nat, 0 < n → n ≤ 4 →
      colNum (A (Fin.ofNat 4 (n-2))) ≤ colNum (A (Fin.ofNat 4 (n-1))) := by
  have p (a b : Fin 4) := hm (Equiv.refl _) (Equiv.swap a b)
  have no (a b : Fin 4) : move A (Equiv.refl _) (Equiv.swap a b) = A ∘ (Equiv.swap a b) := by
    funext j; exact hn _
  have h1 := p 0 1
  have h2 := p 1 2
  have h3 := p 2 3
  rw [no] at h1 h2 h3
  let f := fun i => colNum (A i)
  change ((f 0*3125+f 1)*3125+f 2)*3125+f 3 ≤ ((f 1*3125+f 0)*3125+f 2)*3125+f 3 at h1
  change ((f 0*3125+f 1)*3125+f 2)*3125+f 3 ≤ ((f 0*3125+f 2)*3125+f 1)*3125+f 3 at h2
  change ((f 0*3125+f 1)*3125+f 2)*3125+f 3 ≤ ((f 0*3125+f 1)*3125+f 3)*3125+f 2 at h3
  intro n hp h4
  rcases show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega with rfl|rfl|rfl|rfl
  · exact le_rfl
  · exact show f 0 ≤ f 1 by omega
  · exact show f 1 ≤ f 2 by omega
  · exact show f 2 ≤ f 3 by omega

theorem reject_false {A B : Matrix} {n w : ℕ} (hm : Minimal A)
    (hn : ∀ j, ren (A j) = A j) (h : agrees n A B)
    (hr : reject n B w = true) : False := by
  unfold reject at hr
  split at hr
  · obtain ⟨hp,h4,lt⟩ := of_decide_eq_true hr
    have a : (Fin.ofNat 4 (n-2)).val < n := by
      change (n-2)%4 < n; omega
    have b : (Fin.ofNat 4 (n-1)).val < n := by
      change (n-1)%4 < n; omega
    rw [← h _ a,← h _ b] at lt
    exact Nat.not_lt_of_ge (ordered A hm hn n hp h4) lt
  exact smaller_false hm h hr

def put (B : Matrix) (d : Fin 4) (x : Five) : Matrix :=
  fun j => if j = d then x else B j

theorem put_agrees {A B : Matrix} {d : Fin 4} (h : agrees d.val A B) :
    agrees (d.val+1) A (put B d (A d)) := by
  intro j hj
  unfold put
  split
  · exact congrArg A (by assumption)
  · exact h j (by omega)

abbrev Branch (α : Type) := Nat × List α

def walk {α : Type} (q : Matrix → α → Bool) (d : Fin 4) (B : Matrix) :
    List Five → Nat → List α → Bool
  | [], _, _ => true
  | x::xs, w, ts =>
    let p := put B d x
    if w % 4 = 1 then
      match ts with
      | [] => false
      | t::us => q p t && walk q d B xs (w / 4) us
    else
      reject (d.val+1) p w && walk q d B xs (if w % 2 = 0 then w / 2 else w / 16384) ts

def branch {α : Type} (d : Fin 4) (q : Matrix → α → Bool)
    (B : Matrix) (t : Branch α) : Bool := walk q d B columns t.1 t.2

def safe {α : Type} (Q : Matrix → Nat → Bool) (A : Matrix) (n : Nat) (q : Matrix → α → Bool) : Prop :=
  ∀ (B : Matrix) (t : α), agrees n A B → q B t = true → ∃ n, Q A n = true

theorem branch_safe {α : Type} {Q : Matrix → Nat → Bool} {A : Matrix} (hm : Minimal A)
    (hn : ∀ j, ren (A j) = A j) (hall : ∀ j, A j ∈ columns)
    (d : Fin 4) {q : Matrix → α → Bool} (hq : safe Q A (d.val+1) q) :
    safe Q A d.val (branch d q) := by
  intro B t h ht
  have aux (xs : List Five) (w : Nat) (ts : List α) (hx : A d ∈ xs)
      (hs : walk q d B xs w ts = true) : ∃ n, Q A n = true := by
    induction xs generalizing w ts with
    | nil => contradiction
    | cons x xs ih =>
      rw [walk.eq_def] at hs
      dsimp only at hs
      split at hs
      · cases ts with
        | nil => contradiction
        | cons t ts =>
          obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
          rcases List.mem_cons.mp hx with he|he
          · subst x; exact hq _ _ (put_agrees h) ha
          · exact ih _ _ he hb
      · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
        rcases List.mem_cons.mp hx with he|he
        · subst x; exact False.elim (reject_false hm hn (put_agrees h) ha)
        · exact ih _ _ he hb
  exact aux _ _ _ (hall d) ht

/-- Each three-column prefix has its own proof for the fourth column.
This keeps the memory needed by kernel reduction bounded. -/
structure Checked (q : Matrix → Nat → Bool) where
  base : Matrix
  proof : ∃ t, branch 3 q base t = true

def three (x y z : Nat) : Matrix := fun j =>
  match j.val with
  | 0 => columns[x]?.getD (fun _ => 0)
  | 1 => columns[y]?.getD (fun _ => 0)
  | 2 => columns[z]?.getD (fun _ => 0)
  | _ => fun _ => 0

def Pass (q : Matrix → Nat → Bool) (x y z : Nat) : Prop :=
  ∃ t, branch 3 q (three x y z) t = true

def checked {q : Matrix → Nat → Bool} {x y z : Nat}
    (h : Pass q x y z) : Checked q := ⟨three x y z, h⟩

def matchesThree {q : Matrix → Nat → Bool} (B : Matrix) (u : Checked q) : Bool :=
  decide (∀ j : Fin 4, j.val < 3 → ∀ i : Symbol, B j i = u.base j i)

abbrev SearchTree (q : Matrix → Nat → Bool) :=
  Branch (Branch (Branch (Checked q)))
def scan (q : Matrix → Nat → Bool) (t : SearchTree q) : Bool :=
  branch 0 (branch 1 (branch 2 matchesThree)) (fun _ _ => 0) t

theorem scan_sound (q : Matrix → Nat → Bool)
    (t : SearchTree q) (ht : scan q t = true)
    (A : Matrix) (hm : Minimal A) (hn : ∀ j, ren (A j) = A j) : ∃ n, q A n = true := by
  have cols (j : Fin 4) := covers_columns (A j) (hn j)
  have base : safe q A 4 q := by
    intro B n h hb
    rw [full_eq h]
    exact ⟨n,hb⟩
  have threeSafe : safe q A 3 (@matchesThree q) := by
    intro B u h hb
    obtain ⟨t,ht⟩ := u.proof
    apply branch_safe hm hn cols 3 base _ _ _ ht
    intro j hj
    exact (h j hj).trans (funext (of_decide_eq_true hb j hj))
  have tree := branch_safe hm hn cols 0 (branch_safe hm hn cols 1
    (branch_safe hm hn cols 2 threeSafe))
  exact tree _ t (by intro j hj; exact False.elim (Nat.not_lt_zero j.val hj)) ht

end Shapes
end K563
end

/-! Normalization with multiplicities and the five single replacement tests. -/

section
namespace K563
open Shapes

private theorem five_perm (u : Sym → W4) (r : Sym ≃ Sym) :
    [u 0, u 1, u 2, u 3, u 4].Perm [u (r 0), u (r 1), u (r 2), u (r 3), u (r 4)] := by
  apply List.perm_iff_count.mpr
  intro x
  have entry (v : Sym → W4) :
      List.count x [v 0,v 1,v 2,v 3,v 4] =
      ∑ i : Fin 5, if v i == x then 1 else 0 := by
    simp only [List.count_cons, List.count_nil, Fin.sum_univ_succ]
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    let t : Sym → ℕ := fun i => if v i == x then 1 else 0
    change 0+t 4+t 3+t 2+t 1+t 0 = t 0 + (t 1 + (t 2 + (t 3 + (t 4 + 0))))
    omega
  exact (entry u).trans ((r.sum_comp (fun i => if u i == x then (1:ℕ) else 0)).symm.trans
    (entry (u ∘ r)).symm)

theorem rows_transform (A : Matrix) (r : Sym ≃ Sym) (c : Fin 4 ≃ Fin 4) :
    ∃ s : Fin 4 → Sym ≃ Sym, ((rows A).map (transform c s)).Perm (rows (move A r c)) := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice (fun j => ren_perm (A (c j) ∘ r))
  let u : Sym → W4 := fun i => transform c s (fun j => A j i)
  have e (i : Sym) : u (r i) = fun j => move A r c j i := funext fun j => hs j i
  have p := five_perm u r
  simp only [e] at p
  exact ⟨s, p⟩

theorem freq_transform (L : List W4) (c : Fin 4 ≃ Fin 4) (s : Fin 4 → Sym ≃ Sym)
    (j : Fin 4) (a : Sym) :
    freq (L.map (transform c s)) j a = freq L (c j) ((s j).symm a) := by
  obtain ⟨b, rfl⟩ := (s j).surjective a
  have he (v : Sym) : (s j v == s j b) = (v == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [freq, List.filter_map, transform, Function.comp_def, he]

/-- Normalize any five selected rows without losing the constraints on
    the remaining large centers or the minimum layer size. -/
theorem possible_normalize (A : Matrix) (r : Sym ≃ Sym) (c : Fin 4 ≃ Fin 4)
    {b m k : ℕ} (p : Possible (rows A) (Eligible (rows A)) b m k) :
    Possible (rows (move A r c)) (Eligible (rows (move A r c))) b m k := by
  obtain ⟨B,S,nb,ns,ok,cov,lo⟩ := p
  obtain ⟨s,perm⟩ := rows_transform A r c
  let g := transform c s
  have big : ((rows A ++ B).map g).Perm (rows (move A r c) ++ B.map g) := by
    rw [List.map_append]
    exact perm.append_right _
  refine ⟨B.map g, S.map g, by rw [List.length_map, nb], by rw [List.length_map, ns],
    ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact ((ok y hy).map g (transform_dist c s)).perm perm
  · intro w
    obtain ⟨x,rfl⟩ := transform_surj c s w
    rcases cov x with ⟨y,hy,hd⟩ | ⟨y,hy,hd⟩
    · exact Or.inl ⟨g y, big.mem_iff.mp (List.mem_map_of_mem hy),
        (transform_dist c s x y).le.trans hd⟩
    · exact Or.inr ⟨g y, List.mem_map_of_mem hy, (transform_dist c s x y).le.trans hd⟩
  · intro j a
    have allRows := big.append_right (S.map g)
    rw [← List.map_append] at allRows
    apply le_trans _ (allRows.filter (fun y : W4 => y j == a)).length_eq.le
    change k ≤ freq (((rows A ++ B) ++ S).map (transform c s)) j a
    rw [freq_transform]
    exact lo _ _

theorem seven_normalize
    (reject : ∀ A : Matrix, Minimal A → (∀ j, ren (A j) = A j) →
      ¬ Possible (rows A) (Eligible (rows A)) 2 13 3) :
    NoMixed 7 13 3 := by
  intro big S len count lo cov
  obtain ⟨F,B,perm,hf,_,eligible⟩ := selectFive big (by omega)
  have possible : Possible F (Eligible F) 2 13 3 := by
    refine ⟨B,S,?_,count,eligible,?_,?_⟩
    · have := perm.length_eq
      rw [List.length_append] at this
      omega
    · intro x
      rcases cov x with ⟨y,hy,hd⟩ | hs
      · exact Or.inl ⟨y,perm.mem_iff.mp hy,hd⟩
      · exact Or.inr hs
    · intro j a
      exact (lo j a).trans (((perm.append_right S).filter (fun y : W4 => y j == a)).length_eq.le)
  obtain ⟨a, _, rfl, h4⟩ := List.length_eq_succ_iff.mp hf
  obtain ⟨b, _, rfl, h3⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨c, _, rfl, h2⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨d, _, rfl, h1⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp h1
  let A : Matrix := fun j => ![a j, b j, c j, d j, e j]
  obtain ⟨r,t,hm,hn⟩ := minimize_rows A
  exact reject _ hm hn (possible_normalize A r t possible)

end K563
end

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563.Seven
open Shapes Packed
open Six (clip fastLines smallCap peak)

/-- Unresolved five-row matrices, indexed from zero. -/
def remaining : List Matrix := [
  put (three 3 14 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 3 38 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 3 50 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 3 51 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 13 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 14 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 38 42) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 38 50) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 38 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 50 50) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 4 50 50) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 50 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 4 51 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 10 47) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 10 10 47) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 10 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 12 50) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 12 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 14 24) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 10 14 24) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 14 46) 3 (columns[47]?.getD (fun _ => 0)),
  put (three 10 14 46) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 14 47) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 10 14 47) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 10 14 47) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 14 49) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 10 14 49) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 10 14 49) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 14 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 20 34) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 20 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 22 38) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 22 50) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 22 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 24) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 34) 3 (columns[38]?.getD (fun _ => 0)),
  put (three 10 24 34) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 10 24 34) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 42) 3 (columns[47]?.getD (fun _ => 0)),
  put (three 10 24 42) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 47) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 10 24 47) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 10 24 47) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 10 24 47) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 48) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 10 24 48) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 10 24 48) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 24 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 47 47) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 10 47 47) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 10 47 47) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 47 48) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 10 47 48) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 47 49) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 47 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 10 51 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 14 24) 3 (columns[34]?.getD (fun _ => 0)),
  put (three 14 14 24) 3 (columns[46]?.getD (fun _ => 0)),
  put (three 14 14 24) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 14 14 24) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 14 46) 3 (columns[46]?.getD (fun _ => 0)),
  put (three 14 14 46) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 14 14 46) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 14 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 24 34) 3 (columns[38]?.getD (fun _ => 0)),
  put (three 14 24 34) 3 (columns[50]?.getD (fun _ => 0)),
  put (three 14 24 34) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 24 38) 3 (columns[48]?.getD (fun _ => 0)),
  put (three 14 24 38) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 24 42) 3 (columns[46]?.getD (fun _ => 0)),
  put (three 14 24 42) 3 (columns[49]?.getD (fun _ => 0)),
  put (three 14 24 42) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 24 50) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 24 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 46 51) 3 (columns[51]?.getD (fun _ => 0)),
  put (three 14 51 51) 3 (columns[51]?.getD (fun _ => 0))]

def entry (i : Nat) := remaining[i]?.getD (fun _ _ => 0)

def iterate (ok mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _,w,_ => w
  | n+1, t,w,prev =>
    let l := fastLines w
    let g := l - 3*w
    let f := (fastLines l + 6*w - 9*l) &&& ok
    let c := ((w % 281474976710655) + 13 * peak g - peak f) / 2
    let d := (w % 281474976710655) - c
    let r := clip (ones * (140737488355328 + 2048 - c) + 13*g)
    let s := clip (ones * (140737488355328 + 2048 - d) + f) &&& ok
    let e := r % 281474976710655
    let j := s % 281474976710655
    let a := (256*j + (e+j)/2) / (e+j)
    let b := 256-a
    let u := ((r*(13*a)) >>> 8) &&& (ones*1099511627775)
    let v := ((s*(2*b)) >>> 8) &&& (ones*1099511627775)
    let p := fastLines v
    let cost := (fastLines (u*2+p) + 6*v - 6*u - 9*p) >>> 1
    let total := (a*e+b*j)/512
    let beta := 255*t/(t+3)
    let next := (clip (ones*(140737488355328+total) + w*((256+beta)*16) -
      prev*(beta*16) - cost) >>> 12) &&& mask
    iterate ok mask n (t+1) next w

def propose (A : Matrix) (ok n : Nat) : Nat :=
  let mask := ((ones*281474976710655) ^^^ Six.blocked A) &&& (ones*16777215)
  let initial := mask &&& (ones*65536)
  iterate ok mask n 0 initial initial

def go (A : Matrix) (n : Nat) : Bool :=
  if 76 ≤ n then
    verify A (allowed A) (n - 76) ((n - 76) >>> 30000)
  else
    decide (n < 76) && decide (∀ j i, A j i = entry n j i)

def Tail : Prop := ∀ i : Nat, i < 76 →
  ¬ Possible (rows (entry i)) (Eligible (rows (entry i))) 2 13 3

theorem pass (rest : Tail) (A : Matrix) (n : Nat) (ok : go A n = true) :
    ¬ Possible (rows A) (Eligible (rows A)) 2 13 3 := by
  unfold go at ok
  split at ok
  · exact sound A (allowed A) (n - 76) ((n - 76) >>> 30000) ok (allowed_eq A)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : A = entry n := funext fun j => funext (ok.2 j)
    rw [eq]
    exact rest _ ok.1
end K563.Seven
end

/-! Each root checks its first weight vector and the exact list of sixth
centers. The proofs below permit independent batches of continuations. -/
section
set_option maxHeartbeats 0
namespace K563.Tail
open Shapes Packed

structure Job where
  id : Nat
  value : Nat
  limit : Nat
  choices : List Nat

structure Line where
  i : Nat
  value : Nat
  limit : Nat
  kids : List Tree

namespace Job
def F (r : Job) := rows (Seven.entry r.id)
def mask (r : Job) := Seven.allowed (Seven.entry r.id)
def w (r : Job) := crop r.value
def cut (r : Job) := 2*(measure r.F r.w 0 - 13*r.limit)
def sixth (r : Job) := picks (r.mask &&& geMask (g2 r.w 0) ((r.cut+1)/2))
def options (r : Job) (i : Nat) := secondMask r.mask (g2 r.w 0) i r.cut
def extend (r : Job) (i : Nat) := r.F ++ [decode i]
def done (r : Job) (i : Nat) := ¬ Possible (r.extend i)
  (fun y => atW (r.options i) (packWord y) = 281474976710655) 1 13 3

def test (r : Job) (l : Line) :=
  lastCheck (r.extend l.i) (r.options l.i) l.limit l.value l.kids
end Job

structure Chunk (r : Job) where
  ids : List Nat
  proof : ∀ i ∈ ids, r.done i

/-- A segment covers exactly the specified consecutive choices of the sixth center. -/
def Works (r : Job) (off len : Nat) : Prop :=
  ∀ i ∈ (r.choices.drop off).take len, r.done i

theorem segment {r : Job} {off len : Nat} (ls : List Line)
    (ok : ((ls.map Line.i == (r.choices.drop off).take len) && ls.all r.test) = true) :
    Works r off len := by
  obtain ⟨eq, h⟩ := Bool.and_eq_true_iff.mp ok
  intro i hi
  rw [← beq_iff_eq.mp eq] at hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
  exact last_sound (List.all_eq_true.mp h l hl)

def part {r : Job} {off len : Nat} (h : Works r off len) : Chunk r :=
  ⟨(r.choices.drop off).take len, h⟩

/-- The indices supplied to the segments are hints. The kernel checks
their concatenation against the computed list of sixth centers. -/
def rootTest (r : Job) (cs : List (Chunk r)) : Bool :=
  valid r.w 0 r.limit && (r.w &&& (barriers r.F ||| walls []) == 0) &&
  decide (r.cut < 1099511627776) && (r.sixth == cs.flatMap Chunk.ids)

def Closed (i : Nat) : Prop :=
  ¬ Possible (rows (Seven.entry i)) (Eligible (rows (Seven.entry i))) 2 13 3

theorem root_sound (r : Job) (cs : List (Chunk r)) (ok : rootTest r cs = true) : Closed r.id := by
  simp only [rootTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨valid',zero⟩,ht⟩,h⟩ := ok
  have hu : ∀ i, dig r.w i ≤ 16777215 := crop_small _
  apply pair_step r.w 0 r.limit r.mask r.cut hu (supported_big zero)
    (valid_le _ _ _ hu valid') (Seven.allowed_eq _) ht
  · have bound := measure_le r.F r.w 0 (show crop r.value ≤ ones*16777215 from Nat.and_le_right)
    change r.cut + 26*r.limit ≤ 2 * demand r.F 3 (atW r.w ∘ packWord) (layerWeight 0) ∨ r.cut = 0
    unfold Job.cut
    omega
  · intro i hi
    change i ∈ r.sixth at hi
    rw [h] at hi
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hi
    exact c.proof _ hc

structure Finished where
  id : Nat
  proof : Closed id

def closeRoot (r : Job) (cs : List (Chunk r)) (ok : rootTest r cs = true) : Finished :=
  ⟨r.id,root_sound r cs ok⟩

theorem collect (xs : List Finished) (h : (xs.map Finished.id == List.range 76) = true) :
    Seven.Tail := by
  intro i hi
  have mem := List.mem_range.mpr hi
  rw [← beq_iff_eq.mp h] at mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact x.proof

end K563.Tail
end

/-! Deterministic generation of trial weights. These definitions are used
only while elaborating the data. No proof depends on their correctness. -/
section
set_option maxHeartbeats 0
namespace K563.Tail.Search
open Shapes Packed Six
-- Pack the even and odd layer indices in separate blocks of ten 48-bit fields.
def feeLo : Nat := (2^480 - 1) / 16777217
def feeOnes : Nat := (2^960 - 1) / 281474976710655

def feeOpen (h : Nat) := (h &&& feeLo) ||| ((h >>> 24 &&& feeLo) <<< 480)
def feeClose (z : Nat) := (z &&& feeLo) ||| ((z >>> 480 &&& feeLo) <<< 24)

-- The high half is reversed for the scalar product with the layer weights.
def feeTerms (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let t := 48*(i/2 + 10*(i%2))
    let d := b >>> (3*i) &&& 7
    (d <<< t) + (d <<< (1872-t)) + feeTerms b i

-- Fold the 625 residuals successively to 125, 25 and 5 fields.
-- Each of the first three coordinates has five blocks to sum.
def feeSlice (x n : Nat) := (x &&& ((1 <<< n) - 1)) % 281474976710655

def feeCosts (e : Nat) :=
  let a := e % (2^6000 - 1)
  let b := a % (2^1200 - 1)
  let c := b % (2^240 - 1)
  feeSlice e 6000 + (feeSlice (e >>> 12000) 6000 <<< 48) +
  (feeSlice (e >>> 24000) 6000 <<< 96) + (feeSlice (a >>> 1200) 1200 <<< 144) +
  (feeSlice (a >>> 3600) 1200 <<< 192) + (feeSlice b 240 <<< 240) +
  (feeSlice (b >>> 480) 240 <<< 288) + (feeSlice (b >>> 960) 240 <<< 336) +
  ((c >>> 48 &&& 281474976710655) <<< 384) + ((c >>> 144 &&& 281474976710655) <<< 432) +
  (feeSlice (e >>> 6000) 6000 <<< 480) + (feeSlice (e >>> 18000) 6000 <<< 528) +
  (feeSlice a 1200 <<< 576) + (feeSlice (a >>> 2400) 1200 <<< 624) +
  (feeSlice (a >>> 4800) 1200 <<< 672) + (feeSlice (b >>> 240) 240 <<< 720) +
  (feeSlice (b >>> 720) 240 <<< 768) + ((c &&& 281474976710655) <<< 816) +
  ((c >>> 96 &&& 281474976710655) <<< 864) + ((c >>> 192) <<< 912)

-- Repeat five 24-bit weights in 48-bit fields with stride s ≥ 240 bits.
def feeBand (h s : Nat) :=
  let geometric (k : Nat) := ((1 <<< (5*k))-1) / ((1 <<< k)-1)
  let a := ((h &&& 1329227995784915872903807060280344575) * geometric (s-24)) &&&
    (geometric s * 16777215)
  ((a <<< s) - a) / 281474976710655

def fastBroadcast (h : Nat) :=
  let first := feeBand h 6000
  let b := feeBand (h >>> 120) 1200
  let b2 := b + (b <<< 6000)
  let second := b2 + (b2 <<< 12000) + (b <<< 24000)
  let third := feeBand (h >>> 240) 240 * ((2^30000-1)/(2^1200-1))
  let x := h >>> 360
  let d := (x &&& 16777215) + ((x >>> 24 &&& 16777215) <<< 48) +
    ((x >>> 48 &&& 16777215) <<< 96) + ((x >>> 72 &&& 16777215) <<< 144) +
    ((x >>> 96) <<< 192)
  first + second + third + d * ((2^30000-1)/(2^240-1))

def needAt (F : List W4) : Nat → Nat
  | 0 => 0
  | i+1 => (3 - freq F ⟨i / 5 % 4, Nat.mod_lt _ (by decide)⟩
      ⟨i%5, Nat.mod_lt _ (by decide)⟩) <<< (3*i) ||| needAt F i

def feeStep (terms h prev e total beta : Nat) :=
  let inc := (feeOpen h * ((256+beta)*128)) + (terms &&& (2^960-1))*total
  let dec := feeOpen prev * (beta*128) + feeCosts e
  let z := (feeOnes <<< 47) + inc - dec
  let keep := (z >>> 47) &&& feeOnes
  feeClose ((z >>> 15) &&& (keep*16777215))

def run (mask ok b m terms : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _,w,h,_,_ => w + (h <<< 30000)
  | n+1,t,w,h,prev,ph =>
    let fee := if terms == 0 then 0 else fastBroadcast h
    let d := w % 281474976710655 +
      (if terms == 0 then 0 else (((terms >>> 960) * feeOpen h) >>> 912 &&& 281474976710655))
    let l := fastLines w
    let g := l - 3*w + fee
    let f := if b == 0 then 0 else b * ((((fastLines l + 6*w - 9*l) >>> 1) &&& (ones*1099511627775)) + fee) &&& ok
    let c := if b == 0 then d else (d + m * peak g - peak f) / 2
    let r := clip (ones * (140737488355328 + 2048 - c) + m*g)
    -- The difference d-c may be negative. Add c before subtracting d.
    let s := if b == 0 then 0 else clip (ones * (140737488355328 + 2048 + c - d) + f) &&& ok
    let e := r % 281474976710655
    let j := s % 281474976710655
    let a := if b == 0 then 256 else (256*j + (e+j)/2) / (e+j)
    let u := ((r*(m*a)) >>> 8) &&& (ones*1099511627775)
    let v := ((s*(b*(256-a))) >>> 8) &&& (ones*1099511627775)
    let p := if b == 0 then 0 else fastLines v
    let cost := (fastLines (u*2+p) + 6*v - 6*u - 9*p) >>> 1
    let total := if b == 0 then e else (a*e+(256-a)*j)/512
    let beta := 255*t/(t+3)
    let next := (clip (ones*(140737488355328+total) + w*((256+beta)*16) -
      prev*(beta*16) - cost) >>> 12) &&& mask
    let nh := if terms == 0 then 0 else feeStep terms h ph (u+v) total beta
    run mask ok b m terms n (t+1) next nh w h

def gen (F S : List W4) (ok b m t : Nat) :=
  let mask := crop ((ones*281474976710655) ^^^ (barriers F ||| walls S))
  let w := mask &&& (ones*65536)
  let terms := if t < 1024 then 0 else feeTerms (needAt (F ++ S) 20) 20
  run mask ok b m terms (t%1024) 0 w 0 w 0

def first (i t : Nat) :=
  let A := Seven.entry i
  gen (rows A) [] (Seven.allowed A) 2 13 t
end K563.Tail.Search
end

/-! Decode the step counts at elaboration time. Each elaborator produces
only data, never a proof. The kernel checks the resulting literals. -/
section
set_option maxHeartbeats 0
namespace K563.Tail
open Lean Elab Term Shapes Packed
def mkListLit (tp : Expr) (xs : List Expr) : TermElabM Expr :=
  return xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [.zero]) tp x rest)
    (mkApp (mkConst ``List.nil [.zero]) tp)

def start (i t : Nat) : Job :=
  let u := Search.first i t
  let r : Job := ⟨i,u,cap u 0,[]⟩
  { r with choices := r.sixth }

elab "seedOf " i:num t:num : term => do
  let r := start i.getNat t.getNat
  let ids ← mkListLit (mkConst ``Nat) (r.choices.map mkRawNatLit)
  return mkApp4 (mkConst ``Job.mk) (mkRawNatLit r.id) (mkRawNatLit r.value) (mkRawNatLit r.limit) ids

def trees (F S : List W4) (m tape : Nat) : TermElabM (Expr × Nat) := do
  let code := Search.gen F S 0 0 m (tape &&& 2047)
  if tape &&& 2048 == 0 then
    return (mkApp (mkConst ``Tree.leaf) (mkRawNatLit code), tape >>> 12)
  match m with
  | 0 => throwError "split after the last center"
  | m+1 =>
    let i := (tape >>> 12) &&& 1023
    let (u,n) := unpack code
    let js := options u n (measure (F ++ S) u n) (m*cap u n) (decode i)
    let mut a := tape >>> 22
    let mut out := #[]
    for j in js do
      let (x,b) ← trees F (S ++ [decode j]) m a
      out := out.push x
      a := b
    let kids ← mkListLit (mkConst ``Tree) out.toList
    return (mkApp3 (mkConst ``Tree.split) (mkRawNatLit code) (mkRawNatLit i) kids, a)
termination_by structural m

def linesFor (r : Job) (offset len tape : Nat) : TermElabM Expr := do
  let mut a := tape
  let mut out := #[]
  let g := g2 r.w 0
  let mask := r.mask
  let t := r.cut
  for i in ((r.choices.drop offset).take len) do
    let F := r.extend i
    let ok := secondMask mask g i t
    let code := Search.gen F [] ok 1 13 (a &&& 2047)
    a := a >>> 11
    let (u,n) := unpack code
    let s := cap u n
    let z := ok &&& geMask (g2 u n) (2*(measure F u n - 13*s))
    let mut kids := #[]
    for j in picks z do
      let (x,b) ← trees (F ++ [decode j]) [] 13 a
      kids := kids.push x
      a := b
    let tail ← mkListLit (mkConst ``Tree) kids.toList
    out := out.push (mkApp4 (mkConst ``Line.mk) (mkRawNatLit i) (mkRawNatLit code) (mkRawNatLit s) tail)
  unless a == 1 && out.size == len do
    throwError "step count stream mismatch at root {r.id}, offset {offset}"
  mkListLit (mkConst ``Line) out.toList

elab "expandRows " i:num t:num offset:num len:num tape:num : term =>
  linesFor (start i.getNat t.getNat) offset.getNat len.getNat tape.getNat
end K563.Tail
end

/-!
## One exhaustive scan for both mixed coverings

Each normalized matrix has two certificates. The low 30,032 bits encode
a point-weight vector and a cap for six large balls. The high bits encode
the same data for seven large balls, offset by 76 to reserve indices for
the exceptional matrices. Both tests use the same three-column prefixes.
-/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563.Joint
open Shapes

def go (A : Matrix) (n : Nat) : Bool :=
  Six.go A (n &&& ((1 <<< 30032) - 1)) && Seven.go A (n >>> 30032)

/-- Reconstruct the trial weights from the two iteration counts.
The two verifiers check the resulting integers independently. -/
def trial (A : Matrix) (steps : Nat) : Nat :=
  let u := Six.propose A (steps % 128)
  let a := u + (Six.smallCap u <<< 30000)
  let k := steps / 128
  let b := if k < 512 then
      let v := Seven.propose A (Seven.allowed A) k
      v + (Six.smallCap v <<< 30000) + 76
    else k - 512
  a + (b <<< 30032)

open Lean Elab Term in
elab "weightsFor " x:num y:num z:num bits:num counts:num : term => do
  let B := three x.getNat y.getNat z.getNat
  let mut w := bits.getNat
  let mut tape := counts.getNat
  let mut out := #[]
  for c in columns do
    if w % 4 == 1 then
      let A := put B 3 c
      out := out.push (mkRawNatLit (trial A (tape &&& 131071)))
      tape := tape >>> 17
      w := w >>> 2
    else
      w := w >>> (if w % 2 == 0 then 1 else 14)
  unless tape == 1 do
    throwError "invalid root certificate stream"
  K563.Tail.mkListLit (mkConst ``Nat) out.toList

theorem t430 : Pass go 10 14 23 := ⟨(0xaaad2eb4bad2eb4ba938e4e3a818e063b131920e483920e4838e16063818e063a6c61d1800000,weightsFor 10 14 23 0xaaad2eb4bad2eb4ba938e4e3a818e063b131920e483920e4838e16063818e063a6c61d1800000 0x4b72c299a19108ba682922199504c484c582416369f), by decide +kernel⟩
theorem t233 : Pass go 3 7 23 := ⟨(0xaaaaaaaaa920e483920e483920e483920e483a800000,weightsFor 3 7 23 0xaaaaaaaaa920e483920e483920e483920e483a800000 0x20c0c018402a240b16060a0445028080c0e078701c58181413040807030481a08131000020245810140c180602), by decide +kernel⟩
theorem t392 : Pass go 4 36 38 := ⟨(0x1555213259d5244d4000000000,weightsFor 4 36 38 0x1555213259d5244d4000000000 0x85044272a12130488016381c420692088a0203c0b18020d), by decide +kernel⟩
theorem t265 : Pass go 3 10 38 := ⟨(0x155554907241c9074000000000,weightsFor 3 10 38 0x155554907241c9074000000000 0x82a200c140b0c04468224c1614038a060682a1c1618060e), by decide +kernel⟩
theorem t255 : Pass go 3 10 12 := ⟨(0x501ac06b01ad406b01ac903240c90301ad54903240c06b01ac903240c06b240c903240d406b01ad094c06b094c253094d406f000,weightsFor 3 10 12 0x501ac06b01ad406b01ac903240c90301ad54903240c06b01ac903240c06b240c903240d406b01ad094c06b094c253094d406f000 0x2070703c3818240b0a0a0803428181c0c0c030802830161c06060702), by decide +kernel⟩
theorem t237 : Pass go 3 7 37 := ⟨(0x2aaaaa483920ea000000000,weightsFor 3 7 37 0x2aaaaa483920ea000000000 0x20a0701c500a240616040b014481a140c10088601458101409080402), by decide +kernel⟩
theorem t157 : Pass go 1 12 24 := ⟨(0x5555a5d54d93364d4493124d241c907241c907241c907124c493124d000000,weightsFor 1 12 24 0x5555a5d54d93364d4493124d241c907241c907241c907124c493124d000000 0x40a12061001458082c051c028b01c301228041605080147010100614028b), by decide +kernel⟩
theorem t82 : Pass go 1 3 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaaa848e123aaaa80,weightsFor 1 3 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaaa848e123aaaa80 0x8000c0d040682000281a18000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t243 : Pass go 3 7 49 := ⟨(0x2a000000000000,weightsFor 3 7 49 0x2a000000000000 0x8724815220911), by decide +kernel⟩
theorem t312 : Pass go 3 38 38 := ⟨(0x142435090c243090c0734913244c0734000000000,weightsFor 3 38 38 0x142435090c243090c0734913244c0734000000000 0x40a180a19044d80c74101a018e), by decide +kernel⟩
theorem t379 : Pass go 4 14 35 := ⟨(0xa03180c6031b10180c6031ac406031a3218c86321800000000,weightsFor 4 14 35 0xa03180c6031b10180c6031ac406031a3218c86321800000000 0x4061a0496030a81a4c0c2e0312), by decide +kernel⟩
theorem t161 : Pass go 1 12 46 := ⟨(0x15240d400000000000,weightsFor 1 12 46 0x15240d400000000000 0x20808040800a300d1a020d), by decide +kernel⟩
theorem t55 : Pass go 1 1 2 := ⟨(0x14243240d090c243090c243240c903240c90342435240c903240c903240c903240c903240c903090c243090c243090c243090c243090c2435555554,weightsFor 1 1 2 0x14243240d090c243090c243240c903240c90342435240c903240c903240c903240c903240c903090c243090c243090c243090c243090c2435555554 0x800000004000200010000800000002000000000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t45 : Pass go 0 10 22 := ⟨(0x142ab0aac2ab5a1c2ab3f3c2ab5271c2ab5c333f3c0c750aac2ab241c9070aac0c7031c0c70abc2af0abc00000,weightsFor 0 10 22 0x142ab0aac2ab5a1c2ab3f3c2ab5271c2ab5c333f3c0c750aac2ab241c9070aac0c7031c0c70abc2af0abc00000 0x800000b04048200010100800040002), by decide +kernel⟩
theorem t217 : Pass go 3 6 46 := ⟨(0x1036d240d400000000000,weightsFor 3 6 46 0x1036d240d400000000000 0x103858062c0414030e), by decide +kernel⟩
theorem t34 : Pass go 0 4 13 := ⟨(0x280c603180c6a03180c6481920648180c6ac3ae481920603180c6481920603192064818c2ea03180c6123848e031848e123848ea000,weightsFor 0 4 13 0x280c603180c6a03180c6481920648180c6ac3ae481920603180c6481920603192064818c2ea03180c6123848e031848e123848ea000 0x80000000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t302 : Pass go 3 35 51 := ⟨(0x8000000000000,weightsFor 3 35 51 0x8000000000000 0x20b85), by decide +kernel⟩
theorem t165 : Pass go 1 12 51 := ⟨(0x8000000000000,weightsFor 1 12 51 0x8000000000000 0x20687), by decide +kernel⟩
theorem t53 : Pass go 0 51 51 := ⟨(0x8000000000000,weightsFor 0 51 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t435 : Pass go 10 14 51 := ⟨(0x8000000000000,weightsFor 10 14 51 0x8000000000000 0x30e28), by decide +kernel⟩
theorem t431 : Pass go 10 14 24 := ⟨(0x5555a5d6975a5d271c9c7271d031c0c7031d241c907241c907241c70b031c0c7031d000000,weightsFor 10 14 24 0x5555a5d6975a5d271c9c7271d031c0c7031d241c907241c907241c70b031c0c7031d000000 0x6133509261a4f1aa842c3c221b150f062907e44101f), by decide +kernel⟩
theorem t356 : Pass go 4 10 36 := ⟨(0x55555490755000000000,weightsFor 4 10 36 0x55555490755000000000 0x82a1c1018110b0645830481b22098c02c68242c1e200e0c01c481a600f16030f), by decide +kernel⟩
theorem t421 : Pass go 10 12 36 := ⟨(0x525ec97b25ed5a5c97b25ed66bc90754523000000000,weightsFor 10 12 36 0x525ec97b25ed5a5c97b25ed66bc90754523000000000 0x8fa1c191a0b8a060803020161e0909), by decide +kernel⟩
theorem t402 : Pass go 4 38 48 := ⟨(0x525bc96f000000000000,weightsFor 4 38 48 0x525bc96f000000000000 0x490342623), by decide +kernel⟩
theorem t416 : Pass go 10 12 13 := ⟨(0x206580f603d80f6ad2603d80f6065819606580f606581960658196481920603d80f6481920603d81960658196a03d80f6851603d85161458516819e000,weightsFor 10 12 13 0x206580f603d80f6ad2603d80f6065819606580f606581960658196481920603d80f6481920603d81960658196a03d80f6851603d85161458516819e000 0x43a0e1896064581e24140e0405), by decide +kernel⟩
theorem t121 : Pass go 1 8 23 := ⟨(0xaaaaa938e4e3a818e063a920e483920e483920e063818e063a800000,weightsFor 1 8 23 0xaaaaa938e4e3a818e063a920e483920e483920e063818e063a800000 0x200040341010140d04008202c100008000400020381028141006000203c10000800040002), by decide +kernel⟩
theorem t209 : Pass go 3 6 18 := ⟨(0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aad49bd0abc2af0abc2af0abc2af0abc0000,weightsFor 3 6 18 0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aad49bd0abc2af0abc2af0abc2af0abc0000 0x800000f0409860783812080004000200010000c0008000304810000c00060003), by decide +kernel⟩
theorem t388 : Pass go 4 35 42 := ⟨(0x118ad186c0674247019c06740000000000,weightsFor 4 35 42 0x118ad186c0674247019c06740000000000 0x10b088347410260b0b), by decide +kernel⟩
theorem t159 : Pass go 1 12 38 := ⟨(0x155569756974907241c9074000000000,weightsFor 1 12 38 0x155569756974907241c9074000000000 0x2040902870082c0b1e028a0346010200f20020d), by decide +kernel⟩
theorem t408 : Pass go 10 10 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3568342eb428b0a2c28b0a2c28b40c340ab400,weightsFor 10 10 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3568342eb428b0a2c28b0a2c28b40c340ab400 0x1018101a18080c050404820061404040183), by decide +kernel⟩
theorem t129 : Pass go 1 10 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354253094c253094c25340c35400,weightsFor 1 10 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354253094c253094c25340c35400 0x4000404840202814080004050202410000c00040002), by decide +kernel⟩
theorem t42 : Pass go 0 10 12 := ⟨(0x501ac06b01ad5a1c06b01ac903240c90301ad513cc903240c06b01ac903240c06b240c493124d406b01ad094c06b094c253094d406f000,weightsFor 0 10 12 0x501ac06b01ad5a1c06b01ac903240c90301ad513cc903240c06b01ac903240c06b240c493124d406b01ad094c06b094c253094d406f000 0x800000f0403020381000080004000200010000800040002), by decide +kernel⟩
theorem t33 : Pass go 0 4 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c613542a74247091c247091c24754067400,weightsFor 0 4 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c613542a74247091c247091c24754067400 0x800000004000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t70 : Pass go 1 2 9 := ⟨(0x280f603d80f6a03d80f6481920648180f6aa481920603d80f6481920603d92064819206a03d80f6a03d848e123848ea03d80fea00,weightsFor 1 2 9 0x280f603d80f6a03d80f6481920648180f6aa481920603d80f6481920603d92064819206a03d80f6a03d848e123848ea03d80fea00 0x100000000800040000000100008000400010001000080004000000010000000000000), by decide +kernel⟩
theorem t2 : Pass go 0 0 3 := ⟨(0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a063a8,weightsFor 0 0 3 0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a063a8 0x20000000000000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t281 : Pass go 3 13 45 := ⟨(0x280c603380cea00000000000,weightsFor 3 13 45 0x280c603380cea00000000000 0x1030480a0804160002), by decide +kernel⟩
theorem t125 : Pass go 1 8 46 := ⟨(0x1030d240d400000000000,weightsFor 1 8 46 0x1030d240d400000000000 0x1000280e08070a0002), by decide +kernel⟩
theorem t147 : Pass go 1 11 45 := ⟨(0x2061ad16481ab47ad1e00000000000,weightsFor 1 11 45 0x2061ad16481ab47ad1e00000000000 0x400040502), by decide +kernel⟩
theorem t48 : Pass go 0 10 51 := ⟨(0x8000000000000,weightsFor 0 10 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t434 : Pass go 10 14 49 := ⟨(0x2a000000000000,weightsFor 10 14 49 0x2a000000000000 0xc36961a5d0ca6), by decide +kernel⟩
theorem t423 : Pass go 10 12 38 := ⟨(0x155569725fc07f4907241c07f4000000000,weightsFor 10 12 38 0x155569725fc07f4907241c07f4000000000 0x12ccb8c6904a382c160a4a0786c7f381119), by decide +kernel⟩
theorem t232 : Pass go 3 7 22 := ⟨(0x1555555555241d241c907241c907241c9075400000,weightsFor 3 7 22 0x1555555555241d241c907241c907241c9075400000 0x8022c0618090b030581a28151408870303818180920060800030261c0b1207030503000180c140608038301c100d0c0002), by decide +kernel⟩
theorem t371 : Pass go 4 13 37 := ⟨(0x2aab53eaa48380cea000000000,weightsFor 4 13 37 0x2aab53eaa48380cea000000000 0x10c06022301216098d05070263810140c09064a82c280c300289), by decide +kernel⟩
theorem t370 : Pass go 4 13 36 := ⟨(0x5258c963258d4963258d490755000000000,weightsFor 4 13 36 0x5258c963258d4963258d490755000000000 0x4110e0c8c050602c24171e0b0a05c381e3015120385), by decide +kernel⟩
theorem t331 : Pass go 4 7 10 := ⟨(0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db0acd094c25340db5400,weightsFor 4 7 10 0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db0acd094c25340db5400 0x10383824280916098f01c3010300a20040b0284000080b14000602c28160800040407), by decide +kernel⟩
theorem t287 : Pass go 3 14 35 := ⟨(0xa03180c6031a80c6031aa031aa800000000,weightsFor 3 14 35 0xa03180c6031a80c6031aa031aa800000000 0x81a30081c0811018382c38061604880248016300c140705), by decide +kernel⟩
theorem t182 : Pass go 3 3 13 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000,weightsFor 3 3 13 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000 0x1034280c080b0e0002020382408120400020341000080d040000), by decide +kernel⟩
theorem t337 : Pass go 4 7 21 := ⟨(0x28556155855685568556a8556aaa1558556483920e15581be06f81be157855e157855e00000,weightsFor 4 7 21 0x28556155855685568556a8556aaa1558556483920e15581be06f81be157855e157855e00000 0x2000a01ca00c4c0c20040c030381008000c00050001800080b200886), by decide +kernel⟩
theorem t394 : Pass go 4 36 41 := ⟨(0x2a95e4b3a956969e4b3a5a7969e0000000000,weightsFor 4 36 41 0x2a95e4b3a956969e4b3a5a7969e0000000000 0x105450243022180988), by decide +kernel⟩
theorem t241 : Pass go 3 7 46 := ⟨(0x15240d400000000000,weightsFor 3 7 46 0x15240d400000000000 0x20b09010682e40161e018b), by decide +kernel⟩
theorem t119 : Pass go 1 8 21 := ⟨(0x2aaaaaaaaaa483920e483818e063818eaa00000,weightsFor 1 8 21 0x2aaaaaaaaaa483920e483818e063818eaa00000 0x20001000100008000400020001000080004000200410000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t198 : Pass go 3 4 38 := ⟨(0x142435090c243090c0674907241c0674000000000,weightsFor 3 4 38 0x142435090c243090c0674907241c0674000000000 0x40f18071200c90105c0328038c), by decide +kernel⟩
theorem t23 : Pass go 0 3 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400,weightsFor 0 3 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400 0x800000004000200010000800040002000100008000400020001000080004000200010000000000000), by decide +kernel⟩
theorem t332 : Pass go 4 7 11 := ⟨(0x81b603580d6035a80d603581b606d81b603581b606d81b606d920648180d6035920648180d606d81b606da80d6035a4ed80d684a6129a06d80de037800,weightsFor 4 7 11 0x81b603580d6035a80d603581b606d81b603581b606d81b606d920648180d6035920648180d606d81b606da80d6035a4ed80d684a6129a06d80de037800 0x10002816400c04008700010000c00040005), by decide +kernel⟩
theorem t18 : Pass go 0 3 3 := ⟨(0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a069a8,weightsFor 0 3 3 0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a069a8 0x20000000000008000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t188 : Pass go 3 3 51 := ⟨(0x8000000000000,weightsFor 3 3 51 0x8000000000000 0x20f09), by decide +kernel⟩
theorem t108 : Pass go 1 4 47 := ⟨(0xa121a800000000000,weightsFor 1 4 47 0xa121a800000000000 0x1004280c280626000a), by decide +kernel⟩
theorem t464 : Pass go 14 24 38 := ⟨(0x1032c25b5096c25b096c067033c0cf033c067033c000000000,weightsFor 14 24 38 0x1032c25b5096c25b096c067033c0cf033c067033c000000000 0xc8836434c0617), by decide +kernel⟩
theorem t470 : Pass go 51 51 51 := ⟨(0x8000000000000,weightsFor 51 51 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t432 : Pass go 10 14 46 := ⟨(0x1030d68b240d5a3c00000000000,weightsFor 10 14 46 0x1030d68b240d5a3c00000000000 0x6155d0a2b), by decide +kernel⟩
theorem t429 : Pass go 10 14 22 := ⟨(0x1555697400d6975271d5400c0c75241d241c9071c2c0c7031c0c742e30b8c00000,weightsFor 10 14 22 0x1555697400d6975271d5400c0c75241d241c9071c2c0c7031c0c742e30b8c00000 0x8ee5472421e920bcd84288323c0b96038401840263a088c068d832301e1c0ca2), by decide +kernel⟩
theorem t409 : Pass go 10 10 12 := ⟨(0x5490355a1c9034903240c903240d514ac903240c903240c903240c71b240c4cb132d50bed0a2c28b0a2c28b0a2d5000,weightsFor 10 10 12 0x5490355a1c9034903240c903240d514ac903240c903240c903240c71b240c4cb132d50bed0a2c28b0a2c28b0a2d5000 0x10b43850481b180a0c02048180c131205850383812180c16068403c28241c0f0e0202), by decide +kernel⟩
theorem t413 : Pass go 10 10 24 := ⟨(0x56835a0d56875a1d6875a1d271c9c7271d683031c0c7031d241c907241c907241c70b031c0c7031d000000,weightsFor 10 10 24 0x56835a0d56875a1d6875a1d271c9c7271d683031c0c7031d241c907241c907241c70b031c0c7031d000000 0x44a18189a06cb05864282c0d94), by decide +kernel⟩
theorem t378 : Pass go 4 14 24 := ⟨(0x5018c063018c24b092c063018d5018d092d5241c063018c907241c063241c907192c24f000000,weightsFor 4 14 24 0x5018c063018c24b092c063018d5018d092d5241c063018c907241c063241c907192c24f000000 0x218110915034781332049801d182660052c0e1b), by decide +kernel⟩
theorem t181 : Pass go 3 3 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400,weightsFor 3 3 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400 0x8002005080587030381a1400040002040480014180400020403816081704000200010000801040002), by decide +kernel⟩
theorem t203 : Pass go 3 6 10 := ⟨(0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db5425340db5400,weightsFor 3 6 10 0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db5425340db5400 0x4100602840202012200b04078502c2016101306000200020000c0004000300010000800040002), by decide +kernel⟩
theorem t100 : Pass go 1 4 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903554247091c247091c24755400,weightsFor 1 4 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903554247091c247091c24755400 0x2000402c3818100c0e06040001000080c0e0002034300008000800020001000080004008200010000800040003), by decide +kernel⟩
theorem t191 : Pass go 3 4 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80,weightsFor 3 4 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80 0x2000b02860122c0018060e03410002401160005000100008000c0002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t183 : Pass go 3 3 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000,weightsFor 3 3 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000 0x4091a020c010581608071a078704028000807180082), by decide +kernel⟩
theorem t68 : Pass go 1 2 6 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c90355554247555540,weightsFor 1 2 6 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c90355554247555540 0x2000000010000800040002000100008000400020001000080004000200010000800040000000000008000000020001000000004000200000000000000000), by decide +kernel⟩
theorem t113 : Pass go 1 8 10 := ⟨(0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c35549c34253094c25340c35400,weightsFor 1 8 10 0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c35549c34253094c25340c35400 0x1000181a080d040002000100008010400020001000080004000200410000800040000), by decide +kernel⟩
theorem t114 : Pass go 1 8 11 := ⟨(0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aaa4e1a12984a6129a061a800,weightsFor 1 8 11 0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aaa4e1a12984a6129a061a800 0x8000c0d040002028100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t141 : Pass go 1 11 14 := ⟨(0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c355094c253094c253094c2534000,weightsFor 1 11 14 0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c355094c253094c253094c2534000 0x8000805080084010400e08000e038500018000c00040002), by decide +kernel⟩
theorem t32 : Pass go 0 4 7 := ⟨(0x81969206a9206819606581960658196065819606592064819206481920648192060658196065aaa4e5854e848e123a065aac0980ce06780,weightsFor 0 4 7 0x81969206a9206819606581960658196065819606592064819206481920648192060658196065aaa4e5854e848e123a065aac0980ce06780 0x100000000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t176 : Pass go 3 3 3 := ⟨(0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a085a8,weightsFor 3 3 3 0xa03180c6031848612180c603192064819206031a121a920648180c6031920648180c64819206481848612180c6031848612180c61218486121a80c6031a80c6a085a8 0x20001000100008000600010001000000002000000008000000000000), by decide +kernel⟩
theorem t184 : Pass go 3 3 35 := ⟨(0xa03180c6031848612180c6031aa031a121a800000000,weightsFor 3 3 35 0xa03180c6031848612180c6031aa031a121a800000000 0x10002000080912000600010000800040002), by decide +kernel⟩
theorem t74 : Pass go 1 2 35 := ⟨(0xa03d80f603d848612180f603daa03da121a800000000,weightsFor 1 2 35 0xa03d80f603d848612180f603daa03da121a800000000 0x10000000080004000200010000800040002), by decide +kernel⟩
theorem t174 : Pass go 1 47 51 := ⟨(0x8000000000000,weightsFor 1 47 51 0x8000000000000 0x20603), by decide +kernel⟩
theorem t40 : Pass go 0 4 51 := ⟨(0x8000000000000,weightsFor 0 4 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t426 : Pass go 10 12 51 := ⟨(0x8000000000000,weightsFor 10 12 51 0x8000000000000 0x30890), by decide +kernel⟩
theorem t420 : Pass go 10 12 24 := ⟨(0x501ec07b01ed5a5c07b01ed4e2b01ed514ad241c07b01ec907241c07b241c4cb132d000000,weightsFor 10 12 24 0x501ec07b01ed5a5c07b01ed4e2b01ed514ad241c07b01ec907241c07b241c4cb132d000000 0x46f1e589d078c86c4c0d14111a0404826300f200a17), by decide +kernel⟩
theorem t230 : Pass go 3 7 20 := ⟨(0x55555555554907241c9074907241d50add00000,weightsFor 3 7 20 0x55555555554907241c9074907241d50add00000 0x41814058602460142808100b0b0302812240c0c058702c2800080104060a028181c100004050d02c400014130e00040202018080f040002), by decide +kernel⟩
theorem t323 : Pass go 4 4 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542a74247091c247091c24754067400,weightsFor 4 4 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542a74247091c247091c24754067400 0x81c10132009850245026180006060502c901a140c16000202830160c1106088402838160811040002), by decide +kernel⟩
theorem t226 : Pass go 3 7 13 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa159a12984a6a000,weightsFor 3 7 13 0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa159a12984a6a000 0x1040400a10081204900283018080a10048803010180c0004050c034101a24000c06020001000080c040002), by decide +kernel⟩
theorem t340 : Pass go 4 7 24 := ⟨(0x55555277c9df277d037c0df037d241c907241c907241c907037c0df037d000000,weightsFor 4 7 24 0x55555277c9df277d037c0df037d241c907241c907241c907037c0df037d000000 0x2090d054d0285c0428028c060c81220052e038f034900e440a2a028d), by decide +kernel⟩
theorem t308 : Pass go 3 36 42 := ⟨(0x15259d5213259c96740000000000,weightsFor 3 36 42 0x15259d5213259c96740000000000 0x41c160c1305060303817180a10), by decide +kernel⟩
theorem t282 : Pass go 3 13 46 := ⟨(0x15019c067400000000000,weightsFor 3 13 46 0x15019c067400000000000 0x10b89020342a1c0912), by decide +kernel⟩
theorem t387 : Pass go 4 35 41 := ⟨(0x2315854615180ce848e80cea0000000000,weightsFor 4 35 41 0x2315854615180ce848e80cea0000000000 0x20b13054702c20151e0908), by decide +kernel⟩
theorem t363 : Pass go 4 10 49 := ⟨(0x2a000000000000,weightsFor 4 10 49 0x2a000000000000 0x862482142058e), by decide +kernel⟩
theorem t425 : Pass go 10 12 50 := ⟨(0x14000000000000,weightsFor 10 12 50 0x14000000000000 0x610402a23), by decide +kernel⟩
theorem t83 : Pass go 1 3 8 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d555091c247091d55500,weightsFor 1 3 8 0x54903549034903240c903240d54903240c903240c903240c903240c903240d555091c247091d55500 0x20000000100008000400020001000080004000300018000800040002000100008000400000001800080004000200010000800000000), by decide +kernel⟩
theorem t43 : Pass go 0 10 14 := ⟨(0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031b4c0c3030c0c3542b34253094c253094c2534000,weightsFor 0 10 14 0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031b4c0c3030c0c3542b34253094c253094c2534000 0x200020141010080304040201810000809040002), by decide +kernel⟩
theorem t61 : Pass go 1 1 12 := ⟨(0x5490355a1c9034903240c903240d4487121c903240c903240c903240c903121c487121d5091c247091c247091c247091d5000,weightsFor 1 1 12 0x5490355a1c9034903240c903240d4487121c903240c903240c903240c903121c487121d5091c247091c247091c247091d5000 0x4000a0682004100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t170 : Pass go 1 14 49 := ⟨(0x2a000000000000,weightsFor 1 14 49 0x2a000000000000 0x81c380d26058d), by decide +kernel⟩
theorem t13 : Pass go 0 1 11 := ⟨(0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa848e123848e123848e123a061a800,weightsFor 0 1 11 0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa848e123848e123848e123a061a800 0x20000000100008000400000000000080004000000000000400000000), by decide +kernel⟩
theorem t168 : Pass go 1 14 46 := ⟨(0x1030d68b240d5a3c00000000000,weightsFor 1 14 46 0x1030d68b240d5a3c00000000000 0x40a100891), by decide +kernel⟩
theorem t4 : Pass go 0 0 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c6c7240c9031b1c0c3030c0c3532742a74247091c247091c24740c34067400,weightsFor 0 0 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c6c7240c9031b1c0c3030c0c3532742a74247091c247091c24740c34067400 0x10000000000000000000000000000000000), by decide +kernel⟩
theorem t124 : Pass go 1 8 45 := ⟨(0x2061a481aa00000000000,weightsFor 1 8 45 0x2061a481aa00000000000 0x2000000010000800040002), by decide +kernel⟩
theorem t30 : Pass go 0 3 51 := ⟨(0x8000000000000,weightsFor 0 3 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t415 : Pass go 10 10 51 := ⟨(0x8000000000000,weightsFor 10 10 51 0x8000000000000 0x30791), by decide +kernel⟩
theorem t460 : Pass go 14 14 24 := ⟨(0x5018c063018d5b6c063018d271c9c7018d031c0c7031d241c063018c907241c063031c0c7031d000000,weightsFor 14 14 24 0x5018c063018d5b6c063018d271c9c7018d031c0c7031d241c063018c907241c063031c0c7031d000000 0xc764e3a511ca4305206c82384a7e1b), by decide +kernel⟩
theorem t249 : Pass go 3 9 20 := ⟨(0x635f5560ae3bf5635f558dad8d7c9674907241c9074907241d8d7d019d00000,weightsFor 3 9 20 0x635f5560ae3bf5635f558dad8d7c9674907241c9074907241d8d7d019d00000 0x4130808060383018180b0a098402c28000c1706040705c282e14100c0c05038282018180a0002), by decide +kernel⟩
theorem t257 : Pass go 3 10 14 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542b34253094c253094c2534000,weightsFor 3 10 14 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542b34253094c253094c2534000 0x108060222c1618088f04458082c0d0e0a0d050382a1c090e038f044500a2805120184), by decide +kernel⟩
theorem t290 : Pass go 3 14 38 := ⟨(0x1555259c0674907241c0674000000000,weightsFor 3 14 38 0x1555259c0674907241c0674000000000 0x20789080e04c641230039a09c98244817320294), by decide +kernel⟩
theorem t227 : Pass go 3 7 14 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9035550acd094c2534000,weightsFor 3 7 14 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9035550acd094c2534000 0x8162c0728019401c880e38050a040a0145814100e0e000701c8814380e16000403860000800080304), by decide +kernel⟩
theorem t210 : Pass go 3 6 20 := ⟨(0x49db49db549db49db276c9db276c9db276c9db276d54907241c90740df037d5500000,weightsFor 3 6 20 0x49db49db549db49db276c9db276c9db276c9db276d54907241c90740df037d5500000 0x1000100c14070e030603c102e140c1206820001024180008048300010000800040002), by decide +kernel⟩
theorem t190 : Pass go 3 4 6 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903555542475555040c0,weightsFor 3 4 6 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903555542475555040c0 0x10001010100d08080c034280008000e00040001000080004000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t315 : Pass go 3 38 48 := ⟨(0x525bc96f000000000000,weightsFor 3 38 48 0x525bc96f000000000000 0x44f281118), by decide +kernel⟩
theorem t197 : Pass go 3 4 36 := ⟨(0x5258c963258d481c963258d490755000000000,weightsFor 3 4 36 0x5258c963258d481c963258d490755000000000 0x20007038500a2c071606870402812280b0e0003), by decide +kernel⟩
theorem t297 : Pass go 3 35 38 := ⟨(0x142435090c243090c067540674000000000,weightsFor 3 35 38 0x142435090c243090c067540674000000000 0x10387008280d20029201c700c100808030d), by decide +kernel⟩
theorem t69 : Pass go 1 2 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaa857e848e123aaa80fe80,weightsFor 1 2 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaa857e848e123aaa80fe80 0x20000000100008000400020001000080004000200010000800040002000100008000400000001000080004000200010000800000002), by decide +kernel⟩
theorem t56 : Pass go 1 1 3 := ⟨(0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa063a8,weightsFor 1 1 3 0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa063a8 0x2000003810000800040002000100008000400020001000000000000000000000000000000), by decide +kernel⟩
theorem t389 : Pass go 4 35 51 := ⟨(0x8000000000000,weightsFor 4 35 51 0x8000000000000 0x21a84), by decide +kernel⟩
theorem t344 : Pass go 4 7 47 := ⟨(0x81b6a800000000000,weightsFor 4 7 47 0x81b6a800000000000 0x1028a01e800434028c), by decide +kernel⟩
theorem t41 : Pass go 0 10 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031b4c0c3030c0c3568342b34253094c253094c25340c34073400,weightsFor 0 10 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031b4c0c3030c0c3568342b34253094c253094c25340c34073400 0x1000000c080804000200010000800040000), by decide +kernel⟩
theorem t112 : Pass go 1 8 9 := ⟨(0x2061ad16481ab45ad16481ad16061818606181860618186061818648192064819206481920648181860618186ad16a938684a612984a68186aad1e00,weightsFor 1 8 9 0x2061ad16481ab45ad16481ad16061818606181860618186061818648192064819206481920648181860618186ad16a938684a612984a68186aad1e00 0x80000000400020001000080004000000010000000000000), by decide +kernel⟩
theorem t26 : Pass go 0 3 35 := ⟨(0xa03180c6031848612180c6031aa031a121a800000000,weightsFor 0 3 35 0xa03180c6031848612180c6031aa031a121a800000000 0x10000000040004000200000000800040000), by decide +kernel⟩
theorem t110 : Pass go 1 4 51 := ⟨(0x8000000000000,weightsFor 1 4 51 0x8000000000000 0x20603), by decide +kernel⟩
theorem t175 : Pass go 1 51 51 := ⟨(0x8000000000000,weightsFor 1 51 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t407 : Pass go 4 51 51 := ⟨(0x8000000000000,weightsFor 4 51 51 0x8000000000000 0x30607), by decide +kernel⟩
theorem t427 : Pass go 10 14 14 := ⟨(0x1030d240d5693240d693030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3542eb428b0a2c28b0a2c28b4000,weightsFor 10 14 14 0x1030d240d5693240d693030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3542eb428b0a2c28b0a2c28b4000 0x22f12188e85e80593c101a088b832581020028f), by decide +kernel⟩
theorem t381 : Pass go 4 14 37 := ⟨(0x2aab536aa48380cea000000000,weightsFor 4 14 37 0x2aab536aa48380cea000000000 0x10dcc04e8013320c9d034c83e541416040906cf82c500d3a070e), by decide +kernel⟩
theorem t351 : Pass go 4 10 20 := ⟨(0x5092d424b092c24b092d55092d54bb34907241c9074907192c24f093c24f093c24f00000,weightsFor 4 10 20 0x5092d424b092c24b092d55092d54bb34907241c9074907192c24f093c24f093c24f00000 0x8182413160a0a058603a5808160589018584e640824048c040680e200c100590), by decide +kernel⟩
theorem t254 : Pass go 3 10 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542b34253094c253094c25354073400,weightsFor 3 10 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542b34253094c253094c25354073400 0x80e141308050801038141009040302040300e1008080682018380a0c0b10038402010160808040003), by decide +kernel⟩
theorem t348 : Pass go 4 10 12 := ⟨(0x501ac06b01ad406b01ac903240c90301ad54903240c06b01ac903240c06b240c903192d406b01ad094c06b094c253094d406f000,weightsFor 4 10 12 0x501ac06b01ad406b01ac903240c90301ad54903240c06b01ac903240c06b240c903192d406b01ad094c06b094c253094d406f000 0x206850506024140c0606900182012180b040705014481010050a0582), by decide +kernel⟩
theorem t368 : Pass go 4 13 23 := ⟨(0xa03180c6031849612580c6031ac5ae031a125b10ba80c6031920e48380c6483920e32b849e127800000,weightsFor 4 13 23 0xa03180c6031849612580c6031ac5ae031a125b10ba80c6031920e48380c6483920e32b849e127800000 0x106070223c11260909034b01a1814200508), by decide +kernel⟩
theorem t228 : Pass go 3 7 17 := ⟨(0x28496a12584961258496aa8496aaa920e483a5d98cae127849e127849e127849e127849e0000,weightsFor 3 7 17 0x28496a12584961258496aa8496aaa920e483a5d98cae127849e127849e127849e127849e0000 0x20004034401c200008040704c28000800040004000100008081a0a06000300018000c0007), by decide +kernel⟩
theorem t178 : Pass go 3 3 6 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c90355554247555540,weightsFor 3 3 6 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c90355554247555540 0x2000101c101408000c0786000100010000400030001800080004000200018000800040000000180008000600020001000080004000200000000c00040000), by decide +kernel⟩
theorem t167 : Pass go 1 14 24 := ⟨(0x5092d424b092c24b092d271c9c7271d031c0c7031d241c907241c907241c907031c0c7031c24f000000,weightsFor 1 14 24 0x5092d424b092c24b092d271c9c7271d031c0c7031d241c907241c907241c907031c0c7031c24f000000 0x818200b24070f010781e44041a0a90), by decide +kernel⟩
theorem t268 : Pass go 3 10 46 := ⟨(0x15240d400000000000,weightsFor 3 10 46 0x15240d400000000000 0x20988038982448111a020a), by decide +kernel⟩
theorem t267 : Pass go 3 10 45 := ⟨(0x2a481aa00000000000,weightsFor 3 10 45 0x2a481aa00000000000 0x40c1e028b02c4022300c160002), by decide +kernel⟩
theorem t444 : Pass go 10 22 41 := ⟨(0x2f4b857615d857eb49857e7d3857e7719dc60000000000,weightsFor 10 22 41 0x2f4b857615d857eb49857e7d3857e7719dc60000000000 0x21e87), by decide +kernel⟩
theorem t295 : Pass go 3 35 35 := ⟨(0xa03180c6031848612180c6031aa031a121a800000000,weightsFor 3 35 35 0xa03180c6031848612180c6031aa031a121a800000000 0x10001800080a08068200010120c00040003), by decide +kernel⟩
theorem t252 : Pass go 3 9 38 := ⟨(0x18d7e35f635b8d7d82b259c0674907241c0674000000000,weightsFor 3 9 38 0x18d7e35f635b8d7d82b259c0674907241c0674000000000 0x1024581824061a038b), by decide +kernel⟩
theorem t373 : Pass go 4 13 45 := ⟨(0x31bf80c603380cf1bfb08e00000000000,weightsFor 4 13 45 0x31bf80c603380cf1bfb08e00000000000 0x21190), by decide +kernel⟩
theorem t1 : Pass go 0 0 1 := ⟨(0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa,weightsFor 0 0 1 0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa 0x80000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t22 : Pass go 0 3 9 := ⟨(0x31a580c603180c71a5b01e03180c6481920648180c6c696c69e481920603180c6481920603192064819206c69603180c6c52e031848e123848ea03180ceb01e00,weightsFor 0 3 9 0x31a580c603180c71a5b01e03180c6481920648180c6c696c69e481920603180c6481920603192064819206c69603180c6c52e031848e123848ea03180ceb01e00 0x10000000080004000200000000000000000), by decide +kernel⟩
theorem t128 : Pass go 1 8 51 := ⟨(0x8000000000000,weightsFor 1 8 51 0x8000000000000 0x20587), by decide +kernel⟩
theorem t17 : Pass go 0 1 51 := ⟨(0x8000000000000,weightsFor 0 1 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t406 : Pass go 4 50 51 := ⟨(0x8000000000000,weightsFor 4 50 51 0x8000000000000 0x3058b), by decide +kernel⟩
theorem t442 : Pass go 10 22 34 := ⟨(0x142bb0aec2bb5a4c2bb3fac2bb5275c2bb5c6b3fac0d3400000000,weightsFor 10 22 34 0x142bb0aec2bb5a4c2bb3fac2bb5275c2bb5c6b3fac0d3400000000 0x4b6183996058a8243053400b16), by decide +kernel⟩
theorem t382 : Pass go 4 14 38 := ⟨(0x1555259c0674907241c0674000000000,weightsFor 4 14 38 0x1555259c0674907241c0674000000000 0x2189a0f52056901a3c03910c100365c173c041c), by decide +kernel⟩
theorem t369 : Pass go 4 13 24 := ⟨(0x5018c063018d4063018d62d3018d5884d241c063018c907241c063241c907194d000000,weightsFor 4 13 24 0x5018c063018d4063018d62d3018d5884d241c063018c907241c063241c907194d000000 0x85e8022400b9c030b04264131a051a024781e341c460398), by decide +kernel⟩
theorem t246 : Pass go 3 9 10 := ⟨(0x15240d582f240d240c903240c9035636b240c903240c903240c903240c903240c903542b362d3094c253094c25354073400,weightsFor 3 9 10 0x15240d582f240d240c903240c9035636b240c903240c903240c903240c903240c903542b362d3094c253094c25354073400 0x2098502c18181c0d0e06820001010140f0409020403800081704078202010000800040002), by decide +kernel⟩
theorem t399 : Pass go 4 38 38 := ⟨(0x142435090c243090c0734913244c0734000000000,weightsFor 4 38 38 0x142435090c243090c0734913244c0734000000000 0x4182611980c0e010482d3e020f), by decide +kernel⟩
theorem t286 : Pass go 3 14 24 := ⟨(0x5018c063018c24b092c063018d5018d092d5241c063018c907241c063241c907241c24f000000,weightsFor 3 14 24 0x5018c063018c24b092c063018d5018d092d5241c063018c907241c063241c907241c24f000000 0x20614064e028700e1a0212018d02e38092a0822), by decide +kernel⟩
theorem t459 : Pass go 14 14 14 := ⟨(0x1030c063018c06356cb018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c3428b018c0630a2c28b018c28b0a2c28b4000,weightsFor 14 14 14 0x1030c063018c06356cb018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c3428b018c0630a2c28b018c28b0a2c28b4000 0x104040849022300214), by decide +kernel⟩
theorem t87 : Pass go 1 3 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d5091c247091c247091c247091d5000,weightsFor 1 3 12 0x54903549034903240c903240d54903240c903240c903240c903240c903240d5091c247091c247091c247091d5000 0x20004034101a0c0d0806840001000080f0400020001000080004000200010000800040002), by decide +kernel⟩
theorem t98 : Pass go 1 4 8 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d555091c247091d55500,weightsFor 1 4 8 0x54903549034903240c903240d54903240c903240c903240c903240c903240d555091c247091d55500 0x20003034101a08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800000002), by decide +kernel⟩
theorem t229 : Pass go 3 7 19 := ⟨(0xbdf6bdf6f7daf7dbdf69e7e79f9e8e79fabdf6f7faf7da920e483920e920ee6baa15b9e7e7a380000,weightsFor 3 7 19 0xbdf6bdf6f7daf7dbdf69e7e79f9e8e79fabdf6f7faf7da920e483920e920ee6baa15b9e7e7a380000 0x20007030381a1c000606840001000200004000500010140800040002), by decide +kernel⟩
theorem t21 : Pass go 0 3 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80,weightsFor 0 3 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80 0x20000000100008000400020001000080004000200010000000040002000100008000400000000000080000000000000000000000000), by decide +kernel⟩
theorem t360 : Pass go 4 10 45 := ⟨(0x2a481ab08e00000000000,weightsFor 4 10 45 0x2a481ab08e00000000000 0x2060d010600c441524030c), by decide +kernel⟩
theorem t58 : Pass go 1 1 8 := ⟨(0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d091c247091d030d5500,weightsFor 1 1 8 0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d091c247091d030d5500 0x40000000200010000800000000000100008000400020001000000004000200010000000000000), by decide +kernel⟩
theorem t207 : Pass go 3 6 16 := ⟨(0x40db092d424b092c24b092c0db036c0db036c0db036c0db036d55241d036c0db036c24f093c24f093c24f093c24f093c24f0000,weightsFor 3 6 16 0x40db092d424b092c24b092c0db036c0db036c0db036c0db036d55241d036c0db036c24f093c24f093c24f093c24f093c24f0000 0x2000101c2018100008000600010001000040003), by decide +kernel⟩
theorem t35 : Pass go 0 4 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c6134247018c063091c247018c247091c2474000,weightsFor 0 4 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c6134247018c063091c247018c247091c2474000 0x4000004020001000080004000200010000800040002), by decide +kernel⟩
theorem t62 : Pass go 1 1 14 := ⟨(0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34247091c247091c247091c247091c2474000,weightsFor 1 1 14 0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34247091c247091c247091c247091c2474000 0x400040382000100e1c000e0002), by decide +kernel⟩
theorem t173 : Pass go 1 47 48 := ⟨(0x40c3490f000000000000,weightsFor 1 47 48 0x40c3490f000000000000 0x405060683), by decide +kernel⟩
theorem t171 : Pass go 1 14 51 := ⟨(0x8000000000000,weightsFor 1 14 51 0x8000000000000 0x20504), by decide +kernel⟩
theorem t469 : Pass go 14 51 51 := ⟨(0x8000000000000,weightsFor 14 51 51 0x8000000000000 0x32585), by decide +kernel⟩
theorem t405 : Pass go 4 50 50 := ⟨(0x14000000000000,weightsFor 4 50 50 0x14000000000000 0x60a39049d), by decide +kernel⟩
theorem t424 : Pass go 10 12 46 := ⟨(0x1501fc07f400000000000,weightsFor 10 12 46 0x1501fc07f400000000000 0x12a4999c84222e0b1a), by decide +kernel⟩
theorem t263 : Pass go 3 10 36 := ⟨(0x55555490755000000000,weightsFor 3 10 36 0x55555490755000000000 0x8241411100d87028403024160e0683048282a14120c0b8603c282a24140c0384), by decide +kernel⟩
theorem t264 : Pass go 3 10 37 := ⟨(0x2aaaaa483920ea000000000,weightsFor 3 10 37 0x2aaaaa483920ea000000000 0x20787050401830140e0c0b04060181c13140489074402618181a0485), by decide +kernel⟩
theorem t355 : Pass go 4 10 35 := ⟨(0xaab133aac40e441aa321800000000,weightsFor 4 10 35 0xaab133aac40e441aa321800000000 0x2060e0448022440f22030d03468262c100e098e048700c3409120708), by decide +kernel⟩
theorem t313 : Pass go 3 38 42 := ⟨(0x15242d4247091c073243c0000000000,weightsFor 3 38 42 0x15242d4247091c073243c0000000000 0x2240c03c786260163c040c), by decide +kernel⟩
theorem t273 : Pass go 3 13 13 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c612984a603184a612984a6a000,weightsFor 3 13 13 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c612984a603184a612984a6a000 0x1038100608120a058204830120815040003030600c0c04040002), by decide +kernel⟩
theorem t272 : Pass go 3 10 51 := ⟨(0x8000000000000,weightsFor 3 10 51 0x8000000000000 0x24089), by decide +kernel⟩
theorem t364 : Pass go 4 10 50 := ⟨(0x14000000000000,weightsFor 4 10 50 0x14000000000000 0x44d28119a), by decide +kernel⟩
theorem t341 : Pass go 4 7 43 := ⟨(0x81b6aaa80000000000,weightsFor 4 7 43 0x81b6aaa80000000000 0x1048501e400428030f014e0101c0b14040a), by decide +kernel⟩
theorem t307 : Pass go 3 36 41 := ⟨(0x2a95e4b3a956969e4b3a5a7969e0000000000,weightsFor 3 36 41 0x2a95e4b3a956969e4b3a5a7969e0000000000 0x1030302e2012140a85), by decide +kernel⟩
theorem t116 : Pass go 1 8 14 := ⟨(0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c35549c34253094c2534000,weightsFor 1 8 14 0x1030d240d5240d030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c35549c34253094c2534000 0x2000501828001c090400020341010140004000200010000800040002), by decide +kernel⟩
theorem t105 : Pass go 1 4 35 := ⟨(0xa121a84861218486121aaa121a800000000,weightsFor 1 4 35 0xa121a84861218486121aaa121a800000000 0x8001000040002000381a24120c000200010000800040002), by decide +kernel⟩
theorem t335 : Pass go 4 7 17 := ⟨(0x206d8496a1258496125849606d81b606d81b606d81b606d81b6aa920e48381b606d81b6127849e127849e127849e127849e0000,weightsFor 4 7 17 0x206d8496a1258496125849606d81b606d81b606d81b606d81b6aa920e48381b606d81b6127849e127849e127849e127849e0000 0x10004812340016028e03870022000120085), by decide +kernel⟩
theorem t46 : Pass go 0 10 24 := ⟨(0x56835a0d56875a1d6875a1d271c9c71ccd683031c0c7031d241c9071b4c907241c6d3031c0c7031d000000,weightsFor 0 10 24 0x56835a0d56875a1d6875a1d271c9c71ccd683031c0c7031d241c9071b4c907241c6d3031c0c7031d000000 0x40004028202c10080807040002), by decide +kernel⟩
theorem t169 : Pass go 1 14 47 := ⟨(0x8186a800000000000,weightsFor 1 14 47 0x8186a800000000000 0x1014500e480a2a020e), by decide +kernel⟩
theorem t346 : Pass go 4 7 51 := ⟨(0x8000000000000,weightsFor 4 7 51 0x8000000000000 0x20e8a), by decide +kernel⟩
theorem t38 : Pass go 0 4 38 := ⟨(0x142435090c243090c0674907241c0674000000000,weightsFor 0 4 38 0x142435090c243090c0674907241c0674000000000 0x40002028200010000800040002), by decide +kernel⟩
theorem t51 : Pass go 0 14 46 := ⟨(0x1030d68b019c0675a3c00000000000,weightsFor 0 14 46 0x1030d68b019c0675a3c00000000000 0x20482), by decide +kernel⟩
theorem t468 : Pass go 14 46 51 := ⟨(0x8000000000000,weightsFor 14 46 51 0x8000000000000 0x32527), by decide +kernel⟩
theorem t404 : Pass go 4 38 51 := ⟨(0x8000000000000,weightsFor 4 38 51 0x8000000000000 0x30411), by decide +kernel⟩
theorem t418 : Pass go 10 12 20 := ⟨(0x5555a5d54dc3370d514ad497f4907241c71344cb132d501fc28300000,weightsFor 10 12 20 0x5555a5d54dc3370d514ad497f4907241c71344cb132d501fc28300000 0x1108382e240e16048804c6022280d0a070704c881a241a28080b038402a28110e080603880202810100705), by decide +kernel⟩
theorem t419 : Pass go 10 12 23 := ⟨(0xa03d80f603dab4b80f603da9c5603dac77a295a80f603d920e48380f64838996265a1d1800000,weightsFor 10 12 23 0xa03d80f603dab4b80f603da9c5603dac77a295a80f603d920e48380f64838996265a1d1800000 0x4682c0e1606ce82e3010100d8d044301e400b0c0814), by decide +kernel⟩
theorem t410 : Pass go 10 10 14 := ⟨(0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3542eb428b0a2c28b0a2c28b4000,weightsFor 10 10 14 0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c9031c2c0c3030c0c3542eb428b0a2c28b0a2c28b4000 0x215910bc98304c23180b8d034482434130c070a), by decide +kernel⟩
theorem t236 : Pass go 3 7 36 := ⟨(0x55555490755000000000,weightsFor 3 7 36 0x55555490755000000000 0x82e20061c030c0284016300a100982034302624091005070505812100a040002), by decide +kernel⟩
theorem t205 : Pass go 3 6 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d5555094d5000,weightsFor 3 6 12 0x54903549034903240c903240d54903240c903240c903240c903240c903240d5555094d5000 0x8000807080402034480a1400040806024201a081004000201c2000080e04000200010000c0004000200018000800040002), by decide +kernel⟩
theorem t359 : Pass go 4 10 43 := ⟨(0xaaac2fa80000000000,weightsFor 4 10 43 0xaaac2fa80000000000 0x105468223413100f110345808200d120403), by decide +kernel⟩
theorem t122 : Pass go 1 8 24 := ⟨(0x55555271c9c7271d031c0c7031d241c907241c907241c907031c0c7031d000000,weightsFor 1 8 24 0x55555271c9c7271d031c0c7031d241c907241c907241c907031c0c7031d000000 0x200050203814140a0e05850282800081004000202038101c0c0a0002), by decide +kernel⟩
theorem t345 : Pass go 4 7 49 := ⟨(0x2a000000000000,weightsFor 4 7 49 0x2a000000000000 0x8625c27340996), by decide +kernel⟩
theorem t208 : Pass go 3 6 17 := ⟨(0x206daaaa06d81b606d81b606d81b606d81b6aa920e48381b606d81b6aaa15ba0000,weightsFor 3 6 17 0x206daaaa06d81b606d81b606d81b606d81b6aa920e48381b606d81b6aaa15ba0000 0x100028101c0c0e0004034380008000a0005018380014000400030001000080004000200010000800040002), by decide +kernel⟩
theorem t130 : Pass go 1 10 11 := ⟨(0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aaa12984a612984a6129a061a800,weightsFor 1 10 11 0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aaa12984a612984a6129a061a800 0x4000a0585004380e0c0004068202c2800080004000200010000800040002), by decide +kernel⟩
theorem t81 : Pass go 1 3 6 := ⟨(0x1032d240d5240d032c0cb032c0cb032c0cb032c0cb240c903240c903240c903240c0cb032c0cb5549cb5424740cb5540cf033c0,weightsFor 1 3 6 0x1032d240d5240d032c0cb032c0cb032c0cb032c0cb240c903240c903240c903240c0cb032c0cb5549cb5424740cb5540cf033c0 0x10000000080004070200010000c000400020001800080004000000010000c0004000200010000800000003), by decide +kernel⟩
theorem t251 : Pass go 3 9 36 := ⟨(0x635f258c963258e35f60ac963258d8d7c90758d7d000000000,weightsFor 3 9 36 0x635f258c963258e35f60ac963258d8d7c90758d7d000000000 0x20002018302c2408080602), by decide +kernel⟩
theorem t271 : Pass go 3 10 50 := ⟨(0x14000000000000,weightsFor 3 10 50 0x14000000000000 0x4241a060e), by decide +kernel⟩
theorem t329 : Pass go 4 4 50 := ⟨(0x14000000000000,weightsFor 4 4 50 0x14000000000000 0x40f1c0c14), by decide +kernel⟩
theorem t314 : Pass go 3 38 47 := ⟨(0xa03780de037800000000000,weightsFor 3 38 47 0xa03780de037800000000000 0x40e1e0895), by decide +kernel⟩
theorem t73 : Pass go 1 2 14 := ⟨(0x1407b01ec07b501ec07b240c903240c07b55240c90301ec07b240c90301ec903240c903424701ec07b091c24701ec247091c2474000,weightsFor 1 2 14 0x1407b01ec07b501ec07b240c903240c07b55240c90301ec07b240c90301ec903240c903424701ec07b091c24701ec247091c2474000 0x4000400020041000080004000200010000800040002), by decide +kernel⟩
theorem t93 : Pass go 1 3 47 := ⟨(0xa121a800000000000,weightsFor 1 3 47 0xa121a800000000000 0x1000380a2405160007), by decide +kernel⟩
theorem t5 : Pass go 0 0 14 := ⟨(0x1030c063018c0635687018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c34247018c063091c247018c247091c2474000,weightsFor 0 0 14 0x1030c063018c0635687018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c34247018c063091c247018c247091c2474000 0x100000000800040000), by decide +kernel⟩
theorem t467 : Pass go 14 24 51 := ⟨(0x8000000000000,weightsFor 14 24 51 0x8000000000000 0x32497), by decide +kernel⟩
theorem t386 : Pass go 4 14 51 := ⟨(0x8000000000000,weightsFor 4 14 51 0x8000000000000 0x3028b), by decide +kernel⟩
theorem t445 : Pass go 10 22 42 := ⟨(0x153fac2bf5a4c2bf3fac2bf40000000000,weightsFor 10 22 42 0x153fac2bf5a4c2bf3fac2bf40000000000 0x13d078ac6c3e221015), by decide +kernel⟩
theorem t276 : Pass go 3 13 24 := ⟨(0x5018c063018d4063018d5018d55241c063018c907241c063241c907241d000000,weightsFor 3 13 24 0x5018c063018d4063018d5018d55241c063018c907241c063241c907241d000000 0x2131109c88225005100e94058402a200d2e0a0b05c3818141e260192), by decide +kernel⟩
theorem t357 : Pass go 4 10 37 := ⟨(0x2aab53eaa483920ea000000000,weightsFor 4 10 37 0x2aab53eaa483920ea000000000 0x1054302c3c0c0e0d8d030481e240f1005850b8a02228101e0405), by decide +kernel⟩
theorem t131 : Pass go 1 10 12 := ⟨(0x5490355a1c9034903240c903240d54903240c903240c903240c903240c493124d55094c253094c253094d5000,weightsFor 1 10 12 0x5490355a1c9034903240c903240d54903240c903240c903240c903240c493124d55094c253094c253094d5000 0x41108048801c28141c0708048201c301a08120a000202828180809040002034100e0812040002), by decide +kernel⟩
theorem t377 : Pass go 4 14 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c64b4253018c063094c253018c253094c2534000,weightsFor 4 14 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c64b4253018c063094c253018c253094c2534000 0x4120e1896080e80e48072e0615018680a38063a020f), by decide +kernel⟩
theorem t324 : Pass go 4 4 13 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064818cb6a03180c6123848e031848e123848ea000,weightsFor 4 4 13 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064818cb6a03180c6123848e031848e123848ea000 0x102060162c111c060802870162c0b100007028780c1c0b0e0282), by decide +kernel⟩
theorem t361 : Pass go 4 10 46 := ⟨(0x15240d400000000000,weightsFor 4 10 46 0x15240d400000000000 0x2190a064a01844132c050d), by decide +kernel⟩
theorem t195 : Pass go 3 4 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000,weightsFor 3 4 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000 0x4071a08110347812280820048902c50002c0626038a), by decide +kernel⟩
theorem t414 : Pass go 10 10 47 := ⟨(0x8186a800000000000,weightsFor 10 10 47 0x8186a800000000000 0x1838a07c5a0d420f19), by decide +kernel⟩
theorem t365 : Pass go 4 10 51 := ⟨(0x8000000000000,weightsFor 4 10 51 0x8000000000000 0x22892), by decide +kernel⟩
theorem t436 : Pass go 10 20 27 := ⟨(0x819612d921684b612d84b612d81960658196065819e067819e067921e487921e487922e48b8e160678000000,weightsFor 10 20 27 0x819612d921684b612d84b612d81960658196065819e067819e067921e487921e487922e48b8e160678000000 0x4320a0907), by decide +kernel⟩
theorem t139 : Pass go 1 11 11 := ⟨(0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa84a612984a612984a6129a061a800,weightsFor 1 11 11 0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa84a612984a612984a6129a061a800 0x200030301800080c06000200010000c0004000200010000800040003), by decide +kernel⟩
theorem t253 : Pass go 3 9 51 := ⟨(0x8000000000000,weightsFor 3 9 51 0x8000000000000 0x2198a), by decide +kernel⟩
theorem t142 : Pass go 1 11 21 := ⟨(0x28496a12584961258496aa8496aaa483920e483818e063818e127849e127849e00000,weightsFor 1 11 21 0x28496a12584961258496aa8496aaa483920e483818e063818e127849e127849e00000 0x8001000040002000100008000400020001000080004000200030001800040002), by decide +kernel⟩
theorem t298 : Pass go 3 35 40 := ⟨(0x5018c063019d4063019c90f243c90f0000000000,weightsFor 3 35 40 0x5018c063019d4063019c90f243c90f0000000000 0x1000101a080c080002), by decide +kernel⟩
theorem t163 : Pass go 1 12 49 := ⟨(0x2a000000000000,weightsFor 1 12 49 0x2a000000000000 0x81620051a0307), by decide +kernel⟩
theorem t149 : Pass go 1 11 47 := ⟨(0x8186a800000000000,weightsFor 1 11 47 0x8186a800000000000 0x1000200a18050c0002), by decide +kernel⟩
theorem t151 : Pass go 1 11 51 := ⟨(0x8000000000000,weightsFor 1 11 51 0x8000000000000 0x20484), by decide +kernel⟩
theorem t466 : Pass go 14 24 50 := ⟨(0x1880c000000000000,weightsFor 14 24 50 0x1880c000000000000 0x32419), by decide +kernel⟩
theorem t376 : Pass go 4 13 51 := ⟨(0x8000000000000,weightsFor 4 13 51 0x8000000000000 0x3020d), by decide +kernel⟩
theorem t428 : Pass go 10 14 20 := ⟨(0x49c349c355a5c9c35a5c9c3270c9c3270c9c3270c9c314ad4beb4907241c70b40c7031d0a0c2830a0c28300000,weightsFor 10 14 20 0x49c349c355a5c9c35a5c9c3270c9c3270c9c3270c9c314ad4beb4907241c70b40c7031d0a0c2830a0c28300000 0x235870a0b03a34272e161a060b034343f340d11), by decide +kernel⟩
theorem t372 : Pass go 4 13 38 := ⟨(0x1555259c0674907241c0674000000000,weightsFor 4 13 38 0x1555259c0674907241c0674000000000 0x21a0d0ace85460192204a0084d0364426300616), by decide +kernel⟩
theorem t213 : Pass go 3 6 23 := ⟨(0xaaaaa93be4efa81be06fa920e483920e483920e06f81be06fa800000,weightsFor 3 6 23 0xaaaaa93be4efa81be06fa920e483920e483920e06f81be06fa800000 0x2000401c101a1c100c050702430000817080b8503c383014080a00020383828080d040602), by decide +kernel⟩
theorem t333 : Pass go 4 7 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903142d55382c2b74253094d5000,weightsFor 4 7 12 0x54903549034903240c903240d54903240c903240c903240c903240c903142d55382c2b74253094d5000 0x102438223c041a038c048780c140812038f0206816240004050a02818161c000a058a00010161400040582), by decide +kernel⟩
theorem t362 : Pass go 4 10 47 := ⟨(0xaa800000000000,weightsFor 4 10 47 0xaa800000000000 0x217160d8c828581834089b), by decide +kernel⟩
theorem t303 : Pass go 3 36 36 := ⟨(0x5258c963258d484c963258d491355000000000,weightsFor 3 36 36 0x5258c963258d484c963258d491355000000000 0x20305040401a20150e0a86054600e100b040282), by decide +kernel⟩
theorem t231 : Pass go 3 7 21 := ⟨(0x28556155855685568556a8556aaa1558556483920e155920e483920e157855e157855e00000,weightsFor 3 7 21 0x28556155855685568556a8556aaa1558556483920e155920e483920e157855e157855e00000 0x20005038501420100c0487024300208000800020001000080e0e0987), by decide +kernel⟩
theorem t115 : Pass go 1 8 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d555094c253094d5000,weightsFor 1 8 12 0x54903549034903240c903240d54903240c903240c903240c903240c903240d555094c253094d5000 0x2000402c301a080004068200010000800040002000100008100600020001000080004000200010000800040002), by decide +kernel⟩
theorem t140 : Pass go 1 11 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903124c493124d54253094c253094c253094d5000,weightsFor 1 11 12 0x54903549034903240c903240d54903240c903240c903240c903124c493124d54253094c253094c253094d5000 0x40004050302818000c0d06000200010000c000400020001016100004000200010000800040002), by decide +kernel⟩
theorem t343 : Pass go 4 7 46 := ⟨(0x1036d240d400000000000,weightsFor 4 7 46 0x1036d240d400000000000 0x104c482a4c112e0794), by decide +kernel⟩
theorem t299 : Pass go 3 35 41 := ⟨(0x2854615180ce848e80cea0000000000,weightsFor 3 35 41 0x2854615180ce848e80cea0000000000 0x40a040284044580a180d080302), by decide +kernel⟩
theorem t123 : Pass go 1 8 43 := ⟨(0x8186aaa80000000000,weightsFor 1 8 43 0x8186aaa80000000000 0x1000281a080d04068200010000800040002), by decide +kernel⟩
theorem t166 : Pass go 1 14 14 := ⟨(0x1030d240d5693240d693030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34253094c253094c253094c253094c2534000,weightsFor 1 14 14 0x1030d240d5693240d693030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34253094c253094c253094c253094c2534000 0x40508030e010681a3c041e0204), by decide +kernel⟩
theorem t10 : Pass go 0 1 4 := ⟨(0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540c7031d0,weightsFor 0 1 4 0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540c7031d0 0x8000000040002000100008000000020000000000000000000000000000000000), by decide +kernel⟩
theorem t160 : Pass go 1 12 43 := ⟨(0xad16b45aad1eb4bad1eb4780000000000,weightsFor 1 12 43 0xad16b45aad1eb4bad1eb4780000000000 0x8181407100486), by decide +kernel⟩
theorem t47 : Pass go 0 10 47 := ⟨(0x8186a800000000000,weightsFor 0 10 47 0x8186a800000000000 0x1000100a08050c0402), by decide +kernel⟩
theorem t126 : Pass go 1 8 47 := ⟨(0x8186a800000000000,weightsFor 1 8 47 0x8186a800000000000 0x1000400a1c05180002), by decide +kernel⟩
theorem t138 : Pass go 1 10 51 := ⟨(0x8000000000000,weightsFor 1 10 51 0x8000000000000 0x20484), by decide +kernel⟩
theorem t465 : Pass go 14 24 42 := ⟨(0x1272d272c067425f019c067273c0000000000,weightsFor 14 24 42 0x1272d272c067425f019c067273c0000000000 0xc8e6e465922ab), by decide +kernel⟩
theorem t320 : Pass go 3 51 51 := ⟨(0x8000000000000,weightsFor 3 51 51 0x8000000000000 0x30180), by decide +kernel⟩
theorem t449 : Pass go 10 24 34 := ⟨(0x15242d5a4d693242d693242c90b242c76b40d3034c0d3243c00000000,weightsFor 10 24 34 0x15242d5a4d693242d693242c90b242c76b40d3034c0d3243c00000000 0x31299891582e7d854111a4), by decide +kernel⟩
theorem t289 : Pass go 3 14 37 := ⟨(0x2aaaaa48380cea000000000,weightsFor 3 14 37 0x2aaaaa48380cea000000000 0x2178a05068242c111a0c0d04c700a200d100506098702a24131e0587), by decide +kernel⟩
theorem t384 : Pass go 4 14 46 := ⟨(0x15019c067400000000000,weightsFor 4 14 46 0x15019c067400000000000 0x1154b8b87c253e0e99), by decide +kernel⟩
theorem t259 : Pass go 3 10 22 := ⟨(0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aac907241c9070abc2af0abc00000,weightsFor 3 10 22 0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aac907241c9070abc2af0abc00000 0x20785048481220110a07070443014200f18070603830122010100586), by decide +kernel⟩
theorem t280 : Pass go 3 13 38 := ⟨(0x1555259c0674907241c0674000000000,weightsFor 3 13 38 0x1555259c0674907241c0674000000000 0x20e0d0606820340e1a0711054600a1815180311), by decide +kernel⟩
theorem t277 : Pass go 3 13 35 := ⟨(0xa03180c6031a80c6031aa031aa800000000,weightsFor 3 13 35 0xa03180c6031a80c6031aa031aa800000000 0x82c1006040406000100e24080a09020342828080d040002), by decide +kernel⟩
theorem t325 : Pass go 4 4 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c64b4247018c063091c247018c247091c2474000,weightsFor 4 4 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c64b4247018c063091c247018c247091c2474000 0x412180a150509012380624048b0244000240418028a), by decide +kernel⟩
theorem t152 : Pass go 1 12 12 := ⟨(0x5490355a4c9034903240c903240d5124c903240c903240c903240c903124c493124d5094c253094c253094c253094d5000,weightsFor 1 12 12 0x5490355a4c9034903240c903240d5124c903240c903240c903240c903124c493124d5094c253094c253094c253094d5000 0x8001004100482014300c1009040286000100c080808048202410000800040003), by decide +kernel⟩
theorem t403 : Pass go 4 38 50 := ⟨(0x14000000000000,weightsFor 4 38 50 0x14000000000000 0x607442ea4), by decide +kernel⟩
theorem t134 : Pass go 1 10 21 := ⟨(0x2b41ad06ab43ad0eb43ad0ead06ab41ad06b41ad06aa483920e483818e063818ead06a00000,weightsFor 1 10 21 0x2b41ad06ab43ad0eb43ad0ead06ab41ad06b41ad06aa483920e483818e063818ead06a00000 0x2000502c481818090c0002004301618010a000200010001000040002), by decide +kernel⟩
theorem t202 : Pass go 3 6 9 := ⟨(0x206da481ab08e481a06d81b606d81b606d81b606d81b648192064819206481920648181b606d81b6aa93b6a84a681b6ab08e00,weightsFor 3 6 9 0x206da481ab08e481a06d81b606d81b606d81b606d81b648192064819206481920648181b606d81b6aa93b6a84a681b6ab08e00 0x20000004101c08080400030001000080006000200018000c0004000300010000800040002), by decide +kernel⟩
theorem t446 : Pass go 10 22 50 := ⟨(0x14000000000000,weightsFor 10 22 50 0x14000000000000 0x6201c1d9b), by decide +kernel⟩
theorem t117 : Pass go 1 8 18 := ⟨(0x1424b5092c24b092c24b55424b555241c907241d5093c24f093c24f093c24f093c0000,weightsFor 1 8 18 0x1424b5092c24b092c24b55424b555241c907241d5093c24f093c24f093c24f093c0000 0x40000000200010000800040002000100008000400030001000080004000200010000c00060003), by decide +kernel⟩
theorem t59 : Pass go 1 1 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354247091c247091c24740c35400,weightsFor 1 1 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354247091c247091c24740c35400 0x4000406820001000080004000200010000800040000), by decide +kernel⟩
theorem t72 : Pass go 1 2 13 := ⟨(0x280f603d80f6a03d80f6481920648180f6aa481920603d80f6481920603d92064819206a03d80f6123848e03d848e123848ea000,weightsFor 1 2 13 0x280f603d80f6a03d80f6481920648180f6aa481920603d80f6481920603d92064819206a03d80f6123848e03d848e123848ea000 0x1000000008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t44 : Pass go 0 10 20 := ⟨(0x49c3092c9c3424b092c24b092c9c3270c9c3270c9c3092c9c313cd782cbb34907241c6d340c7031c24f093c24f093c24f00000,weightsFor 0 10 20 0x49c3092c9c3424b092c24b092c9c3270c9c3270c9c3092c9c313cd782cbb34907241c6d340c7031c24f093c24f093c24f00000 0x2000001c10100800040002), by decide +kernel⟩
theorem t109 : Pass go 1 4 50 := ⟨(0x14000000000000,weightsFor 1 4 50 0x14000000000000 0x40b0c020b), by decide +kernel⟩
theorem t52 : Pass go 0 14 51 := ⟨(0x8000000000000,weightsFor 0 14 51 0x8000000000000 0x20380), by decide +kernel⟩
theorem t463 : Pass go 14 24 34 := ⟨(0x14063018c063096c25b018c063242c90b242c06340d3034c0d3243c00000000,weightsFor 14 24 34 0x14063018c063096c25b018c063242c90b242c06340d3034c0d3243c00000000 0xc84664167202a), by decide +kernel⟩
theorem t319 : Pass go 3 50 51 := ⟨(0x8000000000000,weightsFor 3 50 51 0x8000000000000 0x3010b), by decide +kernel⟩
theorem t354 : Pass go 4 10 24 := ⟨(0x555555555241c907241c907241c907241c907192d000000,weightsFor 4 10 24 0x555555555241c907241c907241c907241c907192d000000 0x84038223c079304cc01254102c031104c90202c30380a0903878182c1936078c058a80a3409300396), by decide +kernel⟩
theorem t441 : Pass go 10 22 33 := ⟨(0x3193857615d8576acb85766b3857699464eb8576a6af81a6651994600000000,weightsFor 10 22 33 0x3193857615d8576acb85766b3857699464eb8576a6af81a6651994600000000 0x137448203c1e220a06), by decide +kernel⟩
theorem t347 : Pass go 4 10 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542b34253094c253094c25354073400,weightsFor 4 10 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542b34253094c253094c25354073400 0x810101412050501c401c180c040383060700e140a140785038480c180708040501c38160806040282), by decide +kernel⟩
theorem t367 : Pass go 4 13 14 := ⟨(0x14063018c0635018c063240c903240c06356213240c903018c063240c903018c903240c6535018c063094c253018c253094c2534000,weightsFor 4 13 14 0x14063018c0635018c063240c903240c06356213240c903018c063240c903018c903240c6535018c063094c253018c253094c2534000 0x42a1212990a8c8142c092e088e014580c5c0f22018b), by decide +kernel⟩
theorem t274 : Pass go 3 13 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9035018c063094c253018c253094c2534000,weightsFor 3 13 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9035018c063094c253018c253094c2534000 0x826380e14090e0342014540f1208040302018480b18018a), by decide +kernel⟩
theorem t221 : Pass go 3 7 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaa856684a6129aaa80e680,weightsFor 3 7 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaa856684a6129aaa80e680 0x200020304010140e140608034100018000800020001000080e140002000400008000400020001000080004000200010000800040003), by decide +kernel⟩
theorem t285 : Pass go 3 14 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034253018c063094c253018c253094c2534000,weightsFor 3 14 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034253018c063094c253018c253094c2534000 0x40b160b1a074b8163c032a0414010900c2c032e018f), by decide +kernel⟩
theorem t206 : Pass go 3 6 14 := ⟨(0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db542534000,weightsFor 3 6 14 0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db542534000 0x812200416020b0145008080808020c0342012140004040400010000800040002), by decide +kernel⟩
theorem t383 : Pass go 4 14 45 := ⟨(0x280c603380cec21b08600000000000,weightsFor 4 14 45 0x280c603380cec21b08600000000000 0x430321491), by decide +kernel⟩
theorem t96 : Pass go 1 4 4 := ⟨(0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540d3034d0,weightsFor 1 4 4 0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540d3034d0 0x800080c0806840342800080004000200010000c0006000300010000800060002), by decide +kernel⟩
theorem t242 : Pass go 3 7 47 := ⟨(0xaa800000000000,weightsFor 3 7 47 0xaa800000000000 0x2081003490224c04260390), by decide +kernel⟩
theorem t326 : Pass go 4 4 35 := ⟨(0xa03180c6031848612180c6031aa031a121a800000000,weightsFor 4 4 35 0xa03180c6031848612180c6031aa031a121a800000000 0x10008008400724048d01858183800160009), by decide +kernel⟩
theorem t111 : Pass go 1 8 8 := ⟨(0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d094c253094d030d5500,weightsFor 1 8 8 0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d094c253094d030d5500 0x40000000200010000800000000000100008000400020001000000004000200000000000000000), by decide +kernel⟩
theorem t199 : Pass go 3 4 50 := ⟨(0x14000000000000,weightsFor 3 4 50 0x14000000000000 0x4191c060d), by decide +kernel⟩
theorem t67 : Pass go 1 2 5 := ⟨(0x206580f603d80f6a03d80f6065819606580f606581960658196481920603d80f6481920603d81960658196a03d80f6939603daa819603d80f6a03d819e067819e0,weightsFor 1 2 5 0x206580f603d80f6a03d80f6065819606580f606581960658196481920603d80f6481920603d81960658196a03d80f6939603daa819603d80f6a03d819e067819e0 0x1000000008000000020000800000000000000000000800000000), by decide +kernel⟩
theorem t3 : Pass go 0 0 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903181c243090c063018c243090c063090c243090d4063018d601c06340c7031d0,weightsFor 0 0 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903181c243090c063018c243090c063090c243090d4063018d601c06340c7031d0 0x4000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t0 : Pass go 0 0 0 := ⟨(0x40c3018c063018c243090c063018c0c3030c0c3018c0c3030c0c3030c903240c063018c903240c063030c0c3030c243090c063018c243090c063090c243090d030c063018d5a0c063030c0c3030d40635,weightsFor 0 0 0 0x40c3018c063018c243090c063018c0c3030c0c3018c0c3030c0c3030c903240c063018c903240c063030c0c3030c243090c063018c243090c063090c243090d030c063018d5a0c063030c0c3030d40635 0x800000000000000000000000000000), by decide +kernel⟩
theorem t63 : Pass go 1 1 47 := ⟨(0x8186121a800000000000,weightsFor 1 1 47 0x8186121a800000000000 0x8000c00040002), by decide +kernel⟩
theorem t462 : Pass go 14 14 51 := ⟨(0x8000000000000,weightsFor 14 14 51 0x8000000000000 0x31f8f), by decide +kernel⟩
theorem t317 : Pass go 3 38 51 := ⟨(0x8000000000000,weightsFor 3 38 51 0x8000000000000 0x3008c), by decide +kernel⟩
theorem t439 : Pass go 10 20 47 := ⟨(0xa12da800000000000,weightsFor 10 20 47 0xa12da800000000000 0x1370506e484a260f0b), by decide +kernel⟩
theorem t375 : Pass go 4 13 50 := ⟨(0x14000000000000,weightsFor 4 13 50 0x14000000000000 0x4ef301b12), by decide +kernel⟩
theorem t305 : Pass go 3 36 38 := ⟨(0x1555213259d5244d4000000000,weightsFor 3 36 38 0x1555213259d5244d4000000000 0x840201a1c070d054602e3815200a8d060682020130c020a), by decide +kernel⟩
theorem t135 : Pass go 1 10 22 := ⟨(0x1555a1d6875a1d6875271d5f8740c75241d241c907241c0c7031c0c75400000,weightsFor 1 10 22 0x1555a1d6875a1d6875271d5f8740c75241d241c907241c0c7031c0c75400000 0x1044380a240808030601c4010180b040688018401e1c0a0c0683038200c1014040482), by decide +kernel⟩
theorem t292 : Pass go 3 14 46 := ⟨(0x15019c067400000000000,weightsFor 3 14 46 0x15019c067400000000000 0x1144a04c6018380991), by decide +kernel⟩
theorem t366 : Pass go 4 13 13 := ⟨(0x280c603180c6a03180c6481920648180c6ac42e481920603180c6481920603192064818caea03180c612984a603184a612984a6a000,weightsFor 4 13 13 0x280c603180c6a03180c6481920648180c6ac42e481920603180c6481920603192064818caea03180c612984a603184a612984a6a000 0x834341014098e00c101250060e0384034700c0c040e0282), by decide +kernel⟩
theorem t214 : Pass go 3 6 24 := ⟨(0x55555277c9df277d037c0df037d241c907241c907241c907037c0df037d000000,weightsFor 3 6 24 0x55555277c9df277d037c0df037d241c907241c907241c907037c0df037d000000 0x20487010500c280a12020c010480a140f0a050601848082c0a1a0204), by decide +kernel⟩
theorem t215 : Pass go 3 6 43 := ⟨(0x81b6aaa80000000000,weightsFor 3 6 43 0x81b6aaa80000000000 0x1000201a181a0a040704030001419080005), by decide +kernel⟩
theorem t327 : Pass go 4 4 36 := ⟨(0x5258c963258d481c963258d490755000000000,weightsFor 4 4 36 0x5258c963258d481c963258d490755000000000 0x20487010800e480816038902430122008140305), by decide +kernel⟩
theorem t89 : Pass go 1 3 14 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9034247091c247091c247091c247091c2474000,weightsFor 1 3 14 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9034247091c247091c247091c247091c2474000 0x2000401c3010180b0a03880001000080b0a0002000100008000a0002), by decide +kernel⟩
theorem t393 : Pass go 4 36 39 := ⟨(0xa03580d6037a90980d6037921e487922e0378000000000,weightsFor 4 36 39 0xa03580d6037a90980d6037921e487922e0378000000000 0x82614112c0d0c), by decide +kernel⟩
theorem t224 : Pass go 3 7 11 := ⟨(0xa03580d6035a80d603592064819206035aa920648180d6035920648180d64819206481a80d6035a80d684a6129a80de037800,weightsFor 3 7 11 0xa03580d6035a80d603592064819206035aa920648180d6035920648180d64819206481a80d6035a80d684a6129a80de037800 0x80008061a058400010001000040002000100010000c000200010000800060002), by decide +kernel⟩
theorem t11 : Pass go 0 1 8 := ⟨(0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d091c247091d030d5500,weightsFor 0 1 8 0x40c349035490340c3030c0c3030c0c3030c0c3030c903240c903240c903240c903030c0c3030d55270d091c247091d030d5500 0x40000000200010000000000000000100000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t162 : Pass go 1 12 47 := ⟨(0xaa800000000000,weightsFor 1 12 47 0xaa800000000000 0x2038800c5808340a1a0205), by decide +kernel⟩
theorem t24 : Pass go 0 3 13 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000,weightsFor 0 3 13 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000 0x1000000008000400000001000080004000000010000000040000), by decide +kernel⟩
theorem t25 : Pass go 0 3 14 := ⟨(0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000,weightsFor 0 3 14 0x14063018c0635018c063240c903240c06355240c903018c063240c903018c903240c9034247018c063091c247018c247091c2474000 0x4000000020001000080004000200010000800040002), by decide +kernel⟩
theorem t49 : Pass go 0 14 14 := ⟨(0x1030c063018c0635693018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c34253018c063094c253018c253094c2534000,weightsFor 0 14 14 0x1030c063018c0635693018c063030c0c3030c063030c0c3030c0c3240c903018c063240c903018c0c3030c0c34253018c063094c253018c253094c2534000 0x1000100a0803040003), by decide +kernel⟩
theorem t39 : Pass go 0 4 50 := ⟨(0x14000000000000,weightsFor 0 4 50 0x14000000000000 0x400000182), by decide +kernel⟩
theorem t461 : Pass go 14 14 46 := ⟨(0x1030d019c067400000000000,weightsFor 14 14 46 0x1030d019c067400000000000 0xc7cee3d531e2a), by decide +kernel⟩
theorem t294 : Pass go 3 14 51 := ⟨(0x8000000000000,weightsFor 3 14 51 0x8000000000000 0x30010), by decide +kernel⟩
theorem t358 : Pass go 4 10 38 := ⟨(0x155554907241c9074000000000,weightsFor 4 10 38 0x155554907241c9074000000000 0x86a401e200f14084c0203c28300a11080901a243636099b), by decide +kernel⟩
theorem t256 : Pass go 3 10 13 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206a856684a612984a612984a6a000,weightsFor 3 10 13 0x2a481aa481a48192064819206aa48192064819206481920648192064819206a856684a612984a612984a6a000 0x2080705028283c0f120a0c03010101c0b1008860301828081414050204050101809040402), by decide +kernel⟩
theorem t296 : Pass go 3 35 36 := ⟨(0x55555555000000000,weightsFor 3 35 36 0x55555555000000000 0x10441010100808030403450101009040902054402c381312000203438161014040602), by decide +kernel⟩
theorem t339 : Pass go 4 7 23 := ⟨(0xaaaaa93be4efa81be06fa920e483920e483920e06f81be06fa800000,weightsFor 4 7 23 0xaaaaa93be4efa81be06fa920e483920e483920e06f81be06fa800000 0x2098f038881c480524038d04498141c091e0509010680c2405220407030c00c3008200505), by decide +kernel⟩
theorem t275 : Pass go 3 13 23 := ⟨(0xa03180c6031849612580c6031aa031a125aa80c6031920e48380c6483920e483849e127800000,weightsFor 3 13 23 0xa03180c6031849612580c6031aa031a125aa80c6031920e48380c6483920e483849e127800000 0x4150e038205c6028140c04058902c10000816120882), by decide +kernel⟩
theorem t239 : Pass go 3 7 43 := ⟨(0xaaaa80000000000,weightsFor 3 7 43 0xaaaa80000000000 0x20d08018582a280618068b018502814090e0683), by decide +kernel⟩
theorem t293 : Pass go 3 14 50 := ⟨(0x14000000000000,weightsFor 3 14 50 0x14000000000000 0x460300d95), by decide +kernel⟩
theorem t154 : Pass go 1 12 14 := ⟨(0x15240d5693240d240c903240c90354493240c903240c903240c903240c493124c49354253094c253094c253094c2534000,weightsFor 1 12 14 0x15240d5693240d240c903240c90354493240c903240c903240c903240c493124c49354253094c253094c253094c2534000 0x20389014280818050a020b018380834050c0404014480c1009080282), by decide +kernel⟩
theorem t180 : Pass go 3 3 9 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6a031848e123848ea03180cea00,weightsFor 3 3 9 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6a031848e123848ea03180cea00 0x10000000080004000204810000c1c0600020001000000004000000010000000040000), by decide +kernel⟩
theorem t247 : Pass go 3 9 13 := ⟨(0x31ad80c603180c71adb05603180c6481920648180c6c6b6c6d6481920603180c6481920603192064819206c6be03180c6c5a603184a612984a6a000,weightsFor 3 9 13 0x31ad80c603180c71adb05603180c6481920648180c6c6b6c6d6481920603180c6481920603192064819206c6be03180c6c5a603184a612984a6a000 0x81e0c050605820201816080c040000), by decide +kernel⟩
theorem t311 : Pass go 3 36 51 := ⟨(0x8000000000000,weightsFor 3 36 51 0x8000000000000 0x22209), by decide +kernel⟩
theorem t80 : Pass go 1 3 4 := ⟨(0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d5555034d0,weightsFor 1 3 4 0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d5555034d0 0x1000181a0c00060003000100008000400020001000080004000000010000800040000), by decide +kernel⟩
theorem t107 : Pass go 1 4 38 := ⟨(0x142435090c243090c2434907241c9074000000000,weightsFor 1 4 38 0x142435090c243090c2434907241c9074000000000 0x40d0c030c018580c280518000a), by decide +kernel⟩
theorem t8 : Pass go 0 1 2 := ⟨(0x1406b01ac06b090c24301ac06b240c903240c06b42435240c90301ac06b240c90301ac903240c903090c24301ac06b090c24301ac243090c243501ac06b501ad5501bc,weightsFor 0 1 2 0x1406b01ac06b090c24301ac06b240c903240c06b42435240c90301ac06b240c90301ac903240c903090c24301ac06b090c24301ac243090c243501ac06b501ad5501bc 0x400000002000000000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t19 : Pass go 0 3 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635034d0,weightsFor 0 3 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635034d0 0x1000000008000400020001000080000000000000000000000000), by decide +kernel⟩
theorem t12 : Pass go 0 1 10 := ⟨(0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354247091c247091c24740c35400,weightsFor 0 1 10 0x1030d683240d5a0d683240d683030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3568354247091c247091c24740c35400 0x4000000020001000080000000100010000000000000), by decide +kernel⟩
theorem t330 : Pass go 4 4 51 := ⟨(0x8000000000000,weightsFor 4 4 51 0x8000000000000 0x20885), by decide +kernel⟩
theorem t36 : Pass go 0 4 35 := ⟨(0x8c1e03180c6031848612180c6031a8c1e0318c1e1218c1e307800000000,weightsFor 0 4 35 0x8c1e03180c6031848612180c6031a8c1e0318c1e1218c1e307800000000 0x8000000040002), by decide +kernel⟩
theorem t458 : Pass go 10 51 51 := ⟨(0x8000000000000,weightsFor 10 51 51 0x8000000000000 0x31b8f), by decide +kernel⟩
theorem t443 : Pass go 10 22 38 := ⟨(0x153fad5a4d3ab3fac2bf5275c2bf4000000000,weightsFor 10 22 38 0x153fad5a4d3ab3fac2bf5275c2bf4000000000 0xc3e784c2e38970552098601c1a13a1), by decide +kernel⟩
theorem t212 : Pass go 3 6 22 := ⟨(0x155555277d540df5241d241c907241c0df037c0df5400000,weightsFor 3 6 22 0x155555277d540df5241d241c907241c0df037c0df5400000 0x200030202010100b0e060603c481608120c0989028381e18000a058404c180010080e060606428160c11040002), by decide +kernel⟩
theorem t398 : Pass go 4 36 51 := ⟨(0x8000000000000,weightsFor 4 36 51 0x8000000000000 0x27c8c), by decide +kernel⟩
theorem t411 : Pass go 10 10 20 := ⟨(0x49c35a0c9c356875a1c9c35a1c9c3270c9c3270c9c3270c9c314ad810cbeb4907241c70b40c7031d5a0d0bed00000,weightsFor 10 10 20 0x49c35a0c9c356875a1c9c35a1c9c3270c9c3270c9c3270c9c314ad810cbeb4907241c70b40c7031d5a0d0bed00000 0x104020161c241e090b040c0563817100d94), by decide +kernel⟩
theorem t284 : Pass go 3 13 51 := ⟨(0x8000000000000,weightsFor 3 13 51 0x8000000000000 0x2550b), by decide +kernel⟩
theorem t155 : Pass go 1 12 22 := ⟨(0x1424b5092c24b092c24b5364d424b44935241d241c907241c493124c493093c24f093c00000,weightsFor 1 12 22 0x1424b5092c24b092c24b5364d424b44935241d241c907241c493124c493093c24f093c00000 0x10341008100608030d01c2018080e12030403010181c090e0385), by decide +kernel⟩
theorem t211 : Pass go 3 6 21 := ⟨(0x2aaaaaaaaaa483920e48381be06f81beaa00000,weightsFor 3 6 21 0x2aaaaaaaaaa483920e48381be06f81beaa00000 0x200040282800080b0e00040403800080014000302028000800040002000200008000600020202800080004000200010000800040002), by decide +kernel⟩
theorem t106 : Pass go 1 4 36 := ⟨(0x555481d481d490755000000000,weightsFor 1 4 36 0x555481d481d490755000000000 0x200050244010280c1006060186002180c100605000100214000c0002), by decide +kernel⟩
theorem t158 : Pass go 1 12 37 := ⟨(0x22a5aa2a78a9e2a78a9ea483920e2a78a9e000000000,weightsFor 1 12 37 0x22a5aa2a78a9e2a78a9ea483920e2a78a9e000000000 0x40c0c0682030480a180d140a06), by decide +kernel⟩
theorem t192 : Pass go 3 4 9 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6a031848e123848ea03180ceb08600,weightsFor 3 4 9 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6a031848e123848ea03180ceb08600 0x8001c09060807000101a1c000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t306 : Pass go 3 36 39 := ⟨(0xa03580d6037a90980d6037921e487922e0378000000000,weightsFor 3 36 39 0xa03580d6037a90980d6037921e487922e0378000000000 0x8321415120807), by decide +kernel⟩
theorem t318 : Pass go 3 50 50 := ⟨(0x14000000000000,weightsFor 3 50 50 0x14000000000000 0x4340c0184), by decide +kernel⟩
theorem t240 : Pass go 3 7 45 := ⟨(0x2a481aa00000000000,weightsFor 3 7 45 0x2a481aa00000000000 0x4000c038702440142009100002), by decide +kernel⟩
theorem t65 : Pass go 1 2 3 := ⟨(0xa03d80f603d848612180f603d9206481920603da121a920648180f603d920648180f64819206481848612180f603d848612180f61218486121a80f603da80f6aa8,weightsFor 1 2 3 0xa03d80f603d848612180f603d9206481920603da121a920648180f603d920648180f64819206481848612180f603d848612180f61218486121a80f603da80f6aa8 0x400000002000100008000400020000000000000000000000000000000000), by decide +kernel⟩
theorem t219 : Pass go 3 6 49 := ⟨(0x2a000000000000,weightsFor 3 6 49 0x2a000000000000 0x8263003120187), by decide +kernel⟩
theorem t283 : Pass go 3 13 50 := ⟨(0x14000000000000,weightsFor 3 13 50 0x14000000000000 0x414100187), by decide +kernel⟩
theorem t164 : Pass go 1 12 50 := ⟨(0x14000000000000,weightsFor 1 12 50 0x14000000000000 0x40a12020c), by decide +kernel⟩
theorem t16 : Pass go 0 1 47 := ⟨(0x8186121a800000000000,weightsFor 0 1 47 0x8186121a800000000000 0x8000000040002), by decide +kernel⟩
theorem t457 : Pass go 10 47 51 := ⟨(0x8000000000000,weightsFor 10 47 51 0x8000000000000 0x31b29), by decide +kernel⟩
theorem t412 : Pass go 10 10 22 := ⟨(0x1555a1d6875a1d6875271d5f8740c75241d241c9071c2c0c7031c0c75400000,weightsFor 10 10 22 0x1555a1d6875a1d6875271d5f8740c75241d241c9071c2c0c7031c0c75400000 0x10d47834281012091005cc038240b0a050806878162010120787030502c441814048b), by decide +kernel⟩
theorem t350 : Pass go 4 10 14 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542b34253094c253094c2534000,weightsFor 4 10 14 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c64b542b34253094c253094c2534000 0x10a04848680e22061603c9014340f220693040481c3807080697024701e2c0916020a), by decide +kernel⟩
theorem t262 : Pass go 3 10 35 := ⟨(0xaaaaaaaa800000000,weightsFor 3 10 35 0xaaaaaaaa800000000 0x20a89020303034131804890184818180c10068701440101c090c0786020501a280d100002), by decide +kernel⟩
theorem t391 : Pass go 4 36 37 := ⟨(0x28496a12584961258496a489a849e000000000,weightsFor 4 36 37 0x28496a12584961258496a489a849e000000000 0x109050203018240c0b06c7832281814068b), by decide +kernel⟩
theorem t266 : Pass go 3 10 43 := ⟨(0xaaaa80000000000,weightsFor 3 10 43 0xaaaa80000000000 0x20888044482e2818100708028301814130c0302), by decide +kernel⟩
theorem t143 : Pass go 1 11 22 := ⟨(0x155555271d540c75241d241c907241c0c7031c0c75400000,weightsFor 1 11 22 0x155555271d540c75241d241c907241c0c7031c0c75400000 0x2000401c281c200004058302828000800040002030280014000406040001000080c0c000500010020c00040002), by decide +kernel⟩
theorem t144 : Pass go 1 11 23 := ⟨(0xaaab4baa938e4e3a818e063a920e483920e483920e063818e063a800000,weightsFor 1 11 23 0xaaab4baa938e4e3a818e063a920e483920e483920e063818e063a800000 0x1000180c08090c05060001818180c0400020185812280006000201c40121800040002), by decide +kernel⟩
theorem t145 : Pass go 1 11 24 := ⟨(0x55555271c9c7271d031c0c7031d241c907241c907241c907031c0c7031d000000,weightsFor 1 11 24 0x55555271c9c7271d031c0c7031d241c907241c907241c907031c0c7031d000000 0x20005024381024050e0384014481c08070e0005014480e1005100004), by decide +kernel⟩
theorem t103 : Pass go 1 4 13 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206a123848e123848e123848e123848ea000,weightsFor 1 4 13 0x2a481aa481a48192064819206aa48192064819206481920648192064819206a123848e123848e123848e123848ea000 0x80010080c048602c3012200004000702c3000180004000200028000800040002), by decide +kernel⟩
theorem t99 : Pass go 1 4 9 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa123848e123848eaaa00,weightsFor 1 4 9 0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa123848e123848eaaa00 0x800140d0400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000), by decide +kernel⟩
theorem t433 : Pass go 10 14 47 := ⟨(0x8186a800000000000,weightsFor 10 14 47 0x8186a800000000000 0x1861442e9e166421a8), by decide +kernel⟩
theorem t177 : Pass go 3 3 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635042d0,weightsFor 3 3 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635042d0 0x1000381214100e00020001000080004000200000000800040000), by decide +kernel⟩
theorem t136 : Pass go 1 10 24 := ⟨(0x56835a0d56875a1d6875a1d271c9c7271d683031c0c7031d241c907241c907241c907031c0c7031d000000,weightsFor 1 10 24 0x56835a0d56875a1d6875a1d271c9c7271d683031c0c7031d241c907241c907241c907031c0c7031d000000 0x40c12020d014500820051e028e), by decide +kernel⟩
theorem t148 : Pass go 1 11 46 := ⟨(0x1030d240d400000000000,weightsFor 1 11 46 0x1030d240d400000000000 0x104838082405140188), by decide +kernel⟩
theorem t216 : Pass go 3 6 45 := ⟨(0x206da481aa00000000000,weightsFor 3 6 45 0x206da481aa00000000000 0x2000200010181c07120002), by decide +kernel⟩
theorem t127 : Pass go 1 8 49 := ⟨(0x2a000000000000,weightsFor 1 8 49 0x2a000000000000 0x800180c140407), by decide +kernel⟩
theorem t245 : Pass go 3 7 51 := ⟨(0x8000000000000,weightsFor 3 7 51 0x8000000000000 0x2080b), by decide +kernel⟩
theorem t94 : Pass go 1 3 50 := ⟨(0x14000000000000,weightsFor 1 3 50 0x14000000000000 0x4000e0002), by decide +kernel⟩
theorem t456 : Pass go 10 47 49 := ⟨(0x2b47ad1e000000000000,weightsFor 10 47 49 0x2b47ad1e000000000000 0x31aad), by decide +kernel⟩
theorem t353 : Pass go 4 10 23 := ⟨(0xaaaaaaaaa920e483920e483920e483920e32da800000,weightsFor 4 10 23 0xaaaaaaaaa920e483920e483920e483920e32da800000 0x2130e04c881654121e07910409810200e14058a0ac7016240614030f054a0122c0c1c038a024681c1c05200309), by decide +kernel⟩
theorem t349 : Pass go 4 10 13 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064818cb6a856684a612984a612984a6a000,weightsFor 4 10 13 0x2a481aa481a48192064819206aa48192064819206481920648192064818cb6a856684a612984a612984a6a000 0x2148b05c781e2c11160a8a018281c200f1c05890283010141120038b02c481824040a0302), by decide +kernel⟩
theorem t258 : Pass go 3 10 20 := ⟨(0x5092d424b092c24b092d55092d54bb34907241c9074907241c24f093c24f093c24f00000,weightsFor 3 10 20 0x5092d424b092c24b092d55092d54bb34907241c9074907241c24f093c24f093c24f00000 0x824140f0c0587028381a180a0a0603030201624170e0804054380e140d0c0406), by decide +kernel⟩
theorem t374 : Pass go 4 13 46 := ⟨(0x15019c067400000000000,weightsFor 4 13 46 0x15019c067400000000000 0x1190a8506025420b9b), by decide +kernel⟩
theorem t304 : Pass go 3 36 37 := ⟨(0x28496a12584961258496a489a849e000000000,weightsFor 3 36 37 0x28496a12584961258496a489a849e000000000 0x103c382a2414100787058402e18140a0404), by decide +kernel⟩
theorem t102 : Pass go 1 4 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d5091c247091c247091c247091d5000,weightsFor 1 4 12 0x54903549034903240c903240d54903240c903240c903240c903240c903240d5091c247091c247091c247091d5000 0x2000302c2018100c0806040001026080c0800020301000080108000200010000800040002), by decide +kernel⟩
theorem t85 : Pass go 1 3 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903554247091c247091c24755400,weightsFor 1 3 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903554247091c247091c24755400 0x20003030181a100d0606820001000080d080002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t397 : Pass go 4 36 50 := ⟨(0x14000000000000,weightsFor 4 36 50 0x14000000000000 0x44c240e16), by decide +kernel⟩
theorem t101 : Pass go 1 4 11 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aa848e123848e123848e123aa800,weightsFor 1 4 11 0xa9206a920692064819206481aa92064819206481920648192064819206481aa848e123848e123848e123aa800 0x800100c0c060600030181800040002000280008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t88 : Pass go 1 3 13 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206a123848e123848e123848e123848ea000,weightsFor 1 3 13 0x2a481aa481a48192064819206aa48192064819206481920648192064819206a123848e123848e123848e123848ea000 0x8001000040682034101608000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t250 : Pass go 3 9 24 := ⟨(0x635f018c063018d60ac063018db17e35f018db17d8dad241c063018c907241c063241c907241d000000,weightsFor 3 9 24 0x635f018c063018d60ac063018db17e35f018db17d8dad241c063018c907241c063241c907241d000000 0x812440814030b018580a100718040a), by decide +kernel⟩
theorem t20 : Pass go 0 3 6 := ⟨(0x1032d240d5240d032c0cb032c0cb032c0cb032c0cb240c903240c903240c903240c0cb032c0cb5549cb5424740cb5540cf033c0,weightsFor 0 3 6 0x1032d240d5240d032c0cb032c0cb032c0cb032c0cb240c903240c903240c903240c0cb032c0cb5549cb5424740cb5540cf033c0 0x10000000080004000200000000800040000000100000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t66 : Pass go 1 2 4 := ⟨(0x501ec07b01ec243090c07b01ec903240c90301ed090d4903240c07b01ec903240c07b240c903240c243090c07b01ec243090c07b090c243090d407b01ed407b550,weightsFor 1 2 4 0x501ec07b01ec243090c07b01ec903240c90301ed090d4903240c07b01ec903240c07b240c903240c243090c07b01ec243090c07b090c243090d407b01ed407b550 0x20003034100008000400020001000080004000000010000000000000), by decide +kernel⟩
theorem t14 : Pass go 0 1 12 := ⟨(0x5490355a1c9034903240c903240d4487121c903240c903240c903240c903121c487121d5091c247091c247091c247091d5000,weightsFor 0 1 12 0x5490355a1c9034903240c903240d4487121c903240c903240c903240c903121c487121d5091c247091c247091c247091d5000 0x400000002000100008000400020001000000004000200010000400000000), by decide +kernel⟩
theorem t187 : Pass go 3 3 50 := ⟨(0x14000000000000,weightsFor 3 3 50 0x14000000000000 0x419120182), by decide +kernel⟩
theorem t454 : Pass go 10 47 47 := ⟨(0x8186a800000000000,weightsFor 10 47 47 0x8186a800000000000 0x18c95462ae30980ca4), by decide +kernel⟩
theorem t200 : Pass go 3 4 51 := ⟨(0x8000000000000,weightsFor 3 4 51 0x8000000000000 0x20806), by decide +kernel⟩
theorem t77 : Pass go 1 2 50 := ⟨(0x14000000000000,weightsFor 1 2 50 0x14000000000000 0x400000002), by decide +kernel⟩
theorem t455 : Pass go 10 47 48 := ⟨(0x40c3490f000000000000,weightsFor 10 47 48 0x40c3490f000000000000 0x6345519bb), by decide +kernel⟩
theorem t385 : Pass go 4 14 50 := ⟨(0x14000000000000,weightsFor 4 14 50 0x14000000000000 0x4973665a9), by decide +kernel⟩
theorem t448 : Pass go 10 24 24 := ⟨(0x56835a0d56935a4d6935a4d274c9d31dad683034c0d3034d244c9131c2c913244c70b034c0d3034d000000,weightsFor 10 24 24 0x56835a0d56935a4d6935a4d274c9d31dad683034c0d3034d244c9131c2c913244c70b034c0d3034d000000 0x622303724064f8aa782f500324), by decide +kernel⟩
theorem t225 : Pass go 3 7 12 := ⟨(0x54903549034903240c903240d54903240c903240c903240c903240c903240d5542b74253094d5000,weightsFor 3 7 12 0x54903549034903240c903240d54903240c903240c903240c903240c903240d5542b74253094d5000 0x2060701848083007140b0b02430200c0718040203c100018070a0a0503c1000080f04000200010000813040002), by decide +kernel⟩
theorem t380 : Pass go 4 14 36 := ⟨(0x5258c963258d4963258d490755000000000,weightsFor 4 14 36 0x5258c963258d4963258d490755000000000 0x411200d190b0e0263c152e06120306010581124028a), by decide +kernel⟩
theorem t322 : Pass go 4 4 7 := ⟨(0xa9206a920692064819206481aa9206481920648192064819206481920632daaa7ad854e848e123aaac2580ce80,weightsFor 4 4 7 0xa9206a920692064819206481aa9206481920648192064819206481920632daaa7ad854e848e123aaac2580ce80 0x82a140b1c048d03448163c0b100009034500014000800050243800140004000500010001c000e0002000100008000e0002), by decide +kernel⟩
theorem t269 : Pass go 3 10 47 := ⟨(0xaa800000000000,weightsFor 3 10 47 0xaa800000000000 0x2170a048682a3c17220912), by decide +kernel⟩
theorem t153 : Pass go 1 12 13 := ⟨(0x2065a481aad26481a065819606581960658196065819648192064819206481920648181960658196a84a612984a612984a612984a6819e000,weightsFor 1 12 13 0x2065a481aad26481a065819606581960658196065819648192064819206481920648181960658196a84a612984a612984a612984a6819e000 0x20482014480a100d120a06030201a0809040682), by decide +kernel⟩
theorem t179 : Pass go 3 3 7 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80,weightsFor 3 3 7 0xa9206a920692064819206481aa92064819206481920648192064819206481aaa854e848e123aaa80ce80 0x2000501c10201c00120608000100020000e000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t401 : Pass go 4 38 47 := ⟨(0xa03780de037800000000000,weightsFor 4 38 47 0xa03780de037800000000000 0x43030131f), by decide +kernel⟩
theorem t328 : Pass go 4 4 38 := ⟨(0x142435090c243090c0674907241c0674000000000,weightsFor 4 4 38 0x142435090c243090c0674907241c0674000000000 0x40918071b034e80c34113c0291), by decide +kernel⟩
theorem t204 : Pass go 3 6 11 := ⟨(0x81b69206a920681b606d81b606d81b606d81b606d920648192064819206481920606d81b606daaa4edaa129a06da800,weightsFor 3 6 11 0x81b69206a920681b606d81b606d81b606d81b606d920648192064819206481920606d81b606daaa4edaa129a06da800 0x2000302820001409080002000100010000400020001000080006000200010000800040002), by decide +kernel⟩
theorem t133 : Pass go 1 10 20 := ⟨(0x49c3092c9c3424b092c24b092c9c3270c9c3270c9c3092c9c3270d782d4907241c90740c7031c24f093c24f093c24f00000,weightsFor 1 10 20 0x49c3092c9c3424b092c24b092c9c3270c9c3270c9c3092c9c3270d782d4907241c90740c7031c24f093c24f093c24f00000 0x4070403040203000080c080488), by decide +kernel⟩
theorem t220 : Pass go 3 6 51 := ⟨(0x8000000000000,weightsFor 3 6 51 0x8000000000000 0x2188c), by decide +kernel⟩
theorem t31 : Pass go 0 4 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903184c243090c063018c243090c063090c243090d4063018d604c06340d3034d0,weightsFor 0 4 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903184c243090c063018c243090c063090c243090d4063018d604c06340d3034d0 0x4000005820001000080004000200010000800040000), by decide +kernel⟩
theorem t90 : Pass go 1 3 35 := ⟨(0xa121a84861218486121aaa121a800000000,weightsFor 1 3 35 0xa121a84861218486121aaa121a800000000 0x80004000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t451 : Pass go 10 24 47 := ⟨(0xaa800000000000,weightsFor 10 24 47 0xaa800000000000 0x315988a9345282285a0ca1), by decide +kernel⟩
theorem t172 : Pass go 1 47 47 := ⟨(0x8186121a800000000000,weightsFor 1 47 47 0x8186121a800000000000 0x8061003100204), by decide +kernel⟩
theorem t29 : Pass go 0 3 50 := ⟨(0x14000000000000,weightsFor 0 3 50 0x14000000000000 0x400000002), by decide +kernel⟩
theorem t453 : Pass go 10 24 51 := ⟨(0x8000000000000,weightsFor 10 24 51 0x8000000000000 0x3179d), by decide +kernel⟩
theorem t260 : Pass go 3 10 23 := ⟨(0xaaaaaaaaa920e483920e483920e483920e483a800000,weightsFor 3 10 23 0xaaaaaaaaa920e483920e483920e483920e483a800000 0x209090443018240f120a88040700e14120c0484054401c140c0a0406044501a20140c0a0203c400e1804160502), by decide +kernel⟩
theorem t279 : Pass go 3 13 37 := ⟨(0x2aaaaa48380cea000000000,weightsFor 3 13 37 0x2aaaaa48380cea000000000 0x2070705040382818120a08060701814140c088504848281811120686), by decide +kernel⟩
theorem t193 : Pass go 3 4 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400,weightsFor 3 4 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542a74247091c247091c24754067400 0x8241c06160589024601820000a070302c6028180d0e00050382812141404000203010000813040002), by decide +kernel⟩
theorem t396 : Pass go 4 36 46 := ⟨(0x15259c967400000000000,weightsFor 4 36 46 0x15259c967400000000000 0x1190906054112e0f23), by decide +kernel⟩
theorem t278 : Pass go 3 13 36 := ⟨(0x5258c963258d4963258d490755000000000,weightsFor 3 13 36 0x5258c963258d4963258d490755000000000 0x40b0a0784034400e080e0e0a0604c501c1c0e0c0384), by decide +kernel⟩
theorem t235 : Pass go 3 7 35 := ⟨(0xaaaaaaaa800000000,weightsFor 3 7 35 0xaaaaaaaa800000000 0x20005024281a20091c0006028300008140c000202430281400040002000200008000e0002), by decide +kernel⟩
theorem t120 : Pass go 1 8 22 := ⟨(0x155555271d540c75241d241c907241c0c7031c0c75400000,weightsFor 1 8 22 0x155555271d540c75241d241c907241c0c7031c0c75400000 0x20003034101a0c0004000200010000800040002034100008000406080001000080c06000200010000800040002), by decide +kernel⟩
theorem t186 : Pass go 3 3 38 := ⟨(0x142435090c243090c0674907241c0674000000000,weightsFor 3 3 38 0x142435090c243090c0674907241c0674000000000 0x40c12040d070600e301c140410), by decide +kernel⟩
theorem t316 : Pass go 3 38 50 := ⟨(0x14000000000000,weightsFor 3 38 50 0x14000000000000 0x450280311), by decide +kernel⟩
theorem t132 : Pass go 1 10 14 := ⟨(0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3554253094c253094c2534000,weightsFor 1 10 14 0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c3554253094c253094c2534000 0x40b0c020e01448082404160384014380018080a0207), by decide +kernel⟩
theorem t196 : Pass go 3 4 35 := ⟨(0xa03180c6031848612180c6031aa031a121a800000000,weightsFor 3 4 35 0xa03180c6031848612180c6031aa031a121a800000000 0x1000501220081a0808034100040000a0006), by decide +kernel⟩
theorem t146 : Pass go 1 11 43 := ⟨(0x8186aab4ba80000000000,weightsFor 1 11 43 0x8186aab4ba80000000000 0x8001c0c0e0409000100a180d0e0002), by decide +kernel⟩
theorem t9 : Pass go 0 1 3 := ⟨(0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa063a8,weightsFor 0 1 3 0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa063a8 0x2000000010000800040000000000000000000000000000000000000000000000000000000), by decide +kernel⟩
theorem t310 : Pass go 3 36 50 := ⟨(0x14000000000000,weightsFor 3 36 50 0x14000000000000 0x41916048f), by decide +kernel⟩
theorem t7 : Pass go 0 1 1 := ⟨(0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa,weightsFor 0 1 1 0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa 0x80000000400000000000000000000000000000000000000), by decide +kernel⟩
theorem t150 : Pass go 1 11 49 := ⟨(0x2a000000000000,weightsFor 1 11 49 0x2a000000000000 0x81414050e0207), by decide +kernel⟩
theorem t76 : Pass go 1 2 38 := ⟨(0x142435090c243090c07f4907241c07f4000000000,weightsFor 1 2 38 0x142435090c243090c07f4907241c07f4000000000 0x40006000200010000800040002), by decide +kernel⟩
theorem t95 : Pass go 1 3 51 := ⟨(0x8000000000000,weightsFor 1 3 51 0x8000000000000 0x20003), by decide +kernel⟩
theorem t452 : Pass go 10 24 48 := ⟨(0x55a1d000000000000,weightsFor 10 24 48 0x55a1d000000000000 0xc5c722d3d162a), by decide +kernel⟩
theorem t400 : Pass go 4 38 42 := ⟨(0x15242d4247091c073243c0000000000,weightsFor 4 38 42 0x15242d4247091c073243c0000000000 0x3031a144d0b89433423aa4), by decide +kernel⟩
theorem t223 : Pass go 3 7 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9035550acd094c25355400,weightsFor 3 7 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9035550acd094c25355400 0x81e1c070e0b0b02048081c0c04068703038100c1406000202c50280c0c1400020343000080004048304c10000800040602), by decide +kernel⟩
theorem t438 : Pass go 10 20 34 := ⟨(0x1786c25b5096c25b096c25b271c9c7271c9c7425b271c52b400000000,weightsFor 10 20 34 0x1786c25b5096c25b096c25b271c9c7271c9c7425b271c52b400000000 0x30e8f06488ac7859420d91), by decide +kernel⟩
theorem t352 : Pass go 4 10 22 := ⟨(0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aac907241c64b0abc2af0abc00000,weightsFor 4 10 22 0x142ab0aac2ab42ab42ab542ab5550aac2ab241c9070aac907241c64b0abc2af0abc00000 0x20b06044681638080a060d01c281620132a088b028781424100e0308), by decide +kernel⟩
theorem t222 : Pass go 3 7 9 := ⟨(0x2a481ab086481a48192064819206aa48192064819206481920648192064819206aac67615ba12984a6aab08600,weightsFor 3 7 9 0x2a481ab086481a48192064819206aa48192064819206481920648192064819206aac67615ba12984a6aab08600 0x20004028101e08090a0604000101a0c00040b02000101408000405020001000080004000200010000800040002), by decide +kernel⟩
theorem t194 : Pass go 3 4 13 := ⟨(0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000,weightsFor 3 4 13 0x280c603180c6a03180c6481920648180c6aa481920603180c6481920603192064819206a03180c6123848e031848e123848ea000 0x103c501a24051a060202060101409060002020501a0801040683), by decide +kernel⟩
theorem t238 : Pass go 3 7 38 := ⟨(0x155554907241c9074000000000,weightsFor 3 7 38 0x155554907241c9074000000000 0x8222405160915010780c4c04180406014401c2c0414038b), by decide +kernel⟩
theorem t309 : Pass go 3 36 46 := ⟨(0x15259c967400000000000,weightsFor 3 36 46 0x15259c967400000000000 0x10bc6026380e1a0814), by decide +kernel⟩
theorem t300 : Pass go 3 35 42 := ⟨(0x1540674247019c06740000000000,weightsFor 3 35 42 0x1540674247019c06740000000000 0x4141e020a0309030580a1c018e), by decide +kernel⟩
theorem t97 : Pass go 1 4 7 := ⟨(0x81969206a9206819606581960658196065819606592064819206481920648192060658196065aaa4e5a848e123a065aaa06780,weightsFor 1 4 7 0x81969206a9206819606581960658196065819606592064819206481920648192060658196065aaa4e5a848e123a065aaa06780 0x800140c120008030480008000c0006000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t84 : Pass go 1 3 9 := ⟨(0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa123848e123848eaaa00,weightsFor 1 3 9 0x2a481aa481a48192064819206aa48192064819206481920648192064819206aaa123848e123848eaaa00 0x80000000400020001000080004000200010000c00060002000100008000400020001000000004000000010000800000000), by decide +kernel⟩
theorem t57 : Pass go 1 1 4 := ⟨(0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540c7031d0,weightsFor 1 1 4 0x5090c9034243090c243090c903240c903240d090d4903240c903240c903240c903240c903240c243090c243090c243090c243090c243090d55540c7031d0 0x800080d040002000100008000400020001000080004000200000000000040000), by decide +kernel⟩
theorem t79 : Pass go 1 3 3 := ⟨(0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa069a8,weightsFor 1 3 3 0xa12192068486121848612192064819206481a121a9206481920648192064819206481920648184861218486121848612184861218486121aaaaa069a8 0x2000000010000800040003000100008000000020001000080000000000010000000000000), by decide +kernel⟩
theorem t244 : Pass go 3 7 50 := ⟨(0x14000000000000,weightsFor 3 7 50 0x14000000000000 0x41f12018a), by decide +kernel⟩
theorem t54 : Pass go 1 1 1 := ⟨(0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa,weightsFor 1 1 1 0x20618486481a12184861218486061818606181860618186061818648192064819206481920648181860618186121848612184861218486121848612184868186aad0681860618186aa 0x80004000400020000800040000000000000000000000000), by decide +kernel⟩
theorem t75 : Pass go 1 2 36 := ⟨(0x525ec97b25ed481c97b25ed490755000000000,weightsFor 1 2 36 0x525ec97b25ed481c97b25ed490755000000000 0x200000001000080004000200010000800040002), by decide +kernel⟩
theorem t301 : Pass go 3 35 50 := ⟨(0x14000000000000,weightsFor 3 35 50 0x14000000000000 0x408140202), by decide +kernel⟩
theorem t78 : Pass go 1 2 51 := ⟨(0x8000000000000,weightsFor 1 2 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t450 : Pass go 10 24 42 := ⟨(0x1272d683272d5a4d693272d693273c0000000000,weightsFor 10 24 42 0x1272d683272d5a4d693272d693273c0000000000 0x62729131c), by decide +kernel⟩
theorem t261 : Pass go 3 10 24 := ⟨(0x555555555241c907241c907241c907241c907241d000000,weightsFor 3 10 24 0x555555555241c907241c907241c907241c907241d000000 0x83238162c0911040782c440e22058c054680e24131e060903c481a2c0d240908048481228111e0211), by decide +kernel⟩
theorem t338 : Pass go 4 7 22 := ⟨(0x155555277d540df5241d241c907241c0df037c0df5400000,weightsFor 4 7 22 0x155555277d540df5241d241c907241c0df037c0df5400000 0x20608018780e3c0812038b048901e180912040f0284812240d0a048f0244822100812040c04428141c0a040603), by decide +kernel⟩
theorem t395 : Pass go 4 36 42 := ⟨(0x15259d5213259c96740000000000,weightsFor 4 36 42 0x15259d5213259c96740000000000 0x4331c131a078a8485c323c0610), by decide +kernel⟩
theorem t288 : Pass go 3 14 36 := ⟨(0x5258c963258d4963258d490755000000000,weightsFor 3 14 36 0x5258c963258d4963258d490755000000000 0x40e0e090b054580810181e0a09048302e2c18100406), by decide +kernel⟩
theorem t185 : Pass go 3 3 36 := ⟨(0x5258c963258d481c963258d490755000000000,weightsFor 3 3 36 0x5258c963258d481c963258d490755000000000 0x2000602c402618110e0c85064281e1c180a0002), by decide +kernel⟩
theorem t422 : Pass go 10 12 37 := ⟨(0x2cadb1ceb1cecadad2ebf7ad2eb1ce48380fe8bc6000000000,weightsFor 10 12 37 0x2cadb1ceb1cecadad2ebf7ad2eb1ce48380fe8bc6000000000 0x10c888242c25260b12), by decide +kernel⟩
theorem t334 : Pass go 4 7 14 := ⟨(0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db0acd094c2534000,weightsFor 4 7 14 0x1036d240d5240d036c0db036c0db036c0db036c0db240c903240c903240c903240c0db036c0db5549db0acd094c2534000 0x2030a034d00a340c26020401c900a440a1e0489000381228001c028a), by decide +kernel⟩
theorem t91 : Pass go 1 3 36 := ⟨(0x555481d481d490755000000000,weightsFor 1 3 36 0x555481d481d490755000000000 0x2000303410101c0c0c06070283800140d0e000500020000800040002), by decide +kernel⟩
theorem t291 : Pass go 3 14 45 := ⟨(0x280c603380cea00000000000,weightsFor 3 14 45 0x280c603380cea00000000000 0x1084882c3c0c240608), by decide +kernel⟩
theorem t270 : Pass go 3 10 49 := ⟨(0x2a000000000000,weightsFor 3 10 49 0x2a000000000000 0x836481a220911), by decide +kernel⟩
theorem t218 : Pass go 3 6 47 := ⟨(0x81b6a800000000000,weightsFor 3 6 47 0x81b6a800000000000 0x103c4812301c12028b), by decide +kernel⟩
theorem t86 : Pass go 1 3 11 := ⟨(0xa9206a920692064819206481aa92064819206481920648192064819206481aa848e123848e123848e123aa800,weightsFor 1 3 11 0xa9206a920692064819206481aa92064819206481920648192064819206481aa848e123848e123848e123aa800 0x8000c0004000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t92 : Pass go 1 3 38 := ⟨(0x142435090c243090c2434907241c9074000000000,weightsFor 1 3 38 0x142435090c243090c2434907241c9074000000000 0x4000c030902438162806140007), by decide +kernel⟩
theorem t201 : Pass go 3 6 8 := ⟨(0x40db01ac06b01ad406b01ac0db036c0db01ac0db036c0db036c903240c06b01ac903240c06b036c0db036d406b01ad276c06b5094d036c06b01bd406f00,weightsFor 3 6 8 0x40db01ac06b01ad406b01ac0db036c0db01ac0db036c0db036c903240c06b01ac903240c06b036c0db036d406b01ad276c06b5094d036c06b01bd406f00 0x8000407080002000200018000c000200018000800040003), by decide +kernel⟩
theorem t50 : Pass go 0 14 24 := ⟨(0x5018c063018c24b092c063018d271c9c7018d031c0c7031d241c063018c907241c063031c0c7031c24f000000,weightsFor 0 14 24 0x5018c063018c24b092c063018d271c9c7018d031c0c7031d241c063018c907241c063031c0c7031c24f000000 0x2000201010060804040386), by decide +kernel⟩
theorem t37 : Pass go 0 4 36 := ⟨(0x5258c963258d481c963258d490755000000000,weightsFor 0 4 36 0x5258c963258d481c963258d490755000000000 0x200000001000080004000200010000800040002), by decide +kernel⟩
theorem t28 : Pass go 0 3 38 := ⟨(0x142435090c243090c0674907241c0674000000000,weightsFor 0 3 38 0x142435090c243090c0674907241c0674000000000 0x40000000200010000800040002), by decide +kernel⟩
theorem t64 : Pass go 1 1 51 := ⟨(0x8000000000000,weightsFor 1 1 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t447 : Pass go 10 22 51 := ⟨(0x8000000000000,weightsFor 10 22 51 0x8000000000000 0x3108c), by decide +kernel⟩
theorem t417 : Pass go 10 12 14 := ⟨(0x1407b01ec07b569301ec07b240c903240c07b5452b240c90301ec07b240c90301ec903132c4cb501ec07b428b01ec28b0a2c28b4000,weightsFor 10 12 14 0x1407b01ec07b569301ec07b240c903240c07b5452b240c90301ec07b240c90301ec903132c4cb501ec07b428b01ec28b0a2c28b4000 0x43c1c2897080884064131e080c03c883424111c060a), by decide +kernel⟩
theorem t437 : Pass go 10 20 31 := ⟨(0xa12da38184b612d84b612d938e4e3938e381a12da29597c65f197f638180000000,weightsFor 10 20 31 0xa12da38184b612d84b612d938e4e3938e381a12da29597c65f197f638180000000 0x2609105448243413340889), by decide +kernel⟩
theorem t234 : Pass go 3 7 24 := ⟨(0x555555555241c907241c907241c907241c907241d000000,weightsFor 3 7 24 0x555555555241c907241c907241c907241c907241d000000 0x8223804280995010880e441826070a014501a24041c020a028481420082a050b02840001c04240394), by decide +kernel⟩
theorem t336 : Pass go 4 7 20 := ⟨(0x49db49db549db49db276c9db276c9db276c9db276d54907241c90740df037d50add00000,weightsFor 4 7 20 0x49db49db549db49db276c9db276c9db276c9db276d54907241c90740df037d50add00000 0x818101214038903cc810180a1c040b024680014100a040602c48141411060402), by decide +kernel⟩
theorem t156 : Pass go 1 12 23 := ⟨(0xaaa967a59e967a9b26a187a187a920e483920e483920e187861e187861e187800000,weightsFor 1 12 23 0xaaa967a59e967a9b26a187a187a920e483920e483920e187861e187861e187800000 0x20684014481618060c0284018400e20140a080b01820100807140706), by decide +kernel⟩
theorem t390 : Pass go 4 36 36 := ⟨(0x5258c963258d484c963258d491355000000000,weightsFor 4 36 36 0x5258c963258d484c963258d491355000000000 0x20b060505026480b10058d01c281420060c0302), by decide +kernel⟩
theorem t118 : Pass go 1 8 20 := ⟨(0x49c349c3549c349c3270c9c3270c9c3270c9c3270d54907241c90740c7031d5500000,weightsFor 1 8 20 0x49c349c3549c349c3270c9c3270c9c3270c9c3270d54907241c90740c7031d5500000 0x1000181a0c0d0600020001000080d080b820001000080004068200010000800040002), by decide +kernel⟩
theorem t104 : Pass go 1 4 14 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9034247091c247091c247091c247091c2474000,weightsFor 1 4 14 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c9034247091c247091c247091c247091c2474000 0x200060145810200614030b0241018200618058600020000805100007), by decide +kernel⟩
theorem t321 : Pass go 4 4 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903192c243090c063018c243090c063090c243090d4063018d612c063410b042d0,weightsFor 4 4 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903192c243090c063018c243090c063090c243090d4063018d612c063410b042d0 0x412040a0a0343000100004048500010000800040003), by decide +kernel⟩
theorem t248 : Pass go 3 9 14 := ⟨(0x14063018c063582b018c063240c903240c0635636b240c903018c063240c903018c903240c903635f018c06362d3018c253094c2534000,weightsFor 3 9 14 0x14063018c063582b018c063240c903240c0635636b240c903018c063240c903018c903240c903635f018c06362d3018c253094c2534000 0x2040d00c2008280416030401c18082c0d0a0202), by decide +kernel⟩
theorem t189 : Pass go 3 4 4 := ⟨(0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635042d0,weightsFor 3 4 4 0x5018c063018c243090c063018c903240c903018d090d4903240c063018c903240c063240c903240c243090c063018c243090c063090c243090d4063018d40635042d0 0x10003826240e1600020001000080006000200010000800040002), by decide +kernel⟩
theorem t71 : Pass go 1 2 10 := ⟨(0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542bf4247091c247091c2475407f400,weightsFor 1 2 10 0x15240d5240d240c903240c90355240c903240c903240c903240c903240c903542bf4247091c247091c2475407f400 0x800000004000200010000800040002000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t137 : Pass go 1 10 47 := ⟨(0x8186a800000000000,weightsFor 1 10 47 0x8186a800000000000 0x10444808300d1c020a), by decide +kernel⟩
theorem t60 : Pass go 1 1 11 := ⟨(0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa848e123848e123848e123a061a800,weightsFor 1 1 11 0x81869206a9206818606181860618186061818606192064819206481920648192060618186061aa848e123848e123848e123a061a800 0x20000000100008000400020001000080004000200010000800040002), by decide +kernel⟩
theorem t342 : Pass go 4 7 45 := ⟨(0x206da481ab08600000000000,weightsFor 4 7 45 0x206da481ab08600000000000 0x101c280820050a028f), by decide +kernel⟩
theorem t27 : Pass go 0 3 36 := ⟨(0x5258c963258d481c963258d490755000000000,weightsFor 0 3 36 0x5258c963258d481c963258d490755000000000 0x200000001000080004000200010000800040002), by decide +kernel⟩
theorem t15 : Pass go 0 1 14 := ⟨(0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34247091c247091c247091c247091c2474000,weightsFor 0 1 14 0x1030d240d5687240d687030c0c3030c0c3030c0c3030c0c3240c903240c903240c903240c0c3030c0c34247091c247091c247091c247091c2474000 0x40000000200010000800040002), by decide +kernel⟩
theorem t6 : Pass go 0 0 51 := ⟨(0x8000000000000,weightsFor 0 0 51 0x8000000000000 0x20000), by decide +kernel⟩
theorem t440 : Pass go 10 20 51 := ⟨(0x8000000000000,weightsFor 10 20 51 0x8000000000000 0x30f0a), by decide +kernel⟩

def tree : SearchTree go :=
(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[checked t0,checked t1,checked t2,checked t3,checked t4,checked t5,checked t6]),(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[checked t7,checked t8,checked t9,checked t10,checked t11,checked t12,checked t13,checked t14,checked t15,checked t16,checked t17]),(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947800488,[checked t18,checked t19,checked t20,checked t21,checked t22,checked t23,checked t24,checked t25,checked t26,checked t27,checked t28,checked t29,checked t30]),(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242789746711535129580687342815330972343995139874596330418849085540176038474448,[checked t31,checked t32,checked t33,checked t34,checked t35,checked t36,checked t37,checked t38,checked t39,checked t40]),(3312420307446770454602329298127889530941151888173012487232882646342591373823977423218196272148658840025562624241591969953673207435101149631835342812160,[checked t41,checked t42,checked t43,checked t44,checked t45,checked t46,checked t47,checked t48]),(207021952319779447547461202504961883309648537082608082394524018125271963576167953933230692903061501679041646109170221177928172583348391116711991656448,[checked t49,checked t50,checked t51,checked t52]),(2251799813685248,[checked t53])]),(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[checked t54,checked t55,checked t56,checked t57,checked t58,checked t59,checked t60,checked t61,checked t62,checked t63,checked t64]),(17600270186546992848492475317484488498651139241130781888211609512895174803768097366043273137091231381795046859164831710712922391738134663447414492829121621852684,[checked t65,checked t66,checked t67,checked t68,checked t69,checked t70,checked t71,checked t72,checked t73,checked t74,checked t75,checked t76,checked t77,checked t78]),(31438180330729458835403531738771277422157542071856826975854398302692906402722228265368448894439837592513445439282916177684141544165613680229115304,[checked t79,checked t80,checked t81,checked t82,checked t83,checked t84,checked t85,checked t86,checked t87,checked t88,checked t89,checked t90,checked t91,checked t92,checked t93,checked t94,checked t95]),(64385393317333931694906433001003576160578646163162781646549807723915072312775123487474583335812787389467536259651412331897121882451176817105092752080,[checked t96,checked t97,checked t98,checked t99,checked t100,checked t101,checked t102,checked t103,checked t104,checked t105,checked t106,checked t107,checked t108,checked t109,checked t110]),(167233817205922486367613047451040932425411762985361252422879746895888775522990411058236505319859377083007446286735751599360,[checked t111,checked t112,checked t113,checked t114,checked t115,checked t116,checked t117,checked t118,checked t119,checked t120,checked t121,checked t122,checked t123,checked t124,checked t125,checked t126,checked t127,checked t128]),(197435635772154954350133496411316962894269936571896820499472775837337456573485216105587556962981137597072188300943970424995637873385516602446848,[checked t129,checked t130,checked t131,checked t132,checked t133,checked t134,checked t135,checked t136,checked t137,checked t138]),(350714734221034754130812437688045393517817129568276321241147106962206937365590386531602803604543251993751452685524690881627662336,[checked t139,checked t140,checked t141,checked t142,checked t143,checked t144,checked t145,checked t146,checked t147,checked t148,checked t149,checked t150,checked t151]),(13647725468819567246219596431580065730981108366777613709949137610925680984890955471448408545556776759276520721256706560000,[checked t152,checked t153,checked t154,checked t155,checked t156,checked t157,checked t158,checked t159,checked t160,checked t161,checked t162,checked t163,checked t164,checked t165]),(12339677705916291091012927096848098337859736677606350299997985705808733872407942373428474029835663612864688459656164961676504171404110341029888,[checked t166,checked t167,checked t168,checked t169,checked t170,checked t171]),(611658444491840878018560,[checked t172,checked t173,checked t174]),(2251799813685248,[checked t175])]),(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947802536,[(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947805608,[checked t176,checked t177,checked t178,checked t179,checked t180,checked t181,checked t182,checked t183,checked t184,checked t185,checked t186,checked t187,checked t188]),(4398780318509304127520868388262708990157969452979801357853721426955917382231272297782021119780865171780766403872261604098804406047008145749729753785723473902800,[checked t189,checked t190,checked t191,checked t192,checked t193,checked t194,checked t195,checked t196,checked t197,checked t198,checked t199,checked t200]),(669903612527972536406601779048126791757476248909977958534726288325313283274987304377170617135513652641401641478670395652288,[checked t201,checked t202,checked t203,checked t204,checked t205,checked t206,checked t207,checked t208,checked t209,checked t210,checked t211,checked t212,checked t213,checked t214,checked t215,checked t216,checked t217,checked t218,checked t219,checked t220]),(92480583898716334533340409605407128107287419874203481971141758467172019624787102983998715436944381568,[checked t221,checked t222,checked t223,checked t224,checked t225,checked t226,checked t227,checked t228,checked t229,checked t230,checked t231,checked t232,checked t233,checked t234,checked t235,checked t236,checked t237,checked t238,checked t239,checked t240,checked t241,checked t242,checked t243,checked t244,checked t245]),(41629354946222248029143998988774846349598392871661111748731067305674736290954464385885067513598203972580582432490474780918679993246123232517091637595227648,[checked t246,checked t247,checked t248,checked t249,checked t250,checked t251,checked t252,checked t253]),(794402166719941666403384961780935759972163695263848778230758936792869827789366199928321358738359304705358083072,[checked t254,checked t255,checked t256,checked t257,checked t258,checked t259,checked t260,checked t261,checked t262,checked t263,checked t264,checked t265,checked t266,checked t267,checked t268,checked t269,checked t270,checked t271,checked t272]),(26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485515969374075704248999548985344,[checked t273,checked t274,checked t275,checked t276,checked t277,checked t278,checked t279,checked t280,checked t281,checked t282,checked t283,checked t284]),(54219153498869750416977288053248397055097127727142550615781606011353693946707259331749003637370281509716875280264105063478935552,[checked t285,checked t286,checked t287,checked t288,checked t289,checked t290,checked t291,checked t292,checked t293,checked t294]),(59935455811938812376486792229741537837760705147699200,[checked t295,checked t296,checked t297,checked t298,checked t299,checked t300,checked t301,checked t302]),(1836395515985809212395180954140033989386174464,[checked t303,checked t304,checked t305,checked t306,checked t307,checked t308,checked t309,checked t310,checked t311]),(1839796196375331554554720786259339472603365507072,[checked t312,checked t313,checked t314,checked t315,checked t316,checked t317]),(5629499534213120,[checked t318,checked t319]),(2251799813685248,[checked t320])]),(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242796814099794243118005676005333944018058449810183832894681589979379735213776,[(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242807415182182913423983175790338401529153414713565086608430346638185280322768,[checked t321,checked t322,checked t323,checked t324,checked t325,checked t326,checked t327,checked t328,checked t329,checked t330]),(23017712858239183432420191996056980645278102820520887839899947909349497284963633976921163596873346694129817025623085637144505497973120,[checked t331,checked t332,checked t333,checked t334,checked t335,checked t336,checked t337,checked t338,checked t339,checked t340,checked t341,checked t342,checked t343,checked t344,checked t345,checked t346]),(794402166719941666403384961780935759972163695263848778230758936792869812476659688486090502886501970275788567552,[checked t347,checked t348,checked t349,checked t350,checked t351,checked t352,checked t353,checked t354,checked t355,checked t356,checked t357,checked t358,checked t359,checked t360,checked t361,checked t362,checked t363,checked t364,checked t365]),(108438306997739500833954576106496794110194316562689800334930165279539615189950042233439178981768563285279917873834331919095341056,[checked t366,checked t367,checked t368,checked t369,checked t370,checked t371,checked t372,checked t373,checked t374,checked t375,checked t376]),(54219153498869750416977288053248397055097127727142550615781606011353693946707259315692467094428232847811158123957284779173036032,[checked t377,checked t378,checked t379,checked t380,checked t381,checked t382,checked t383,checked t384,checked t385,checked t386]),(60508250665448056068296744412955704304208721417010634584199252966113280,[checked t387,checked t388,checked t389]),(1836395515985809212395180954140033989386174464,[checked t390,checked t391,checked t392,checked t393,checked t394,checked t395,checked t396,checked t397,checked t398]),(1839796196375331554554720786259339472603365507072,[checked t399,checked t400,checked t401,checked t402,checked t403,checked t404]),(5629499534213120,[checked t405,checked t406]),(2251799813685248,[checked t407])]),(3312420307446770454602329298127889530941151888173012487232882646342591373823977533646137820822787845923203143816455982044287107007445688817301882123264,[(3312420307446770454602329298127889530941151888173012487232882646342591373823981343410121249251661120320759209890917476885517841307882498037457625887744,[checked t408,checked t409,checked t410,checked t411,checked t412,checked t413,checked t414,checked t415]),(888586564575618427885667535368452280871134319449153625363827179856272332432030709457399231824845322925643861124242841400114806272000,[checked t416,checked t417,checked t418,checked t419,checked t420,checked t421,checked t422,checked t423,checked t424,checked t425,checked t426]),(179565943921862215080370182067390099660547809291257731092598779735398913506766873955736634387266873063649298328715835954763641602048,[checked t427,checked t428,checked t429,checked t430,checked t431,checked t432,checked t433,checked t434,checked t435]),(190471560584359337667373184121247242943358552906536409881167354130258064712440071426846270069055729247270280797485303595008,[checked t436,checked t437,checked t438,checked t439,checked t440]),(185045566415339229837255323463523148518502593585130101169628719006719506125745158263618495039080726710452224,[checked t441,checked t442,checked t443,checked t444,checked t445,checked t446,checked t447]),(12110452800564368922822211546325252594036815408286761047131692087054970637743475068987229040887877074944,[checked t448,checked t449,checked t450,checked t451,checked t452,checked t453]),(149333311931606368256,[checked t454,checked t455,checked t456,checked t457]),(2251799813685248,[checked t458])]),(207021952319779447548154369928492087024543140628643853320383127394115917719960573828384348230012908084801639716140773943188773817099885116258906750976,[(207021952319779447549194121063787392596885045947697509709171791297381848935649503671114831220440017693441630126596603091079675667727126115579279392768,[checked t459,checked t460,checked t461,checked t462]),(45925409385780379119765292408704127837452189815284581533482622763348965697825770526321674997672398337081344,[checked t463,checked t464,checked t465,checked t466,checked t467]),(84067308196508393738624153669337088,[checked t468]),(2251799813685248,[checked t469])]),(2251799813685248,[(2251799813685248,[checked t470])])])

theorem scan_pass : scan go tree = true := by decide +kernel

theorem table (A : Matrix) (hm : Minimal A) (hn : ∀ j, ren (A j) = A j) :
    ∃ n, go A n = true :=
  scan_sound go tree scan_pass A hm hn

end K563.Joint
end

section
namespace K563.Seven

theorem seven_thirteen (rest : Tail) : NoMixed 7 13 3 := by
  apply seven_normalize
  intro A hm hn
  obtain ⟨n, test⟩ := Joint.table A hm hn
  exact pass rest A (n >>> 30032) (Bool.and_eq_true_iff.mp test).2

end K563.Seven
end

/-! Continuations for the 76 exceptional matrices. -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K563.Tail
def s0 : Job := seedOf 0 120
def s1 : Job := seedOf 1 59
def s2 : Job := seedOf 2 29
def s3 : Job := seedOf 3 19
def s4 : Job := seedOf 4 391
def s5 : Job := seedOf 5 229
def s6 : Job := seedOf 6 214
def s7 : Job := seedOf 7 172
def s8 : Job := seedOf 8 164
def s9 : Job := seedOf 9 89
def s10 : Job := seedOf 10 37
def s11 : Job := seedOf 11 24
def s12 : Job := seedOf 12 11
def s13 : Job := seedOf 13 121
def s14 : Job := seedOf 14 143
def s15 : Job := seedOf 15 366
def s16 : Job := seedOf 16 87
def s17 : Job := seedOf 17 318
def s18 : Job := seedOf 18 125
def s19 : Job := seedOf 19 100
def s20 : Job := seedOf 20 72
def s21 : Job := seedOf 21 73
def s22 : Job := seedOf 22 69
def s23 : Job := seedOf 23 117
def s24 : Job := seedOf 24 190
def s25 : Job := seedOf 25 236
def s26 : Job := seedOf 26 79
def s27 : Job := seedOf 27 55
def s28 : Job := seedOf 28 32
def s29 : Job := seedOf 29 268
def s30 : Job := seedOf 30 148
def s31 : Job := seedOf 31 152
def s32 : Job := seedOf 32 295
def s33 : Job := seedOf 33 131
def s34 : Job := seedOf 34 220
def s35 : Job := seedOf 35 150
def s36 : Job := seedOf 36 355
def s37 : Job := seedOf 37 248
def s38 : Job := seedOf 38 186
def s39 : Job := seedOf 39 43
def s40 : Job := seedOf 40 50
def s41 : Job := seedOf 41 346
def s42 : Job := seedOf 42 202
def s43 : Job := seedOf 43 232
def s44 : Job := seedOf 44 240
def s45 : Job := seedOf 45 78
def s46 : Job := seedOf 46 165
def s47 : Job := seedOf 47 15
def s48 : Job := seedOf 48 108
def s49 : Job := seedOf 49 99
def s50 : Job := seedOf 50 95
def s51 : Job := seedOf 51 106
def s52 : Job := seedOf 52 35
def s53 : Job := seedOf 53 48
def s54 : Job := seedOf 54 64
def s55 : Job := seedOf 55 97
def s56 : Job := seedOf 56 225
def s57 : Job := seedOf 57 137
def s58 : Job := seedOf 58 183
def s59 : Job := seedOf 59 342
def s60 : Job := seedOf 60 145
def s61 : Job := seedOf 61 33
def s62 : Job := seedOf 62 40
def s63 : Job := seedOf 63 128
def s64 : Job := seedOf 64 294
def s65 : Job := seedOf 65 86
def s66 : Job := seedOf 66 111
def s67 : Job := seedOf 67 142
def s68 : Job := seedOf 68 121
def s69 : Job := seedOf 69 169
def s70 : Job := seedOf 70 86
def s71 : Job := seedOf 71 84
def s72 : Job := seedOf 72 24
def s73 : Job := seedOf 73 62
def s74 : Job := seedOf 74 83
def s75 : Job := seedOf 75 263

theorem p74_9 : Works s74 100 1 := segment (expandRows 74 83 100 1 0x80500f80a80a80f80500a80a80a80a80500f80a80a80f80501080981281280981081281281281281080981281280981081380c00c01380c00c00c00c00c00c00980b80b80d80b80980b80d80b80b80f00d80d80f00980980b80d80b80b80980d80b80d80d80980f00b80b80f00f00b80b80f00980d80d80b80d80980b80b80d80b80980f00b80b80f00980d80d80b80d80980b80b80d80b809807807a3600701fa3621281f80680701fa3601f806a36212a3601f80723621280681f81f806a12a3600701fa3600980f00d80d80f00b80b80d80b80980b80d80b80b80980980f00d80d80f00b80b80d80b80980b80d80b80b809807807a12a3601f806a3600701f81f80723600681fa36212a12a3600681fa3601f80700681fa12a3601f80723601080981281280981081281281281281080981281280981080f80a80a80f80a80a80a80a80f80a80a80f81380c00c01380c00c00c00c00c00c00980b80b80d80b80980b80d80b80b80f00d80d80f00980980b80d80b80b80980d80b80d80d80980f00b80b80f00c00c00c00c00c00c01380c00c01380c00c00c00c00c00c01380c00c013807807807807c90) (by decide +kernel)
theorem p52_4 : Works s52 182 44 := segment (expandRows 52 35 182 44 0x100e01700a01601600f0150131f82284503b0b01202403b060090168460c60dc1a0350c60d01b8350c60dc1a0350600d41a84c0b8138270430861181d8240601181683b0600902302d) (by decide +kernel)
theorem p54_0 : Works s54 0 55 := segment (expandRows 54 64 0 55 0x20d80d02e06a12c1b02e0340d42582806a0d42d82b09612c2d83c0780981c83c0600d41e03006a0981803004c0cc1c83506a0cc1f03c0380bc1a82f06a0f01a83504a070128340680d01a03d) (by decide +kernel)
theorem p32_0 : Works s32 0 55 := segment (expandRows 32 295 0 55 0x206c1302706a0d41403507a0bc1001b04e0981a8350520881103b06807413829044088148220440d41a82806a0f41782003609c1303506a0a4110220760d00e8270760d00e8270760d00e827) (by decide +kernel)
theorem p3_5 : Works s3 157 16 := segment (expandRows 3 19 157 16 0x10cd108330668840240240240240240240280240240240240240253141482905202402402402402402402802402402402402402531404804804804804804805004804804804804804a6287c0f81f01487c) (by decide +kernel)
theorem p28_2 : Works s28 60 3 := segment (expandRows 28 32 60 3 0x201c0320220228d804002e02e03a06202002802801e0204740380640440440400740c40500500811b005c05c03c0408e80700c808808a3601000b80b80e80801880a00a00780811d) (by decide +kernel)
theorem p56_2 : Works s56 65 1 := segment (expandRows 56 225 65 1 0x80480800780480780c80a00c80a00a00a00a00a01881880a00a00c80a00c80a00a00a00800780480780480a00a01881880a00a00a00a00a00a00580700700581881881881880580700700580400580700700580a00a00a00a005807007005c8d) (by decide +kernel)
theorem p33_2 : Works s33 110 35 := segment (expandRows 33 131 110 35 0x2064160370480640801d04c08c1601d04a09c1b82604a1181202304e118070190580dc120190200741302305807412827) (by decide +kernel)
theorem p56_1 : Works s56 55 10 := segment (expandRows 56 225 55 10 0x4268440881340f02c0580781602c) (by decide +kernel)
theorem p51_2 : Works s51 110 7 := segment (expandRows 51 106 110 7 0x20500a01c02a0780c01c) (by decide +kernel)

theorem p55_39 : Works s55 211 55 := segment (expandRows 55 97 211 55 0x21a03407d06e1a03188d11a18c3408d0c62343187d11a2349692d06e18c3192d00008440881102204408761de234468811de1d84688d102234468761de2044688d1de1d8408761de23446876) (by decide +kernel)
theorem p73_0 : Works s73 0 55 := segment (expandRows 73 62 0 55 0x20e8358360781182483c09e0ec1d03b0700d82483a0d61181b06b0781242303c09e0ec1d03b0f80ec1d87c0760ec1d83b0760ec1f03007c0c01f03e04e0d81c8300600d81c81e03c0780f01b) (by decide +kernel)
theorem p47_4 : Works s47 196 55 := segment (expandRows 47 15 196 55 0x207816818042094128210740c4100250740641482b0560a41582b05a0a4250290940a41982e0a80f42502e07a0bc1485407a0cc1704a07a0bc170380620f0188570623d4200310783d41d843) (by decide +kernel)
theorem p46_0 : Works s46 0 55 := segment (expandRows 46 165 0 55 0x207c148520420b0208600720881604504c0a81584307e0f0190330880a01f03208e0f8200340760fc1383c04e0b81904806e0fc138420300c4110250660a41c82b05a0940e82605c0e413022) (by decide +kernel)
theorem p46_2 : Works s46 110 52 := segment (expandRows 46 165 110 52 0x10780a81801b05a0a4128300400541103404a0cc22026058104120240a60901682806e0ac1103309a0c81484005c0fc1a03e0620b41a02d0800c80f8290a4084160410c00e41102c) (by decide +kernel)
theorem p54_6 : Works s54 266 44 := segment (expandRows 54 64 266 44 0x10600c41b83107e0c01b8310620fc130310620ac3b00700a80a80c00a80a80c56007e0fc3b0160480c00b01e0520980f01904a0801202904a05c1283004c0801281802c09018019) (by decide +kernel)
theorem p58_1 : Works s58 55 39 := segment (expandRows 58 183 55 39 0x21e01503406013c1b83305013c1b8330500d01a02106a0cc180320540981383808e0b01784f06e0cc1404f06e0cc140340680843c02a) (by decide +kernel)
theorem p49_0 : Works s49 0 45 := segment (expandRows 49 99 0 45 0x80c0280700a01b0380701503f05c0c01382507e0b81802904c09c1282904c0a8178300720e01c02a07e0b81802704a0fc17030052098138250520981502f) (by decide +kernel)
theorem p28_12 : Works s28 188 5 := segment (expandRows 28 32 188 5 0x80900700c80b00c80b23280400980980980900c0050050080080b209612c2580700c80c80900b00b23280400980980980900c0050050080080b2) (by decide +kernel)
theorem p40_1 : Works s40 55 16 := segment (expandRows 40 50 55 16 0x102c054120320320cc0f03002a0bc208390580d813020) (by decide +kernel)
theorem p72_5 : Works s72 275 9 := segment (expandRows 72 24 275 9 0x8340760ec150440481101203a) (by decide +kernel)

theorem p55_40 : Works s55 266 55 := segment (expandRows 55 97 266 55 0x218c468680c6234468630fa0dc340680fa4b49688d11a0dc968000c618c3408d0c618c4686811a18c468630d01a01b87d0d018c4686311a1a0468630c62341b8630c60009687d11a2349692d) (by decide +kernel)
theorem p54_5 : Works s54 211 55 := segment (expandRows 54 64 211 55 0x20781282002c078148260480941481704a0c01002604a0601102204a0ac110240520881202904a0801b82b0520a41b812044088150b41681585a04e1562d0270ab0ac2ac5583807e0d81e845) (by decide +kernel)
theorem p66_2 : Works s66 77 55 := segment (expandRows 66 111 77 55 0x213c1f03909e0781784e05e0b01602a0760a41483e09e0e42781e05e1381784f07c13c1c83e09e13c1c85a0520a41b01e05e0bc2701e05e0bc270290520d81c8200400802d03904c1142a054) (by decide +kernel)
theorem p70_1 : Works s70 55 55 := segment (expandRows 70 86 55 55 0x210c150480580981883005c0601703a0600d41604805416c240280840981b0310860c00c8300741481a02404a0b8200450d20cc198300660c81a034038110048340381101a0280b40981d038) (by decide +kernel)
theorem p28_7 : Works s28 101 38 := segment (expandRows 28 32 101 38 0x41882d05a0601882d05a0601683706e0cc198370421101c83906e110108390720cc1c8390ec0cc1c8390ec0e8258700640c82580700c80c80900b00b00400980980c0098090050052328080080b2) (by decide +kernel)
theorem p11_0 : Works s11 0 55 := segment (expandRows 11 24 0 55 0x208c1182303208c1182304608c1182304608c0d82505c0b81281b05c0b81702e09c0b81704e0360941702e04a06c1702e05c0b82702e05c1380d82505c0b81281b05c0b81702e09c0b81704e) (by decide +kernel)
theorem p62_3 : Works s62 119 16 := segment (expandRows 62 40 119 16 0x10560f01f83f04009010024070244488520a403203201c06206201a01a01e01a01a01e01a03601a01a03603401a03606201a03606203601a01a01a03603403601a06203601a06206206201c01c05841082) (by decide +kernel)
theorem p15_7 : Works s15 87 1 := segment (expandRows 15 366 87 1 0x80500880880880880880e00600600880e00600600880600600e00880600600e00500a80a80500880880880880880e00600600880e00600600880600600e00880600600e00500a80aa3a23a21c21c0558821361600a80a80a80a847) (by decide +kernel)
theorem p63_2 : Works s63 110 22 := segment (expandRows 63 128 110 22 0x43b8770fa1f41502a0540a83e82a0541f41502a0e81d03a02704e1d013827) (by decide +kernel)
theorem p14_0 : Works s14 0 13 := segment (expandRows 14 143 0 13 0x8170360e01c0380700901c0380700e012019) (by decide +kernel)
theorem p54_7 : Works s54 310 4 := segment (expandRows 54 64 310 4 0x10600c01300700a80a80c00a80a80c560) (by decide +kernel)

theorem p74_5 : Works s74 42 1 := segment (expandRows 74 83 42 1 0x80d80d00d80d00d00d00c00781201200781201201080b80b80b80b80601000981001681381681400d80981380d80b81701701400e00b80e00700800800580580700880881000981401680d81001681380980d81380b81401700e01700b80e00700800800700580880580880700b80b80700722025c23b28d9368a488e75a31bad9148fc98e8c4b6e3ea2822522538d9608b28be8bea4e37221a21cd8) (by decide +kernel)
theorem p21_1 : Works s21 55 55 := segment (expandRows 21 73 55 55 0x21582b0370ac158ae0340660cc110220680cc1982006e0dc2082006e0dc2081602c0941281e03c0a4148290520d014829068100200400805701102206c0f01e06806c0f01e06806c1a01e03c) (by decide +kernel)
theorem p74_7 : Works s74 47 12 := segment (expandRows 74 83 47 12 0x4340350c20d03403006a1841683506a01e01e01c03203203c01603203202601e03205c02605a03203003603001e03202605a05c03203003603001602602601a8d08d0ae6594038ae86e3a483982ca6272c38e8c0646a079ba2ce2e53c) (by decide +kernel)
theorem p55_9 : Works s55 30 30 := segment (expandRows 55 97 30 30 0x42304611a24023046120234480461201184088d11a1d87788d08c2402309011a240230461201d823046) (by decide +kernel)
theorem p56_0 : Works s56 0 55 := segment (expandRows 56 225 0 55 0x20b0160260580b2260260b01602482704e1242c0270b009c268440881340d8240600c01201e06c0d80f03603c0d80f01e0580b00f02c0580b0160260580b2260260480c0180240320640c018) (by decide +kernel)
theorem p31_0 : Works s31 0 55 := segment (expandRows 31 152 0 55 0x20d8150350620b01081f0640c81a03605e0b8180310520881282004c0b81282c04c0ac1282c04c07c190320680d81782e0600c41482204a0801302e06c0b8180220640a01403605c0c011032) (by decide +kernel)
theorem p52_0 : Works s52 0 55 := segment (expandRows 52 35 0 55 0x20d41a84c0e80dc1b82506a0a81282506a0a81283202e05c0c0330ee0841082b04a0d41282a0400800601d0260941a8250540301002003a04c3b8210420ac0e81303a04c1003202e05c19818) (by decide +kernel)
theorem p55_34 : Works s55 187 18 := segment (expandRows 55 97 187 18 0x44809011a1184804612023423090120118408ef0ec234468ef) (by decide +kernel)
theorem p62_11 : Works s62 329 42 := segment (expandRows 62 40 329 42 0x4120240300601002704e0601182004e09c1181805c0d01903204408c0e03a0740cc1302d05e0d41982605a0d41783405c0c81902203808c1d03a) (by decide +kernel)
theorem p28_17 : Works s28 308 29 := segment (expandRows 28 32 308 29 0x81705c0b41682e02e0b41682d05a0681482d05a0a40d02c0600bc140280600b00f8220440bc0f822) (by decide +kernel)
theorem p4_1 : Works s4 55 3 := segment (expandRows 4 391 55 3 0x20cc13033) (by decide +kernel)

theorem p74_3 : Works s74 23 1 := segment (expandRows 74 83 23 1 0x80d80d00d80d00d00d00c00781201200781201201080b80b80b80b80601000981001681381681400d80981380d80b81701701400e00800b80e00800700580580700880881000981401680d81001681380980d81380b81401700e01700800b80e00800700700580880580880b80b807007007221a21a2025c23b28d9368a488e75a31bad9148fc98e8c4b6e3ea2822522538d9608b28be8bea4e374d8) (by decide +kernel)
theorem p53_2 : Works s53 110 55 := segment (expandRows 53 48 110 55 0x20f82483d0920f42383808810c2204f07a1041e83d0760f423843070110260510a21083283e07a0f81e8380740d82083c0680d42884407a104278480900f41c0410740d81e83d0761002103d) (by decide +kernel)
theorem p24_1 : Works s24 55 55 := segment (expandRows 24 190 55 55 0x209c138290640fc1302907e0c81302c0580c01802e0561441983a2541602a82b05c0b81d058254154158510660ac1702e05809c188270580c4138270560ac128230460a01402b0620ac1881f) (by decide +kernel)
theorem p66_0 : Works s66 0 46 := segment (expandRows 66 111 0 46 0x42284501701401b01401301b00f013a2e1382701d09e0f82783907c13c278390b40a41483606e0bc1b82f09c1380e81f03e1681783705e0dc1783705e0dc2704e03a07c0f85a0b40e40f81f) (by decide +kernel)
theorem p22_0 : Works s22 0 55 := segment (expandRows 22 69 0 55 0x21001182d05a0b41382905209c1482906a0d41a81a06a0680b82105e0c41503105e0a81502a1282501c839128250148230800b42002305a0b416821042084108180500a01402803c0f41e81e) (by decide +kernel)
theorem p30_3 : Works s30 165 55 := segment (expandRows 30 148 165 55 0x21481302604c098130400520741304003a0a41302903a1001301d0521002902604c098130260800a40e826080074148260520742002603a0a42005204c0981302604c0a42001d04c0a40e840) (by decide +kernel)
theorem p60_2 : Works s60 24 31 := segment (expandRows 60 145 24 31 0x204c1582b0380ac2d02b0b40940540540480480480480480480480480540542003706e02a02a02402402402402402402402402a02a1001b85206e1481582b0380ac2d02b0b40ac1581c0561681585a) (by decide +kernel)
theorem p55_14 : Works s55 66 18 := segment (expandRows 55 97 66 18 0x44809011a1184804612023423090120118408ef0ec234468ef) (by decide +kernel)
theorem p74_11 : Works s74 156 29 := segment (expandRows 74 83 156 29 0x83506a0d0308350601a01a06106a1a01802c0580b020822044104208670e210c1a8220e20a021822) (by decide +kernel)
theorem p70_3 : Works s70 165 27 := segment (expandRows 70 86 165 27 0x20ec25821032104170210620a82803107c0bc1f02f0600b4288230800a41b8430680d413830) (by decide +kernel)
theorem p55_21 : Works s55 122 3 := segment (expandRows 55 97 122 3 0x21d823046) (by decide +kernel)

theorem p74_17 : Works s74 282 1 := segment (expandRows 74 83 282 1 0x80c00d00d00d00d80d00d80700b80b80981000981380d81001381680d81681400981000980d81380d81401681001381680600b80b80b80ba2fa2fa2022ca25225228263a3125c23b1159368a487e75a319599148fcfde3e94996045e37221a2180880580880580700880880700580580780781081201201201200700700b80b80700800e00801700e01701400b80b80700800e00800e0140170174d8) (by decide +kernel)
theorem p55_41 : Works s55 321 33 := segment (expandRows 55 97 321 33 0x8370fa1a03407d06e1a0340680d00dc3e8680d01f41b8370fa1a0340370004b4318630fa4b49688d11a1a03188d) (by decide +kernel)
theorem p21_2 : Works s21 110 55 := segment (expandRows 21 73 110 55 0x20800a0380700bc1781702e02c100380700501003807005020040080100ae0220440d81e03c0d00d81e03c0d00d83403c0780802083706e0dc2b05606e1582b0360d00f01e0200820dc1b837) (by decide +kernel)
theorem p46_1 : Works s46 55 55 := segment (expandRows 46 165 55 55 0x21141302a05610c1f83c0640cc2202807c0c82383e0800d01d83f04e0f01382e0641201b83f04e1081c02f0680802101e0500a81682e0520a8268320521001703f0680f81882d0680b420032) (by decide +kernel)
theorem p43_0 : Works s43 0 55 := segment (expandRows 43 232 0 55 0x2144230390840881982604a0e81c03005c0841702f06209c1001a0340d01b03305a0b40d0330680e41d02e0741241604305c104288460721081103304c0941d0380600b81701d04e08c1b828) (by decide +kernel)
theorem p51_0 : Works s51 0 55 := segment (expandRows 51 106 0 55 0x20980d03a0400701301a0400dc1602c0760f42003e046094100250720ec1e83e0800841283505a0d41283906a0b41a81708c0ec168230400941282102e1181301b0420941301b0300840c025) (by decide +kernel)
theorem p11_1 : Works s11 55 55 := segment (expandRows 11 24 55 55 0x208c1181904608c1182304608c1182304606c1282e05c0940d82e05c0b81704e05c0b82701b04a0b8170250360b81702e05c1381702e09c06c1282e05c0940d82e05c0b81704e05c0b827019) (by decide +kernel)
theorem p59_0 : Works s59 0 34 := segment (expandRows 59 342 0 34 0x41803a0600ac1582d07a1281e83f0560ac168300740c01e84a07a0fc1e83d04c0a81504a07a0fc2503d07e0a815033) (by decide +kernel)
theorem p52_8 : Works s52 276 37 := segment (expandRows 52 35 276 37 0x8430a80d02183807204c098310620b4168190540d41a05107a150218340860c41882d05a0e01c813026064150350681441e83c) (by decide +kernel)
theorem p52_6 : Works s52 257 17 := segment (expandRows 52 35 257 17 0x8350680f4288350680f4288330522004002a05416018819) (by decide +kernel)
theorem p55_27 : Works s55 147 3 := segment (expandRows 55 97 147 3 0x23bc48090) (by decide +kernel)

theorem p74_14 : Works s74 190 1 := segment (expandRows 74 83 190 1 0x80c00d00d00d00d80d00d80b80b80700981000981380d81001381680d81681400981000980d81380d81401681001381680600b80b80b80ba21a21a2fa2fa2022ca25225228263a3125c23b1159368a487e75a319599148fcfde3e94996045e3700880580880580700880880700580580780781081201201201200700700b80800b80800700e01700e01701400b80800b80800700e00e0140170174d8) (by decide +kernel)
theorem p71_1 : Works s71 53 41 := segment (expandRows 71 84 53 41 0x84d0580d42604c07c0f805005003c0400800c40527a0a707215c2204007e0c41c03407c1801f0430ae1002203107e1481c03e0921242905207c10c180600680bc2300a01001880a00780800a4f4) (by decide +kernel)
theorem p24_0 : Works s24 0 55 := segment (expandRows 24 190 0 55 0x20a41903f04c0a41f83204c0b0160300600b8158510660e8950580aa0ac1702e074160950550561441982b05c0b81602706209c1603104e09c1582b0740bc0e81d0420b81282e04a0bc1783e) (by decide +kernel)
theorem p27_0 : Works s27 0 55 := segment (expandRows 27 55 0 55 0x20e01582b05c0ac1785a05c0ac1785a0660b4288300600e81704406614c1704406614c2387b0560ac1a03705a1381b82d09c1041f84006c0d80d8310500b0178350600d41802a05407c1f027) (by decide +kernel)
theorem p67_0 : Works s67 0 55 := segment (expandRows 67 142 0 55 0x20f41803705608c1b8280960b00c02d07a0c01801906e0e81582306c0b00c02d0660e81b83f0960a0260290580b0168360661641b03306c0d41982d06c1641983505c0e01502c05a0e01602d) (by decide +kernel)
theorem p3_1 : Works s3 55 16 := segment (expandRows 3 19 55 16 0x10521f0330660521f03306601201201201201201201201201201201201201498a0240240240240240240240240240240240240293143e07c0f802402402402402402402402402402402402402931414829) (by decide +kernel)
theorem p28_11 : Works s28 177 11 := segment (expandRows 28 32 177 11 0x20a4148320960a4490320960a44900900900e00e00900900900900e00e009009216a16a2501188b87215613bd98b4136373d18b00400408940462ce1c85584ef662d04d8dcf462c216a168100104ba) (by decide +kernel)
theorem p55_24 : Works s55 127 18 := segment (expandRows 55 97 127 18 0x44088d11a3bc3b08d08c2404804611a2402309008c3bc48090) (by decide +kernel)
theorem p8_1 : Works s8 55 38 := segment (expandRows 8 164 55 38 0x41081d03a0cc1984406c0d81983605c0cc1b02e048090198350660d4120350480cc1a833044088098130500a01602c0500b015028) (by decide +kernel)
theorem p74_4 : Works s74 24 18 := segment (expandRows 74 83 24 18 0x4388340680f0168340601a0308350681a01806106a0f030861) (by decide +kernel)
theorem p55_11 : Works s55 61 3 := segment (expandRows 55 97 61 3 0x224048076) (by decide +kernel)

theorem p55_8 : Works s55 29 1 := segment (expandRows 55 97 29 1 0x81001000980981000d81401681680d01380d81001681680d81400d00d81380b80980980d01380d80d00d81380b80c00700980780b80b81401701701200e01701701401200e00800800700780b80b81200e01200e00800800701080700700700580580b80880580580700b80880b80880b80880623f25c23b2ff9368a438e75a31bbb91498e8c514e3ea2822522531d9608808b28be8bec6e374db) (by decide +kernel)
theorem p55_12 : Works s55 64 1 := segment (expandRows 55 97 64 1 0x80981000981000c00d00d00700b80981380d80980d81380b80d00d81001381680d81401680d00d80d81681401001381680780980b80b80781081201200700b80700800e00b80700800e00700800801201700e01401701200e01701401700600b80ba2022ca28263a3123f25c23b3639368a473675a31bbb914fde3ea252253659608be8bed6e3700880880b80580880700580b808805807005cdb) (by decide +kernel)
theorem p47_0 : Works s47 0 55 := segment (expandRows 47 15 0 55 0x20ec2b84906210c188400623d41e03b0863d41703505c0d4170480820d81a84106c0b81b0480820d41b0410520841001f0700841303603a0801301a05a0f40f83605a0582403803a0f424022) (by decide +kernel)
theorem p50_2 : Works s50 110 55 := segment (expandRows 50 95 110 55 0x207c0e82e0480801081b04205c1982806e0b81201c03e074100210360840b82c0580dc10021036084100210360841884705e05c0b82f03c0d04182e0784e49c82807c0ec1e83d0700e01b03c) (by decide +kernel)
theorem p0_0 : Works s0 0 55 := segment (expandRows 0 120 0 55 0x20280501c0380700e01f0380700f80806c0bc1b03c0740bc1d03c06c0e81b02f0740bc170330660b81c8390680d8178360780e81783a0780d81d03605e0e81782e0660cc170390720d00e01c) (by decide +kernel)
theorem p45_0 : Works s45 0 55 := segment (expandRows 45 78 0 55 0x20d0188310660e40f8200440941801b03009418826058104128250500741602d03e0e8188350300e81482c0740b01881803e0e8168350680d0188310660e4188250300c0128220360800f826) (by decide +kernel)
theorem p10_0 : Works s10 0 55 := segment (expandRows 10 37 0 55 0x20680d01004608c1182304608c0f01e0540a81482a0540a41502a0520a8150290540a81482a0540a41182304608c1182303c0781502a0520a8150290540a81482a0540a41502a0520a815029) (by decide +kernel)
theorem p15_1 : Works s15 30 1 := segment (expandRows 15 366 30 1 0x80500880880880880880e00600600880e00600600880600600e00880600600e00500880880880880880e00600600880e00600600880600600e00880600600e23a23a21c21c0558821361600a80a80500a80a80a80a80500a80a847) (by decide +kernel)
theorem p28_4 : Works s28 74 5 := segment (expandRows 28 32 74 5 0x80900700c80b00c80b00400980980980900c0050052328080080b209612c2580700c80c80900b00b00400980980980900c0050052328080080b2) (by decide +kernel)
theorem p15_8 : Works s15 88 12 := segment (expandRows 15 366 88 12 0x104a0941282504a0941282504a09412825) (by decide +kernel)
theorem p15_6 : Works s15 77 10 := segment (expandRows 15 366 77 10 0x41182404808c1202404809012024) (by decide +kernel)

theorem p55_6 : Works s55 25 1 := segment (expandRows 55 97 25 1 0x81000981000980d80d01001681381401680d80d80d01681400d81001681380b80d00d00c00981380d80980d81380b80700780b80b80981201701401700e01201701400e01700800800700781201201080b80e00800700b80e00800700700b80580700580880b80580700880580b80b806008808a3f25c23b30f9368a43ae75a31bcb91498e8c51ae3ea282252253159608808b28be8bec2e374db) (by decide +kernel)
theorem p55_10 : Works s55 60 1 := segment (expandRows 55 97 60 1 0x80980981001000980980c00700b80d01380d80d00d81380b81000d01380d80d81401681681000d00d81381681680d81400980780b80b80780b80b81080700700700800801200e01200e00700800801200e01401701701200e01701701400622022ca28263a3123f25c23b3739368a471675a31bcb914ffe3ea2522537d9608be8bedee3700b80880b80880b80880700580580b8088058058074db) (by decide +kernel)
theorem p72_0 : Works s72 0 55 := segment (expandRows 72 24 0 55 0x20cc1985c0660cc2e05d0ba04c138390720bc1a83606a0d4190810660cc2488f08610c2103006c0d81a8350760a8178360560881b02b04410c218300840d41a83b0540d81b02f08210410835) (by decide +kernel)
theorem p61_2 : Works s61 109 55 := segment (expandRows 61 33 109 55 0x20d81602c0600f01202e0b80b82e03d06e0b01602704e08c0d83f0460c8190320641241d83b03606c210520900f41e8380820d4208350600d81702e0480f01605c0581701b83d04e09c1602c) (by decide +kernel)
theorem p54_4 : Works s54 186 25 := segment (expandRows 54 64 186 25 0x83f0e2108180360e201e03001e03002002003402802402802401e01e0300312b43c84c07a1083c8480961141804c0960e01b03f07a1141b00780c00780c00800800d00a00900a00900780780c00c4ad) (by decide +kernel)
theorem p4_0 : Works s4 0 55 := segment (expandRows 4 391 0 55 0x20bc1802606004c198260660bc18026060094178330600cc1303004c04c178330600cc1303004c09411022024048090150240540f01e0540a81f0220440480901202a0480a81e03c0a81503e) (by decide +kernel)
theorem p28_1 : Works s28 55 5 := segment (expandRows 28 32 55 5 0x80d80d80981f80a00a00e00e00981f80a00e00a00e51a00e01901101101001d03101401402046c01701700f01023a03603602607e02803802803802607e02802803803946819032) (by decide +kernel)
theorem p15_3 : Works s15 41 1 := segment (expandRows 15 366 41 1 0x80500880880880880880e00600600880e00600600880600600e00880600600e00500880880880880880e00600600880e00600600880600600e00880600600e00500a80aa3a23a21c21c0558821361600a80a80a80a80500a80a847) (by decide +kernel)
theorem p23_0 : Works s23 0 32 := segment (expandRows 23 117 0 32 0x10300a02002a0680e01b82d0320b4110240620d01c0310760881902b02e0b4110240620d01c03107608819021) (by decide +kernel)
theorem p10_2 : Works s10 110 20 := segment (expandRows 10 37 110 20 0x105c07c0f82e03e07c1701f03e0b80f81f0200680d01b03406c0d02e) (by decide +kernel)
theorem p15_2 : Works s15 31 10 := segment (expandRows 15 366 31 10 0x41182404808c1202404809012024) (by decide +kernel)

theorem p55_5 : Works s55 24 1 := segment (expandRows 55 97 24 1 0x80d80d00d80d00d00d00c01000981001681381681400d80981380d81000981401680d81001681380980d81380700b80b80781201200781201201080b81701701400e00b80e00700800800b81401700e01700b80e00700800800980700700b80b80b80b806005805807008808807005808805808a2025c23b3559368a424e75a31bad9148fc98e8c51ae3ea2822522538d9608b28be8bed6e374db) (by decide +kernel)
theorem p55_0 : Works s55 0 1 := segment (expandRows 55 97 0 1 0x81001000980981000d81401681680d01380d81001681680d81400d00d81380980980d01380d80d00d81380c00700b80b80980780b80b81401701701200e01701701401200e00780b80b81200e01200e01080700700800800700800800700700580580b80880580580700b80880b80880b80880623f25c23b2ff9368a438e75a31bbb91498e8c514e3ea2822522531d9608808b28be8bec6e374db) (by decide +kernel)
theorem p74_19 : Works s74 287 12 := segment (expandRows 74 83 287 12 0x41803d0680c01607105a0f01a03405a01e01e01e01e02601a8d08d0496592bf8ae81e3a1d7982cf6273ff8e893646a1b9ba59e2e00c00d80c00c00d80c00700f00c80c80580c80c80580980980c80c81700981680c80c80981681753c) (by decide +kernel)
theorem p62_6 : Works s62 187 41 := segment (expandRows 62 40 187 41 0x82e0cd518100270420841583c07e0fc100240400901a02e0640c81101c0460e81d03305a098178350660b41303505e0e02704e06a0d41600900c00c23280d80c00c00c00900980980c01880bd24) (by decide +kernel)
theorem p26_1 : Works s26 55 55 := segment (expandRows 26 79 55 55 0x20601782105e0841382704e0c4138310320a41482905213c1702e05c0ac1702b04e1081b85206e1481384206e0dc290520560ac1582b05c0b81182b05609c1602c0560ac158200560800f84f) (by decide +kernel)
theorem p65_0 : Works s65 0 55 := segment (expandRows 65 86 0 55 0x20a81502e0460a81c82f0840781c82f0720bc0f0230881681702a0460b815023084078118440220441702a0460780881105c0a81181e05c0a81182e05408c2101e08808c0f01e08808c1301e) (by decide +kernel)
theorem p11_3 : Works s11 165 42 := segment (expandRows 11 24 165 42 0x41602c0420b41601c0580b8160260420841081c05a0b01082d0380b01702c0580280240240240240240240240240240240240253b80e82d05a0b40e82504a094168250400801682504008016825) (by decide +kernel)
theorem p15_5 : Works s15 76 1 := segment (expandRows 15 366 76 1 0x80500880880880880880e00600600880e00600600880600600e00880600600e00500a80a80500880880880880880e00600600880e00600600880600600e00880600600e23a23a21c21c0558821361600a80a80500a80a80a80a847) (by decide +kernel)
theorem p15_4 : Works s15 42 34 := segment (expandRows 15 366 42 34 0x412024048090120240460901202304609012023048090120240480901182404808c120240480901202404a09412825) (by decide +kernel)
theorem p11_5 : Works s11 250 6 := segment (expandRows 11 24 250 6 0x40e82504a0940e80a0090090090090090090090090090090090094ee) (by decide +kernel)
theorem p36_1 : Works s36 55 9 := segment (expandRows 36 355 55 9 0x82b0380a81581c04e0941e03a) (by decide +kernel)

theorem p55_38 : Works s55 210 1 := segment (expandRows 55 97 210 1 0x80980981001000b80980980b80c00700d01380d80d00d81381000d01380d80d81401681681000d00d81381681680d81400622fa2fa2022ca25225228263a3123f25c23b17f9368a4afe75a319d7914ffe3e98996061e3700b80880b80880b80880700580580b80880580580700980780b80b80700800800780b80b80700800801080700701200e01200e01200e01401701701200e0170170144db) (by decide +kernel)
theorem p62_2 : Works s62 76 43 := segment (expandRows 62 40 76 43 0x20740e86e0b21644c86e0b21644c85312a23c2604c0e607e02e02802801601759c1584d0700e01e02e0cd5181e02e0cd5182988f12a1302607301701401403f00b00bace0ac268380700f03302e) (by decide +kernel)
theorem p72_1 : Works s72 55 55 := segment (expandRows 72 24 55 55 0x209c1002204409c1002504a06c208410420d4250301540b0180340720b01e8550942041a04305e0642483f068128180aa0580c01c8340580f42a8810940d02182f0920641f83405a0b411823) (by decide +kernel)
theorem p47_5 : Works s47 251 55 := segment (expandRows 47 15 251 55 0x20600f01d04a0c41181e04a0e810831074064100250460800f02d03c0841282d0300981b05606c1581b0590ec0a4260560ec130280360521302c8760ac130280760460781283104607816820) (by decide +kernel)
theorem p74_12 : Works s74 185 4 := segment (expandRows 74 83 185 4 0x43086105a01e01e01e01e0268d08d0496592bf8ae81e3a1d7982cf6273ff8e893646a1b9ba59e2e00680c00d80c00c00d80c00700f00c80c80580c80c80580980980c80c81700981680c80c80981681753c) (by decide +kernel)
theorem p74_13 : Works s74 189 1 := segment (expandRows 74 83 189 1 0x201e01e01e01e02601a8d08d0436592c78ae87e3a1c7982d36273f78e895646a239ba61e2e00d80c00c00c00c00d80700580f00c80c80c80c80580980980c80c80981681700c80c809817016d3c) (by decide +kernel)
theorem p11_2 : Works s11 110 55 := segment (expandRows 11 24 110 55 0x2080100260580841082c05c0b81602c0420b00e02d0420b01681c04c0b0108210580b81081c0580b41702c0580841682c038098160210420b0170210380b41602105a0701602e0580b00c823) (by decide +kernel)
theorem p68_0 : Works s68 0 38 := segment (expandRows 68 121 0 38 0x41d83b0b00ec1d8580540a8120580480a41482a0640f01900c0520a8120320520302c0320780a41483b0760a82c02a0780c82c032) (by decide +kernel)
theorem p52_7 : Works s52 274 2 := segment (expandRows 52 35 274 2 0x41e00800800800b80800980800b80980a80b80800800b80b80b80a80980b80800980800800b80800900900800800b80800980800b80980a80b80800800b80b80b80a80980b80800980800800b808008005530) (by decide +kernel)
theorem p52_10 : Works s52 315 13 := segment (expandRows 52 35 315 13 0x8430a810c1a05408610c1a02a0540c42c03c) (by decide +kernel)
theorem p26_2 : Works s26 110 14 := segment (expandRows 26 79 110 14 0x40c01807e0bc17825042084120240480901f825) (by decide +kernel)

theorem p55_36 : Works s55 206 1 := segment (expandRows 55 97 206 1 0x80981000981000b80c00d00d00b80700981380d80980d81380d00d81001381680d81401680d00d80d81681401001381680600b80ba2fa2fa2022ca25225228263a3123f25c23b16f9368a4b1e75a319c7914fde3e97196059e3700880880b80580880700580b80880580700580780980b80b80700800800781081201200700b80800700e00b80800700e01201700e01401701200e0170140174db) (by decide +kernel)
theorem p3_0 : Works s3 0 55 := segment (expandRows 3 19 0 55 0x20a43e0290cc1983e0290cc1983e0290cc1981487c0cc1983e0290cc19833066884198334420521f0330660f80a4330660cc19a210660cd1081487c0cc1983e0290cc1983306688419833442) (by decide +kernel)
theorem p62_7 : Works s62 228 29 := segment (expandRows 62 40 228 29 0x80900c00c23280d80c00c00900980980c01880c00bd240520a4138440880a8178270881101782a0a62544784c0981cc05c0fc05005002c02eb382b09a0e01c03c05c19aa303c) (by decide +kernel)
theorem p65_1 : Works s65 55 55 := segment (expandRows 65 86 55 55 0x20a81c02905e0e40f02905c0a41703905e0e41781e0461102d02905c0b81482905c0b81485a04c0981302603c0782202304c0a01502a0f20c01b0610c20b81182a0720bc3c83006c18430828) (by decide +kernel)
theorem p16_0 : Works s16 0 55 := segment (expandRows 16 87 0 55 0x20901782f0640c01883104a0b01603c05e0bc1d83207c0ec1903e0480bc178300640c4188250580b01d8270620dc1703106e0b81d82706e0c4170370620b81d82706e0c4170370620b80b817) (by decide +kernel)
theorem p17_0 : Works s17 0 55 := segment (expandRows 17 318 0 55 0x20680d82401e03c180370340681803703606c0d01b0480680d8240821041b81a0340c01b83003606c0d01b0480680d8240821042084106e0680d03006e0c00d81b03406c1201a03609020841) (by decide +kernel)
theorem p1_1 : Works s1 55 55 := segment (expandRows 1 59 55 55 0x20c0138290600a41482706009c1483005209c1602c05a0b4168360780b41e03602a0680d01b0320640d01a0320680c81b0340840d01a0420b81701a05c0a40d02e0520a41383004e0a418029) (by decide +kernel)
theorem p57_0 : Works s57 0 37 := segment (expandRows 57 137 0 37 0x82303c0dc1783304c0b0170300740dc17839070104210350660981602e0720e02083408a114170300741081a84508a0b82103d) (by decide +kernel)
theorem p52_9 : Works s52 313 2 := segment (expandRows 52 35 313 2 0x41e00800b80b80800800980800b80a80980b80800b80980a80b80800980800800800b80800b80800900900b80b80800800980800b80a80980b80800b80980a80b80800980800800800b80800b808008005530) (by decide +kernel)
theorem p32_1 : Works s32 55 13 := segment (expandRows 32 295 55 13 0x82805e0801a83d0360981382805e0801a83d) (by decide +kernel)
theorem p1_2 : Works s1 110 14 := segment (expandRows 1 59 110 14 0x41081a0340841702e0340b81481a05c0a414827) (by decide +kernel)

theorem p55_35 : Works s55 205 1 := segment (expandRows 55 97 205 1 0x80c00d00d00d00d80d00d80700b80b80981000981380d81001381680d81681400981000980d81380d81401681001381680600b80b80b80ba2fa2fa2022ca25225228263a3125c23b1159368a487e75a319599148fcfde3e94996045e3700880580880580700880880700580580780781081201201201200980700700b80b80700800e00801700e01701400b80b80700800e00800e0140170174db) (by decide +kernel)
theorem p3_3 : Works s3 87 54 := segment (expandRows 3 19 87 54 0x4148290521f0148660cc1f0148660cc1f0148660cc0a43e0660cc1f0148660cc198334420cc19a210290f81983307c052198330660cd108330668840a43e0660cc1f0148660cc19833442) (by decide +kernel)
theorem p48_0 : Works s48 0 55 := segment (expandRows 48 108 0 55 0x208c4989b1360a01e0430540741b02213626c140930860f01503603a0881e04305410c1e02a0740e81c01d06c0881b01d0440e81d0380620c4108320600c01802503c0c01281e04a0940f01e) (by decide +kernel)
theorem p28_0 : Works s28 0 55 := segment (expandRows 28 32 0 55 0x20e01c0320560a01d03a0640a01583a0740e01d03a0b80e01d03a0b80a4148290520801a8350400d41a8330660c8190330480c0230460660c01204608c0c82304607c0c82304607c0e00f81f) (by decide +kernel)
theorem p74_6 : Works s74 43 4 := segment (expandRows 74 83 43 4 0x41e0610c201e01e01c01603203203203203c02601e03202603205a05c03603003001e03202603205c05a03003003601602602601a8d08d0ac65940b8ae88e3a493982d26272db8e8c6646a1f9ba30e2e53c) (by decide +kernel)
theorem p74_2 : Works s74 22 1 := segment (expandRows 74 83 22 1 0x201e01e01c01603203203203203c02601e03202603205a05c03603003001e03202603205c05a03003003601602602601a8d08d0ac65940b8ae88e3a493982d26272db8e8c6646a1f9ba30e2e53c) (by decide +kernel)
theorem p44_0 : Works s44 0 48 := segment (expandRows 44 240 0 48 0x102a090100240400a4150270520941502704a0b41a0230680a81182a06a0d41a83505c0b81a03403c0800f02005a0d01183405408c1503506a0d41a82e05c0d01a024) (by decide +kernel)
theorem p28_14 : Works s28 210 5 := segment (expandRows 28 32 210 5 0x8290521c004803806405806405919402004c04c06004c0480280280400405900500600c80c80600b00b00c80b00c80b23200680680600c80c80600c80c80e00980700b00b00980700b00b008008008008167) (by decide +kernel)
theorem p20_0 : Works s20 0 36 := segment (expandRows 20 72 0 36 0x10420901b0240500901b0240500a81082f0560dc1783e06e0bc1f023044098138210600bc1583705e0f81b82f07c0c81902b) (by decide +kernel)
theorem p31_1 : Works s31 55 16 := segment (expandRows 31 152 55 16 0x106a0b81982806c0a81a8310580640a81a06a0b819828) (by decide +kernel)
theorem p50_3 : Works s50 165 13 := segment (expandRows 50 95 165 13 0x8280660dc1982806e0b0160370500cc1b81c) (by decide +kernel)

theorem p55_33 : Works s55 186 1 := segment (expandRows 55 97 186 1 0x80c00d00d00d00d80d00d80b80b80700981000981380d81001381680d81681400981000980d81380d81401681001381680600b80b80b80ba2fa2fa2022ca25225228263a3125c23b1159368a487e75a319599148fcfde3e94996045e3700880580880580700880880700580580780781081201201201200980700700b80800b80800700e01700e01701400b80800b80800700e00e0140170174db) (by decide +kernel)
theorem p3_6 : Works s3 173 52 := segment (expandRows 3 19 173 52 0x10520a41487c0521983307c0521983307c052198330290f81983307c052198330660cd108330668840a43e0660cc1f0148660cc198334420cc19a210290f81983307c05219833066) (by decide +kernel)
theorem p65_3 : Works s65 165 55 := segment (expandRows 65 86 165 55 0x20441c0290d60b42582d0d612c1682d0f20c03086106c0a8150280541e41806106c184170230540bc1c8380520a81783903c0a41482e05c0440882e0460a80f06b0960b41686b05a12c16879) (by decide +kernel)
theorem p70_0 : Works s70 0 55 := segment (expandRows 70 86 0 55 0x20c41883a0940dc1905007c0a41b03a0a21001a8340600dc138230520b42183704c0981702e0800cc1803308a0c8198690860b8178300620601703005c0b81b82006210c1783005c1681302c) (by decide +kernel)
theorem p36_0 : Works s36 0 55 := segment (expandRows 36 355 0 55 0x20f01281e03e0b41503a05a0b00a81503e0881103c0540c41702a0780c41582e05610c2183006007c1801f0300881103c0540c41702a0780c41582e05610c2182f048088178220580900982c) (by decide +kernel)
theorem p33_1 : Works s33 55 55 := segment (expandRows 33 131 55 55 0x20dc1302508c0901182708c0f81f0100320980e8230320dc1602404c0dc1284603a0b0128270460902302707c0f81381e04e0bc0f02f05c0881702304a0881282703c0bc1381e05e09c0f02f) (by decide +kernel)
theorem p22_1 : Works s22 55 45 := segment (expandRows 22 69 55 45 0x8190320640c8340480c410024062080188240400c41202003e0e41c81f05e0bc1182f05e08c178310540c41782a0540a84a0940720e44a09405208c2002d) (by decide +kernel)
theorem p28_6 : Works s28 96 5 := segment (expandRows 28 32 96 5 0x8290521c004803806405806405802004c04c06004c0480280291940400405900500600c80c80600b00b00c80b00c80b00600c80c80600c80c80e00980700b00b00980700b00b008008006806a32008008167) (by decide +kernel)
theorem p2_2 : Works s2 110 52 := segment (expandRows 2 29 110 52 0x1024048090120240480901202204409012022044090120220441201f03e0900f81f03e07c1601f03e0b01201f03e0900f81f03e07c1601f03e0b01201f03e0900f81f03e07c1601f) (by decide +kernel)
theorem p48_2 : Works s48 110 23 := segment (expandRows 48 108 110 23 0x20541083f07e0681002f07e0fc0d0150420801782005e0801781602c2c810020) (by decide +kernel)
theorem p12_3 : Works s12 165 15 := segment (expandRows 12 11 165 15 0x20700b81702e0700e01702e05c0b81702e0700e01c) (by decide +kernel)

theorem p55_32 : Works s55 185 1 := segment (expandRows 55 97 185 1 0x80981000981000c00d00d00700b80981380d80980d81380b80d00d81001381680d81401680d00d80d81681401001381680600b80ba2fa2fa2022ca25225228263a3123f25c23b16f9368a4b1e75a319c7914fde3e97196059e3700880880b80580880700580b80880580700580780980b80b80781081201200700b80700800e00b80700800e00700800801201700e01401701200e0170140174db) (by decide +kernel)
theorem p75_1 : Works s75 55 55 := segment (expandRows 75 263 55 55 0x22e45c8b91722e45c8b91722e45c8b91722e45c83a0740e81d02504a0e81d02504a094128060580941282c00c0e81d02504a0e81d03a0740941282504a0181602504a0b00303a0740941283a) (by decide +kernel)
theorem p66_3 : Works s66 132 47 := segment (expandRows 66 111 132 47 0x20982a05408a0a81482907613c278560981581305408a1502280b80a00d80a00980980d807d1706e0bc1f04f07213c1602c0540a41d82907c13c1c84f03c1381782f05e0dc1503b0520a41602c) (by decide +kernel)
theorem p52_1 : Works s52 55 49 := segment (expandRows 52 35 55 49 0x88a1140ec2c0480900ec1802405a118318370680d43183406e0d4318370680d41803506a1302e04e09c10c218460760901804605a0ec1802408c0b40e8200400ec1d830) (by decide +kernel)
theorem p28_16 : Works s28 253 55 := segment (expandRows 28 32 253 55 0x2088140220440740d8280440880d81d0580bc180280500bc0f8220440c00f82c044088140220440740d8280440880d81d03a0741b83703a1f0178580b00741787c0b01601b8580b02bc1b858) (by decide +kernel)
theorem p3_2 : Works s3 71 16 := segment (expandRows 3 19 71 16 0x10cc19a2100900900900900900900900900900900900900a4c50520a41480900900900900900900900900900900900900a4c501201201201201201201201201201201201201498a1f03e07c0521f033066) (by decide +kernel)
theorem p62_5 : Works s62 168 19 := segment (expandRows 62 40 168 19 0x28ca02402602603002403003003603003006203002f4901482904e1102202a05e09c2204405e0a81506f0520a41500680621f80e00600600600600680600e006006006006004a12804d27) (by decide +kernel)
theorem p18_0 : Works s18 0 46 := segment (expandRows 18 125 0 46 0x41902103e0c80e0350500941582c04e06c0d01706208c1101f06e08c170240660a41a82f0580a81782a04e0dc1182e0480cc1483505e0b01501b05a0880f02b) (by decide +kernel)
theorem p39_1 : Works s39 55 38 := segment (expandRows 39 43 55 38 0x4130260760ac130260240ec1582b0760ac1d8340680d01a03d04c0b41682604c0b41782f05208c1282507a0a01402d04c08c12825) (by decide +kernel)
theorem p60_0 : Works s60 0 23 := segment (expandRows 60 145 0 23 0x21782f03c04a094128250520a41682d0bc094128290520b41683c0380700e01c) (by decide +kernel)
theorem p7_1 : Works s7 55 8 := segment (expandRows 7 172 55 8 0x10300ac1402b05008c1002d) (by decide +kernel)

theorem p55_30 : Works s55 181 1 := segment (expandRows 55 97 181 1 0x80980981001000980980c00700b80d01380d80d00d81380b81000d01380d80d81401681681000d00d81381681680d81400622fa2fa2022ca25225228263a3123f25c23b17f9368a4afe75a319d7914ffe3e98996061e3700b80880b80880b80880700580580b80880580580700980780b80b80780b80b81080700700700800801200e01200e00700800801200e01401701701200e0170170144db) (by decide +kernel)
theorem p55_19 : Works s55 90 31 := segment (expandRows 55 97 90 31 0x208440881102204408761de234468811de1d84688d102234468761de2044688d1de1d8408761de23446876) (by decide +kernel)
theorem p48_1 : Works s48 55 55 := segment (expandRows 48 108 55 55 0x20801009313626c1403c0860a80e83604426c4d82812610c1e02a06c0741103c0860a82183c0540e81d03803a0d81103603a0881d03a0700c4188210620c41502904c0a41302305209814826) (by decide +kernel)
theorem p27_1 : Works s27 55 55 := segment (expandRows 27 55 55 55 0x21681982d0a20c01803a05c1101985305c1101985308e1ec1582b0680dc1684e06e0b42704107e1001b0360360c41402c05e0d418035060080140280360c01482704e06c138270b00941d838) (by decide +kernel)
theorem p58_0 : Works s58 0 55 := segment (expandRows 58 183 0 55 0x20d01803306a0c01902a07011c130270580bc1a8330600c81503306a0c01902a06a0d4210220640a41382904e0bc1282604e0e02382c07011c130270580a41382904e0bc1082105e0bc12846) (by decide +kernel)
theorem p1_0 : Works s1 0 55 := segment (expandRows 1 59 0 55 0x20a41383004e0a41802904e0b01602d05a0b41b03c05a0f01b0210340681082e05c068170290340b81482904e0c0138290600a41482706009c1483005209c1602c05a0b4168360780b41e036) (by decide +kernel)
theorem p74_16 : Works s74 246 36 := segment (expandRows 74 83 246 36 0x10c21841a0350c20c03403406a184340300580b016022082088208220e20a0218410e219c218350440a02187108210c1a871) (by decide +kernel)
theorem p75_0 : Works s75 0 55 := segment (expandRows 75 263 0 55 0x20e8128250740e81282500c0b0128250580181282500c0b01282500c0b01282500c0b00300600c05c1602c05805c0b82504a0b00302504a0b00302504a0b00302c0580b00b81700c01803017) (by decide +kernel)
theorem p2_0 : Works s2 0 55 := segment (expandRows 2 29 0 55 0x20b0090120240480901202404808811024048088110240480881104807c0f82403e07c0f81f05807c0f82c04807c0f82403e07c0f81f05807c0f82c04807c0f82403e07c0f81f05807c0f82c) (by decide +kernel)
theorem p60_4 : Works s60 98 17 := segment (expandRows 60 145 98 17 0x8130260dc1b82b0560ac1583706e0ac1582b05602a02a02402402402402a02402402402402a1001b837) (by decide +kernel)
theorem p21_3 : Works s21 165 12 := segment (expandRows 21 73 165 12 0x102e05c1782f01602c058200280e01c00b) (by decide +kernel)

theorem p55_3 : Works s55 5 1 := segment (expandRows 55 97 5 1 0x80d80d00d80d00d00d00c01000981001681381681400d80981380d81000981401680d81001681380980d81380b80b80700781201200781201201080b81701701400e00800b80e00800700b81401700e01700800b80e00800700980700700b80b80b80b806005805807008808807005808805808a2025c23b3559368a424e75a31bad9148fc98e8c51ae3ea2822522538d9608b28be8bed6e374db) (by decide +kernel)
theorem p50_0 : Works s50 0 55 := segment (expandRows 50 95 0 55 0x24e41403e0760f41e8380700d81e1392720a01a08305c0f81e83b07a0e01c03607c0ec1e83d07c0f41d83d0580d41a82b0640c81d8380700d81c03806c0ac190320760981903209210420819) (by decide +kernel)
theorem p54_3 : Works s54 133 53 := segment (expandRows 54 64 133 53 0x8710f21301f8710840c01e879084120258450980c02583606c0a0158360340b81a84b06c0b80d0350960a01a8350b60ac2584b0b60f01e0260720f0180350780c01a8260600c013033) (by decide +kernel)
theorem p60_3 : Works s60 55 43 := segment (expandRows 60 145 55 43 0x202a02a02402402402402a02402402402402a1001b85206e1482f03706e0ac1582b05604c2905205a1682d02d0b41681582b0380ac2d02b0b40941b8370560ac1582b0a41481685a0b40b42d05a) (by decide +kernel)
theorem p37_0 : Works s37 0 55 := segment (expandRows 37 248 0 55 0x20901485c0420801382004e0a41a02906808c120300600e01484d0600a41c8300620e01483009a0e0168390600c41c02d0b80f0120290b80ac1982b0660bc0e8240420981482104c0a415024) (by decide +kernel)
theorem p74_8 : Works s74 59 41 := segment (expandRows 74 83 59 41 0x8560ac1582b0560940e41c8560940e41c8560720e4250560720e42502c0581541e83d0aa0f41e82c07a0f41603d07a1c41a03405a0f01a030) (by decide +kernel)
theorem p28_8 : Works s28 139 33 := segment (expandRows 28 32 139 33 0x80d80d80981f80a00e00a00e00981f80a00a00e00e51a0640c81c0380640ac1403a0740c81402b0740e81c03a0741701c03a074170188310440b81682d05c0881682d) (by decide +kernel)
theorem p62_10 : Works s62 313 16 := segment (expandRows 62 40 313 16 0x10660b41302f06a0cc1682606a0bc1c0911221482900c80c80701881880680680780680680780680d80680680d80d00680d81880680d81880d80680680680d80d00d80681880d806818818818807007016) (by decide +kernel)
theorem p11_4 : Works s11 207 43 := segment (expandRows 11 24 207 43 0x20b41682d04a0b41002004a0b41002004a0b4100200580b8160260420841702c0580841601c05a0841602d0380b01702c04c084108210380b01682e) (by decide +kernel)
theorem p15_0 : Works s15 0 30 := segment (expandRows 15 366 0 30 0x4120240480901202404609012023048090120240480901182404808c120240480901202404609012023) (by decide +kernel)
theorem p55_1 : Works s55 1 3 := segment (expandRows 55 97 1 3 0x21d823046) (by decide +kernel)

theorem p55_28 : Works s55 150 1 := segment (expandRows 55 97 150 1 0x81001000980981000d81401681680d01380d81001681680d81400d00d81380b80980980d01380d80d00d81380b80c00700700580580b80880580580700b80880b80880b80880622fa2523f22923b25c10b93638e75a319c791498e8c514e3ea282251299608808b28be49e3700980780b80b81401701701200e01701701401200e00800800700780b80b81200e01200e0080080070108070074db) (by decide +kernel)
theorem p63_1 : Works s63 55 55 := segment (expandRows 63 128 55 55 0x209c1383304e09c1987d0fa0a81502a0541dc3b82a0541f43e82a0541d0138270e81d03a02704e09c1383304e09c1987d0540a83e82a0540a81507d0fa0a8150770ee1d0138270e809c13874) (by decide +kernel)
theorem p52_5 : Works s52 226 31 := segment (expandRows 52 35 226 31 0x20a80c82a0661d03a0430861183a03b0b01202404e00e01700a01601600f0150131f802e01401c02c02c01e02a0263f04508a0760901802d08c18c1a03706a1d02700b80500700b00b00780a8098fc) (by decide +kernel)
theorem p61_0 : Works s61 0 54 := segment (expandRows 61 33 0 54 0x41203c0581701605c07c0a01e03c0500f02683c09a01155c1602c0600c01582b04e09c1e8370580b01382706e0f4138270580b01a03a0680a81502a0540c01802b05609c1386804809012024) (by decide +kernel)
theorem p8_0 : Works s8 0 55 := segment (expandRows 8 164 0 55 0x20b01501c0700e01682d0700b41e83805a0f4120340720d01902d0720b4120340720d01902d0720b41c03805a0b41c02d07a0e01683d0480d01c8340640b41c82d0480d01c8340640b41c82d) (by decide +kernel)
theorem p51_1 : Works s51 55 55 := segment (expandRows 51 106 55 55 0x20541602003c0600f01e04c098100370580b01d83d0800f8118250400941c83b07a0f82002104a0d41683504a0e41a82d06a05c2303b05a08c1002504a0840b8460500b4128250740800e020) (by decide +kernel)
theorem p40_0 : Works s40 0 55 := segment (expandRows 40 50 0 55 0x204c0a02d0580a81802c0580741a02a0680f41d83204a070158290460d01983507c07c1402104c064138270500e0148110440b01601d0680a81a03d0760c81281c0560a4118340660d41f01c) (by decide +kernel)
theorem p64_1 : Works s64 55 37 := segment (expandRows 64 294 55 37 0x82c04608c1602c07608c1782d05e0cc1c0460740f01c83d08c0f41a03304e0a80b83b05e08c1682f0660e01d0460700e814028) (by decide +kernel)
theorem p42_0 : Works s42 0 47 := segment (expandRows 42 202 0 47 0x20981802605407c0c0090140a40f8320480740f83204c0981103405207c14827040084180250560601902403a07c1902604c0881a02903e0a4138200420c01081c) (by decide +kernel)
theorem p75_2 : Works s75 110 4 := segment (expandRows 75 263 110 4 0x11722e45c8b9) (by decide +kernel)
theorem p17_1 : Works s17 55 11 := segment (expandRows 17 318 55 11 0x20c01b81a0340c01b81b0360680d824) (by decide +kernel)

theorem p55_26 : Works s55 146 1 := segment (expandRows 55 97 146 1 0x81000981000980d80d01001681381401680d80d80d01681400d81001681380b80d00d00c00981380d80980d81380b80700b80580700580880b80580700880580b80b806008808a2fa2523f22923b25c11b9363ae75a319d791498e8c51ae3ea282251219608808b28be45e3700780b80b80981201701401700e01201701400e01700800800700781201201080b80e00800700b80e0080070074db) (by decide +kernel)
theorem p50_1 : Works s50 55 55 := segment (expandRows 50 95 55 55 0x24e49c82806820c1703e07a0ec1e8380700d81f03b07a0f41f03d0760f41603506a0ac190320760e01c0360700e01b02b0640c81d8260640c8248310520a41082604c098130341060b81e139) (by decide +kernel)
theorem p21_0 : Works s21 0 55 := segment (expandRows 21 73 0 55 0x20802083706e0dc2b05606e1582b0360d00f01e0200820dc1b8370ac1581b8560ac5701a033066088110340660cc1003706e1041003706e1040f01e0680a4148340520a40b0160520a412825) (by decide +kernel)
theorem p56_3 : Works s56 66 55 := segment (expandRows 56 225 66 55 0x20d82784f0280b4188410640c41e82a0820f41902a05c1242c0270b009c1b01e06c0781883d0540c4168410640f42082a0640b8168310820c81883d0541041e8320540b80f82203e08811022) (by decide +kernel)
theorem p62_4 : Works s62 135 33 := segment (expandRows 62 40 135 33 0x8280500a42182308c0a42184604614c478950981303980b80a00a01f805805d670561341c038078198175460781981754604009c10821) (by decide +kernel)
theorem p26_0 : Works s26 0 55 := segment (expandRows 26 79 0 55 0x20b81702e0560b8158270840dc290370a409c2103706e1482902b0560ac1582e05c08c1582b0700901182304808c1181f04009c1382004007c1002004009c1382604a0941303604008010020) (by decide +kernel)
theorem p33_0 : Works s33 0 55 := segment (expandRows 33 131 0 55 0x209c0f02f07c0f80801904c0741181906e0b01202606e0942301d058094138230481181383e07c09c0f02705e0781782e0440b811825044094170220460941702204a0b81102304a0b811025) (by decide +kernel)
theorem p67_1 : Works s67 55 40 := segment (expandRows 67 142 55 40 0x106a114170390540b82182702c0581a81d0601141a8320860e81c83205e0e4150390740c81a81d06a0bc1803a0660e82601907e0d814830) (by decide +kernel)
theorem p10_1 : Works s10 55 55 := segment (expandRows 10 37 55 55 0x207c0f81a03406c0801b0340681701f03e0680d81a0360680d01005c07c0f82e03e07c1701f03e0b80f81f0200680d01b03406c0d02e03e07c0d01a0360400d81a0340b80f81f03406c0d01b) (by decide +kernel)
theorem p53_4 : Works s53 220 18 := segment (expandRows 53 48 220 18 0x41304608613c1d8250780c81f84106008c2b03a0820c01903f) (by decide +kernel)
theorem p9_0 : Works s9 0 14 := segment (expandRows 9 89 0 14 0x406824048090120240480341202404809012024) (by decide +kernel)

theorem p55_25 : Works s55 145 1 := segment (expandRows 55 97 145 1 0x80d80d00d80d00d00d00c01000981001681381681400d80981380d81000981401680d81001681380980d81380700b80b80b80b80b80b806005805807008808807005808805808a2fa2022522923b25c16193624e75a319b99148fc98e8c51ae3ea282251999608b28be59e3700781201200781201201080b81701701400e00b80e00700800800b81401700e01700b80e0070080080098070074db) (by decide +kernel)
theorem p74_20 : Works s74 299 55 := segment (expandRows 74 83 299 55 0x22041e83d06a13c2683406813c3a83f0600c0268810600b01803407a0c01802c0680f4268340681d42788107a0f42783507e204268300602041a84f07a0f42684f0ea0d01a03007a0d016030) (by decide +kernel)
theorem p71_0 : Works s71 0 53 := segment (expandRows 71 84 0 53 0x83914e1481c0320a80c41303e07c1802186005e0d02302e0840dc238470680e0190310a80981f0300860b82102d0600a4170300520c01582e05c0dc1683e0a614c158301060b841837) (by decide +kernel)
theorem p61_1 : Works s61 54 55 := segment (expandRows 61 33 54 55 0x21481a8350840e0208410900f41e8420a41201e83d0701041a84106a0b40c0180300601f0280780f01403c09a0f0268340740d01502a0540a81b02c0580c01e02405c1701705c0600d81702e) (by decide +kernel)
theorem p72_2 : Works s72 110 55 := segment (expandRows 72 24 110 55 0x20d81582206a0b41483a0980a41702c05c0a8160220580d01402d06a0a41d04c0520b81602e0540b01102c0680a02e85d02609c1a8350642041c83906a0bc1b03306623c2483206405c11022) (by decide +kernel)
theorem p30_1 : Works s30 55 55 := segment (expandRows 30 148 55 55 0x206c0b0210400800d81b0400840b02002c0840d82102c06c0b0210140282902604c098130260521000e826052074200260800741482603a10014d2ea5c0800d820036080108160360840b020) (by decide +kernel)
theorem p19_0 : Works s19 0 47 := segment (expandRows 19 100 0 47 0x20940b03203e05c1e03006c14c0d0350560a41203104c0cc1882a0600a42083e06c0dc1a02d08e0c01904c0660c4150300521041f03606e0d0168470600ec1782f) (by decide +kernel)
theorem p38_0 : Works s38 0 51 := segment (expandRows 38 186 0 51 0x20540e82a04c04c1582005c0781302d04607c0a81803a0841202002e0bc1102107a0bc0d0340440740f02504209c0d02a03a0841202002e0bc1102107a0bc0d0340480c01182f) (by decide +kernel)
theorem p34_0 : Works s34 0 34 := segment (expandRows 34 220 0 34 0x41602c03c0c01582c0580c01582b0600ac1801e06a0d41a84006a100120240740e81a83506a1001a8400480901d03a) (by decide +kernel)
theorem p41_0 : Works s41 0 28 := segment (expandRows 41 346 0 28 0x102e0780f81a0280680f81e040048108200760b00d02c076094100120420801d82c0340b01d825) (by decide +kernel)
theorem p55_17 : Works s55 86 3 := segment (expandRows 55 97 86 3 0x2118230ef) (by decide +kernel)

theorem p55_23 : Works s55 126 1 := segment (expandRows 55 97 126 1 0x80d80d00d80d00d00d00c01000981001681381681400d80981380d81000981401680d81001681380980d81380b80b80700b80b80b80b806005805807008808807005808805808a2fa2022522923b25c16193624e75a319b99148fc98e8c51ae3ea282251999608b28be59e3700781201200781201201080b81701701400e00800b80e00800700b81401700e01700800b80e0080070098070074db) (by decide +kernel)
theorem p74_15 : Works s74 191 55 := segment (expandRows 74 83 191 55 0x219c16022082104110220e210c140410e219c1a84308210c1a8670e2088140430e20fc268810600c02687509e0d01a08109e0d41e83d0600d01e82c0600c01a03d0600b03883c05a0d01a03c) (by decide +kernel)
theorem p66_4 : Works s66 179 47 := segment (expandRows 66 111 179 47 0x213c2b04c0ac02e02802602803602603601f45c2283705e13c1f03909e0a81483b0520b01604f07c0e42781e09c0bc1782f06e1101c0340681101a03806813c278560ac1301602c0880d01a038) (by decide +kernel)
theorem p55_29 : Works s55 151 30 := segment (expandRows 55 97 151 30 0x42304611a24023046120234480461201184088d11a1d87788d08c2402309011a240230461201d823046) (by decide +kernel)
theorem p16_1 : Works s16 55 55 := segment (expandRows 16 87 55 55 0x20c81f03b0640f81381c03e0f01782f0760c81f03b0640f81282c0580f01782f0760c81f03b0640f81202f05e0c0190310620941602c07609c1883705c0c41b82e0480bc178320600c41881f) (by decide +kernel)
theorem p74_18 : Works s74 283 4 := segment (expandRows 74 83 283 4 0x41a83507801e01e01e01e02601a8d08d0436592c78ae87e3a1c7982d36273f78e895646a239ba61e2e00d80c00c00c00c00d80700580f00c80c80c80c80580980980c80c80981681700c80c809817016d3c) (by decide +kernel)
theorem p28_13 : Works s28 193 17 := segment (expandRows 28 32 193 17 0x84b0960c81484b1240c81484b1240e83804b0640c83800500600c80c80600b00b00c80b00c80b23200680680600c80c80600c80c80e00700980b00b00700980b00b008008008008167) (by decide +kernel)
theorem p60_1 : Works s60 23 1 := segment (expandRows 60 145 23 1 0x80480980980980980600600600600600600600600480880880880880600600600600a80e00e00a80e00e00480880880880880600600600600a80e00e00a80e00e004808808808808804808808808808804808808808808804808808808808a1c21c41f8828e88e871e16005005005005445) (by decide +kernel)
theorem p12_2 : Works s12 110 55 := segment (expandRows 12 11 110 55 0x205c0b81702e05c0b81702e05c1102204404c0981304404c0e01c04404c0e01c04404c0e01c02604c0982204408809822038070098220380700982203807011013038070098220380700e01c) (by decide +kernel)
theorem p28_10 : Works s28 175 2 := segment (expandRows 28 32 175 2 0x40380640400440451b008005c05c0740c404005005003c8e80700c80800880880800e81880a00a01023600b80b80791d) (by decide +kernel)
theorem p16_2 : Works s16 110 4 := segment (expandRows 16 87 110 4 0x10780bc1783b) (by decide +kernel)

theorem p55_22 : Works s55 125 1 := segment (expandRows 55 97 125 1 0x81000981000980d80d01001681381401680d80d80d01681400d81001681380d00d00c00981380d80980d81380700b80b80b80580700580880b80580700880580b80b806008808a2fa2523f22923b25c11b9363ae75a319d791498e8c51ae3ea282251219608808b28be45e3700780b80b80981201701401700e01201701400e01700781201201080b80e00700800b80e0070080070080080074db) (by decide +kernel)
theorem p54_2 : Works s54 93 40 := segment (expandRows 54 64 93 40 0x10720d41a8330700e01c0200520e0100290400a4148201682d02b0b409c2ac5a04e156158558ab0700fc1b03d08a0fc388420600d83880780c00780c00a00900a00900780780c00c00800800d4ad) (by decide +kernel)
theorem p53_0 : Works s53 0 55 := segment (expandRows 53 48 0 55 0x2130288510841941f03d07c0f41c03a06c1041e03406a1442203d08213c2404807a0e02083a06c0f41e83b0801081e83b07a0f43483805414c1b8340480a4130440600c8140350320cc12030) (by decide +kernel)
theorem p73_1 : Works s73 55 55 := segment (expandRows 73 62 55 55 0x20a81502704e0e0248360741183584908c13c1e03b06c1ac1e03a0760c01c0300700e0180380600c01c0380600f81803e0600e41f03e04e0d8180300720d81301a0340980d86b08c0e01b049) (by decide +kernel)
theorem p65_2 : Works s65 110 55 := segment (expandRows 65 86 110 55 0x20c03086106c0a83582d05a12c1502a050044088380521e41806106c184150280540b81182a05e0e4150380520bc1c81e0520a41702e022044170230540781c0290540bc1c81e0520b81482e) (by decide +kernel)
theorem p3_7 : Works s3 225 16 := segment (expandRows 3 19 225 16 0x10cc1981487c0cc1981487c0cc19805004804804804804804804804804804804804a6280a0090090090090090090090090090090090094c50f81f03e00a0090090090090090090090090090090090094c5) (by decide +kernel)
theorem p28_5 : Works s28 79 17 := segment (expandRows 28 32 79 17 0x84b0960c81484b1240c81484b1240e83804b0640c83800500600c80c80600b00b00c80b00c80b00600c80c80600c80c80e00700980b00b00700980b00b008008006806a32008008167) (by decide +kernel)
theorem p60_5 : Works s60 115 1 := segment (expandRows 60 145 115 1 0x80980880600600880500880880600880e00600880e00980880600600880500880880600880e00600880e00980880600600880500880880600880e00600880e00980880600600880500880880600880e00600880e004804804a3a23a21c21c0618821661600480480480480a80a80a80ac45) (by decide +kernel)
theorem p73_2 : Works s73 110 30 := segment (expandRows 73 62 110 30 0x41502704e0f01e02a054118358380920d81d04609213c1e03b0d60d81e03a0760e0180300700f01e02a) (by decide +kernel)
theorem p6_0 : Works s6 0 29 := segment (expandRows 6 214 0 29 0x83c06c0cc1e03604e0cc138250480a00e828042074108190620c0198290660a4188300660a419829) (by decide +kernel)
theorem p69_2 : Works s69 110 2 := segment (expandRows 69 169 110 2 0x428028) (by decide +kernel)

theorem p55_20 : Works s55 121 1 := segment (expandRows 55 97 121 1 0x81001000980981000d81401681680d01380d81001681680d81400d00d81380980980d01380d80d00d81380c00700b80b80700580580b80880580580700b80880b80880b80880622fa2523f22923b25c10b93638e75a319c791498e8c514e3ea282251299608808b28be49e3700980780b80b81401701701200e01701701401200e00780b80b81200e01200e0108070070080080070080080074db) (by decide +kernel)
theorem p71_3 : Works s71 149 55 := segment (expandRows 71 84 149 55 0x21081c8360701041e03b0623601d02c06a0f0150390561001803f0a80e411864076170280460820d4160260a21041803807c12c140ff07a0ec1c03805a10c1b03306a1341604008e0e42003f) (by decide +kernel)
theorem p72_4 : Works s72 220 55 := segment (expandRows 72 24 220 55 0x21d83b0540a80d41705d0601741703005e0bc110220942a81802c060128408430680bc1a03907a0b02a8190920d01f83505a0e81484c05c0a81602905c0b0110340580a01b02b0441d83b054) (by decide +kernel)
theorem p64_0 : Works s64 0 55 := segment (expandRows 64 294 0 55 0x20c42083a0500ac1183e0640d40f03e0740cc1382a02e0f81903503c0f81d0400640bc1b02e05e0a4148220a4104208390780f41e8460680c41d0410500ac118480800c8178360700901c024) (by decide +kernel)
theorem p28_15 : Works s28 215 38 := segment (expandRows 28 32 215 38 0x42c0af0580b0110220580b01683706e0cc198370421101c83906e110108390720cc1c8390ec0cc1c8390ec0e8258700640c82580700c80c80900b00b23280400980980c0098090050050080080b2) (by decide +kernel)
theorem p62_8 : Works s62 257 23 := segment (expandRows 62 40 257 23 0x20a8378290520a80340310fc070030030030030034030070030030030031094024026938280500a42182308c0a4218460460e02704e06a0d41600c23280900980980900c00c00d80c00c00c01880bd24) (by decide +kernel)
theorem p28_3 : Works s28 63 11 := segment (expandRows 28 32 63 11 0x20a4148320960a4490320960a44900900900e00e009009216a16a2501188b872156139e58b4136371dd8b00400408940462ce1c85584e7962d04d8dc7762c216a1681001000900900e00e0090094ba) (by decide +kernel)
theorem p29_0 : Works s29 0 42 := segment (expandRows 29 268 0 42 0x40f01e05e0bc150290540a41782f0540a41502905e0bc150290540a41a0310620d01a0310680c41782f0540a4150290680c4188340620d018834) (by decide +kernel)
theorem p24_2 : Works s24 110 37 := segment (expandRows 24 190 110 37 0x83606c1c0120240600880d02c08e0dc110360300682382c06e0881b0180400b01c81e0400e41601e04a0941382706c0bc1382f) (by decide +kernel)
theorem p0_1 : Works s0 55 25 := segment (expandRows 0 120 55 25 0x83605e0d81e03a05e0e81e0360740d81783a05e0b81983305c0e41c8340140280e01c) (by decide +kernel)
theorem p55_37 : Works s55 207 3 := segment (expandRows 55 97 207 3 0x2118230ef) (by decide +kernel)

theorem p55_2 : Works s55 4 1 := segment (expandRows 55 97 4 1 0x81000981000980d80d01001681381401680d80d80d01681400d81001681380d00d00c00981380d80980d81380700b80b80780b80b80981201701401700e01201701400e01700781201201080b80e00700800b80e00700800700800800700b80580700580880b80580700880580b80b806008808a3f25c23b30f9368a43ae75a31bcb91498e8c51ae3ea282252253159608808b28be8bec2e374db) (by decide +kernel)
theorem p74_10 : Works s74 101 55 := segment (expandRows 74 83 101 55 0x210c140710820d4218710ce0b020822082088208670e20d4218220e210c1404106a10c3387104410c140710520a42584b05204c168480900a416813090120258480900c42b04b0901202b031) (by decide +kernel)
theorem p74_21 : Works s74 354 55 := segment (expandRows 74 83 354 55 0x21082104208410821042084108210420841082104208412c2582905212c1885609012025856062120240290901200982d0521202402d0260fc180301021341802c0600f41a0300600b01e834) (by decide +kernel)
theorem p69_1 : Works s69 55 55 := segment (expandRows 69 169 55 55 0x20e81403a0500b41d02b0bc0ec2803a0501342502d0740ac168340740b41a03b06a0b41405e0760e81580e0740d41d8340700d0158380680d01a0180700981302d0740ec1a8340680d01c034) (by decide +kernel)
theorem p69_0 : Works s69 0 55 := segment (expandRows 69 169 0 55 0x20601403b0bc098130340560ac1c00e0700e82682d05a1401d02b0681281d0280740d0158350700e01d8340a0080130260500981d8340bc0982503a0400980f82604c1280f8260400e81d020) (by decide +kernel)
theorem p56_4 : Works s56 121 47 := segment (expandRows 56 225 121 47 0x20d82784f0281001402e0800a0170280500b8170370620f41503105a1041903d0820a81902e0b01602482704e0781b03603c1001402e0800a0170280500b817037) (by decide +kernel)
theorem p30_2 : Works s30 110 55 := segment (expandRows 30 148 110 55 0x20982001d0520980e8400534ba970200360800d8200420580d82102c0800b0210360581081b04006c1001b0420581002102c06c0b0210400581082004006c0d8200420581001604206c10816) (by decide +kernel)
theorem p62_9 : Works s62 280 33 := segment (expandRows 62 40 280 33 0x8821040740e86e0b21644c86e0b21644c83506a0b81a0320640881181c0740e81982605a0bc1a83304c0b41a82f) (by decide +kernel)
theorem p66_5 : Works s66 226 32 := segment (expandRows 66 111 226 32 0x10880d01a03804c1502a0450540a41483b0880d01c0340880e01a03409e13c2b0560980b0160260a81142a04f) (by decide +kernel)
theorem p13_0 : Works s13 0 21 := segment (expandRows 13 121 0 21 0x8250540a80d02a0540a8150300600681482a0540c0180300600a418030) (by decide +kernel)
theorem p65_4 : Works s65 220 8 := segment (expandRows 65 86 220 8 0x10d60b41684b0540a814011) (by decide +kernel)
theorem p5_1 : Works s5 55 1 := segment (expandRows 5 229 55 1 0x829) (by decide +kernel)

theorem p55_18 : Works s55 89 1 := segment (expandRows 55 97 89 1 0x80980981001000b80980980b80c00700d01380d80d00d81381000d01380d80d81401681681000d00d81381681680d81400980780b80b80700800800780b80b80700800801080700701200e01200e01200e01401701701200e01701701400622022ca28263a3123f25c23b3739368a471675a31bcb914ffe3ea2522537d9608be8bedee3700b80880b80880b80880700580580b8088058058074db) (by decide +kernel)
theorem p71_4 : Works s71 204 55 := segment (expandRows 71 84 204 55 0x20f4180360660b81803d06c1941e86f0741981583706e0d41b02b05c17c258620fc1f83286f07a1981d03408c0902203305c0d0120460880d81a8470800e41e82b068104380390540e41b03d) (by decide +kernel)
theorem p66_1 : Works s66 46 31 := segment (expandRows 66 111 46 31 0x213c2784c0ac15805004c05006c05c06c03c04e8b84506e0bc2783e09e0e42784f0981582b02608a1502a04501401b01701401301b00f013a2e0dc1783e09e13c1c80a00980a00b80d80d807809d17) (by decide +kernel)
theorem p37_1 : Works s37 55 53 := segment (expandRows 37 248 55 53 0x82b08c0901c82b0560a0148430420d015046072090218340420c0190a30560a8180321460d4198330480c018038052134180290720c0188380520c02683805a0e4180310700b42e03c) (by decide +kernel)
theorem p47_2 : Works s47 98 55 := segment (expandRows 47 15 98 55 0x21202083606a1041b02e06c1202083506c1041101f0700841001f02c1201b02d0701200e83d0420d80e8260400b41e8260340a4168290940a4250290660b82a03d0940b81e82f0521501e833) (by decide +kernel)
theorem p62_0 : Works s62 0 55 := segment (expandRows 62 40 0 55 0x209c1702e07c09c1702e07c0d41a82004e0841082b0780fc1f8200480801202004e0841082b0780fc1f8200480801204904a0941702e0461102202705c0b81f02705c0b81f02c0720e41682d) (by decide +kernel)
theorem p52_3 : Works s52 127 55 := segment (expandRows 52 35 127 55 0x2074100200760ec1803506a1302003506a0740e8300340a00e0250600a00d01c04a0640c81003e08c1182a060068140250380c01401a04a0700f8230460a80a014032064080740e810c21846) (by decide +kernel)
theorem p27_2 : Works s27 110 48 := segment (expandRows 27 55 110 48 0x106009c1302603c0b81701b0540901201a042088110160820a01401e04e078138150380ec1202405e0a41782904c0582c0250760e01c02b0560b81582f0b40b81582f) (by decide +kernel)
theorem p12_0 : Works s12 0 55 := segment (expandRows 12 11 0 55 0x208809822038070098220380700982203807011013038070098220380700e01c03a0700e01d04404c0e01c0260880e01c0380700e81c03807411013038070098220380700e01c03a0700e01d) (by decide +kernel)
theorem p35_0 : Works s35 0 25 := segment (expandRows 35 150 0 25 0x8320640dc180280500601803707c0f81783507a0d41e83007c0f81783507a0d41e830) (by decide +kernel)
theorem p71_5 : Works s71 259 4 := segment (expandRows 71 84 259 4 0x105c0ac2585f) (by decide +kernel)

theorem p55_16 : Works s55 85 1 := segment (expandRows 55 97 85 1 0x80981000981000b80c00d00d00b80700981380d80980d81380d00d81001381680d81401680d00d80d81681401001381680780980b80b80700800800781081201200700b80800700e00b80800700e01201700e01401701200e01701401700600b80ba2022ca28263a3123f25c23b3639368a473675a31bbb914fde3ea252253659608be8bed6e3700880880b80580880700580b808805807005cdb) (by decide +kernel)
theorem p71_2 : Works s71 94 55 := segment (expandRows 71 84 94 55 0x20c01c85406c0e01e0410600f81c04b0720a81b0390761402e04108c0b01a82a0780e0168380860f41a02b0e0104118640760c41d0d80580a01e8ff0760f41c84204c1442082b0720d81a833) (by decide +kernel)
theorem p53_1 : Works s53 55 55 := segment (expandRows 53 48 55 55 0x20ec1e83d0d214c1c02a0660c0120300640d41402404c0a4220190680dc2103d090120380700781441a0350801081d83e0920f42483d08e0e02204308813c1e84107a0f41d83d08e10c1c044) (by decide +kernel)
theorem p52_2 : Works s52 104 23 := segment (expandRows 52 35 104 23 0x21d01d8580901202700700b80500780a80980b00b0fc01700a00e00f0150130160161f82284503b0480c0168460c60d01b8350e813805c02803803c05404c0580587e00700b80500780a80980b00b0fc) (by decide +kernel)
theorem p53_3 : Works s53 165 55 := segment (expandRows 53 48 165 55 0x20dc1601c0500e01004507408c2b03c0800a40e0180701141002405c0b82184f04c1180a8180300981b81c0580f00e0180800a41283c0760981404207a120240700e00f02883406a1002103b) (by decide +kernel)
theorem p43_1 : Works s43 55 50 := segment (expandRows 43 232 55 50 0x41b03a04e0880e02304c0c82103f024054188360421001482d0580c40e83104c0f01482104e0a41602c0500b41303406c0cc1682d0340cc1a0390740b81d04905810c17041) (by decide +kernel)
theorem p39_0 : Works s39 0 55 := segment (expandRows 39 43 0 55 0x20a41782f0500a01482905009c19833050094128270680d01a03407a0981682d04c0981682f05e0a41182504a0f41402805a0981182504a0a41782f0500a01482904a09c1983304a0a014027) (by decide +kernel)
theorem p3_8 : Works s3 241 11 := segment (expandRows 3 19 241 11 0x20280240240240240240240240240240240240253141482905202802402402402402402402402402402402402531405004804804804804804804804804804804804a6287c0f81f01487c) (by decide +kernel)
theorem p30_0 : Works s30 0 55 := segment (expandRows 30 148 0 55 0x20581081b02c0840d8200360800d82102c080108160360581082002c0840d81b0400800d82102c06c0b0210400840b02002c0840d81b0400800d82102c06c0b0210400840b02002c0840500a) (by decide +kernel)
theorem p74_0 : Works s74 0 18 := segment (expandRows 74 83 0 18 0x41602c0580f41e82c07a0f41e83d0aa0f41e8550580b01602c) (by decide +kernel)
theorem p55_7 : Works s55 26 3 := segment (expandRows 55 97 26 3 0x23bc48090) (by decide +kernel)

theorem p55_15 : Works s55 84 1 := segment (expandRows 55 97 84 1 0x80c00d00d00d00d80d00d80700b80b80981000981380d81001381680d81681400981000980d81380d81401681001381680780781081201201201200980700700b80b80700800e00801700e01701400b80b80700800e00800e01401701700600b80b80b80ba2022ca28263a3125c23b3099368a449675a31b4d9148fcfde3ea2522533d9608be8bec2e37008805808805807008808807005805cdb) (by decide +kernel)
theorem p63_0 : Works s63 0 55 := segment (expandRows 63 128 0 55 0x21d01382706609c138330e81d03a02704e1d01382704e09c1982704e0cc3a02704e1d03a07404e09c1382706609c138330e809c1387404e09c3a07404e09c1982704e0cc2d05a0b41682d05a) (by decide +kernel)
theorem p47_1 : Works s47 55 43 := segment (expandRows 47 15 55 43 0x20b82503d05e0b81c0310780c42b8311ea1001883c1ea0ec218310800ec1a8490ae0c42184901401401401403103103103101401401401491c0f01e03c0b00f02c03806215c1883c0620d424840) (by decide +kernel)
theorem p72_3 : Works s72 165 55 := segment (expandRows 72 24 165 55 0x21501a85d05c0c01705d0600bc178220440d01d83b054110120440480e8250aa0600b01808109410c1a02f0720d01e82c0aa1240c83407e0b41a83a0521301702a0580a41702c0440d016028) (by decide +kernel)
theorem p5_0 : Works s5 0 55 := segment (expandRows 5 229 0 55 0x20a41482c0580b00d02c03409c1382704e1341182409a0901482c0580a41601a0580681482704e09c138230481341204d06a1041a8410820d4208350520a41a84106a104208350820d414829) (by decide +kernel)
theorem p74_1 : Works s74 18 4 := segment (expandRows 74 83 18 4 0x41683506a01e01e01c03203203c01603203202601e03205c02605a03203003603001e03202605a05c0320300360300160260268d08d0ae6594038ae86e3a483982ca6272c38e8c0646a079ba2ce2e006d3c) (by decide +kernel)
theorem p7_0 : Works s7 0 55 := segment (expandRows 7 172 0 55 0x2070120220420841182005a088120210380841582d04c0b00f82c03e0880e8200360880e81b04009c1182305a08c1982d0460cc1282505c094170230460b41183305a08c1982504a0b81282e) (by decide +kernel)
theorem p28_9 : Works s28 172 3 := segment (expandRows 28 32 172 3 0x201c0320200220228d804002e02e03a02006202802801e47406c06c04c0fc05005007007004c0fc0500700500728d00700c80800880880800e81880a00a01023600b80b80791d) (by decide +kernel)
theorem p12_1 : Works s12 55 55 := segment (expandRows 12 11 55 55 0x20740e01c03a0880981c03804c1101c0380700e01d0380700e8220260700e0130440700e01c0380740e01c03a0881102202604c098220260700e0220260700e0220260700e01302604c11022) (by decide +kernel)
theorem p25_0 : Works s25 0 26 := segment (expandRows 25 236 0 26 0x40f832064098130260780981e0220660cc1803004c0981303c04c0f0110330660c018014) (by decide +kernel)
theorem p47_6 : Works s47 306 9 := segment (expandRows 47 15 306 9 0x8130760600e81803c0ec0c013) (by decide +kernel)

theorem p55_13 : Works s55 65 1 := segment (expandRows 55 97 65 1 0x80c00d00d00d00d80d00d80b80b80700981000981380d81001381680d81681400981000980d81380d81401681001381680780781081201201201200980700700b80800b80800700e01700e01701400b80800b80800700e00e01401701700600b80b80b80ba2022ca28263a3125c23b3099368a449675a31b4d9148fcfde3ea2522533d9608be8bec2e37008805808805807008808807005805cdb) (by decide +kernel)
theorem p62_1 : Works s62 55 21 := segment (expandRows 62 40 55 21 0xd460781981754602002002344a1170e5b2c276ab1694ec6e51b1600700710b50b40480480480490b50b404804804804808d1285ec396cb09daac5a53b1b946c5801c01c0200208d02c85903c0d41a80e81d0920941282e05c08c22044) (by decide +kernel)
theorem p47_3 : Works s47 153 43 := segment (expandRows 47 15 153 43 0x20c42003b06a1242b8310861240500500500500500500500500c40c40c40c64703c0780f02c03c0b00e0188570620f0188350921001d8570920c4218310800c47a83c07610c7a82e06a0b81a82e) (by decide +kernel)
theorem p54_1 : Works s54 55 38 := segment (expandRows 54 64 55 38 0x43c84c07a1083c8480961141804c0960e01b03f07a1141b00780c00780c00a00900a00900780780c00c00800800d4ad0e21e42603f0e21081803d0f21082404b08a1301804b06c0d81402b) (by decide +kernel)
theorem p70_2 : Works s70 110 55 := segment (expandRows 70 86 110 55 0x20c01a0240740942901905c0b81b8200620981104104c0c81903203409013032044090080210960b81d8190820841883a0521281b03e0700c81d03a06e0c4280480600a01883a06c16c1a842) (by decide +kernel)
theorem p3_4 : Works s3 141 16 := segment (expandRows 3 19 141 16 0x10cc1981487c0cc1981487c0cc19804804804804804804805004804804804804804a6280900900900900900900a0090090090090090094c50f81f03e00900900900900900900a0090090090090090094c5) (by decide +kernel)
theorem p45_1 : Works s45 55 54 := segment (expandRows 45 78 55 54 0x40b00e02c0f01881a0420541e82a0640e413827044080100130640a81e8310340541e02102a0780f02c0820941282803a0b01681f0740c41a8180740a41603a0580c40c01f0740b41a834) (by decide +kernel)
theorem p55_4 : Works s55 6 18 := segment (expandRows 55 97 6 18 0x44088d11a3bc3b08d08c2404804611a2402309008c3bc48090) (by decide +kernel)
theorem p2_1 : Works s2 55 55 := segment (expandRows 2 29 55 55 0x207c16012024048090120240480901102204809011022048090110220900f81f04807c0f81f03e0b00f81f0580900f81f04807c0f81f03e0b00f81f0580900f81f04807c0f81f03e0b00f81f) (by decide +kernel)
theorem p61_3 : Works s61 164 23 := segment (expandRows 61 33 164 23 0x21241d81b07606c1181b07e08c190320640c82903506a1081c0410821201e83d) (by decide +kernel)
theorem p55_31 : Works s55 182 3 := segment (expandRows 55 97 182 3 0x224048076) (by decide +kernel)

def z0 := closeRoot s0 [part p0_0,part p0_1] (by decide +kernel)
def z1 := closeRoot s1 [part p1_0,part p1_1,part p1_2] (by decide +kernel)
def z2 := closeRoot s2 [part p2_0,part p2_1,part p2_2] (by decide +kernel)
def z3 := closeRoot s3 [part p3_0,part p3_1,part p3_2,part p3_3,part p3_4,part p3_5,part p3_6,part p3_7,part p3_8] (by decide +kernel)
def z4 := closeRoot s4 [part p4_0,part p4_1] (by decide +kernel)
def z5 := closeRoot s5 [part p5_0,part p5_1] (by decide +kernel)
def z6 := closeRoot s6 [part p6_0] (by decide +kernel)
def z7 := closeRoot s7 [part p7_0,part p7_1] (by decide +kernel)
def z8 := closeRoot s8 [part p8_0,part p8_1] (by decide +kernel)
def z9 := closeRoot s9 [part p9_0] (by decide +kernel)
def z10 := closeRoot s10 [part p10_0,part p10_1,part p10_2] (by decide +kernel)
def z11 := closeRoot s11 [part p11_0,part p11_1,part p11_2,part p11_3,part p11_4,part p11_5] (by decide +kernel)
def z12 := closeRoot s12 [part p12_0,part p12_1,part p12_2,part p12_3] (by decide +kernel)
def z13 := closeRoot s13 [part p13_0] (by decide +kernel)
def z14 := closeRoot s14 [part p14_0] (by decide +kernel)
def z15 := closeRoot s15 [part p15_0,part p15_1,part p15_2,part p15_3,part p15_4,part p15_5,part p15_6,part p15_7,part p15_8] (by decide +kernel)
def z16 := closeRoot s16 [part p16_0,part p16_1,part p16_2] (by decide +kernel)
def z17 := closeRoot s17 [part p17_0,part p17_1] (by decide +kernel)
def z18 := closeRoot s18 [part p18_0] (by decide +kernel)
def z19 := closeRoot s19 [part p19_0] (by decide +kernel)
def z20 := closeRoot s20 [part p20_0] (by decide +kernel)
def z21 := closeRoot s21 [part p21_0,part p21_1,part p21_2,part p21_3] (by decide +kernel)
def z22 := closeRoot s22 [part p22_0,part p22_1] (by decide +kernel)
def z23 := closeRoot s23 [part p23_0] (by decide +kernel)
def z24 := closeRoot s24 [part p24_0,part p24_1,part p24_2] (by decide +kernel)
def z25 := closeRoot s25 [part p25_0] (by decide +kernel)
def z26 := closeRoot s26 [part p26_0,part p26_1,part p26_2] (by decide +kernel)
def z27 := closeRoot s27 [part p27_0,part p27_1,part p27_2] (by decide +kernel)
def z28 := closeRoot s28 [part p28_0,part p28_1,part p28_2,part p28_3,part p28_4,part p28_5,part p28_6,part p28_7,part p28_8,part p28_9,part p28_10,part p28_11,part p28_12,part p28_13,part p28_14,part p28_15,part p28_16,part p28_17] (by decide +kernel)
def z29 := closeRoot s29 [part p29_0] (by decide +kernel)
def z30 := closeRoot s30 [part p30_0,part p30_1,part p30_2,part p30_3] (by decide +kernel)
def z31 := closeRoot s31 [part p31_0,part p31_1] (by decide +kernel)
def z32 := closeRoot s32 [part p32_0,part p32_1] (by decide +kernel)
def z33 := closeRoot s33 [part p33_0,part p33_1,part p33_2] (by decide +kernel)
def z34 := closeRoot s34 [part p34_0] (by decide +kernel)
def z35 := closeRoot s35 [part p35_0] (by decide +kernel)
def z36 := closeRoot s36 [part p36_0,part p36_1] (by decide +kernel)
def z37 := closeRoot s37 [part p37_0,part p37_1] (by decide +kernel)
def z38 := closeRoot s38 [part p38_0] (by decide +kernel)
def z39 := closeRoot s39 [part p39_0,part p39_1] (by decide +kernel)
def z40 := closeRoot s40 [part p40_0,part p40_1] (by decide +kernel)
def z41 := closeRoot s41 [part p41_0] (by decide +kernel)
def z42 := closeRoot s42 [part p42_0] (by decide +kernel)
def z43 := closeRoot s43 [part p43_0,part p43_1] (by decide +kernel)
def z44 := closeRoot s44 [part p44_0] (by decide +kernel)
def z45 := closeRoot s45 [part p45_0,part p45_1] (by decide +kernel)
def z46 := closeRoot s46 [part p46_0,part p46_1,part p46_2] (by decide +kernel)
def z47 := closeRoot s47 [part p47_0,part p47_1,part p47_2,part p47_3,part p47_4,part p47_5,part p47_6] (by decide +kernel)
def z48 := closeRoot s48 [part p48_0,part p48_1,part p48_2] (by decide +kernel)
def z49 := closeRoot s49 [part p49_0] (by decide +kernel)
def z50 := closeRoot s50 [part p50_0,part p50_1,part p50_2,part p50_3] (by decide +kernel)
def z51 := closeRoot s51 [part p51_0,part p51_1,part p51_2] (by decide +kernel)
def z52 := closeRoot s52 [part p52_0,part p52_1,part p52_2,part p52_3,part p52_4,part p52_5,part p52_6,part p52_7,part p52_8,part p52_9,part p52_10] (by decide +kernel)
def z53 := closeRoot s53 [part p53_0,part p53_1,part p53_2,part p53_3,part p53_4] (by decide +kernel)
def z54 := closeRoot s54 [part p54_0,part p54_1,part p54_2,part p54_3,part p54_4,part p54_5,part p54_6,part p54_7] (by decide +kernel)
def z55 := closeRoot s55 [part p55_0,part p55_1,part p55_2,part p55_3,part p55_4,part p55_5,part p55_6,part p55_7,part p55_8,part p55_9,part p55_10,part p55_11,part p55_12,part p55_13,part p55_14,part p55_15,part p55_16,part p55_17,part p55_18,part p55_19,part p55_20,part p55_21,part p55_22,part p55_23,part p55_24,part p55_25,part p55_26,part p55_27,part p55_28,part p55_29,part p55_30,part p55_31,part p55_32,part p55_33,part p55_34,part p55_35,part p55_36,part p55_37,part p55_38,part p55_39,part p55_40,part p55_41] (by decide +kernel)
def z56 := closeRoot s56 [part p56_0,part p56_1,part p56_2,part p56_3,part p56_4] (by decide +kernel)
def z57 := closeRoot s57 [part p57_0] (by decide +kernel)
def z58 := closeRoot s58 [part p58_0,part p58_1] (by decide +kernel)
def z59 := closeRoot s59 [part p59_0] (by decide +kernel)
def z60 := closeRoot s60 [part p60_0,part p60_1,part p60_2,part p60_3,part p60_4,part p60_5] (by decide +kernel)
def z61 := closeRoot s61 [part p61_0,part p61_1,part p61_2,part p61_3] (by decide +kernel)
def z62 := closeRoot s62 [part p62_0,part p62_1,part p62_2,part p62_3,part p62_4,part p62_5,part p62_6,part p62_7,part p62_8,part p62_9,part p62_10,part p62_11] (by decide +kernel)
def z63 := closeRoot s63 [part p63_0,part p63_1,part p63_2] (by decide +kernel)
def z64 := closeRoot s64 [part p64_0,part p64_1] (by decide +kernel)
def z65 := closeRoot s65 [part p65_0,part p65_1,part p65_2,part p65_3,part p65_4] (by decide +kernel)
def z66 := closeRoot s66 [part p66_0,part p66_1,part p66_2,part p66_3,part p66_4,part p66_5] (by decide +kernel)
def z67 := closeRoot s67 [part p67_0,part p67_1] (by decide +kernel)
def z68 := closeRoot s68 [part p68_0] (by decide +kernel)
def z69 := closeRoot s69 [part p69_0,part p69_1,part p69_2] (by decide +kernel)
def z70 := closeRoot s70 [part p70_0,part p70_1,part p70_2,part p70_3] (by decide +kernel)
def z71 := closeRoot s71 [part p71_0,part p71_1,part p71_2,part p71_3,part p71_4,part p71_5] (by decide +kernel)
def z72 := closeRoot s72 [part p72_0,part p72_1,part p72_2,part p72_3,part p72_4,part p72_5] (by decide +kernel)
def z73 := closeRoot s73 [part p73_0,part p73_1,part p73_2] (by decide +kernel)
def z74 := closeRoot s74 [part p74_0,part p74_1,part p74_2,part p74_3,part p74_4,part p74_5,part p74_6,part p74_7,part p74_8,part p74_9,part p74_10,part p74_11,part p74_12,part p74_13,part p74_14,part p74_15,part p74_16,part p74_17,part p74_18,part p74_19,part p74_20,part p74_21] (by decide +kernel)
def z75 := closeRoot s75 [part p75_0,part p75_1,part p75_2] (by decide +kernel)

theorem all76 : Seven.Tail := collect [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75] (by decide +kernel)
end K563.Tail
end

section
namespace K563
open Finset LeapsInBounds.CoveringCode

theorem six_fourteen : NoMixed 6 14 0 := by
  apply six_normalize
  intro A hm hn y S hs
  obtain ⟨n, test⟩ := Joint.table A hm hn
  let u := n &&& ((1 <<< 30032) - 1)
  exact Six.sound A u (u >>> 30000) (Bool.and_eq_true_iff.mp test).1 y S hs

theorem balance_of_seven (seven : NoMixed 7 13 3) {C : Code}
    (size : C.card = 20) (cov : IsCovering 3 C) : Balanced C := by
  apply balance size
  · exact pairBound (b:=6) (k:=0) size cov (by decide) (fun _ _ => Nat.zero_le _) six_fourteen
  · intro lo
    exact pairBound (b:=7) (k:=3) size cov (by decide) lo seven

end K563
end

/-! Two different single-word extensions of the same code cannot both
be balanced, since the added words differ in at least one coordinate. -/
section
namespace K563
open Finset LeapsInBounds.CoveringCode

theorem twenty (seven : NoMixed 7 13 3) : LowerBound 5 6 3 20 := by
  intro C cov
  by_contra! small
  have total : Fintype.card Word = 15625 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    decide
  obtain ⟨D, sub, size⟩ := exists_superset_card_eq (show C.card ≤ 19 by omega)
    (show 19 ≤ Fintype.card Word by omega)
  have bal (x : Word) (hx : x ∉ D) : Balanced (insert x D) := by
    apply balance_of_seven seven (by rw [card_insert_of_notMem hx, size])
    intro z
    obtain ⟨c,hc,hd⟩ := cov z
    exact ⟨c, mem_insert_of_mem (sub hc), hd⟩
  have many : 1 < (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, size, total]
    decide
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ D).card by omega)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne many x
  have nx := (mem_sdiff.mp hx).2
  have ny := (mem_sdiff.mp hy).2
  apply ne
  funext i
  by_contra diff
  have a := bal x nx i (x i)
  have b := bal y ny i (x i)
  simp only [layer, filter_insert, diff, ↓reduceIte] at a b
  rw [card_insert_of_notMem (by simp [nx])] at a
  omega

end K563
end

section
namespace K563
open LeapsInBounds.CoveringCode

theorem seven_final : NoMixed 7 13 3 := Seven.seven_thirteen Tail.all76

theorem uniform_20 {C : Code} (size : C.card = 20) (cov : IsCovering 3 C) : Balanced C :=
  balance_of_seven seven_final size cov

end K563
end

section
namespace LeapsInBounds.Proofs.K563

theorem lower_6_3 : CoveringCode.LowerBound 5 6 3 20 :=
  _root_.K563.twenty _root_.K563.seven_final

end LeapsInBounds.Proofs.K563
end
