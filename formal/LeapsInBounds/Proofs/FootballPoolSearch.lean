module

public import LeapsInBounds.Proofs.FootballAdjacency
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ClearExcept


/-!
# A finite prefix-count proof for the five-match football pool

Kamps and van Lint proved the value 27 in 1967. This module formalizes a
computational route from the prefix inequalities in §2 of Östergård and
Weakley (2002), applied to 26 tickets. Their published orbit counts concern
27 tickets; the finite tables below concern 26.

Write `a[i]` for the number of tickets in a prefix and `s[i]` for those that
also predict a fixed next symbol. In the child ball inequality, the other
two new symbols contribute `a[i] - s[i]` tickets. This gives a lower bound
on `score m i s`. Applying the lower bound to the other symbols also gives an
upper bound, since the three slices add to `a`.

`solveSlice_complete` proves the search retains each actual slice. Taking
all ordered triples that add to their parent therefore retains each full
extension. `relabel` checks every use of symmetry against Hamming adjacency
and lifts the relabeling to all remaining digits. The nine surviving
three-coordinate types admit no fourth-coordinate symbol slice. For each
terminal type, the proof splits on a few integer entries and adds explicit
nonnegative multiples of the slice inequalities. All 25 leaves give a
contradictory inequality. Variable
orders, type representatives, and permutations below are externally
generated hints; the kernel checks the enumerations and all relabelings.
-/

public section

namespace LeapsInBounds.Proofs.TernaryPoolSearch

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def dot (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum

private theorem dot_mono {xs : List Nat} {f g : Nat → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : dot xs f ≤ dot xs g := by
  induction xs with
  | nil => simp [dot]
  | cons a as ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem dot_add (xs : List Nat) (f g : Nat → Nat) :
    dot xs (fun x => f x + g x) = dot xs f + dot xs g := by
  induction xs with
  | nil => simp [dot]
  | cons a as ih => simp [dot] at *; omega

private structure System (q : Nat → Nat → Nat) (m : Nat) : Prop where
  split : ∀ k, m ≤ k → k < 4 → ∀ i < 3^k, q k i =
    q (k+1) (3*i) + q (k+1) (3*i+1) + q (k+1) (3*i+2)
  cap : ∀ k, m ≤ k → k ≤ 4 → ∀ i < 3^k, q k i ≤ 3^(5-k)
  cover : ∀ k, m ≤ k → k ≤ 4 → ∀ i < 3^k, 3^(5-k) ≤
    (11-2*k)*q k i + dot (adj k i) (q k)

private def Possible (m : Nat) (a : List Nat) : Prop :=
  ∃ q, System q m ∧ ∀ i < 3^m, q m i = a[i]?.getD 0

private theorem adj_lt {m i y} (h : y ∈ adj m i) : y < 3^m := by
  exact List.mem_range.mp (List.mem_filter.mp h).1

private def digits (k : Nat) := List.range (3^k)

-- A child of a prefix has two neighbors sharing its parent. All its other
-- neighbors retain its new symbol and change one earlier coordinate.
private theorem adjacent_child {m i j : Nat} (hm : m < 4) (hi : i < 3^m) (hj : j < 3) :
    ((adj (m+1) (3*i+j)).Perm
      (((adj m i).map fun y => 3*y+j) ++
       (((List.range 3).filter fun l => l != j).map fun l => 3*i+l))) := by
  have e : ∀ m : Fin 4, ∀ i : Fin (3^m.val), ∀ j : Fin 3,
      ((adj (m.val+1) (3*i.val+j.val)).Perm
      (((adj m.val i.val).map fun y => 3*y+j.val) ++
       (((List.range 3).filter fun l => l != j.val).map fun l => 3*i.val+l))) := by decide +kernel
  exact e ⟨m,hm⟩ ⟨i,hi⟩ ⟨j,hj⟩

private def weight (m : Nat) := 8-2*m

private def score (m i : Nat) (f : Nat → Nat) :=
  weight m * f i + dot (adj m i) f

private theorem score_add (m i) (f g : Nat → Nat) :
    score m i (fun x => f x + g x) = score m i f + score m i g := by
  simp only [score, Nat.mul_add, dot_add]; omega

private theorem sliceLower (m : Nat) (hm : m < 4) (q : Nat → Nat → Nat)
    (hs : System q m) (j : Nat) (hj : j < 3) (i : Nat) (hi : i < 3^m) :
    3^(4-m) ≤ q m i + score m i (fun y => q (m+1) (3*y+j)) := by
  have hx : 3*i+j < 3^(m+1) := by rw [Nat.pow_succ]; omega
  have hl := hs.cover (m+1) (by omega) (by omega) (3*i+j) hx
  have hr := hs.split m (by omega) hm i hi
  have hp := ((adjacent_child hm hi hj).map (q (m+1))).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map] at hp
  change _ ≤ _ + ((adj _ _).map _).sum at hl
  rw [hp] at hl
  have e : 11-2*(m+1) = weight m + 1 := by unfold weight; omega
  rw [e, Nat.add_mul, one_mul] at hl
  unfold score dot
  change _ ≤ _ + ((weight m * _) + (((adj m i).map (fun y => q (m+1) (3*y+j))).sum))
  have ex : 5-(m+1) = 4-m := by omega
  rw [ex] at hl
  have jj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases jj with rfl | rfl | rfl <;>
    simp [List.range_succ,Function.comp_def] at hl ⊢ <;> omega

private def ar (a : List Nat) (i : Nat) := a[i]?.getD 0

private def Admissible (m : Nat) (a : List Nat) (s : Nat → Nat) :=
  (∀ i < 3^m, s i ≤ min (ar a i) (3^(4-m))) ∧ (∀ i < 3^m,
   3^(4-m) ≤ ar a i + score m i s ∧
   score m i s + 2*3^(4-m) ≤ score m i (ar a) + 2*ar a i)

private theorem sliceOK (m : Nat) (hm : m < 4) (q : Nat → Nat → Nat)
    (hs : System q m) (a : List Nat) (ha : ∀ i < 3^m, q m i = ar a i)
    (j : Nat) (hj : j < 3) : Admissible m a (fun i => q (m+1) (3*i+j)) := by
  let f := fun (j i : Nat) => q (m+1) (3*i+j)
  have hjj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have split : ∀ x < 3^m, f 0 x + f 1 x + f 2 x = ar a x := by
    intro x hx; simpa [f, ← ha x hx] using (hs.split m (by omega) hm x hx).symm
  constructor
  · intro i hi
    apply Nat.le_min.mpr; constructor
    · have := split i hi
      rcases hjj with rfl | rfl | rfl <;> simp [f] at * <;> omega
    · have hx : 3*i+j < 3^(m+1) := by rw [Nat.pow_succ]; omega
      have hc := hs.cap (m+1) (by omega) (by omega) _ hx
      simpa only [show 5-(m+1) = 4-m by omega] using hc
  · intro i hi
    have lower (l : Nat) (hl : l < 3) : 3^(4-m) ≤ ar a i + score m i (f l) := by
      rw [← ha i hi]; exact sliceLower m hm q hs l hl i hi
    refine ⟨lower j hj, ?_⟩
    have add : score m i (f 0) + score m i (f 1) + score m i (f 2) = score m i (ar a) := by
      rw [← score_add, ← score_add]
      unfold score
      dsimp only
      rw [show (f 0 i + f 1 i + f 2 i) = ar a i from split i hi]
      congr 1
      apply Nat.le_antisymm
      · apply dot_mono; intro x hx; have e := split x (adj_lt hx); omega
      · apply dot_mono; intro x hx; have e := split x (adj_lt hx); omega
    have h0 := lower 0 (by decide)
    have h1 := lower 1 (by decide)
    have h2 := lower 2 (by decide)
    change score m i (f j) + _ ≤ _
    rcases hjj with rfl | rfl | rfl <;> omega


-- Interval propagation in a single symbol slice. Either extremal score
-- can disqualify a box before its remaining variables are fixed.
private def goodBox (m : Nat) (a : List Nat) (lo hi : Nat → Nat) : Bool :=
  (digits m).all fun i =>
    3^(4-m) ≤ ar a i + score m i hi &&
    score m i lo + 2*3^(4-m) ≤ score m i (ar a) + 2*ar a i

private theorem score_mono {m i} (hi : i < 3^m) {f g : Nat → Nat}
    (h : ∀ j < 3^m, f j ≤ g j) : score m i f ≤ score m i g := by
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i hi))
    (dot_mono fun _ hc => h _ (adj_lt hc))

private def solveSlice (m : Nat) (a : List Nat) (order : List Nat)
    (lo hi : Nat → Nat) : List (List Nat) :=
  if goodBox m a lo hi then
    match order with
    | [] => [(digits m).map lo]
    | i :: rest => (List.range (hi i+1)).flatMap fun v =>
      solveSlice m a rest (Function.update lo i v) (Function.update hi i v)
  else []

private theorem solveSlice_complete (m : Nat) (a : List Nat) (s : Nat → Nat)
    (hs : Admissible m a s) (order : List Nat) (ho : ∀ i ∈ order, i < 3^m)
    (lo hi : Nat → Nat) (hlo : ∀ i < 3^m, lo i ≤ s i)
    (hhi : ∀ i < 3^m, s i ≤ hi i)
    (he : ∀ i < 3^m, i ∉ order → lo i = s i) :
    (digits m).map s ∈ solveSlice m a order lo hi := by
  have hb : goodBox m a lo hi = true := by
    apply List.all_eq_true.mpr
    intro i h
    have hx := List.mem_range.mp h
    have h1 := (hs.2 i hx).1
    have h2 := (hs.2 i hx).2
    have hu := score_mono hx hhi
    have hl := score_mono hx hlo
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  induction order generalizing lo hi with
  | nil =>
    rw [solveSlice,ite_eq_left hb]
    apply List.mem_singleton.mpr
    apply List.map_congr_left
    intro x hx
    exact (he x (List.mem_range.mp hx) (by simp)).symm
  | cons i rest ih =>
    rw [solveSlice,ite_eq_left hb]
    apply List.mem_flatMap.mpr
    refine ⟨s i, List.mem_range.mpr (by have := hhi i (ho i (by simp)); omega), ?_⟩
    apply ih
    · intro k hk; exact ho k (by simp [hk])
    · intro k hk; by_cases e : k = i <;> simp [Function.update, e, hlo k hk]
    · intro k hk; by_cases e : k = i <;> simp [Function.update, e, hhi k hk]
    · intro k hk hn; by_cases e : k = i
      · simp [e]
      · simpa [e] using he k hk (by simp [e,hn])
    · apply List.all_eq_true.mpr
      intro k hk
      have hk' := List.mem_range.mp hk
      have hu := score_mono hk' (f:=s) (g:=Function.update hi i (s i)) (by
        intro x hx; by_cases e : x = i <;> simp [Function.update, e, hhi x hx])
      have hl := score_mono hk' (f:=Function.update lo i (s i)) (g:=s) (by
        intro x hx; by_cases e : x = i <;> simp [Function.update, e, hlo x hx])
      have := hs.2 k hk'
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega

private def slices (m : Nat) (a order : List Nat) :=
  solveSlice m a order (fun _ => 0) (fun i => min (ar a i) (3^(4-m)))

private def OrderOK (m : Nat) (o : List Nat) :=
  (o.all fun i => i < 3^m) && ((digits m).all fun i => o.contains i)

private theorem slices_complete (m : Nat) (a order : List Nat) (oOK : OrderOK m order)
    (s : Nat → Nat) (h : Admissible m a s) : (digits m).map s ∈ slices m a order := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp oOK
  apply solveSlice_complete m a s h
  · intro i hi; exact of_decide_eq_true (List.all_eq_true.mp h1 i hi)
  · simp
  · exact h.1
  · intro i hi hn
    have := List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
    simp [hn] at this

private def merge (m : Nat) (x y z : List Nat) : List Nat :=
  (digits (m+1)).map fun i =>
    if i%3=0 then ar x (i/3) else if i%3=1 then ar y (i/3) else ar z (i/3)

private def children (m : Nat) (a order : List Nat) : List (List Nat) :=
  let ss := slices m a order
  ss.flatMap fun x => ss.flatMap fun y => (ss.filter fun z => (digits m).all fun i =>
    ar x i + ar y i + ar z i == ar a i).map fun z => merge m x y z

private theorem ar_digits (f : Nat → Nat) (m i : Nat) (hi : i < 3^m) :
    ar ((digits m).map f) i = f i := by simp [ar,digits,hi]

private theorem possible_child (m : Nat) (hm : m < 4) (a o : List Nat) (ho : OrderOK m o)
    (h : Possible m a) : ∃ b ∈ children m a o, Possible (m+1) b := by
  obtain ⟨q,hs,ha⟩ := h
  let f := fun (j i : Nat) => q (m+1) (3*i+j)
  let A := fun j => (digits m).map (f j)
  have mem (j : Nat) (hj : j < 3) : A j ∈ slices m a o :=
    slices_complete m a o ho (f j) (sliceOK m hm q hs a ha j hj)
  refine ⟨merge m (A 0) (A 1) (A 2), ?_,q, ?_, ?_⟩
  · apply List.mem_flatMap.mpr; refine ⟨A 0,mem 0 (by decide), ?_⟩
    apply List.mem_flatMap.mpr; refine ⟨A 1,mem 1 (by decide), ?_⟩
    apply List.mem_map.mpr; refine ⟨A 2, ?_, rfl⟩
    apply List.mem_filter.mpr; refine ⟨mem 2 (by decide), ?_⟩
    apply List.all_eq_true.mpr; intro i hi
    have h := List.mem_range.mp hi
    simp only [A,ar_digits _ _ _ h,beq_iff_eq]
    simpa [f, ar] using ((hs.split m (by omega) hm i h).symm.trans (ha i h))
  · exact ⟨fun k hk => hs.split k (by omega), fun k hk => hs.cap k (by omega),
      fun k hk => hs.cover k (by omega)⟩
  · intro i hi
    change q (m+1) i = ar (merge m (A 0) (A 1) (A 2)) i
    rw [merge,ar_digits _ _ _ hi]
    have hd : i/3 < 3^m := by
      rw [Nat.pow_succ] at hi; omega
    simp only [A,ar_digits _ _ _ hd, f]
    split <;> (try split) <;> congr 1 <;> omega

private def IsMap (m : Nat) (f : Nat → Nat) := ∀ i < 3^m,
  f i < 3^m ∧ ((adj m i).map f).Perm (adj m (f i))

private def lift (f : Nat → Nat) (i : Nat) := 3*f (i/3) + i%3

private theorem lift_child (f : Nat → Nat) (i j : Nat) (h : j < 3) :
    lift f (3*i+j) = 3*f i+j := by
  simp only [lift, show (3*i+j)/3 = i by omega, show (3*i+j)%3 = j by omega]

private theorem lift_isMap (m : Nat) (hm : m < 4) (f : Nat → Nat) (h : IsMap m f) :
    IsMap (m+1) (lift f) := by
  intro i hi
  let u := i/3
  let j := i%3
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hu : u < 3^m := by dsimp [u]; rw [Nat.pow_succ] at hi; omega
  have e : i = 3*u+j := by dsimp [u,j]; omega
  have hfu := (h u hu).1
  rw [e,lift_child _ _ _ hj]
  constructor
  · rw [Nat.pow_succ]; omega
  · apply ((adjacent_child hm hu hj).map (lift f)).trans
    apply List.Perm.trans _ (adjacent_child hm hfu hj).symm
    rw [List.map_append,List.map_map,List.map_map]
    apply List.Perm.append
    · have eq : List.map ((lift f) ∘ fun y => 3*y+j) (adj m u) =
          List.map ((fun y => 3*y+j) ∘ f) (adj m u) := by
        apply List.map_congr_left
        intro x _; exact lift_child f x j hj
      rw [eq, ← List.map_map]
      exact ((h u hu).2).map _
    · have eq : List.map ((lift f) ∘ (fun l => 3*u+l)) ((List.range 3).filter (fun l => l != j)) =
          List.map (fun l => 3*f u+l) ((List.range 3).filter (fun l => l != j)) := by
        apply List.map_congr_left
        intro x hx
        exact lift_child f u x (List.mem_range.mp (List.mem_filter.mp hx).1)
      rw [eq]

private def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | k+1 => lift (iter f k)

private theorem iter_isMap (m : Nat) (f : Nat → Nat) (h : IsMap m f) (d : Nat)
    (hd : m+d ≤ 4) : IsMap (m+d) (iter f d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact lift_isMap (m+d) (by omega) (iter f d) (ih (by omega))

private def mapOK (m : Nat) (p : List Nat) : Bool := (digits m).all fun i =>
  (ar p i < 3^m) && decide (((adj m i).map (ar p)).Perm (adj m (ar p i)))

private theorem relabel {m : Nat} {a b : List Nat} (p : List Nat) (hv : mapOK m p)
    (he : (digits m).map (fun i => ar a (ar p i)) = b) :
    Possible m a → Possible m b := by
  have h : IsMap m (ar p) := by
    intro i hi
    have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
    exact ⟨of_decide_eq_true hh.1, of_decide_eq_true hh.2⟩
  rintro ⟨q,hs,ha⟩
  let t := fun k => iter (ar p) (k-m)
  have tmap (k : Nat) (hk : m ≤ k) (hl : k ≤ 4) : IsMap k (t k) := by
    have h' := iter_isMap m (ar p) h (k-m) (by omega)
    simpa [t, Nat.add_sub_of_le hk] using h'
  have child (k : Nat) (hk : m ≤ k) (i j : Nat) (hj : j < 3) :
      t (k+1) (3*i+j) = 3*t k i+j := by
    simp only [t,show k+1-m = (k-m)+1 by omega,iter,lift_child _ i j hj]
  refine ⟨fun k i => q k (t k i), ?_, ?_⟩
  · constructor
    · intro k hk hl i hi
      have hm := (tmap k hk (by omega) i hi).1
      have h0 := child k hk i 0 (by decide)
      simp at h0
      rw [h0,child k hk i 1 (by decide),child k hk i 2 (by decide)]
      exact hs.split k hk hl _ hm
    · intro k hk hl i hi; exact hs.cap k hk hl _ (tmap k hk hl i hi).1
    · intro k hk hl i hi
      have ⟨h1,h2⟩ := tmap k hk hl i hi
      have hp := (h2.map (q k)).sum_eq
      rw [List.map_map] at hp
      change _ ≤ _ + ((adj _ _).map ((q k) ∘ (t k))).sum
      rw [hp]; exact hs.cover k hk hl _ h1
  · intro i hi
    rw [← he]
    change q m (t m i) = ar ((digits m).map _) i
    rw [ar_digits _ _ _ hi]
    simpa [t,iter,ar] using ha _ (h i hi).1

private theorem reject_3_0 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 2 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 16 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 25 (by decide)).2
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 z0) (Nat.add_le_add (Nat.mul_le_mul_left 35 z1) (Nat.mul_le_mul_left 56 z3))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 z9) (Nat.mul_le_mul_left 7 z11)) (Nat.add_le_add (Nat.mul_le_mul_left 56 z14) (Nat.mul_le_mul_left 77 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z18) (Nat.add_le_add z23 (Nat.mul_le_mul_left 38 z24))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 31 z25) (Nat.mul_le_mul_left 22 z29)) (Nat.add_le_add (Nat.mul_le_mul_left 21 z31) (Nat.mul_le_mul_left 26 z34))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 z35) (Nat.add_le_add (Nat.mul_le_mul_left 73 z37) (Nat.mul_le_mul_left 16 z40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 z42) (Nat.mul_le_mul_left 51 z48)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z49) (Nat.mul_le_mul_left 112 z57)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 104 z68) (Nat.add_le_add (Nat.mul_le_mul_left 112 z72) (Nat.mul_le_mul_left 144 z79))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 188 z89) (Nat.mul_le_mul_left 18 z91)) (Nat.add_le_add (Nat.mul_le_mul_left 70 z103) (Nat.mul_le_mul_left 252 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z4) (Nat.add_le_add (Nat.mul_le_mul_left 105 z7) (Nat.mul_le_mul_left 105 z8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 157 z10) (Nat.mul_le_mul_left 3 z12)) (Nat.add_le_add (Nat.mul_le_mul_left 108 z15) (Nat.mul_le_mul_left 24 z21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 z22) (Nat.add_le_add (Nat.mul_le_mul_left 245 z27) (Nat.mul_le_mul_left 101 z28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 z29) (Nat.mul_le_mul_left 46 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 46 z36) (Nat.mul_le_mul_left 21 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z41) (Nat.add_le_add (Nat.mul_le_mul_left 146 z43) (Nat.mul_le_mul_left 27 z51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 z52) (Nat.mul_le_mul_left 292 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 198 z82) (Nat.mul_le_mul_left 308 z83)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 300 z84) (Nat.add_le_add (Nat.mul_le_mul_left 90 z90) (Nat.mul_le_mul_left 110 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 z99) (Nat.mul_le_mul_left 44 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 202 z106) (Nat.mul_le_mul_left 706 c0))))))
    clear * - cut
    omega
private theorem reject_3_1 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z64 : s 10 ≤ 0 := h.1 10 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 z0) (Nat.add_le_add (Nat.mul_le_mul_left 22 z1) (Nat.mul_le_mul_left 28 z3))) (Nat.add_le_add (Nat.mul_le_mul_left 4 z11) (Nat.add_le_add (Nat.mul_le_mul_left 28 z14) (Nat.mul_le_mul_left 19 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 z18) (Nat.add_le_add (Nat.mul_le_mul_left 19 z26) (Nat.mul_le_mul_left 15 z29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z31) (Nat.mul_le_mul_left 35 z35)) (Nat.add_le_add (Nat.mul_le_mul_left 15 z36) (Nat.mul_le_mul_left 3 z37))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 z42) (Nat.add_le_add (Nat.mul_le_mul_left 3 z47) (Nat.mul_le_mul_left 6 z48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 z49) (Nat.mul_le_mul_left 62 z55)) (Nat.add_le_add (Nat.mul_le_mul_left 86 z57) (Nat.mul_le_mul_left 24 z64)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 z68) (Nat.add_le_add (Nat.mul_le_mul_left 62 z72) (Nat.mul_le_mul_left 24 z74))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 z89) (Nat.mul_le_mul_left 66 z96)) (Nat.add_le_add (Nat.mul_le_mul_left 88 z103) (Nat.mul_le_mul_left 126 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 z4) (Nat.add_le_add (Nat.mul_le_mul_left 17 z8) (Nat.mul_le_mul_left 38 z10))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z15) (Nat.add_le_add (Nat.mul_le_mul_left 3 z20) (Nat.mul_le_mul_left 26 z21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z22) (Nat.add_le_add (Nat.mul_le_mul_left 29 z27) (Nat.mul_le_mul_left 14 z28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z30) (Nat.mul_le_mul_left 10 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 13 z38) (Nat.mul_le_mul_left 23 z40))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z41) (Nat.add_le_add (Nat.mul_le_mul_left 16 z43) (Nat.mul_le_mul_left 43 z45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 z50) (Nat.mul_le_mul_left 34 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z69) (Nat.mul_le_mul_left 28 z76)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z82) (Nat.add_le_add (Nat.mul_le_mul_left 36 z83) (Nat.mul_le_mul_left 50 z90))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 z95) (Nat.mul_le_mul_left 96 z99)) (Nat.add_le_add (Nat.mul_le_mul_left 70 z101) (Nat.mul_le_mul_left 130 c0))))))
    clear * - cut
    omega
private theorem reject_3_2 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 13 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 19 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z71 : s 17 ≤ 1 := h.1 17 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z78 : s 24 ≤ 0 := h.1 24 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z105 : 0 ≤ s 24 := Nat.zero_le _
  by_cases c0 : s 1 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z0) (Nat.mul_le_mul_left 5 z1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z2) (Nat.add_le_add (Nat.mul_le_mul_left 2 z12) (Nat.mul_le_mul_left 2 z15)))) (Nat.add_le_add (Nat.add_le_add z22 z30) (Nat.add_le_add z31 (Nat.add_le_add z32 (Nat.mul_le_mul_left 2 z33))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z34 (Nat.mul_le_mul_left 4 z36)) (Nat.add_le_add z40 (Nat.add_le_add (Nat.mul_le_mul_left 10 z54) (Nat.mul_le_mul_left 2 z71)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z73) (Nat.mul_le_mul_left 4 z74)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z75) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z3) (Nat.add_le_add (Nat.mul_le_mul_left 12 z4) (Nat.mul_le_mul_left 9 z6))) (Nat.add_le_add (Nat.mul_le_mul_left 4 z7) (Nat.add_le_add (Nat.mul_le_mul_left 20 z9) (Nat.mul_le_mul_left 3 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z14) (Nat.add_le_add (Nat.mul_le_mul_left 4 z19) (Nat.mul_le_mul_left 24 z27))) (Nat.add_le_add (Nat.mul_le_mul_left 29 z28) (Nat.add_le_add (Nat.mul_le_mul_left 29 z29) z38)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 z39) (Nat.add_le_add (Nat.mul_le_mul_left 7 z42) (Nat.mul_le_mul_left 8 z49))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z78) (Nat.add_le_add (Nat.mul_le_mul_left 68 z81) (Nat.mul_le_mul_left 88 z82)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z89) (Nat.add_le_add (Nat.mul_le_mul_left 4 z90) (Nat.mul_le_mul_left 26 z100))) (Nat.add_le_add (Nat.mul_le_mul_left 26 z101) (Nat.add_le_add (Nat.mul_le_mul_left 14 z102) (Nat.mul_le_mul_left 112 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 1 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z3) (Nat.mul_le_mul_left 3 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add z11 (Nat.mul_le_mul_left 4 z13)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z16) (Nat.add_le_add (Nat.mul_le_mul_left 4 z27) (Nat.mul_le_mul_left 7 z28))) (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.add_le_add (Nat.mul_le_mul_left 7 z37) (Nat.mul_le_mul_left 5 z39))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z42) (Nat.mul_le_mul_left 4 z46)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z81) (Nat.add_le_add (Nat.mul_le_mul_left 16 z83) (Nat.mul_le_mul_left 4 z90)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z91) (Nat.add_le_add (Nat.mul_le_mul_left 22 z100) (Nat.mul_le_mul_left 6 z101))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z102) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.mul_le_mul_left 32 c0))))))
    clear * - cut
    omega
private theorem reject_3_3 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z17 : 3 ≤ 1 + (2 * s 17 + (s 8 + (s 11 + (s 14 + (s 15 + (s 16 + (s 26 + 0))))))) := (h.2 17 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 1 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 9 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 19 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 26 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z88 : 0 ≤ s 7 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  have z107 : 0 ≤ s 26 := Nat.zero_le _
  by_cases c0 : s 2 ≤ 0
  · by_cases c1 : s 1 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z0) (Nat.add_le_add (Nat.mul_le_mul_left 63 z1) (Nat.mul_le_mul_left 63 z2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 z12) (Nat.mul_le_mul_left 17 z15)) (Nat.add_le_add (Nat.mul_le_mul_left 6 z22) (Nat.mul_le_mul_left 6 z23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z30) (Nat.add_le_add (Nat.mul_le_mul_left 16 z31) (Nat.mul_le_mul_left 16 z32))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 z33) (Nat.mul_le_mul_left 10 z34)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z35) (Nat.mul_le_mul_left 46 z36))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z37) (Nat.add_le_add (Nat.mul_le_mul_left 5 z38) (Nat.mul_le_mul_left 2 z40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z41) (Nat.mul_le_mul_left 146 z54)) (Nat.add_le_add (Nat.mul_le_mul_left 64 z73) (Nat.mul_le_mul_left 64 z74)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 z75) (Nat.add_le_add (Nat.mul_le_mul_left 18 z90) (Nat.mul_le_mul_left 8 z96))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z106) (Nat.mul_le_mul_left 4 z107)) (Nat.add_le_add (Nat.mul_le_mul_left 204 c0) (Nat.mul_le_mul_left 204 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 1 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z3 (Nat.add_le_add (Nat.mul_le_mul_left 8 z5) z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add (Nat.mul_le_mul_left 4 z11) (Nat.mul_le_mul_left 16 z13)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z16) (Nat.add_le_add (Nat.mul_le_mul_left 24 z20) (Nat.mul_le_mul_left 11 z22))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z25) (Nat.add_le_add (Nat.mul_le_mul_left 36 z28) (Nat.mul_le_mul_left 40 z37))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z39) (Nat.add_le_add (Nat.mul_le_mul_left 3 z42) (Nat.mul_le_mul_left 32 z46))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z50) (Nat.add_le_add (Nat.mul_le_mul_left 9 z53) (Nat.mul_le_mul_left 26 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z88) (Nat.add_le_add (Nat.mul_le_mul_left 34 z90) (Nat.mul_le_mul_left 112 z91))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 94 z100) (Nat.mul_le_mul_left 6 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z102) (Nat.mul_le_mul_left 144 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 2 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z3 (Nat.add_le_add (Nat.mul_le_mul_left 8 z4) z6)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z9) (Nat.add_le_add (Nat.mul_le_mul_left 4 z10) (Nat.mul_le_mul_left 16 z14)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z17) (Nat.add_le_add (Nat.mul_le_mul_left 24 z19) (Nat.mul_le_mul_left 11 z23))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z26) (Nat.add_le_add (Nat.mul_le_mul_left 36 z29) (Nat.mul_le_mul_left 40 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z39) (Nat.add_le_add (Nat.mul_le_mul_left 3 z42) (Nat.mul_le_mul_left 32 z47))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z49) (Nat.add_le_add (Nat.mul_le_mul_left 9 z52) (Nat.mul_le_mul_left 26 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z89) (Nat.add_le_add (Nat.mul_le_mul_left 34 z90) (Nat.mul_le_mul_left 112 z92))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z100) (Nat.mul_le_mul_left 94 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z102) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
private theorem reject_3_4 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 16 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z64 : s 10 ≤ 0 := h.1 10 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z96 : 0 ≤ s 15 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z0) (Nat.add_le_add (Nat.mul_le_mul_left 10 z2) (Nat.mul_le_mul_left 32 z3))) (Nat.add_le_add z4 (Nat.add_le_add z7 (Nat.mul_le_mul_left 10 z9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z14) (Nat.add_le_add (Nat.mul_le_mul_left 37 z16) z21)) (Nat.add_le_add (Nat.add_le_add z24 (Nat.mul_le_mul_left 37 z26)) (Nat.add_le_add (Nat.mul_le_mul_left 40 z35) (Nat.mul_le_mul_left 26 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 z40) (Nat.add_le_add (Nat.mul_le_mul_left 40 z42) (Nat.mul_le_mul_left 35 z50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 58 z55) (Nat.mul_le_mul_left 112 z57)) (Nat.add_le_add (Nat.mul_le_mul_left 58 z72) (Nat.mul_le_mul_left 76 z79)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z89) (Nat.add_le_add (Nat.mul_le_mul_left 14 z91) (Nat.mul_le_mul_left 32 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z96) (Nat.mul_le_mul_left 14 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 68 z103) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 z8) (Nat.add_le_add (Nat.mul_le_mul_left 26 z11) (Nat.mul_le_mul_left 35 z13))) (Nat.add_le_add (Nat.mul_le_mul_left 40 z15) (Nat.add_le_add (Nat.mul_le_mul_left 35 z23) (Nat.mul_le_mul_left 46 z27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z29) (Nat.add_le_add (Nat.mul_le_mul_left 32 z30) z31)) (Nat.add_le_add (Nat.add_le_add z34 (Nat.mul_le_mul_left 10 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 32 z41) (Nat.mul_le_mul_left 37 z43))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z48 (Nat.add_le_add z51 (Nat.mul_le_mul_left 37 z53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z62) (Nat.mul_le_mul_left 14 z64)) (Nat.add_le_add (Nat.mul_le_mul_left 32 z68) (Nat.mul_le_mul_left 32 z69)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z74) (Nat.add_le_add (Nat.mul_le_mul_left 68 z76) (Nat.mul_le_mul_left 58 z82))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 z84) (Nat.mul_le_mul_left 58 z99)) (Nat.add_le_add (Nat.mul_le_mul_left 76 z106) (Nat.mul_le_mul_left 144 c0))))))
    clear * - cut
    omega
private theorem reject_3_5 : ¬ Possible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 0 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 1 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 1 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 0 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 1 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 1 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 1 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z17 : 3 ≤ 1 + (2 * s 17 + (s 8 + (s 11 + (s 14 + (s 15 + (s 16 + (s 26 + 0))))))) := (h.2 17 (by decide)).1
  have z19 : 3 ≤ 0 + (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) := (h.2 19 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z22 : 3 ≤ 1 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 1 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 10 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 10 := (h.2 4 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z33 : (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 6 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 10 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 8 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z39 : (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) + 6 ≤ 8 := (h.2 12 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 15 (by decide)).2
  have z46 : (2 * s 19 + (s 1 + (s 10 + (s 18 + (s 20 + (s 22 + (s 25 + 0))))))) + 6 ≤ 10 := (h.2 19 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 20 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z54 : s 0 ≤ 0 := h.1 0 (by decide)
  have z63 : s 9 ≤ 0 := h.1 9 (by decide)
  have z73 : s 19 ≤ 0 := h.1 19 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z75 : s 21 ≤ 0 := h.1 21 (by decide)
  have z78 : s 24 ≤ 0 := h.1 24 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z100 : 0 ≤ s 19 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z105 : 0 ≤ s 24 := Nat.zero_le _
  by_cases c0 : s 1 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 z0) (Nat.add_le_add (Nat.mul_le_mul_left 18 z1) (Nat.mul_le_mul_left 18 z2))) (Nat.add_le_add (Nat.mul_le_mul_left 5 z12) (Nat.add_le_add (Nat.mul_le_mul_left 5 z15) z22))) (Nat.add_le_add (Nat.add_le_add z23 (Nat.add_le_add z25 z26)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z30) (Nat.mul_le_mul_left 4 z31)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z32) (Nat.mul_le_mul_left 3 z33))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z34) (Nat.add_le_add (Nat.mul_le_mul_left 4 z35) (Nat.mul_le_mul_left 12 z36))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z38) (Nat.mul_le_mul_left 42 z54)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 z73) (Nat.add_le_add (Nat.mul_le_mul_left 18 z74) (Nat.mul_le_mul_left 4 z75))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z78) (Nat.mul_le_mul_left 6 z90)) (Nat.add_le_add (Nat.mul_le_mul_left 56 c0) (Nat.mul_le_mul_left 56 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      by_cases c2 : s 10 ≤ 0
      · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z3) (Nat.mul_le_mul_left 3 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z9) (Nat.mul_le_mul_left 5 z10))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z19) (Nat.mul_le_mul_left 2 z23)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z26) (Nat.add_le_add (Nat.mul_le_mul_left 7 z27) (Nat.mul_le_mul_left 5 z29))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z39) (Nat.mul_le_mul_left 2 z42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z47) (Nat.mul_le_mul_left 3 z49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z52) (Nat.mul_le_mul_left 10 z73)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z81) (Nat.add_le_add (Nat.mul_le_mul_left 20 c1) (Nat.mul_le_mul_left 20 c2))))))
        clear * - cut
        omega
      · have c2 : 1 ≤ s 10 := Nat.lt_of_not_ge c2
        have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z4) (Nat.mul_le_mul_left 3 z7)) (Nat.add_le_add z14 (Nat.add_le_add z17 (Nat.mul_le_mul_left 7 z28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.add_le_add z30 z33)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 3 z38) z49)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z52 (Nat.mul_le_mul_left 12 z81)) (Nat.add_le_add (Nat.mul_le_mul_left 14 z82) (Nat.add_le_add (Nat.mul_le_mul_left 6 z90) (Nat.mul_le_mul_left 10 z92)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 z100) (Nat.add_le_add (Nat.mul_le_mul_left 6 z101) (Nat.mul_le_mul_left 2 z102))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.add_le_add (Nat.mul_le_mul_left 16 c1) (Nat.mul_le_mul_left 16 c2))))))
        clear * - cut
        omega
  · have c0 : 1 ≤ s 1 := Nat.lt_of_not_ge c0
    by_cases c1 : s 11 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z3) (Nat.mul_le_mul_left 2 z6)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z9) (Nat.mul_le_mul_left 5 z11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z20) (Nat.mul_le_mul_left 3 z22)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z25) (Nat.add_le_add (Nat.mul_le_mul_left 3 z27) (Nat.mul_le_mul_left 5 z28))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z39) (Nat.mul_le_mul_left 3 z42)) (Nat.add_le_add (Nat.mul_le_mul_left 7 z46) (Nat.mul_le_mul_left 2 z50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z53) (Nat.mul_le_mul_left 10 z63)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z100) (Nat.add_le_add (Nat.mul_le_mul_left 20 c0) (Nat.mul_le_mul_left 20 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 11 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z5) (Nat.mul_le_mul_left 3 z8)) (Nat.add_le_add z13 (Nat.add_le_add z16 (Nat.mul_le_mul_left 3 z28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z29) (Nat.add_le_add z30 z33)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 3 z38) z50)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z53 (Nat.mul_le_mul_left 12 z81)) (Nat.add_le_add (Nat.mul_le_mul_left 14 z83) (Nat.add_le_add (Nat.mul_le_mul_left 6 z90) (Nat.mul_le_mul_left 10 z91)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z100) (Nat.add_le_add (Nat.mul_le_mul_left 12 z101) (Nat.mul_le_mul_left 2 z102))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z105) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
private theorem reject_3_6 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z15 : 3 ≤ 0 + (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) := (h.2 15 (by decide)).1
  have z16 : 3 ≤ 1 + (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) := (h.2 16 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 10 := (h.2 8 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 9 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 14 (by decide)).2
  have z42 : (2 * s 15 + (s 6 + (s 9 + (s 12 + (s 16 + (s 17 + (s 24 + 0))))))) + 6 ≤ 10 := (h.2 15 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 26 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z69 : s 15 ≤ 0 := h.1 15 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 184 z0) (Nat.add_le_add (Nat.mul_le_mul_left 155 z1) (Nat.mul_le_mul_left 219 z2))) (Nat.add_le_add (Nat.mul_le_mul_left 24 z11) (Nat.add_le_add (Nat.mul_le_mul_left 126 z13) (Nat.mul_le_mul_left 56 z16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 z21) (Nat.add_le_add (Nat.mul_le_mul_left 16 z22) (Nat.mul_le_mul_left 10 z23))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z25) (Nat.mul_le_mul_left 80 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 69 z31) (Nat.mul_le_mul_left 79 z34))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z36) (Nat.add_le_add (Nat.mul_le_mul_left 175 z37) (Nat.mul_le_mul_left 80 z41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 z45) z47) (Nat.add_le_add (Nat.mul_le_mul_left 25 z51) (Nat.mul_le_mul_left 390 z55)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 140 z62) (Nat.add_le_add (Nat.mul_le_mul_left 20 z69) (Nat.mul_le_mul_left 170 z72))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 z74) (Nat.mul_le_mul_left 160 z76)) (Nat.add_le_add (Nat.mul_le_mul_left 640 c0) (Nat.mul_le_mul_left 800 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 z3) (Nat.add_le_add (Nat.mul_le_mul_left 16 z4) (Nat.mul_le_mul_left 29 z7))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z9) (Nat.mul_le_mul_left 47 z10)) (Nat.add_le_add (Nat.mul_le_mul_left 48 z14) (Nat.mul_le_mul_left 32 z18)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z23) (Nat.add_le_add (Nat.mul_le_mul_left 22 z24) (Nat.mul_le_mul_left 67 z27))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 43 z28) (Nat.mul_le_mul_left 105 z29)) (Nat.add_le_add (Nat.mul_le_mul_left 16 z35) (Nat.mul_le_mul_left 16 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 z40) (Nat.add_le_add (Nat.mul_le_mul_left 16 z42) (Nat.mul_le_mul_left 45 z48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 z49) (Nat.mul_le_mul_left 15 z52)) (Nat.add_le_add (Nat.mul_le_mul_left 44 z68) (Nat.mul_le_mul_left 192 z81)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 166 z82) (Nat.add_le_add (Nat.mul_le_mul_left 108 z89) (Nat.mul_le_mul_left 32 z92))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 z99) (Nat.mul_le_mul_left 80 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 122 z103) (Nat.mul_le_mul_left 352 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z4 (Nat.add_le_add (Nat.mul_le_mul_left 8 z7) (Nat.mul_le_mul_left 49 z8))) (Nat.add_le_add (Nat.mul_le_mul_left 71 z10) (Nat.add_le_add (Nat.mul_le_mul_left 49 z15) (Nat.mul_le_mul_left 41 z20)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 z21) (Nat.add_le_add (Nat.mul_le_mul_left 34 z24) (Nat.mul_le_mul_left 140 z27))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 z29) (Nat.mul_le_mul_left 80 z36)) (Nat.add_le_add (Nat.mul_le_mul_left 10 z40) (Nat.mul_le_mul_left 52 z43))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 z45) (Nat.add_le_add (Nat.mul_le_mul_left 18 z50) (Nat.mul_le_mul_left 14 z52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 z53) (Nat.mul_le_mul_left 28 z62)) (Nat.add_le_add (Nat.mul_le_mul_left 92 z82) (Nat.mul_le_mul_left 114 z83)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 z84) (Nat.add_le_add (Nat.mul_le_mul_left 278 z90) (Nat.mul_le_mul_left 28 z95))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 300 z99) (Nat.mul_le_mul_left 112 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 84 z106) (Nat.mul_le_mul_left 490 c0))))))
    clear * - cut
    omega
private theorem reject_3_7 : ¬ Possible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 0 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 2 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z8 : 3 ≤ 0 + (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) := (h.2 8 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z11 : 3 ≤ 1 + (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) := (h.2 11 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z14 : 3 ≤ 0 + (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) := (h.2 14 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 9 := (h.2 3 (by decide)).2
  have z31 : (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 4 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z35 : (2 * s 8 + (s 2 + (s 5 + (s 6 + (s 7 + (s 17 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 8 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z38 : (2 * s 11 + (s 2 + (s 9 + (s 10 + (s 14 + (s 17 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 11 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z41 : (2 * s 14 + (s 5 + (s 11 + (s 12 + (s 13 + (s 17 + (s 23 + 0))))))) + 6 ≤ 9 := (h.2 14 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z53 : (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 26 (by decide)).2
  have z57 : s 3 ≤ 0 := h.1 3 (by decide)
  have z62 : s 8 ≤ 0 := h.1 8 (by decide)
  have z68 : s 14 ≤ 0 := h.1 14 (by decide)
  have z72 : s 18 ≤ 0 := h.1 18 (by decide)
  have z79 : s 25 ≤ 0 := h.1 25 (by decide)
  have z84 : 0 ≤ s 3 := Nat.zero_le _
  have z88 : 0 ≤ s 7 := Nat.zero_le _
  have z89 : 0 ≤ s 8 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z95 : 0 ≤ s 14 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z101 : 0 ≤ s 20 := Nat.zero_le _
  have z102 : 0 ≤ s 21 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 5 ≤ 0
  · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z2) (Nat.add_le_add (Nat.mul_le_mul_left 6 z3) (Nat.mul_le_mul_left 8 z4))) (Nat.add_le_add (Nat.mul_le_mul_left 6 z5) (Nat.add_le_add (Nat.mul_le_mul_left 6 z8) (Nat.mul_le_mul_left 9 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z14) (Nat.add_le_add (Nat.mul_le_mul_left 5 z23) (Nat.mul_le_mul_left 9 z25))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z27) (Nat.mul_le_mul_left 5 z28)) (Nat.add_le_add (Nat.mul_le_mul_left 9 z34) (Nat.mul_le_mul_left 6 z38))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 z40) (Nat.add_le_add (Nat.mul_le_mul_left 8 z47) (Nat.mul_le_mul_left 3 z48))) (Nat.add_le_add (Nat.mul_le_mul_left 5 z49) (Nat.add_le_add (Nat.mul_le_mul_left 6 z53) (Nat.mul_le_mul_left 20 z57)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z62) (Nat.add_le_add (Nat.mul_le_mul_left 8 z68) (Nat.mul_le_mul_left 2 z91))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z99) (Nat.mul_le_mul_left 18 z101)) (Nat.add_le_add (Nat.mul_le_mul_left 2 z106) (Nat.mul_le_mul_left 48 c0))))))
    clear * - cut
    omega
  · have c0 : 1 ≤ s 5 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 z0) (Nat.add_le_add (Nat.mul_le_mul_left 2 z1) (Nat.mul_le_mul_left 3 z7))) (Nat.add_le_add (Nat.mul_le_mul_left 3 z11) (Nat.add_le_add (Nat.mul_le_mul_left 3 z13) (Nat.mul_le_mul_left 6 z20)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 z21) (Nat.add_le_add (Nat.mul_le_mul_left 4 z22) (Nat.mul_le_mul_left 5 z26))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z29) (Nat.mul_le_mul_left 4 z30)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z31) (Nat.mul_le_mul_left 6 z35))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z41) (Nat.mul_le_mul_left 6 z45))) (Nat.add_le_add (Nat.mul_le_mul_left 8 z50) (Nat.add_le_add (Nat.mul_le_mul_left 2 z52) (Nat.mul_le_mul_left 4 z72)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z79) (Nat.add_le_add (Nat.mul_le_mul_left 2 z84) (Nat.mul_le_mul_left 4 z88))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 z89) (Nat.mul_le_mul_left 6 z95)) (Nat.add_le_add (Nat.mul_le_mul_left 8 z102) (Nat.mul_le_mul_left 30 c0))))))
    clear * - cut
    omega
private theorem reject_3_8 : ¬ Possible 3 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] := by
  rintro ⟨q,hs,ha⟩
  let s : Nat → Nat := fun i => q 4 (3*i+0)
  have h : Admissible 3 [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1] s := sliceOK 3 (by decide) q hs _ ha 0 (by decide)
  have z0 : 3 ≤ 1 + (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) := (h.2 0 (by decide)).1
  have z1 : 3 ≤ 0 + (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) := (h.2 1 (by decide)).1
  have z2 : 3 ≤ 1 + (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) := (h.2 2 (by decide)).1
  have z3 : 3 ≤ 1 + (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) := (h.2 3 (by decide)).1
  have z4 : 3 ≤ 1 + (2 * s 4 + (s 1 + (s 3 + (s 5 + (s 7 + (s 13 + (s 22 + 0))))))) := (h.2 4 (by decide)).1
  have z5 : 3 ≤ 1 + (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) := (h.2 5 (by decide)).1
  have z6 : 3 ≤ 1 + (2 * s 6 + (s 0 + (s 3 + (s 7 + (s 8 + (s 15 + (s 24 + 0))))))) := (h.2 6 (by decide)).1
  have z7 : 3 ≤ 1 + (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) := (h.2 7 (by decide)).1
  have z9 : 3 ≤ 1 + (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) := (h.2 9 (by decide)).1
  have z10 : 3 ≤ 0 + (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) := (h.2 10 (by decide)).1
  have z12 : 3 ≤ 1 + (2 * s 12 + (s 3 + (s 9 + (s 13 + (s 14 + (s 15 + (s 21 + 0))))))) := (h.2 12 (by decide)).1
  have z13 : 3 ≤ 1 + (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) := (h.2 13 (by decide)).1
  have z18 : 3 ≤ 0 + (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) := (h.2 18 (by decide)).1
  have z20 : 3 ≤ 0 + (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) := (h.2 20 (by decide)).1
  have z21 : 3 ≤ 1 + (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) := (h.2 21 (by decide)).1
  have z22 : 3 ≤ 0 + (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) := (h.2 22 (by decide)).1
  have z23 : 3 ≤ 1 + (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) := (h.2 23 (by decide)).1
  have z24 : 3 ≤ 1 + (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) := (h.2 24 (by decide)).1
  have z25 : 3 ≤ 0 + (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) := (h.2 25 (by decide)).1
  have z26 : 3 ≤ 1 + (2 * s 26 + (s 8 + (s 17 + (s 20 + (s 23 + (s 24 + (s 25 + 0))))))) := (h.2 26 (by decide)).1
  have z27 : (2 * s 0 + (s 1 + (s 2 + (s 3 + (s 6 + (s 9 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 0 (by decide)).2
  have z28 : (2 * s 1 + (s 0 + (s 2 + (s 4 + (s 7 + (s 10 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 1 (by decide)).2
  have z29 : (2 * s 2 + (s 0 + (s 1 + (s 5 + (s 8 + (s 11 + (s 20 + 0))))))) + 6 ≤ 8 := (h.2 2 (by decide)).2
  have z30 : (2 * s 3 + (s 0 + (s 4 + (s 5 + (s 6 + (s 12 + (s 21 + 0))))))) + 6 ≤ 10 := (h.2 3 (by decide)).2
  have z32 : (2 * s 5 + (s 2 + (s 3 + (s 4 + (s 8 + (s 14 + (s 23 + 0))))))) + 6 ≤ 10 := (h.2 5 (by decide)).2
  have z34 : (2 * s 7 + (s 1 + (s 4 + (s 6 + (s 8 + (s 16 + (s 25 + 0))))))) + 6 ≤ 8 := (h.2 7 (by decide)).2
  have z36 : (2 * s 9 + (s 0 + (s 10 + (s 11 + (s 12 + (s 15 + (s 18 + 0))))))) + 6 ≤ 8 := (h.2 9 (by decide)).2
  have z37 : (2 * s 10 + (s 1 + (s 9 + (s 11 + (s 13 + (s 16 + (s 19 + 0))))))) + 6 ≤ 9 := (h.2 10 (by decide)).2
  have z40 : (2 * s 13 + (s 4 + (s 10 + (s 12 + (s 14 + (s 16 + (s 22 + 0))))))) + 6 ≤ 8 := (h.2 13 (by decide)).2
  have z43 : (2 * s 16 + (s 7 + (s 10 + (s 13 + (s 15 + (s 17 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 16 (by decide)).2
  have z45 : (2 * s 18 + (s 0 + (s 9 + (s 19 + (s 20 + (s 21 + (s 24 + 0))))))) + 6 ≤ 9 := (h.2 18 (by decide)).2
  have z47 : (2 * s 20 + (s 2 + (s 11 + (s 18 + (s 19 + (s 23 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 20 (by decide)).2
  have z48 : (2 * s 21 + (s 3 + (s 12 + (s 18 + (s 22 + (s 23 + (s 24 + 0))))))) + 6 ≤ 8 := (h.2 21 (by decide)).2
  have z49 : (2 * s 22 + (s 4 + (s 13 + (s 19 + (s 21 + (s 23 + (s 25 + 0))))))) + 6 ≤ 9 := (h.2 22 (by decide)).2
  have z50 : (2 * s 23 + (s 5 + (s 14 + (s 20 + (s 21 + (s 22 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 23 (by decide)).2
  have z51 : (2 * s 24 + (s 6 + (s 15 + (s 18 + (s 21 + (s 25 + (s 26 + 0))))))) + 6 ≤ 8 := (h.2 24 (by decide)).2
  have z52 : (2 * s 25 + (s 7 + (s 16 + (s 19 + (s 22 + (s 24 + (s 26 + 0))))))) + 6 ≤ 9 := (h.2 25 (by decide)).2
  have z55 : s 1 ≤ 0 := h.1 1 (by decide)
  have z74 : s 20 ≤ 0 := h.1 20 (by decide)
  have z76 : s 22 ≤ 0 := h.1 22 (by decide)
  have z81 : 0 ≤ s 0 := Nat.zero_le _
  have z82 : 0 ≤ s 1 := Nat.zero_le _
  have z83 : 0 ≤ s 2 := Nat.zero_le _
  have z87 : 0 ≤ s 6 := Nat.zero_le _
  have z90 : 0 ≤ s 9 := Nat.zero_le _
  have z91 : 0 ≤ s 10 := Nat.zero_le _
  have z92 : 0 ≤ s 11 := Nat.zero_le _
  have z97 : 0 ≤ s 16 := Nat.zero_le _
  have z99 : 0 ≤ s 18 := Nat.zero_le _
  have z103 : 0 ≤ s 22 := Nat.zero_le _
  have z106 : 0 ≤ s 25 := Nat.zero_le _
  by_cases c0 : s 0 ≤ 0
  · by_cases c1 : s 2 ≤ 0
    · have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 z0) (Nat.mul_le_mul_left 5 z1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 z2) z13)) (Nat.add_le_add (Nat.add_le_add z21 z22) (Nat.add_le_add z23 (Nat.add_le_add z25 (Nat.mul_le_mul_left 2 z30))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z32) (Nat.mul_le_mul_left 3 z34)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z37) (Nat.add_le_add (Nat.mul_le_mul_left 2 z45) (Nat.mul_le_mul_left 2 z47)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 z55) (Nat.mul_le_mul_left 6 z76)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z97) (Nat.add_le_add (Nat.mul_le_mul_left 16 c0) (Nat.mul_le_mul_left 16 c1))))))
      clear * - cut
      omega
    · have c1 : 1 ≤ s 2 := Nat.lt_of_not_ge c1
      have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 z3) (Nat.add_le_add (Nat.mul_le_mul_left 17 z4) (Nat.mul_le_mul_left 40 z6))) (Nat.add_le_add (Nat.mul_le_mul_left 17 z7) (Nat.add_le_add (Nat.mul_le_mul_left 12 z9) (Nat.mul_le_mul_left 8 z10)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 z18) (Nat.add_le_add (Nat.mul_le_mul_left 8 z22) (Nat.mul_le_mul_left 11 z23))) (Nat.add_le_add (Nat.mul_le_mul_left 8 z25) (Nat.add_le_add (Nat.mul_le_mul_left 11 z26) (Nat.mul_le_mul_left 96 z27))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 88 z28) (Nat.add_le_add (Nat.mul_le_mul_left 68 z29) (Nat.mul_le_mul_left 11 z40))) (Nat.add_le_add (Nat.mul_le_mul_left 11 z43) (Nat.add_le_add (Nat.mul_le_mul_left 41 z48) (Nat.mul_le_mul_left 41 z51)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 z74) (Nat.add_le_add (Nat.mul_le_mul_left 192 z81) (Nat.mul_le_mul_left 298 z82))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 82 z91) (Nat.mul_le_mul_left 48 z92)) (Nat.add_le_add (Nat.mul_le_mul_left 38 z99) (Nat.mul_le_mul_left 320 c1))))))
      clear * - cut
      omega
  · have c0 : 1 ≤ s 0 := Nat.lt_of_not_ge c0
    have cut := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z4 (Nat.add_le_add (Nat.mul_le_mul_left 2 z5) z7)) (Nat.add_le_add (Nat.mul_le_mul_left 3 z10) (Nat.add_le_add (Nat.mul_le_mul_left 2 z12) (Nat.mul_le_mul_left 3 z20)))) (Nat.add_le_add (Nat.add_le_add z21 (Nat.add_le_add z24 (Nat.mul_le_mul_left 6 z27))) (Nat.add_le_add z28 (Nat.add_le_add (Nat.mul_le_mul_left 3 z29) (Nat.mul_le_mul_left 3 z36))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 z40) (Nat.add_le_add z45 (Nat.mul_le_mul_left 2 z49))) (Nat.add_le_add (Nat.mul_le_mul_left 2 z50) (Nat.add_le_add (Nat.mul_le_mul_left 2 z52) (Nat.mul_le_mul_left 6 z82)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 z83) (Nat.add_le_add (Nat.mul_le_mul_left 4 z87) (Nat.mul_le_mul_left 8 z90))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 z99) (Nat.mul_le_mul_left 8 z103)) (Nat.add_le_add (Nat.mul_le_mul_left 4 z106) (Nat.mul_le_mul_left 20 c0))))))
    clear * - cut
    omega

private theorem symmetry_0 : mapOK 1 [0, 2, 1] := by decide +kernel
private theorem symmetry_1 : mapOK 1 [1, 0, 2] := by decide +kernel
private theorem symmetry_2 : mapOK 1 [1, 2, 0] := by decide +kernel
private theorem symmetry_3 : mapOK 1 [2, 0, 1] := by decide +kernel
private theorem symmetry_4 : mapOK 1 [2, 1, 0] := by decide +kernel
private theorem symmetry_5 : mapOK 2 [0, 1, 2, 6, 7, 8, 3, 4, 5] := by decide +kernel
private theorem symmetry_6 : mapOK 2 [0, 2, 1, 3, 5, 4, 6, 8, 7] := by decide +kernel
private theorem symmetry_7 : mapOK 2 [0, 2, 1, 6, 8, 7, 3, 5, 4] := by decide +kernel
private theorem symmetry_8 : mapOK 2 [1, 0, 2, 4, 3, 5, 7, 6, 8] := by decide +kernel
private theorem symmetry_9 : mapOK 2 [1, 0, 2, 7, 6, 8, 4, 3, 5] := by decide +kernel
private theorem symmetry_10 : mapOK 2 [1, 2, 0, 4, 5, 3, 7, 8, 6] := by decide +kernel
private theorem symmetry_11 : mapOK 2 [1, 2, 0, 7, 8, 6, 4, 5, 3] := by decide +kernel
private theorem symmetry_12 : mapOK 2 [2, 0, 1, 5, 3, 4, 8, 6, 7] := by decide +kernel
private theorem symmetry_13 : mapOK 2 [2, 0, 1, 8, 6, 7, 5, 3, 4] := by decide +kernel
private theorem symmetry_14 : mapOK 2 [2, 1, 0, 5, 4, 3, 8, 7, 6] := by decide +kernel
private theorem symmetry_15 : mapOK 2 [2, 1, 0, 8, 7, 6, 5, 4, 3] := by decide +kernel
private theorem symmetry_16 : mapOK 2 [3, 0, 6, 4, 1, 7, 5, 2, 8] := by decide +kernel
private theorem symmetry_17 : mapOK 2 [3, 0, 6, 5, 2, 8, 4, 1, 7] := by decide +kernel
private theorem symmetry_18 : mapOK 2 [3, 6, 0, 4, 7, 1, 5, 8, 2] := by decide +kernel
private theorem symmetry_19 : mapOK 2 [3, 6, 0, 5, 8, 2, 4, 7, 1] := by decide +kernel
private theorem symmetry_20 : mapOK 2 [4, 1, 7, 5, 2, 8, 3, 0, 6] := by decide +kernel
private theorem symmetry_21 : mapOK 2 [4, 7, 1, 3, 6, 0, 5, 8, 2] := by decide +kernel
private theorem symmetry_22 : mapOK 2 [4, 7, 1, 5, 8, 2, 3, 6, 0] := by decide +kernel
private theorem symmetry_23 : mapOK 2 [5, 8, 2, 3, 6, 0, 4, 7, 1] := by decide +kernel
private theorem symmetry_24 : mapOK 2 [5, 8, 2, 4, 7, 1, 3, 6, 0] := by decide +kernel
private theorem symmetry_25 : mapOK 2 [6, 0, 3, 7, 1, 4, 8, 2, 5] := by decide +kernel
private theorem symmetry_26 : mapOK 2 [6, 0, 3, 8, 2, 5, 7, 1, 4] := by decide +kernel
private theorem symmetry_27 : mapOK 2 [7, 1, 4, 8, 2, 5, 6, 0, 3] := by decide +kernel
private theorem symmetry_28 : mapOK 3 [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 14, 13, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 26, 25] := by decide +kernel
private theorem symmetry_29 : mapOK 3 [0, 3, 6, 1, 4, 7, 2, 5, 8, 9, 12, 15, 10, 13, 16, 11, 14, 17, 18, 21, 24, 19, 22, 25, 20, 23, 26] := by decide +kernel
private theorem symmetry_30 : mapOK 3 [0, 3, 6, 2, 5, 8, 1, 4, 7, 9, 12, 15, 11, 14, 17, 10, 13, 16, 18, 21, 24, 20, 23, 26, 19, 22, 25] := by decide +kernel
private theorem symmetry_31 : mapOK 3 [1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 20, 22, 21, 23, 25, 24, 26] := by decide +kernel
private theorem symmetry_32 : mapOK 3 [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24] := by decide +kernel
private theorem symmetry_33 : mapOK 3 [1, 4, 7, 0, 3, 6, 2, 5, 8, 10, 13, 16, 9, 12, 15, 11, 14, 17, 19, 22, 25, 18, 21, 24, 20, 23, 26] := by decide +kernel
private theorem symmetry_34 : mapOK 3 [1, 4, 7, 2, 5, 8, 0, 3, 6, 10, 13, 16, 11, 14, 17, 9, 12, 15, 19, 22, 25, 20, 23, 26, 18, 21, 24] := by decide +kernel
private theorem symmetry_35 : mapOK 3 [10, 11, 9, 13, 14, 12, 16, 17, 15, 1, 2, 0, 4, 5, 3, 7, 8, 6, 19, 20, 18, 22, 23, 21, 25, 26, 24] := by decide +kernel
private theorem symmetry_36 : mapOK 3 [10, 9, 11, 13, 12, 14, 16, 15, 17, 1, 0, 2, 4, 3, 5, 7, 6, 8, 19, 18, 20, 22, 21, 23, 25, 24, 26] := by decide +kernel
private theorem symmetry_37 : mapOK 3 [11, 10, 9, 14, 13, 12, 17, 16, 15, 2, 1, 0, 5, 4, 3, 8, 7, 6, 20, 19, 18, 23, 22, 21, 26, 25, 24] := by decide +kernel
private theorem symmetry_38 : mapOK 3 [11, 9, 10, 14, 12, 13, 17, 15, 16, 2, 0, 1, 5, 3, 4, 8, 6, 7, 20, 18, 19, 23, 21, 22, 26, 24, 25] := by decide +kernel
private theorem symmetry_39 : mapOK 3 [18, 21, 24, 0, 3, 6, 9, 12, 15, 19, 22, 25, 1, 4, 7, 10, 13, 16, 20, 23, 26, 2, 5, 8, 11, 14, 17] := by decide +kernel
private theorem symmetry_40 : mapOK 3 [18, 21, 24, 0, 3, 6, 9, 12, 15, 20, 23, 26, 2, 5, 8, 11, 14, 17, 19, 22, 25, 1, 4, 7, 10, 13, 16] := by decide +kernel
private theorem symmetry_41 : mapOK 3 [19, 22, 25, 1, 4, 7, 10, 13, 16, 20, 23, 26, 2, 5, 8, 11, 14, 17, 18, 21, 24, 0, 3, 6, 9, 12, 15] := by decide +kernel
private theorem symmetry_42 : mapOK 3 [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25] := by decide +kernel
private theorem symmetry_43 : mapOK 3 [2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15, 20, 19, 18, 23, 22, 21, 26, 25, 24] := by decide +kernel
private theorem symmetry_44 : mapOK 3 [2, 5, 8, 0, 3, 6, 1, 4, 7, 11, 14, 17, 9, 12, 15, 10, 13, 16, 20, 23, 26, 18, 21, 24, 19, 22, 25] := by decide +kernel
private theorem symmetry_45 : mapOK 3 [2, 5, 8, 1, 4, 7, 0, 3, 6, 11, 14, 17, 10, 13, 16, 9, 12, 15, 20, 23, 26, 19, 22, 25, 18, 21, 24] := by decide +kernel
private theorem symmetry_46 : mapOK 3 [21, 18, 24, 3, 0, 6, 12, 9, 15, 22, 19, 25, 4, 1, 7, 13, 10, 16, 23, 20, 26, 5, 2, 8, 14, 11, 17] := by decide +kernel
private theorem symmetry_47 : mapOK 3 [21, 18, 24, 3, 0, 6, 12, 9, 15, 23, 20, 26, 5, 2, 8, 14, 11, 17, 22, 19, 25, 4, 1, 7, 13, 10, 16] := by decide +kernel
private theorem symmetry_48 : mapOK 3 [22, 19, 25, 4, 1, 7, 13, 10, 16, 21, 18, 24, 3, 0, 6, 12, 9, 15, 23, 20, 26, 5, 2, 8, 14, 11, 17] := by decide +kernel
private theorem symmetry_49 : mapOK 3 [22, 19, 25, 4, 1, 7, 13, 10, 16, 23, 20, 26, 5, 2, 8, 14, 11, 17, 21, 18, 24, 3, 0, 6, 12, 9, 15] := by decide +kernel
private theorem symmetry_50 : mapOK 3 [23, 20, 26, 5, 2, 8, 14, 11, 17, 21, 18, 24, 3, 0, 6, 12, 9, 15, 22, 19, 25, 4, 1, 7, 13, 10, 16] := by decide +kernel
private theorem symmetry_51 : mapOK 3 [23, 20, 26, 5, 2, 8, 14, 11, 17, 22, 19, 25, 4, 1, 7, 13, 10, 16, 21, 18, 24, 3, 0, 6, 12, 9, 15] := by decide +kernel
private theorem symmetry_52 : mapOK 3 [3, 0, 6, 4, 1, 7, 5, 2, 8, 12, 9, 15, 13, 10, 16, 14, 11, 17, 21, 18, 24, 22, 19, 25, 23, 20, 26] := by decide +kernel
private theorem symmetry_53 : mapOK 3 [3, 0, 6, 5, 2, 8, 4, 1, 7, 12, 9, 15, 14, 11, 17, 13, 10, 16, 21, 18, 24, 23, 20, 26, 22, 19, 25] := by decide +kernel
private theorem symmetry_54 : mapOK 3 [4, 1, 7, 3, 0, 6, 5, 2, 8, 13, 10, 16, 12, 9, 15, 14, 11, 17, 22, 19, 25, 21, 18, 24, 23, 20, 26] := by decide +kernel
private theorem symmetry_55 : mapOK 3 [4, 1, 7, 5, 2, 8, 3, 0, 6, 13, 10, 16, 14, 11, 17, 12, 9, 15, 22, 19, 25, 23, 20, 26, 21, 18, 24] := by decide +kernel
private theorem symmetry_56 : mapOK 3 [5, 2, 8, 3, 0, 6, 4, 1, 7, 14, 11, 17, 12, 9, 15, 13, 10, 16, 23, 20, 26, 21, 18, 24, 22, 19, 25] := by decide +kernel
private theorem symmetry_57 : mapOK 3 [5, 2, 8, 4, 1, 7, 3, 0, 6, 14, 11, 17, 13, 10, 16, 12, 9, 15, 23, 20, 26, 22, 19, 25, 21, 18, 24] := by decide +kernel
private theorem symmetry_58 : mapOK 3 [6, 0, 3, 7, 1, 4, 8, 2, 5, 15, 9, 12, 16, 10, 13, 17, 11, 14, 24, 18, 21, 25, 19, 22, 26, 20, 23] := by decide +kernel
private theorem symmetry_59 : mapOK 3 [6, 0, 3, 8, 2, 5, 7, 1, 4, 15, 9, 12, 17, 11, 14, 16, 10, 13, 24, 18, 21, 26, 20, 23, 25, 19, 22] := by decide +kernel
private theorem symmetry_60 : mapOK 3 [7, 1, 4, 6, 0, 3, 8, 2, 5, 16, 10, 13, 15, 9, 12, 17, 11, 14, 25, 19, 22, 24, 18, 21, 26, 20, 23] := by decide +kernel
private theorem symmetry_61 : mapOK 3 [7, 1, 4, 8, 2, 5, 6, 0, 3, 16, 10, 13, 17, 11, 14, 15, 9, 12, 25, 19, 22, 26, 20, 23, 24, 18, 21] := by decide +kernel
private theorem symmetry_62 : mapOK 3 [8, 2, 5, 6, 0, 3, 7, 1, 4, 17, 11, 14, 15, 9, 12, 16, 10, 13, 26, 20, 23, 24, 18, 21, 25, 19, 22] := by decide +kernel
private theorem symmetry_63 : mapOK 3 [8, 2, 5, 7, 1, 4, 6, 0, 3, 17, 11, 14, 16, 10, 13, 15, 9, 12, 26, 20, 23, 25, 19, 22, 24, 18, 21] := by decide +kernel
private theorem symmetry_64 : mapOK 3 [9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26] := by decide +kernel
private theorem symmetry_65 : mapOK 3 [9, 11, 10, 12, 14, 13, 15, 17, 16, 0, 2, 1, 3, 5, 4, 6, 8, 7, 18, 20, 19, 21, 23, 22, 24, 26, 25] := by decide +kernel

private theorem reject_2_0 : ¬ Possible 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 4, 7, 2, 0, 5, 3, 6, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] [1, 4, 7, 2, 0, 5, 3, 6, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 0, 0, 1, 2],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 1, 5, 0, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 2],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 2],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 1]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 3, 5, 2, 3] [1, 4, 7, 2, 0, 5, 3, 6, 8] = [
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 0, 1, 0, 1, 2, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 0, 1, 2],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 0, 2, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 0, 0, 1, 1, 1, 1, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 0, 1, 0, 1, 2, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 1, 1, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 1, 2, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 1, 0, 2],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 1, 1, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 5, 1, 1, 0, 2, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 0, 1, 0, 1, 2, 0, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_0 hp
  · exact reject_3_1 hp
  · exact reject_3_1 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_37 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_35 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_38 (by decide +kernel) hp)
  · exact reject_3_2 hp
  · exact reject_3_2 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_36 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 hp
  · exact reject_3_1 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_65 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_64 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_43 (by decide +kernel) hp)
private theorem reject_2_1 : ¬ Possible 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 4, 7, 5, 3, 6, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] [1, 2, 0, 4, 7, 5, 3, 6, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 0, 1, 1, 1],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 1, 6, 0, 0],
    [0, 1, 1, 0, 1, 2, 5, 0, 0],
    [0, 1, 1, 0, 2, 1, 5, 0, 0],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 1, 2, 0, 1, 1, 5, 0, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 1, 5, 0, 0],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 1, 1, 1],
    [0, 2, 1, 0, 1, 1, 5, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 5, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 3, 6, 2, 2] [1, 2, 0, 4, 7, 5, 3, 6, 8] = [
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 5, 1, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 0, 6, 0, 0, 0, 1, 1, 0, 1, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 6, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 1, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 0, 6, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 5, 0, 1, 0, 1, 1, 0, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_1 (relabel _ symmetry_54 (by decide +kernel) hp)
  · exact reject_3_4 hp
  · exact reject_3_4 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_56 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_61 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_63 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_52 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_59 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_29 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_30 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_58 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_53 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_5 hp
  · exact reject_3_4 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_33 (by decide +kernel) hp)
  · exact reject_3_5 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_5 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_44 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_34 (by decide +kernel) hp)
  · exact reject_3_3 (relabel _ symmetry_45 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_62 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_60 (by decide +kernel) hp)
  · exact reject_3_4 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_57 (by decide +kernel) hp)
  · exact reject_3_1 (relabel _ symmetry_55 (by decide +kernel) hp)
private theorem reject_2_2 : ¬ Possible 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 5, 8, 1, 0, 3, 4, 6, 7] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] [2, 5, 8, 1, 0, 3, 4, 6, 7] = [
    [1, 2, 0, 1, 0, 2, 0, 2, 1],
    [1, 0, 1, 1, 0, 2, 1, 4, 0],
    [0, 2, 1, 1, 0, 2, 3, 2, 0],
    [0, 1, 2, 2, 1, 0, 2, 0, 1],
    [0, 1, 2, 0, 1, 1, 4, 1, 0],
    [0, 1, 2, 2, 0, 1, 2, 3, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 2, 3, 4, 4, 2] [2, 5, 8, 1, 0, 3, 4, 6, 7] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_2_3 : ¬ Possible 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 0, 1, 4, 7, 6, 8, 5, 3] (by decide) h
  have hslices : slices 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] [2, 0, 1, 4, 7, 6, 8, 5, 3] = [
    [0, 1, 1, 0, 2, 1, 5, 0, 0],
    [1, 0, 1, 0, 5, 0, 2, 0, 1],
    [0, 1, 2, 1, 0, 1, 3, 1, 0],
    [1, 0, 2, 1, 3, 0, 0, 1, 1],
    [0, 0, 3, 0, 4, 0, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 2, 4, 2, 5, 2, 5, 2, 2] [2, 0, 1, 4, 7, 6, 8, 5, 3] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_2_4 : ¬ Possible 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [6, 0, 3, 1, 2, 4, 5, 7, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] [6, 0, 3, 1, 2, 4, 5, 7, 8] = [
    [1, 0, 2, 1, 2, 0, 0, 1, 1],
    [1, 0, 2, 1, 2, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 1, 1, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 2, 0, 1, 1],
    [1, 2, 0, 1, 0, 3, 0, 1, 1],
    [1, 1, 0, 0, 0, 4, 2, 1, 0],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 0, 1, 3, 4, 0, 0],
    [0, 1, 1, 0, 1, 1, 5, 0, 0],
    [0, 1, 1, 0, 1, 2, 5, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 2, 3, 4, 5, 2, 2] [6, 0, 3, 1, 2, 4, 5, 7, 8] = [
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 0, 3, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1, 3, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 0, 2, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 1, 1, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 0, 2, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 1, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 3, 0, 1, 0, 0, 5, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0, 1, 0, 1, 2, 3, 1, 0, 0, 5, 0, 1, 0, 1, 1, 0, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 0, 3, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 1, 1, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 2, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 1, 3, 0, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 2, 1, 2, 0, 0, 1, 1, 1, 2, 0, 2, 0, 2, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 5, 0, 0, 0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 2, 0, 1, 0, 2, 0, 1, 1, 1, 0, 2, 2, 2, 0, 5, 0, 0, 0, 1, 1, 0, 1, 1]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_3_0 (relabel _ symmetry_46 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_6 hp
  · exact reject_3_0 (relabel _ symmetry_47 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_7 hp
  · exact reject_3_2 (relabel _ symmetry_39 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_28 (by decide +kernel) hp)
  · exact reject_3_8 hp
  · exact reject_3_2 (relabel _ symmetry_40 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_48 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_50 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_32 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_43 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_31 (by decide +kernel) hp)
  · exact reject_3_8 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_7 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_6 (relabel _ symmetry_42 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_49 (by decide +kernel) hp)
  · exact reject_3_2 (relabel _ symmetry_41 (by decide +kernel) hp)
  · exact reject_3_0 (relabel _ symmetry_51 (by decide +kernel) hp)
private theorem reject_2_5 : ¬ Possible 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [2, 0, 1, 4, 7, 5, 8, 6, 3] (by decide) h
  have hslices : slices 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] [2, 0, 1, 4, 7, 5, 8, 6, 3] = [
    [0, 1, 1, 2, 0, 1, 3, 2, 0],
    [1, 0, 1, 2, 3, 0, 0, 2, 1],
    [0, 1, 2, 0, 1, 1, 4, 0, 0],
    [1, 0, 2, 0, 4, 0, 1, 0, 1],
    [0, 0, 3, 2, 2, 0, 2, 2, 0],
    [0, 0, 3, 1, 3, 0, 3, 1, 0],
    [0, 0, 3, 0, 4, 0, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 2, 4, 3, 4, 2, 4, 3, 2] [2, 0, 1, 4, 7, 5, 8, 6, 3] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_2_6 : ¬ Possible 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 5, 8, 6, 7, 3, 4] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] [1, 2, 0, 5, 8, 6, 7, 3, 4] = [
    [1, 0, 2, 1, 1, 0, 0, 2, 1],
    [1, 1, 0, 2, 0, 3, 0, 1, 1],
    [1, 1, 0, 0, 0, 4, 2, 2, 0],
    [0, 1, 1, 2, 1, 0, 3, 0, 1],
    [0, 1, 2, 2, 0, 2, 2, 2, 0],
    [0, 1, 2, 0, 1, 2, 4, 0, 0],
    [0, 2, 1, 1, 0, 3, 3, 1, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 2, 4, 4, 3, 2] [1, 2, 0, 5, 8, 6, 7, 3, 4] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_2_7 : ¬ Possible 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 2 (by decide) _ [1, 2, 0, 4, 7, 6, 3, 5, 8] (by decide) h
  have hslices : slices 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] [1, 2, 0, 4, 7, 6, 3, 5, 8] = [
    [1, 0, 2, 0, 2, 2, 1, 1, 0],
    [1, 1, 0, 2, 0, 2, 0, 1, 2],
    [1, 1, 0, 0, 2, 2, 2, 0, 2],
    [0, 1, 1, 2, 1, 0, 3, 0, 2],
    [0, 1, 2, 2, 0, 2, 2, 1, 0],
    [0, 1, 2, 2, 2, 0, 2, 0, 2],
    [0, 1, 2, 1, 2, 0, 3, 0, 1],
    [0, 1, 2, 1, 2, 1, 3, 0, 1],
    [0, 1, 2, 0, 2, 1, 4, 0, 0],
    [0, 1, 2, 0, 2, 2, 4, 0, 0],
    [0, 2, 1, 2, 1, 0, 2, 0, 2],
    [0, 2, 1, 2, 1, 1, 2, 0, 2],
    [0, 2, 1, 1, 1, 1, 3, 0, 1],
    [0, 2, 1, 1, 1, 2, 3, 0, 1],
    [0, 2, 1, 0, 1, 1, 4, 0, 0],
    [0, 2, 1, 0, 1, 2, 4, 0, 0]] := by decide +kernel
  have tab : children 2 [2, 3, 3, 3, 3, 3, 4, 2, 3] [1, 2, 0, 4, 7, 6, 3, 5, 8] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_1_0 : ¬ Possible 1 [7, 7, 12] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 7, 12] [0, 1, 2] = [
    [2, 2, 6],
    [2, 2, 7]] := by decide +kernel
  have tab : children 1 [7, 7, 12] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_1_1 : ¬ Possible 1 [7, 8, 11] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 8, 11] [0, 1, 2] = [
    [2, 2, 6],
    [2, 2, 7],
    [2, 3, 5],
    [2, 3, 6]] := by decide +kernel
  have tab : children 1 [7, 8, 11] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_1_2 : ¬ Possible 1 [7, 9, 10] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [7, 9, 10] [0, 1, 2] = [
    [2, 2, 6],
    [2, 3, 5],
    [2, 3, 6],
    [2, 4, 4],
    [2, 4, 5],
    [2, 5, 3]] := by decide +kernel
  have tab : children 1 [7, 9, 10] [0, 1, 2] = [] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp at hb
private theorem reject_1_3 : ¬ Possible 1 [8, 8, 10] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [8, 8, 10] [0, 1, 2] = [
    [2, 2, 5],
    [2, 2, 6],
    [2, 3, 4],
    [2, 3, 5],
    [2, 3, 6],
    [3, 2, 4],
    [3, 2, 5],
    [3, 2, 6],
    [3, 3, 2],
    [3, 3, 3],
    [3, 3, 4],
    [3, 3, 5],
    [3, 3, 6]] := by decide +kernel
  have tab : children 1 [8, 8, 10] [0, 1, 2] = [
    [2, 3, 3, 2, 3, 3, 5, 2, 3],
    [2, 3, 3, 2, 3, 3, 5, 3, 2],
    [2, 3, 3, 2, 3, 3, 6, 2, 2],
    [2, 3, 3, 3, 2, 3, 4, 4, 2],
    [2, 3, 3, 3, 3, 2, 4, 2, 4],
    [3, 2, 3, 2, 3, 3, 4, 4, 2],
    [3, 3, 2, 2, 3, 3, 4, 2, 4],
    [3, 2, 3, 3, 2, 3, 2, 5, 3],
    [3, 2, 3, 3, 2, 3, 2, 6, 2],
    [3, 2, 3, 3, 3, 2, 2, 4, 4],
    [3, 3, 2, 3, 2, 3, 2, 4, 4],
    [3, 3, 2, 3, 3, 2, 2, 2, 6],
    [3, 3, 2, 3, 3, 2, 2, 3, 5],
    [3, 2, 3, 3, 2, 3, 3, 5, 2],
    [3, 3, 2, 3, 3, 2, 3, 2, 5]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_2_0 hp
  · exact reject_2_0 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_1 hp
  · exact reject_2_2 hp
  · exact reject_2_2 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_1 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_1 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_14 (by decide +kernel) hp)
private theorem reject_1_4 : ¬ Possible 1 [8, 9, 9] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 1 (by decide) _ [0, 1, 2] (by decide) h
  have hslices : slices 1 [8, 9, 9] [0, 1, 2] = [
    [2, 2, 5],
    [2, 3, 4],
    [2, 3, 5],
    [2, 4, 3],
    [2, 4, 4],
    [2, 5, 2],
    [2, 5, 3],
    [3, 2, 3],
    [3, 2, 4],
    [3, 2, 5],
    [3, 3, 2],
    [3, 3, 3],
    [3, 3, 4],
    [3, 4, 2],
    [3, 4, 3],
    [3, 4, 4],
    [3, 5, 2],
    [4, 2, 2]] := by decide +kernel
  have tab : children 1 [8, 9, 9] [0, 1, 2] = [
    [2, 2, 4, 2, 5, 2, 5, 2, 2],
    [2, 3, 3, 2, 3, 4, 5, 2, 2],
    [2, 3, 3, 2, 4, 3, 5, 2, 2],
    [2, 4, 2, 2, 2, 5, 5, 2, 2],
    [2, 2, 4, 3, 4, 2, 4, 3, 2],
    [2, 3, 3, 3, 2, 4, 4, 3, 2],
    [2, 3, 3, 3, 3, 3, 4, 2, 3],
    [2, 3, 3, 3, 3, 3, 4, 3, 2],
    [2, 3, 3, 3, 4, 2, 4, 2, 3],
    [2, 4, 2, 3, 2, 4, 4, 2, 3],
    [2, 3, 3, 3, 3, 3, 5, 2, 2],
    [2, 2, 4, 4, 3, 2, 3, 4, 2],
    [2, 3, 3, 4, 2, 3, 3, 3, 3],
    [2, 3, 3, 4, 2, 3, 3, 4, 2],
    [2, 3, 3, 4, 3, 2, 3, 2, 4],
    [2, 3, 3, 4, 3, 2, 3, 3, 3],
    [2, 4, 2, 4, 2, 3, 3, 2, 4],
    [2, 3, 3, 4, 2, 3, 4, 3, 2],
    [2, 3, 3, 4, 3, 2, 4, 2, 3],
    [2, 2, 4, 5, 2, 2, 2, 5, 2],
    [2, 3, 3, 5, 2, 2, 2, 3, 4],
    [2, 3, 3, 5, 2, 2, 2, 4, 3],
    [2, 4, 2, 5, 2, 2, 2, 2, 5],
    [2, 3, 3, 5, 2, 2, 3, 3, 3],
    [3, 2, 3, 2, 3, 4, 3, 4, 2],
    [3, 2, 3, 2, 4, 3, 3, 3, 3],
    [3, 2, 3, 2, 4, 3, 3, 4, 2],
    [3, 2, 3, 2, 5, 2, 3, 2, 4],
    [3, 2, 3, 2, 5, 2, 3, 3, 3],
    [3, 3, 2, 2, 2, 5, 3, 3, 3],
    [3, 3, 2, 2, 2, 5, 3, 4, 2],
    [3, 3, 2, 2, 3, 4, 3, 2, 4],
    [3, 3, 2, 2, 3, 4, 3, 3, 3],
    [3, 3, 2, 2, 4, 3, 3, 2, 4],
    [3, 2, 3, 2, 4, 3, 4, 3, 2],
    [3, 2, 3, 2, 5, 2, 4, 2, 3],
    [3, 3, 2, 2, 2, 5, 4, 3, 2],
    [3, 3, 2, 2, 3, 4, 4, 2, 3],
    [3, 2, 3, 3, 2, 4, 2, 5, 2],
    [3, 2, 3, 3, 3, 3, 2, 4, 3],
    [3, 2, 3, 3, 3, 3, 2, 5, 2],
    [3, 2, 3, 3, 4, 2, 2, 3, 4],
    [3, 2, 3, 3, 4, 2, 2, 4, 3],
    [3, 3, 2, 3, 2, 4, 2, 3, 4],
    [3, 3, 2, 3, 2, 4, 2, 4, 3],
    [3, 3, 2, 3, 3, 3, 2, 2, 5],
    [3, 3, 2, 3, 3, 3, 2, 3, 4],
    [3, 3, 2, 3, 4, 2, 2, 2, 5],
    [3, 2, 3, 3, 3, 3, 3, 4, 2],
    [3, 2, 3, 3, 4, 2, 3, 3, 3],
    [3, 3, 2, 3, 2, 4, 3, 3, 3],
    [3, 3, 2, 3, 3, 3, 3, 2, 4],
    [3, 2, 3, 4, 2, 3, 2, 5, 2],
    [3, 2, 3, 4, 3, 2, 2, 4, 3],
    [3, 3, 2, 4, 2, 3, 2, 3, 4],
    [3, 3, 2, 4, 3, 2, 2, 2, 5],
    [4, 2, 2, 2, 2, 5, 2, 5, 2],
    [4, 2, 2, 2, 3, 4, 2, 4, 3],
    [4, 2, 2, 2, 4, 3, 2, 3, 4],
    [4, 2, 2, 2, 5, 2, 2, 2, 5]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_2_3 hp
  · exact reject_2_4 hp
  · exact reject_2_4 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_5 hp
  · exact reject_2_6 hp
  · exact reject_2_7 hp
  · exact reject_2_7 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_6 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_27 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_22 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_24 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_5 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_7 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_20 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_19 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_17 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_16 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_18 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_8 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_26 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_9 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_23 (by decide +kernel) hp)
  · exact reject_2_2 (relabel _ symmetry_21 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_13 (by decide +kernel) hp)
  · exact reject_2_0 (relabel _ symmetry_25 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_12 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_11 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_15 (by decide +kernel) hp)
  · exact reject_2_7 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_6 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_4 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_10 (by decide +kernel) hp)
  · exact reject_2_5 (relabel _ symmetry_14 (by decide +kernel) hp)
  · exact reject_2_3 (relabel _ symmetry_14 (by decide +kernel) hp)
private theorem reject_0_0 : ¬ Possible 0 [26] := by
  intro h
  obtain ⟨b,hb,hp⟩ := possible_child 0 (by decide) _ [0] (by decide) h
  have hslices : slices 0 [26] [0] = [
    [7],
    [8],
    [9],
    [10],
    [11],
    [12]] := by decide +kernel
  have tab : children 0 [26] [0] = [
    [7, 7, 12],
    [7, 8, 11],
    [7, 9, 10],
    [7, 10, 9],
    [7, 11, 8],
    [7, 12, 7],
    [8, 7, 11],
    [8, 8, 10],
    [8, 9, 9],
    [8, 10, 8],
    [8, 11, 7],
    [9, 7, 10],
    [9, 8, 9],
    [9, 9, 8],
    [9, 10, 7],
    [10, 7, 9],
    [10, 8, 8],
    [10, 9, 7],
    [11, 7, 8],
    [11, 8, 7],
    [12, 7, 7]] := by
    unfold children; rw [hslices]; decide +kernel
  rw [tab] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject_1_0 hp
  · exact reject_1_1 hp
  · exact reject_1_2 hp
  · exact reject_1_2 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_0 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_3 hp
  · exact reject_1_4 hp
  · exact reject_1_3 (relabel _ symmetry_0 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_4 (relabel _ symmetry_1 (by decide +kernel) hp)
  · exact reject_1_4 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_3 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_3 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_2 (relabel _ symmetry_4 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_2 (by decide +kernel) hp)
  · exact reject_1_1 (relabel _ symmetry_4 (by decide +kernel) hp)
  · exact reject_1_0 (relabel _ symmetry_2 (by decide +kernel) hp)

theorem impossible (q : Nat → Nat → Nat) (hTotal : q 0 0 = 26)
    (hSplit : ∀ m < 4, ∀ x < 3^m, q m x = q (m+1) (3*x) + q (m+1) (3*x+1)+q (m+1) (3*x+2))
    (hCap : ∀ m ≤ 4, ∀ x < 3^m, q m x ≤ 3^(5-m))
    (hCover : ∀ m ≤ 4, ∀ x < 3^m, 3^(5-m) ≤ (11-2*m)*q m x + ((adj m x).map (q m)).sum) : False := by
  apply reject_0_0
  refine ⟨q, ⟨fun k _ => hSplit k,fun k _ => hCap k,fun k _ => hCover k⟩, ?_⟩
  intro i hi; have hlt : i < 1 := hi; have : i=0 := by omega
  subst i; exact hTotal

end LeapsInBounds.Proofs.TernaryPoolSearch
