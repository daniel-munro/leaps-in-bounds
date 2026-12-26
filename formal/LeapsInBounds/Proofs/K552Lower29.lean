module

public import LeapsInBounds.Statements.CoveringCode
public import Mathlib.Algebra.BigOperators.Fin
public import Std

/-! # The quinary covering number K₅(5,2) is at least 29

Choose a smallest layer of a putative covering of size at most 28.
It is nonempty and has at most five words. Put the fixed coordinate
last. To use one enumeration for every size, pad the four-symbol rows
to length five by repeating rows. The size is counted without repetitions.

For each normalized matrix of rows, count the still uncovered words in
the chosen layer and in its four parallel layers. Weights on these two
demands and on the minimum layer sizes give an integer inequality
excluding a completion. In a few cases we first branch on a suffix
covering a particular hole. All 17 choices are then excluded.

The table contains compact instructions to generate candidate weights.
Only the inequalities on the resulting vectors matter for soundness.
All finite checks are performed by kernel reduction.
-/

@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
namespace LeapsInBounds.Proofs.K552Lower29

abbrev Symbol := Fin 5
structure Word4 where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
deriving Repr, DecidableEq, Inhabited

abbrev Word5 := Word4 × Symbol
def delta (x y : Symbol) : Nat := if x = y then 0 else 1
def dist4 (x y : Word4) : Nat :=
  delta x.a y.a + delta x.b y.b + delta x.c y.c + delta x.d y.d
def dist5 (x y : Word5) : Nat := dist4 x.1 y.1 + delta x.2 y.2
def Covers (C : List Word5) : Prop :=
  ∀ w : Word5, ∃ u ∈ C, dist5 u w ≤ 2

abbrev Five := Fin 5 → Fin 5
def lay (C : Finset Five) (i a : Symbol) := C.filter (fun x => x i = a)

theorem lay_sum (C : Finset Five) (i : Symbol) : ∑ a, (lay C i a).card = C.card := by
  simp only [lay,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

def split (x : Five) : Word5 := (⟨x 0, x 1, x 2, x 3⟩, x 4)

def join (w : Word5) : Five := fun i =>
  match i.val with
  | 0 => w.1.a | 1 => w.1.b | 2 => w.1.c | 3 => w.1.d | _ => w.2

theorem split_join (w : Word5) : split (join w) = w := rfl

theorem fiveSum (x y : Five) : hammingDist x y = dist5 (split y) (split x) := by
  calc
    hammingDist x y = ∑ i : Fin 5, delta (y i) (x i) := by
      simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x i = y i
      · simp [h, delta]
      · simp [h, Ne.symm h, delta]
    _ = dist5 (split y) (split x) := by
      simp [Fin.sum_univ_succ, dist5, dist4, split, Nat.add_assoc]

/-! ### Normalization of a five-word layer -/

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

def sizeA (A : Matrix) : Nat := (Finset.univ.image (row A)).card
def deficit (A : Matrix) (j : Fin 4) (b : Symbol) : Nat :=
  sizeA A - (Finset.univ.filter fun i => A j i = b).card

def gain (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat) (x : Word4) : Nat :=
  (∑ a, ∑ b, ∑ c, ∑ d,
    let y : Word4 := ⟨a,b,c,d⟩
    if dist4 x y ≤ 1 then u y + 4*v y else if dist4 x y = 2 then v y else 0) + fees h x

def demand (A : Matrix) (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat) : Nat :=
  (∑ a, ∑ b, ∑ c, ∑ d, (u ⟨a,b,c,d⟩ + 4*v ⟨a,b,c,d⟩)) +
    ∑ j, ∑ b, deficit A j b * h j b

def Valid (A : Matrix) (p : Option Word4) : Prop :=
  ∃ (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat) (cap : Nat),
    (∀ i x, dist4 (row A i) x ≤ 2 → u x = 0) ∧
    (∀ i x, dist4 (row A i) x ≤ 1 → v x = 0) ∧
    (∀ x, gain u v h x ≤ cap) ∧
    (match p with
      | none => (28-sizeA A)*cap
      | some y => (27-sizeA A)*cap + gain u v h y) < demand A u v h

def Certified (A : Matrix) : Prop :=
  Valid A none ∨ ∃ z : Word4, (∀ i, 2 < dist4 (row A i) z) ∧
    ∀ p : Word4, dist4 p z ≤ 1 → Valid A (some p)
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

def free (i : Symbol) := Finset.univ.erase i

def matrixOf {i : Symbol} {L : Finset Five}
    (k : Fin 4 ≃ ↥(free i)) (l : Symbol → ↥L) : Matrix :=
  fun j => ren (fun t => (l t).val (k j).val)


/-- Write a nonempty layer as five rows, allowing repetitions.
Minimize over all surjections and all orders of the free coordinates. -/
theorem minimal_order (i : Symbol) (L : Finset Five) (lo : 0 < L.card) (hi : L.card ≤ 5) :
    ∃ (k : Fin 4 ≃ ↥(free i)) (l : Symbol → ↥L),
      Function.Surjective l ∧ Minimal (matrixOf k l) := by
  classical
  let k₀ : Fin 4 ≃ ↥(free i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]; simp [free, Symbol])
  let e : Fin L.card ≃ ↥L := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe])
  let l₀ : Symbol → ↥L := fun i =>
    e (if h : i.val < L.card then ⟨i.val,h⟩ else ⟨0,lo⟩)
  have hs : Function.Surjective l₀ := by
    intro x
    obtain ⟨j,rfl⟩ := e.surjective x
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hi⟩,?_⟩
    simp only [l₀,dite_eq_left j.isLt]
  let p (n : ℕ) := ∃ (k : Fin 4 ≃ ↥(free i)) (l : Symbol → ↥L),
    Function.Surjective l ∧ score (matrixOf k l) = n
  have existsP : ∃ n, p n := ⟨_,k₀,l₀,hs,rfl⟩
  obtain ⟨k,l,hl,hkl⟩ := Nat.find_spec existsP
  refine ⟨k,l,hl,?_⟩
  intro r c
  have he : move (matrixOf k l) r c = matrixOf (c.trans k) (l ∘ r) := by
    funext j
    exact ren_comp (fun t => (l t).val (k (c j)).val) r
  rw [hkl,he]
  exact Nat.find_min' existsP ⟨_,_,hl.comp r.surjective,rfl⟩

theorem order_coords {i : Symbol} (k : Fin 4 ≃ ↥(free i)) :
    ∃ e : Symbol ≃ Symbol, e 4 = i ∧ ∀ j : Fin 4, e j.castSucc = (k j).val := by
  let f : Symbol → Symbol := Fin.lastCases (motive := fun _ => Symbol)
    i (fun j => (k j).val)
  have finj : Function.Injective f := by
    intro x y
    have diff (j : Fin 4) : (k j).val ≠ i := (Finset.mem_erase.mp (k j).property).1
    cases x using Fin.lastCases <;> cases y using Fin.lastCases <;>
      simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc]
    · intro; trivial
    · intro h; exact False.elim (diff _ h.symm)
    · intro h; exact False.elim (diff _ h)
    · intro h; exact congrArg Fin.castSucc (k.injective (Subtype.ext h))
  refine ⟨Equiv.ofBijective f ⟨finj,Finite.injective_iff_surjective.mp finj⟩,?_,?_⟩
  · change f (Fin.last 4) = i
    simp only [f,Fin.lastCases_last]
  · intro j
    change f j.castSucc = _
    simp only [f, Fin.lastCases_castSucc]

def permute (e : Symbol ≃ Symbol) (s : Symbol → Symbol ≃ Symbol) (x : Five) : Five :=
  fun j => s j (x (e j))

theorem permute_inj (e : Symbol ≃ Symbol) (s : Symbol → Symbol ≃ Symbol) :
    Function.Injective (permute e s) := by
  intro x y h
  funext j
  obtain ⟨u,rfl⟩ := e.surjective j
  exact (s u).injective (congrFun h u)

theorem permute_cover {C : Finset Five} (cov : LeapsInBounds.CoveringCode.IsCovering 2 C)
    (e : Symbol ≃ Symbol) (s : Symbol → Symbol ≃ Symbol) :
    LeapsInBounds.CoveringCode.IsCovering 2 (C.image (permute e s)) := by
  intro w
  obtain ⟨x,rfl⟩ := Finite.injective_iff_surjective.mp (permute_inj e s) w
  obtain ⟨y,hy,h⟩ := cov x
  refine ⟨_,Finset.mem_image_of_mem _ hy,?_⟩
  have eq : hammingDist (permute e s x) (permute e s y) = hammingDist x y := by
    simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter,permute,
      ne_eq,Equiv.apply_eq_iff_eq]
    exact e.sum_comp (fun i => if x i ≠ y i then (1:Nat) else 0)
  rw [eq]
  exact h

theorem permute_layer (C : Finset Five) (e : Symbol ≃ Symbol)
    (s : Symbol → Symbol ≃ Symbol) (j b : Symbol) :
    lay (C.image (permute e s)) j b = (lay C (e j) ((s j).symm b)).image (permute e s) := by
  simp only [lay,Finset.filter_image,permute,← Equiv.eq_symm_apply]


theorem normalize (C : Finset Five) (cov : LeapsInBounds.CoveringCode.IsCovering 2 C)
    (i a : Symbol) (lo : 0 < (lay C i a).card) (hi : (lay C i a).card ≤ 5)
    (mn : ∀ j b, (lay C i a).card ≤ (lay C j b).card) :
    ∃ (D : Finset Five) (A : Matrix), LeapsInBounds.CoveringCode.IsCovering 2 D ∧
      D.card = C.card ∧ (∀ j b, (lay D 4 a).card ≤ (lay D j b).card) ∧ Minimal A ∧
      (∀ j, ren (A j) = A j) ∧
      lay D 4 a = Finset.univ.image (fun k => join (row A k, a)) := by
  classical
  obtain ⟨k,l,hl,hmin⟩ := minimal_order i (lay C i a) lo hi
  let A := matrixOf k l
  obtain ⟨e,h4,he⟩ := order_coords k
  have each (j : Fin 4) : ∃ t : Symbol ≃ Symbol, ∀ u : Symbol,
      t ((l u).val (k j).val) = A j u := ren_perm (fun u => (l u).val (k j).val)
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice each
  let s : Symbol → Symbol ≃ Symbol := Fin.lastCases (motive := fun _ => Symbol ≃ Symbol)
    (Equiv.refl _) t
  have hs : s 4 = Equiv.refl _ := by
    change s (Fin.last 4) = _
    simp only [s,Fin.lastCases_last]
  have word (u : Symbol) : permute e s (l u).val = join (row A u,a) := by
    have hrow : ∀ j : Fin 4, join (row A u,a) j.castSucc = A j u := by
      simp only [Fin.forall_fin_succ]
      exact ⟨rfl,rfl,rfl,rfl,fun j => Fin.elim0 j⟩
    funext j
    cases j using Fin.lastCases with
    | last =>
      change s 4 ((l u).val (e 4)) = a
      rw [hs,h4]
      exact (Finset.mem_filter.mp (l u).property).2
    | cast j =>
      rw [hrow]
      simp only [permute,s,Fin.lastCases_castSucc,he,ht]

  refine ⟨C.image (permute e s), A, permute_cover cov e s, ?_, ?_, hmin, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (permute_inj e s)
  · intro j b
    rw [permute_layer,permute_layer,h4,hs,Equiv.refl_symm,Equiv.refl_apply,
      Finset.card_image_of_injective _ (permute_inj e s),
      Finset.card_image_of_injective _ (permute_inj e s)]
    exact mn _ _
  · intro j
    exact ren_comp (fun u => (l u).val (k j).val) id
  · rw [permute_layer,h4,hs,Equiv.refl_symm,Equiv.refl_apply]
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨u,hu⟩ := hl ⟨y,hy⟩
      exact ⟨u,by rw [← word,hu]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,(l u).property,word u⟩

end Shapes

namespace Shapes

/-! ### Every layer is nonempty

If a layer is empty, each center covers at most 17 of its 625 words. -/

private def oneBall29 (w : Word4 → Nat) (x : Word4) (a b c d : Symbol) : Nat :=
  if dist4 x ⟨a,b,c,d⟩ ≤ 1 then w ⟨a,b,c,d⟩ else 0

private theorem oneBall29_id (w : Word4 → Nat) (x : Word4) (a b c d : Symbol) :
    oneBall29 w x a b c d +
    (if x.d = d ∧ x.c = c ∧ x.b = b ∧ x.a = a then 3 * w x else 0) =
    (if x.d = d ∧ x.c = c ∧ x.b = b then w ⟨a,x.b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.c = c ∧ x.a = a then w ⟨x.a,b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.b = b ∧ x.a = a then w ⟨x.a,x.b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.b = b ∧ x.a = a then w ⟨x.a,x.b,x.c,d⟩ else 0) := by
  by_cases ha : x.a = a <;> by_cases hb : x.b = b <;>
    by_cases hc : x.c = c <;> by_cases hd : x.d = d <;>
      simp [oneBall29,dist4,delta,ha,hb,hc,hd]
  have ex : x = ⟨a,b,c,d⟩ := by rw [← ha,← hb,← hc,← hd]
  rw [ex]
  omega

private theorem oneBall29_sum (w : Word4 → Nat) (x : Word4) :
    (∑ a, ∑ b, ∑ c, ∑ d, oneBall29 w x a b c d) + 3*w x = lines w x := by
  have h := congrArg (fun G : Symbol → Symbol → Symbol → Symbol → Nat =>
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d) (funext fun a => funext fun b => funext fun c =>
      funext fun d => oneBall29_id w x a b c d)
  simpa [Finset.sum_add_distrib,ite_and,lines] using h

theorem noEmpty (D : Finset Five) (cov : LeapsInBounds.CoveringCode.IsCovering 2 D)
    (len : D.card ≤ 28) (i a : Symbol) : 0 < (lay D i a).card := by
  by_contra empty
  let e : Symbol ≃ Symbol := Equiv.swap 4 i
  have e4 : e 4 = i := Equiv.swap_apply_left _ _
  let f (y : Five) := (split (y ∘ e)).1
  let w : Word4 → Nat := fun _ => 1
  have each (b c d t : Symbol) : 1 ≤ ∑ y ∈ D, oneBall29 w (f y) b c d t := by
    let x : Word5 := (⟨b,c,d,t⟩,a)
    obtain ⟨y,hy,h⟩ := cov (join x ∘ e.symm)
    have perm (z : Five) : hammingDist (z ∘ e) (y ∘ e) = hammingDist z y := by
      simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact e.sum_comp (fun j => if z j ≠ y j then (1:Nat) else 0)
    rw [← perm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        fiveSum,split_join] at h
    change dist4 (f y) ⟨b,c,d,t⟩ + delta (y (e 4)) a ≤ 2 at h
    have ne : y i ≠ a := fun eq =>
      empty (Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,eq⟩⟩)
    rw [e4,delta,ite_eq_right ne] at h
    have le := Finset.single_le_sum (s := D)
      (f := fun u => oneBall29 w (f u) b c d t) (fun _ _ => Nat.zero_le _) hy
    rw [oneBall29,ite_eq_left (by omega)] at le
    exact le
  have lb : (∑ _ : Symbol, ∑ _ : Symbol, ∑ _ : Symbol, ∑ _ : Symbol, (1:Nat)) ≤
      ∑ y ∈ D, ∑ b, ∑ c, ∑ d, ∑ t, oneBall29 w (f y) b c d t := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ => each b c d t
  have size (y : Five) :
      (∑ b, ∑ c, ∑ d, ∑ t, oneBall29 w (f y) b c d t) = 17 := by
    have h := oneBall29_sum w (f y)
    simp only [lines,w,Finset.sum_const,Finset.card_fin,smul_eq_mul] at h ⊢
    omega
  simp only [size,Finset.sum_const,Finset.card_fin,smul_eq_mul] at lb
  omega

/-! ### Weighted counting in the five parallel layers -/

private theorem fees_sum (E : Finset Five) (h : Fin 4 → Symbol → Nat) :
    (∑ j : Fin 4, ∑ b, (lay E j.castSucc b).card * h j b) =
    ∑ x ∈ E, fees h (split x).1 := by
  have step (j : Fin 4) :
      (∑ b, (lay E j.castSucc b).card * h j b) = ∑ x ∈ E, h j (x j.castSucc) := by
    simp only [lay,Finset.card_eq_sum_ones,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  simp only [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.sum_univ_succ,fees,split,Nat.add_assoc]

private def outside (D : Finset Five) (a : Symbol) := D.filter fun x => x 4 ≠ a

private theorem col_row (A : Matrix) (k a : Symbol) :
    ∀ j : Fin 4, join (row A k, a) j.castSucc = A j k := by
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,fun z => Fin.elim0 z⟩

private theorem nearOutside (D : Finset Five) (A : Matrix) (a : Symbol)
    (cov : LeapsInBounds.CoveringCode.IsCovering 2 D)
    (eq : lay D 4 a = Finset.univ.image (fun k => join (row A k, a)))
    (z : Word4) (far : ∀ i, 2 < dist4 (row A i) z) :
    ∃ y ∈ outside D a, dist4 (split y).1 z ≤ 1 := by
  obtain ⟨y,hy,hit⟩ := cov (join (z,a))
  rw [fiveSum,split_join] at hit
  have off : y 4 ≠ a := by
    intro h
    have inside : y ∈ lay D 4 a := Finset.mem_filter.mpr ⟨hy,h⟩
    rw [eq] at inside
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    rw [split_join] at hit
    exact Nat.not_lt_of_ge (le_trans (Nat.le_add_right _ _) hit) (far i)
  change dist4 (split y).1 z + delta (y 4) a ≤ 2 at hit
  rw [delta,ite_eq_right off] at hit
  exact ⟨y,Finset.mem_filter.mpr ⟨hy,off⟩,by omega⟩

private def pay (u v : Word4 → Nat) (y z : Word4) :=
  if dist4 y z ≤ 1 then u z + 4 * v z else if dist4 y z = 2 then v z else 0

private theorem wordTotal (a : Symbol) (x y : Nat) :
    (∑ b : Symbol, if b = a then x else y) = x + 4 * y := by
  have h (b : Symbol) :
      (if b = a then x else y) + (if b = a then y else 0) =
      (if b = a then x else 0) + y := by
    by_cases eq : b = a <;> simp [eq]
  have t := congrArg (fun f : Symbol → Nat => ∑ b, f b) (funext h)
  simp [Finset.sum_add_distrib] at t
  omega

private theorem supply (D : Finset Five) (A : Matrix) (a : Symbol)
    (cov : LeapsInBounds.CoveringCode.IsCovering 2 D)
    (eq : lay D 4 a = Finset.univ.image (fun k => join (row A k, a)))
    (u v : Word4 → Nat)
    (zu : ∀ i z, dist4 (row A i) z ≤ 2 → u z = 0)
    (zv : ∀ i z, dist4 (row A i) z ≤ 1 → v z = 0) (z : Word4) :
    u z + 4 * v z ≤ ∑ y ∈ outside D a, pay u v (split y).1 z := by
  let w := fun b : Symbol => if b = a then u z else v z
  let r := fun (y : Five) (b : Symbol) =>
    if dist4 (split y).1 z + delta (y 4) b ≤ 2 then w b else 0
  have need (b : Symbol) : w b ≤ ∑ y ∈ outside D a, r y b := by
    by_cases hz : w b = 0
    · rw [hz]; exact Nat.zero_le _
    obtain ⟨y,hy,hit⟩ := cov (join (z,b))
    rw [fiveSum,split_join] at hit
    have off : y 4 ≠ a := by
      intro h
      have inside : y ∈ lay D 4 a := Finset.mem_filter.mpr ⟨hy,h⟩
      rw [eq] at inside
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
      rw [split_join] at hit
      change dist4 (row A i) z + delta a b ≤ 2 at hit
      apply hz
      by_cases he : b = a
      · simp only [w,ite_eq_left he]
        exact zu i z (by omega)
      · rw [delta,ite_eq_right (Ne.symm he)] at hit
        simp only [w,ite_eq_right he]
        exact zv i z (by omega)
    have le := Finset.single_le_sum (s := outside D a)
      (f := fun t => r t b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hy,off⟩)
    change dist4 (split y).1 z + delta (y 4) b ≤ 2 at hit
    rw [show r y b = w b from ite_eq_left hit] at le
    exact le
  have le := Finset.sum_le_sum (s := Finset.univ) fun b _ => need b
  conv_rhs at le => rw [Finset.sum_comm]
  have total : (∑ b, w b) = u z + 4 * v z := wordTotal a _ _
  rw [total] at le
  refine le.trans (Finset.sum_le_sum fun y hy => ?_)
  have off := (Finset.mem_filter.mp hy).2
  by_cases near : dist4 (split y).1 z ≤ 1
  · rw [pay,ite_eq_left near,← total]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [r]
    split <;> omega
  by_cases shell : dist4 (split y).1 z = 2
  · rw [pay,ite_eq_right near,ite_eq_left shell]
    have eqv (b : Symbol) : r y b = if y 4 = b then v z else 0 := by
      by_cases hb : y 4 = b
      · subst b
        simp [r,w,shell,off,delta]
      · simp [r,delta,shell,hb]
    simp [eqv]
  · have zero (b : Symbol) : r y b = 0 := by
      apply ite_eq_right
      omega
    simp [zero]

private theorem paid (D : Finset Five) (A : Matrix) (a : Symbol)
    (cov : LeapsInBounds.CoveringCode.IsCovering 2 D)
    (mn : ∀ j b, (lay D 4 a).card ≤ (lay D j b).card)
    (eq : lay D 4 a = Finset.univ.image (fun k => join (row A k, a)))
    (sz : (lay D 4 a).card = sizeA A)
    (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat)
    (zu : ∀ i z, dist4 (row A i) z ≤ 2 → u z = 0)
    (zv : ∀ i z, dist4 (row A i) z ≤ 1 → v z = 0) :
    demand A u v h ≤ ∑ y ∈ outside D a, gain u v h (split y).1 := by
  rw [demand]
  simp only [gain]
  conv_rhs => rw [Finset.sum_add_distrib]
  apply Nat.add_le_add
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ => supply D A a cov eq u v zu zv ⟨b,c,d,t⟩
  · rw [← fees_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => Nat.mul_le_mul_right _ ?_
    have mult : (lay (lay D 4 a) j.castSucc b).card ≤
        (Finset.univ.filter fun i => A j i = b).card := by
      rw [eq,lay,Finset.filter_image]
      simp only [col_row]
      exact Finset.card_image_le
    have t := Finset.card_filter_add_card_filter_not (s := lay D j.castSucc b) (fun x => x 4 = a)
    have splitD : (lay (lay D 4 a) j.castSucc b).card +
        (lay (outside D a) j.castSucc b).card = (lay D j.castSucc b).card := by
      simpa only [lay,outside,Finset.filter_filter,and_comm,Ne] using t
    have base := mn j.castSucc b
    rw [deficit]
    omega

theorem refute (D : Finset Five) (A : Matrix) (a : Symbol)
    (cov : LeapsInBounds.CoveringCode.IsCovering 2 D) (len : D.card ≤ 28)
    (mn : ∀ j b, (lay D 4 a).card ≤ (lay D j b).card)
    (eq : lay D 4 a = Finset.univ.image (fun k => join (row A k, a)))
    (cert : Certified A) : False := by
  have sz : (lay D 4 a).card = sizeA A := by
    let f := fun x : Word4 => join (x,a)
    have inj : Function.Injective f := fun _ _ he => congrArg (fun x => (split x).1) he
    rw [eq,sizeA,← Finset.card_image_of_injective (Finset.univ.image (row A)) inj,
      Finset.image_image]
    rfl
  have extSize : sizeA A + (outside D a).card = D.card := by
    rw [← sz]
    exact Finset.card_filter_add_card_filter_not (s := D) (fun x => x 4 = a)
  have upper (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat) (cap : Nat)
      (lim : ∀ x, gain u v h x ≤ cap) (E : Finset Five) :
      (∑ x ∈ E, gain u v h (split x).1) ≤ E.card * cap := by
    have hsum := Finset.sum_le_sum (s := E) fun x _ => lim (split x).1
    simpa only [Finset.sum_const,smul_eq_mul] using hsum
  rcases cert with cert|⟨z,far,children⟩
  · obtain ⟨u,v,h,cap,zu,zv,lim,gt⟩ := cert
    have ub := (paid D A a cov mn eq sz u v h zu zv).trans (upper u v h cap lim (outside D a))
    exact Nat.not_lt_of_ge (ub.trans (Nat.mul_le_mul_right cap (show
      (outside D a).card ≤ 28-sizeA A by omega))) gt
  · obtain ⟨y,hy,near⟩ := nearOutside D A a cov eq z far
    obtain ⟨u,v,h,cap,zu,zv,lim,gt⟩ := children _ near
    have ub := paid D A a cov mn eq sz u v h zu zv
    rw [← Finset.sum_erase_add _ _ hy] at ub
    have le : ((outside D a).erase y).card ≤ 27-sizeA A := by
      rw [Finset.card_erase_of_mem hy]
      omega
    have rem := (upper u v h cap lim _).trans (Nat.mul_le_mul_right cap le)
    exact Nat.not_lt_of_ge (ub.trans (Nat.add_le_add_right rem _)) gt

end Shapes

namespace Shapes

/-! ### Sums over balls and coordinate planes -/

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

private def incidence (u v : Word4 → Nat) (x y : Word4) :=
  if dist4 x y ≤ 1 then u y + 4*v y else if dist4 x y = 2 then v y else 0

private theorem incidence_eq (u v : Word4 → Nat) (x : Word4) (a b c d : Symbol) :
    incidence u v x ⟨a,b,c,d⟩ +
    (if x.d=d ∧ x.c=c ∧ x.b=b ∧ x.a=a then 3*u x + 6*v x else 0) =
    (if x.d = d ∧ x.c = c ∧ x.b = b then u ⟨a,x.b,x.c,x.d⟩ + v ⟨a,x.b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.c = c ∧ x.a = a then u ⟨x.a,b,x.c,x.d⟩ + v ⟨x.a,b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.b = b ∧ x.a = a then u ⟨x.a,x.b,c,x.d⟩ + v ⟨x.a,x.b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.b = b ∧ x.a = a then u ⟨x.a,x.b,x.c,d⟩ + v ⟨x.a,x.b,x.c,d⟩ else 0) +
    (if x.d = d ∧ x.c = c then v ⟨a,b,x.c,x.d⟩ else 0) +
    (if x.d = d ∧ x.b = b then v ⟨a,x.b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.b = b then v ⟨a,x.b,x.c,d⟩ else 0) +
    (if x.d = d ∧ x.a = a then v ⟨x.a,b,c,x.d⟩ else 0) +
    (if x.c = c ∧ x.a = a then v ⟨x.a,b,x.c,d⟩ else 0) +
    (if x.b = b ∧ x.a = a then v ⟨x.a,x.b,c,d⟩ else 0) := by
  by_cases ha : x.a = a <;> by_cases hb : x.b = b <;>
    by_cases hc : x.c = c <;> by_cases hd : x.d = d <;>
      simp [incidence,dist4,delta,ha,hb,hc,hd]
  · have ex : x = ⟨a,b,c,d⟩ := by rw [← ha,← hb,← hc,← hd]
    rw [ex]
    omega
  all_goals omega

theorem g_eq (u v : Word4 → Nat) (h : Fin 4 → Symbol → Nat) (x : Word4) :
    2 * gain u v h x + 6*u x + 3*lines v x + 12*v x =
    2*lines u x + lines (lines v) x + 2*fees h x := by
  have H := congrArg (fun G : Symbol → Symbol → Symbol → Symbol → Nat =>
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d) (funext fun a => funext fun b => funext fun c =>
      funext fun d => incidence_eq u v x a b c d)
  have step :
      (∑ a, ∑ b, ∑ c, ∑ d, incidence u v x ⟨a,b,c,d⟩) + (3*u x+6*v x)
      = lines u x + lines v x + planes v x := by
    simp [Finset.sum_add_distrib,ite_and] at H
    unfold lines planes
    omega
  rw [lines_lines]
  change 2 * ((∑ a, ∑ b, ∑ c, ∑ d, incidence u v x ⟨a,b,c,d⟩) + fees h x) + _ + _ + _ = _
  omega

def children (z : Word4) : List Word4 :=
  let vary (a : Symbol) (f : Symbol → Word4) :=
    ((List.finRange 5).filter (fun b => b != a)).map f
  z :: (vary z.a (fun a => ⟨a,z.b,z.c,z.d⟩) ++
        vary z.b (fun b => ⟨z.a,b,z.c,z.d⟩) ++
        vary z.c (fun c => ⟨z.a,z.b,c,z.d⟩) ++
        vary z.d (fun d => ⟨z.a,z.b,z.c,d⟩))

theorem all_children (P : Word4 → Prop) (z : Word4) (h : ∀ x ∈ children z, P x)
    (p : Word4) (hp : dist4 p z ≤ 1) : P p := by
  apply h
  rcases p with ⟨a,b,c,d⟩
  by_cases ha : a = z.a <;> by_cases hb : b = z.b <;>
    by_cases hc : c = z.c <;> by_cases hd : d = z.d <;>
      simp [dist4,delta,ha,hb,hc,hd] at hp
  all_goals simp [children,ha,hb,hc,hd]

end Shapes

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

def blocked (A : Matrix) : Nat :=
  plane (row A 0) ||| plane (row A 1) ||| plane (row A 2) ||| plane (row A 3) ||| plane (row A 4)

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

def planeNear (x : Word4) : Nat :=
  let a := band 125 x.a.val
  let b := band 25 x.b.val
  let c := band 5 x.c.val
  let d := band 1 x.d.val
  (a &&& b &&& (c ||| d)) ||| ((a ||| b) &&& c &&& d)

def blockedNear (A : Matrix) : Nat :=
  planeNear (row A 0) ||| planeNear (row A 1) ||| planeNear (row A 2) ||| planeNear (row A 3) ||| planeNear (row A 4)

theorem planeNear_eq (y x : Word4) : atW (planeNear y) x =
    if dist4 y x ≤ 1 then 281474976710655 else 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := coords x
  simp only [atW,planeNear,dig_or,dig_and,
    band_eq 125 _ _ (by decide) y.a.isLt (idx_lt x),
    band_eq 25 _ _ (by decide) y.b.isLt (idx_lt x),
    band_eq 5 _ _ (by decide) y.c.isLt (idx_lt x),
    band_eq 1 _ _ (by decide) y.d.isLt (idx_lt x),ha,hb,hc,hd,Fin.val_inj]
  by_cases a : y.a = x.a <;> by_cases b : y.b = x.b <;>
    by_cases c : y.c = x.c <;> by_cases d : y.d = x.d <;>
    simp [dist4,delta,a,b,c,d,eq_comm (a:=x.a),eq_comm (a:=x.b),
      eq_comm (a:=x.c),eq_comm (a:=x.d)]

theorem blockedNear_eq (A : Matrix) (j : Symbol) (x : Word4) (h : dist4 (row A j) x ≤ 1) :
    atW (blockedNear A) x = 281474976710655 := by
  have p : dig (planeNear (row A j)) (idx x) = 281474976710655 := (planeNear_eq _ _).trans (ite_eq_left h)
  suffices dig (planeNear (row A j)) (idx x) ≤ dig (blockedNear A) (idx x) by
    have := dig_lt (blockedNear A) (idx x)
    unfold atW
    omega
  have cases5 : ∀ i : Symbol, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  simp only [blockedNear,dig_or]
  rcases cases5 j with rfl|rfl|rfl|rfl|rfl
  · exact Nat.left_le_or.trans (Nat.left_le_or.trans (Nat.left_le_or.trans Nat.left_le_or))
  · exact Nat.right_le_or.trans (Nat.left_le_or.trans (Nat.left_le_or.trans Nat.left_le_or))
  · exact Nat.right_le_or.trans (Nat.left_le_or.trans Nat.left_le_or)
  · exact Nat.right_le_or.trans Nat.left_le_or
  · exact Nat.right_le_or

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

def gross (u v h : Nat) :=
  packedLines u * 2 + packedLines (packedLines v) + packedFees h * 2

def rebate (u v : Nat) :=
  u * 6 + packedLines v * 3 + v * 12

def guards (g r cap : Nat) :=
  (ones * (1099511627776+2*cap) - (g &&& (2^(48*625)-1)) + r) &&& (ones * 1099511627776)

def due (A : Matrix) (p : Option Word4) (g r cap : Nat) :=
  match p with
  | none => (28-sizeA A)*cap
  | some y => (27-sizeA A)*cap + (atW g y - atW r y)/2

def revenue (A : Matrix) (u v h : Nat) :=
  u % 281474976710655 + 4 * (v % 281474976710655) +
    ∑ j, ∑ b, deficit A j b * layerWeight h j b

def verify (A : Matrix) (p : Option Word4) (u v h cap : Nat) : Bool :=
  let a := crop u
  let b := crop v
  let g := gross a b h
  let r := rebate a b
  decide (cap < 4294967296) &&
  (a &&& blocked A == 0) && (b &&& blockedNear A == 0) &&
  (guards g r cap == ones * 1099511627776) &&
  decide (due A p g r cap < revenue A a b h)

private theorem crop_small (u i : Nat) : dig (crop u) i ≤ 16777215 := by
  rw [crop,dig_and]
  apply Nat.and_le_right.trans
  rw [broadcast _ _ (by decide)]
  split <;> decide

private theorem totals (u v h : Nat)
    (hu : ∀ i, dig u i ≤ 16777215) (hv : ∀ i, dig v i ≤ 16777215) :
    (∀ i, dig (gross u v h) i ≤ 10000000000) ∧
    (∀ i, dig (rebate u v) i ≤ 2000000000) ∧
    (∀ x, atW (gross u v h) x =
      2 * gain (atW u) (atW v) (layerWeight h) x + atW (rebate u v) x) := by
  have lu := packedLines_small u hu
  have lv := packedLines_small v hv
  have llv := packedLines_bound _ lv
  obtain ⟨fh,fe⟩ := feesFacts h
  have ut := dig_mul (packedLines u) 2 (by intro i; have := lu i; omega)
  have ft := dig_mul (packedFees h) 2 (by intro i; have := fh i; omega)
  have us := dig_mul u 6 (by intro i; have := hu i; omega)
  have vt := dig_mul (packedLines v) 3 (by intro i; have := lv i; omega)
  have vd := dig_mul v 12 (by intro i; have := hv i; omega)
  have pair := dig_add (a:=packedLines u * 2) (b:=packedLines (packedLines v))
    (by intro i; rw [ut]; have := lu i; have := llv i; omega)
  have pair' := dig_add (a:=u * 6) (b:=packedLines v * 3)
    (by intro i; rw [us,vt]; have := hu i; have := lv i; omega)
  have eg (i : Nat) : dig (gross u v h) i =
      dig (packedLines u) i * 2 + dig (packedLines (packedLines v)) i + dig (packedFees h) i * 2 := by
    unfold gross
    rw [dig_add (a:=packedLines u*2 + packedLines (packedLines v)) (b:=packedFees h*2)
      (by intro j; rw [pair,ut,ft]; have := lu j; have := llv j; have := fh j; omega),pair,ut,ft]
  have er (i : Nat) : dig (rebate u v) i =
      dig u i * 6 + dig (packedLines v) i * 3 + dig v i * 12 := by
    unfold rebate
    rw [dig_add (a:=u*6 + packedLines v*3) (b:=v*12)
      (by intro j; rw [pair',us,vt,vd]; have := hu j; have := lv j; have := hv j; omega),pair',us,vt,vd]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [eg]
    have := lu i
    have := llv i
    have := fh i
    omega
  · intro i
    rw [er]
    have := hu i
    have := lv i
    have := hv i
    omega
  · intro x
    have eu := packedLines_eq u (by intro i; have := hu i; omega) x
    have ev := packedLines_eq v (by intro i; have := hv i; omega)
    have ee := packedLines_eq _ lv x
    rw [show atW (packedLines v) = lines (atW v) from funext ev] at ee
    have eq := g_eq (atW u) (atW v) (layerWeight h) x
    rw [← eu,← ev x,← ee,← fe] at eq
    unfold atW at eq ⊢
    rw [eg,er]
    omega

private theorem guard_bound (g r cap : Nat) (hc : cap < 4294967296)
    (hg : ∀ i, dig g i ≤ 10000000000)
    (hr : ∀ i, dig r i ≤ 2000000000)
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

private theorem revenue_le (A : Matrix) (u v h : Nat) :
    revenue A (crop u) (crop v) h ≤
      demand A (atW (crop u)) (atW (crop v)) (layerWeight h) := by
  have len (z : Nat) : crop z < 2^(48*625) :=
    lt_of_le_of_lt (show crop z ≤ ones*16777215 from Nat.and_le_right) (by decide +kernel)
  simp only [revenue,demand,Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.add_le_add_right (Nat.add_le_add (weight_total _ (len u))
    (Nat.mul_le_mul_left _ (weight_total _ (len v)))) _

theorem verify_sound (A : Matrix) (p : Option Word4) (u v h cap : Nat)
    (test : verify A p u v h cap = true) : Valid A p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨hc,hu⟩,hv⟩,ht⟩,hd⟩ := test
  obtain ⟨hg,hr,eq⟩ := totals (crop u) (crop v) h (crop_small u) (crop_small v)
  refine ⟨atW (crop u),atW (crop v),layerWeight h,cap,?_,?_,?_,?_⟩
  · intro i x hit
    have zero := congrArg (fun k => dig k (idx x)) hu
    change dig (crop u &&& blocked A) (idx x) = dig 0 (idx x) at zero
    have e : dig (blocked A) (idx x) = 281474976710655 := blocked_eq _ _ _ hit
    rw [dig_zero,dig_and,e,dig_full _ (dig_lt _ _)] at zero
    exact zero
  · intro i x hit
    have zero := congrArg (fun k => dig k (idx x)) hv
    change dig (crop v &&& blockedNear A) (idx x) = dig 0 (idx x) at zero
    have e : dig (blockedNear A) (idx x) = 281474976710655 := blockedNear_eq _ _ _ hit
    rw [dig_zero,dig_and,e,dig_full _ (dig_lt _ _)] at zero
    exact zero
  · intro x
    have b := guard_bound _ _ _ hc hg hr ht x
    rw [eq] at b
    omega
  · apply lt_of_lt_of_le _ (revenue_le A u v h)
    cases p with
    | none => exact hd
    | some y =>
      simp only [due,eq] at hd
      change (27-sizeA A)*cap + gain _ _ _ y < _
      omega

end Packed

namespace Packed
open Shapes

/-! ### Constructing candidate dual weights

These computations only suggest numbers to the verifier. Their accuracy
and convergence play no role in the soundness proof. A 3-bit digit per
step selects an inverse power of two for the gradient step. Updates use
48-bit parallel fields with a high guard bit for clipping at zero.
Mode 0 uses just the first demand, mode 1 adds the four other symbols,
and mode 3 also uses layer deficits. -/

def fullMask := ones * 281474976710655
def clip (t : Nat) : Nat :=
  t &&& (((t >>> 47) &&& ones) * 140737488355327)

def advance (x prev inc dec mask beta k : Nat) : Nat :=
  let pos := (x * (16+beta)) <<< (k-4)
  let neg := (prev * beta) <<< (k-4)
  (clip (ones*140737488355328 + pos + inc - neg - dec) >>> k) &&& mask

def weightSum (x : Nat) := x % 281474976710655

def feeDemand (b h : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (b%8)*(h%16777216) + feeDemand (b >>> 3) (h >>> 24) i

def nextFees (b h prev e total m beta k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let d := (b >>> (3*i)) % 8
    let cost := weightSum (e &&& band (5^(3-i/5)) (i%5))
    let x := (h >>> (24*i)) % 16777216
    let old := (prev >>> (24*i)) % 16777216
    let next := if d == 0 then 0 else
      ((((x*(16+beta)) <<< (k-4)) + d*total - ((old*beta) <<< (k-4)) - m*cost) >>> k)
    (next <<< (24*i)) + nextFees b h prev e total m beta k i

def generate (mode m beta ub vb less bills : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, u,v,h,_,_,_ => (u,v,h)
  | t+1, steps, u,v,h,pu,pv,ph =>
    let k := 10 + steps%8
    let outer := mode != 0
    let layered := mode == 3
    let g := if outer then
        let l := packedLines v
        (packedLines (u*2+l) - 6*u - 3*l - 12*v) >>> 1
      else packedLines u - 3*u
    let g := if layered then g + packedFees h else g
    let D := weightSum u + (if outer then 4*weightSum v - weightSum (v &&& less) else 0) +
      (if layered then feeDemand bills h 20 else 0)
    let e := clip (ones*(140737488355328+768*m-D) + m*g)
    let total := weightSum e
    let l := packedLines e
    let u' := advance u pu (ones*total) ((l-3*e)*m) ub beta k
    let v' := if outer then
        let j := (packedLines l - 3*l - 12*e) >>> 1
        advance v pv ((ones*4 - (less &&& ones))*total) (j*m) vb beta (k+5)
      else 0
    let h' := if layered then nextFees bills h ph e total m beta (k+2) 20 else 0
    generate mode m beta ub vb less bills t (steps >>> 3) u' v' h' u v h

def propose (A : Matrix) (p : Option Word4) (n : Nat) : Nat × Nat × Nat :=
  let ban := match p with | none => 0 | some y => planeNear y
  let less := match p with | none => 0 | some y => plane y
  let ub := (fullMask ^^^ (blocked A ||| ban)) &&& (ones*16777215)
  let vb := (fullMask ^^^ (blockedNear A ||| ban)) &&& (ones*16777215)
  let initial := ub &&& (ones*65536)
  let t := n % 256
  generate ((n >>> 8) % 4) (22 + (n >>> 36) % 8) ((n >>> 10) % 16)
    ub vb less (n >>> (39+3*t)) t (n >>> 39) initial 0 0 initial 0 0

def wins (A : Matrix) (p : Option Word4) (n : Nat) : Bool :=
  let (u,v,h) := propose A p n
  verify A p u v h ((n >>> 14) % 4194304)
end Packed

namespace Packed
open Shapes

theorem wins_sound (A : Matrix) (p : Option Word4) (n : Nat)
    (ok : wins A p n = true) : Valid A p := by
  unfold wins at ok
  cases he : propose A p n with
  | mk u r =>
    rcases r with ⟨v,h⟩
    rw [he] at ok
    exact verify_sound A p u v h _ ok

def unpack (n : Nat) : Word4 :=
  ⟨Fin.ofNat 5 (n/125),Fin.ofNat 5 (n/25),Fin.ofNat 5 (n/5),Fin.ofNat 5 n⟩

def tailData (n : Nat) : Nat :=
  n >>> (39 + 3*(n%256) + (if (n >>> 8)%4 == 3 then 60 else 0))

def siblings (A : Matrix) : List Word4 → Nat → Bool
  | [], _ => true
  | p::ps, n => wins A (some p) n && siblings A ps (tailData n)

theorem siblings_sound (A : Matrix) (ps : List Word4) (n : Nat)
    (h : siblings A ps n = true) : ∀ p ∈ ps, Valid A (some p) := by
  induction ps generalizing n with
  | nil => simp
  | cons a as ih =>
    rw [siblings,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨wins_sound _ _ _ h.1, ih _ h.2⟩

def check (A : Matrix) (n : Nat) : Bool :=
  if n%1024 = 0 then wins A none (n >>> 10) else
    let z := unpack (n%1024-1)
    decide (∀ i, 2 < dist4 (row A i) z) && siblings A (children z) (n >>> 10)

theorem sound (A : Matrix) (n : Nat) (h : check A n = true) : Certified A := by
  unfold check at h
  split at h
  · exact Or.inl (wins_sound _ _ _ h)
  · let z := unpack (n%1024-1)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Or.inr ⟨z,h.1,all_children (fun p => Valid A (some p)) z
      (siblings_sound _ _ _ h.2)⟩
end Packed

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

def verified (q : Matrix → Nat → Bool) (x y z : Nat) (t : Branch Nat)
    (h : branch 3 q (three x y z) t = true) : Checked q :=
  ⟨three x y z, t,h⟩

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

namespace Shapes

def t0 := verified Packed.check 0 0 0 (18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[370535430094848,300166685917184,300166685917184,25561843954092032,25561843954092032,2971886592984064,534937099490742978596505063022336777642348393206425859439071735842260371582702277404371174498323459178139181555929328752028980921669325986157290146850217556521153748434811441077976180950596268449139672498677027042945582053010247283414940624747462743417218477752896794164430941273480408079985]) (by decide +kernel)
def t1 := verified Packed.check 0 0 1 (8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[3114822148293632,3044500883637248,3044500883637248,25560551823247360,3044500883637248,25560551823247360,25490302197303296,25490302197303296,2971651560965120,25419028473317376,20351789332170752]) (by decide +kernel)
def t2 := verified Packed.check 0 0 3 (8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947799976,[3114822148293632,25560551823247360,2411211344839680,25490302197303296,3044500883637248,25490302197303296,25560551823247360,2971651560965120,25490302197303296,25420078928365568,25419028473317376,2971651560965120,20351789332170752]) (by decide +kernel)
def t3 := verified Packed.check 0 0 4 (73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242787979864470351196357759517830229425479312390699454799890959430375114289616,[3042556504966144,25489324874139648,25489324874139648,25489324874139648,25488852645840896,25419029597390848,25419029597390848,25418546128357376,25418546128357376,25418342922717184]) (by decide +kernel)
def t4 := verified Packed.check 0 0 10 (3312420307446770454602329298127889530941151888173012487232882646342591373823977395611210884980126588551152494347875966931019732542015014835468707984384,[3042556504966144,25489324874139648,25488852645840896,25418721165051904,25419029597390848,25418546128357376,25418546128357376,25418342922717184]) (by decide +kernel)
def t5 := verified Packed.check 0 0 14 (207021952319779447547287910649079332380924886196099139663059240808060975040219798959442279071323650077601647707427582986613022274910517616825262882816,[25488391540836352,25418049656981504,25418049656981504,2900379615364096]) (by decide +kernel)
def t6 := verified Packed.check 0 0 51 (2251799813685248,[84662406873088]) (by decide +kernel)
def t7 := verified Packed.check 0 1 1 (8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[3114050950005760,25560567291840512,25560567291840512,25559394480556032,25560567291840512,25559394480556032,25489183307991040,25489183307991040,53822323958850828379136,4234845715661283401728,104792092225597085696]) (by decide +kernel)
def t8 := verified Packed.check 0 1 2 (17596837578207141956219807474528720139971631621656397583680460309514171287206091916099814031779384252013726030047641514501119213371399943148417507704969805234620,[10545969144475423744,25559923835275264,25490946022967296,25490650710411264,25489494005254144,25490946022967296,25489494005254144,105409720537177921536,10581926369286951936,25419454161618944,25419031996532736,430428461328066031921152,43342267411707917771776,6743926606174029357056]) (by decide +kernel)
def t9 := verified Packed.check 0 1 3 (31438180330729458835403531738771277422157542071856826975854398302692906402722228265368448894439837592513445439282916177684141544165613680229114792,[25560567291840512,25559923835275264,2408789922808832,25489157739513856,2408789922808832,25490650710411264,25489157739513856,5399625269388352954368,5399625269388352954368,25489157739513856,2848409187303313374194688,25418876001978368,53948860964873083823104,431740481496066882021376,52620943651345242530816,822522321598860499968,431593195210336568879104]) (by decide +kernel)
def t10 := verified Packed.check 0 1 4 (64385393317333931694906433001003576160578646163162781646549807723915072312775123487474583335812787389467536259651412331897121882451176817105088557520,[10545967819914220544,1322525293905186816,25489157739513856,25489494005254144,1322525293905186816,2774034225544862943423488,2774034225544862943423488,346588297813375243528192,2763261651264513699228672,677258715869062634496,345407381862822651635712,33879087701394084340736,354852110324628867524608,2160142755127070714506240,431590601699558012495872]) (by decide +kernel)
def t11 := verified Packed.check 0 1 8 (167233817205922486367613047451040932425411762985361252422879746895888775522990411058236505319859377082988998416693415728384,[25560567291840512,10545969144475423744,25559923835275264,25489157739513856,5399625269388352954368,2848409187303313374194688,2339801104647168,25418876001978368,25419031996532736,25418876001978368,53967595939355962647552,5399336968221946290176,25489494005254144,105409720537177921536,10581926369286951936,43323536940791950746624,2755161220199213121416192,105409085942841481216]) (by decide +kernel)
def t12 := verified Packed.check 0 1 10 (197435635772154954350133496411316962894269936571896820499472775837337456573485216105587556962981137597072188300943969186980036112311816795935744,[10545967819914220544,346588297813375243528192,2774034225544862943423488,2763261651264513699228672,25418081248479232,25418081248479232,25418050797832192,25417634873870336,43175926958612968121344,53967272241373620741120]) (by decide +kernel)
def t13 := verified Packed.check 0 1 11 (350714734221034754130812437688045393517817129568276321241147106962206937365590386531602803604543241851927643058808942058098763776,[1322525476575514624,84652628893628372992,43196715645332708402176,84621034192811071488,345425828607564463482880,84652558666282571776,345407381862697376163840,43326131014486604129280,10870086146779517952,345573726818515142322176,53948825498254132126720,1414864174226229949386209280,346753989676124949456896]) (by decide +kernel)
def t14 := verified Packed.check 0 1 12 (13647725468218340345029495125240358697717341221938161956752713813146572545407988474898724264951296608520499434930317381632,[1322525476575514624,84652628893628372992,43196715645332708402176,674628613192387927040,674948368695802469376,22106072134925825388589056,43175926959441963918336,22106238475378303859437568,674624109448006736896,42161387560098841240576,33731513748722266678272,345407706121918949107712,4216435000371942793216,2763277463331848712104960]) (by decide +kernel)
def t15 := verified Packed.check 0 1 14 (12339677705916117799156398983449852959825813755081884769712192290824578411555946294757601016328719404164288327044709437952051195095797738192896,[5396990662431080456192,43175922454945896342528,356032737973815571654656,2763259304818313054399488,43175922454937474180096,33733819590970499408896]) (by decide +kernel)
def t16 := verified Packed.check 0 1 47 (611658444491840878018560,[43175922455396196819968,345407377358594348427264,840933035874169396224]) (by decide +kernel)
def t17 := verified Packed.check 0 1 51 (2251799813685248,[1317386878901555200]) (by decide +kernel)
def t18 := verified Packed.check 0 3 3 (8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947801512,[3114050950005760,25559394480556032,2408789922808832,25489183307991040,25560567291840512,25489183307991040,25559394480556032,1642280705699352576,25489183307991040,53948860964839932044288,201057548867996672,53822323958850828379136,2336171739841536]) (by decide +kernel)
def t19 := verified Packed.check 0 3 4 (4398780318509304127520868388262708990157969452979801357853721426955917382231272297782021119780865171780766403872261604098804406047008145749729753785723473900752,[10545967819914220544,43178557132278019924992,345407670163487872526336,25489157739513856,345407670163487872526336,25488298578282496,13135466267621200896,5399625198155229831168,674664079759380585472,2763240894102728585784320,6596357719240412766208,14109200515951590082002041856]) (by decide +kernel)
def t20 := verified Packed.check 0 3 6 (669258050058450809115835386218818083720256784264289325972588087830807829152970197614354219898129556491346116593126745322432,[2407031133701120,2408789922808832,84364398112659216384,84364398112659216384,43178557132278019924992,20984575420270592,2338238810293248,2338004751352832,2339019957470208,2338004751352832,2338004751352832,6743642879715802357760,2338004751352832,5399332464290952126464,12887134879140025344,2338004751352832,84039505944809314304,84327736094669936640,2763259340847637582588928,2336171739841536]) (by decide +kernel)
def t21 := verified Packed.check 0 3 7 (92480583898716334533340409605407128107287419874203481971141758467172019624787102836422510910015327872,[25488327334430720,5399625269388352954368,5397314921882954244096,5397314921882954244096,674948439065268067328,345407670163487872526336,677218252867981286400,345407381862991128438784,25418876001978368,25418050797832192,674624109339709807616,43176246714648472069120,345407381862766229858304,345428129945804224866304,5396995096306795945984,43176246714590288684032,356035332047897292187648,5418031409565854081024,3378494864904700711414784,43176246714595204408320,138087392985729202943702016,345407377358350994909184,220974221883075899302097920,42013777578433107207168,1415468637099444828044802048]) (by decide +kernel)
def t22 := verified Packed.check 0 3 9 (41603167821359078893820446382355480902957402047206923514903006383777096395096338145977315647246557601676728772511767737463916023712427863455798841148710400,[25489157739513856,25559923835275264,2848409187303313374194688,84368269213776746496,674948368653322558464,103103243331163920384,677254211483053595648,2336421384815616]) (by decide +kernel)
def t23 := verified Packed.check 0 3 10 (794402166719941666403384961780935759972163695263848778230758936792869827789366118797444928529916535216546411520,[25488327334430720,5397314921882954244096,345407670163487872526336,677218252867981286400,43175921893111778780160,345407377359087799904256,10581855081486881792,22106090577166053734887424,5397314851660675162112,27632421510942008194117632,3378347254923305694538752,176848577077123282465993728,43175958484212358587392,25418050797832192,86638645086528739328,22105924556469375081656320,260386369951349706074112,133327247539471314458784768,90894651525944063412218642432]) (by decide +kernel)
def t24 := verified Packed.check 0 3 13 (26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485515350366277129555158858899456,[10545967819914220544,13135466267621200896,1322525293905186816,2763261610661398738643968,2774034225544862943423488,43175958484395330905088,5396990592481145921536,43173616611889253458944,346588297813375243528192,345555275570401135044608,2763261651264513699228672,6577870442367537913856]) (by decide +kernel)
def t25 := verified Packed.check 0 3 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259331749002276240813825653517527478328416061046784,[1318020192767315968,2753666705165443453168640,2753814571852742257552384,44356554607801920398336,2083238279083389784960000,5247110795651294699520,22106072454681296238555136,2753816877694766984211456,221059374359562720279278592,220454891016922962072712192]) (by decide +kernel)
def t26 := verified Packed.check 0 3 35 (59935455811938812376486792229741537837760705147699200,[1322525476575514624,674624109654601374720,43196963272764154717184,84652628893628372992,52786716087742591149056,33731225517896183587840,43196715645332708402176,674624108535259077632]) (by decide +kernel)
def t27 := verified Packed.check 0 3 36 (1836395515985809207443420796998442521045499904,[84332802929480177664,5396994533727568666624,269849513632734836172800,43157475147509329306624,43175926395847849288704,11323749096801723845786483712,22106072166450572278378496,269849549661498401368064,27621796186354355780202496]) (by decide +kernel)
def t28 := verified Packed.check 0 3 38 (1839796196375331554554643413826220453626688569344,[1317949653650509824,176243966557333550273672192,2687553574405025989405696,176242933539665736893477888,345407377358100259416064,22106072130420565454368768]) (by decide +kernel)
def t29 := verified Packed.check 0 3 50 (5629499534213120,[5396990662431080456192,2764587218188896568355840]) (by decide +kernel)
def t30 := verified Packed.check 0 3 51 (2251799813685248,[4031894373543336484864]) (by decide +kernel)
def t31 := verified Packed.check 0 4 4 (73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242793280405664686349346509410332458181026794842390081656765337759777886844112,[25557895637633024,25487808532580352,25487808532580352,10541392867642840064,25487232704972800,672318266164955323392,345407381861720875083776,2763259021090612105456640,22106238151117989703856128,43175598194663365813248]) (by decide +kernel)
def t32 := verified Packed.check 0 4 7 (22995531500686216908618013276234822154815143209098000605873193837699961659782099040130468756976471161679770228325552417267018666895232,[5394720848146424930304,25487593851324416,43175958554337128489984,345386624841691928995840,66205814145057560576,20913934532872192,84364327665884207104,5396990592337633615872,176848577365353955557651456,22096625091613040462278656,43155205896851352986624,674660137970835659776,43175634223741654803456,269683492935704717043712,22106072130421440621064192,2083219508079193331084288]) (by decide +kernel)
def t33 := verified Packed.check 0 4 10 (794402166719941666403384961780935759972163695263848778230758936792869811796094873513337145751309985923440473088,[25487808532580352,25487593851324416,43175958554337128489984,345386624841691928995840,345407381861684636297216,43175634224582528869376,2763259016588017231997952,334782057275148259567616,22106072166451068514873344,43026366918381479666688,43175926957896715215872,90545866813637507013321703424,176848577041094751835665408,345573398055669480826880,22106072134925083600760832,1414099150819975278443378688,33583620039568402686976,2762078424966645442161664,176848558306118950401881088]) (by decide +kernel)
def t34 := verified Packed.check 0 4 13 (108438306997739500833954576106496794110194316016314174396443864083440953895835349740261863493067630011478760028645046467460767744,[10541392867642840064,10536888601238574080,345407665589118693287936,5396990591375628050432,43176251217526561711104,345407377358532037847040,176839113861383976796566528,43323820666969662694400,1414788616326474192554833920,2763259016587375100832768,1414787435730349706166941696]) (by decide +kernel)
def t35 := verified Packed.check 0 4 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259314978841886945785223218657386446760563563773952,[5396702431237123350528,43157187479523224986624,43175922454552218969088,22104891574829670233812992,176157928637131452677370880,259221883202228615915520,345407377358288248121344,22105906073695468393607168,176773019177367366787937280,2762076119122660700466176]) (by decide +kernel)
def t36 := verified Packed.check 0 4 35 (60440850798780179468810076875238155226713332168785901775742344689090560,[84364326843079202816,176839130002285234180076544,345407372854100763879424]) (by decide +kernel)
def t37 := verified Packed.check 0 4 36 (1836395515985809207443420796998442521045499904,[508603412753381596160,672354294759993383936,344224479894596888832000,8234916187040912384,41976924059791554257920,1376102824078109317933316096,5794974172453459416657014310912,1458299172934062071797004288,176837949406160879560438784]) (by decide +kernel)
def t38 := verified Packed.check 0 4 38 (1839796196375331554554643413826220453626688569344,[345407377357872089278464,8532868134149629310609144832,43026042658466957370368,11312868745686275772237495296,1100466722635049272301598720,176762393564550217616864256]) (by decide +kernel)
def t39 := verified Packed.check 0 4 50 (5629499534213120,[44356514074630720332800,1762959104800971099812673536]) (by decide +kernel)
def t40 := verified Packed.check 0 4 51 (2251799813685248,[43175629156100212794368]) (by decide +kernel)
def t41 := verified Packed.check 0 10 10 (3312420307446770454602329298127889530941151888173012487232882646342591373823981343410121249201444306437665763780228503003297644908810983872365033108480,[25557895637633024,25487808532580352,25487232704972800,84332801753632217088,84328298313723942912,672322768708188511232,43175890928867700909056,43028348500984346977280]) (by decide +kernel)
def t42 := verified Packed.check 0 10 12 (888413262142194811380217923232061521907407743584031606953654736486681387430735838393249748827957516966396330471978734040855414763520,[5394720848146424930304,345386624841691928995840,345407376796253777045504,43175962424575662236672,2763259021090535400025088,345407377358365221988352,43175922454887075423232,22106072130421158528954368,33731193991862296781824,345407413386296620492800,43155133837747315287040]) (by decide +kernel)
def t43 := verified Packed.check 0 10 14 (179565943921859693351964218650389418469069842177587048641175967216616531536506173065611457803520693400631362075659666982346876469248,[5396702431237123350528,17270366550623163306225664,17260905672252849029918720,176848410732166837114516480,1414713056156904590832318464,268671268386120886396928,133327229088222360248529920,1414184134681691807986759680,176848427161297125318341632]) (by decide +kernel)
def t44 := verified Packed.check 0 10 20 (190471550733857779394198946727778220837204327785425530803410494743484782936754108533531208275934265603140705882360626806784,[7906151741873198080,176848556287944707802149888,133242223897457628661429248,22104889237460845589442560,132733259781719825442681856]) (by decide +kernel)
def t45 := verified Packed.check 0 10 22 (185009728312080158959596085618881788046348201627202388894081940292723642420975950516465653635095603366068224,[43175926395566981915648,176242767518968646309262336,11318307602155149938490620928,65876487641595123712,22106053683677140318433280,2157449494462458928049152,1066607204748818881964947456]) (by decide +kernel)
def t46 := verified Packed.check 0 10 24 (12110452800563859632743528395808099967084086145189885827543951974229957083374065355264444109673814032384,[132637782316697831489942528,8494247424608429872275012608,1414702414403186727440103424,87761029618026400905652355072,36218587972305910367723380034560,721895211441197515563072504832]) (by decide +kernel)
def t47 := verified Packed.check 0 10 47 (149333311931606368256,[43028024241739101381632,4368828561586614009540683778048,8493568750195012334013922304,5794974172469599754042687375360]) (by decide +kernel)
def t48 := verified Packed.check 0 10 51 (2251799813685248,[43028383965865699189760]) (by decide +kernel)
def t49 := verified Packed.check 0 14 14 (207021952319779447547807786216726985167095838855625967857453572759693940648064263880807520566537204881921642912655497560558473200224138116485449203712,[2968507326137344,2752467635274273237511168,22105903799377249539469312,20911377399941120]) (by decide +kernel)
def t50 := verified Packed.check 0 14 24 (45925409385780377082604985265115593141512751278716343371390445772522495745789507467397830198080670191845376,[1061083345394459393083324416,4029301426444508864512,16590327325841232480972800,2317987188196092145624932150170624,1370587097396013753187710976]) (by decide +kernel)
def t51 := verified Packed.check 0 14 46 (84067303244672674120283746438479872,[345407084622384448153600]) (by decide +kernel)
def t52 := verified Packed.check 0 14 51 (2251799813685248,[7911217517202248704]) (by decide +kernel)
def t53 := verified Packed.check 0 51 51 (2251799813685248,[81363871989760]) (by decide +kernel)
def t54 := verified Packed.check 1 1 1 (8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[25630025872050176,25558878547609600,25558878547609600,25558872977573888,25558878547609600,25558872977573888,201127813006232576,201127813006232576,25487057685055488,344076905378330050570240,674623543785949240320]) (by decide +kernel)
def t55 := verified Packed.check 1 1 2 (15350673989613993571974380731821912803787862339773841296803905421236770704454213020199437936738201949469455780899861414884834738362116054799700,[25558747853096960,677258856512279813120,102779687454291007488,25489500565145600,25488591357478912,84332873366054639616,25488591357478912,25489500565145600,84332873366054639616,41848081211648019276800,41848081211648019276800,508927742114622610432,6725480494560493707264,10869522875273974784,4068864989174801899520,6743602909389698113536,11225739789918570453938176,2763111442634630704933888,1468152313939721532222464]) (by decide +kernel)
def t56 := verified Packed.check 1 1 3 (31438180330729458835403531738771277422157542071856826975854398302692906402722228265368448894439837592513445439282916177684141544165613680229114792,[25558747853096960,102779687454291007488,2407584479839232,1646783775082811392,2407584479839232,25488591357478912,1646783775082811392,508927741870212127744,508927741870212127744,20983934278961152,1322523524378660864,10581292216929489920,506301510298597596160,674628049375455091712,22030366692180031177764864,11318752685196160886725688320,5378543283644302106624]) (by decide +kernel)
def t57 := verified Packed.check 1 1 4 (64385393317333931694906433001003576160578646163162781646549807723915072312775123487474583335812787389467536259651412331897121882451176817105088557520,[1318090647578611712,1318019777631883264,1646783775082811392,84332873366054639616,1318019777631883264,2763259016657618569538560,2763259016657618569538560,345428166044269270804480,22106071842260270988668928,508643381883354225664,63575148089972889600,20746028276948521825873920,132031990664293841810502656,22011606069729751896961024,6174448088778364179757774389967762518016]) (by decide +kernel)
def t58 := verified Packed.check 1 1 8 (167233817205922486367613047451040932425411762985361252422879746895888775522990411058236505319859377082988998416693415728384,[25558747853096960,677258856512279813120,102779687454291007488,20983934278961152,508927741870212127744,1322523524378660864,2338054982337536,10581292704458609664,41831655951218630468608,84332239880574736384,506337539508235410432,10541321813901710336,41848081211648019276800,508927742114622610432,6725480494560493707264,175401895181879277004800,2763111442071981013347328,1393625162039047901686784]) (by decide +kernel)
def t59 := verified Packed.check 1 1 10 (197435635772154954350133496411316962894269936571896820499472775837337456573485216105587556962981137597072188300943969186980036112311816795935744,[1318090647578611712,345428166044269270804480,2763259016657618569538560,22106071842260270988668928,2336093256025088,84327735609825171456,5397026057610951925760,345407377357035308853248,93942690027015764718924800,726891172801008151938328445952]) (by decide +kernel)
def t60 := verified Packed.check 1 1 11 (350714734221034754130812437688045393517817129568276321241147106962206937365590386531602803604543241851927643058808942058098763776,[84040137667775567872,2743041096922462252182528,93876597937143770497692672,345407417328432453789696,43009612965013883986944,11307428598272954693378391040,345405071514367813494784,5397030561289214107648,708784201852845890194126848,2763092995890024570432512,90236965184114542857094709248,90502344303539196506470891520,5794974152383401300756026902528]) (by decide +kernel)
def t61 := verified Packed.check 1 1 12 (13647725468218340345029495125240358697717341221938161956752713813146572545407988474898724264951296608520499434930317381632,[84040137667775567872,2743041096922462252182528,93876597937143770497692672,84039504639592241152,11307353038067356922071235584,2763259016586148250135552,4214092564841186205696,2071432330787148365048832,84327734884764227584,1469330311487133840321536,8532941333171423091119635456,724376586009311434661658903552,46359440297582623615809636813824,2967026737618810985817091997717504]) (by decide +kernel)
def t62 := verified Packed.check 1 1 14 (12339677705916117799156398983449852959825813755081884769712192290824578411555946294757601016328719404164288327044709437952051195095797738192896,[22020919617974474875351040,172872633660160846342144,11229895602131535453716757504,545794084872568676811099096064,87722420414064794064506601472,2277902937975419857679023254406455296]) (by decide +kernel)
def t63 := verified Packed.check 1 1 47 (611658444491840878018560,[6057061104973068378689256448,46359787777865376038205824977920,288500825764442986769419248619520]) (by decide +kernel)
def t64 := verified Packed.check 1 1 51 (2251799813685248,[7419461574595000169291095230464]) (by decide +kernel)
def t65 := verified Packed.check 1 2 3 (2148470481756224712950741615903868224933000395645847398463331239367086768038097823003329240367581955785528181050394495936636034147721516534108214456679885480,[677258856512279813120,65922228305737553920,5544605148622913282048,10581362265346282496,345407377429461526915072,5544605148622913282048,345407377429461526915072,674948438895230983168,43157804543707863589888,10576788604031341568,84044009473804605440,26941775120087596407992320,138162948511524193962046464,2763259056556809831590912]) (by decide +kernel)
def t66 := verified Packed.check 1 2 4 (1074235240878112356475370807951934112466500197822923699231665619683543384019048911501664620183790977892764090525197247968318017073860758267054107228339942736,[65886198556192151552,25488630028961792,13139969797069476864,84332872194635864064,25488630028961792,84332872194635864064,674664711481826745344,260386333992488461674496,33878762879592948573184,524748254045335985152,176848558594349559639454720,1414109923718513933694285824,2760879386038150248803328]) (by decide +kernel)
def t67 := verified Packed.check 1 2 5 (434366036712623101511303189558936876628875618895551977906008817050439542164427340772277621600807380795440906487650626196982885341877785000818109500301515232,[10834128598620705792,5397314922070456410112,508927742108817693696,2338960549348352,2338472936342528,672349229832668716032,2337463417701376,6725196135887358926848,379800463461403597824,10869523384965796864,5397026620844188639232,674664078068774083584]) (by decide +kernel)
def t68 := verified Packed.check 1 2 6 (2691539234327977014860965125420105413862254350510294373704288110229303700173834701180851520,[25488591357478912,10545896659050566656,10540829656367502336,5544605148622913282048,43028384601746646770688,43028384601746646770688,10545896659050566656,53930410348656207078400,5396990661847367557120,2337432631510016,2083238242492815137319936,2338054982337536,674619043578356177920,674628050504494619648,4068824456825970630656,506297006835486432256,5376277974760995954688,6577906471481931472896,65917021069956356096,43009941728882351678464,693106320137362873344,43175922454833858094080,672322207030937918464,63615681670872569856,33731188925833480774656,345259802843013396310016,21416772644619559262760960,2772703753494121570905088,138162950812862392115934208]) (by decide +kernel)
def t69 := verified Packed.check 1 2 7 (92480583898716334533340409605407128107287419874203481971141758467172019624787103721866226448073817728,[269849518206628012238848,5397314922070456410112,2763111478734333724863488,5378548421284835893248,2761930887113537276095488,176847396449543932953506816,2753814283691593345018880,260402510290431085914112,2337458183209984,16666032762959601928777728,16590182097703497886609408,4214092565493853462528,176772998428722798024209408,1414713056156904995364550656,5396990029752383315968,5394684186882638618624,260404820637279539177472,133327229088223506082051072,2072594511694051757009920,176848556328477406589367296,43175922453748170892288,2687701152860871058271232,16590348078429090259939328,2763259016586818701241344,176839132307564428272874496]) (by decide +kernel)
def t70 := verified Packed.check 1 2 9 (423711092269715030474306998425103296312370719326644614647145271645364383948265270157626214541730613338487213647054949875444224,[25489500565145600,25488630028961792,5397314922070456410112,508927742108817693696,2338317596099584,82026397210495686656,674659575684773452800,379764434271546121216,674664079383218625536,102815012517378529280,431588263769924170688512,176848722345232913310692352,656501062264207449088,420651646435656685594624,43175958483619971867648,22181630034116891160621056]) (by decide +kernel)
def t71 := verified Packed.check 1 2 10 (794402166719941666403384961780935759972163695263848778230758936792869827789366605575275416170006709950577374208,[269849518206628012238848,5378548421284835893248,176847396449543932953506816,2753814283691593345018880,65876488031967385600,84035001753315317760,33878762878977241523200,4068825017662011613184,545500841639544888320,4068864988111243845632,2158796106217791094270976,172003426723826347593970688,344206032588708355516416,5396994533656114503680,22105924556469049100349440,22030348245998532249530368,1066617977971617864055011328,11318299485876550138487389184,11274107432719873917238393856]) (by decide +kernel)
def t72 := verified Packed.check 1 2 13 (26481943266857189404644187401568956019523169957915288415446579477835273996766579384851638408857460082489851411559198682423296,[674624178987151137792,53801247111051398358016,5396990029465643917312,5396990591300432568320,674623546590160231424,2073791208186724521880576,1409951732460336392587720704,16665903636312246709137408,44504127998443377402880,33731189488310266373120,21501590773869912301514752,84328297197066000384]) (by decide +kernel)
def t73 := verified Packed.check 1 2 14 (54235019810523523900711295798413221927983452073810510674834594770606641145377954580174949587618230908840701616253420850379177984,[4197916266994494087168,2753811689547262971620352,2763256710744510791953408,2083072222357046311267328,1414788468752521448209266688,260402474822495273756672,65917582765879990272,1414787433392980632263473152,721895976630588437550391641088,2965580823655284503587122790290432]) (by decide +kernel)
def t74 := verified Packed.check 1 2 35 (59952994902087886955423982282620744899710227247529984,[43175921892938805683200,22107252725984260428673024,43157475710684365857792,674664078768467876864,10581291668599739392,8532943839911567628786744320,344226785737490910160896,22786092903391299544035328]) (by decide +kernel)
def t75 := verified Packed.check 1 2 36 (1836918221604818779085045549857412485889392640,[5378543286098909470720,506337539561184304128,176763555997658531312448512,260402186030847645198336,2763240321582974469417984,22106051377833951101988864,11318232192158110709395241984,22030511672059001245282304,2073645647341689133607936]) (by decide +kernel)
def t76 := verified Packed.check 1 2 38 (1839796196375331554555107641340952497618054807552,[2082036610615757589457920,90197620785709434834347114496,1409187868925202857269934080,11269951729462361814190799872,8841824389128947633220500480,2965600669370895525446928957461504]) (by decide +kernel)
def t77 := verified Packed.check 1 2 50 (5629499534213120,[1419019856406894566821607424,368193134123657163523589424128]) (by decide +kernel)
def t78 := verified Packed.check 1 2 51 (2251799813685248,[90545856374792906028074942464]) (by decide +kernel)
def t79 := verified Packed.check 1 3 3 (31438180330729458835403531738771277422157542071856826975854398302692906402722228265368448894439837592513445439282916177684141544165613680229116328,[25558878547609600,102779687454291007488,10545333629053047808,20983968890357760,10545333629053047808,25488591357478912,20983968890357760,4216723300625601798144,4216723300625601798144,1646783738508480512,10541391992090268672,4050418244753283883008,344076617148950566152192,176848577040530445226226688,5747578753824741662038965248,5396994532252851380224,5394684184636655935488]) (by decide +kernel)
def t80 := verified Packed.check 1 3 4 (15719090165364729417701765869385638711078771035928413487927199151346453201361114132684224447219918796256722719641458088842070772082806840114558160,[65886198556192151552,345555275641150453590016,345405364319136749987840,345555275641150453590016,10545896659050566656,345405364319136749987840,345388935187973882783744,345388935187973882783744,345405395844556372584448,344226785806756569163776,4195686353463126532096,506008775232886676480,2072612634177362302348288,2676927965528415678770176,1414842757524270947616438272,23736191927524216858926855578736640]) (by decide +kernel)
def t81 := verified Packed.check 1 3 6 (669258050058450809115835386218818083720256784264289325972588087830807829152970197614354219898129556491346116593126745322432,[1321959530228092928,10540829656367502336,81733732699655378944,43194373209989537866752,65885566089760348160,2763259052686619565894656,1357919500530356224,1321890972148174848,10581292072293110784,84332239675322275840,63579651887722403840,345404787226059295696896,63575148951449376768,176848577040531411308655616,672029470898917481472,65885494679889254400,23105864337893941584896,2762078100143707381574656,52620366626803822896128,2763256710181322367183872]) (by decide +kernel)
def t82 := verified Packed.check 1 3 7 (5512272351903696926435256576860375887589896909845082877346382049749613977956012965157053049472,[43175927028115840181248,81733732699655378944,43028384601746646770688,345388930683814684928000,345407377428056871282688,11318310111237236402932431872,1414788595573957265774884864,11317628889083465471452265472,4068824455552294723584,508643382565985590272,10545263247742735360,32550597305268272374784,2761928256378076073569280,268647885134803659401216,63575147939682588672,138142878449467196456317952,82021892431530694656,132647374334823362112533504,17270347851115612676829184,176687995827525780977497088,2082055056796442000632832,22106072170390683084926976,138076599009779800490390528,11317004210559133138092571648,2942450751945687680440066918400,5708883664129133472591657984,2967026775699824423882110146728960]) (by decide +kernel)
def t83 := verified Packed.check 1 3 8 (11289133776698771305339405469410049817784108871362729732805390437887209426853910433285404796212480,[10545333629053047808,10581362265346282496,345555275641150453590016,65885566089760348160,43194373209989537866752,65885566089760348160,2763259052686619565894656,1357919500530356224,10581292072293110784,527054097220811889664,84044009269927876608,4068828960029437599744,63291422490789681152,2763259016025043740142592,63579651887722403840,63575147988302960640,43175638164210302592000,1554333196409115136502784,63579652793926948864,5376277975137644453888,5396701798559130853376,354851821530735088510976,22106072129857824209514496,2753814283058712968965120,345407417327180504377344]) (by decide +kernel)
def t84 := verified Packed.check 1 3 9 (23120145974679083633335102401351782026821854968550870492785439616793004906196774821602234069521443328,[25488591357478912,13139969797069476864,53930410348656207078400,43028384601746646770688,10545896659050566656,5396990661847367557120,2337432631510016,65885495565759813632,653911492033738972160,65885495443621681152,674628050523436096512,345407376795565877635072,506337539380376247296,527054096509122386944,524743750542580259840,1403217468957654279793664,63286918032084965376,16675350715092373232168960,84327735228898482176,335962643829167494277120,133307177476852416766817280,2073793509526290002095104,176848574734687630141699072]) (by decide +kernel)
def t85 := verified Packed.check 1 3 10 (47350058956142763281070289717968449590931158975592182769224580335192074047890718389324050979351126430720,[43175927028115840181248,11318310111237236402932431872,345407377428056871282688,1414788595573957265774884864,11317628889083465471452265472,33565168228476742804480,345404782722342630467584,43025753865689047770112,43009612964525968991232,174218997717039970265088,65880990756864268288,260383991487138985158656,22937537798785727472640,176828359120795113117201408,653870958319376538624,5397030561058762268672,89844690006587560534284976128,11274183137904788427747900416,90541031130822841340743663616,1414777988695481050568079360,17893610113192084682022806478673920]) (by decide +kernel)
def t86 := verified Packed.check 1 3 11 (96972920742180379199631953342399384762227013582012790311371940526473367650077926621296134961645733312899072,[2763256710814622425295872,356032413784144853608448,345386660870147682609152,171332852989171891512030208,5376277974967640924160,17270200236630987349438464,5375949211680302440448,2763256710743735281921024,63575148447881238528,5394395954880086810624,5560421154705063813120,176839129713491029703799808,176253538115606463730693120,5378547787911578787840,16665903640253154181787648,176773018888574449795216384,48456510108886634075681472512,90546471444877794191778791424,11318299467429243026240715776]) (by decide +kernel)
def t87 := verified Packed.check 1 3 12 (198600541679985416600846240445233939993040923815962194557689734198217456947341041789210724731666926383302266880,[2763256710814622425295872,345386660870147682609152,171332852989171891512030208,2763258727794158701915136,506008775639113407488,16590345483793140666085376,2763259020527877688929280,1066004051886041015516149760,1409952892006635486139398144,1104019120519885866927142912,269846918995019322894336,43028352442771130295296,2763258727793068820409344,1414702285275415170201434112,90545780798486940508912369664,90546471444877794085461573632,289748707943424349973076985794560]) (by decide +kernel)
def t88 := verified Packed.check 1 3 13 (406733909360610133198533100431839109105747811975090574454148575637949351828002476163882365035587142898718673379328,[1318020158910894080,2753814283690722120969216,508602849393829223424,175553465726760445107254272,16665756061797795199201280,7946684930135692288,260386337862862236559360,16579574891096005952942080,269828472251589187348480,344229131550599131703296,90545790243219905829594480640,2083219795746009274919936,1414703613733722424546965504,1370576622275483220688517120,46201336449082463754793778170880]) (by decide +kernel)
def t89 := verified Packed.check 1 3 14 (832991046370529552790595789684406495448571518924985496482096282906520272542504072155540619624694279294119576898846720,[4368557071540745915376593815552,1061017251322932697536411648,1403198733982823709944832,22019886347472338217349120,133231617023556369718981632,34792481045699945337166438091776,1061706700399738761178527744,1413504132683102704202954752,5772343079927087300485688870912,4368557762186591200516529735680,46201331613233628955998174596096,369632973833491343126792170917888,6502423349011225759505494599021913088]) (by decide +kernel)
def t90 := verified Packed.check 1 3 35 (877283189952531602174688108926997769486336,[43341942588807941465088,345407381298744648542208,175402183410893773088768,22104872803263066904997888,344226825707625385043968,10926012502148509486558493696,543322435003690770770026316800,22104891538236795882844160,90507625255879361815609622528,2158777660035565779692544,1414713055832082118943455232]) (by decide +kernel)
def t91 := verified Packed.check 1 3 36 (6760547509504833193580116836352,[344224479331194202236928,260570517072905352783872,138142880467079902734070784,1382999549221072771492864,5792187513454813458129033906176,4343445264284024951838306486272,2753813994827513391492096,721547718335322793182218961920,5794963885829252102551661201408,8531733735517381137253022720,184696149091537230191651912267357184,1104612958100602803331282944,34930821376377068492948289637376]) (by decide +kernel)
def t92 := verified Packed.check 1 3 38 (1839796196375331554563850592868407897142924935168,[11224392852777930715049984,278156279639589680419805286387712,4323947719274716098973697853440,2316682355345614969036531378967552,45318053512545164315616886784,49775416062167031504564270084566715233280]) (by decide +kernel)
def t93 := verified Packed.check 1 3 47 (185771936516661051392,[546064884406330378263167255552,540802949921434965399584130048,133240916736108883967226880,184047109243047323267578254215633920]) (by decide +kernel)
def t94 := verified Packed.check 1 3 50 (5629499534213120,[22029183506485524539912192,106731831479690497664971140431371264]) (by decide +kernel)
def t95 := verified Packed.check 1 3 51 (2251799813685248,[184677114569694526400988932884945920]) (by decide +kernel)
def t96 := verified Packed.check 1 4 4 (64385393317333931694906433001003576160578646163162781646549807723915072312775123487474583335812787389467536259651412331897121882451176817105101141200,[998334376119898112,176839132272168871618688000,43175927028115840181248,269849518206628012238848,176839132272168871618688000,41829274178065515160576,41829274178065515160576,22106069824648179713323008,176159090457817609013310464,16665885189567894145478656,1409934002500170138812168192,68258704240483163048139309056,8488817881438906493369859072,724371080746833145438437131264,2226696194670358671967588466054144]) (by decide +kernel)
def t97 := verified Packed.check 1 4 7 (334629025029225404557917693109409041860128392132144662986294043915403914576485098807177109949064778237236491368455271901056,[345388930683814684928000,2763111478734333724863488,4216399039133752762368,2073627165201928209574912,17259595953493233296748544,2072444267737061539195904,128435636073925632,4216110178174344634368,128998524991835136,22095444499428708250038272,718371765318837234088032256,1066531778358114021035489280,1061091628270778432592295936,171841519655030775310464000,2763259020526810741877760,8489419983164909508375886848,8493567401276288787689782272,5792145276440659628656566487040,959094084842046045062323279130977068844307488406522039742682424320]) (by decide +kernel)
def t98 := verified Packed.check 1 4 8 (11289133776698771305339405469410049817784108871362729732805390437887209426853910433285404796212480,[20983968890357760,345407377429461526915072,345405364319136749987840,1414788595573957265774884864,345407377428056871282688,11318310111237236402932431872,11317628889083465471452265472,1321890972148174848,508643382565985590272,63575147909886253056,82021892870338779136,2763238263437653407968256,269846918996683689830400,133326066943345726445335552,2761928256378076073569280,21936064342401729791275008,43025758369208396162048,724328247699683853094148391936,269828760482430353156096,526761362834259450880,2072612918466617390672896,1066608514791344819764475904,289748669333358291874187645571072,1414777991001324285653432320,724371771538235403710155998208]) (by decide +kernel)
def t99 := verified Packed.check 1 4 9 (23120145974679083633335102401351782026821854968550870492785439616793004906196774821602234069521443328,[41848081211648019276800,84332872194635864064,176847396449543932953506816,5378548421284835893248,2761930887113537276095488,2753814283691593345018880,674623546896596081664,2763109136229503855504384,43173616049477009810432,260550048213991915792384,176159111574565156406965248,269701939679076635650048,269681227062395884546048,176848426913037964027114496,344206032587599381538816,16580903349404022588059648,4213804334646765297664,4068864987695118557184,176847248875519820159792128,171322227375721912531432448,43175922453294078764032,6051623595156482044747332608,5792493456689768147766136031232]) (by decide +kernel)
def t100 := verified Packed.check 1 4 10 (47350058956142763281070289717968449590931158975592182769224580335192074047890718389324050979351126430720,[176839132272168871618688000,17259595953493233296748544,2073627165201928209574912,17259595953493233296748544,2072444267737061539195904,16664722715364432475598848,22029331075934890784468992,43175629156687549572096,1061177793047814115981015040,1061176464846773413055838208,2763256714684235001113600,137472138698548519090795520,16664704309152847519297536,67954054933975742634565582848,176763405824564781919515648,2072612918466720604105728,16579701676994720647098368,34792128040541209485997180472320,16590179463657523019526144,369429604110319846290800916844544,583382740237179802163321090691872877568]) (by decide +kernel)
def t101 := verified Packed.check 1 4 11 (96972920742180379199631953342399384762227013582012790311371940526473367650077926621296134961645733312899072,[1414703595247079213077903360,176848411020466836447704064,543593840178648692267588535296,46176225162598298017746968923136,5396702360542095876096,259203400429217680205824,176772871314622459333850112,90502336041704256501969862656,176763574444401954686776320,22019867860195872475197440,4343488796241166012438935521280,362583708726033085342778672128,133325916779260912128242688,2073793514028585821678592,46337156761935074026684807138304,132636432822076085162226688,67905019229587986593199702016,11274778137923115643088944128,278337062330100828131737927176192]) (by decide +kernel)
def t102 := verified Packed.check 1 4 12 (198600541679985416600846240445233939993040923815962194557689734198217456947341041789210724731666926383302266880,[1414703595247079213077903360,543593840178648692267588535296,46176225162598298017746968923136,5394355421933449781248,176848555963684634064073728,8841748664956294155557944320,67909939933193323595548344320,133317784359196924316759040,11830034300564790347575296,90458748596436704265388441600,133240916443375454789841920,345257208768909244639232,48102814135686153103056322560,2874307195063135963582027659236352,45627612897297305073079042048,36176184295900320268986497387520,46178701127550049397123371256832]) (by decide +kernel)
def t103 := verified Packed.check 1 4 13 (406733909360610133198533100431839109105747811975090574454148575637949351828002476163882365035587142898718673379328,[2763258728426269255412736,46359793294772357652176784346112,4213804333795002818560,133316453883839287034655744,2072446897207393299475456,1061092790451122499813914624,542930658180807049069085082624,873131543023658824903680,21491995872314684871815168,713611622507185439889176576,105938709014002420623361864388608,87722419401799712128891895808,278158760278819847576327237423104,55342085130450677963699200,9114707524810236619447896044947399680]) (by decide +kernel)
def t104 := verified Packed.check 1 4 14 (832991046370529552790595789684406495448571518924985496482096282906520272542504072155540619624694279294119576898846720,[5772337555938858566803849758720,4346583635709403219161500370944,1065322850512442321710102528,712920826237097254992230400,8841067461248705340105571328,3078580029125700941287330433024,546098043682929267196761752576,87716969788573200487982055424,4346578799989983297060150986752,17802160657833842337338499187890176,46178743957034419601311685168128,189147937182443708414164230879599616,583387931107626159126888229957222296576]) (by decide +kernel)
def t105 := verified Packed.check 1 4 35 (877283189952531602174688108926997769486336,[5396990027343242207232,279607149530925404691022570606592,67952781225785577508147576832,8842408761228052927026838528,718437583598930175447808000,17711068078654842290798587179718656,289745841041956264639669845643264,16589165180401615270588416,288481057342163391133224753188864,387612630221424791518949950464,24651232640069463445757924232192]) (by decide +kernel)
def t106 := verified Packed.check 1 4 36 (6760547509504833193580116836352,[11140716111313101613182976,90502778908545845748722319360,67910524180453209092607983616,1393754001016324780731392,46356953528003644518092797660160,2967024260444635672209725536097280,8450054336204241077529492480,46020244111857264088726354545664,34772016870213951554097930849280,370855709816025712368398988496896,17884719188615387324365385331922944,2225272867585003114828137231307776,72917651322138018290438674772673980416]) (by decide +kernel)
def t107 := verified Packed.check 1 4 38 (1839796196375331554563850592868407897142924935168,[370697254104756964282394869780480,20524516686147263571888982758512697568790366309623808,142498593164374411302711723983657984,1139337014451285139310564306876129280,97176060977600224533940272192254142464,12112144893812432648074912558550901760]) (by decide +kernel)
def t108 := verified Packed.check 1 4 47 (185771936516661051392,[17883290566443369959046152964823040,9073167899273139809745329353529517056,1518375955559765169401153930161840128,2855209081470233141972354462531407777906519136984207901903872]) (by decide +kernel)
def t109 := verified Packed.check 1 4 50 (5629499534213120,[197029436874389754569187652554752,9541308736213074985502060187096474624]) (by decide +kernel)
def t110 := verified Packed.check 1 4 51 (2251799813685248,[13451308150493042441439366878872427699267472384]) (by decide +kernel)
def t111 := verified Packed.check 1 8 8 (167233817205922486367613047451040932425411762985361252422879746895888775522990411058236505319859377083044342026820423341312,[25558878547609600,677258856512279813120,102779687454291007488,1646783738508480512,4216723300625601798144,10541391992090268672,2337432631510016,43155173808994656461824,1317387870871228416,84332239929731979264,44519980669405542491136,5747578753824742118094027776,84332873366054639616,508927742114622610432,6725480494560493707264,10540759300021687296,4218744782756080787456,22106072129857994917687296]) (by decide +kernel)
def t112 := verified Packed.check 1 8 9 (394871283173729508261379290242500771211019399869776339590704222411083361720573643013427544889745845570805214297230100886359700817314521786686976,[65922228305737553920,674948438895230983168,345407377429461526915072,43157804543707863589888,10572285078005617664,84327735777983207424,674628050439063477248,5396701799527545315328,43173616049088751477760,43175633662176425681920,345407381298531477235712]) (by decide +kernel)
def t113 := verified Packed.check 1 8 10 (41808454301480621591903261862760233106352940746340313105719936723972193880747602764559126329964844270761085506705105835008,[65886198556192151552,345405395844556372584448,345388935187973882783744,344226785806756569163776,4197951665099758379008,4216398407811074105344,5396701799161399353344,32384576608580391674880,526761363033891544064,5394684747444690886656,84332872194635864064,674664711481826745344,260386333992488461674496,68263550719290264225083047936,133337870553710138942829568,563439566302008760220313994240]) (by decide +kernel)
def t114 := verified Packed.check 1 8 11 (20904227150740310795951630931380116553176470373170156552859968361986096940373801382279563164982422135380542753352552916992,[1318020158910894080,345386660870147682609152,2753814283690722120969216,4216438941689903587328,672029471870469282816,32529556488447016838144,506297006175839853568,345404787225460986619904,1468002434143685209762816,527085622513699396608,527090125745620524032,193111094313267781183488,1414788597879729510704756736,176848577045033848207848448,1414184153380073900252084224]) (by decide +kernel)
def t115 := verified Packed.check 1 8 12 (705570861043673206583712841838128113611506804460170608300336902367950589178369402924814272647168,[2763256710814622425295872,356032413784144853608448,171332852989171891512030208,527049593779259448320,344226789678487587268608,32548291461725945865216,7946685719939912704,5376237441216720936960,2083219507516222943013888,90236306411684338733962772480,345407093068492564342784,345259802842492463753216,269830742066094681368576,67909941113496714354862604288,345386335978405034469376,4068824455914800029696,22105922250625323432423424,6361713049436386476170427392,8532868281759047936094780416,46201336374578086557138216307712,46201337054578391230340135930880]) (by decide +kernel)
def t116 := verified Packed.check 1 8 14 (637946385215463586302234830669559220983168651524968156520384776671938993541680950386949559478223331768205040080338944,[4368557071540745915376593815552,345407376795635100428288,5794935466775620376884218447872,43009901757104045171712,2751284773276717562211328,90507784635752663084742754304,1061100907019076522310907904,524744312027161304064,345388966642596254328832,1403907084911576098150561792,90236909549022645466963132416,187068661154304313511606102282240,143056184338087285330506758109551616]) (by decide +kernel)
def t117 := verified Packed.check 1 8 18 (152859109616508275328245152859173568777201338245107157881732688992960238852448714752,[1357919500530356224,1357919500530356224,5396990028079812321280,527054097334880181248,84368268325926475776,674628048348790135808,345259802842254311172096,84044009269927876608,344226789678542465542144,345388930050826129385472,33731229459950999708672,84368268340103223296,82026396937899481088,345407376795759738365952,43175921892167808721920,2753814283058828563983360,2753795836314229475912704,345259807346028371257344]) (by decide +kernel)
def t118 := verified Packed.check 1 8 20 (34984566160405182619519498793341815811330135403630331995420097244468196490869735424,[672317702820099791872,2157615230870364217158656,2072610323831522092657664,133327247246174267645113344,138087392949698841197687808,674335313883200232448,2741987614263884299381760,2763237975206751961623552,4068788425538071961600,68262944925620247403816828928,32548003231703524975616,2763259016024422563720192,260384028078381936420864,34950936693235192648029327870976,713007030177434924718503936,23552404877642925544866626258622464]) (by decide +kernel)
def t119 := verified Packed.check 1 8 21 (15223975388861575393059196443408376123954823168,[7946686054444045312,259058208319188310697984,5375953714857815056384,527050155239245093888,4068536225610035372032,5397030561514834108416,22030495823891891976417280,2082055056796476377148416,5376277974967640924160,656181304836496563200,17279792543548437441818624,176244111824880258058826752,5394395956086955843584,84368267559442585600,2763259020528619409648640,260386337862806536202240,269849224840112099043328,672358235628643556352,344226789679161058273280,11318223925706981531502787584,22105903803881598017875968,345407381298249838110720,138153503774053928002401280,176773018888574083330487296,4368867247194394933560920262656]) (by decide +kernel)
def t120 := verified Packed.check 1 8 22 (523091743733415947480186788136311175733030870473206923264,[506297006408053300224,344076905379422633207808,90541020634913694251140268032,344060764477215290173440,133251521344138319766762496,22095133210621616178868224,260236453564149637588992,2763109140731957062151168,1414787416999315439371696128,32532150560437826495488,17260921524360310915346432,21416456743563074431102976,16590182061674260230844416,4050377711740913721344,345259802842718972946432,8494171866780732854375562240,11236091347244728716566215680,17184164910500535606456320,11008822739907756497889672192,724371771556682148129560085504,6124035966035814818109689521815708672]) (by decide +kernel)
def t121 := verified Packed.check 1 8 23 (17973295457000398852632631679372359321602550056416837747096978194432,[138162948218789685019816960,4068825017374265581568,2762078136172900426722304,138161767919902300082025472,1383147123173923065179136,1061168350620691109398984704,345388930049799061776384,176847396160679288966755328,22106069535785704181739520,22106053687618687003013120,11008824068073331129588923392,1105294159177527268767447040,48147025097043172881037541376,5455429825425859621503678564352,36217892236529451022964701023232,5797410677308574164709465409536,90507785668765826818432319488]) (by decide +kernel)
def t122 := verified Packed.check 1 8 24 (617557490256126611580842361786550540221301516919675125672950547321394059804672,[8494173065526363027300957184,68258024240498245635366993920,67953374915508052957477224448,70734508763531507671030054912,22104725518102967492816896,16514790218643761102073856,2083235937210349990718464,16504162296042193220022272,543632450244702216639187272704,8532868263600533379040164864,2306578022696285035524173079794688,2942754795608724634719694637056,300204956037473699220965181630707305314304]) (by decide +kernel)
def t123 := verified Packed.check 1 8 43 (2389333738573608779776,[269849518206628012238848,2763111478734333724863488,176847396449543932953506816,2753814283691593345018880,345388930613689227159552,1478775337187177273502720,11317628761973236844586875904,133250506484984034058318848]) (by decide +kernel)
def t124 := verified Packed.check 1 8 45 (2446670649113434654769152,[674624178987151137792,53801247111051398358016,1110743772693394434301114368,345407089127121587546112,2762078424403088807832576]) (by decide +kernel)
def t125 := verified Packed.check 1 8 46 (1223335324539125141340160,[4197916266994494087168,11317619462797172804038966272,724061606528105444545678820352,6028238850439815268387387829588652486656]) (by decide +kernel)
def t126 := verified Packed.check 1 8 47 (149333311931606368256,[90540955570613303284650229760,543322436203017365290822419456,1495284114438724681554547874747392,1185431486823462281188282160097812480]) (by decide +kernel)
def t127 := verified Packed.check 1 8 49 (11821949021847552,[721895729573308466126767801344,4521979429327271432607404935168,1513834141457153860839097313063362560]) (by decide +kernel)
def t128 := verified Packed.check 1 8 51 (2251799813685248,[32608168109806122490018102858717122206662656]) (by decide +kernel)
def t129 := verified Packed.check 1 10 10 (197435635772154954350133496411316962894269936571896820499472775837337456573485216105587556962981137597072188300943972901026841395532916215469056,[998334376119898112,22106069824648179713323008,41829274178065515160576,176159090457817609013310464,4050337177049194569728,63251451484738426880,269680857765814234785792,138076598974312495367336960,176168387616759835647816704,11318307581367094358104357888]) (by decide +kernel)
def t130 := verified Packed.check 1 10 11 (85623714409432313020217880294932957401810822648504961240514430410695053067771090461817090723767706402318696316830450024818688,[2763258728426269255412736,543593840178648692267588535296,46359793294772357652176784346112,22096479534709007975460864,21416588176615450971484160,334616031511212312242176,67600454759621096361163767808,1065927333891108807902246912,2083219796309226288065536,508603411397145009152,171332832236513527633818624,228842135447985840618212443136,543593764491621094899095454720,148341194819672509608138612593941504]) (by decide +kernel)
def t131 := verified Packed.check 1 10 12 (48486460955453268955144690456081801230498389158694175764750227267061899252567105251018892691862307476426752,[1414703595247079213077903360,176848411020466836447704064,46176225162598298017746968923136,12434644815849404171825152,22104722918964287616593920,176771835950578043945235456,1370661624835582646377527296,751617225363304522756143104,1061177814093135366916683776,138152159431550244104451072,11312868598363961214236638208,5772337555809766754700443535360,1413579669460975628359579648,17260903042148941494759424,90236295786323722808566235136,26074592961274347421380935437312,90197610160384284923503067136,46339942203906932882621336669184]) (by decide +kernel)
def t132 := verified Packed.check 1 10 14 (43839341777797776697256889318942729118425254437887463047162101371244270394654827408791678835799812240089389849149346646643130368,[5772337555938858566803849758720,16664577164089847614287872,1100382879589160185735690240,8445210368456236422717783040,8527417326495874565683559424,278159103604139523157817203642368,8488816848133007039121079296,278337023644456154281497418813440,46178700436883199252400144665600,607267953397134542618898864594704428032]) (by decide +kernel)
def t133 := verified Packed.check 1 10 20 (46501843440883246922411852228461479696583087838238654981301397870371627925888275702090052030202554981025248612489101312,[63282410963583637504,2072610323829256480631808,81981358055911069696,369429603485639552675519401054208,11274096786066238430218566656,724724097877574018354165072896]) (by decide +kernel)
def t134 := verified Packed.check 1 10 21 (344199770568248471611909974320956296971137650526527809823446224504683950697681511656718336,[176846213258712147951629312,2072594435130985032985600,11279622121484382865286249472,2761909769100251410476032,4214092564081463533568,17259743526811978444058624,67909853602395029009318559744,344060476246677070555136,260404780102221304965120,724018083849680594955729388544,90192775471388520362089136128,289567311032729514179771684114432,5613924749731078191396535945216]) (by decide +kernel)
def t135 := verified Packed.check 1 10 22 (603116799099962959971904383579819871315381963967237618353083536873676079104,[8488666783900931407073000448,2073790879422439912123392,546064203352539177156133012480,70739344614636119777271103488,90236295639038000812826574848,89116431445492377043612672,32384540577476404847616,46359400998323396189101650627584,176837933269198450885407744,94640438080508303735010304,46178705272738662787529214807040,2956882432451158525677104832467968,543278828669246641824714474496,34750042830072172990677549861888,4349015994442326389491810453504,176417047544223325118940791872812441792262710439320785660204032]) (by decide +kernel)
def t136 := verified Packed.check 1 10 24 (12110452800563859632743528395808099968170119153021881815366231634718540530519724603741648140621309804544,[197009314747858410091830372749312,35972707279063695641769256978298208023552,189146689338277132431627208851741696,17721031019409643316635434386216960,1139337014450756234264482344760008704,5772376921604630701395937609728]) (by decide +kernel)
def t137 := verified Packed.check 1 10 47 (149333311931606368256,[2225270082238654272828525692081152,333871522517439050318115310255577095586574897291264,1097789746260006015888703221530648576,369736412326557172849410286972260316314764710544174496420622173794304]) (by decide +kernel)
def t138 := verified Packed.check 1 10 51 (2251799813685248,[496356852700114782270719591225030531643392]) (by decide +kernel)
def t139 := verified Packed.check 1 11 11 (350714734221034754130812437688045393517817129568276321241147106962206937365590386531602803604543272277399071938956188528685459456,[998264275710513152,93431367322181169191072768,90546460816914731063995023360,84040067627277621248,63251451447509784576,345259514611760383404032,133240895695854268276814848,5396990590891689254912,356013962465973134960640,138076601603852169173283840,11744000992610988936146944,2083072185764483244764160,138162950772328269798716416]) (by decide +kernel)
def t140 := verified Packed.check 1 11 12 (48486460371090189599815976671199692381113506791006395155685969867374295028456711807638927324746936306454528,[93431367322181169191072768,44485353123152466551808,1105292980887878110033229824,2073775063343757127592960,176762246278265596361585664,16579575143298153950752768,67909853752023185339649638400,2763111442634593392405504,90192860495026030599790936064,11274183119710246420817656832,543278839462933797716546831360,2752633655408869218724864,1066617959524310905605076992,8494258049969044501581282304,67915303215334436115212943360,8488731864271291338892262400,4524494685825778525664604866560,46201022044417902908152495492096]) (by decide +kernel)
def t141 := verified Packed.check 1 11 14 (10702964301179039127527235036866619675226352831063120155064303801336881633471386307727136340470680916668672849699590714376192,[6017688671619817373676092416,1066542401661146713058981888,48107733661005711634380898304,34770159440715499546813970533376,2897841397318430781418748528640,89200274526848010586960896,22104891538799620292358144,183875798458059126277444840312560640,8527502492807419762941377536,278181043208950960858635856531456,36198427840166764252500027526144]) (by decide +kernel)
def t142 := verified Packed.check 1 11 21 (19107388702063534416030644107396696097150167280428016545293621758427368669684170752,[32400429841418852246528,63611739195199985664,176244093382639694486975488,1061177666226448047694428160,4050382777431400390656,1414788466446115806198642688,16580882304645209581957120,138152323182996281525023744,2761912404269829886848000,269849517572549306755072,94035959359125516071220224,17269019933801866714951680,8532858837314874791070546944,8450056863116008335652961280,279585220211578330202858320842752]) (by decide +kernel)
def t143 := verified Packed.check 1 11 22 (523091743733415947480186788136311175733030870473206923264,[3900174219096655667200,11317704299372606483715865600,50931095057656910443969527808,2763090365224999204170752,365369075145148246654224188416,1061092661287884271849060352,2083217454437963083557888,68263464388527436316676210688,8488731697998392734270897152,2762942786768719018208256,11753297898859574248615936,4346230639979547664092335458304,1414777824980627574720837632,1061092811491940742921730048,11279538283337848693466348544,48417218818688677188675321856,563085869300406800586644669440,1061771483059645043209943040,276913397436014298559247971012608,34789652085054654795177029291008,359288398768834477173316225355776]) (by decide +kernel)
def t144 := verified Packed.check 1 11 23 (73619687401713161894984731619396531032076215705489647736591949462765568,[2083088075027701537188864,1061091630612651305251911680,16665905910066471597256704,67909864211578714091783471104,90502345504847374627590127616,751606621079535488924137472,67910458065057138388692385792,4346236146260919768894697129984,48142179801457796328335622144,34789657601812017189687007398912,67909864375329596951852236800,34950855081150062304256261639168,724022987012702131166368515072,142428694118071632669259460898741248,546064193926000754441545860096,22994457825938684693689741798823936]) (by decide +kernel)
def t145 := verified Packed.check 1 11 24 (617557490256126611580842361786550540221301516919675125672950547321394059804672,[1056255777413863795560822784,17792019453032016758268023083653120,2922908993627700645947568572416,276891153200933353915196738916352,1675109635544378218141996566528,8488816700882751973953125376,90198290181194409731026862080,6456250106784696126960674298643112960,34772629795456918277209149426688,4187817826983077870835199920128,17802160662669400603828966566942720,23643497409135487586866873746085888,211558450879008019502991991670358720673792]) (by decide +kernel)
def t146 := verified Packed.check 1 11 43 (9786711050521639787692032,[4050378273694183071744,1414182951824198265513981952,1414097801901813377543452672,137482908999074077148722176,16580753429075398677770240,2226718476995902404394612673238016,9114716420303485643946793280071558144]) (by decide +kernel)
def t147 := verified Packed.check 1 11 45 (168134606572622649748936173396426752,[1104688515960387861000239104,17270202542471397084508160]) (by decide +kernel)
def t148 := verified Packed.check 1 11 46 (1223335324539125141340160,[14487436101758111966059987749888,18532327404180261543756515710621696,2225272867604946603215247153058816,236620388157050993106258463153216512]) (by decide +kernel)
def t149 := verified Packed.check 1 11 47 (149333311931606368256,[11074455375637537226764288,16590326997078029062123520,1576232974912376870972097618269184,278158716757324280219395433713664]) (by decide +kernel)
def t150 := verified Packed.check 1 11 49 (11821949021847552,[384866034435705142987931534336,278158760280000435256059346571264,10562521414989710412913498119196046605112256444694049792]) (by decide +kernel)
def t151 := verified Packed.check 1 11 51 (2251799813685248,[6395474348095087382091277639689756241920]) (by decide +kernel)
def t152 := verified Packed.check 1 12 12 (3331964226079594982568310313539912155320596879032055619002697776422549071397820545189439020291095341710468755183456256,[998264275710513152,93431367322181169191072768,90546460816914731063995023360,8532263800397993185433893888,2678090358102949949877248,16655111966768153423261696,133251542096725080919782400,17270200489393722280128512,11279536954884607128181423104,138152177585560483148084224,8489411721329970217695067136,132560877228164023095145472,2062999822932280404356096,1061706550484476169892673536,8184762580514483684240276480]) (by decide +kernel)
def t153 := verified Packed.check 1 12 13 (1471714016049631510509244457249405039702761544271482348762496521954189758088821208030160827693104853536509484919151066117377324859645952,[1105292980887878110033229824,70695220021258551799445471232,11312783741035379806688001024,90192774293139333768765521920,16579722429020007084077056,8532857637987716539006073856,46180866918303499550049812106240,70695898842994282131331497984,1508072491215145241179472951717683200]) (by decide +kernel)
def t154 := verified Packed.check 1 12 14 (832991056519898745642077578384978038830149219758013904750674444105637267849455136297359755072773835427617188795858944,[6017688671619817373676092416,6008026689047712628537834496,90540955554512933390386216960,4346230629501508798402375206912,8532253048257105998359051264,8494171866744702769252285440,278158760279832360917250650165248,68258109222594552219653128192,278158803195665655841027076935680,4346230629353934846249392949248,8488807274272833067583290368,370697254095330678622874086952960,96848936114462067261101192646405154816]) (by decide +kernel)
def t155 := verified Packed.check 1 12 22 (160284393725239781310589977128338955170263326746739362767546286856858005337685250107506688,[132647058105566441380000768,67987895430890932533705326592,8841739365450341882002422784,90545856190618199715883270144,1061697124485921933748090880,8532329934538044256954629120,6365944141902321714612681728,8798216873803842848660929536,65477580003212807942951682048,278320040655723087260418051166208,8488731697961800942738226176,34769845639315102314223450999808]) (by decide +kernel)
def t156 := verified Packed.check 1 12 23 (5058887467536809853449754016957656190568862730273318073085722011331787054053851136,[176838982103509203176928256,543278904227398035735896409088,11139558546597223649521664,4346269919590933942863389542400,543631835029614369146993132544,359469447500744702989320336723968,370858500696709029256631011004416,68219338759790326074829717504,1061091480696262809260931072,1144621872091469797308641885167837184,278000652728724509226107315179520,17883448752650216259198674269132800,9119898553669395993030809855923872768]) (by decide +kernel)
def t157 := verified Packed.check 1 12 24 (150773119800270594673794765660718162311589831783024374814334288198283296768,[67600293015971041686177464320,34769844959271270912349185264640,362230098071369757921211597824,2215128877426205703162326414283776,67909853583660053974922313728,2225270077384063834281274999067648,67867012422501412865339047936,1061100906982484962991683584,17802160966713061051776445709309952,278161241060546460481787154944000,2224002392943357384132317458486272,2225270077393508567809540131673088,6456169138079099335946792978627978240,182731615729751266627243540806089471159016926603679720694404096]) (by decide +kernel)
def t158 := verified Packed.check 1 12 37 (12963029497061399679826804814125579858451707706998784,[93865969981822249827578880,132033150467297118478414848,721542203773411173742687568896,370697220851180393516712697286656,16570109370077319242199040,278158765718820010641433063084032]) (by decide +kernel)
def t159 := verified Packed.check 1 12 38 (28357272099798934828486268246309208064,[6012851619387098848839089152,6932345914399772596213725636379024258031979520,1061771501469796475553724416,189066827346231534367772226616318976,46178700436885500029217266486272,52023837354537874861743088898508089344,276891109678423543835726189711360,72912456489977678543729763587917375488,4861213075954194285971840455561091248128]) (by decide +kernel)
def t160 := verified Packed.check 1 12 43 (3681189309112312380008347178739330711552,[365020913803664172497689920512,2235413762911118845751744099537920,46178739207514328892740580953088]) (by decide +kernel)
def t161 := verified Packed.check 1 12 46 (389979428476707405824,[4346230629483057551500437899264,142417285606685691951737380508032000,1186080365468936906033425629517471744,9119898553674222249558689475042763776,12158701859958721966739199909484061696]) (by decide +kernel)
def t162 := verified Packed.check 1 12 47 (47991483529166848,[2225270087669230460581749948699648,1139338282102036485568756517474164736,11960668235657132694478244228913152,1139338284572401006112725992144396288,287781617353315871729426486012985125926912]) (by decide +kernel)
def t163 := verified Packed.check 1 12 49 (11821949021847552,[2147854557440405801020416,1518375952774484029835485347149012992,17802160657844340515736631569831936]) (by decide +kernel)
def t164 := verified Packed.check 1 12 50 (5629499534213120,[72917639913282087479190162538421577728,2754750933027103914016836101078525647986251539106106539297792]) (by decide +kernel)
def t165 := verified Packed.check 1 12 51 (2251799813685248,[11779735373618385037158483979365803008]) (by decide +kernel)
def t166 := verified Packed.check 1 14 14 (12339677705916637674725983323644589093927582522655281360569572535777044794111934530770220056849552030265488724879076009125410124020735546703872,[1061091462245647929578633216,17710887299371518191741814577321984,17802177988994262881193440679319552,34769845034999762517865251490816,583341118036129604599857465531416210432,672498722375874393719150318522999877147279980935481703424]) (by decide +kernel)
def t167 := verified Packed.check 1 14 24 (2753664916436369881948702793575203547275571201919709170644971577945397321549955967013822266024656896,[22036410221300600091556048868861325392337874935789003624992768,23180244927967604902001923607552,37312190061005573351702859403361065661440,4666396646205420599854538728757141729280,211558075735222917664670916027028610250752,43042983234826806367682519822603804439554309596173411861504,99876159311465393643919804221324814336]) (by decide +kernel)
def t168 := verified Packed.check 1 14 46 (20524243966384600774627249094656,[1313567606456476143039506662146446753658643550848462848,1631913147331884171458540624400937557342586880]) (by decide +kernel)
def t169 := verified Packed.check 1 14 47 (149333311931606368256,[2225270082229377862461111747499008,287760053733211938818209454876066504013824,412820330267334828319602686126407576576,1519117548569439930816744091380113408]) (by decide +kernel)
def t170 := verified Packed.check 1 14 49 (11821949021847552,[369271456655086043230192167571456,1838269553640456200004426502435935005018245065553644813863936,4858185258093190632749939292736869134336]) (by decide +kernel)
def t171 := verified Packed.check 1 14 51 (2251799813685248,[97218258531089493265919215231859714048]) (by decide +kernel)
def t172 := verified Packed.check 1 47 47 (611658444491840878018560,[339952610775254703104,34769840200456034862545484401664,289570406486126434976858303909888]) (by decide +kernel)
def t173 := verified Packed.check 1 47 48 (305833834424520075640832,[298646394023535363336594847841996644579328,11815513506717129463413328313525232640]) (by decide +kernel)
def t174 := verified Packed.check 1 47 51 (2251799813685248,[462168683580191151999453663350784]) (by decide +kernel)
def t175 := verified Packed.check 1 51 51 (2251799813685248,[17802160304808468238105312435918848]) (by decide +kernel)
def t176 := verified Packed.check 3 3 3 (8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947808680,[25630025872050176,25558872977573888,2406835192595456,205631590354652160,25558878547609600,205631590354652160,25558872977573888,25486885248829440,201127813006232576,7987218014580773888,20348213352466432,25487057685055488,2333703056393216]) (by decide +kernel)
def t177 := verified Packed.check 3 3 4 (4398780318509304127520868388262708990157969452979801357853721426955917382231272297782021119780865171780766403872261604098804406047008145749729753785723473904336,[1318090647578611712,20983630795900928,345407377427940487735296,1646783738508480512,345407377427940487735296,25486684157118464,6725156233412544045056,506297005308642335744,5375913181109495537664,2762945421373488944393216,1413418814185918040787400704,259224152452043419691008]) (by decide +kernel)
def t178 := verified Packed.check 3 3 6 (2691539234327977014860965125420105413862254350510294373704288110229303700173834701180851520,[988693341664186368,84044079935310010368,1317455768214048768,10545333629053047808,7910726672434861056,7910726672434861056,84044079935310010368,20983630795900928,2405038151435264,1317385748066865152,5246826506680680849408,2336416435536896,2336801120322560,5376241945977834971136,81738166045009516544,84044008561845475328,345259807347638614894592,5396990028026561437696,81738166003603347456,84003475358282160128,674299286916290321408,43009901194031517410304,5269844402038836830208,7951189491416306688,2763256385920275735129088,22104888908133795877629952,2763092999830821632224256,22106072129858530580639744,2333703056393216]) (by decide +kernel)
def t179 := verified Packed.check 3 3 7 (92480583898716334533340409605407128107287419874203481971141758467172019624787102836422510910015327872,[840644874547804249088,4216723300625601798144,2740375225015192264704,2740375225015192264704,269849513701872166250496,345407377427940487735296,5249416707284153671680,84327734581297944576,1646150016033624064,527049592324439940096,524455518851396803584,506297004878793284608,84615965512725174272,1393606427063916868676608,674623545171092970496,11223046240460846891282432,342730293060969268520960,11828837315841033164042240,258908251960331755071488,527090124834449923072,88031895981711217200754343936,183479263240646586017792,2744221940110111712226304,11743853165893613029175296,370878032717488585193485799280640]) (by decide +kernel)
def t180 := verified Packed.check 3 3 9 (423587136709919925132635062916003101992946310368301176685793796963700733958650463529298485223779493910690128639778369294887424,[25558747853096960,20983968890357760,102779687454291007488,10541391992090268672,2407584479839232,4050418244229952184320,1646783775082811392,10581291092520473600,508927741870212127744,840360515580028001280,5560421155823097487360,175562912477338638077670400,20983934278961152,23105864338582394643456,1322523524378660864,43173616047491728286720]) (by decide +kernel)
def t181 := verified Packed.check 3 3 10 (794402166719941666403384961780935759972163695263848778230758936792869827789366118797444928529916535216546411520,[840644874547804249088,2740375225015192264704,345407377427940487735296,5249416707284153671680,259224188481470691551232,527049592095246392320,2335184836887552,11074458005176954676850688,84327734248404424704,2761930566723707608247296,1476079482449069526232064,176168514473591450821997568,2741712930715182591650816,43175921890844220597248,724333085748292881756416132096,90198300642515349323130093568,3101216646947430556478789928960,175487057448094526939870208,5794664687296063554527452743680]) (by decide +kernel)
def t182 := verified Packed.check 3 3 13 (26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485515350366277129555158858899456,[1318090647578611712,6725156233412544045056,1318019777631883264,21925272716896250110976,2763259016657618569538560,43157479650385154024448,22105924555905288538959872,2741694483970167814499328,345428166044269270804480,11231265958002049571527605248,22106071842260270988668928,5794896799888978844648639318016]) (by decide +kernel)
def t183 := verified Packed.check 3 3 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259331749002276240813825653517527478328416061046784,[21869928614013986415616,175362984079067695818752,269847207224910696949760,184846628145742774020096,176243966268539727059629056,4349011168350089824590955038720,2763258768325421527215104,198455228715090634239095780429824,11318148328355130264509234176,477815979885932570495398297128668275371977914731181674891730901594112]) (by decide +kernel)
def t184 := verified Packed.check 3 3 35 (59935455811938812376486792229741537837760705147699200,[84040137667775567872,1384309268051095014353920,46023030070951603983593747008512,2743041096922462252182528,1554332912682304621521920,45979938037600932675045048320,93876597937143770497692672,21945490916852589954871296]) (by decide +kernel)
def t185 := verified Packed.check 3 3 36 (1836395515985809207443420796998442521045499904,[2762926974629597015976960,90535591094013985235408011264,4368204151089494246315778918400,175488198804354413653668864,724284048712857247790018872320,724328163730393058751879857152,4346273546239013376623434024960,20810944679690373633683456,2922947850606062215534925072384]) (by decide +kernel)
def t186 := verified Packed.check 3 3 38 (1839796196375331554554643413826220453626688569344,[268017207392520651277032584400896,672546613044214169683395904767234052947315656393730604032,369452157904622080421772896784384,6420541996493916987916670232907768832,2966664944806456174791738732336128,18636611864865600070581820269549568]) (by decide +kernel)
def t187 := verified Packed.check 3 3 50 (5629499534213120,[22020919617974474875351040,7774476422833727706253620233584411439104]) (by decide +kernel)
def t188 := verified Packed.check 3 3 51 (2251799813685248,[1582354397672519963259681041091202499882386147702320786273034895966463381551076983075751501147195615716540861542727659961374903717304245189394192514836602641729120420667297842812350820570862995196210991331262584651013404984159034517026024419622864875968262443564187281520915514612793386937587790484306047566511618883067492383756188321096996189356359631375740594554723258963681435553537455745118775832960622267781018734744239802546357788290455306373982489396944717016974680229892480013087616025309849439438762223288683240239661309664539566707690176537383993334242151558339404559750750265815090680498674880871599735951202338917157322971817357110633215178858881000203306600981285581193212089529038448]) (by decide +kernel)
def t189 := verified Packed.check 3 4 4 (4398780318509304127520868388262708990157969452979801357853721426955917382231272297782021119780865171780766403872261604098804406047008145749729753785723473904336,[998334376119898112,43175927028050878800896,4214093196822521585664,1318020158910894080,4214093196822521585664,22021051087054543957012480,32381947137359254397952,1414694002687324976476862464,4029008129233446248448,11274097966945526929991678976,44913835277471894093590699199488,1061772682056912478676203520]) (by decide +kernel)
def t190 := verified Packed.check 3 4 6 (11024544703807393852870513153720751775179793819690165754692764099499227955912026936036767580352,[43007307754354215232512,22106090288442847735590912,65885566089760348160,5396706372003063406592,5396706372003063406592,43007307754354215232512,5394396587906575638528,17194808682463163233349632,84044009031003543552,4047783637746518597632,5394688690142242152448,82026396821465602048,269680898299195150051328,32381982535005494060032,22030345651362189129297920,5375949211294963343360,16580734730130156139065344,5396953998738053931008,22095446481011911221587968,84003475235774928896,11008822592297775058027297792,1414779023694732501936257024,176848558310059905588933632,68263475032262737448471117824,724018160738267938599258309632,11312866255375262146886646784,22104725481511338816581632,4349060205255821789215161600000]) (by decide +kernel)
def t191 := verified Packed.check 3 4 7 (92480583898716334533340409605407128107287419874203481971141758467172019624787102836422510910015327872,[41847432690668896527360,345386660870147682609152,16579554427372209186025472,751617243774091025456314368,32400718141597399655424,1478775333315492644400128,34769849946092614263308094032896,2760731523854830287203328,508602848891234163712,32381978030072296121344,506008774866505833472,132721453824417072700994560,259058167784761621227520,67953374915508052868910301184,2752486117483999229127680,67915379953496485867755159552,11224392816749347169382400,724327559417074816673167459328,94027692587115271727100928,6056374298144090423051697152,23724624533580567453920900185872384,8488731845535753138955369472,8184773040111107412331609088,6012852950186715527372618752,4690987365373128313495929699168907456512]) (by decide +kernel)
def t192 := verified Packed.check 3 4 9 (1735012911963832013343273217703948705763108087268561619705011392363318206294632298616006595476600807058186766908532200631859971584,[1414788595573957265774884864,345405395844556372584448,2753814283690722120969216,527090126653133691904,41993024427517061112832,2335609803768832,713611622214450612800600064,4214097068270625497088,2763256426453719430736896,176688016291882076220699648,138152159467578305543156736,345407088564121940011008,1552986584090768575572992,1414637334330064242933250048,11007463860793796889414745088]) (by decide +kernel)
def t193 := verified Packed.check 3 4 10 (794402166719941666403384961780935759972163695263848778230758936792869827789366118797444928529916535216546411520,[41847432690668896527360,751617243774091025456314368,1478775333315492644400128,34769849946092614263308094032896,176157762291610788679398400,752212261945795708550395904,1066466716687261540809717760,17259593611549657439154176,22030364098104978995949568,546108404552650811223718249472,8494258049644221633834007552,17803564481848998804323965514831872,11008823752172836782156561408,5747416846752005724774087680,279449003368421271743122574954496,67948624378505110178451439616,1105218585420595395902322688,369273932536456214276648165462016,72917731184435385120004143276771796992]) (by decide +kernel)
def t194 := verified Packed.check 3 4 13 (26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485515350366277129555158858899456,[22021051087054543957012480,171387012589239211465389056,1317385117058994176,22029017774017395368669184,175531022388219289282560,94641621018504056145982464,8531573027483010313667755008,67556933411704252191439077376,21407143448152135913451520,90502344453418989946099744768,8532253048256542817987345408,189868004813344139579240496181042176]) (by decide +kernel)
def t195 := verified Packed.check 3 4 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259331749002276240813825653517527478328416061046784,[1414628016374058649237075968,8527936784498643073747663872,70661897675225877283710451712,278181357521402229101462570422272,365058984343999318893152715776,17792019452957655334329398049396736,1061771501794055828374829056,96890484494361677402569266777201600512,147518333870393817784052500707433472,34792791819035560936143637990400]) (by decide +kernel)
def t196 := verified Packed.check 3 4 35 (59935455811938812376486792229741537837760705147699200,[88511654976503368574317568,5792139770311508627898835683328,543279510018221214188971246592,23539601253925870582285353372672,384827340543034228077405160448,187046725789126508512157610561536,70623287604520064535778836480,2954169220958678021966336516707328]) (by decide +kernel)
def t197 := verified Packed.check 3 4 36 (1836395515985809207443420796998442521045499904,[8831548500890656370420890624,370536017837097357456647279104000,1144520437755770797373639547421745152,289728590728304567342879592173568,543321736091109432379535541248,3135791979347960679692262668012669136896,9114694847954846381980670682987521024,1186067686177645243415085475366461440,41473762518120311552644535175142760869924070631229103326208]) (by decide +kernel)
def t198 := verified Packed.check 3 4 38 (1839796196375331554554643413826220453626688569344,[229590600620424829128311952199105784695175628007478127544320,46178739208863864047722534554624,23360951617727183700032746441728,5159639681364674233144224395806935240581499274992108486656,195802214031993408935162621534166016,2886077838452151849546933298549760]) (by decide +kernel)
def t199 := verified Packed.check 3 4 50 (5629499534213120,[777076099870175794815416291790775413760,57788803993244098685338617400320]) (by decide +kernel)
def t200 := verified Packed.check 3 4 51 (2251799813685248,[26323660562506559285355465352066632983543808]) (by decide +kernel)
def t201 := verified Packed.check 3 6 8 (3239400723096048190730287207889986895085888952760028594978318327417116019555698969890885247223583442006835666498719803523130864005310879876025184000,[1321959530228092928,22106090288442847735590912,2404542888018944,1317384373157236736,1033659098311168000,10252527242440610816,345407088563269103790080,1414789796629300103959558144,1321889035235364864,22107397989587386838822912,2333703056393216]) (by decide +kernel)
def t202 := verified Packed.check 3 6 9 (83737951566449344773622974079364124885265606542235692071261079384218801710847010261644553265842881616467907588922459328000,[81733732699655378944,43194373209989537866752,345555275641150453590016,2763259052686619565894656,1317385337880711168,43173332322220204106752,2336416435536896,82026395832264169472,674335315911347543040,84039504345101768704,672029473324684811264,2763111153841330973584384,5394684184540639928320,22939843641665572054016,2763108847997526939282432,672317702696703368192,335812764033244468357120]) (by decide +kernel)
def t203 := verified Packed.check 3 6 10 (2495585428655045242632187079817528991987840268425561333204531253596072209160727651332209323106384473448287192175616,[164533758965320704,22104911971139890707443712,5396706372003063406592,132647078899320515084694528,84039504767501735936,172706652933113989048320,10257031373050090496,22095132886362452218884096,22106051053011423932198912,345404746691594387728384,2869461830059967913984,68262870698191908676352098304,343913190523653961295872,184846916376590063511552,724366328718021834066474583040,138076619726337380308759552,546098657738145993263269561344,5775128445015479406144343001088]) (by decide +kernel)
def t204 := verified Packed.check 3 6 11 (1247792714327522621316093539908764495993920134212780666602265626798036104580363825666104661553192236724143596087296,[164533758965320704,5396706372003063406592,132647078899320515084694528,1033659098311168000,993126173266415616,7915160180410553344,4047788140682187644928,5228375258025591578624,2864886172689024163840,21501440609784314807201792,127197613250069038030140416,2082055020766867911355392,43154881072927882617856,546113232180867051625173238784,8836384204205144099056008192,11318299465087370841363069952,11313473208600023585755511808]) (by decide +kernel)
def t205 := verified Packed.check 3 6 12 (42055300536374640857202580084689147091597724226723349589129501722332870315216167209095168,[43175927028050878800896,43007307754354215232512,17194808682463163233349632,10257031823535117312,22104741374715173295632384,4216402912469696126976,84044009000754223104,43007271092308275110912,32381982535379223323648,183645247909769818155008,505972746294871989248,2072444303133521243810816,2752465076667814836710400,22104888908134934211735552,506008775737293675520,1104622402545338298473134080,21944183179607312409047040,2083235941152210124024832,724371091517137611071213814784,1066531628473814283315066880,259221882638815074461696,87717575561201274829375815680,34790005771414755800761062411264]) (by decide +kernel)
def t206 := verified Packed.check 3 6 14 (38079611643295978433718674923973525878720707220849019366524219567811160418101923390689229173376227927372546048,[44840804254674327552,1415478063097435862024075264,176168406062942764028408832,344079211221637479278592,2743020343701188669090816,1061177793047814350996256768,8493578047353462751392447488,1061771651385621968441063424,34770160046338247825073642687488,22030493229818030490398720,176168406391705694079300608,34772630410711213337619788221440,16590327037047354371878912,2922909078630337307978088073216,542974785172549576160890078208]) (by decide +kernel)
def t207 := verified Packed.check 3 6 16 (2679574205712058870414994794695045295716331530298865210166632655912533266916614158779351980473114910907795079224508520792064,[20346392353441792,993126519850143744,2753814283056614055357440,10545261509639934976,345407088563269103790080,1414789796629300203414894592,43157475145181725467648,5794969262389049189837537560576,2333703056393216]) (by decide +kernel)
def t208 := verified Packed.check 3 6 17 (60079207897153663467701565295551193991958864754140826370323561116198356416856064,[1317385424149155840,84327735127194998784,7946684498894132224,5228375258025591578624,22096606320046348214218752,22105903515087988394569728,176234669109527353089864704,10540757650989126656,2763237979709184230304768,1414788595573323337225484288,22105924267675073784066048,724371771411089779199128388608,24265415140565578687488,5376237439697560805376,4050377710137229975552,721895891166822580985470665728,132562221534075672593445888,94564755705763952067621888,8837506817673209327435922432,34950584971379224257411350023168]) (by decide +kernel)
def t209 := verified Packed.check 3 6 18 (10516585479767820456556206460410360763864907926669691573933331195485830402822557058889076703232,[1317385748066865152,84039504664707733504,1281356956433387520,1415478081544179388595058688,10257032078716572672,22106071841626843608264704,84039505330293446656,5396701796964758462464,84327735137110333440,524748255137130093568,260404780103680134227968,345407381296492441511936,11318308930608951736356846592,1415478079526566829520599040,5376237440455236657152]) (by decide +kernel)
def t210 := verified Packed.check 3 6 20 (35029031001142231962055374209402435620192147614919643868930336608992933680031727616,[506297005512653282304,32400717509408915989504,2763090365225285943569408,1470490150521547193854976,1061177666226448569465845760,7910655017633190912,33710112078165282137088,43007595350616278311936,1066615616463553800375908352,1414777824656368065955510272,22104743640024062423478272,506008774202966940672,1409348281522873523495778304,721547645117889720453073748992,1376092362179582320792582144,4346236145244331232487487326208]) (by decide +kernel)
def t211 := verified Packed.check 3 6 21 (15223975388861575393059196446867351756892798976,[10540758637690754048,133327247498374797363000320,2762057383586174740737024,17269185665705401480392704,6018376956538567212240223232,2763238015739804546771968,1066617830401605712894507008,176847227834139498389713920,4047783637129318375424,1414628053235389876097005568,33710148108004786971648,1414108592958303461956401152,90502949946752393973339275264,2083235652920507079076864,354683499495088492390400,260383739285514084165632,1478609311985385990007808,1061102256229407662682421248,22106053687618312770433024,565909996919213824262978683904,384783904218754895401844753408,1414779153110171328606910464,757123378148634310623639552,4524189959630575675376298641408,2967006930579342258766590478668800]) (by decide +kernel)
def t212 := verified Packed.check 3 6 22 (523091744281479192147704280103062957939215744459643813888,[3033212712296343674880,335960013726938167257088,68258638148140457688132763648,2071284428070386603666432,2072610287801289413766144,543593829403119416895998018560,345257172738542331242496,2073793473495104192785408,1483875573347938695548854634304512,174216655843738300459008,176773016834932103997043712,11318222747096380425330768896,8793467208733816166196198400,11317628891352645655004724224,16665885189003929170489344,543627604969549108028560655360,370714629382985402221257211006976,68219424926873766180089249792,721857195226270902302670865408,5775128369476314625905360128000,46181525178246258456617204861952]) (by decide +kernel)
def t213 := verified Packed.check 3 6 23 (17973295475832853434833095908458587473584664963380603718044823322624,[345259514613056037464064,2149203511067791126965248,11318913372477944117159017472,721851689834953636509729702912,7946684281444635648,32402735120737314546688,4066194352515530629120,1414777843139141074005538816,1066615305174746411784222720,70739420190946589353725411328,4213804334498706366464,90198299312043932967939096576,133307008862080324433097728,546069710812449824332445664256,68301630551847915281303224320,2752614956463256524303360,370875522987319026914636522868736]) (by decide +kernel)
def t214 := verified Packed.check 3 6 24 (617557492844439469706582011960509767073953140636667371715903602097083383808000,[176156581736019190392828928,279584867128334526687979745857536,724327570040093560147650036736,70734508761225663899241562112,46320135756970688413250475805696,369271147256240967395715958460416,8841738037325302032317299712,765582933762396412582699665925890048,5613881315912961978838421620736,2967004135542845003899328646894592,8488742452413596258635103232,34772321604375553208429023611904,1140068627110539929221144805301575680]) (by decide +kernel)
def t215 := verified Packed.check 3 6 43 (2392792503087429320704,[47434244129092016128,367980903560978135487254342160384,713441633450198353516181504,521038835620375096419899425792,370877988591678010745276511309824,90541625097787470786061156352,70738741182185936102936821760,279585220221020793354768692039680]) (by decide +kernel)
def t216 := verified Packed.check 3 6 45 (2450212423975586888679424,[81733662452546017280,176156602776836248693650432,132637760987086606243476480,1409942287722865687266342912,22030366403948255034486784]) (by decide +kernel)
def t217 := verified Packed.check 3 6 46 (1225106211970201258295296,[1484984376017337834904105442628608,278334591276264661962338971176960,5792454770749909800285333637120,1565280474069721459515059505606189056]) (by decide +kernel)
def t218 := verified Packed.check 3 6 47 (149549484713720152064,[11972238332146023955759036651034624,9114058648552314490025875101208044544,4346578885013620805729854179328,9155607003780751964967934836842980352]) (by decide +kernel)
def t219 := verified Packed.check 3 6 49 (11821949021847552,[1061091483290337359770433536,22095259707727463087878144,4667061993044328968894461125726913458176]) (by decide +kernel)
def t220 := verified Packed.check 3 6 51 (2251799813685248,[604899606851017506295469273074851933184]) (by decide +kernel)
def t221 := verified Packed.check 3 7 7 (92480583898716334533340409605407128107287419874203481971141758467172019624787103279151124490802488960,[7911289263540409344,2763256710814622425295872,16580900751459522582687744,16580900751459522582687744,5375949843132803194880,41847432690668896527360,22095296890079144446013440,653578223909872868352,1317385978585812992,344078882458085530544128,2762078100143520030403584,21756621917928979178496,174055535063917126494208,67915369310017888790093250560,2676907208437919053261824,32381942001264640402432,5375949210355858677760,345238762586412877359104,133316474599834599010874368,133327247210144104323232768,4346192634394521293439020058624,3078584951159741101987331065856,171332834505764470386603008,36218235486607162809277857418240,17892163850460542821659363209402368]) (by decide +kernel)
def t222 := verified Packed.check 3 7 9 (387891689540382639538925676815433684922549391036755021970709477849468188957141912302591787686659410170512896,[345407377428056871282688,356032413784144853608448,11318310111237236402932431872,345388935187973882783744,171332852989171891512030208,2073774774551160260930560,345404782721566701004800,43028059708042372981760,11318308928307613354693770240,269830778095005785401344,8837591947127295903330745344,84039505136868923392,176839129677462053000852480,345241320069433276770304,8532942622425895660038405120,138162929772044312871187456,22096624802818510776446976,16655259576187781783760896,268500594908255245838336,176847378002728317587829760,724371771538235404114201691136]) (by decide +kernel)
def t223 := verified Packed.check 3 7 10 (2822283444174692826334851367352512454446027217840682433201347609471802356713473610813938125329408,[16580900751459522582687744,2158775066032076175191040,2158775066032076175191040,751617243774091025456314368,67953376093758434601660858368,269828467746893319907328,194143787159652731463680,22021048204117128416079872,22021069208905955291443200,11754623722560411178905600,138076620014567190615307264,543588993699876986648725046272,260383698752579761612800,48103493141888199884287262720,94641618676632347774825472,1056255758971060662358259712,259203111634844727126016,269681186527914014812160,279587343764028339964720394031104,4368557080835310221555739412480,46198512398385966464519478725632,2148002126326417778027520,37333504520898302333889039771931520300032]) (by decide +kernel)
def t224 := verified Packed.check 3 7 11 (25856228956900123712963401779319447841354641521469054525120704459081336504426395613936832376897981796541737321532689184768,[16579554427372209186025472,67953376093758434601660858368,33730576435548007703552,5378543283830042664960,94556599934536535803704320,174052977019763494496256,8488731697961801395286850560,2761909809632573800852480,32381978029743462687744,260383703256256530622464,8494171864186095753378151424,2763256421949619322235904,5792188117915376889479566477312,704521198807264652913496048640,106071210038291002688217063361633280]) (by decide +kernel)
def t225 := verified Packed.check 3 7 12 (705570861043673206583712841838128113611506804460170608300336902367950589178368403829384438173696,[5375949843132803194880,32400718141597399655424,1724187274340302406552664064,93886021592630506680235008,32403023352091124966400,11743850824022030654910464,138086043742745888763687936,11313473058679695247510879232,2158627491445979460152320,132711990685238785492399104,2761909809632998901951488,6056374277062740993085815808,132636432785484989884019712,1409952891970604996400003072,5792144605883029775907571124224,2083235941150793254579200,46339942203888490642065968876544,565561760149317492065724023808,46334686407004283434537952758784,279585177369104894688051197923328,9120559019754156392151648214046499840]) (by decide +kernel)
def t226 := verified Packed.check 3 7 13 (352785430521836603291856420919064056805753402230085304150168451183975294589184201351742265663488,[4214093196822521585664,34769849946092614263308094032896,2073790874918628539509760,84327734865990522880,32402730616598333236224,345386624207028420093952,16579554426738918338605056,8450735539578000560335371264,721542798791844719930178028544,4047779133325344514048,45356134821131134446462844928,718436552558341615338403840,45980619236655739162407747584,1061017232263136657781307392,138162782198092413711430656,543323030185546436050318017536,67910533604433586998094086144,4368557761022392682193806706688,8488138007951094968426183680,2225272558724526220308884000625664]) (by decide +kernel)
def t227 := verified Packed.check 3 7 14 (176392715260918301645928210459532028402876701115042652075084225591987647294592100675871132827648,[48102897957722818643707838464,67909854764287704163578560512,22094118639697656273711104,4346584250929101627650166769664,1409952744432681339369568256,70733913743048822498595454976,94630827367377754945238016,2225428538563666660602049303958528,132636432821513230201402368,67909938586256745968409001984,2072444303132864902343680,5772028069600871577144616044544,543627076191324392307435783168,132722763872008651796395008,774750032007224974680878102225565543424,23713237380058067882249763981121536,2225114102473875292501273700488192,278000303953770530283849696432128,189240654288484968552676874265058304]) (by decide +kernel)
def t228 := verified Packed.check 3 7 17 (5129100599207673001938879660942745202880103937160463450701952315103157041164830377691185152,[1104623564982948077264451584,260383991486242242963456,1413493504687880490508630016,16580900755329826933452800,2072463042610894006660096,11318222579094099742929468416,345404742188812599306240,345257213272106051053568,1061091462249519632897554432,16665903311488818955169792,1409877186861689924559583232,8494257032807987986088082432,4346231244589778659171109980160,721503510046725488561049584640,3256843395963391263134182295552,87716894214531982010627407872,142508536337532187032885582063754240]) (by decide +kernel)
def t229 := verified Packed.check 3 7 19 (25360018204429190552181733953265726562663579970399442194232277248694154342986746148704253635985408,[11150179295526998649090048,674623545492628315136,16590182057169182195200000,11827546043756379932471296,2869786088782452236288,508314617499289132032,257874946061767839590400,33710152611314386609152,11279547562050117502294309888,2763258732296021602216960,11274701267746487389815585792,45970352811926485226629382144,2967023946739029253544899502953472]) (by decide +kernel)
def t230 := verified Packed.check 3 7 20 (30447950777723150786118394176582292205240057856,[345238757520715847575552,22030345651361042658242560,22019722628113947123789824,89573889273782425948232105984,259057879553321408145408,21339699553241026182262784,176244093089904779821331456,11307946709591346291221216256,540846479364950439776977175552,176848555959179746651157504,176686667621418568233530368,543278914870881136648016380928,278178567394837914817415739363328,1104689698537533021900257280,138153487633151917003125760,132722782030522850590340096,16579574855066668170752000,21415404990919305317068800,28339899299535439398259671040,259223900250420951394304,289589903447743595353163361701888,24806908445157318705221863492608,46359439682768744005572410493952,34792128031262461187449225759744,4346230629374686870795132618752,37524919112498132933439389715395161125888]) (by decide +kernel)
def t231 := verified Packed.check 3 7 21 (320940718987055067643927199109202904170682004598074083556903181047191999191001545083715584,[2083238246992682891095040,67605205476479791568146939904,1066617664376405080480430080,10964687355148874162476432384,8842343846811397775946693632,357842524094348045345143758278656,67953374913494943908339138560,132647224459530589453693952,543278913690289515757497762816,4346584326341953948778270574592,186887613094116384440081573761024,8179256280735604779972049920,8798303057280385074703907840]) (by decide +kernel)
def t232 := verified Packed.check 3 7 22 (31178701596327171649591956343031388640762260357120,[10964696928720818987615665152,32381982533361175897088,16579554138508789701160960,16656442725851663944396800,90502947585821352300844695552,542969343659460763207286670336,1066607352358236757811017728,90236296964604996592212131840,34948108400506981424033856244736,2964488646209128046692184133489664,67949220558826828237982679040,506008773671246633984,68224863909840309180165013504,34789652680955933479344173763584,565561760001707510636028642304,5775123610345182586171106019328,5794969326143014321027233630208,17802160653008764351377718954186752,36195951355791308885267686902784,4346230638798667249488577447936,5633688281004380895786109519872,365369149372540554843043939328,43042983421718871224628682966353879865589290664167337935872]) (by decide +kernel)
def t233 := verified Packed.check 3 7 23 (63853980869278041404589286528290599047810411436965888,[259055538245607724427264,8494247277033913740828883968,22019741372095380786786304,8488731698250030872901204992,2763090396750018505616384,138160586999517574935360512,8532942640584408712931720192,48450983738752963885233356800,8532782080123990487881235456,132645880153056460586103808,8836977891910569534782716928,370875517461116936057375637393408,16579720411406756268224512,176686667337691954364298240,724371091517173640502310880256,4346230714358872847000794056704,8488731697997828986325974016,3078541957407119986859288053760,543279442576924881363863094272,8532253045950700648775302144,142417443719070144244458864314964992]) (by decide +kernel)
def t234 := verified Packed.check 3 7 24 (130772952819458167446658596289277436393265675024130375680,[278158721517485835852902451662848,1134234562371419985811392322801262592,11317619444025606484379319296,67909853733539849425787043840,4346540123808524623565613451264,72917649895991803977560789545582094336,543279519481396420842863215616,8494173192603870423843617792,724327560595360594231947183104,17802160663198303051332793998006272,11962252798908450998898103122155520,8488733026127373641165323264,724327559417363046833849385984,2472025626569765759872695259441666566074988537881600,1576232974837981120033545042023424,2225270082304917283383630808241152,95686611021367143104402752753654784,106071207291611409090727298357812224,189888443517778241866643910789716992]) (by decide +kernel)
def t235 := verified Packed.check 3 7 35 (196765270108115304448,[2072610319327272247503872,2083217201672425116281856,1414183984801333443843602432,16579554427301320515923968,22030493225313792288632832,345241072371132420597760,1066608514503114016431290368,90192784936874072619195842560,16590327001018997368958976,4348977384540271374740520716288,506297005181705919488,8493567419687003334856686592,171322059049180982194222080,278138953842635996756381994602496,67909929160006552939423350784,1409187868636971359947208704,17802341397164580855692056966748160]) (by decide +kernel)
def t236 := verified Packed.check 3 7 36 (402975217789467445166080,[2753793242240049960987648,132637760987087073103066112,4366081191332759082594101905408,2752465040636749320039424,176157909865563330339419136,46181176327589399879939374730240,46356920290823846828508401650688,4349049845545867220117701543936,756442176495248722946439168,46178705273787821356209925016576,34769850485622952771194687867904,226409786124914692876779144192,34948069799883350447129466260480,17802182945599570920384028080101376,1097799907233077841465640411022254080]) (by decide +kernel)
def t237 := verified Packed.check 3 7 37 (825293246025949271128276992,[31053816961015355548672,70700658838276454307968598016,724061681936057287476912342016,46337156845736038279537352526848,36037495710767701073025345539072,70739344485508910950221103104,138087224622595615856014336,278158760364837267392474064637952,278158760278799094988048283226112,370855715257372240052049360736256,278158765729424587144477772107776,721547039492835036198499009536,143066324846470953074422318653004800]) (by decide +kernel)
def t238 := verified Packed.check 3 7 38 (1690199870531655734842747781120,[4346230553648528693065845590016,4343754749275359018815778211840,3078270534689597315287708878848,34769845036012031540221229157376,198458014231128733099645589278720,5355852987391515333981407253993302341915719358366732042240,142496991308715149358366019697007616,17802160657758136863066819585398784,4642804068740584282900403919203874140160,2954169177351001324443153093121024,368025085891905012569330215307290514308499826891081410335988989882368]) (by decide +kernel)
def t239 := verified Packed.check 3 7 43 (768611404373557248,[68219404727364746563579559936,5792150119248204368910499203072,721890363800569234888676361216,937337034317350353388061840135168,186907414627282445804545581797376,2216396528038239564481639415305216,2306399759406185516259274333901824,370877993945510806643862320205824,774750031987378728965807263136053488640]) (by decide +kernel)
def t240 := verified Packed.check 3 7 45 (779958892137786900480,[713004521420241003550357504,5794929356031085698797171394560,100960198488527437578181444625259520,6012937802903611981075332096,88065755515161887978646683648,289570439742193392192524418830336]) (by decide +kernel)
def t241 := verified Packed.check 3 7 46 (389979428476707405824,[211537187125136823770973216070670430009344,4664071866255642359949124881432506822656,6198000254634169356732001193013925670912,17802160348348832483904468601034752,96891945167088068488673854487162808320]) (by decide +kernel)
def t242 := verified Packed.check 3 7 47 (47991483529166848,[12528734160270352778296590815221760,37524912703254222827157423950179951735808,4666734795801385121937342828296587472896,806382087591485633038277197102604288,75955143875191540486831636258419402752]) (by decide +kernel)
def t243 := verified Packed.check 3 7 49 (11821949021847552,[23360989634105540878515154471936,17812480164686954056962612898322432,18542630237614931698524463273629696]) (by decide +kernel)
def t244 := verified Packed.check 3 7 50 (5629499534213120,[1370576474376707173428246528,23736216957133980772970641590867968]) (by decide +kernel)
def t245 := verified Packed.check 3 7 51 (2251799813685248,[3272930406470165165184753894145932577242112]) (by decide +kernel)
def t246 := verified Packed.check 3 9 10 (13327856964793351436699446872313774222667166145221309950916251169324473713166511144158407956797024885261753433580844032,[43175927028115840181248,345388930683814684928000,345405364319136749987840,11317628889083465471452265472,5378543283406820614144,17269187971548412539580416,2334975121687552,90193303345758805510727942144,33712417922057782699008,2763111406041730550606848,133241045611116460801799168,43175921891045563966464,1393754289246851977718784,1061168350908920997199493120,138010485879019000187335680,90198138920198286159536734208,370700044977453165247451355959296]) (by decide +kernel)
def t247 := verified Packed.check 3 9 13 (37861677761813778514937448634967607024789532429456674727649455736002694585386884461204340886152383849653890696515226912450244183587911132160000,[65886198556192151552,344226785806756569163776,43007307121361566049280,176837801840652187534898176,2763238227409193426496512,1468147414023195453303808,11318309961032547861219261440]) (by decide +kernel)
def t248 := verified Packed.check 3 9 14 (222081652731370815733617868659990862097616279052668140864041623054866041771242570895129486445991493534873505675658450827587005661184,[4368557071540745915376593815552,1105217254989713632488601600,188336655088413813026747831046144,90540954390066156541624467456,8532943823481872717152533504,2226698974520737875740491357639680,34770198721191865184742913625088,133316472330583245367292928,23642249295382127046624566857193472]) (by decide +kernel)
def t249 := verified Packed.check 3 9 20 (2809213233490042529424612406676681474338850037859158217738554004287087706112,[4068824454259106914304,32550309073896694883328,22104743964283854153330688,268502864721093151696896,43157150886678687130624,90546460650933933240925306880,176157783332428108637680640,89849978890738884180297400320,2967004140302843096881553164227584,16580755734918031310073856,24265415141406771520512,1409348281811104354763028480,11225721018350684288856064,90541020634625463324008005632,6056383724137578118893288448,4346540191252379001968319809536,2158645938189839092427776,279605027940507988095737153998848]) (by decide +kernel)
def t250 := verified Packed.check 3 9 24 (3396086694639986618509112309064638949377362940587978477063380578445701985151839304206537602149384192,[1408658947701628835908827136,67644580697305138234687242240,11279621957732938296123735040,2226557540474534145072403810636800,2920477315065758441945787549696,95779174351365415621627271047044096,6049131992371552808912700377068125319168]) (by decide +kernel)
def t251 := verified Packed.check 3 9 36 (623766061521067158402691716254063480267463422189815979835392,[173889226136371504097280,367844435634278682725008294912,367496783111925962386269291520,1023095304122423276727187456,176254736825206935261295616]) (by decide +kernel)
def t252 := verified Packed.check 3 9 38 (38072266669745162667244985004640028491159781558997483520,[369610695748487448710245682008064,278339503831038097181975050735616,1061782108671897552341186560,299840419802907072474580078621547574622208]) (by decide +kernel)
def t253 := verified Packed.check 3 9 51 (2251799813685248,[360246913876006542384289519816716487706199337965575077255822639168613417974156309047223816470138593712319214350332928]) (by decide +kernel)
def t254 := verified Packed.check 3 10 10 (794402166719941666403384961780935759972163695263848778230758936792869827789366362190074219155244843682981426176,[7911289263540409344,16580900751459522582687744,41847432690668896527360,22095296890079144446013440,138087224582062316058588160,8836307315833972879346646016,2752485829252632097598464,67910534932630685637009227776,17259577181856543148093440,259221558378897716815872,2072444591362606321642496,4348711431466541263921811048448,505968242160856734720,2158648244032937175034880,2073772433240097274473472,8488733044285887904752876544,17185347483702126539976704,721276230666778769711013315584,8798216726220882338963799040]) (by decide +kernel)
def t255 := verified Packed.check 3 10 12 (52953556903731453364149046844046229179094305835968623667447202732198577161065258217342632707886793768375766436946778570289152,[16579554427372209186025472,67953376093758434601660858368,90545781813021834742005252096,257874946060998654568448,8488741142694766322627132416,16589164856142133650796544,46200983368381685322663758679040,259055537681873754925056,718756829256395477292019631104,16664390678474964505473024,11312793037906160331634260992,22030345615331092910321664,2225428577239995724753328342586368]) (by decide +kernel)
def t256 := verified Packed.check 3 10 13 (24243230185545094799907988335599846190556753395503197577842985131618341912517284002382636082618556020596736,[4214093196822521585664,34769849946092614263308094032896,2073627448294114407230464,16051829648019066778038272,260402186028550877882368,8798906173325673277930093568,43007266588080911426560,543278839460591363602961679360,1409876006229535725955594240,751607780593746824630646784,1413493488546979643395160064,22105924231645679865311232,4527318056498547356223665096704,542969354139481211580242215936,724371165894409715158849963008,8532338030065181453649460224,17803606571865693469945305066657792]) (by decide +kernel)
def t257 := verified Packed.check 3 10 14 (12121615092772547399953994167799923095278376697751598788921492565809170956258642001191318041309278010294272,[48102897957722818643707838464,67910458046565357416480784384,543627614393529486598424511488,5789673635869156907723544086528,4346230630682095352579047311360,8836987339201579318284139520,17894857612886792722419273864075264,543278828816820031951144502272,2225270082219767112739150472696832,132636580359436645958693888,132636435415585953588196352,2225270082238804153185792068441088,34769845034831439918596304686080,9114706414958372938435954132261037056,17892322306773746955857331099817984,2967204730186281543680109995906048]) (by decide +kernel)
def t258 := verified Packed.check 3 10 20 (156527728247304473936123036527793681365732705803868201316214271141175565230584183652352,[7617918726648632320,545760139469272139902565237760,21416587888382022473756672,8527417471763420269771766784,138087226887905181575427072,724371760783459347927799972864,586374231948178248873867997240510934016,11318307581366531892710489088,442812257319718153452795904,1104612794349718500153505792,2316540925446824949730125989041152,67909854911821123250537119744,5772342400957737645192191690752,46178705283066817352190162652160,279451209046514092245810405462016]) (by decide +kernel)
def t259 := verified Packed.check 3 10 22 (39177333860724495562002831922510120138022705639413340277942282842674804588745305620480,[2081889036097991690169344,1022407145740679854699853824,176243945768153147950248960,1061771630597004936608757760,45626934204688781650506563584,4343759595751540520048309323776,543631845633934166756116415488,11312868745933408162683042816,1138689423258011073351359245830873088,546108395110223688358870139904,17893411694010808400949847228700672,2939930755203781155638792439808,37189590020152099319148066666148349353081848241152]) (by decide +kernel)
def t260 := verified Packed.check 3 10 23 (63853980869278041404589286528290599047810411436965888,[1403049137912725906664448,724018678868109637279519097856,7910653976640492544,3078927596479435708368046540800,48451589236986282942141579264,874291634258675783183360,543631921339624045913347998720,543278829702259243178842407936,16590345443258707467055104,132721435418204586321654784,4527241346379993694905079711744,143066322370599304629674802995551232,3576347963314093268522777600,8488722255822908583058619392,17269021950850439121481728,13222613717517300509112722803712,543588322976510164117624996864,278141743969047801141277339176960,46176224482429661666692847127552,67909853585965897014234333184,75576755083163963379147762213212678144]) (by decide +kernel)
def t261 := verified Packed.check 3 10 24 (130772952819458167446658596289277436393265675024130375680,[2920123714870394500730776995840,34750081516860541030089010203648,36196300130724247009539459664896,4346230639979258869696380815360,721542194473914790671585133568,583341199168243304103217662673208503296,545793394374044507791554528256,2965578386373450257513753091265536,115902302740154900608667685507072,931191987292530962754486788671862569766924584133636096,2317808576047200757588438725710848,543279508690019612424955511808,67909853731558265437088137216,17802158181878224313002770216015872,6123944692363031797036714366996603904,396671678797112732024014280461943833655296,17792019453033067929944896085972992,34320523624080119789578174836862161621783586237935115273768067072,148351180048790875530901950233336832]) (by decide +kernel)
def t262 := verified Packed.check 3 10 35 (196765270108115304448,[17249984906463244522106880,67909854930560601479441301504,8532263652828542662618397696,8488733028433216689637702656,1061696091175519035648391168,16579720159205430991532032,4349059516970870881052120860672,278158798964425574857785081876480,132722616005321509053674496,4349015994608635317090062977024,133317782048850560859255808,3078580709146478415466227320832,4346231233816844091348902496256,8488731863982496863497501696,11312782412581573895014857728,89115269336083225732199424,4690993206726896369936566955858000375808]) (by decide +kernel)
def t263 := verified Packed.check 3 10 36 (402975217789467445166080,[2677057052202879171963904,34772631079959052302565805935616,23643497451967478375771369412515840,10964611797280643459893443584,565600510581226904612215211008,17812301862635520566508235338569728,543279434460321459397165335552,565561749542403621055330534400,11274701249551944367041690624,2215128877427367563749793947735040,2965578032762663836875804904543232,279607498901042216092556590075904,17802163133715101467630891374237696,34770154519841261264977561406464,5380366929735019861645025757026747041741447611192672567296]) (by decide +kernel)
def t264 := verified Packed.check 3 10 37 (825293246025949271128276992,[132636433073713740021511168,17813747815815937164419162000349184,367762153099640343034460128256,2225270082229211845704880787313664,36218234889062070259257254628352,4521709311124002091540103055360,17270200488829360289099776,543278829849837698999903077376,2225289889271021003409950413706240,2225448340759331682703106131383296,4346231299929974850704318154752,11950863755458288948395716843165696,184707558373237028383323618147589120]) (by decide +kernel)
def t265 := verified Packed.check 3 10 38 (1690199870531655734842747781120,[10508540828810269684023546925400535339255645035742409728,3259634210829050118219795548160,67909854911825625929514762240,278158456233973872623758416564224,2712047956239383074445367796847616,2967023990864967226380377986978816,72912446326489351713580364554275153920,583341109165322091745438144706896751616,1852417551818976990807919445824606976587304945918647643196416,5383437905665599610355073491629091015731318463621911068672,1145362177566131398301168056333000704]) (by decide +kernel)
def t266 := verified Packed.check 3 10 43 (768611404373557248,[2761912367677419342015488,16589146449930979785060352,8494171866780169485746715648,4346231233964418044296889911296,189149402903450201511290606105680896,278158760279832076627366181359616,18543895063463021082813297448736768,34769845639294349726924135222272,142428691642202140183220626561981440]) (by decide +kernel)
def t267 := verified Packed.check 3 10 45 (779958892137786900480,[11318225090157137393271979008,68257948682922187152140812288,34769883720605565799515531791360,22030347921174445150973952,176762246242235088351802368,27976071656464124009470274044537619903488]) (by decide +kernel)
def t268 := verified Packed.check 3 10 46 (389979428476707405824,[68258024219705125185940111360,413531674778803028593213276274197294080,141768268001078959444443861835865088,22036438188794677012714533716029629945467113261568150259945472,23828774678226189414008837158230016]) (by decide +kernel)
def t269 := verified Packed.check 3 10 47 (47991483529166848,[6082404891387817146320329190971302912,344343920503539801765313159371277628534261531003527298598912,344340801624309739887797028302003219344970374886765118932992,583299660793375629963550474102010571776,189808402957123966802710248384912384]) (by decide +kernel)
def t270 := verified Packed.check 3 10 49 (11821949021847552,[3305600135625138775286431274353541804032,1410419898979743154023274829076255853077129662657784289921390592,17894877768099256411909866511423488]) (by decide +kernel)
def t271 := verified Packed.check 3 10 50 (5629499534213120,[67953375060740132440820957184,1192002851671664502191435842687623168]) (by decide +kernel)
def t272 := verified Packed.check 3 10 51 (2251799813685248,[52075873164148081696911315779398690816]) (by decide +kernel)
def t273 := verified Packed.check 3 13 13 (26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485517207389672853636680929157120,[998334376119898112,32381947137359254397952,176839132272168871618688000,2752467347042488705625088,41829274178065515160576,84039503556690057216,1061102108038463286819174400,133327076578322957892334592,22106069824648179713323008,5794311670476391937805200148480,176159090457817609013310464,720923300012131323724770067456]) (by decide +kernel)
def t274 := verified Packed.check 3 13 14 (13237098022184997660394845716125096937279572199009411771431056155115647936207826985290577663242758603694836426818340464574464,[1414628016374058649237075968,1467981357858767718329344,34931086724948644426194546084864,10964611942553820502852385792,4210367390210711847061379106816,11743850824021063012200448,46178700437033073981163637328896,67909864375041928627452133376,148339751342806645438312517496495104,4346236145244007533845565949952,143240329741935675396318635397241856]) (by decide +kernel)
def t275 := verified Packed.check 3 13 23 (326319660258749714519446067591820449919486332546968546436075589366295566272816460473774899200,[4216399039133752762368,32381946503455904375808,2073627165201928209574912,132722634456569790648562688,22019867896222245488439296,17259595953493233296748544,2072610328333215291419648,564948143965064774100238484480,2072444267737061539195904,2214039838449634108673816475489280]) (by decide +kernel)
def t276 := verified Packed.check 3 13 24 (579660160331403454764104771075054706755688434975108869822080492199351536320512,[67909777011220899090253496320,543278149976638117371232404480,138087224298898441672602624,4346235474504539781139755190272,4210405395671185540174920566784,141768245679472478213244581439364096,795127781970329547054266368,90192783738123937558253551616,9109514098596765716546279746965627904,1467983987398484591389696,142417423907118254500160090342972416,2234143679952157404386455723201536,2956885262547705965632417580733440]) (by decide +kernel)
def t277 := verified Packed.check 3 13 35 (872175672148871932612292810650958184841216,[1414703595247079213077903360,176244095359719206277886976,1409867741795457685454338048,5611366750189717368944219670528,176848411020466836447704064,67953374934243027779020931072,543278830015858396899736306688,543593840178648692267588535296,1061091609823471699997243392,46176225162598298017746968923136,369429647027186690307676074692608]) (by decide +kernel)
def t278 := verified Packed.check 3 13 36 (448338749019972975710165975298355503300608,[70739344464751820045338820608,87716905003566918090011721728,4368513559653373543291972241408,171332834213029018027963392,384822514413327712786775557120,278181048035082360163138874134528,1409337822471186673065539584,5794625311187128360483869968384,724371091537890197840268903424,73297417889429642465203050054880880640]) (by decide +kernel)
def t279 := verified Packed.check 3 13 37 (825293246021093827780018176,[67953458737765325561563987968,5613919915374700280491981948928,724013323704518063106913485824,17802162824908784254245706807662592,4346231317641155004840042055680,8532943673854277176691538944,712931454155195110336247808,18532488650771014286075616281253888,4190559669413793209987248441344,197031288344116149417976366387200,67871167957720616006778372096,5613881154174467985852823783424,9114705011443172178819665900547892224]) (by decide +kernel)
def t280 := verified Packed.check 3 13 38 (28355895955205208598891016456008368128,[26441810242286946721607315639045209486336,35780924673285601787614978824583131460608,8526813027336387198909955072,2742193281429671585577649484994526331167051898068228948151296,9161425519686484908586812349646660608,17802002201499239911895683956758528,12608596143258472685098288110655488,289706264955660779245012431949824,189888267764757951263438569717652480]) (by decide +kernel)
def t281 := verified Packed.check 3 13 45 (12394361799937013348132978688,[2763258728426269255412736,90541030095751531152926588928,46359793294772357652176784346112,368184279941355649551293708521472]) (by decide +kernel)
def t282 := verified Packed.check 3 13 46 (1587190170966390158131200,[1145169474856956707107767060540710912,4343749924197409649341796206592,34772630398739240404212444580864,31052088647771331684614316302680563937572169908582259802061975645184]) (by decide +kernel)
def t283 := verified Packed.check 3 13 50 (5629499534213120,[5772337555938858566803849758720,279426449649508534263254409564160]) (by decide +kernel)
def t284 := verified Packed.check 3 13 51 (2251799813685248,[410137434054763138894896997580923669346304]) (by decide +kernel)
def t285 := verified Packed.check 3 14 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259331749006359629216877843590785835658358314713088,[1414768677954243069405837312,57768295690468936209346033110016,67871167957427881444534927360,4368160543740190400805105321984,67905017898828338497651228672,370719580537499074402335756406784,365020223012586172720016802816,4549292161593942467513432688640,2318162666282994240645505216697344,190609558446568181032500563393403904]) (by decide +kernel)
def t286 := verified Packed.check 3 14 24 (163159830129374857259723033795910224959743163690529226885748238274510824985281928766282530816,[721585717023856448506790429696,4346225803242958238739556485120,278138953239203510542054309515264,1140788499186260878293464164163936256,2306399721249480763803736120251392,4346230553796070556659887392768,143147610470781469873743852390865920,1587823232742644381720829243970560,142508576261712364547503715449592832]) (by decide +kernel)
def t287 := verified Packed.check 3 14 35 (872175672148871932612292810650958184841216,[176157909861059936232944640,36218544365805156186574338149376,12690993437713476090306201562142720,9114716378209141949801383920294454272,542969344987914567436624479232,278178567405481686147950462390272,6027526764011026654577325200979983888384,1414097820311966181491750912,1138689244994049072220027387653414912,2226537737665311680105244152321024,12156744647046119332742045763469861888]) (by decide +kernel)
def t288 := verified Packed.check 3 14 36 (448338749019972975710165975298355503300608,[34591896065463755996220126940160,278181352770699205462007441543168,1139338259818360197493312620208349184,17792019452427260713663675096913920,17883468560295325893602664692865024,320669525875645462750025821532572428060523085471744,36057303366500642452510100966400,22841476486356556916841697433591195458517086557850535279513600,5380372915863038762339390177359533620766160932319708364800,2968452839633985175716182855275520]) (by decide +kernel)
def t289 := verified Packed.check 3 14 37 (825293246021093827780018176,[4346230706092389630314651076608,51649921012135471281238838658768857088,33505018571501023107772444593152,9114706257081651085816245342388118528,368184235806118171888390450991104,278002779833867547788738233913344,4188083874340453747452879587328,722199278353984712695709547299720456849790472066012340517786936320,6123932966628828428240813631455912960,9114614985967635414973770543752307712,17803586764749506756407139104741376,3305600135803712305992536131470827220992,1145191047558614151211056875239137280]) (by decide +kernel)
def t290 := verified Packed.check 3 14 38 (28355895955205208598891016456008368128,[23747442017116087013238661655582720,143077909837604929456131722046626816,72917000858923171736052197798746023936,2225448693776280518681721045275648,2307987069865006660387797748438016,2978274699501363714866712374694912,198455538888240102913946373345280,23736211691034073812079655442995200,37525287197843804705636720602298001421312]) (by decide +kernel)
def t291 := verified Packed.check 3 14 45 (12394361799937013348132978688,[1414182788357040662708762624,9073168040708383267406528661974705152,2874307189546065587502372155839488,23736194674280440861399688268765184]) (by decide +kernel)
def t292 := verified Packed.check 3 14 46 (1587190170966390158131200,[5777131328213486663963924532368353322349935831237994947023295539200,195739938539004461015787213240425472,34950589202622223571540301335552,4860796901015821940041788721217019342848]) (by decide +kernel)
def t293 := verified Packed.check 3 14 50 (5629499534213120,[583341210577414161437380837403928849408,6219273754061434917572528809845457186816]) (by decide +kernel)
def t294 := verified Packed.check 3 14 51 (2251799813685248,[16154030306550942031710348280086010169365951522452828753012364822036919296]) (by decide +kernel)
def t295 := verified Packed.check 3 35 35 (59935455811938812376486792229741537837760705147699200,[998264275710513152,33710143604205426844672,2762057348118537193925632,93431367322181169191072768,132644699556931850650792960,1065927331548674387495368704,90546460816914731063995023360,1061705390892577175205066752]) (by decide +kernel)
def t296 := verified Packed.check 3 35 36 (98382635036877783040,[16665737322318145499705344,2157594433245932759821312,90192775637409216715599921152,171407082362430644686959616,175639630468328466370540544,68224778762263738010787921920,12053367971173209826423941633169408,16579551792133267524694016,724018074552773782917482562560,8532934394853779213445512192,34769845045622785202781242280960,132647058110070030890710016,4346269315146214173853797599232,5792492765893754202057526495232,132636599094411640525829120,148258461120376457203651665820933120]) (by decide +kernel)
def t297 := verified Packed.check 3 35 38 (109660398744066450271287217423896851513344,[1474820927423007424032081036989440,8450046240060672687385623552,46337156847064203852885175323648,1139338282372155700814947171322322944,36040285759115474107737423498240,9114057220013018841745106378391839744,48102812975842615339384848384,3704640969313416766547021525177344]) (by decide +kernel)
def t298 := verified Packed.check 3 35 40 (457271238799670844555188770482283553753841795072,[44485353123152466551808,67871167978184973210591707136,1105292980887878110033229824,2967006615577443934708882100737024]) (by decide +kernel)
def t299 := verified Packed.check 3 35 41 (3350452913661876516341188970869161984,[68258025589087080931973414912,278161584329384551525161335017472,142426000050390707051947943007378432,2225270087064936164981419436692480,67605894941662031706288308224,543278828669534309540084859904]) (by decide +kernel)
def t300 := verified Packed.check 3 35 42 (431033161158031399445364918452224,[37333499318301744052675503701111929336832,561741245506555945389295175408903285760,391932369198847757366409462682372566016,2226537379823121500222212218573824,2235411286955479817191874563691520,17893609812772985778349208443836416]) (by decide +kernel)
def t301 := verified Packed.check 3 35 50 (5629499534213120,[6017688671619817373676092416,586285232732400835352596818452896836608]) (by decide +kernel)
def t302 := verified Packed.check 3 35 51 (2251799813685248,[245171345060833077732083057784301511712897241564439155641163337972162320157303929381684517531280449420140757116267821739158686564224472015106612535383433216]) (by decide +kernel)
def t303 := verified Packed.check 3 36 36 (1836395515985809222298701268423216926067523584,[7911218995325309952,132722615969294064580310016,10964611794979868442430028800,90545866979653133812452311040,5772376325242110793402492667904,278337024325675961113027965636608,8488731863982496929499069440,132626988084043486449382400,1370586064332746142254118912]) (by decide +kernel)
def t304 := verified Packed.check 3 36 37 (898425099129651403467375354175529131861606400,[1061092642841140617167255552,2874465955356269953715361484395520,546064279940826497106001806336,143147454527207573872033219849772032,23360990238570752025376381225984,2965578032771942837376350835201024,543283665555422001962079503360,583715045970646671083184992481818209280]) (by decide +kernel)
def t305 := verified Packed.check 3 36 38 (1690137770961855554677718908928,[4346230704911798571392266422272,2225272867594302539149701396059136,17803566952883947810404212841404416,87516441779805999614805979979733019392021520989725702144,22994299064964202300375513615587328,37166680566093334904748695913803912606720,9109512689825836565195298875001299968,9447013255790845440916739735025640448,9114694845474725599861548599024313344,100878910703279913856860244736498688,1145191027747350548759538927050973184]) (by decide +kernel)
def t306 := verified Packed.check 3 36 39 (15344973356885376723505056092079473632602684114767708160,[2213861221991475250716598716093440,67948539230640308115580403712,26444801087692082891592800606928979915776]) (by decide +kernel)
def t307 := verified Packed.check 3 36 41 (59355553258302628606044477165823769983320064,[133316271681144286444794880,1140068624639419850508776790148800512,4346273547403139836439757342720,4666771140591903319479044343287023431680]) (by decide +kernel)
def t308 := verified Packed.check 3 36 42 (428910732058590795007945804349440,[4661079735309506460455169516539953049600,4091723272826157427141706605854306914433659222316646671301504722944,51650000854277483846740919447247153152,4642803489422132277273608575589630898176,35802560974156505891129500049200020222976,8829221379008118386785958851374244864]) (by decide +kernel)
def t309 := verified Packed.check 3 36 46 (1597816144071193201213440,[413158386059548606631368124272867306496,25083670888417952402753531844436062925824,142417285262669576262772407965604864,1472386878975248663909239829395955712]) (by decide +kernel)
def t310 := verified Packed.check 3 36 50 (5629499534213120,[142508556144497258023475323283201024,189981006504442780615649068660841472]) (by decide +kernel)
def t311 := verified Packed.check 3 36 51 (2251799813685248,[177331914384942815944162994032647364631002223792963779274527744]) (by decide +kernel)
def t312 := verified Packed.check 3 38 38 (1839796196375331554554875531125577510556719382528,[68220018803366148103358136320,143159022111085672228699425246305280,237097160645977555410983947184921600,1259689165863955212290075763642953665757642782934085632,289726459542019754672003567865856,463255555623219409768933727948800]) (by decide +kernel)
def t313 := verified Packed.check 3 38 42 (1756351784866614111307819685848809472,[75867442580084819512321575873308551168,96848947565721752676322536502602262528,279604679166721054507996912308224,2226540523106970521336946452878336,6198006187397469215035512589923987517440]) (by decide +kernel)
def t314 := verified Packed.check 3 38 47 (3099043815614434816125042688,[143148878115337087451816335801342976,189240676575041916031397947095931904]) (by decide +kernel)
def t315 := verified Packed.check 3 38 48 (388927220126142515118080,[83685201464043282995668564402234899428628921505044019200,583341931714658575782525161334924143616]) (by decide +kernel)
def t316 := verified Packed.check 3 38 50 (5629499534213120,[4669383597190427497659495554173402902528,9162168521705399526910678616045282304]) (by decide +kernel)
def t317 := verified Packed.check 3 38 51 (2251799813685248,[1467870219421361340822664358158399583585505050154426072914093456201416704]) (by decide +kernel)
def t318 := verified Packed.check 3 50 50 (5629499534213120,[1061091462245647929578633216,45069467477408489793119096687616]) (by decide +kernel)
def t319 := verified Packed.check 3 50 51 (2251799813685248,[6031186776961493208862850123954148110336]) (by decide +kernel)
def t320 := verified Packed.check 3 51 51 (2251799813685248,[120356904764066023767115817187048245645194544202887677791056990208]) (by decide +kernel)
def t321 := verified Packed.check 4 4 4 (73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242818016264571583729960675575342859040248379616946340322179103296990825431760,[21052060429453312,1392423494203668580805632,1392423494203668580805632,21754312204347549688832,93037990236916736,43154845605754108388352,65232470384841857024,1061167038560550100740880384,186729465572909571114361445961728,23100878850764376646656]) (by decide +kernel)
def t322 := verified Packed.check 4 4 7 (1551566731874886067194111253478390156195632217312204644981951048423573854155196439012952113793490805516717696,[505685146786568608768,8455401235321836144239328256,4029301495893576392704,5704046796688817510274841600,32381983165898172670976,1060486851761888332237256704,505972744412904561664,3881727472662995804160,258889553577404420597760,32363500322931380069376,184825875558081355589632,2072425784893061286865920,176838982103508728700482560,67866417256457884878903459840,11140570811676671068876800,543278828669241575045923357696,8449960921563488223132400640,1061090281946129222515832832,63939605459743543488389924687321194151985246764705080703257206784,8488730517370179736573066240,278319692408200720716429775622144,186885441183323583031918386499584,766223072595384698129889817080651776]) (by decide +kernel)
def t323 := verified Packed.check 4 4 10 (794402166719941666403384961780935759972163695263848778230758936792869812987083157736621767873121111934629213184,[505685146786568608768,4029301495893576392704,32381983165898172670976,1060486851761888332237256704,21608714698183851123712,16588980389263680872656896,132636432492749893957334016,6012851469475777668594023424,543273313095073883480935908352,46178352878976506671475779980288,721542118768184378713846072320,94185287823242818676182585208743159808,90192094269730631402971480064,16568928773389236390866944,2920085018470660869989516462080,24628640232858030754465569590272,2061818943078920776330240,142418552603786106979227825263893504,846063752697682631534717327922176]) (by decide +kernel)
def t324 := verified Packed.check 4 4 13 (26474196044369995320789691432250193874559144398018823542862112310231295872415653963176611022285894385403245671839882577616896,[5394103852040943837184,70385820878144693365940174848,2719618061661962772480,132022506655996747243860992,90502335912288253433634373632,21501442875092896425455616,8494170833438241334588619776,36040275570754767195299665431552,1409941974128214745291962368,1576232970161805284324149493257216,433833520380312234654060032505700352,5816948288026568006830645331968]) (by decide +kernel)
def t325 := verified Packed.check 4 4 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259316227683618063500119144657609715068807898677248,[90187937238308177904730652672,32233760622560347694080,34950584291047157412838627101696,183499980360448293742592,1061091462249518351202138112,142335974536838558378980712444353536,385165923428510697798625149952,1139338282061990962737871278352392192,46379290341556690252764016823296,2944423307125561744165353487934348619776]) (by decide +kernel)
def t326 := verified Packed.check 4 4 35 (59935455811938812376486792229741537837760705147699200,[89764107530932186310286965575015424,34769883125587064698763037658112,100868768840824489739882547372907520,278000299127493574076782114525184,5792452795783843192801489602560,142336155618814932520019104092937216,221790536706492475722077317343206206464,5601046192624955227844321963684577811957228413355694276608]) (by decide +kernel)
def t327 := verified Packed.check 4 4 36 (1836395515985809207443420796998442521045499904,[23338712001118388928278397209600,159190097836956960994181775488330317740147712,48944815299826338769159339065098659840,172840921946240331699379664629816320,21923450745709141566083050402839231526101333893481064257605632,15608661491713344638337678633423226248757647592329230834257920,46359788459067069956051620350976,455541742323843708815144734031257926241601936369497825921024,5814815053708099423728224716800]) (by decide +kernel)
def t328 := verified Packed.check 4 4 38 (1839796196375331554554643413826220453626688569344,[34948505005230779410802377247744,13341437159849745107687576569141248,1045865507199846233951932713830211584,387651391553122226181530469376,195558647167166142350029227993357312,55020533128469704424833343240586684416]) (by decide +kernel)
def t329 := verified Packed.check 4 4 50 (5629499534213120,[382445310595684093777332165431296,1893532097856533349848361608610603008]) (by decide +kernel)
def t330 := verified Packed.check 4 4 51 (2251799813685248,[807891520570300669386240381472559666580695949485806879346937160385797029205812380187034123822900481102389611887708897211000641297006767201835312801979619767515565831365356711792306126722339049024873761877606715333438896121165286040754918732232745362059408851404295319154119547304841615164215227954164422796848171992145980649613649616353938652864085284834286035245728430839714404278556596810957328257600406093749548996907659005956228105287862121222265102449492708609105172577842847885061396677289296817017521144286064405314326960093824823645503217200442492267406821709124]) (by decide +kernel)
def t331 := verified Packed.check 4 7 10 (41868975782998283525412611190507924484842265556873622408420393020332080204686706523573163570969603268440732326290593108992,[8455401235321836144239328256,132647076593476195419436032,132647076593476195419436032,278161274230432171631425918881792,22918766793699594609664,8445209169124574669071989760,751690295185832262182647808,1056255758971059897854081024,1056255758971059894934845440,580682663156186414884758366404245220352,1061015906687132409642629120,88069900572342226019861676032,1409629008305372109249371919052005508566018235494948449436096512,276735438709019934822000871100416,197029121864044803310581179240448,143248886688202448809675098046094336]) (by decide +kernel)
def t332 := verified Packed.check 4 7 11 (404925090387006023841285900986248361885736119095003574372289790927139502444462371236360655902947930250854458312339975440389203552589618110819170304,[32381978662198989300736,16579554102480054422351872,62962656812949575680,90502259300618244212753711104,4524494005765480838764910626816,68262870714368837864630796288,4345921153788845903709387900928,88596989574054108564829184]) (by decide +kernel)
def t333 := verified Packed.check 4 7 12 (2890018246834885454166887800168972753352731871068858811598179952099125534665401375625369935927922688,[32381983165898172670976,269533324978281530796032,23360989642222392631749889772544,259055537682001244989440,344058134373237441701888,94026364421541755612050432,8488731863982497263734766592,67909854893378883417193594880,4346230629353929779654228461568,5665370616922864573039524864,1022405836021850704134027264,4346274150685746253194410870784,34950855079950694612302367312896,48450983609589726650043482112,8488731716408545282299542528,9073167899273733628883805814828065792,3078580019662520668078539294720,34769844430516104064044954045440,1495103331662214452681256452772864,43042600217610915742516815805233115250295440458238384980992]) (by decide +kernel)
def t334 := verified Packed.check 4 7 14 (638869869735691582113839892433287421948887108716943701300360000920594485545146278741045586715234424872447697849892864,[1061015756807968905216669696,701735144234271347420695643136,67905696718258226378652532736,68257948664151746316245942272,4346269229959119078463141595136,4343754739830626052927321556992,12527444222442471565751006830548992,1484962170381404524443368172835840,48102812973576742020452466688,1519128781560578989181401534979923968,45626857299920003890970378240,5352356981938870336401985079409425390653235861211671740416,286420191913302291524663636744599573133312]) (by decide +kernel)
def t335 := verified Packed.check 4 7 17 (1339787102856029435207497397347522647858165765149432605083316327956261126830754217903671739208745117670137232441888657506304,[1684222493219947028480,138001059556767442672825344,8841821878069850577271012352,8798215527191524652507741184,3305932442802034123555140175520473313280,365014858549241512453437670400,540802948590675318222219133952,24454813638922956773415500466378752]) (by decide +kernel)
def t336 := verified Packed.check 4 7 20 (143478910980678582116578812761712376300307036630710861287138658750435056353391397568512,[337646767422829501440,16664685533646026429181952,16579556120091997101895680,1061091462214051645981997056,259053222830679574718464,16579574562332280930447360,8532253045914671679152339968,546064193760232257807027553280,8488731679222321111677025280,67567123113799305676616384512,6012851769306864086504455168,4368519086026137877744005171200,718722979314999523250237621248,142985034275246923633176285163838464,142415995019729707019718276659829760]) (by decide +kernel)
def t337 := verified Packed.check 4 7 21 (320940718987055067643927199109202904170682004598074083472198668589208928833151630372241408,[34769806425943991857720576723968,1066541073458980397972994048,7906150930157933568,8488731697961800905023044608,701697148092320619967995200512,67909853731229502537605332992,68263475179584487876560175104,724018083868379539315635536896,277980496923769594628944589508608,4349016079592497033323119396864,1495103297812125482774802010756096,278158722208134532549657999986688,72876110429289348335611996185830647808]) (by decide +kernel)
def t338 := verified Packed.check 4 7 22 (523091744281479192147704280103062957939215744459643813888,[32234373114268562236416,1066531628437785143118149632,1065925966490174888673818624,1652124923956198632400897460224,5611405350684472775783413204992,543278828669241575096976425984,5703377382175500206137687040,5769861760733756655721786656768,34769845034831439918878497459200,6012843502530913384904276992,543278828669246079085751321600,2920123704094865860081180755968,2225269772744204330203206212670464,46181486480795631807138152598528,276893546872896387314021108305920,80566334867213681427892683797714429671876077775773284352,34591542984876283064515241724928,4346230639976953027015899891712,11960804370300122420960591663355904,583299651917036064442003277952561736704,1139246991759980981335593286468919296]) (by decide +kernel)
def t339 := verified Packed.check 4 7 23 (17973295475832853434833095908458587473584664963380603718044823322624,[11669641914483885871214592,2920085018470944034864009070592,132636432785482962055476224,142417285262065095194451095172701184,132636432533282124022690816,807031102415881740151163920663470080,724366234415672055006674043904,278138913946753189825265865347072,67915293897422271969424850944,3078580633590920531852028561408,70651706787315027430324846592,298670652343205197484223478108778275043328,197029121864044798806504307183616,17800893007233466501894540245358592,186729422051712073938324526485504,1139328140900785877027322806680969216,1410432477703795712981556525605975336496158711063109065669400576]) (by decide +kernel)
def t340 := verified Packed.check 4 7 24 (617557492844439469706582011960509767073953140636667371715903602097083383808000,[278156283784517405348610108837888,72912447594101256684071344727789692928,199113796415610487960904378823146260690944,20511131913282282234811298844232320560443199144896512,585666690249895903417612760696688241664,5380372822304097204266027200926592567708549242801164959744,2225270082304790498046916611298304,18451356221477055079227225796794368,185461500046308882744586833776640,2223824168187768369587101874803712,7991645644122489291237397810884587966987718567235590218774010880,2236698744758227869333527472657408,142508556415380613822336629024775168]) (by decide +kernel)
def t341 := verified Packed.check 4 7 43 (2392792503087429320704,[132636432780979583316931584,5659845261616823565951187968,46337505527734315788531607292928,9115355135422553417257397244576949248,34611736277154331724055346957312,583008894526334909934360258289645677568,9114775818828054361757740564416062464,23726050373936521760429092834138112]) (by decide +kernel)
def t342 := verified Packed.check 4 7 45 (10036070088678418842998800384,[806312528088933955581775094377111552,1133496965466589792026158022249177088,12609866275265279029865817987635200,583013994462958772110559233427710700544]) (by decide +kernel)
def t343 := verified Packed.check 4 7 46 (1225106211970201258295296,[369432698345184841527996304347136,14706128886762815645765069235844635577321590923579669087309824,12484598211131542912204241296540591104,19989109898700996676949725445830725735841792]) (by decide +kernel)
def t344 := verified Packed.check 4 7 47 (149549484713720152064,[100867323235653115388639504839498752,538146706822866309844993005850515762176,32496422150191108363030053645595500602428534455816531237424751242240,774750033094406609284108318378501106688]) (by decide +kernel)
def t345 := verified Packed.check 4 7 49 (11821949021847552,[5792492690486095093568412862464,2317967341868014636812240737817600,396866509433265289513959167266595046455296]) (by decide +kernel)
def t346 := verified Packed.check 4 7 51 (2251799813685248,[703607253525172280378638762700294112556318593569044335728098257509696325964956256267864255633771787870873068595200]) (by decide +kernel)
def t347 := verified Packed.check 4 10 10 (794402166719941666403384961780935759972163695263848778230758936792869812987083401129251058498449420401064227840,[1392423494203668580805632,4029301495893576392704,5704046796688817510274841600,1060486851761888332237256704,4524532679456656082660932732928,2760710726230708486941696,1469161660686341996817408,67909862880783599360959070208,260236417533321283643392,34770182929450736485890700364800,25863414923782834148533616640,276891109678275677147882847227904,16494533023577292038746112,11830034012895743772209152,16494551506349505016508416,23363774392221978314970118507520,16579553778781771264962560,2225270082229211557474908312196096,65395353994005492698262290432]) (by decide +kernel)
def t348 := verified Packed.check 4 10 12 (52953556903731453364149046844046229179094305835968623667447202732198577161065258202185094955760510851863207923506095359193088,[132647076593476195419436032,32381978662198989300736,8488731697664563267574447104,67909844267761562544361193472,2071261081971144476601344,132637613665335222339646464,67871169156470749558710747136,67909854911532893395452182528,278155936227953006133633090605056,1104537213134828766854395904,67871167938986203330083045376,3078580019662520667438639499264,8445220993775755251348945920]) (by decide +kernel)
def t349 := verified Packed.check 4 10 13 (24243230185545094799907988335599846190556753395503197577842985131618341471172051026922287657526368036888576,[32381983165898172670976,23360989642222392631749889772544,67905017880381594557672865792,133240895695290891209028608,132636435091325898674156544,34747561500216655796967838862336,6008015934559325996692028416,724022910274210754692125836288,67909249286770942684139896832,100889051560431578527098502607035392,756442176459219349948872704,93940181269257586367017984,543626999305295091628252349440,278000265269158869035860846727168,9114706259286731796934230321306559488,197029121864044803310022497947648,23736194403404279284845975884290048]) (by decide +kernel)
def t350 := verified Packed.check 4 10 14 (12121615092772547399953994167799923095278376697751598788921492565809170730393728654926316200232687689220096,[1061015756807968905216669696,197029121864042462000482631045120,384783817996038487884822496256,12609841511543766401788045803149312,33321101568601835836287166204928,542969343677872040499288753152,100797780751139298657552962493111296,17719763054498144414552856531589120,7059675928833581512943342865993723927321223920283071488,543240143040708064005996954624,543278819224513112955820196864,9073166455792049733416906583796900864,3132426559704185347554790545341373509632,17800892697134528285189461605636096,28723339007998670594251823770988558303809061991029043938304,1409528550096222566178136024517484517711732153461694266566825984]) (by decide +kernel)
def t351 := verified Packed.check 4 10 20 (156527728247304473936123036527793681365732705803868201315347713113675799038154796695552,[1061188589545777647845652480,701386983059415393715952305152,34772668405506798882586404867072,186887597224600927443551213604864,2083237918228975853775872,297306952769728075225273797783748508416000,281033567224371132829515596976128,34787170755215530703444757203968,6012852947556612750504377344,46179005010652621429888934497280,32529693099582817560236262977889133824453590585412821209472058846208,1097799904719107136392804204083699712,276868826153234469474121825669120,84020436144829413794916200879164828251329515722814568448,189797172718764487759503229783923712]) (by decide +kernel)
def t352 := verified Packed.check 4 10 22 (39177333860724495562002831922510120138022705639413340277942282829762083737148619489280,[11312782412829271942937721856,8532251699266885979804285952,4346230706094983703220909524992,198475030994226849012480098717696,34727755073493431146118751734784,583008812148853606301745465716670229504,369412576983858996221481847902208,1061016072419598103617746944,6451056539490194779020051907609650176,11313387041507573672451259392,12609863798695600920976261628581888,765491638155457305581067381148508160,148349914874665578024465925799173120]) (by decide +kernel)
def t353 := verified Packed.check 4 10 23 (63853980869278041404589286528290599047810319632039936,[67567198673968874633993142272,67948539209883216947933364224,10965216239730597299093519360,6456248997861209664699888385056072704,543239538582702676639310955520,543278829868284443088661791744,2213861188141550000167268587164672,1710605747097697961392249505655974289142285335569408,34747562794145076607342112427008,34767369154755463232160875432960,46176223952344023964013370035200,7054439571097955107679167139454083753193764774025933824,540798112905843603723059741696,67909853731234005465942736896,1061695925195353923152525312,276890799589114234801747712299008,601623196542680747170695221517208284160,3114191223278221341046996927911230992384,807031124389393013777132999106650112,48996737159566933062466129618254456832,369610691602399588635205978836992]) (by decide +kernel)
def t354 := verified Packed.check 4 10 24 (130772952819458167446658596289277436393265674977154170880,[23023921166990158443290414828544,142324588273757089508124109252353024,278155974837857650718332689600512,2752985498057310693090650476827970131380473909424082817960960,1494944879558665659198370483295232,2956862934886097674133643418948608,4664070417328839901505407856347519676416,2225408422028602270677837504599040,142405876407192978612622988900588544,278181043275085132436041694990336,4346225803095384285964424726528,277999994468612842251488559386624,67905018027951042967733551104,3807649355517214166886913420523003701065544752063780536320,669050595896740669557785474822947614325814827268262902784,2065615218581207669623611886831082436166733175545932672977920,6445215205790306761824041711921292288,2225448389193087102053091048182784,396695900951980530075495802040596126005248]) (by decide +kernel)
def t355 := verified Packed.check 4 10 35 (55392784121032735606146324922105856,[67909258565771441929316220928,90192774309243642398943232000,2215128567942523758596854876492800,359268629733813959295687868829696,4346225189187741512920999151616,16579701676431614833340416,543278829850125930197685388288,100878910742646743471798963162602496,197009276817810778587689223475200,2223999955748923780517188114338816,12608596110013012645696075715336192,142407144062703583121457942394592256,583341189027039031164017817337814084608]) (by decide +kernel)
def t356 := verified Packed.check 4 10 36 (402975217789467445166080,[8836903643725138589618551808,366735807283973074997846117208064,4092134749399450821568926900621220975000107628675276011097182758912,17800893045909629545349474950338560,17802160696519341711551084348069888,370697254096643027554349342806016,278158760279834382469123848294400,5750054030473951605781494253568,187026571796379731717096117129216,20430957389281341430193118301283344635835363223447552,72917567496222072325472457296505235456,142417124330464432265344060979436544,22150994911394522108133583971949596033794136175474261458210816,26442142620291967218526638650472264659968,75991501248204273110456359696424265728]) (by decide +kernel)
def t357 := verified Packed.check 4 10 37 (3380606211190083875733556428800,[67866332256162532360417460224,72864986619185046293251483007204747264,1471645281042749709282863262605533184,369610729673991356667512676962304,4343754739996358519793319430144,3076108984750700809469901686784,9114623839709884993451369559984464896,100799206509896428128314089117080576,11282555918933247439564079739981104765195021321771402147342113792,278158760278651192272046512951296,287781325915530389763667330246412044630016,2316701862563195826519302453089280]) (by decide +kernel)
def t358 := verified Packed.check 4 10 38 (1690199870531655734842747781120,[197046496545945377667631437598720,143146184048315951141476230941137920,474714123157767015516372142463672320,35972748897300595786034289778953339040768,806382087282000620911089052223037440,23736191573828266757407958917994496,28695760073314645817142788700808585403988618346427193541632,41249956809488814448142614784110181921516894054798236632064,30488779003889549511607315838188236622111792507051131847680,17802160967395590906763005971945472,586005499029042106844325726332016421888]) (by decide +kernel)
def t359 := verified Packed.check 4 10 43 (3148353812747006246912,[2686331157852110436969472,16502818241205705051746304,543278828521636659752871150592,17790753963991135260344765631191040,210026805084076493720038782854038232791040,17244374586692792509772171251308544,17802140845957362886753124179007488,8450092100423384289295595060371416064]) (by decide +kernel)
def t360 := verified Packed.check 4 10 45 (3194711696752059600601088,[70651697363294115692616368128,3078580029291725577661252126720,384822579200882468659026478080,17732462157743180010705350604904448,3058141639001413697424163661435904]) (by decide +kernel)
def t361 := verified Packed.check 4 10 46 (389979428476707405824,[2943869197067559662242632318342144,176189278861871587452626957064938928640470848861538814354576384,583341199009478022986023100128202615808,2317967381231005306867206311924736,344147707197512614202602203726187856177510775242388191365120]) (by decide +kernel)
def t362 := verified Packed.check 4 10 47 (47991483529166848,[148270047934560829971582482978724864,2874443053466726400969332725404672,142418555659873840550759089341488128,2306578023310208855788349414462464,12152199919054342150204084345729475584]) (by decide +kernel)
def t363 := verified Packed.check 4 10 49 (11821949021847552,[277977976905942519196088638918656,370855715871282477460330608087040,148258619576701488366932363416198144]) (by decide +kernel)
def t364 := verified Packed.check 4 10 50 (5629499534213120,[63887267178185963428754731873894156029602520886391305542237741056,300055464712106655059935825079737409370112]) (by decide +kernel)
def t365 := verified Packed.check 4 10 51 (2251799813685248,[183548006755872941778879948050993434548399517690376385944933376]) (by decide +kernel)
def t366 := verified Packed.check 4 13 13 (108438306997739500833954576106496794110194316987648620509308399543171907307594803061465979917424844721215161285017290853432336384,[21754312204347549688832,70385820878144693365940174848,1393751659705854466206720,360556397464122728843018555641856,47760159242135312699927576576,89795124048386512011670528,278158759675498289524372946309120,32550309635104535749632,2225445869724382676622256200766464,1061092643093902710302324736,11323144654636057519345384448]) (by decide +kernel)
def t367 := verified Packed.check 4 13 14 (54219153498869750416977288053248397055097158463470108813627183038469361359679918614445361320451259400986350084363390337219248128,[1484939848690344976801940393448448,8493481236494185924098276352,15597700646604161465041834410315154309625440397768283187630080,278000265277441749859453130264576,34767369154752864654785627835392,4642470450988474772548948344290703077376,34769845110410344462219499031552,3302613846349378405572443560143303503872,11277031873294650262211772618514883520485380750883673851271633920,73301962557995385302151001179641112576]) (by decide +kernel)
def t368 := verified Packed.check 4 13 23 (5474735425207659850431082876338634685081847420599671231374539100120462660055115826919107130734673920,[259055537680535235078144,34611427395429138910226282466304,4346230630534525903737443076096,142417282748103705439142467882474496,16580737288172381246861312,17802316633442941410751745608407040,34769540385524604297990066162688,1519766882445162113069965752855191552]) (by decide +kernel)
def t369 := verified Packed.check 4 13 24 (9725083716474587343723616671801136020812518018051648297142713456802746798124465913856,[7992448913585783309280922009603499638153835067579779001502194688,92668739543173756579706322944,2225428228464767638723794387883008,17710889809781558931426167705589760,4346269920919131603707837564928,278158755443114227243603922538496,32737019442586771476460727164651089877829444386464028104163385732096,34789652679925509883664293448704,279585215385172247347548895072256,2307689969100578899327585349817344,50947832149544671712906647418917657801728]) (by decide +kernel)
def t370 := verified Packed.check 4 13 36 (448338749019972975710165975298355503300608,[4346273547548403442342796740608,369429598744383320147673406787584,51649920989813260648386638430493239296,142418708898542322709906494562786304,4346230629519954979264691980288,142416014826704241190016628774951936,46020287556614335565399554280448,72917648767024337057672264092904089600,1139257152501627629609304638220165120,2966848546186748911380926721971200]) (by decide +kernel)
def t371 := verified Packed.check 4 13 37 (3380606211190079020290208169984,[6008026541437167360619330560,278000303953620645983707208896512,36215487596870260595804636990464,562068358938512399058942726602304285696,24606356794039494449687289678848,2225445912631820680877434215617536,1815810989995968055019719358496975229984800725050368,433196030428820534593288031022637056,1139246991446263716579176634467246080,197026645908408368823501417631744,142334887973654741351674681100360704,9494475522817958740009759596054078464]) (by decide +kernel)
def t372 := verified Packed.check 4 13 38 (28355895955205208598891016456008368128,[5376876803720461929803839159420756780647773762348561514496,278320350216293110261696384225280,1513182229809543278940627195967594496,18532327403642043526522712835250176,36198780858609786502269232237568,118441708330510574539663570394297823807954076664024803990098944,2225270082921059612854557807498240,11773173835813848943430678850635588608,9488551630664660024994119738338862080]) (by decide +kernel)
def t373 := verified Packed.check 4 13 45 (1058024197280683057451635941599736758272,[72917731164313427432320098125254518784]) (by decide +kernel)
def t374 := verified Packed.check 4 13 46 (1587190170966390158131200,[30488731873547861480264877956123291365058942745178430030848,276896685329326992374963691081728,279429239841005680983824283226112,73338307412920975943583144258253907968]) (by decide +kernel)
def t375 := verified Packed.check 4 13 50 (5629499534213120,[6451056702859585025167169266687960064,23734790849509666525734686106605568]) (by decide +kernel)
def t376 := verified Packed.check 4 13 51 (2251799813685248,[48112268547075036648356631367394941590273824081030839153026782260224]) (by decide +kernel)
def t377 := verified Packed.check 4 14 14 (54219153498869750416977288053248397055097127727142550615781606011353693946707259316227687701451903171334730868072398750152343552,[45582128370706826609149624320,56045564361961997184625947795402005102803040736476444672,276891108998402478130262336098304,2917338329564047193161428125696,9109421399131453709642731450274964480,24889224470801860712454772748421853901824,2214970421025619021967209488471040,24889556951469253409562786463042640049152,34948147086136159511346703256576,148348622774219363755577024841014272]) (by decide +kernel)
def t378 := verified Packed.check 4 14 24 (163159830129374857259723033795910224959743163690529226885748238274510824985281736351747670016,[70700582268720166762390503424,3078225728855651318757170628608,12598454590285992313595781880764416,142417285567318866985076520630115328,4666723679753468241809781988992731869184,51649919543933673279768960718225827840,1186068954171514457625296599878230016,1576074828072508619897054626599936,78333758069380109727810011514340485366796292096]) (by decide +kernel)
def t379 := verified Packed.check 4 14 35 (1005550088215368705787987479947955512135657862414893666271232,[412867050795647518560039704762222930944,17802160657833713466270808076736512,7437551766793349857009153697301206863205092114599818240,6082404713162542244845844675051938816,59547557773077238354068830481043303728955625651401963520,1519116260729777629291088808880922624]) (by decide +kernel)
def t380 := verified Packed.check 4 14 36 (448338749019972975710165975298355503300608,[34950933066143815455604420398080,3135125986163193921174281781583002234880,72537882038799837162829360119543785472,89190808681004931046454272,7991647237583368145386344489038248129147312387189305522584083456,4088380841694044184129921554910727382772922373022602515818715604992,17800895173628701560237845711443968,18451198074635708210825534783117312,278337062945173241942410879324160,37333499327152743863606045686211063870464]) (by decide +kernel)
def t381 := verified Packed.check 4 14 37 (3380605606727169212975620816896,[543278828669241574381998588928,14794011327502448319732044860276395887793916479419296701796352,23736191613202325798167322476959744,142499841008010773056827885936204800,1484959689666950845300555220276224,389274551964531006460407503276209105920,1145189777083897076784939586164121600,947521305157927370833423243212877529027428177550944382907111424,2236678937640713273949231889273856,11767319465671970016394149123457049600,147702298917753681083067513107143680,75908413045002882598839452534420301824]) (by decide +kernel)
def t382 := verified Packed.check 4 14 38 (28355895955205208598891016456008368128,[507704270176663709931071284363647833495660815486520747568659489792,142417444067778118379957874453666816,369525729001902793477193009791101205073094388800089013972040252715008,583341768481974009983839286821784939520,60235498900218239253879111986109803517981715955591081530385031168,142337559448269095688644208504364032,12528714353844981381695348622514176,9120465193487699321612425669879555072,298500554159582128005100963875794631030784]) (by decide +kernel)
def t383 := verified Packed.check 4 14 45 (207942885099692688473721078250733568,[47766088512374591657883686161408,12152200099793585677196261147713758208]) (by decide +kernel)
def t384 := verified Packed.check 4 14 46 (1587190170966390158131200,[4349020831328827132256085886976,23654903788649328359315431166859264,75576117299245404906227539351697647616,13778204790655985039055645609953986222275603384805376]) (by decide +kernel)
def t385 := verified Packed.check 4 14 50 (5629499534213120,[34950898676859110348023488859136,330902847328858452594225534405697005892376604221440]) (by decide +kernel)
def t386 := verified Packed.check 4 14 51 (2251799813685248,[66166908135632298620310542875039235411914903470152626234208667483123711001600]) (by decide +kernel)
def t387 := verified Packed.check 4 35 41 (11938488627066421499319624783228083109888,[8488742323574616573504142336,143147454479445414284410078807219200,8444690910732126506925964288,211749480022108665782828820297631665256448,22995883618458204966652984308029440]) (by decide +kernel)
def t388 := verified Packed.check 4 35 42 (5969321624204357220808449137769493561344,[211707323763891628420967626696734746376192,143147613250176326584481738305854464,3111200459022221095243572453046351851520,1477497865726911759854166594277367808]) (by decide +kernel)
def t389 := verified Packed.check 4 35 51 (2251799813685248,[198047835339715349767549919269124687244873976306445365224616908816501978703156244953323255528547544263147263256040549375820015616]) (by decide +kernel)
def t390 := verified Packed.check 4 36 36 (1836395515985809222298701268423216926067523584,[993688439565062144,540802947412389541027823764480,542969334380676998193203921920,3078894340412477931794755241984,4323947718110265378199661725696,4504377469372637109051842381824,109569401254134088705749892936815857322219004140497920,5789663888902137686878351017984,17153145480441832101342691644692480]) (by decide +kernel)
def t391 := verified Packed.check 4 36 37 (898425099129651403467375354175529131861606400,[4346230628175644002022132303872,189704455602992644201256044127607808,23734941254462944718025880826304512,17790593346106614443849906232776704,882553212751970777757938157336710255500999015026176000,37333789446900961022901835058172975412224,142425978034104090533919130806934528,947521112392830026571324445009716105363638451029773238890715136]) (by decide +kernel)
def t392 := verified Packed.check 4 36 38 (1690137770961855554677718908928,[4323594626749314068675191392256,17801979952437882014985727243212800,9114706254334894882890617610312901632,15610251784241870791447457479236978771185070164597786696273920,389274480938919967342379158403860687872,143067609828242377665114247079943168,48658588648347293670177208615346137088,2225269728533551987109214542648320,83637312259256737911548121710343175803609368204535707648,84014449993974646635842253681510604023161851347905591296,1471645300854702819142372742108831744]) (by decide +kernel)
def t393 := verified Packed.check 4 36 39 (15344973356885376723505056092079473632602684114767708160,[481846226613382085409182137343393203332615793227805253170661221376,1576390817112515285043187398235136,543318121290235770099206472704]) (by decide +kernel)
def t394 := verified Packed.check 4 36 41 (59355553258302628606044477165823769983320064,[6408211558834545763301389363777135616,176304056647995097234392525388958902229583771355828877853250560,298667989354117093367116337347227095693312,17813589320890435209385299042129920]) (by decide +kernel)
def t395 := verified Packed.check 4 36 42 (428910732058590795007945804349440,[297139381702202179189838510265980861577216,75570913769005151296249250208029108224,415811093079583282857171778520034077696,1181608269668633441222182965619220480,1186070382725372995813215582934032384,4669720376777642744261561355191510659072]) (by decide +kernel)
def t396 := verified Packed.check 4 36 46 (1597816144071193201213440,[143157613367809795696410436921744384,2965600359214129396733799920063488,18532349691398472388570192422393856,583382728669563435348378354783271283712]) (by decide +kernel)
def t397 := verified Packed.check 4 36 50 (5629499534213120,[329999325135099653965120621359014594072752609579405916817408,51650652783217720641437514953434359808]) (by decide +kernel)
def t398 := verified Packed.check 4 36 51 (2251799813685248,[43214233622284950271868896772610972862274039510672043459584]) (by decide +kernel)
def t399 := verified Packed.check 4 38 38 (1839796196375331554554875531125577510556719382528,[1060401994397205319098841088,100878890630267198484998545054391296,48658588667887757906941924310634227712,7522407005949670093440264837572639583229089849823052075025619968,279604712931493864599037432582144,23724802873645722997988647525177344]) (by decide +kernel)
def t400 := verified Packed.check 4 38 42 (1756351784866614111307819685848809472,[37160710886324487106424893055786801198080,17792036784193768454146631292704768,1138779247877699729593939246622990336,9114706274142013580703784236130526208,2487345278043115476130441041416719612279808]) (by decide +kernel)
def t401 := verified Packed.check 4 38 47 (3099043815614434816125042688,[846066228577934753573618843931648,72917639915443580586294336283916658688]) (by decide +kernel)
def t402 := verified Packed.check 4 38 48 (388927220126142515118080,[2225267610580394684974806866351104,78250902055886386637273528841657209052849278976]) (by decide +kernel)
def t403 := verified Packed.check 4 38 50 (5629499534213120,[1577522594180045333663584451056640,19116304153005926115496171836425345740079104]) (by decide +kernel)
def t404 := verified Packed.check 4 38 51 (2251799813685248,[80906701060535271558455860756425252226664760025368803328]) (by decide +kernel)
def t405 := verified Packed.check 4 50 50 (5629499534213120,[23384021576319880200319335156736,149082617546018199745262491290328064]) (by decide +kernel)
def t406 := verified Packed.check 4 50 51 (2251799813685248,[204896731348288386835225284268816605269586282655580251317048066564596799927269233616504823721479841789034801079346371493989811067302943020934663945712459549910571320253471085219304532071529333964122456777869201762179415520442347172298414561421850716550508891295019787015225938255801820406928417973119893104863730668312945345255634685858453755049813940640506029872994483261966201283413654529770320833021957504881553299616605361839277783128964118787746268784596416635325674475509582704585342803364210945093848270182011275147411765517864438841339355250108379905785518536717786719856273686959112743288596854]) (by decide +kernel)
def t407 := verified Packed.check 4 51 51 (2251799813685248,[17244590248707569228952438774716416]) (by decide +kernel)
def t408 := verified Packed.check 10 10 10 (3312420307446770454602329298127889530941151888173012487232882646342591373823981343410121249289323730733079294473934207297182988607186133661277070472192,[21052060429453312,1392423494203668580805632,93037990236916736,8522591028426790650397080576,259034785657074545076224,63251447849921026048,2072441673591892019784704,337317440399994788864]) (by decide +kernel)
def t409 := verified Packed.check 10 10 12 (813467828525205871166556783034822886852788484008722434121798423539560107032744036511961542934757523305031466307584,[505685146786568608768,8455401235321836144239328256,1060486851761888332237256704,95696576477227347373676772996439040,8483896123770017874757827584,1061015922828032224370112512,11734387608843150135668736,259058131754347127646208,1060411441476547132083156992,67909239528443326875994963968,339952609934816844800,2061816601207036294736896,2225270082229214439778280061031424,204083341708574742738709267456,300031859695205389389207374757027575265280,9103592763954535498079496099651937280]) (by decide +kernel)
def t410 := verified Packed.check 10 10 14 (179565943921859693351964218650389418469069842177587048641175967216616531536506173065691383674312227153987957514967498960820077543424,[90187937238308177904730652672,607267303089857819128833640422941158400,189147956988879721813306860435954688,266591448551548067634863984889856,278116669711524414523966374301696,2698541776478149812224,2754747862036352387076303915137718618522162324155430656330752,9114696095760248059077659035668866048,543273917387346801070928053248]) (by decide +kernel)
def t411 := verified Packed.check 10 10 20 (2771772231369859699912141829413314290453993904472054327205348775101044335460795305120975724617341356851768328192,[2760750250385822850493440,1574965324313460625145959073993728,12152931710335849629128217473960928256,1496995593348782492263659520,286417538640889697581101265345576803792896,5794929969795766767766183626752,580303706615156547088255852649636719616,1092537575425494915359245090365136896]) (by decide +kernel)
def t412 := verified Packed.check 10 10 22 (603116799099962959971904383579819871315381963967237018612540212428733939712,[2862503766016639639552,186752626112528687804321907712,17792017320409984347796895440066560,278000299108454151786294691254272,278160921838017208164647353470976,765411620153348219661380645051981824,543240143061465152969839232000,4546777606530609526582666348544,8488730683390874331982609408,70651687897772534105696649216,1139428126837713771843327481579855872,369735942196721079411948089353918888106142877214015371663778212016128,1139257152462940656769318033548140544,807031124660116987081036712371052544,3305599404208030073373786813077556064256,370877998791860162838341425057792]) (by decide +kernel)
def t413 := verified Packed.check 10 10 24 (12110452800563859632743528395808099968170119153021881815366231634718540530519724453806512309510074269696,[4624152766533291511987504702841919926272,8532253214561529174348282880,371987149610958688497850661490688,199116793111047665710182933394616820463616,2226716345045904161001594316674048,75960996479668139206399301618793474048]) (by decide +kernel)
def t414 := verified Packed.check 10 10 47 (149333311931606368256,[36218240481711382970561143786496,371014520433078920883265817825280,17896303527382784761690040110962688,143148878158924532110255382482672640]) (by decide +kernel)
def t415 := verified Packed.check 10 10 51 (2251799813685248,[2403357427076797046607358298487565114964992]) (by decide +kernel)
def t416 := verified Packed.check 10 12 13 (101133723909180402211243894747022872395534641159905408711962272289936379755867210180373229745282213373654537215127998208368548344352065996103213056,[278161274230432171631425918881792,70700044930885881968676847616,11307937264570148731998977024,100138443678038017850024496467041280,51317764823991818622433220337840711680,721890450133601876518042354688]) (by decide +kernel)
def t417 := verified Packed.check 10 12 14 (54235019810523585986994525751816539453492085691396109120689650699832029061317517369269648427457956117110977730965290870092021760,[1061015756807968905216669696,17721030980733590949141292231186432,1493815840085085494471947940025344,4326346216273586828215130802176,4345925980047391395636141115392,17800893007224019458582558394046464,56483405407697703019932150875608863298488209212531849216,51603190318120902452554888330917996544,46179010612562465377619164810240,143249045183278052246057818043735040]) (by decide +kernel)
def t418 := verified Packed.check 10 12 20 (143788451958034260186160681511632397787310269779904642884864318636032,[1021725983241590484178581504,807112412793466543085901440779051008,37333462981233495094166164279760931288064,1065938995115666822222067712,34769496854603331685032683129856,185620266462119825372103866077184,211387929359465556048057145310324892661760,17892164159936253146621503001876480,347701280001104871053529034280960,370878032707896855297520923070464,712239606384102820960811008,3881510177047312374309523586615933440710048455795842235075589629952,36196256609413187625688079813632,5616661154670347689085771991040,5376876910570284520412877018055636629830088048220658778112,90215453086556723006285119006014589782897849304626386281474088960,6077212594567373223908143496827003904,3284285675911017164155152065490127450112,4524538131447541129845716305920,2317828426702427874241506791674880]) (by decide +kernel)
def t419 := verified Packed.check 10 12 23 (326415152148507265693524183981710994704987346770555506219374182437709171633570933854326226944,[23734768029901450714181105386543104,22085832809013577218273280,370858545362160943628764771012608,142427426428785775870315965958872064,2236840179398140058012622679987200,5772337554610692358603707271168,116293773141900485320263161999272835718890475786120192,370856059196786655951478120009728,90507710263340502264928550912,189159544504854110674457352753929216]) (by decide +kernel)
def t420 := verified Packed.check 10 12 24 (39845599627503328331729026364954955407892301358690232268094175824436174278224253110190080,[199302551981902552482558317679000517900288,70733905645180936618410000384,38840843793424249308670676327196301227008,276890804349095934679864587603968,14693770459677610644803816670223166412320378755387513134698496,69926249274787161883819087466272417792,2225270392328295619312862422651904,3811042763551701662098249940345796624692724631524409917440,9119899959969875805997363219518481408,148270028127520201445466538426784768]) (by decide +kernel)
def t421 := verified Packed.check 10 12 36 (30818373778199935555977014636755927340737315012083712,[2072296693149579277773824,580682744424518165177455301434807446528,3078270553563174545865281914880,1403904291850438278733225892550942313394552212761170160093550592,583294388632052786752809370854293007360,38841139826601269468357229954602688869376,23736231193963599702199520635148288]) (by decide +kernel)
def t422 := verified Packed.check 10 12 37 (280451454579668274865843438211740144552477282939393619787776,[142417265141309378290512528363510784,11276226807028212981168248421951667273385475931352764336965737472,95686611055130882577067996873776128,46354493374620920202572845042688]) (by decide +kernel)
def t423 := verified Packed.check 10 12 38 (116151385534920271908855971075336504868864,[278336714840816668645908455641088,44911049837856638317186699774976,34792438121899967880362434251776,17813411061747788893547847064246272,2294990870077800071432333322114048,24807218525169181056545614744576,1181606846036974207818140658901999616,72918299094340895065412371830007949312]) (by decide +kernel)
def t424 := verified Packed.check 10 12 46 (1587300858186231856496640,[34588757609178378508957004090368,724366320601450500531698287616,73343429806129533612068024660357572608,107541860560811974949343414001622016]) (by decide +kernel)
def t425 := verified Packed.check 10 12 50 (5629499534213120,[34770193821907560380972979735552,17800915290155375631465350565222400]) (by decide +kernel)
def t426 := verified Packed.check 10 12 51 (2251799813685248,[1508062347839728043492605981809205248]) (by decide +kernel)
def t427 := verified Packed.check 10 14 14 (179565943921867258537182108901391462043503743518599095995444404772963677447288275735929897647050993994430459806751151057830599671808,[45582128370706826609149624320,278136128497840446272773324558336,583335277972285331095535070158708042752,1306819853345946253989032897586012197256266173096439808,7005693901101206042155511677713289342612305973739566080,754367828273059261620495197181861888,4368861797438201649493438646272,60538420630873713006498080753335242867265425328738886679654359040,195082005276013054491434783630187520]) (by decide +kernel)
def t428 := verified Packed.check 10 14 20 (676699925111496834357379014321415206289518522056443845807220328899021997700525581553319291614745935744073728,[117548621214777715133179976009851032211132385845175322993021952,90198298302657214597287919616,36059778642100163066690105789440,12621433630504265131852442068342784,17802163442594341574731233000445952,2740427845711612729454931374759474891849117768364544559729664,2226537732830805422961124465464320,22345420409656132104861129443137536,14764737823086701888322925418334413824]) (by decide +kernel)
def t429 := verified Packed.check 10 14 22 (2470266785680194785664299945578587550766254128743626392348328298110012232826880,[11224794028757471450065517248941112540944763856918067172462353408,724018754591994621972734821376,14704779859672322943382811039613355652684019192534286633848832,189879552632341861937816119145683968,1140068627463536657831546568491425792,23734767943387696743505421951850496,344319340686911231499839632451713213671021242418663506626560,6502250770221497627258740407282983936,7523124143751229745573249003163155173229982377105188380543605760,34769883721804604726527704452096,1186079114879314558667934998951387136,278337062944008791223264115707904,1186080362683573293705666860639608832,18532329570575330585904847064946688,72876112788812810344312962235232446464]) (by decide +kernel)
def t430 := verified Packed.check 10 14 23 (347674158443182301960206274184914879702846526415873158569045301887408991214406595806784126976,[1145272316117649708331165769294700544,46381766135306773064656395455488,2306558216258954929088418302678016,4547086402074924372280721295360,2306399720654610197505674869756928,17803586455283405136531062878656512,2316538797736204147271147779806208,189878284977586082636540884229053440,2316540930811583447362521002169344,38865113401683653006234778897313935160320]) (by decide +kernel)
def t431 := verified Packed.check 10 14 24 (42438860422559788913730062201343455037967960062266915665861682533109744233406112152420352,[2315114780523049206137963627697152,148177509436446963588043072145218560,583340551537475832712073724138398968832,9114704969353296030505690934215468032,1430117027581299416300487786210025472,1471564151679970228956923478638092288,142417285257758465608932347926043648,1139338299432517181460324853060231168,142417265455638395055814934243073024,40243853989443314162584479757175439756304094370816]) (by decide +kernel)
def t432 := verified Packed.check 10 14 46 (20524243966384600774627249094656,[73286303133962264842449178566750136320,413532406665980755927846529997585280000]) (by decide +kernel)
def t433 := verified Packed.check 10 14 47 (149333311931606368256,[1518374685118971233371231343333367808,9109512689787226518485226545014400000,1139338123336150908450835291907055616,84073552960415317488220527416033970161854614142330386432]) (by decide +kernel)
def t434 := verified Packed.check 10 14 49 (11821949021847552,[2226560015835299977231090254631936,607262110776055670807482798275624725504,1692446001882317827400790491532028797025280]) (by decide +kernel)
def t435 := verified Packed.check 10 14 51 (2251799813685248,[383400686889314316243001082671358870955575610846304946028387196268544]) (by decide +kernel)
def t436 := verified Packed.check 10 20 27 (4643841061229094427104405030227183518913387445623340221191191684075281135725596094788569890309593291030528,[8802373742089097207169170432,16590036753591546367193088]) (by decide +kernel)
def t437 := verified Packed.check 10 20 31 (18663169335368879612790031625011938230107418431997515872868943485647829312995328,[72953996132535309152805688902704719872,279782976909894119886855719899136,4091665435608085904191158673539006786753073947076695689182202357760,4527366404086887768047105624064,1518375952813699778594905500932136960]) (by decide +kernel)
def t438 := verified Packed.check 10 20 34 (39641910883519264253398788498532462555662487594529341048331664621568,[777746554984534588526826253175090342912,72954097527518054984227030916678313984,148826526740944984079685023999220736,511515941319717974428215910711947700929347388551431214134182601728,12178393351922552840562235105026181784227508783599063165513450850171028480]) (by decide +kernel)
def t439 := verified Packed.check 10 20 47 (185825979712189497344,[60648480387245659118763064513073667322486811529537446672000409600,100878910433766194867469750689356800,229762191293667915923525565482484663576285952222047818008576,3284659696220924074747284967973129056256]) (by decide +kernel)
def t440 := verified Packed.check 10 20 51 (2251799813685248,[790297382747400427679067557894298711376230024865678723455847364618892002505634653234106464269145831434914079682905152775901080493346015520710656976802053803240548416509124748813519781081997244915692325216409524680537828823396032023208098872754815056254088533083626027128474670550849717576954439475186245168887274716795361504144285713988063360495692983149653204135170266783697073226034369770157061584757367586652429667373650415646262523841143965194897544213138651953996236115260739587531220684290790558746352131266570894824644267074295456211428659131906085719077733044995918542432130653186539336425290495193267083314418674055275970675791000075631845394995028842895313290219478573889227145137943323587334043979627905456974710711303566810]) (by decide +kernel)
def t441 := verified Packed.check 10 22 33 (1401498575933803827538053899806266579766776776912452158610378006346550214656,[276732658792396464474877424848896,143158863654091246237967668933319680,1476929027361554351719719337294323712,18532488335770264272399905352603648]) (by decide +kernel)
def t442 := verified Packed.check 10 22 34 (8297730177533786028458643279456872626655757789118673371803942912,[13950657584666325640354730345535806197994040590534226944,17802002201585425987577896637847552,413152616986390845788260943079375137792,183955503841622850878382495546760192,278159074600693039175277176180736,3086263856041205494158708123273055147686912]) (by decide +kernel)
def t443 := verified Packed.check 10 22 38 (473862712063838421819566249600164989788749824,[2225270082920190305536926529377280,23736214210369366132607265355880448,1180967927812851682384553319239802880,278158765720185615199135783473152,148257351926101257760191903214885888,17802163443814203687981559763458048,25387200119496088170695845579476906430201856]) (by decide +kernel)
def t444 := verified Packed.check 10 22 41 (4529961536596139645004989773637933073855435978630496256,[4524837340716698698707097634816]) (by decide +kernel)
def t445 := verified Packed.check 10 22 42 (7230565035739329172458759998339547136000,[2226696189155667930939295191553024,189796993787401344582705374281620480,148258641511443292972109015382514688,4666729603487426871087728790264938262528]) (by decide +kernel)
def t446 := verified Packed.check 10 22 50 (5629499534213120,[3340976682457001235039518899327020147211458615296,6027900680556534103311628704325260570624]) (by decide +kernel)
def t447 := verified Packed.check 10 22 51 (2251799813685248,[90260434573943081172658371050380042773640600914989962802516779008]) (by decide +kernel)
def t448 := verified Packed.check 10 24 24 (12110452800565387502979577847359557847876453752187663244620973545402651803314399701725254196644653563904,[11661019166981582485685812224,1134064855609856789593232537981050880,583709204498649286838328518860777745408,18451197765161173829767324156319744,2225287413314222744365118204957696,14163167922557171428262690059153070063781180418188001998035803136]) (by decide +kernel)
def t449 := verified Packed.check 10 24 34 (35623048721677598842209923068003875760367901790626183815097363726336,[5836403426550410499272094118397362860032,37333831647029366263701233550792023372800,142407124250903694580414543206571008,96843674255276769335704449181645301760,87950914715901344233490316507622185719546372906618968622012801768557492743082830039414059945653335643606426149888]) (by decide +kernel)
def t450 := verified Packed.check 10 24 42 (105322805485716442554288296065444928630420406272,[9109512692345314859883011595175224320,444032603255734018505545486186659905270228227072]) (by decide +kernel)
def t451 := verified Packed.check 10 24 47 (47991483529166848,[75243799208043282784223253525264885760,3135126716335210645100796870661029261312,4666771060908178340838390121225762664448,1139338262299227261379471929497640960,227179093804986737328423388757852150859215212421120]) (by decide +kernel)
def t452 := verified Packed.check 10 24 48 (98727066606285881344,[17802160662735532506153499987564544,96510787801047995559566789837517514752,1938506644173369848726664622406581186553275921673645967330304]) (by decide +kernel)
def t453 := verified Packed.check 10 24 51 (2251799813685248,[17345257966355515646961762574005778924144027590069543692074362917180593114965662720]) (by decide +kernel)
def t454 := verified Packed.check 10 47 47 (149333311931606368256,[142508578393641412402340028509084672,72963732778145978595412500040051353600,9113977496060968291107883043952813056,20419083358121035580219800889776486236482982459516928]) (by decide +kernel)
def t455 := verified Packed.check 10 47 48 (305833834424520075640832,[298497894333401388788342335502261476947968,655289684945274618261658110173545868282373675777063720198692755483514081122580793511972530497848195497984]) (by decide +kernel)
def t456 := verified Packed.check 10 47 49 (204383952000645985206272,[14536906828114800522897873885056060582413224106043392]) (by decide +kernel)
def t457 := verified Packed.check 10 47 51 (2251799813685248,[610282010387418042666507402025077404903839832585140546564688711123523496534938609774988488415232]) (by decide +kernel)
def t458 := verified Packed.check 10 51 51 (2251799813685248,[515400501755055826982037136089368510307941566200901632518711071938969534609509474121491288010214356713060119174700246795773251993359950937213374395023303253658717022089096224822485795646960397814938780558123618786534284179767128491727879097132250624867672102227422587888476130292007150381174811625884025572409362729215116380544124966974349838294774314011089713984631025353765243833648611854653754008935168745326471545990482221946621813171102957214586558965757132863210180105258195237515378412500210822644926161159180390115096075384810480251115816046070383350408250317234670147386453418833425485337402738710164301052129691554436921519834619700904236272594869755635766009156660251135066859595673412803069152117117027528238425390797020756184647668152055143260050329171197385323195710216249379420349215801896272445896065211320236355415226366107815203900721155686466486707514582498891932894653360928277978878614962656658577838376893944962986874093320253723129208089464631455200799156396554746053167379344996349011242214645743070574670498681871861507445107003043910557992207191845060802525513542660000726953998228043999450426715000215764496597983036960989383536109]) (by decide +kernel)
def t459 := verified Packed.check 14 14 14 (207021952319779447550233872199082698169226951266751166097960455200647780151338433513845314210867127302081620537052432238970577518354367114899652034560,[57006978809990144,362185292089741157912741430272,759548874771135398200520592713605120,32360289252351625143296]) (by decide +kernel)
def t460 := verified Packed.check 14 14 24 (2737367712603867653330376538843261379981689186240087608040641724625313389578937756088505844132478976,[5697841609719823756553370624,4475284993586563531029786605370860662784,11937827578750171937441386618443776,774709213496926289899178957383777152000,100796352133880927000910197197921280,211555376956692215117292348579787026233344,580308819344657592077130091663173381120]) (by decide +kernel)
def t461 := verified Packed.check 14 14 46 (5010771323744182375553171456,[583341201524977103213794454593457122304,19799381127099390266583252978013580260835328,517427840457117125545899903031351053641005757199540882074189250137170447360]) (by decide +kernel)
def t462 := verified Packed.check 14 14 51 (2251799813685248,[199861881084109862998109921234944]) (by decide +kernel)
def t463 := verified Packed.check 14 24 34 (566074375323629088223206528068628298611844606579356654308083851745006977024,[37333462334595482261711793951905228813312,26441810985167645536930238544369856836608,1728794189459557734868499117270654002038084018214790282119387809849719547351089622168816758290101080779340726017565097747466513309621913464572221798557473984254260790476348777368406024817119357276584504828942171795196089853209258256282846048606125386911682096631664375080397614077436493969191943223160075074532384025619420598520023250881009529480704671267109873387121891967648394357975610335389971111059012119589789008436522958789220883292796699716322868382775120131540564846402193725126419583711090309656235242478575825730063108387264344804294159755319730585405081374772780566591447711522079989095622449921686915520134421600648087701255401618935297773502415310741694]) (by decide +kernel)
def t464 := verified Packed.check 14 24 38 (101678239872235559348269761295135183009434417706405325701120,[37142416868910608331816517726059645662208,865835262929860363727161816039376131226634240,55407892359774978434947378364442747818928803840]) (by decide +kernel)
def t465 := verified Packed.check 14 24 42 (25713489124864509044544094267291407730343936,[146547778093159091704227019642719526101222400,37163315947567677635094469018986029020160,545198645854720471272515095422083344603736113265467235884661458964385696768]) (by decide +kernel)
def t466 := verified Packed.check 14 24 50 (28249954562588278784,[138762874275468692002142774089538424905001068732550238244075905318383274203815927808]) (by decide +kernel)
def t467 := verified Packed.check 14 24 51 (2251799813685248,[52248068263624521400443916222041714572512235520]) (by decide +kernel)
def t468 := verified Packed.check 14 46 51 (2251799813685248,[910725433815025620989357315004901678932939108770721092803304841374628522162411873296648809814016266785767094115112627046352903001287958305753079989320828997772993360168416375543365196303542990509415410598788592112784406466382411589089951272692170887144956835696669507715611734471348817052540970166913736088639554919826529488868048624502976667409477229364860119368161903290569218288626016179948226071510426526101469921629467762478046570909154746202332308221038719203008805713517374949663370079587890999505708031162665747440736900363430492995197414407671664048015790086074363628159323242409751997499858301296962483500805939014807927347612400984392999095087424724527036704990282630838889987491011278437701772091656830752714304533570088578505273548166587078322248786199766993825891995340586322631479685979228346239126975128659640926862049384181442863328]) (by decide +kernel)
def t469 := verified Packed.check 14 51 51 (2251799813685248,[71157163668945902086483068843338553883170650747979015112907702198762294642284068527183741161174972095967464578824201357421190281348222818106485586386798580397016550609642212249556227041216458623664453393737322036325355035596717678643764631152015436030530822725774829711636496858459373382634844579086783503600018603990719825279347745121412949139002065525281230911341339449784040347240256272846615182921058648126741475607344701950637791672069631159555636930276674013296789241156177159067448194766702694387170476855860235238511461070343722290898001517362026396760485267695764496094445067015699354069246667332323863168709954008667508157648597845297628688402336951007556032246287443452585938461214601425122397386256999404940471373663177591027]) (by decide +kernel)
def t470 := verified Packed.check 51 51 51 (2251799813685248,[75866313850880]) (by decide +kernel)

def tree29 : SearchTree Packed.check :=
(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[(18466975236743028379411632368548071761947971253181762675148640836395603719720240499443700682128697381212508449730376350517436159932143993723154060020587941604702949251888064485480688149394097717,[t0,t1,t2,t3,t4,t5,t6]),(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]),(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947800488,[t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30]),(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242789746711535129580687342815330972343995139874596330418849085540176038474448,[t31,t32,t33,t34,t35,t36,t37,t38,t39,t40]),(3312420307446770454602329298127889530941151888173012487232882646342591373823977423218196272148658840025562624241591969953673207435101149631835342812160,[t41,t42,t43,t44,t45,t46,t47,t48]),(207021952319779447547461202504961883309648537082608082394524018125271963576167953933230692903061501679041646109170221177928172583348391116711991656448,[t49,t50,t51,t52]),(2251799813685248,[t53])]),(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[(8008788024698110231604736539771139319490105487702050135422785197373452279067494641573491469234521450705307959415547695268571628995642858559474114333163000491054038258626430634,[t54,t55,t56,t57,t58,t59,t60,t61,t62,t63,t64]),(17600270186546992848492475317484488498651139241130781888211609512895174803768097366043273137091231381795046859164831710712922391738134663447414492829121621852684,[t65,t66,t67,t68,t69,t70,t71,t72,t73,t74,t75,t76,t77,t78]),(31438180330729458835403531738771277422157542071856826975854398302692906402722228265368448894439837592513445439282916177684141544165613680229115304,[t79,t80,t81,t82,t83,t84,t85,t86,t87,t88,t89,t90,t91,t92,t93,t94,t95]),(64385393317333931694906433001003576160578646163162781646549807723915072312775123487474583335812787389467536259651412331897121882451176817105092752080,[t96,t97,t98,t99,t100,t101,t102,t103,t104,t105,t106,t107,t108,t109,t110]),(167233817205922486367613047451040932425411762985361252422879746895888775522990411058236505319859377083007446286735751599360,[t111,t112,t113,t114,t115,t116,t117,t118,t119,t120,t121,t122,t123,t124,t125,t126,t127,t128]),(197435635772154954350133496411316962894269936571896820499472775837337456573485216105587556962981137597072188300943970424995637873385516602446848,[t129,t130,t131,t132,t133,t134,t135,t136,t137,t138]),(350714734221034754130812437688045393517817129568276321241147106962206937365590386531602803604543251993751452685524690881627662336,[t139,t140,t141,t142,t143,t144,t145,t146,t147,t148,t149,t150,t151]),(13647725468819567246219596431580065730981108366777613709949137610925680984890955471448408545556776759276520721256706560000,[t152,t153,t154,t155,t156,t157,t158,t159,t160,t161,t162,t163,t164,t165]),(12339677705916291091012927096848098337859736677606350299997985705808733872407942373428474029835663612864688459656164961676504171404110341029888,[t166,t167,t168,t169,t170,t171]),(611658444491840878018560,[t172,t173,t174]),(2251799813685248,[t175])]),(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947802536,[(8797560637018608255041736776525417980315938905959602715707442853911834764462544595564042239561730343561532807744523208197608812094016291499459507571446947805608,[t176,t177,t178,t179,t180,t181,t182,t183,t184,t185,t186,t187,t188]),(4398780318509304127520868388262708990157969452979801357853721426955917382231272297782021119780865171780766403872261604098804406047008145749729753785723473902800,[t189,t190,t191,t192,t193,t194,t195,t196,t197,t198,t199,t200]),(669903612527972536406601779048126791757476248909977958534726288325313283274987304377170617135513652641401641478670395652288,[t201,t202,t203,t204,t205,t206,t207,t208,t209,t210,t211,t212,t213,t214,t215,t216,t217,t218,t219,t220]),(92480583898716334533340409605407128107287419874203481971141758467172019624787102983998715436944381568,[t221,t222,t223,t224,t225,t226,t227,t228,t229,t230,t231,t232,t233,t234,t235,t236,t237,t238,t239,t240,t241,t242,t243,t244,t245]),(41629354946222248029143998988774846349598392871661111748731067305674736290954464385885067513598203972580582432490474780918679993246123232517091637595227648,[t246,t247,t248,t249,t250,t251,t252,t253]),(794402166719941666403384961780935759972163695263848778230758936792869827789366199928321358738359304705358083072,[t254,t255,t256,t257,t258,t259,t260,t261,t262,t263,t264,t265,t266,t267,t268,t269,t270,t271,t272]),(26474196044369995320789691432250193874559144398018823542862112310231295872415653970581155326485515969374075704248999548985344,[t273,t274,t275,t276,t277,t278,t279,t280,t281,t282,t283,t284]),(54219153498869750416977288053248397055097127727142550615781606011353693946707259331749003637370281509716875280264105063478935552,[t285,t286,t287,t288,t289,t290,t291,t292,t293,t294]),(59935455811938812376486792229741537837760705147699200,[t295,t296,t297,t298,t299,t300,t301,t302]),(1836395515985809212395180954140033989386174464,[t303,t304,t305,t306,t307,t308,t309,t310,t311]),(1839796196375331554554720786259339472603365507072,[t312,t313,t314,t315,t316,t317]),(5629499534213120,[t318,t319]),(2251799813685248,[t320])]),(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242796814099794243118005676005333944018058449810183832894681589979379735213776,[(73799287540179393357109153457455333473022127634043971017805180783867648399848617294705289242807415182182913423983175790338401529153414713565086608430346638185280322768,[t321,t322,t323,t324,t325,t326,t327,t328,t329,t330]),(23017712858239183432420191996056980645278102820520887839899947909349497284963633976921163596873346694129817025623085637144505497973120,[t331,t332,t333,t334,t335,t336,t337,t338,t339,t340,t341,t342,t343,t344,t345,t346]),(794402166719941666403384961780935759972163695263848778230758936792869812476659688486090502886501970275788567552,[t347,t348,t349,t350,t351,t352,t353,t354,t355,t356,t357,t358,t359,t360,t361,t362,t363,t364,t365]),(108438306997739500833954576106496794110194316562689800334930165279539615189950042233439178981768563285279917873834331919095341056,[t366,t367,t368,t369,t370,t371,t372,t373,t374,t375,t376]),(54219153498869750416977288053248397055097127727142550615781606011353693946707259315692467094428232847811158123957284779173036032,[t377,t378,t379,t380,t381,t382,t383,t384,t385,t386]),(60508250665448056068296744412955704304208721417010634584199252966113280,[t387,t388,t389]),(1836395515985809212395180954140033989386174464,[t390,t391,t392,t393,t394,t395,t396,t397,t398]),(1839796196375331554554720786259339472603365507072,[t399,t400,t401,t402,t403,t404]),(5629499534213120,[t405,t406]),(2251799813685248,[t407])]),(3312420307446770454602329298127889530941151888173012487232882646342591373823977533646137820822787845923203143816455982044287107007445688817301882123264,[(3312420307446770454602329298127889530941151888173012487232882646342591373823981343410121249251661120320759209890917476885517841307882498037457625887744,[t408,t409,t410,t411,t412,t413,t414,t415]),(888586564575618427885667535368452280871134319449153625363827179856272332432030709457399231824845322925643861124242841400114806272000,[t416,t417,t418,t419,t420,t421,t422,t423,t424,t425,t426]),(179565943921862215080370182067390099660547809291257731092598779735398913506766873955736634387266873063649298328715835954763641602048,[t427,t428,t429,t430,t431,t432,t433,t434,t435]),(190471560584359337667373184121247242943358552906536409881167354130258064712440071426846270069055729247270280797485303595008,[t436,t437,t438,t439,t440]),(185045566415339229837255323463523148518502593585130101169628719006719506125745158263618495039080726710452224,[t441,t442,t443,t444,t445,t446,t447]),(12110452800564368922822211546325252594036815408286761047131692087054970637743475068987229040887877074944,[t448,t449,t450,t451,t452,t453]),(149333311931606368256,[t454,t455,t456,t457]),(2251799813685248,[t458])]),(207021952319779447548154369928492087024543140628643853320383127394115917719960573828384348230012908084801639716140773943188773817099885116258906750976,[(207021952319779447549194121063787392596885045947697509709171791297381848935649503671114831220440017693441630126596603091079675667727126115579279392768,[t459,t460,t461,t462]),(45925409385780379119765292408704127837452189815284581533482622763348965697825770526321674997672398337081344,[t463,t464,t465,t466,t467]),(84067308196508393738624153669337088,[t468]),(2251799813685248,[t469])]),(2251799813685248,[(2251799813685248,[t470])])])

theorem scan_pass : scan Packed.check tree29 = true := by decide +kernel

theorem table (A : Matrix) (hm : Minimal A) (hn : ∀ j, ren (A j) = A j) :
    ∃ n, Packed.check A n = true :=
  scan_sound Packed.check tree29 scan_pass A hm hn

end Shapes

/-- Every quinary code of length five and covering radius at most two
contains at least 29 words. -/
theorem lower_5_2 : LeapsInBounds.CoveringCode.LowerBound 5 5 2 29 := by
  intro C cov
  by_contra low
  have len : C.card ≤ 28 := by omega
  obtain ⟨⟨i,a⟩,_,hm⟩ := Finset.exists_min_image (Finset.univ : Finset (Symbol × Symbol))
    (fun z => (lay C z.1 z.2).card) Finset.univ_nonempty
  have mn (k b : Symbol) : (lay C i a).card ≤ (lay C k b).card :=
    hm (k,b) (Finset.mem_univ _)
  have hi : (lay C i a).card ≤ 5 := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun b _ => mn i b)
    rw [Finset.sum_const,Finset.card_fin,smul_eq_mul,lay_sum] at le
    omega
  obtain ⟨D,A,dCov,dLen,dMin,least,ren,rows⟩ :=
    Shapes.normalize C cov i a (Shapes.noEmpty C cov len i a) hi mn
  obtain ⟨n,ok⟩ := Shapes.table A least ren
  exact Shapes.refute D A a dCov (dLen.trans_le len) dMin rows (Packed.sound _ n ok)

end LeapsInBounds.Proofs.K552Lower29
