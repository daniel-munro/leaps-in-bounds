module

public import LeapsInBounds.Proofs.BookRamseyGen.Filter
public import LeapsInBounds.Proofs.BookRamseyGen.StreamB

/-!
# Book Ramsey cells: a merged leaf check with one pass over the vertex states

The rows `size`, `red`, `rho` and `wedge` of a class `a` have one variable for every vertex state of the class,
followed by a few pair or triple variables (`row_split`). `fleafOk` adds up, state by state, the coefficients of
all rows of the class (`sumC`), so the states of a class are listed once per leaf; only the pair and triple
variables go through the sorted merge. The box is `[0, 0]` on the variables of `zero` (`zeroKey` in `Filter.lean`)
and `[0, upper]` elsewhere. Rows are given by their tag numbers (`tagOf`).

`hB_of_flat` closes every histogram listed in a table of supports, each with its leaves.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The class of the state variables of a row, if it has any. -/
def sCls : Tag → Option ℕ
  | .size a => some a
  | .red a _ => some a
  | .rho a => some a
  | .wedge a _ _ _ _ => some a
  | _ => none

namespace Prof
variable (p : Prof)

/-- The coefficient of the variable of state `s` in a row. -/
def sF : Tag → List ℕ → ℤ
  | .size _, _ => 1
  | .red _ b, s => (s.getD b 0 : ℤ)
  | .rho a, s => p.rho a s
  | .wedge a b e1 c e2, s => p.q a s b e1 * (p.q a s c e2 - (if b = c ∧ e1 = e2 then 1 else 0))
  | _, _ => 0

/-- The pair and triple variables of a row. -/
def rest : Tag → List (ℕ × ℤ)
  | .size _ => []
  | .red a b => (p.tvals a b 1).map (fun t => (keyP a b 1 t, -1))
  | .rho a => (List.range p.k).flatMap (fun b => bits.flatMap (fun e =>
      (p.tvals a b e).map (fun t => (keyP a b e t, -(t : Int)))))
  | .wedge a b e1 c e2 => [(keyY a b c e1 e2 0, -1), (keyY a b c e1 e2 1, -1)]
  | t => (p.row t).1

/-- The range conditions of `tagOk`, with the class of the state variables in range, and without the bound on
the number of states (which `sClass` checks). -/
def tagOk' : Tag → Bool
  | .size a => decide (a < p.k)
  | .red a b => decide (a < p.k) && decide (b < p.k)
  | .rho a => decide (a < p.k)
  | .wedge a b e1 c e2 => decide (a < p.k) && decide (b < p.k) && decide (c < p.k) && decide (e1 < 2) &&
      decide (e2 < 2)
  | t => p.tagOk t

end Prof

theorem row_split (p : Prof) (tag : Tag) :
    (p.row tag).1 = (match sCls tag with
      | some a => (p.idxStates a).map (fun x => (keyS a x.1, p.sF tag x.2))
      | none => []) ++ p.rest tag := by
  cases tag <;> simp [Prof.row, sCls, Prof.sF, Prof.rest]

theorem tagOk_of' (p : Prof) (tag : Tag) (h : p.tagOk' tag = true)
    (hl : ∀ a, sCls tag = some a → (p.states a).length ≤ 1000000) : p.tagOk tag = true := by
  cases tag <;> simp_all [Prof.tagOk, Prof.tagOk', sCls]

theorem sCls_lt (p : Prof) (tag : Tag) (h : p.tagOk' tag = true) {a : ℕ} (ha : sCls tag = some a) :
    a < p.k := by
  cases tag <;> simp_all [Prof.tagOk', sCls]

/-! ## The check -/

/-- `k l`, with the entries of `l` evaluated first. -/
def forceRows {α : Type} : List (ℕ × ℤ) → (List (ℕ × ℤ) → α) → α
  | [], k => k []
  | cy :: l, k => forceNat cy.1 (fun c => forceInt cy.2 (fun y => forceRows l (fun l' => k ((c, y) :: l'))))

omit [Cell] in
theorem forceRows_eq {α : Type} : ∀ (l : List (ℕ × ℤ)) (k : List (ℕ × ℤ) → α), forceRows l k = k l
  | [], _ => rfl
  | cy :: l, k => by simp only [forceRows, forceNat_eq, forceInt_eq, forceRows_eq l]

/-- `k l`, with the entries of `l` evaluated first. -/
def forceInts {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | z :: l, k => forceInt z (fun z' => forceInts l (fun l' => k (z' :: l')))

omit [Cell] in
theorem forceInts_eq {α : Type} : ∀ (l : List ℤ) (k : List ℤ → α), forceInts l k = k l
  | [], _ => rfl
  | z :: l, k => by simp only [forceInts, forceInt_eq, forceInts_eq l]

/-- `k o`, with the value inside `o` evaluated first. -/
def forceOpt {α : Type} : Option ℕ → (Option ℕ → α) → α
  | none, k => k none
  | some r, k => forceNat r (fun r' => k (some r'))

omit [Cell] in
theorem forceOpt_eq {α : Type} (o : Option ℕ) (k : Option ℕ → α) : forceOpt o k = k o := by
  cases o <;> simp only [forceOpt, forceNat_eq]

def dotG : List ℤ → List ℕ → ℤ
  | w :: ws, x :: xs => w * (x : ℤ) + dotG ws xs
  | _, _ => 0

namespace Prof
variable (p : Prof)

/-- The row deficit of a vertex of class `a` is `rhoK a - ∑ rhoW a b * s b` (`rho_lin`). -/
def rhoK (a : ℕ) : ℤ :=
  (List.range p.k).foldl (fun acc b =>
    acc + ((p.h b : ℤ) - (if b = a then 1 else 0)) * (p.d a + p.d b + (CB : ℤ) + 2 - NV)) ((CR : ℤ) * p.d a)

def rhoW (a : ℕ) : List ℤ := (List.range p.k).map (fun b => p.d a + 2 * p.d b + (CB : ℤ) + 1 - NV)

end Prof

omit [Cell] in
theorem dotG_eq : ∀ (ws : List ℤ) (s : List ℕ),
    dotG ws s = ((List.range ws.length).map (fun b => ws.getD b 0 * (s.getD b 0 : ℤ))).sum
  | [], s => by simp [dotG]
  | w :: ws, [] => by
    simp only [dotG]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    simp
  | w :: ws, x :: xs => by
    rw [dotG, dotG_eq ws xs, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    simp [Function.comp_def]

theorem rho_lin (p : Prof) (a : ℕ) (s : List ℕ) : p.rho a s = p.rhoK a - dotG (p.rhoW a) s := by
  have hA : ∀ (l : List ℕ) (acc : ℤ), l.foldl (fun acc b =>
      let sb : Int := s.getD b 0
      let blue : Int := (p.h b : Int) - (if b = a then 1 else 0) - sb
      acc + blue * (p.d a + p.d b + (CB : Int) + 2 - NV) - sb * (p.d b - 1)) acc =
      acc + (l.map (fun b => ((p.h b : ℤ) - (if b = a then 1 else 0)) * (p.d a + p.d b + (CB : ℤ) + 2 - NV))).sum -
        (l.map (fun b => (p.d a + 2 * p.d b + (CB : ℤ) + 1 - NV) * (s.getD b 0 : ℤ))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      ring
  have hB : ∀ (l : List ℕ) (acc : ℤ), l.foldl (fun acc b =>
      acc + ((p.h b : ℤ) - (if b = a then 1 else 0)) * (p.d a + p.d b + (CB : ℤ) + 2 - NV)) acc =
      acc + (l.map (fun b => ((p.h b : ℤ) - (if b = a then 1 else 0)) * (p.d a + p.d b + (CB : ℤ) + 2 - NV))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      ring
  have hC : dotG (p.rhoW a) s =
      ((List.range p.k).map (fun b => (p.d a + 2 * p.d b + (CB : ℤ) + 1 - NV) * (s.getD b 0 : ℤ))).sum := by
    rw [dotG_eq, Prof.rhoW, List.length_map, List.length_range]
    congr 1
    apply List.map_congr_left
    intro b hb
    have hb' := List.mem_range.mp hb
    simp [List.getD_eq_getElem?_getD, hb']
  rw [Prof.rho, hA, Prof.rhoK, hB, hC]

/-- `stateOk`, with the row deficit as a linear form with constant `K` and weights `w`. -/
def okL (ro : Option ℕ) (par K : ℤ) (w : List ℤ) (s : List ℕ) : Bool :=
  forceInt (K - dotG w s) (fun x =>
    match ro with
    | some r => decide (x = (r : Int))
    | none => decide (0 ≤ x) && decide (x % 2 = par))

theorem okL_eq (p : Prof) (a : ℕ) (s : List ℕ) :
    okL (p.r a) (parBit (p.d a)) (p.rhoK a) (p.rhoW a) s = p.stateOk a s := by
  unfold okL Prof.stateOk
  rw [forceInt_eq, ← rho_lin]
  rfl

/-- The coefficient of the variable of state `s` in a row of class `a`, with the row deficit as a linear form. -/
def Prof.sFL (p : Prof) (K : ℤ) (w : List ℤ) : Tag → List ℕ → ℤ
  | .rho _, s => K - dotG w s
  | t, s => p.sF t s

theorem sFL_eq (p : Prof) (a : ℕ) (tag : Tag) (s : List ℕ) (h : sCls tag = some a) :
    p.sFL (p.rhoK a) (p.rhoW a) tag s = p.sF tag s := by
  cases tag <;> simp_all [Prof.sFL, Prof.sF, sCls, rho_lin]

/-- The coefficient of the variable of state `s`, summed over the rows `ysA` (tag number, multiplier). -/
def sCoef (p : Prof) (K : ℤ) (w : List ℤ) (ysA : List (ℕ × ℤ)) (s : List ℕ) : ℤ :=
  ysA.foldl (fun acc cy => acc + cy.2 * p.sFL K w (tagOf cy.1) s) 0

/-- `g 0 (g 1 (… (g m acc)))`, each value evaluated before the next step. -/
def loopDown (g : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => g 0 acc
  | x + 1, acc => forceInt (g (x + 1) acc) (fun v => loopDown g x v)

/-- `acc + ∑ G (pre.reverse ++ t)` over the vectors `t` of `Prof.comps bs n`, without building the list. -/
def sumC (G : List ℕ → ℤ) : List ℕ → ℕ → List ℕ → ℤ → ℤ
  | [], n, pre, acc => if n = 0 then forceInt (acc + G pre.reverse) (fun v => v) else acc
  | b :: bs, n, pre, acc =>
    loopDown (fun x acc' => forceNat (n - x) (fun m => sumC G bs m (x :: pre) acc')) (min b n) acc

/-! Natural-number arithmetic for the classes whose rows are `size`, `red` and `rho` only: the coefficient of a
state is then `A + ∑ B b * s b`, and signed numbers are kept as pairs of naturals. -/

def dotR : List ℕ → List ℕ → ℕ
  | a :: l, b :: m => Nat.add (Nat.mul a b) (dotR l m)
  | _, _ => 0

def addAt : ℕ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | 0, y, x :: l => (x + y) :: l
  | b + 1, y, x :: l => x :: addAt b y l

def axpy (c : ℤ) : List ℤ → List ℤ → List ℤ
  | w :: ws, x :: xs => (x + c * w) :: axpy c ws xs
  | _, xs => xs

/-- `(A, B)` with `∑ y * sFL K w tag s = A + ∑ B b * s b` over the rows; `none` if a row is not `size`, `red`
or `rho` (or is out of range). -/
def linOf (K : ℤ) (w : List ℤ) : List (ℕ × ℤ) → ℤ → List ℤ → Option (ℤ × List ℤ)
  | [], A, B => some (A, B)
  | cy :: l, A, B =>
    match tagOf cy.1 with
    | .size _ => linOf K w l (A + cy.2) B
    | .red _ b => if b < B.length then linOf K w l A (addAt b cy.2 B) else none
    | .rho _ => if w.length = B.length then linOf K w l (A + cy.2 * K) (axpy (-cy.2) w B) else none
    | _ => none

/-- `okL` in natural numbers: `K = Kp - Kn`, `w = wp - wn`. -/
def okN (ro : Option ℕ) (parN Kp Kn : ℕ) (wp wn : List ℕ) (s : List ℕ) : Bool :=
  forceNat (Nat.add Kn (dotR wp s)) (fun P => forceNat (Nat.add Kp (dotR wn s)) (fun Q =>
    match ro with
    | some r => Nat.beq Q (Nat.add P r)
    | none => Nat.ble P Q && Nat.beq (Nat.mod (Nat.sub Q P) 2) parN))

/-- The term of a state in natural numbers: `max 0 ((A + ∑ B b * s b) * h)` if the state is admissible. -/
def termN (ro : Option ℕ) (parN Kp Kn : ℕ) (wp wn : List ℕ) (Ap An : ℕ) (Bp Bn : List ℕ) (hN : ℕ)
    (s : List ℕ) : ℤ :=
  if okN ro parN Kp Kn wp wn s then
    Int.ofNat (Nat.mul (Nat.sub (Nat.add Ap (dotR Bp s)) (Nat.add An (dotR Bn s))) hN)
  else 0

/-- The state variables of class `a`: an upper bound of their weighted sum over the rows of the class; `none`
if the class may have more than `1000000` states. -/
def sClass (p : Prof) (ys : List (ℕ × ℤ)) (a : ℕ) : Option ℤ :=
  forceRows (ys.filter (fun cy => decide (sCls (tagOf cy.1) = some a))) (fun ysA =>
    match ysA with
    | [] => some 0
    | _ :: _ =>
      forceList ((List.range p.k).map (p.bound a)) (fun bs =>
        if (bs.map (· + 1)).prod ≤ 1000000 then
          forceInt (p.rhoK a) (fun K => forceInts (p.rhoW a) (fun w => forceInt (p.h a : ℤ) (fun h =>
            forceInt (parBit (p.d a)) (fun par => forceNat (p.deg.getD a 0) (fun d => forceOpt (p.r a) (fun ro =>
              match linOf K w ysA 0 (w.map (fun _ => 0)) with
              | some R =>
                forceNat R.1.toNat (fun Ap => forceNat (-R.1).toNat (fun An =>
                  forceList (R.2.map Int.toNat) (fun Bp => forceList (R.2.map (fun x => (-x).toNat)) (fun Bn =>
                    forceNat K.toNat (fun Kp => forceNat (-K).toNat (fun Kn =>
                      forceList (w.map Int.toNat) (fun wp => forceList (w.map (fun x => (-x).toNat)) (fun wn =>
                        forceNat par.toNat (fun parN => forceNat h.toNat (fun hN =>
                          some (sumC (termN ro parN Kp Kn wp wn Ap An Bp Bn hN) bs d [] 0)))))))))))
              | none =>
                some (sumC (fun s => if okL ro par K w s then max 0 (sCoef p K w ysA s * h) else 0)
                  bs d [] 0)))))))
        else none))

def sTotal (p : Prof) (ys : List (ℕ × ℤ)) : List ℕ → ℤ → Option ℤ
  | [], acc => some acc
  | a :: l, acc =>
    match sClass p ys a with
    | some v => sTotal p ys l (acc + v)
    | none => none

/-- A merged Farkas leaf with the box `[0, 0]` on the variables of `zero` and `[0, upper]` elsewhere; the rows
are given by their tag numbers. -/
def fleafOk (zero : ℕ → Bool) (p : Prof) (ys : List (ℕ × ℤ)) : Bool :=
  ys.all (fun cy => p.tagOk' (tagOf cy.1)) &&
    match sTotal p ys (List.range p.k) 0 with
    | none => false
    | some sb =>
      decide (sb + sumAll 30 ((mergeKeys (mergeAll 30 (ys.map (fun cy =>
        (msortF 20 ((p.rest (tagOf cy.1)).map (fun kc => (canonKey kc.1, kc.2)))).map
          (fun kc => (kc.1, cy.2 * kc.2)))))).map (fun kc =>
            if 0 < kc.2 then (if zero kc.1 then 0 else kc.2 * (p.upper kc.1 : Int)) else 0)) <
        sumAll 30 (ys.map (fun cy => cy.2 * (p.row (tagOf cy.1)).2)))

/-! ## Soundness -/

/-- The coefficient of the variable of state `s` of class `a`, summed over all rows of the class. -/
def coefA (p : Prof) (ys : List (ℕ × ℤ)) (a : ℕ) (s : List ℕ) : ℤ :=
  (ys.map (fun cy => if sCls (tagOf cy.1) = some a then cy.2 * p.sF (tagOf cy.1) s else 0)).sum

theorem sCoef_aux (p : Prof) (K : ℤ) (w : List ℤ) (s : List ℕ) : ∀ (l : List (ℕ × ℤ)) (acc : ℤ),
    l.foldl (fun acc cy => acc + cy.2 * p.sFL K w (tagOf cy.1) s) acc =
      acc + (l.map (fun cy => cy.2 * p.sFL K w (tagOf cy.1) s)).sum
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, sCoef_aux p K w s l, List.map_cons, List.sum_cons, add_assoc]

theorem sCoef_eq (p : Prof) (ys : List (ℕ × ℤ)) (a : ℕ) (s : List ℕ) :
    sCoef p (p.rhoK a) (p.rhoW a) (ys.filter (fun cy => decide (sCls (tagOf cy.1) = some a))) s =
      coefA p ys a s := by
  unfold sCoef coefA
  rw [sCoef_aux, zero_add]
  induction ys with
  | nil => rfl
  | cons x l ih =>
    by_cases h : sCls (tagOf x.1) = some a
    · simp [h, ih, sFL_eq p a _ s h]
    · simp [h, ih]

omit [Cell] in
theorem loopDown_spec (g : ℕ → ℤ → ℤ) (c : ℕ → ℤ) (hg : ∀ x acc, g x acc = acc + c x) : ∀ (m : ℕ) (acc : ℤ),
    loopDown g m acc = acc + ((List.range (m + 1)).map c).sum
  | 0, acc => by simp [loopDown, hg]
  | m + 1, acc => by
    rw [loopDown, forceInt_eq, loopDown_spec g c hg m, hg, List.range_succ (n := m + 1), List.map_append,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

omit [Cell] in
theorem sum_flatMap_map {α β : Type} (f : α → List β) (g : β → ℤ) : ∀ l : List α,
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum
  | [] => by simp
  | x :: l => by simp [List.flatMap_cons, sum_flatMap_map f g l]

omit [Cell] in
theorem sum_map_ite_filter {α : Type} (q : α → Bool) (F : α → ℤ) : ∀ l : List α,
    (l.map (fun t => if q t = true then F t else 0)).sum = ((l.filter q).map F).sum
  | [] => by simp
  | x :: l => by
    by_cases h : q x = true
    · simp [h, sum_map_ite_filter q F l]
    · simp [h, sum_map_ite_filter q F l]

omit [Cell] in
theorem sumC_spec (G : List ℕ → ℤ) : ∀ (bs : List ℕ) (n : ℕ) (pre : List ℕ) (acc : ℤ),
    sumC G bs n pre acc = acc + ((Prof.comps bs n).map (fun t => G (pre.reverse ++ t))).sum
  | [], n, pre, acc => by
    unfold sumC Prof.comps
    split_ifs with h <;> simp [forceInt_eq]
  | b :: bs, n, pre, acc => by
    unfold sumC
    rw [loopDown_spec _ (fun x => ((Prof.comps bs (n - x)).map (fun t => G ((x :: pre).reverse ++ t))).sum)
      (fun x acc => by rw [forceNat_eq]; exact sumC_spec G bs (n - x) (x :: pre) acc)]
    rw [Prof.comps, sum_flatMap_map]
    congr 2
    apply List.map_congr_left
    intro x _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp

omit [Cell] in
theorem comps_length_le : ∀ (bs : List ℕ) (n : ℕ), (Prof.comps bs n).length ≤ (bs.map (· + 1)).prod
  | [], n => by
    unfold Prof.comps
    split_ifs <;> simp
  | b :: bs, n => by
    rw [Prof.comps, List.length_flatMap]
    have h : ∀ y ∈ (List.range (min b n + 1)).map (fun x => ((Prof.comps bs (n - x)).map (x :: ·)).length),
        y ≤ (bs.map (· + 1)).prod := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [List.length_map]
      exact comps_length_le bs (n - x)
    have h2 := List.sum_le_length_nsmul _ _ h
    simp only [List.length_map, List.length_range, smul_eq_mul] at h2
    rw [List.map_cons, List.prod_cons]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.min_le_left b n)))
    simpa only [List.length_map] using h2

omit [Cell] in
theorem dotG_split : ∀ (B : List ℤ) (s : List ℕ),
    dotG B s = (dotR (B.map Int.toNat) s : ℤ) - (dotR (B.map (fun x => (-x).toNat)) s : ℤ)
  | [], s => by simp [dotG, dotR]
  | x :: B, [] => by simp [dotG, dotR]
  | x :: B, t :: s => by
    have e := Int.toNat_sub_toNat_neg x
    simp only [dotG, dotR, List.map_cons, Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [dotG_split B s]
    linear_combination (-(t : ℤ)) * e

omit [Cell] in
theorem dotG_addAt : ∀ (B : List ℤ) (b : ℕ) (y : ℤ) (s : List ℕ), b < B.length →
    dotG (addAt b y B) s = dotG B s + y * (s.getD b 0 : ℤ)
  | [], b, y, s, h => by simp at h
  | x :: B, 0, y, [], _ => by simp [addAt, dotG]
  | x :: B, 0, y, t :: s, _ => by simp [addAt, dotG]; ring
  | x :: B, b + 1, y, [], _ => by simp [addAt, dotG]
  | x :: B, b + 1, y, t :: s, h => by
    have ih := dotG_addAt B b y s (by simpa using h)
    simp only [addAt, dotG, ih, List.getD_cons_succ]
    ring

omit [Cell] in
theorem addAt_length : ∀ (B : List ℤ) (b : ℕ) (y : ℤ), (addAt b y B).length = B.length
  | [], _, _ => by simp [addAt]
  | x :: B, 0, y => by simp [addAt]
  | x :: B, b + 1, y => by simp [addAt, addAt_length B b y]

omit [Cell] in
theorem dotG_axpy (c : ℤ) : ∀ (w B : List ℤ) (s : List ℕ), w.length = B.length →
    dotG (axpy c w B) s = dotG B s + c * dotG w s
  | [], [], s, _ => by simp [axpy, dotG]
  | [], x :: B, s, h => by simp at h
  | v :: w, [], s, h => by simp at h
  | v :: w, x :: B, [], _ => by simp [axpy, dotG]
  | v :: w, x :: B, t :: s, h => by
    have ih := dotG_axpy c w B s (by simpa using h)
    simp only [axpy, dotG, ih]
    ring

omit [Cell] in
theorem axpy_length (c : ℤ) : ∀ (w B : List ℤ), (axpy c w B).length = B.length
  | [], B => by cases B <;> simp [axpy]
  | v :: w, [] => by simp [axpy]
  | v :: w, x :: B => by simp [axpy, axpy_length c w B]

omit [Cell] in
theorem dotG_zero : ∀ (w : List ℤ) (s : List ℕ), dotG (w.map (fun _ => (0 : ℤ))) s = 0
  | [], s => by simp [dotG]
  | v :: w, [] => by simp [dotG]
  | v :: w, t :: s => by
    rw [List.map_cons, dotG, dotG_zero w s]
    ring

theorem linOf_spec (p : Prof) (K : ℤ) (w : List ℤ) (s : List ℕ) : ∀ (l : List (ℕ × ℤ)) (A : ℤ) (B : List ℤ)
    (R : ℤ × List ℤ), linOf K w l A B = some R →
      (l.map (fun cy => cy.2 * p.sFL K w (tagOf cy.1) s)).sum + A + dotG B s = R.1 + dotG R.2 s
  | [], A, B, R, h => by
    simp only [linOf, Option.some.injEq] at h
    subst h
    simp
  | cy :: l, A, B, R, h => by
    rw [linOf] at h
    rw [List.map_cons, List.sum_cons]
    split at h
    · rename_i a0 ht
      have ih := linOf_spec p K w s l _ _ R h
      rw [← ih, ht]
      simp only [Prof.sFL, Prof.sF]
      ring
    · rename_i a0 b ht
      split_ifs at h with hb
      have ih := linOf_spec p K w s l _ _ R h
      rw [← ih, ht, dotG_addAt B b cy.2 s hb]
      simp only [Prof.sFL, Prof.sF]
      ring
    · rename_i a0 ht
      split_ifs at h with hw
      have ih := linOf_spec p K w s l _ _ R h
      rw [← ih, ht, dotG_axpy (-cy.2) w B s hw]
      simp only [Prof.sFL]
      ring
    · exact absurd h (by simp)

omit [Cell] in
theorem okN_eq (ro : Option ℕ) (par K : ℤ) (w : List ℤ) (s : List ℕ) (hpar : 0 ≤ par) :
    okN ro par.toNat K.toNat (-K).toNat (w.map Int.toNat) (w.map (fun x => (-x).toNat)) s = okL ro par K w s := by
  unfold okN okL
  rw [forceNat_eq, forceNat_eq, forceInt_eq, dotG_split w s]
  have eK := Int.toNat_sub_toNat_neg K
  generalize dotR (w.map Int.toNat) s = dp
  generalize dotR (w.map (fun x => (-x).toNat)) s = dn
  generalize K.toNat = Kp at eK
  generalize (-K).toNat = Kn at eK
  cases ro with
  | some r =>
    rw [Bool.eq_iff_iff]
    simp only [Nat.beq_eq, Nat.add_eq, decide_eq_true_eq]
    omega
  | none =>
    have hm : ∀ x y : ℕ, Nat.mod x y = x % y := fun _ _ => rfl
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, hm, decide_eq_true_eq]
    omega

omit [Cell] in
theorem termN_eq (ro : Option ℕ) (par K h : ℤ) (w : List ℤ) (R : ℤ × List ℤ) (s : List ℕ) (hpar : 0 ≤ par)
    (hh : 0 ≤ h) (c : ℤ) (hc : c = R.1 + dotG R.2 s) :
    termN ro par.toNat K.toNat (-K).toNat (w.map Int.toNat) (w.map (fun x => (-x).toNat)) R.1.toNat (-R.1).toNat
      (R.2.map Int.toNat) (R.2.map (fun x => (-x).toNat)) h.toNat s =
      (if okL ro par K w s = true then max 0 (c * h) else 0) := by
  unfold termN
  rw [okN_eq ro par K w s hpar]
  split_ifs with hok
  · rw [hc, dotG_split R.2 s]
    have eA := Int.toNat_sub_toNat_neg R.1
    have eh := Int.toNat_of_nonneg hh
    generalize dotR (R.2.map Int.toNat) s = dp
    generalize dotR (R.2.map (fun x => (-x).toNat)) s = dn
    generalize R.1.toNat = Ap at eA
    generalize (-R.1).toNat = An at eA
    generalize h.toNat = hN at eh
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
    rw [← eA, ← eh]
    rcases Nat.le_total (An + dn) (Ap + dp) with hle | hle
    · rw [max_eq_right (by apply mul_nonneg <;> omega)]
      push_cast [Nat.cast_sub hle]
      ring
    · rw [Nat.sub_eq_zero_of_le hle, max_eq_left (by apply mul_nonpos_iff.mpr; right; constructor <;> omega)]
      simp
  · rfl

theorem parBit_nonneg (d : ℤ) : 0 ≤ parBit d := Int.emod_nonneg _ (by norm_num)

/-- The sum over the vectors of `comps`, restricted to the admissible states. -/
theorem sClass_core (p : Prof) (ys : List (ℕ × ℤ)) (a : ℕ) (v : ℤ)
    (hprod : (((List.range p.k).map (p.bound a)).map (· + 1)).prod ≤ 1000000)
    (hv : ((Prof.comps ((List.range p.k).map (p.bound a)) (p.deg.getD a 0)).map (fun t =>
      if okL (p.r a) (parBit (p.d a)) (p.rhoK a) (p.rhoW a) t = true then
        max 0 (sCoef p (p.rhoK a) (p.rhoW a) (ys.filter (fun cy => decide (sCls (tagOf cy.1) = some a))) t *
          (p.h a : ℤ)) else 0)).sum = v) :
    v = ((p.states a).map (fun s => max 0 (coefA p ys a s * (p.h a : ℤ)))).sum ∧
      ((∃ cy ∈ ys, sCls (tagOf cy.1) = some a) → (p.states a).length ≤ 1000000) := by
  have e2 := sum_map_ite_filter (okL (p.r a) (parBit (p.d a)) (p.rhoK a) (p.rhoW a)) (fun t => max 0
    (sCoef p (p.rhoK a) (p.rhoW a) (List.filter (fun cy => decide (sCls (tagOf cy.1) = some a)) ys) t *
      (p.h a : ℤ))) (Prof.comps ((List.range p.k).map (p.bound a)) (p.deg.getD a 0))
  have e3 := e2.symm.trans hv
  rw [List.filter_congr (fun s _ => okL_eq p a s)] at e3
  refine ⟨?_, fun _ => ?_⟩
  · rw [← e3]
    unfold Prof.states
    congr 1
    apply List.map_congr_left
    intro s _
    rw [sCoef_eq]
  · unfold Prof.states
    exact le_trans (List.length_filter_le _ _) (le_trans (comps_length_le _ _) hprod)

theorem sClass_spec (p : Prof) (ys : List (ℕ × ℤ)) (a : ℕ) (v : ℤ) (hv : sClass p ys a = some v) :
    v = ((p.states a).map (fun s => max 0 (coefA p ys a s * (p.h a : ℤ)))).sum ∧
      ((∃ cy ∈ ys, sCls (tagOf cy.1) = some a) → (p.states a).length ≤ 1000000) := by
  unfold sClass at hv
  rw [forceRows_eq] at hv
  split at hv
  · rename_i hnil
    have hno : ∀ cy ∈ ys, ¬ sCls (tagOf cy.1) = some a := by
      intro cy hcy hc
      have hm : cy ∈ ys.filter (fun cy => decide (sCls (tagOf cy.1) = some a)) :=
        List.mem_filter.mpr ⟨hcy, by simpa using hc⟩
      rw [hnil] at hm
      exact absurd hm List.not_mem_nil
    have hz : ∀ s, coefA p ys a s = 0 := by
      intro s
      unfold coefA
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨cy, hcy, rfl⟩ := List.mem_map.mp hx
      simp [hno cy hcy]
    simp only [Option.some.injEq] at hv
    refine ⟨?_, fun ⟨cy, hcy, hc⟩ => absurd hc (hno cy hcy)⟩
    rw [← hv]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    simp [hz s]
  · rw [forceList_eq] at hv
    split_ifs at hv with hprod
    rw [forceInt_eq, forceInts_eq, forceInt_eq, forceInt_eq, forceNat_eq, forceOpt_eq] at hv
    split at hv
    · rename_i R hR
      rw [forceNat_eq, forceNat_eq, forceList_eq, forceList_eq, forceNat_eq, forceNat_eq, forceList_eq,
        forceList_eq, forceNat_eq, forceNat_eq, Option.some.injEq, sumC_spec, zero_add] at hv
      simp only [List.reverse_nil, List.nil_append] at hv
      refine sClass_core p ys a v hprod (Eq.trans (congrArg List.sum (List.map_congr_left (fun t _ => ?_))) hv)
      have hl := linOf_spec p (p.rhoK a) (p.rhoW a) t _ _ _ R hR
      rw [add_zero, dotG_zero, add_zero] at hl
      refine (termN_eq (p.r a) (parBit (p.d a)) (p.rhoK a) (p.h a : ℤ) (p.rhoW a) R t (parBit_nonneg _)
        (Int.natCast_nonneg _) _ ?_).symm
      rw [← hl, sCoef, sCoef_aux, zero_add]
    · rw [Option.some.injEq, sumC_spec, zero_add] at hv
      simp only [List.reverse_nil, List.nil_append] at hv
      exact sClass_core p ys a v hprod hv

theorem sTotal_spec (p : Prof) (ys : List (ℕ × ℤ)) : ∀ (l : List ℕ) (acc v : ℤ), sTotal p ys l acc = some v →
    (∀ a ∈ l, ∃ w, sClass p ys a = some w) ∧ v = acc + (l.map (fun a => (sClass p ys a).getD 0)).sum
  | [], acc, v, hv => by
    simp only [sTotal, Option.some.injEq] at hv
    simp [hv]
  | a :: l, acc, v, hv => by
    rw [sTotal] at hv
    split at hv
    · rename_i w hw
      obtain ⟨h1, h2⟩ := sTotal_spec p ys l _ v hv
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨w, hw⟩
        · exact h1 b hb
      · rw [h2, List.map_cons, List.sum_cons, hw, Option.getD_some, add_assoc]
    · exact absurd hv (by simp)

omit [Cell] in
theorem upper_keyS (p : Prof) (a : ℕ) {i : ℕ} (hi : i < 1000000) : p.upper (keyS a i) = p.h a := by
  have h0 : keyS a i % 3 = 0 := by unfold keyS; omega
  have h1 : keyS a i / 3 / 1000000 = a := by unfold keyS; omega
  simp only [Prof.upper, h0, ite_true, h1]

omit [Cell] in
theorem list_range_sum_int (g : ℕ → ℤ) (k : ℕ) : ((List.range k).map g).sum = ∑ b ∈ range k, g b := by
  induction k with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

omit [Cell] in
theorem list_sum_comm {α : Type} (s : Finset ℕ) (t : α → ℕ → ℤ) : ∀ l : List α,
    (l.map (fun x => ∑ a ∈ s, t x a)).sum = ∑ a ∈ s, (l.map (fun x => t x a)).sum
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, list_sum_comm s t l, sum_add_distrib]

section Sound
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [LinearOrder V] in
/-- The sorted merge with the filtered box bounds the weighted sum of the lists. -/
theorem merged_le {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {zero : ℕ → Bool}
    (hz : ∀ key, zero key = true → cnt G p cl key = 0) (rows : List (List (ℕ × ℤ) × ℤ)) :
    (rows.map (fun r => r.2 * lval (cnt G p cl) r.1)).sum ≤
      ((mergeKeys (mergeAll 30 (rows.map (fun r =>
        (msortF 20 (r.1.map (fun kc => (canonKey kc.1, kc.2)))).map (fun kc => (kc.1, r.2 * kc.2)))))).map
          (fun kc => if 0 < kc.2 then (if zero kc.1 = true then 0 else kc.2 * (p.upper kc.1 : ℤ)) else 0)).sum := by
  set rowsL := rows.map (fun r =>
    (msortF 20 (r.1.map (fun kc => (canonKey kc.1, kc.2)))).map (fun kc => (kc.1, r.2 * kc.2))) with hrows
  have e : (rows.map (fun r => r.2 * lval (cnt G p cl) r.1)).sum =
      lval (cnt G p cl) (mergeKeys (mergeAll 30 rowsL)) := by
    rw [mergeKeys_lval, lval_perm (cnt G p cl) (mergeAll_perm 30 rowsL), lval_flatten, hrows, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp]
    rw [lval_scale, lval_perm (cnt G p cl) (msortF_perm 20 _), lval_canon]
  rw [e]
  unfold lval
  apply List.sum_le_sum
  intro kc _
  have nn := cnt_nonneg G p cl kc.1
  have up := cnt_le_upper G F kc.1
  split_ifs with h1 h2
  · rw [hz _ h2, mul_zero]
  · exact mul_le_mul_of_nonneg_left up h1.le
  · exact mul_nonpos_iff.mpr (Or.inr ⟨not_lt.mp h1, nn⟩)

omit [LinearOrder V] in
/-- The state variables of one class. -/
theorem states_le {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (ys : List (ℕ × ℤ)) (a : ℕ)
    (hl : (∃ cy ∈ ys, sCls (tagOf cy.1) = some a) → (p.states a).length ≤ 1000000) :
    (ys.map (fun cy => if sCls (tagOf cy.1) = some a then
        cy.2 * lval (cnt G p cl) ((p.idxStates a).map (fun x => (keyS a x.1, p.sF (tagOf cy.1) x.2))) else 0)).sum ≤
      ((p.states a).map (fun s => max 0 (coefA p ys a s * (p.h a : ℤ)))).sum := by
  have e1 : ∀ l : List (ℕ × ℤ), (l.map (fun cy => if sCls (tagOf cy.1) = some a then
        cy.2 * lval (cnt G p cl) ((p.idxStates a).map (fun x => (keyS a x.1, p.sF (tagOf cy.1) x.2))) else 0)).sum =
      ((p.idxStates a).map (fun x => coefA p l a x.2 * cnt G p cl (keyS a x.1))).sum := by
    intro l
    induction l with
    | nil => simp [coefA]
    | cons cy l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hc : ∀ s, coefA p (cy :: l) a s =
          (if sCls (tagOf cy.1) = some a then cy.2 * p.sF (tagOf cy.1) s else 0) + coefA p l a s := by
        intro s
        simp [coefA]
      simp only [hc, add_mul]
      rw [List.sum_map_add]
      congr 1
      split_ifs with h
      · simp only [lval, List.map_map]
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro x _
        simp only [Function.comp]
        ring
      · simp
  rw [e1]
  have e2 : ((p.states a).map (fun s => max 0 (coefA p ys a s * (p.h a : ℤ)))).sum =
      ((p.idxStates a).map (fun x => max 0 (coefA p ys a x.2 * (p.h a : ℤ)))).sum := by
    simp only [Prof.idxStates, List.map_map]
    rw [show ((fun x : ℕ × List ℕ => max 0 (coefA p ys a x.2 * (p.h a : ℤ))) ∘ fun x : List ℕ × ℕ => (x.2, x.1)) =
      (fun s => max 0 (coefA p ys a s * (p.h a : ℤ))) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
  rw [e2]
  apply List.sum_le_sum
  intro x hx
  by_cases hex : ∃ cy ∈ ys, sCls (tagOf cy.1) = some a
  · have hlen := hl hex
    have hi : x.1 < 1000000 := by
      simp only [Prof.idxStates, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := List.snd_lt_of_mem_zipIdx hy
      simp only
      omega
    have nn := cnt_nonneg G p cl (keyS a x.1)
    have up := cnt_le_upper G F (keyS a x.1)
    rw [upper_keyS p a hi] at up
    rcases le_total 0 (coefA p ys a x.2) with hc | hc
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left up hc)
    · exact le_max_of_le_left (mul_nonpos_iff.mpr (Or.inr ⟨hc, nn⟩))
  · have hz : coefA p ys a x.2 = 0 := by
      unfold coefA
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨cy, hcy, rfl⟩ := List.mem_map.mp ht
      have : ¬ sCls (tagOf cy.1) = some a := fun hc => hex ⟨cy, hcy, hc⟩
      simp [this]
    simp [hz]

theorem fleaf_sound {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {zero : ℕ → Bool}
    (hz : ∀ key, zero key = true → cnt G p cl key = 0) {ys : List (ℕ × ℤ)}
    (h : fleafOk zero p ys = true) : False := by
  unfold fleafOk at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hok, h2⟩ := h
  split at h2
  · exact absurd h2 (by decide)
  · rename_i sb hsb
    rw [decide_eq_true_eq, sumAll_eq, sumAll_eq] at h2
    obtain ⟨hcls, hsum⟩ := sTotal_spec p ys _ 0 sb hsb
    have hA : ∀ a, a < p.k →
        (sClass p ys a).getD 0 = ((p.states a).map (fun s => max 0 (coefA p ys a s * (p.h a : ℤ)))).sum ∧
          ((∃ cy ∈ ys, sCls (tagOf cy.1) = some a) → (p.states a).length ≤ 1000000) := by
      intro a ha
      obtain ⟨w, hw⟩ := hcls a (List.mem_range.mpr ha)
      rw [hw, Option.getD_some]
      exact sClass_spec p ys a w hw
    have hlen : ∀ cy ∈ ys, ∀ a, sCls (tagOf cy.1) = some a → (p.states a).length ≤ 1000000 :=
      fun cy hcy a ha => (hA a (sCls_lt p _ (hok cy hcy) ha)).2 ⟨cy, hcy, ha⟩
    have htag : ∀ cy ∈ ys, p.tagOk (tagOf cy.1) = true :=
      fun cy hcy => tagOk_of' p _ (hok cy hcy) (hlen cy hcy)
    -- the right-hand side, split into state variables and the others
    have rhs : (ys.map (fun cy => cy.2 * (p.row (tagOf cy.1)).2)).sum =
        (ys.map (fun cy => ∑ a ∈ range p.k, if sCls (tagOf cy.1) = some a then
          cy.2 * lval (cnt G p cl) ((p.idxStates a).map (fun x => (keyS a x.1, p.sF (tagOf cy.1) x.2))) else 0)).sum +
        (ys.map (fun cy => cy.2 * lval (cnt G p cl) (p.rest (tagOf cy.1)))).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro cy hcy
      have hr := row_sound G F _ (htag cy hcy)
      have hr' : lval (cnt G p cl) (p.row (tagOf cy.1)).1 = (p.row (tagOf cy.1)).2 := hr
      rw [← hr', row_split, lval_append, mul_add]
      congr 1
      cases hc : sCls (tagOf cy.1) with
      | none => simp [lval]
      | some a' =>
        have ha' := sCls_lt p _ (hok cy hcy) hc
        simp only [Option.some.injEq]
        rw [sum_ite_eq (range p.k) a', ite_eq_left (mem_range.mpr ha')]
    have hS : (ys.map (fun cy => ∑ a ∈ range p.k, if sCls (tagOf cy.1) = some a then
          cy.2 * lval (cnt G p cl) ((p.idxStates a).map (fun x => (keyS a x.1, p.sF (tagOf cy.1) x.2))) else 0)).sum ≤
        sb := by
      rw [list_sum_comm, hsum, zero_add, list_range_sum_int]
      apply sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      rw [(hA a ha').1]
      exact states_le G F ys a (hA a ha').2
    have hP := merged_le G F hz (ys.map (fun cy => (p.rest (tagOf cy.1), cy.2)))
    simp only [List.map_map] at hP
    rw [rhs] at h2
    have hle := add_le_add hS hP
    exact absurd h2 (not_lt.mpr hle)

end Sound

theorem noHist_of_fleaf (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1)) {ys : List (ℕ × ℤ)}
    (h : fleafOk (zeroKey (profOf vals hv)) (profOf vals hv) ys = true) : NoHist vals hv :=
  fun G _ red blue hdeg hcount =>
    fleaf_sound G (fits_profOf G vals hv hnd hlen red blue hdeg hcount)
      (zeroKey_sound G (fits_profOf G vals hv hnd hlen red blue hdeg hcount) hc) h

/-! ## Tables of supports -/

/-- Integers are written as naturals: `2c` for `c ≥ 0` and `2|c| - 1` for `c < 0`. -/
def unzig (n : ℕ) : ℤ := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- A parametric leaf: the monomials (exponents of the class sizes) and, for every row, its tag number and the
coefficients (`unzig`) of its multiplier on the monomials. -/
abbrev QLeaf := List (List ℕ) × List (ℕ × List ℕ)

/-- One support: a row template (tag numbers), parametric leaves, packed multiplier vectors of the template, and
one item per size vector. -/
abbrev QEntry := List ℕ × List QLeaf × List ℕ × List ℕ

/-- A list of naturals packed into one number, read from its last decimal digit: the last digit is the number `L`
of digits of the first entry, the `L` digits before it are that entry, and so on (`L = 0`: the entry is `0`). -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n =>
    if n = 0 then []
    else forceNat (n % 10) (fun L => forceNat (n / 10 % 10 ^ L) (fun v => v :: unpack f (n / 10 / 10 ^ L)))

def dotQ : List ℕ → List ℤ → ℤ
  | c :: cs, v :: vs => unzig c * v + dotQ cs vs
  | _, _ => 0

/-- The explicit multipliers of a parametric leaf; rows with multiplier zero are dropped. -/
def evalRowsQ (mv : List ℤ) : List (ℕ × List ℕ) → List (ℕ × ℤ)
  | [] => []
  | (t, cs) :: rest =>
      forceInt (dotQ cs mv) (fun v => if v = 0 then evalRowsQ mv rest else (t, v) :: evalRowsQ mv rest)

/-- The rows of a template with their multipliers (`unzig`); rows with multiplier zero are dropped. -/
def zipRowsQ : List ℕ → List ℕ → List (ℕ × ℤ)
  | t :: ts, c :: cs => if c = 0 then zipRowsQ ts cs else (t, unzig c) :: zipRowsQ ts cs
  | _, _ => []

/-- The leaf of the `j`-th size vector `sz` of an entry. With an empty template the item is the number of a
parametric leaf (`0` if there is no item), which is evaluated at `sz`; otherwise the item is the number of a
multiplier vector of the template (`j` if there is no item), see `unpack`. -/
def leafQ (q : QEntry) (sz : List ℕ) (j : ℕ) : Option (List (ℕ × ℤ)) :=
  match q.1 with
  | [] =>
    match q.2.1[q.2.2.2.getD j 0]? with
    | some pr => some (evalRowsQ (monoVals sz pr.1) pr.2)
    | none => none
  | t :: ts =>
    match q.2.2.1[q.2.2.2.getD j j]? with
    | some n => some (zipRowsQ (t :: ts) (unpack 1000 n))
    | none => none

/-- The check of one histogram of the table (the data are evaluated first); `none` when the table of leaves has
no leaf for it. -/
def qc (sup sz : List ℕ) (o : Option (List (ℕ × ℤ))) : Bool :=
  match o with
  | some ys => forceList sup (fun sup' => forceList sz (fun sz' => forceRows ys (fun ys' =>
      fleafOk (zeroKey (supProf sup' sz')) (supProf sup' sz') ys')))
  | none => false

/-- The table as one list: the support, the class sizes and the leaf of every histogram. Entry `i` of `tabP`
belongs to entry `i` of `tabB`. -/
def flatQ (tabB : List (List ℕ × List (List ℕ))) (tabP : List QEntry) :
    List (List ℕ × List ℕ × Option (List (ℕ × ℤ))) :=
  tabB.zipIdx.flatMap (fun x =>
    x.1.2.zipIdx.map (fun y => (x.1.1, y.1, leafQ (tabP.getD x.2 ([], [], [], [])) y.1 y.2)))

/-- The histograms number `s, …, s + n - 1` of the list. -/
def chunkQ (fl : List (List ℕ × List ℕ × Option (List (ℕ × ℤ)))) (s n : ℕ) : Bool :=
  ((fl.drop s).take n).all (fun t => qc t.1 t.2.1 t.2.2)

/-- All histograms from number `s` on pass the check. -/
def RestQ (fl : List (List ℕ × List ℕ × Option (List (ℕ × ℤ)))) (s : ℕ) : Prop :=
  ∀ t ∈ fl.drop s, qc t.1 t.2.1 t.2.2 = true

theorem restQ_end {fl : List (List ℕ × List ℕ × Option (List (ℕ × ℤ)))} {s : ℕ}
    (h : (fl.drop s).isEmpty = true) : RestQ fl s := by
  intro t ht
  rw [List.isEmpty_iff.mp h] at ht
  exact absurd ht List.not_mem_nil

theorem restQ_step {fl : List (List ℕ × List ℕ × Option (List (ℕ × ℤ)))} {s : ℕ} (n : ℕ)
    (h : RestQ fl (s + n)) (hc : chunkQ fl s n = true) : RestQ fl s := by
  intro t ht
  rw [← List.take_append_drop n (fl.drop s), List.drop_drop] at ht
  rcases List.mem_append.mp ht with h1 | h1
  · exact List.all_eq_true.mp hc t h1
  · exact h t h1

/-- Every histogram whose support and class sizes are listed in the table is impossible. -/
theorem hB_of_flatQ (vals : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1))
    (tabB : List (List ℕ × List (List ℕ))) (tabP : List QEntry) (hall : RestQ (flatQ tabB tabP) 0) :
    ∀ hv, memB tabB (present2 vals hv) = true → NoHist vals hv := by
  intro hv hm
  unfold memB at hm
  split at hm
  · rename_i e he
    have hp0 : (e.1 == (present2 vals hv).map Prod.fst) = true :=
      List.find?_some (p := fun (x : List ℕ × List (List ℕ)) => x.1 == (present2 vals hv).map Prod.fst) he
    have hp := eq_of_beq hp0
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some he)
    obtain ⟨j, hj, hsz⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hm)
    have hmem : (e.1, e.2[j], leafQ (tabP.getD i ([], [], [], [])) e.2[j] j) ∈ (flatQ tabB tabP).drop 0 := by
      rw [List.drop_zero]
      unfold flatQ
      rw [List.mem_flatMap]
      refine ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hei]), ?_⟩
      rw [List.mem_map]
      exact ⟨(e.2[j], j), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), rfl⟩
    have hz : qc e.1 e.2[j] (leafQ (tabP.getD i ([], [], [], [])) e.2[j] j) = true := hall _ hmem
    unfold qc at hz
    split at hz
    · rw [forceList_eq, forceList_eq, forceRows_eq, hsz, hp, ← profOf_present2] at hz
      exact noHist_of_fleaf vals hv hnd hlen hc hz
    · exact absurd hz (by decide)
  · exact absurd hm (by decide)

end LeapsInBounds.Proofs.BookRamseyGen
