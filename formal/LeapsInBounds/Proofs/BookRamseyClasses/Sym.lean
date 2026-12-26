module
public import LeapsInBounds.Proofs.BookRamseyClasses.Items
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover6
@[expose] public section
open Finset LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamseyClasses
set_option maxRecDepth 100000
def permsL : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (permsL t).flatMap fun p => (List.range (t + 1)).map fun i => p.insertIdx i t
def subsL : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (subsL t).flatMap fun S =>
      ((List.range 6).filter fun a => S.all fun b => Nat.blt b a).map fun a => S ++ [a]
def reorder (S p : List ℕ) : List ℕ := p.map fun i => S.getD i 0
theorem phis_subs : ∀ t < 5, (phisL 6 t).Perm
    ((subsL t).flatMap fun S => (permsL t).map (reorder S)) := by decide +kernel
theorem perms_ok : ∀ t < 5, ∀ p ∈ permsL t, p.length = t ∧ p.Nodup ∧ ∀ i ∈ p, i < t := by
  decide +kernel
theorem subs_ok : ∀ t < 5, ∀ S ∈ subsL t, S.length = t ∧ S.Nodup ∧ (∀ a ∈ S, a < 6)
    ∧ (restL 6 S).length = 6 - t := by decide +kernel
def permE (t : ℕ) (p : List ℕ) (e : ℕ) : ℕ := fromBits (p.map (fun i => e.testBit i) ++ [e.testBit t])
def permC (p : List ℕ) (c : ℕ) : ℕ := codeL c p [] 0
theorem getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem codeL_lt (H : ℕ) (S : List ℕ) : codeL H S [] 0 < 2 ^ tri S.length := by
  induction S using List.reverseRecOn with
  | nil => simp [codeL, tri]
  | append_singleton S y ih =>
    rw [codeL_append, Nat.zero_add, List.nil_append, List.length_append, List.length_singleton,
      tri_succ, pow_add]
    have h2 := extL_lt H S y
    calc _ < 2 ^ tri S.length + extL H S y * 2 ^ tri S.length := Nat.add_lt_add_right ih _
      _ = 2 ^ tri S.length * (extL H S y + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
theorem testBit_codeL (H : ℕ) (S : List ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b < S.length) :
    (codeL H S [] 0).testBit (pos a b) = H.testBit (pos (S.getD a 0) (S.getD b 0)) := by
  induction S using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton S x ih =>
    have e : codeL H (S ++ [x]) [] 0 = 2 ^ tri S.length * extL H S x + codeL H S [] 0 := by
      rw [codeL_append, Nat.zero_add, List.nil_append]; ring
    have p : pos a b = tri b + a := by
      rw [pos_comm]; unfold pos; rw [if_neg (by omega)]
    rw [List.length_append, List.length_singleton] at hb
    rw [e, Nat.testBit_two_pow_mul_add _ (codeL_lt H S), p]
    rcases Nat.lt_or_ge b S.length with q | q
    · have l : tri b + a < tri S.length := by
        have := tri_mono (show b + 1 ≤ S.length by omega)
        rw [tri_succ] at this
        omega
      have g : ∀ i < S.length, (S ++ [x]).getD i 0 = S.getD i 0 := fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [if_pos l, ← p, ih q, g a (by omega), g b q]
    · have q' : b = S.length := by omega
      have nl : ¬ tri b + a < tri S.length := by rw [q']; omega
      have gx : (S ++ [x]).getD b 0 = x := by
        rw [List.getD_eq_getElem?_getD, q', List.getElem?_concat_length]; rfl
      rw [if_neg nl, show tri b + a - tri S.length = a by rw [q']; omega, gx, extL,
        testBit_fromBits]
      rcases Nat.lt_or_ge a S.length with r | r
      · have ga : (S ++ [x]).getD a 0 = S[a] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left r, List.getElem?_eq_getElem r]; rfl
        rw [ga, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using r),
          List.getElem?_map, List.getElem?_eq_getElem r]
        show H.testBit (pos x S[a]) = _
        rw [pos_comm]
      · have r' : a = S.length := by omega
        have ga : (S ++ [x]).getD a 0 = x := by
          rw [List.getD_eq_getElem?_getD, r', List.getElem?_concat_length]; rfl
        rw [ga, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [r'])]
        simp [r', bitL]
theorem codeL_reorder (H : ℕ) (S p : List ℕ) (hp : ∀ i ∈ p, i < S.length) :
    codeL H (reorder S p) [] 0 = permC p (codeL H S [] 0) := by
  have len : (reorder S p).length = p.length := List.length_map ..
  refine Nat.eq_of_testBit_eq fun k => ?_
  have l1 := codeL_lt H (reorder S p)
  have l2 : permC p (codeL H S [] 0) < 2 ^ tri p.length := codeL_lt _ p
  rw [len] at l1
  rcases Nat.lt_or_ge k (tri p.length) with hk | hk
  swap
  · have q : 2 ^ tri p.length ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l1 q), Nat.testBit_lt_two_pow (lt_of_lt_of_le l2 q)]
  have split : ∀ n, ∀ k < tri n, ∃ a b, a ≤ b ∧ b < n ∧ pos a b = k := by
    intro n
    induction n with
    | zero => intro k h; simp [tri] at h
    | succ n ih =>
      intro k h
      rcases Nat.lt_or_ge k (tri n) with q | q
      · obtain ⟨a, b, x, y, e⟩ := ih k q
        exact ⟨a, b, x, by omega, e⟩
      · rw [tri_succ] at h
        refine ⟨k - tri n, n, by omega, by omega, ?_⟩
        rw [pos_comm]; unfold pos; rw [if_neg (by omega)]; omega
  obtain ⟨a, b, ab, hb, rfl⟩ := split _ _ hk
  have g : ∀ i < p.length, (reorder S p).getD i 0 = S.getD (p.getD i 0) 0 := fun i hi => by
    rw [reorder, getD_of_lt _ _ _ (by simpa using hi), List.getElem_map, getD_of_lt p i 0 hi]
  have mem : ∀ i < p.length, p.getD i 0 < S.length := fun i hi => by
    rw [getD_of_lt p i 0 hi]; exact hp _ (List.getElem_mem hi)
  rw [testBit_codeL H _ a b ab (by rw [len]; exact hb), g a (by omega), g b hb, permC,
    testBit_codeL _ p a b ab hb]
  have ma := mem a (by omega)
  have mb := mem b hb
  rcases le_total (p.getD a 0) (p.getD b 0) with q | q
  · rw [testBit_codeL H S _ _ q mb]
  · rw [pos_comm (p.getD a 0), testBit_codeL H S _ _ q ma, pos_comm]
theorem extL_reorder (H : ℕ) (S p : List ℕ) (t b : ℕ) (ht : S.length = t) (hp : ∀ i ∈ p, i < t) :
    extL H (reorder S p) b = permE t p (extL H S b) := by
  subst ht
  unfold extL permE reorder
  rw [List.map_map]
  congr 2
  · refine List.map_congr_left fun i hi => ?_
    have li := hp i hi
    rw [testBit_fromBits, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using li),
      List.getElem?_map, List.getElem?_eq_getElem li]
    simp only [Function.comp_apply, getD_of_lt S i 0 li]
    rfl
  · rw [testBit_fromBits, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
structure Lit where
  sigs : List (List ℕ)
  mats : List (List (List (List ℕ) × List (List ℕ)))
  orders : List (List (List (ℕ × ℕ)))
  act : List (List (List ℕ))
def Lit.sig (L : Lit) (t : ℕ) : List ℕ := L.sigs.getD t []
def Lit.mat (L : Lit) (t j : ℕ) : List (List ℕ) × List (List ℕ) := (L.mats.getD t []).getD j ([], [])
def Lit.order (L : Lit) (t c : ℕ) : List (ℕ × ℕ) := (L.orders.getD t []).getD c []
def Lit.action (L : Lit) (t r : ℕ) : List ℕ := (L.act.getD t []).getD r []
noncomputable section
def ent (M : List (List ℕ)) (i j : ℕ) : ℕ := nthD (nthD M i []) j 0
def mapL (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun b _ ih => f b :: ih) l
theorem mapL_eq (f : ℕ → ℕ) (l : List ℕ) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; rfl
def part (a0 a1 a2 : ℕ) (P : List (List ℕ)) (es : List ℕ) : ℕ :=
  a0 * ent P 0 0
    + a1 * sumMap (fun e => ent P 0 (e + 1) + ent P (e + 1) 0 + ent P (e + 1) (e + 1)) es
    + a2 * halfSum (fun x y => ent P (x + 1) (y + 1) + ent P (y + 1) (x + 1)) es
def atSet (L : Lit) (M Off H t : ℕ) (S : List ℕ) : ℕ :=
  forceNat (codeL H S [] 0) fun c => forceNats (mapL (extL H S) (restL 6 S)) fun es =>
    sumMap (fun q => forceNats (mapL (fun e => nthD (nthD (nthD L.act t []) q.1 []) e 0) es)
        fun es' =>
          let m := nthD (nthD L.mats t []) q.2 ([], [])
          Off + part (A0 M t) (A1 6 M t) (A2 6 M t) m.1 es'
            - part (A0 M t) (A1 6 M t) (A2 6 M t) m.2 es')
      (nthD (nthD L.orders t []) c [])
    + ((permsL t).length - (nthD (nthD L.orders t []) c []).length) * Off
def walkS (L : Lit) (M Off H : ℕ) : ℕ :=
  sumMap (fun t => sumMap (atSet L M Off H t) (subsL t)) (List.range 5)
def chkS (L : Lit) (M Off : ℕ) (bnd : List ℕ) (reps : List ℕ) : Bool :=
  allB (fun H => Nat.ble (walkS L M Off H) (nthD bnd (redsL 6 H) 0)) reps
end
def expected (L : Lit) (t c : ℕ) : List (ℕ × ℕ) :=
  (permsL t).zipIdx.filterMap fun q =>
    ((L.sig t).idxOf? (permC q.1 c)).map fun j => (q.2, j)
def ordersOk (L : Lit) (t a n : ℕ) : Bool :=
  (List.range' a n).all fun c => L.order t c == expected L t c
def actOk (L : Lit) (t : ℕ) : Bool :=
  (permsL t).zipIdx.all fun q =>
    (List.range (2 ^ (t + 1))).all fun e => (L.action t q.2).getD e 0 == permE t q.1 e
def entD (M : List (List ℕ)) (i k : ℕ) : ℕ := (M.getD i []).getD k 0
def matOk (L : Lit) (C : Case) (bm t j : ℕ) : Bool :=
  buildCases t ((L.sig t).getD j 0) (2 ^ (t + 1) + 1) [(1, C)]
    (matN (2 ^ (t + 1) + 1) fun _ _ => 0) (matN (2 ^ (t + 1) + 1) fun _ _ => 0) fun P N =>
    (List.range (2 ^ (t + 1) + 1)).all fun i => (List.range (2 ^ (t + 1) + 1)).all fun k =>
      (entN P i k + entD (L.mat t j).2 i k == entN N i k + entD (L.mat t j).1 i k)
        && Nat.ble (entD (L.mat t j).1 i k) bm && Nat.ble (entD (L.mat t j).2 i k) bm
def restOk (L : Lit) (C : Case) (t : ℕ) : Bool :=
  (List.range (2 ^ tri t)).all fun s => (L.sig t).contains s || (C.items t s).isEmpty
structure Checked (L : Lit) (C : Case) (Off bm : ℕ) : Prop where
  orders : ∀ t < 5, ∀ c < 2 ^ tri t, L.order t c = expected L t c
  act : ∀ t < 5, actOk L t = true
  mats : ∀ t < 5, ∀ j < (L.sig t).length, matOk L C bm t j = true
  rest : ∀ t < 5, restOk L C t = true
  small : ∀ t < 5, coefT 6 C.M t * (bm : ℤ) ≤ Off
theorem pairSum_congr (f g : ℕ → ℕ → ℤ) (es : List ℕ)
    (h : ∀ i ∈ es, ∀ j ∈ es, f i j = g i j) : pairSum f es = pairSum g es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.mem_cons_self ..
    have sub : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem _ hz
    simp only [pairSum]
    rw [ih fun i hi j hj => h i (sub i hi) j (sub j hj)]
    congr 2
    exact List.map_congr_left fun z hz => by
      rw [h x hx z (sub z hz), h z (sub z hz) x hx]
theorem termQ_congr (z M t : ℕ) (f g : ℕ → ℕ → ℤ) (es : List ℕ) (n : ℕ)
    (h : ∀ i j, i < n + 1 → j < n + 1 → f i j = g i j) (lt : ∀ e ∈ es, e < n) :
    termQ z M t f es = termQ z M t g es := by
  unfold termQ
  have a : (es.map fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1))
      = es.map fun e => g 0 (e + 1) + g (e + 1) 0 + g (e + 1) (e + 1) :=
    List.map_congr_left fun e he => by
      have := lt e he
      rw [h 0 (e + 1) (by omega) (by omega), h (e + 1) 0 (by omega) (by omega),
        h (e + 1) (e + 1) (by omega) (by omega)]
  have b : pairSum (fun e e' => f (e + 1) (e' + 1)) es
      = pairSum (fun e e' => g (e + 1) (e' + 1)) es :=
    pairSum_congr _ _ _ fun i hi j hj => by
      have := lt i hi
      have := lt j hj
      exact h _ _ (by omega) (by omega)
  rw [h 0 0 (by omega) (by omega), a, b]
theorem part_sub (z M t : ℕ) (P N : List (List ℕ)) (es : List ℕ) :
    (part (A0 M t) (A1 z M t) (A2 z M t) P es : ℤ) - (part (A0 M t) (A1 z M t) (A2 z M t) N es : ℤ)
      = termQ z M t (fun i j => (ent P i j : ℤ) - (ent N i j : ℤ)) es := by
  have a0 : ((A0 M t : ℕ) : ℤ) = alpha0 M t := Int.toNat_of_nonneg (alpha0_nonneg _ _)
  have a1 : ((A1 z M t : ℕ) : ℤ) = alpha1 z M t := Int.toNat_of_nonneg (alpha1_nonneg _ _ _)
  have a2 : ((A2 z M t : ℕ) : ℤ) = alpha2 z M t := Int.toNat_of_nonneg (alpha2_nonneg _ _ _)
  have s : ∀ (X : List (List ℕ)) (l : List ℕ),
      (sumMap (fun e => ent X 0 (e + 1) + ent X (e + 1) 0 + ent X (e + 1) (e + 1)) l : ℤ)
        = (l.map fun e => (ent X 0 (e + 1) : ℤ) + ent X (e + 1) 0 + ent X (e + 1) (e + 1)).sum := by
    intro X l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [sumMap_cons, List.map_cons, List.sum_cons, ← ih]
      push_cast
      ring
  have h : ∀ (X : List (List ℕ)),
      (halfSum (fun x y => ent X (x + 1) (y + 1) + ent X (y + 1) (x + 1)) es : ℤ)
        = pairSum (fun x y => (ent X (x + 1) (y + 1) : ℤ)) es := by
    intro X
    rw [halfSum_pair (fun x y => (ent X (x + 1) (y + 1) : ℤ)) _ 0 es
      (fun x _ y _ => by push_cast; ring), mul_zero, add_zero]
  have d : pairSum (fun x y => (ent P (x + 1) (y + 1) : ℤ) - (ent N (x + 1) (y + 1) : ℤ)) es
      = pairSum (fun x y => (ent P (x + 1) (y + 1) : ℤ)) es
        - pairSum (fun x y => (ent N (x + 1) (y + 1) : ℤ)) es := by
    have := pairSum_add_mul (fun x y => (ent P (x + 1) (y + 1) : ℤ))
      (fun x y => (ent N (x + 1) (y + 1) : ℤ)) (-1) es
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  have m : ∀ l : List ℕ, (l.map fun e => ((ent P 0 (e + 1) : ℤ) - ent N 0 (e + 1))
        + ((ent P (e + 1) 0 : ℤ) - ent N (e + 1) 0)
        + ((ent P (e + 1) (e + 1) : ℤ) - ent N (e + 1) (e + 1))).sum
      = (l.map fun e => (ent P 0 (e + 1) : ℤ) + ent P (e + 1) 0 + ent P (e + 1) (e + 1)).sum
        - (l.map fun e => (ent N 0 (e + 1) : ℤ) + ent N (e + 1) 0 + ent N (e + 1) (e + 1)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  unfold part termQ
  rw [d, m]
  push_cast
  rw [s, s, h, h, a0, a1, a2]
  ring
theorem walk_eq (L : Lit) (C : Case) (Off bm : ℕ) (ok : Checked L C Off bm) (H : ℕ) :
    (walkS L C.M Off H : ℤ) = valueQ 6 C H + 517 * Off := by
  set M := C.M with hM
  have level : ∀ t < 5, (sumMap (atSet L M Off H t) (subsL t) : ℤ)
      = ((phisL 6 t).map fun φ => tv 6 C M H t φ + (Off : ℤ)).sum := by
    intro t ht
    set F : List ℕ → ℤ := fun φ => tv 6 C M H t φ + (Off : ℤ) with hF
    have perm := ((phis_subs t ht).map F).sum_eq
    rw [perm, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    have one : ∀ S ∈ subsL t,
        (atSet L M Off H t S : ℤ) = (((permsL t).map (reorder S)).map F).sum := by
      intro S hS
      obtain ⟨lenS, ndS, ltS, rest⟩ := subs_ok t ht S hS
      set c := codeL H S [] 0 with hc
      set es := (restL 6 S).map (extL H S) with hes
      have clt : c < 2 ^ tri t := lenS ▸ codeL_lt H S
      have eslt : ∀ e ∈ es, e < 2 ^ (t + 1) := fun e he => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
        exact lenS ▸ extL_lt H S a
      set V : ℕ × ℕ → ℕ := fun q =>
        Off + part (A0 M t) (A1 6 M t) (A2 6 M t) (L.mat t q.2).1
            (es.map fun e => (L.action t q.1).getD e 0)
          - part (A0 M t) (A1 6 M t) (A2 6 M t) (L.mat t q.2).2
              (es.map fun e => (L.action t q.1).getD e 0) with hV
      have walk : atSet L M Off H t S
          = sumMap V (L.order t c) + ((permsL t).length - (L.order t c).length) * Off := by
        unfold atSet
        simp only [forceNat_eq, forceNats_eq, mapL_eq, nthD_eq]
        rfl
      set G : List ℕ × ℕ → ℕ := fun q =>
        (((L.sig t).idxOf? (permC q.1 c)).map fun j => V (q.2, j)).getD Off with hG
      have filt : ∀ l : List (List ℕ × ℕ),
          sumMap V (l.filterMap fun q => ((L.sig t).idxOf? (permC q.1 c)).map fun j => (q.2, j))
            + (l.length - (l.filterMap fun q =>
                ((L.sig t).idxOf? (permC q.1 c)).map fun j => (q.2, j)).length) * Off
          = sumMap G l := by
        intro l
        induction l with
        | nil => simp [sumMap]
        | cons a l ih =>
          have le := List.length_filterMap_le (fun q : List ℕ × ℕ =>
            ((L.sig t).idxOf? (permC q.1 c)).map fun j => (q.2, j)) l
          rw [sumMap_cons, ← ih, List.length_cons, List.filterMap_cons]
          cases h : (L.sig t).idxOf? (permC a.1 c) with
          | none =>
            have g : G a = Off := by simp [hG, h]
            simp only [Option.map_none, g]
            rw [Nat.sub_add_comm le, Nat.add_mul, one_mul]
            omega
          | some j =>
            have g : G a = V (a.2, j) := by simp [hG, h]
            simp only [Option.map_some, g, sumMap_cons, List.length_cons, Nat.add_sub_add_right]
            omega
      have total : atSet L M Off H t S = sumMap G (permsL t).zipIdx := by
        rw [walk, ok.orders t ht c clt, expected, ← filt, List.length_zipIdx]
      have each : ∀ q ∈ (permsL t).zipIdx, (G q : ℤ) = F (reorder S q.1) := by
        intro q hq
        obtain ⟨p, r⟩ := q
        have pm : p ∈ permsL t := by
          have := List.mem_map_of_mem (f := Prod.fst) hq
          rwa [List.zipIdx_map_fst] at this
        obtain ⟨lenp, ndp, ltp⟩ := perms_ok t ht p pm
        set es' := es.map (permE t p) with hes'
        have es'lt : ∀ e ∈ es', e < 2 ^ (t + 1) := fun e he => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
          refine lt_of_lt_of_eq (fromBits_lt _) ?_
          rw [List.length_append, List.length_map, lenp]; rfl
        have len' : es'.length = 6 - t := by rw [hes', hes, List.length_map, List.length_map, rest]
        have act : es.map (fun e => (L.action t r).getD e 0) = es' := by
          refine List.map_congr_left fun e he => ?_
          have a := List.all_eq_true.mp (ok.act t ht) (p, r) hq
          exact eq_of_beq (List.all_eq_true.mp a e (List.mem_range.mpr (eslt e he)))
        have code' : codeL H (reorder S p) [] 0 = permC p c :=
          codeL_reorder H S p (fun i hi => lenS ▸ ltp i hi)
        have ext' : (restL 6 (reorder S p)).map (extL H (reorder S p)) = es' := by
          have same : restL 6 (reorder S p) = restL 6 S := by
            unfold restL
            refine List.filter_congr fun a _ => ?_
            have m : a ∈ reorder S p ↔ a ∈ S := by
              have sub : (reorder S p).Subperm S := by
                refine List.subperm_of_subset ?_ ?_
                · refine List.Nodup.map_on (fun x hx y hy e => ?_) ndp
                  have lx : x < S.length := lenS ▸ ltp x hx
                  have ly : y < S.length := lenS ▸ ltp y hy
                  rw [getD_of_lt S x 0 lx, getD_of_lt S y 0 ly] at e
                  exact (ndS.getElem_inj_iff).mp e
                · intro y hy
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                  have lx : x < S.length := lenS ▸ ltp x hx
                  rw [getD_of_lt S x 0 lx]; exact List.getElem_mem lx
              have perm : (reorder S p).Perm S :=
                sub.perm_of_length_le (by rw [reorder, List.length_map, lenp, lenS])
              exact perm.mem_iff
            simp [m]
          rw [same, hes', hes, List.map_map]
          exact List.map_congr_left fun b _ => extL_reorder H S p t b lenS ltp
        have FQ : F (reorder S p)
            = termQ 6 M t (qform (C.items t (permC p c))) es' + (Off : ℤ) := by
          simp only [hF, tv, code', ext']
        have clt' : permC p c < 2 ^ tri t := lenp ▸ codeL_lt c p
        rw [FQ]
        cases h : (L.sig t).idxOf? (permC p c) with
        | none =>
          have g : G (p, r) = Off := by simp [hG, h]
          have nm : permC p c ∉ L.sig t := by
            simpa [List.idxOf?_eq_none_iff] using h
          have e := List.all_eq_true.mp (ok.rest t ht) _ (List.mem_range.mpr clt')
          rw [Bool.or_eq_true, List.contains_iff_mem] at e
          have nil : C.items t (permC p c) = [] := by
            rw [← List.isEmpty_iff]; exact e.resolve_left nm
          have z : qform (C.items t (permC p c)) = fun _ _ => 0 := by
            funext i j; rw [nil]; rfl
          rw [g, z, termQ_zero, zero_add]
        | some j =>
          have g : G (p, r) = V (r, j) := by simp [hG, h]
          rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
          obtain ⟨jlt, hj, -⟩ := h
          have sj : (L.sig t).getD j 0 = permC p c := by
            rw [getD_of_lt _ _ _ jlt]; exact eq_of_beq hj
          have mok := ok.mats t ht j jlt
          unfold matOk at mok
          rw [sj, buildCases_eq] at mok
          have cell : ∀ i k, i < 2 ^ (t + 1) + 1 → k < 2 ^ (t + 1) + 1 →
              ((ent (L.mat t j).1 i k : ℤ) - (ent (L.mat t j).2 i k : ℤ)
                  = qform (C.items t (permC p c)) i k)
              ∧ ent (L.mat t j).1 i k ≤ bm ∧ ent (L.mat t j).2 i k ≤ bm := by
            intro i k hi hk
            have a := List.all_eq_true.mp (List.all_eq_true.mp mok i (List.mem_range.mpr hi)) k
              (List.mem_range.mpr hk)
            simp only [Bool.and_eq_true, beq_iff_eq] at a
            obtain ⟨⟨a, b⟩, d⟩ := a
            have pm' : ∀ X : List (List ℕ), entD X i k = ent X i k := fun X => by
              simp only [entD, ent, nthD_eq]
            rw [pm', pm', entN_mat _ _ _ _ hi hk, entN_mat _ _ _ _ hi hk] at a
            rw [pm'] at b d
            have pq : ((packP t (permC p c) [(1, C)] i k : ℕ) : ℤ)
                - ((packN t (permC p c) [(1, C)] i k : ℕ) : ℤ)
                = qform (C.items t (permC p c)) i k := by
              rw [packP_sub_packN]
              simp [packQ, dotZ]
            refine ⟨?_, Nat.le_of_ble_eq_true b, Nat.le_of_ble_eq_true d⟩
            have a' := congrArg (fun x : ℕ => (x : ℤ)) a
            simp only [Nat.cast_add, Nat.zero_add] at a'
            omega
          have q1 : (V (r, j) : ℤ)
              = termQ 6 M t (qform (C.items t (permC p c))) es' + (Off : ℤ) := by
            have tq : termQ 6 M t (fun i k => (ent (L.mat t j).1 i k : ℤ)
                - (ent (L.mat t j).2 i k : ℤ)) es'
                = termQ 6 M t (qform (C.items t (permC p c))) es' :=
              termQ_congr 6 M t _ _ es' (2 ^ (t + 1))
                (fun i k hi hk => (cell i k hi hk).1) es'lt
            have bound : |termQ 6 M t (qform (C.items t (permC p c))) es'| ≤ (Off : ℤ) := by
              rw [← tq]
              refine le_trans (abs_termQ_le 6 M t (by omega) _ (bm : ℤ) es' (fun i k hi hk => ?_)
                es'lt len') (ok.small t ht)
              obtain ⟨_, x, y⟩ := cell i k hi hk
              rw [abs_le]
              omega
            have ps := part_sub 6 M t (L.mat t j).1 (L.mat t j).2 es'
            rw [tq] at ps
            have lo := (abs_le.mp bound).1
            simp only [hV, act]
            omega
          rw [g, q1]
      have cast : ∀ l : List (List ℕ × ℕ), (∀ q ∈ l, (G q : ℤ) = F (reorder S q.1)) →
          (sumMap G l : ℤ) = (l.map fun q => F (reorder S q.1)).sum := by
        intro l
        induction l with
        | nil => simp [sumMap]
        | cons a l ih =>
          intro hl
          rw [sumMap_cons, Nat.cast_add, hl a (List.mem_cons_self ..),
            ih fun x hx => hl x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons]
      rw [total, List.map_map, cast _ each]
      have m : (permsL t).zipIdx.map Prod.fst = permsL t := List.zipIdx_map_fst ..
      conv_rhs => rw [← m, List.map_map]
      rfl
    have cast : ∀ l : List (List ℕ), (∀ S ∈ l, S ∈ subsL t) →
        (sumMap (atSet L M Off H t) l : ℤ)
          = (l.map (List.sum ∘ fun S => ((permsL t).map (reorder S)).map F)).sum := by
      intro l
      induction l with
      | nil => simp [sumMap]
      | cons a l ih =>
        intro hl
        rw [sumMap_cons, Nat.cast_add, one a (hl a (List.mem_cons_self ..)),
          ih fun x hx => hl x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons]
        rfl
    exact cast _ fun _ h => h
  have shift : ∀ t : ℕ, ((phisL 6 t).map fun φ => tv 6 C M H t φ + (Off : ℤ)).sum
      = ((phisL 6 t).map (tv 6 C M H t)).sum + (phisL 6 t).length * (Off : ℤ) := by
    intro t
    rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have r : List.range 5 = [0, 1, 2, 3, 4] := by decide
  have v : valueQ 6 C H = ([0, 1, 2, 3, 4].map fun t => ((phisL 6 t).map (tv 6 C M H t)).sum).sum := by
    rw [← r]; rfl
  unfold walkS
  rw [r, v]
  simp only [sumMap_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show ∀ f : ℕ → ℕ, sumMap f [] = 0 from fun _ => rfl, Nat.add_zero, Nat.cast_add]
  rw [level 0 (by norm_num), level 1 (by norm_num), level 2 (by norm_num), level 3 (by norm_num),
    level 4 (by norm_num), shift, shift, shift, shift, shift,
    show (phisL 6 0).length = 1 by decide, show (phisL 6 1).length = 6 by decide,
    show (phisL 6 2).length = 30 by decide, show (phisL 6 3).length = 120 by decide,
    show (phisL 6 4).length = 360 by decide +kernel]
  push_cast
  ring
theorem ok_of_chk (L : Lit) (C : Case) (Off bm : ℕ) (ok : Checked L C Off bm) (bnd : List ℕ)
    (reps : List ℕ) (h : chkS L C.M Off bnd reps = true)
    (hb : ∀ k < 7, (bnd.getD k 0 : ℤ) = C.bnd.getD k 0 + 517 * Off) :
    ∀ H ∈ reps, valueQ 6 C H ≤ C.bnd.getD (redsL 6 H) 0 := by
  intro H hH
  have a := Nat.le_of_ble_eq_true (allB_mem _ _ h H hH)
  rw [nthD_eq] at a
  have k7 : redsL 6 H < 7 := by
    have : redsL 6 H ≤ 6 := by
      unfold redsL
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega
  have e := hb _ k7
  have w := walk_eq L C Off bm ok H
  have a' : (walkS L C.M Off H : ℤ) ≤ (bnd.getD (redsL 6 H) 0 : ℤ) := by exact_mod_cast a
  omega
theorem all_chunks (P : ℕ → Prop) (k n : ℕ) {l : List ℕ} (big : l.length ≤ k * n)
    (h : ∀ j < n, ∀ x ∈ (l.drop (k * j)).take k, P x) : ∀ x ∈ l, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have dm := Nat.div_add_mod i k
  have md := Nat.mod_lt i kpos
  have jlt : i / k < n := by
    rw [Nat.div_lt_iff_lt_mul kpos, Nat.mul_comm]
    omega
  refine h (i / k) jlt _ ?_
  rw [List.mem_iff_getElem]
  have len : i % k < ((l.drop (k * (i / k))).take k).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i % k, len, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  congr 1
theorem orders_of (L : Lit) (t step n total : ℕ) (hs : 0 < step) (big : total ≤ step * n)
    (h : ∀ k < n, ordersOk L t (step * k) (min step (total - step * k)) = true)
    (ht : total = 2 ^ tri t := by decide) :
    ∀ c < 2 ^ tri t, L.order t c = expected L t c := by
  intro c hc
  rw [← ht] at hc
  have dm := Nat.div_add_mod c step
  have md := Nat.mod_lt c hs
  have k : c / step < n := by
    rw [Nat.div_lt_iff_lt_mul hs, Nat.mul_comm]
    omega
  have a := List.all_eq_true.mp (h _ k) c (by
    rw [List.mem_range'_1]
    omega)
  exact eq_of_beq a
def Item.isSize : Item → Bool
  | .size _ _ => true
  | _ => false
def noSize (items : Items) (t : ℕ) : Bool :=
  (List.range (2 ^ tri t)).all fun s => (items t s).all fun it => !it.isSize
theorem tri_k (p : Prm) (w t sig : ℕ) (it : Item) (h : it.isSize = false) :
    it.tri { p with k := w } t sig = it.tri p t sig := by
  cases it <;> first | rfl | simp [Item.isSize] at h
theorem excluded_any {z : ℕ} (hz : z ≤ 6) (m : Moves z) (reps : List ℕ) (f : full z reps = true)
    (p : Prm) (items : Items) (bnd : List ℤ) (salt w : ℕ)
    (ns : ∀ t < z - 1, noSize items t = true)
    (ok : ∀ H ∈ reps, valueQ z (mkCase p items bnd salt) H ≤ bnd.getD (redsL z H) 0)
    (neg : cb w (p.M : ℤ) z (fun i => bnd.getD i 0) < 0) :
    Excluded z (mkCase { p with k := w } items bnd salt) := by
  refine excluded hz m reps f _ (fun H hH => ?_) neg
  have same : valueQ z (mkCase { p with k := w } items bnd salt) H
      = valueQ z (mkCase p items bnd salt) H := by
    unfold valueQ
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have ht5 : t < z - 1 := List.mem_range.mp ht
    congr 1
    refine List.map_congr_left fun φ hφ => ?_
    have lt := codeL_lt_of_mem z H t φ hφ
    have e : (mkCase { p with k := w } items bnd salt).items t (codeL H φ [] 0)
        = (mkCase p items bnd salt).items t (codeL H φ [] 0) := by
      refine List.map_congr_left fun it hit => tri_k p w _ _ it ?_
      have a := List.all_eq_true.mp (List.all_eq_true.mp (ns t ht5) _ (List.mem_range.mpr lt)) it hit
      simpa using a
    unfold tv
    rw [e]
    rfl
  rw [same]
  exact ok H hH
theorem values_of_packed {z B M : ℕ} (hz : 2 ≤ z) (hS : shiftTot z ≤ 3000) (hB : 33 ≤ B)
    (cs : List Case) (hcs : cs.length ≤ 64) (ok : cs.all (caseOk z B M) = true) (reps : List ℕ)
    (k n : ℕ) (big : reps.length ≤ k * n)
    (h : ∀ j < n, packedOk z B M cs ((reps.drop (k * j)).take k) = true)
    (C : Case) (hC : C ∈ cs) : ∀ H ∈ reps, valueQ z C H ≤ C.bnd.getD (redsL z H) 0 :=
  all_chunks _ k n big fun j hj => repsOk_of_packed z B M hz hS hB cs hcs ok _ (h j hj) C hC
end LeapsInBounds.Proofs.BookRamseyClasses
