module
public import LeapsInBounds.Proofs.B410.Trace

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Ext
open Finset Generate Lanes LeapsInBounds.Proofs.B410.Dual

def aug (g : Rows) (m i : ℕ) := if i = 12 then m else g i

def price (g : Rows) (m : ℕ) (d : Term) : ℤ :=
  if d.i = 12 then
    let s : ℤ := countBits 12 m
    let p : ℤ := countBits 12 (m &&& g d.j)
    if d.j = 12 then 12-s
    else if m.testBit d.j then 3-p
    else s + (countBits 12 (g d.j) : ℤ) - 2 - p
  else rhs 12 g d - indicator g d m

def fit (ts : List Term) := ts.all fun d => d.i ≤ 12 && (d.j < 12 || d.i == 12 && d.j == 12)

def bill (g : Rows) (m : ℕ) : List Term → ℤ
  | [] => 0
  | d::ds => d.w * price g m d + bill g m ds

variable {A : M} {u w : V} (t : Root A 12 u)

def col (w z : V) := t.red.row A z + if A w z = 1 then 4096 else 0

theorem col_lo (z : V) {j} (hj : j < 12) :
    (col t w z).testBit j = (t.red.row A z).testBit j := by
  unfold col
  split
  · rw [add_comm,show 4096 = 2^12 by decide,Nat.testBit_two_pow_add_gt hj]
  simp

theorem col_hi (w z : V) : (col t w z).testBit 12 = decide (A w z = 1) := by
  have hn : t.red.row A z < 2^12 := mask_lt _ _
  unfold col
  split
  next h =>
    rw [add_comm,show 4096 = 2^12 by decide,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hn,decide_eq_true h]
    rfl
  next h => rw [add_zero,Nat.testBit_lt_two_pow hn,decide_eq_false h]

theorem red_bit (z) {j} (hj : j < 12) :
    (bit (col t w z) j : ℤ) = A (t.red.atV j) z := by
  rw [bit,col_lo t z hj]
  exact (t.red.entry t.avoid z hj).trans (t.avoid.symm _ _)

theorem top_bit (w z) : (bit (col t w z) 12 : ℤ) = A w z := by
  rw [bit,col_hi]
  rcases t.avoid.binary w z with e | e <;> simp [e]

theorem one (hw : w ∈ blueSet A u) (d : Term) (hi : d.i ≤ 12)
    (hj : d.j < 12 ∨ d.i = 12 ∧ d.j = 12) :
    let m := t.red.row A w
    (∑ z ∈ (blueSet A u).erase w, (indicator (aug (full t) m) d (col t w z) : ℤ)) ≤
      price (full t) m d := by
  let m := t.red.row A w
  let B := blueSet A u
  let R := redSet A u
  have h := t.avoid
  have size : (countBits 12 m : ℤ) = toSet A R w := t.red.size h w
  have eq (i) (hi : i < 12) : full t i = t.graph i := ite_eq_left hi
  by_cases e : d.i = 12
  · have au : aug (full t) m d.i = m := ite_eq_left e
    dsimp only
    rw [price,ite_eq_left e]
    by_cases f : d.j = 12
    · have he : hit (aug (full t) m) d = true := by simp [hit,e,f]
      have le : toSet A B w ≤ 12 - toSet A R w := by
        have h1 := t.max w
        rw [deg,split_univ h u,h.symm w u,(mem_filter.mp hw).2.2,t.degree] at h1
        change 0 + toSet A R w + toSet A B w ≤ (12 : ℕ) at h1
        omega
      rw [ite_eq_left f,size]
      refine le_trans ?_ le
      rw [toSet,← add_sum_erase _ _ hw,h.loopless,zero_add]
      apply le_of_eq
      apply sum_congr rfl
      intro z _
      rw [indicator,ite_eq_left he,e,f,Nat.cast_mul,top_bit]
      rcases h.binary w z with hz | hz <;> simp [hz]
    have j := hj.resolve_right (fun k => f k.2)
    let v := t.red.atV d.j
    have ne : w ≠ v := by
      have := t.hit j
      have := (mem_filter.mp hw).2.2
      unfold v; intro eq; subst w; omega
    have hit' : hit (aug (full t) m) d = decide (A w v = 1) := by
      unfold hit
      rw [au,show (d.i == d.j) = false from beq_eq_false_iff_ne.mpr (by omega),Bool.false_or]
      exact t.red.test _ j
    have cj : (countBits 12 (m &&& full t d.j) : ℤ) = commonIn A R w v := by
      rw [eq _ j]; exact t.red.joint h w v
    have dj : (countBits 12 (full t d.j) : ℤ) = toSet A R v := by
      rw [eq _ j]; exact t.red.size h v
    have bm : m.testBit d.j = decide (A w v = 1) := t.red.test _ j
    have split := joint_split h u w v
    rw [h.symm w u,(mem_filter.mp hw).2.2,zero_mul,zero_add] at split
    rw [ite_eq_right f,bm,cj,dj,size]
    rcases h.binary w v with wv | wv
    · have hb := h.blue_cap w v ne wv
      rw [blue_common_on_pair h _ _ ne,wv] at hb
      have dw : deg A w = 0 + toSet A R w + toSet A B w := by
        rw [deg,split_univ h u,h.symm w u,(mem_filter.mp hw).2.2]; rfl
      have dv : deg A v = 1 + toSet A R v + toSet A B v := by
        rw [deg,split_univ h u,h.symm v u,t.hit j]; rfl
      have ex := blueIn_expand (A:=A) B w v
      have cb : (B.card : ℤ) = 15 := by exact_mod_cast t.blueCard
      have vw := (h.symm v w).trans wv
      have sum : blueIn A B w v = 1 + ∑ z ∈ B.erase w, (1-A w z)*(1-A v z) := by
        rw [blueIn,← add_sum_erase _ _ hw,h.loopless,vw]; ring
      rw [wv,ite_eq_right (by decide : ¬ decide ((0 : ℤ) = 1) = true)]
      refine le_trans (b := ∑ z ∈ B.erase w, (1-A w z)*(1-A v z)) ?_ ?_
      · apply le_of_eq; apply sum_congr rfl
        intro z _
        rw [indicator,hit',wv,ite_eq_right (by decide : ¬ decide ((0 : ℤ) = 1) = true),e,
          Nat.cast_mul,Nat.cast_sub (bit_le _ _),Nat.cast_sub (bit_le _ _),top_bit,red_bit t z j,
          Nat.cast_one]
      unfold R B at *
      omega
    have red := h.red_cap _ _ wv
    have s : commonIn A B w v = ∑ z ∈ B.erase w, A w z * A v z := by
      rw [commonIn,← add_sum_erase _ _ hw,h.loopless,zero_mul,zero_add]
    rw [wv,ite_eq_left (by decide : decide ((1 : ℤ) = 1) = true)]
    apply le_trans (b:=commonIn A B w v)
    · rw [s]; apply le_of_eq; apply sum_congr rfl; intro z _
      rw [indicator,hit',wv,ite_eq_left (by decide : decide ((1 : ℤ) = 1) = true),
        e,Nat.cast_mul,top_bit,red_bit t z j]
    unfold B R; omega
  have j := hj.resolve_right (fun k => e k.1)
  have i : d.i < 12 := by omega
  have hi' : hit (aug (full t) m) d = hit t.graph d := by simp [hit,aug,e,eq _ i]
  have z (v) : indicator (aug (full t) m) d (col t w v) = indicator t.graph d (t.red.row A v) := by
    simp only [indicator,hi',bit,col_lo t v i,col_lo t v j]
  have ub := term_sum t d i j
  rw [← add_sum_erase _ _ hw] at ub
  dsimp only
  simp only [show ∀ v, indicator (aug (full t) (t.red.row A w)) d (col t w v) = _ from z]
  simp only [price,e,↓reduceIte,rhs,indicator,hit,eq _ i,eq _ j] at ub ⊢
  exact le_sub_iff_add_le'.mpr ub

end Ext

namespace Ext
open Finset Generate Lanes LeapsInBounds.Proofs.B410.Dual

def Inside {A : M} {u : V} (t : Root A 12 u) (D : ℕ) :=
  ∀ z ∈ blueSet A u, D.testBit (32*t.red.row A z) = true

def covers (r : ℕ) (g : Rows) (D y : ℕ) (ts : List Term) :=
  valid r ts && wt ts < 2^31 && y < 2^31 &&
  ge 31 r (words r g ts) (y * units 32 r) &&& D == D

theorem cover_le {r g D y ts} (ok : covers r g D y ts = true)
    {m} (hm : m < 2^r) (hd : Nat.testBit D (32*m) = true) : y ≤ eval g m ts := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hv,hw⟩,hy⟩,he⟩ := ok
  have hp := congrArg (fun z : ℕ => z.testBit (32*m)) he
  rw [Nat.testBit_and,hd,Bool.and_true,words_eq hv,scalar,
      test_ge hm (fun i _ => (eval_le g i ts).trans_lt hw) (fun _ _ => hy)] at hp
  exact of_decide_eq_true hp

def kill (g : Rows) (D m y : ℕ) (ts : List Term) :=
  fit ts && bill g m ts < 14 * (y : ℤ) &&
    covers 13 (aug g m) (D ||| (D <<< 131072)) y ts

variable {A : M} {u w : V} (t : Root A 12 u) {D : ℕ}

theorem bill_bound (hw : w ∈ blueSet A u) {ts} (h : fit ts = true) :
    (∑ z ∈ (blueSet A u).erase w, (eval (aug (full t) (t.red.row A w)) (col t w z) ts : ℤ))
      ≤ bill (full t) (t.red.row A w) ts := by
  induction ts with
  | nil => simp [eval,bill]
  | cons d ds ih =>
    simp only [fit,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    simp only [eval,bill,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (one t hw d h.1.1 h.1.2) (by positivity)) (ih h.2)

theorem kill_sound (ds : Inside t D) (hw : w ∈ blueSet A u) {y ts}
    (ok : kill (full t) D (t.red.row A w) y ts = true) : False := by
  simp only [kill,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h (z) (hz : z ∈ (blueSet A u).erase w) :
      (y : ℤ) ≤ eval (aug (full t) (t.red.row A w)) (col t w z) ts := by
    have d := ds z (mem_erase.mp hz).2
    have hm : t.red.row A z < 2^12 := mask_lt _ _
    apply Nat.cast_le.mpr
    apply cover_le ok.2
    · unfold col; split <;> omega
    rw [Nat.testBit_or]
    unfold col
    split
    · rw [Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 32 * (t.red.row A z + 4096) ≥ 131072),Bool.true_and,show 32*(t.red.row A z+4096)-131072 =
        32*t.red.row A z by omega]
      exact d
    · simp [d]
  have low := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hw,t.blueCard] at low
  exact ok.1.2.not_ge ((show 14*(y : ℤ) ≤ _ by exact low).trans (bill_bound t hw ok.1.1))

def small := ge 31 12 (7 * units 32 12) (countWord 32 12 4095)

theorem small_in : Inside t small := by
  intro z hz
  have hm : t.red.row A z < 2^12 := mask_lt _ _
  rw [small,scalar,show 4095 = (1 <<< 12) - (1 : ℕ) by decide,countWord_eq]
  simp only [count_ones]
  rw [test_ge hm (fun _ _ => by decide) (fun i _ => (count_le 12 i).trans_lt (by decide)),
    decide_eq_true_eq]
  have hs := (t.red.size t.avoid z).trans_le (t.outside hz).1
  omega

theorem bound_full {ts} (hv : valid 12 ts = true) :
    (∑ z ∈ blueSet A u, (eval (full t) (t.red.row A z) ts : ℤ)) ≤ cost 12 (full t) ts := by
  induction ts with
  | nil => simp [eval,cost]
  | cons d l ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    have ei : full t d.i = t.graph d.i := ite_eq_left hv.1.1
    have ej : full t d.j = t.graph d.j := ite_eq_left hv.1.2
    simp only [eval,cost,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
    apply add_le_add _ (ih hv.2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [indicator,rhs,hit,ei,ej] using! term_sum t d hv.1.1 hv.1.2

def face (g : Rows) (y : ℕ) (ts : List Term) :=
  small &&& ge 31 12 (y * units 32 12) (words 12 g ts)

theorem on_face {y ts} (ok : covers 12 (full t) small y ts = true)
    (costEq : cost 12 (full t) ts = 15 * (y : ℤ)) : Inside t (face (full t) y ts) := by
  have low (z) (hz : z ∈ blueSet A u) : (y : ℤ) ≤ eval (full t) (t.red.row A z) ts :=
    Nat.cast_le.mpr (cover_le ok (mask_lt _ _) (small_in t z hz))
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ub := bound_full t ok.1.1.1
  rw [costEq] at ub
  have eq := (sum_eq_sum_iff_of_le low).mp (le_antisymm (sum_le_sum low) (by
    rw [sum_const,nsmul_eq_mul,t.blueCard]; exact ub))
  intro z hz
  have hm : t.red.row A z < 2^12 := mask_lt _ _
  rw [face,Nat.testBit_and,small_in t z hz,Bool.true_and,scalar,words_eq ok.1.1.1,
    test_ge hm (fun _ _ => ok.1.2) (fun i _ => (eval_le _ i ts).trans_lt ok.1.1.2),
    decide_eq_true_eq]
  exact Nat.cast_le.mp (eq z hz).ge

theorem finish {y ts} (d : Inside t D) (ok : covers 12 (full t) D y ts = true)
    (lt : cost 12 (full t) ts < 15 * (y : ℤ)) : False := by
  have low (z) (hz : z ∈ blueSet A u) : (y : ℤ) ≤ eval (full t) (t.red.row A z) ts :=
    Nat.cast_le.mpr (cover_le ok (mask_lt _ _) (d z hz))
  simp only [covers,Bool.and_eq_true] at ok
  have q := (sum_le_sum low).trans (bound_full t ok.1.1.1)
  rw [sum_const,nsmul_eq_mul,t.blueCard] at q
  exact lt.not_ge q

end Ext

namespace Ext
open Finset Generate Lanes Catalog

abbrev Action := ℕ × ℕ
abbrev Step := ℕ × ℕ × List Dual.Term

-- An action consists of a permutation of the twelve labels and its inverse.
def actions (n x : Nat) := (List.range n).map fun i =>
  let p := field 48 x i
  let inv := (List.range 12).foldl (fun a j => a + (j <<< (4 * field 4 p j))) 0
  (inv,p)

def act (p m : ℕ) := mask (fun i => m.testBit (unpack 4 p i)) 12

def legal (key : ℕ) (pq : Action) :=
  cert 12 (row 12 key) key pq.2 &&
    every (fun i => unpack 4 pq.1 (unpack 4 pq.2 i) == i) 12

def orbit (gs : List Action) (m : ℕ) :=
  gs.foldr (fun a z => (1 <<< (32 * act a.1 m)) ||| z) 0

def bans (gs : List Action) (l : List Step) :=
  l.foldr (fun e z => orbit gs e.1 ||| z) 0

def trim (D : ℕ) (gs : List Action) (l : List Step) := D ^^^ (D &&& bans gs l)

def runs (g : Rows) (D : ℕ) (l : List Step) :=
  l.all (fun e => e.1 < 4096 && kill g D e.1 e.2.1 e.2.2)

variable {A : M} {u w : V} {key : ℕ} (t : Root A 12 u)

theorem permute (hg : full t = row 12 key) {pq : Action} (ok : legal key pq = true) :
    ∃ b : Root A 12 u, full b = row 12 key ∧ ∀ i, b.red.atV i = t.red.atV (unpack 4 pq.2 i) := by
  let p := unpack 4 pq.2
  simp only [legal,cert,every_eq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  have hp (i) (hi : i < 12) : p i < 12 := (ok.1 i hi).1.1
  let f (i) := t.red.atV (p i)
  have inj : Set.InjOn f ↑(range 12) := by
    intro i hi j hj e
    have eq := t.red.inj (mem_range.mpr (hp i (mem_range.mp hi)))
      (mem_range.mpr (hp j (mem_range.mp hj))) e
    exact (ok.2 i (mem_range.mp hi)).symm.trans
      ((congrArg (unpack 4 pq.1) eq).trans (ok.2 j (mem_range.mp hj)))
  have onto : (range 12).image f = redSet A u := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact t.red.mem (hp i (mem_range.mp hi))
    rw [card_image_of_injOn inj,card_range]
    have := redSet_card t.avoid u
    have := t.degree
    omega
  let b : Root A 12 u := {t with red:=⟨f,inj,onto⟩}
  refine ⟨b,?_,?_⟩
  · funext i
    by_cases hi : i < 12
    · rw [← (ok.1 i hi).2,← hg]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [full_test,test_mask,full_test]
      by_cases hj : j < 12
      · simp only [hi,hj,(ok.1 i hi).1.1,(ok.1 j hj).1.1,decide_true,Bool.true_and]
        rfl
      simp [hj]
    simp [full,row,hi]
  exact fun _ => rfl

theorem relabel (hg : full t = row 12 key) {pq : Action} (ok : legal key pq = true)
    {m : ℕ} (hm : m < 4096) (he : t.red.row A w = act pq.1 m) :
    ∃ b : Root A 12 u, full b = row 12 key ∧ b.red.row A w = m := by
  obtain ⟨b,hb,eq⟩ := permute t hg ok
  let p := unpack 4 pq.2
  simp only [legal,cert,every_eq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  have hp (i) (hi : i < 12) : p i < 12 := (ok.1 i hi).1.1
  refine ⟨b,hb,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · rw [b.red.test _ hi,eq i]
    change decide (A w (t.red.atV (p i)) = 1) = _
    rw [← t.red.test _ (hp i hi),he,act,test_mask,decide_eq_true (hp i hi),Bool.true_and,
      show unpack 4 pq.1 (p i) = i from ok.2 i hi]
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show b.red.row A w < 2^12 from mask_lt _ _)
    (Nat.pow_le_pow_right (by decide) (by omega))), Nat.testBit_lt_two_pow (lt_of_lt_of_le
      (show m < 2^12 from hm) (Nat.pow_le_pow_right (by decide) (by omega)))]

def Safe (A : M) (u : V) (key D : ℕ) :=
  ∀ t : Root A 12 u, full t = row 12 key → Inside t D

theorem shrink {D gs l} (safe : Safe A u key D) (perms : List.all gs (legal key) = true)
    (checks : runs (row 12 key) D l = true) : Safe A u key (trim D gs l) := by
  intro t hg w hw
  have clear : (bans gs l).testBit (32*t.red.row A w) = false := by
    induction l with
    | nil => simp [bans]
    | cons e l ih =>
      rw [runs,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checks
      change ((orbit gs e.1 ||| bans gs l).testBit _) = _
      rw [Nat.testBit_or, ih checks.2,Bool.or_false]
      clear ih
      induction gs with
      | nil => simp [orbit]
      | cons a gs step =>
        rw [List.all_cons,Bool.and_eq_true] at perms
        change ((1 <<< (32*act a.1 e.1) ||| orbit gs e.1).testBit _) = _
        rw [Nat.testBit_or,step perms.2,Bool.or_false]
        have ne : t.red.row A w ≠ act a.1 e.1 := by
          intro h
          obtain ⟨v,hv,ve⟩ := relabel t hg perms.1 checks.1.1 h
          have ok := checks.1.2
          rw [← hv,← ve] at ok
          exact kill_sound v (safe v hv) hw ok
        simp [Nat.shiftLeft_eq,Ne.symm ne]
  rw [trim,Nat.testBit_xor,Nat.testBit_and,clear,safe t hg w hw]
  rfl

end Ext

section
open Finset Lanes Generate Catalog Ext

theorem weight_degree {A : M} {u} (t : Root A 12 u) {g} (h : full t = g) {i} (hi : i < 12) :
    deg A (t.red.atV i) = 1 + (countBits 12 (g i) : ℤ) + weight t i := by
  rw [← h,full,ite_eq_left hi,Root.graph,t.red.size t.avoid,deg,split_univ t.avoid u,
    t.avoid.symm _ u,t.hit hi]
  apply congrArg (fun x => 1 + toSet A (redSet A u) (t.red.atV i) + x)
  exact sum_congr rfl fun w _ => ((t.red.entry t.avoid w hi).trans (t.avoid.symm _ _)).symm

def InBox {A : M} {u} (t : Root A 12 u) (lo hi : ℕ) :=
  ∀ i < 12, (unpack 4 lo i : ℤ) ≤ weight t i ∧ weight t i ≤ unpack 4 hi i

def boxCheck (n lo hi : ℕ) (reps : List ℕ) (moves : List Action) :=
  moves.all (legal (key12 n)) && every (fun i =>
    reps.any fun j => j < 12 && unpack 4 lo i == unpack 4 lo j &&
      unpack 4 hi i == unpack 4 hi j && moves.any fun a => unpack 4 a.2 j == i) 12

theorem box_of_reps {A : M} {u} (t : Root A 12 u) {n lo hi reps moves}
    (h : full t = graph12 n) (ok : boxCheck n lo hi reps moves = true)
    (bounds : ∀ b : Root A 12 u, full b = graph12 n → ∀ j ∈ reps,
      (unpack 4 lo j : ℤ) ≤ weight b j ∧ weight b j ≤ unpack 4 hi j) :
    InBox t lo hi := by
  simp only [boxCheck,Bool.and_eq_true,List.all_eq_true,every_eq,List.any_eq_true,
    decide_eq_true_eq,beq_iff_eq] at ok
  intro i hi'
  obtain ⟨j,hj,⟨⟨hj',l⟩,r⟩,a,ha,e⟩ := ok.2 i hi'
  obtain ⟨b,hb,hp⟩ := permute t h (ok.1 a ha)
  have eq : weight b j = weight t i := by
    apply sum_congr rfl
    intro w _
    rw [b.red.entry b.avoid w hj',t.red.entry t.avoid w hi',hp,e]
  rw [l,r,← eq]
  exact bounds b hb j hj

theorem weight_max {A : M} {u} (t : Root A 12 u) {n} (h : full t = graph12 n)
    (i) (hi : i < 12) : weight t i ≤ 11 - (countBits 12 (graph12 n i) : ℤ) := by
  have := t.max (t.red.atV i)
  rw [weight_degree t h hi,t.degree] at this
  omega

end

section
open Generate Catalog

theorem box2 {A : M} {u} (a : Root A 12 u) (ha : full a = graph12 2) :
    InBox a 0x7777aa886688 0x8888aa886688 := by
  apply box_of_reps a ha (reps:=[0, 2, 6, 8])
    (moves:=Ext.actions 4 (number ["HWNBZJ2s[G1-f+ppj(QD.+mZ)m.5'E"])) (by decide +kernel)
  intro t h j hj
  have h0 := linear12_sound t h 149 0 32 0 0 0 0 8 15 0 0
    (terms12 829 (number ["HlPk7/lOZg+G69*#Q4k,'h'tE$**#0m._&cSw&(W&W40sE+%$n",
      "`9V[xaM9DSW4p&0wsxKdHk0Zq>H.pg-SKABxwcv1TDh/Ya#C-[","3lN*g-c>*`F=n0q>T:W?SZ%;'mE,eKo3t"])) 2130 (by decide +kernel)
  have h1 := linear12_sound t h 149 0 32 0 0 0 0 11 15 0 0
    (terms12 828 (number ["$8#m$]:mjkJO,=[4w)JCWdB2vm(DcPjoumudw.12h]sWuN7n(p",
      "C^@2.dBX'q@)P/vDIA[1nZI>v=#C?95e`Y._2jHTfAFxJFMvp.","Ah$ZShcJ08)kOl3C=B..)+L^HJ0DH&4"])) 2130 (by decide +kernel)
  have h2 := linear12_sound t h 136 0 16 8 16 11 16 0 0 0 0
    (terms12 703 (number ["*e3Gs)pBXGDfahR`)9]n9ugOLQQ`P4b<mmR)#8kU%J/hEE&T-q",
      "pLclEw,m2:,*nXrPolMP]PEdQ86;D*[?(WV>1$H;u`^6/6B1E)","l&,fd@:g^OU??AO^&;n`S$h&7iJ-"])) 1696 (by decide +kernel)
  have h3 := linear12_sound t h 125 6 42 0 0 0 0 0 0 0 0
    (terms12 821 (number ["@6S]Y0eL-%c,&n?$u#;K/*j@;6`,0Nr]DKP[-6+C1P5khof/D?",
      "dm3Wv(nk:clPWA*w:+/l+'nrP0J%W0W)5%NOh:2u^lZivLoRa)","KsbL8f`CI^M$n4/"])) 1490 (by decide +kernel)
  have h4 := linear12_sound t h 350 8 70 0 0 0 0 0 0 0 0
    (terms12 955 (number ["-+[ORkE^PLR6B53w>gmo`Y`Xb]8<pVj2@3U`m>WhOtZu8,0u4e",
      "e?D0&>7C5A9YeZn)Tg1O7$/Yjer/d&Tph?Ec;N#QxX,N6r`a$Q",
      "-7hwD3t.K8&cVu=5&I@`&#wv_UeEA;6h4uS,h="])) 4800 (by decide +kernel)
  have h5 := linear12_sound t h 6 2 2 0 0 0 0 0 0 0 0
    (terms12 277 (number ["'q7WxJp:6AV]kV18t[98*cJrOoc$IW60W"])) 79 (by decide +kernel)
  have h6 := linear12_sound t h 0 0 0 0 0 0 0 2 1 0 0
    (terms12 3 0x969262) 6 (by decide +kernel)
  have u0 : weight t 0 ≤ 8 := (weight_max t h 0 (by decide)).trans (by decide +kernel)
  have u6 : weight t 6 ≤ 10 := (weight_max t h 6 (by decide)).trans (by decide +kernel)
  have u8 : weight t 8 ≤ 8 := (weight_max t h 8 (by decide)).trans (by decide +kernel)
  norm_num at h0 h1 h2 h3 h4 h5 h6
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · change 8 ≤ weight t 0 ∧ weight t 0 ≤ 8
    omega
  · change 6 ≤ weight t 2 ∧ weight t 2 ≤ 6
    omega
  · change 10 ≤ weight t 6 ∧ weight t 6 ≤ 10
    omega
  · change 7 ≤ weight t 8 ∧ weight t 8 ≤ 8
    omega

theorem box4 {A : M} {u} (a : Root A 12 u) (ha : full a = graph12 4) :
    InBox a 0x7777788b6688 0x8888888b7788 := by
  apply box_of_reps a ha (reps:=[0, 2, 4, 7, 8])
    (moves:=Ext.actions 4 (number ["HWNZY1s^0xhELK@:5>tL5]@Q1dE`PJ"])) (by decide +kernel)
  intro t h j hj
  have h0 := linear12_sound t h 57 0 12 0 0 0 0 2 5 0 0
    (terms12 562 (number ["(H_K(JpQksAY*^jX@Iu2;`.ZNt.TcjZFW0$)b'*'>t$YiD<8jT",
      "QS(D;)_nb.[7;PR&QLdF84#'>E94$uuR+p>esNgMDh1g"])) 804 (by decide +kernel)
  have h1 := linear12_sound t h 24 0 5 2 4 0 0 0 0 0 0
    (terms12 302 (number ["(R2ASsqavqB1B.qN2&<XrwL=H&<B(467sP$v<h9kDO*^CMri2e","u[wA4In]JJD8#c,8)fLtF:"])) 300 (by decide +kernel)
  have h2 := linear12_sound t h 792 4 412 0 0 0 0 0 0 0 0
    (terms12 1080 (number ["$%[Y1b]uGPEB,Dh<n9fjOV59#_$'5t;7JO)L6Xc#*MRWe&i&+[",
      "c<8PM:bFqEgt-oY#-(wWDeIa@DphcfMi:)t==7*+<$=j;nqh]@",
      "S,@E)lN_-/7vxf:v50,#cf(6;a3D_'tRk2gc,UL("])) 7544 (by decide +kernel)
  have h3 := linear12_sound t h 8 2 3 0 0 0 0 0 0 0 0
    (terms12 278 (number ["d=fQbq?2N99?p6Cr#<vfdsf5DYeiUSs?_F"])) 104 (by decide +kernel)
  have h4 := linear12_sound t h 735 8 185 0 0 0 0 0 0 0 0
    (terms12 1081 (number ["DS&vfJi>0Fui:.e`.NI*8;R=Ta.n:)[v#v:%?:U'uO5-%dj>HV",
      "xOs2:ssi=rYH]rt6YIf__UNgk=uG)r3mx'`he[)FYS.24jAMYj",
      "p#Ue8Fj^eB?DwrHAIYvd(>#YvXJB8_TFV%Fv,Sko]4"])) 9850 (by decide +kernel)
  have h5 := linear12_sound t h 7 7 2 0 0 0 0 0 0 0 0
    (terms12 277 (number ["(?ffXkgi.gc(u3m00E]UY:4ca@qZ81f+W"])) 92 (by decide +kernel)
  have h6 := linear12_sound t h 0 0 0 0 0 0 0 2 1 0 0
    (terms12 3 0x878272) 7 (by decide +kernel)
  have h7 := linear12_sound t h 0 0 0 0 0 0 0 7 1 0 0
    (terms12 3 0x737232) 8 (by decide +kernel)
  have u0 : weight t 0 ≤ 8 := (weight_max t h 0 (by decide)).trans (by decide +kernel)
  have u4 : weight t 4 ≤ 11 := (weight_max t h 4 (by decide)).trans (by decide +kernel)
  have u8 : weight t 8 ≤ 8 := (weight_max t h 8 (by decide)).trans (by decide +kernel)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · change 8 ≤ weight t 0 ∧ weight t 0 ≤ 8
    omega
  · change 6 ≤ weight t 2 ∧ weight t 2 ≤ 7
    omega
  · change 11 ≤ weight t 4 ∧ weight t 4 ≤ 11
    omega
  · change 7 ≤ weight t 7 ∧ weight t 7 ≤ 8
    omega
  · change 7 ≤ weight t 8 ∧ weight t 8 ≤ 8
    omega

end

section
open Generate Catalog

theorem box5 {A : M} {u} (a : Root A 12 u) (ha : full a = graph12 5) :
    InBox a 0x646666695566 0x8688888a8888 := by
  apply box_of_reps a ha (reps:=[0, 2, 4, 7, 10])
    (moves:=Ext.actions 5 (number ["&ImP'.9JEWQk$.wObK;/=b$=9.pbKcZ[-edwYP"])) (by decide +kernel)
  intro t h j hj
  have h0 := linear12_sound t h 14 0 7 0 0 0 0 0 0 0 0
    (terms12 287 (number ["%4-m9lZn)fd@-?'YS6eYcItAt_+8YBR8-SYoA@dpP$&r`^emV"])) 170 (by decide +kernel)
  have h1 := linear12_sound t h 1 2 1 0 0 0 0 0 0 0 0
    (terms12 3 0x626121) 10 (by decide +kernel)
  have h2 := linear12_sound t h 74 4 35 0 0 0 0 0 0 0 0
    (terms12 686 (number ["r%q=7a8?f6`$,E@GK+`9>CGjG:6d#GqVLk/m&QldH?-qd1&/R$",
      "MbquWRC'ia0Em:O6O$v/q?LHl4[;AYJ2dVZNZ27r3NV"])) 812 (by decide +kernel)
  have h3 := linear12_sound t h 1 7 1 0 0 0 0 0 0 0 0
    (terms12 3 0xa7a474) 9 (by decide +kernel)
  have h4 := linear12_sound t h 1 10 1 0 0 0 0 0 0 0 0
    (terms12 3 0xa8a181) 11 (by decide +kernel)
  have h5 := linear12_sound t h 0 0 0 0 0 0 0 10 1 0 0
    (terms12 3 0xa4a343) 6 (by decide +kernel)
  have u0 : weight t 0 ≤ 8 := (weight_max t h 0 (by decide)).trans (by decide +kernel)
  have u2 : weight t 2 ≤ 8 := (weight_max t h 2 (by decide)).trans (by decide +kernel)
  have u4 : weight t 4 ≤ 10 := (weight_max t h 4 (by decide)).trans (by decide +kernel)
  have u7 : weight t 7 ≤ 8 := (weight_max t h 7 (by decide)).trans (by decide +kernel)
  norm_num at h0 h1 h2 h3 h4 h5
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · change 6 ≤ weight t 0 ∧ weight t 0 ≤ 8
    omega
  · change 5 ≤ weight t 2 ∧ weight t 2 ≤ 8
    omega
  · change 9 ≤ weight t 4 ∧ weight t 4 ≤ 10
    omega
  · change 6 ≤ weight t 7 ∧ weight t 7 ≤ 8
    omega
  · change 4 ≤ weight t 10 ∧ weight t 10 ≤ 6
    omega

theorem box6 {A : M} {u} (a : Root A 12 u) (ha : full a = graph12 6) :
    InBox a 0x666666666666 0x888888888888 := by
  apply box_of_reps a ha (reps:=[0, 3])
    (moves:=Ext.actions 9 (number ["$a8LwE[6gh5VD7==3DhCDS-Ni=nfGNtM;(C,q2ds","4K19Y[W&D0OQpEC*&DoW?n)(Y[8@"])) (by decide +kernel)
  intro t h j hj
  have h0 := linear12_sound t h 1814 0 714 0 0 0 0 0 0 0 0
    (terms12 1206 (number ["<E(MJEXAHwYQZ&Yxp_4$BrH<MX6WUrfs]OhN_ii<AB`[xg0QB+",
      "l/1,2cq]x&P&[Br(nM=3Zl)PjvPdLU`9425_U^TKDvK+$wsOeG",
      "7XRG:a,f^2'q7hFqL7B=:7ilYSs6N6Qx@H*wXcv8>ct"])) 23316 (by decide +kernel)
  have h1 := linear12_sound t h 14 3 6 0 0 0 0 0 0 0 0
    (terms12 292 (number ["@RaU=X:dh<nt*UXF9dE0<[%:r3Dt^CRO(n37(P#LTrYOkEiJ1`","ReO^wu"])) 178 (by decide +kernel)
  have u0 : weight t 0 ≤ 8 := (weight_max t h 0 (by decide)).trans (by decide +kernel)
  have u3 : weight t 3 ≤ 8 := (weight_max t h 3 (by decide)).trans (by decide +kernel)
  norm_num at h0 h1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · change 6 ≤ weight t 0 ∧ weight t 0 ≤ 8
    omega
  · change 6 ≤ weight t 3 ∧ weight t 3 ≤ 8
    omega

theorem box7 {A : M} {u} (a : Root A 12 u) (ha : full a = graph12 7) :
    InBox a 0x666666666666 0x888888888888 := by
  apply box_of_reps a ha (reps:=[0, 1])
    (moves:=Ext.actions 8 (number ["*FP^HaCf.Wk[^=riag5[c'.::`e1@M4Fim]5hboW","_h]E,aVtK-+@ED9'*e)N"])) (by decide +kernel)
  intro t h j hj
  have h0 := linear12_sound t h 258 0 96 0 0 0 0 0 0 0 0
    (terms12 818 (number ["][4RE.j;-gbo:('3s*'DD]@;fqi,rPf/od_oY.JAIW-l#LKYSj",
      "Y2/BJs)%O:5v-?wwp?9Us'wD5S@r[g^'@Q-+2n=j9,Rd5`g_Pq","]a+3HpOo3"])) 3336 (by decide +kernel)
  have h1 := linear12_sound t h 108 1 42 0 0 0 0 0 0 0 0
    (terms12 692 (number ["$3@];$&8HW%>Y.)IJ@,X>%@[*>WOkqf9wMIS#69tYq;X[6S]d'",
      "vGngFk?CINxh.M:2(&'8/[8CU;_2E@F*Ab>`oQQB':d?fii[Ej","F*'a@i"])) 1392 (by decide +kernel)
  have u0 : weight t 0 ≤ 8 := (weight_max t h 0 (by decide)).trans (by decide +kernel)
  have u1 : weight t 1 ≤ 8 := (weight_max t h 1 (by decide)).trans (by decide +kernel)
  norm_num at h0 h1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · change 6 ≤ weight t 0 ∧ weight t 0 ≤ 8
    omega
  · change 6 ≤ weight t 1 ∧ weight t 1 ≤ 8
    omega
