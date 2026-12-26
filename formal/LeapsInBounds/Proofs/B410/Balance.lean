module
public import LeapsInBounds.Proofs.B410.Boxes

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Balance
open Finset Lanes Generate Catalog Ext LeapsInBounds.Proofs.B410.Dual

structure Cut where
  y : ℕ
  plus : List Term
  minus : List Term

def amount (f : Term → ℤ) : List Term → ℤ
  | [] => 0
  | d::l => d.w * f d + amount f l

def exactRow (m : ℕ) (d : Term) : ℤ := unpack 4 m d.i

def base (g : Rows) (m : ℕ) (d : Term) :=
  if d.i = d.j then exactRow m d else rhs 12 g d

def diag (l : List Term) := l.all fun d => d.i == d.j

def charge (p n : Term → ℤ) (c : Cut) := amount p c.plus - amount n c.minus

def tight (r : ℕ) (g : Rows) (D : ℕ) (c : Cut) :=
  D &&& ge 31 r (c.y * units 32 r + words r g c.minus) (words r g c.plus)

def check (r : ℕ) (g : Rows) (D : ℕ) (c : Cut) :=
  valid r c.plus && valid r c.minus && diag c.minus &&
  wt c.plus < 2^31 && c.y + wt c.minus < 2^31 &&
  ge 31 r (words r g c.plus) (c.y * units 32 r + words r g c.minus) &&& D == D

def value (g : Rows) (c : Cut) (j : ℕ) : ℤ := eval g j c.plus - (eval g j c.minus : ℤ)

theorem point {r g D c j} (ok : check r g D c = true)
    (hj : j < 2^r) (hit : Nat.testBit D (32*j) = true) :
    (c.y : ℤ) ≤ value g c j ∧ (c.y = value g c j → (tight r g D c).testBit (32*j) = true) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hp,hn⟩,_⟩,hl⟩,hr⟩,e⟩ := ok
  have a (i) (_ : i < 2^r) := (eval_le g i c.plus).trans_lt hl
  have b (i) (_ : i < 2^r) := (Nat.add_le_add_left (eval_le g i c.minus) c.y).trans_lt hr
  have z := congrArg (fun x : ℕ => x.testBit (32*j)) e
  rw [Nat.testBit_and,hit,Bool.and_true,words_eq hp,scalar,words_eq hn,Lanes.plus,
    test_ge hj a b,decide_eq_true_eq] at z
  rw [tight,Nat.testBit_and,hit,Bool.true_and,words_eq hp,scalar,words_eq hn,Lanes.plus,
    test_ge hj b a,decide_eq_true_eq]
  unfold value
  omega

variable {S : Finset V} {T : V → ℕ} {r : ℕ} {g : Rows} {m D : ℕ} {c : Cut}

theorem total_le {l : List Term} {f : Term → ℤ} (h : valid r l = true)
    (b : ∀ d ∈ l, d.i < r → d.j < r → (∑ w ∈ S, (indicator g d (T w) : ℤ)) ≤ f d) :
    (∑ w ∈ S, (eval g (T w) l : ℤ)) ≤ amount f l := by
  induction l with
  | nil => simp [eval,amount]
  | cons d l ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [eval,amount,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (b d (by simp) h.1.1 h.1.2) (by positivity))
      (ih h.2 (fun a ha => b a (List.mem_cons_of_mem _ ha)))

theorem total_ge {l : List Term} {f : Term → ℤ} (h : valid r l = true) (hd : diag l = true)
    (b : ∀ d : Term, d.i < r → d.i = d.j → f d ≤ ∑ w ∈ S, (indicator g d (T w) : ℤ)) :
    amount f l ≤ ∑ w ∈ S, (eval g (T w) l : ℤ) := by
  induction l with
  | nil => simp [eval,amount]
  | cons d l ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [diag,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hd
    simp only [eval,amount,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (b d h.1.1 hd.1) (by positivity)) (ih h.2 hd.2)

variable {A : M} {u : V} (t : Root A 12 u)

def Weighted (m : ℕ) := ∀ i < 12, weight t i = (unpack 4 m i : ℤ)

theorem diag_eq (h : Weighted t m) {d : Term} (i : d.i < 12) (e : d.i = d.j) :
    (∑ w ∈ blueSet A u, (indicator (full t) d (t.red.row A w) : ℤ)) = exactRow m d := by
  refine Eq.trans ?_ (h d.i i)
  apply sum_congr rfl
  intro w _
  simp [indicator,hit,← e,bit]
  cases (t.red.row A w).testBit d.i <;> decide

theorem global (h : Weighted t m) (a : Inside t D) (ok : check 12 (full t) D c = true)
    (cost : charge (base (full t) m) (exactRow m) c ≤ 15 * (c.y : ℤ)) :
    15 * (c.y : ℤ) ≤ charge (base (full t) m) (exactRow m) c ∧
    Inside t (tight 12 (full t) D c) := by
  have pt (w) (hw : w ∈ blueSet A u) := point ok (mask_lt _ _) (a w hw)
  have low := fun w hw => (pt w hw).1
  have eq : ∑ _w ∈ blueSet A u, (c.y : ℤ) = 15 * (c.y : ℤ) := by
    rw [sum_const,nsmul_eq_mul,t.blueCard]; rfl
  simp only [check,Bool.and_eq_true] at ok
  have ub : (∑ w ∈ blueSet A u, value (full t) c (t.red.row A w)) ≤
      charge (base (full t) m) (exactRow m) c := by
    simp only [value,sum_sub_distrib,charge]
    apply sub_le_sub (total_le ok.1.1.1.1.1 ?_) (total_ge ok.1.1.1.1.2 ok.1.1.1.2 ?_)
    · intro d _ hi hj
      unfold base
      split
      next e => exact (diag_eq t h hi e).le
      have ei : full t d.i = t.graph d.i := ite_eq_left hi
      have ej : full t d.j = t.graph d.j := ite_eq_left hj
      simpa only [indicator,rhs,hit,ei,ej] using! term_sum t d hi hj
    exact fun _ i e => (diag_eq t h i e).ge
  have le := sum_le_sum low
  exact ⟨eq.ge.trans (le.trans ub),fun w hw => (pt w hw).2
    ((sum_eq_sum_iff_of_le low).mp (le.antisymm (ub.trans (cost.trans_eq eq.symm))) w hw)⟩

end Balance

namespace Balance
open Finset Lanes Generate Catalog Ext LeapsInBounds.Proofs.B410.Dual

def liftSet (D s : ℕ) :=
  D ||| ((D &&& ge 31 12 (3 * units 32 12) (countWord 32 12 s)) <<< 131072)

def lesser (m s : ℕ) (d : Term) : ℤ :=
  if d.i = 12 then 5 else exactRow m d - bit s d.i

def greater (g : Rows) (m s : ℕ) (d : Term) :=
  if d.i = d.j ∧ d.i < 12 then lesser m s d else price g s d

def block (g : Rows) (m D s : ℕ) (c : Cut) :=
  fit c.plus && check 13 (aug g s) (liftSet D s) c &&
    charge (greater g m s) (lesser m s) c < 14 * (c.y : ℤ)

variable {A : M} {u w : V} (t : Root A 12 u) {D m : ℕ} (a : Inside t D) (hw : w ∈ blueSet A u)

include a hw in
theorem lift_hit (z) (hz : z ∈ (blueSet A u).erase w) :
    (liftSet D (t.red.row A w)).testBit (32 * col t w z) = true := by
  have hz' := (mem_erase.mp hz).2
  have hm : t.red.row A z < 2^12 := mask_lt _ _
  rw [liftSet,Nat.testBit_or]
  unfold col
  split
  next red =>
    rw [Bool.or_eq_true]
    right
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 32 * (t.red.row A z + 4096) ≥ 131072),
      Bool.true_and,show 32*(t.red.row A z+4096)-131072 = 32*t.red.row A z by omega,
      Nat.testBit_and,a z hz',Bool.true_and,scalar,countWord_eq,
      test_ge hm (fun _ _ => by decide) (fun i _ => (count_le 12 _).trans_lt (by decide)),
      decide_eq_true_eq]
    have eq := joint_split t.avoid u w z
    have ub := t.avoid.red_cap w z red
    have lo : 0 ≤ commonIn A (blueSet A u) w z :=
      sum_nonneg fun _ _ => mul_nonneg (Gram.Apos t.avoid _ _) (Gram.Apos t.avoid _ _)
    have := t.red.joint t.avoid w z
    rw [t.avoid.symm w u,(mem_filter.mp hw).2.2,zero_mul] at eq
    omega
  simp [a z hz']

include hw in
theorem exact_low (h : Weighted t m) {d : Term} (i : d.i < 12) (e : d.i = d.j) :
    (∑ z ∈ (blueSet A u).erase w,
      (indicator (aug (full t) (t.red.row A w)) d (col t w z) : ℤ)) = lesser m (t.red.row A w) d := by
  rw [lesser,ite_eq_right (by omega : d.i ≠ 12),show exactRow m d = weight t d.i from (h _ i).symm,
    weight,← add_sum_erase _ _ hw,add_sub_cancel_left]
  apply sum_congr rfl
  intro z _
  simp [indicator,hit,← e,bit,col_lo t z i]
  cases (t.red.row A z).testBit d.i <;> decide

include a hw in
theorem block_false (h : Weighted t m) {c}
    (ok : block (full t) m D (t.red.row A w) c = true) : False := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at ok
  let s := t.red.row A w
  let g := aug (full t) s
  let S := (blueSet A u).erase w
  have low (z) (hz : z ∈ S) : (c.y : ℤ) ≤ value g c (col t w z) := by
    have hm : t.red.row A z < 2^12 := mask_lt _ _
    exact (point ok.1.2 (by unfold col; split <;> omega) (lift_hit t a hw z hz)).1
  have checks := ok.1.2
  simp only [check,Bool.and_eq_true] at checks
  have ub : (∑ z ∈ S, value g c (col t w z)) ≤ charge (greater (full t) m s) (lesser m s) c := by
    simp only [value,sum_sub_distrib,charge]
    apply sub_le_sub (total_le checks.1.1.1.1.1 ?_) (total_ge checks.1.1.1.1.2 checks.1.1.1.2 ?_)
    · intro d hd i j
      unfold greater
      split
      next e => exact (exact_low t hw h e.2 e.1).le
      have f := List.all_eq_true.mp ok.1.1 d hd
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at f
      exact one t hw d f.1 f.2
    intro d i e
    by_cases v : d.i = 12
    · have lo : 5 ≤ toSet A (blueSet A u) w := (t.outside hw).2
      rw [lesser,ite_eq_left v]
      refine lo.trans_eq ?_
      rw [toSet,← add_sum_erase _ _ hw,t.avoid.loopless,zero_add]
      apply sum_congr rfl
      intro z _
      rw [indicator,ite_eq_left (by simp [hit,e]),← e,v,Nat.cast_mul,top_bit]
      rcases t.avoid.binary w z with b | b <;> simp [b]
    exact (exact_low t hw h (by omega) e).ge
  have le := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,show S.card = 14 by unfold S; rw [card_erase_of_mem hw,t.blueCard]] at le
  exact ok.2.not_ge (le.trans ub)

def shrink (D : ℕ) : List (ℕ × Cut) → ℕ
  | [] => D
  | p::l => let z := shrink D l; z ^^^ (z &&& (1 <<< (32*p.1)))

include a in
theorem shrink_sound (h : Weighted t m) {l : List (ℕ × Cut)}
    (ok : l.all (fun p => block (full t) m D p.1 p.2) = true) :
    Inside t (shrink D l) := by
  induction l with
  | nil => exact a
  | cons p l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro z hz
    have ne : p.1 ≠ t.red.row A z := by
      intro e
      have v := ok.1
      rw [e] at v
      exact block_false t a hz h v
    simp [shrink,Nat.testBit_xor,ih ok.2 z hz,Nat.shiftLeft_eq,ne]

end Balance

namespace Balance
open Finset Lanes Generate Catalog Ext LeapsInBounds.Proofs.B410.Dual

def budget (g : Rows) (m : ℕ) (c : Cut) := charge (base g m) (exactRow m) c - 15 * (c.y : ℤ)

def run (g : Rows) (m : ℕ) (last : Cut) : List (List (ℕ × Cut)) → ℕ → Bool
  | [], D => check 12 g D last && budget g m last < 0
  | l::ls, D => l.all (fun p => block g m D p.1 p.2) && run g m last ls (Balance.shrink D l)

def chain (g : Rows) (m : ℕ) (first : Cut) (steps : List (List (ℕ × Cut))) (last : Cut) :=
  check 12 g small first && budget g m first ≤ 0 &&
    (budget g m first < 0 || run g m last steps (tight 12 g small first))

def Denied (n m : ℕ) :=
  ∀ {A : M} {u}, ∀ t : Root A 12 u, full t = graph12 n → Weighted t m → False

theorem chain_sound {n m first steps last}
    (ok : chain (graph12 n) m first steps last = true) : Denied n m := by
  intro A u t hg h
  have aux {l D} (a : Inside t D) (v : run (full t) m last l D = true) : False := by
    induction l generalizing D with
    | nil =>
      simp only [run,budget,Bool.and_eq_true,decide_eq_true_eq,sub_neg] at v
      exact v.2.not_ge (global t h a v.1 v.2.le).1
    | cons l ls ih =>
      rw [run,Bool.and_eq_true] at v
      exact ih (shrink_sound t a h v.1) v.2
  rw [← hg] at ok
  simp only [chain,budget,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,sub_nonpos,sub_neg] at ok
  obtain ⟨le,a⟩ := global t h (small_in t) ok.1.1 ok.1.2
  exact aux a (ok.2.resolve_left le.not_gt)

def cut (y l p k q : ℕ) : Cut := ⟨y,terms12 l p,terms12 k q⟩

open Finset Lanes Generate Catalog Ext

def reaches (gs : List Action) (l : List ℕ) (m : ℕ) :=
  gs.any fun a => l.any fun k => every
    (fun i => unpack 4 m (unpack 4 a.2 i) == unpack 4 k i) 12

def visit (lo hi : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => f m
  | n+1, m => every (fun j => j < unpack 4 lo n || visit lo hi f n (16*m+j))
    (unpack 4 hi n + 1)

theorem visit_sound {A : M} {u} (t : Root A 12 u) {lo hi f}
    (b : InBox t lo hi) (h : visit lo hi f 12 0 = true) :
    ∃ m, Weighted t m ∧ f m = true := by
  suffices ∀ n ≤ 12, ∀ p, visit lo hi f n p = true →
      (∀ i < 12, n ≤ i → weight t i = (unpack 4 p (i-n) : ℤ)) →
      ∃ m, Weighted t m ∧ f m = true from this 12 le_rfl 0 h (by intros; omega)
  intro n
  induction n with
  | zero =>
    intro _ p ok e
    exact ⟨p,fun i hi => by simpa using e i hi (Nat.zero_le _),ok⟩
  | succ n ih =>
    intro hn p ok e
    have d := b n hn
    let j := (weight t n).toNat
    have hj : j < 16 := by
      have u : unpack 4 hi n < 16 := by
        unfold unpack
        exact lt_of_le_of_lt Nat.and_le_right (by decide)
      unfold j; omega
    rw [visit,every_eq] at ok
    specialize ok j (by unfold j; omega)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    refine ih (by omega) _ (ok.resolve_left (by unfold j; omega)) ?_
    intro i hi' ni
    have dec (k a) : unpack 4 a k = a / 2^(4*k) % 16 := by
      rw [unpack,field,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
    rw [dec]
    by_cases v : i = n
    · subst i
      rw [Nat.sub_self,mul_zero,pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
      unfold j; omega
    rw [e i hi' (by omega),dec,show i-n = (i-(n+1))+1 by omega,Nat.mul_succ,pow_add,
      mul_comm _ (2^4),← Nat.div_div_eq_div_mul,show (16*p+j)/2^4=p by omega]

theorem cover_box {A : M} {u} (t : Root A 12 u) {n lo hi gs l}
    (h : full t = graph12 n) (b : InBox t lo hi) (legal : List.all gs (Ext.legal (key12 n)) = true)
    (ok : visit lo hi (reaches gs l) 12 0 = true)
    (deny : ∀ m ∈ l, Denied n m) : False := by
  obtain ⟨m,hm,hit⟩ := visit_sound t b ok
  simp only [reaches,List.any_eq_true,every_eq,beq_iff_eq] at hit
  obtain ⟨a,ma,k,mk,eq⟩ := hit
  have law := List.all_eq_true.mp legal a ma
  obtain ⟨v,hv,rel⟩ := permute t h law
  apply deny k mk v hv
  intro i hi'
  have p := every_eq.mp (Bool.and_eq_true_iff.mp law).1 i hi'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  have ri := p.1.1
  rw [← eq i hi',← hm _ ri]
  apply sum_congr rfl
  intro w _
  rw [v.red.entry v.avoid w hi',t.red.entry t.avoid w ri,rel]

abbrev Record := ℕ × Cut × List (List (ℕ × Cut)) × Cut

abbrev CutData := Nat × Nat × Nat × Nat × Nat

-- First read the threshold and the two list tags. Each tag fixes both
-- the number of terms and the width of one term.
def readCut (x : Nat) : CutData × Nat :=
  let size := fun t => t % 128 * (8 + t / 128)
  let a := (x >>> 8) % 2048
  let b := (x >>> 19) % 2048
  let z := x >>> (30 + size a)
  ((x % 256,a,field (size a) (x >>> 30) 0,b,field (size b) z 0),z >>> size b)

def readMany {α : Type} (get : Nat → α × Nat) : Nat → Nat → List α × Nat
  | 0, x => ([],x)
  | n+1, x =>
    let (a,y) := get x
    let (l,z) := readMany get n y
    (a::l,z)

def readRecord (x : Nat) :=
  let entry := fun m => ((readCut (m >>> 12)).map (fun c => (m % 4096,c)) id)
  let group := fun m => readMany entry (m % 16) (m >>> 4)
  let (first,z) := readCut (x >>> 48)
  let (ls,w) := readMany group (z % 4) (z >>> 2)
  (x % 2^48,first,ls,(readCut w).1)

def loadCut (d : CutData) : Cut := let (y,a,p,b,q) := d; cut y a p b q

def recordOf (x : ℕ) : Record :=
  let (m,c,ls,d) := readRecord x
  (m,loadCut c,ls.map (List.map (Prod.map id loadCut)),loadCut d)

def verify (n : ℕ) (gs : List Action) (lo hi : ℕ) (rs : List Record) :=
  gs.all (Ext.legal (key12 n)) && visit lo hi (reaches gs (rs.map Prod.fst)) 12 0 &&
    rs.all fun r => chain (graph12 n) r.1 r.2.1 r.2.2.1 r.2.2.2

theorem verify_sound {A : M} {u} (t : Root A 12 u) {n lo hi gs rs}
    (h : full t = graph12 n) (b : InBox t lo hi) (ok : verify n gs lo hi rs = true) : False := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ok
  apply cover_box t h b (List.all_eq_true.mpr ok.1.1) ok.1.2
  intro m hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact chain_sound (ok.2 r hr)

open Finset Lanes Generate Catalog

def wtAt (m i : ℕ) : ℤ := unpack 4 m i

def cap (g : Rows) (m i j : ℕ) :=
  if i = j then wtAt m i else
    Dual.rhs 12 g ⟨i,j,1⟩ + if (g i).testBit j then 0 else wtAt m i + wtAt m j - 15

def overlap {A : M} {u} (t : Root A 12 u) (i j : ℕ) : ℤ :=
  ∑ w ∈ blueSet A u, (bit (t.red.row A w) i : ℤ) * bit (t.red.row A w) j

def gap (g : Rows) (m s : ℕ) (k : ℤ) :=
  let add := fun f => W17.sumOn s f 12
  add (fun i => add (cap g m i)) - (2*k+1) * add (wtAt m) + 15*k*(k+1)

variable {A : M} {u : V} (t : Root A 12 u) {m : ℕ} (h : Weighted t m)
include h

theorem overlap_le {i j} (hi : i < 12) (hj : j < 12) :
    overlap t i j ≤ cap (full t) m i j := by
  by_cases e : i = j
  · rw [cap,ite_eq_left e,wtAt,← h i hi,← e]
    apply le_of_eq
    apply sum_congr rfl
    intro w _
    unfold bit
    cases (t.red.row A w).testBit i <;> decide
  have ei : full t i = t.graph i := ite_eq_left hi
  have ej : full t j = t.graph j := ite_eq_left hj
  have ub := Dual.term_sum t ⟨i,j,1⟩ hi hj
  rw [cap,ite_eq_right e,ei]
  cases red : (t.graph i).testBit j
  · have row (w) :
        (Dual.indicator t.graph ⟨i,j,1⟩ (t.red.row A w) : ℤ) =
          1 - (bit (t.red.row A w) i : ℤ) - bit (t.red.row A w) j +
          (bit (t.red.row A w) i : ℤ) * bit (t.red.row A w) j := by
      simp only [Dual.indicator,Dual.hit,beq_eq_false_iff_ne.mpr e,red,Bool.or_self,
        Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_sub (bit_le _ _),Nat.cast_one]
      ring
    simp only [row,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,t.blueCard] at ub
    simp only [Dual.rhs,Dual.hit,ei,ej,red,Bool.false_eq_true,↓reduceIte] at ub ⊢
    rw [wtAt,wtAt,← h i hi,← h j hj]
    unfold weight overlap
    omega
  · simpa only [Dual.indicator,Dual.hit,Dual.rhs,ei,ej,red,Bool.or_true,↓reduceIte,Nat.cast_mul,
      add_zero] using! ub

theorem moment (s : ℕ) (k : ℤ) :
    0 ≤ gap (full t) m s k ∧ (gap (full t) m s k = 0 →
      (∀ i ∈ W17.sel s 12, ∀ j ∈ W17.sel s 12, overlap t i j = cap (full t) m i j) ∧
      ∀ w ∈ blueSet A u, let z : ℤ := countBits 12 (s &&& t.red.row A w)
                         z = k ∨ z = k+1) := by
  let S := W17.sel s 12
  let B := blueSet A u
  let f (i w) : ℤ := bit (t.red.row A w) i
  let z (w) := ∑ i ∈ S, f i w
  have hz (w) : (countBits 12 (s &&& t.red.row A w) : ℤ) = z w := by
    rw [countBits,total_eq,Nat.cast_sum]
    simp only [z,S,W17.sel,sum_filter]
    apply sum_congr rfl
    intro i _
    cases b : s.testBit i <;> simp [bit,b,f]
  have sums : ∑ w ∈ B, z w = ∑ i ∈ S, wtAt m i := by
    unfold z
    rw [sum_comm]
    exact sum_congr rfl fun i hi => h i (mem_range.mp (mem_filter.mp hi).1)
  have sq : ∑ w ∈ B, z w * z w = ∑ i ∈ S, ∑ j ∈ S, overlap t i j := by
    simp only [z,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have pt (i) (hi : i ∈ S) (j) (hj : j ∈ S) := overlap_le t h
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  have le (i) (hi : i ∈ S) := sum_le_sum (pt i hi)
  have up := sum_le_sum le
  have pos (w) (_ : w ∈ B) := convex_k (z w) k
  have nn := sum_nonneg pos
  have value : ∑ w ∈ B, (z w-k)*(z w-k-1) =
      (∑ i ∈ S, ∑ j ∈ S, overlap t i j) - (2*k+1)*(∑ i ∈ S, wtAt m i) + 15*k*(k+1) := by
    rw [← sq,← sums]
    simp_rw [show ∀ x : ℤ, (x-k)*(x-k-1) = x*x-(2*k+1)*x+k*(k+1) by intro x; ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,show B.card = 15 from t.blueCard]
    ring
  simp only [gap,W17.sum_eq]
  refine ⟨by unfold S at *; omega,fun eq => ?_⟩
  have same := (sum_eq_sum_iff_of_le le).mp (by unfold S at *; omega)
  refine ⟨fun i hi => (sum_eq_sum_iff_of_le (pt i hi)).mp (same i hi),?_⟩
  have zero := (sum_eq_zero_iff_of_nonneg pos).mp (by unfold S at *; omega)
  intro w hw
  rw [hz w]
  rcases mul_eq_zero.mp (zero w hw) with a | b <;> omega
