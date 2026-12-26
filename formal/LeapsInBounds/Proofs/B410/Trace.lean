module
public import LeapsInBounds.Proofs.B410.Scan
public import LeapsInBounds.Proofs.B410.Pairs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset Generate Catalog Lanes

variable {A : M} {u : V} (t : Root A 12 u)
include t

theorem row_pair12 {i j} (mi : i ∈ redSet A u) (mj : j ∈ redSet A u) (ij : A i j = 1) :
    toSet A (blueSet A u) i + toSet A (blueSet A u) j ≤ 16 := by
  let B := blueSet A u
  let R := redSet A u
  have h := t.avoid
  have cb : (B.card : ℤ) = 15 := by exact_mod_cast t.blueCard
  have co : commonIn A B i j ≤ 2 := by
    have := commonIn_blue_red_le h u mi mj ij
    have pos : 0 ≤ commonIn A (redSet A u) i j :=
      sum_nonneg fun k _ => mul_nonneg (Gram.Apos h _ _) (Gram.Apos h _ _)
    unfold B; omega
  have nn : 0 ≤ blueIn A B i j :=
    sum_nonneg fun k _ => mul_nonneg (by rcases h.binary i k with f | f <;> omega)
      (by rcases h.binary j k with f | f <;> omega)
  have misses := blueIn_expand (A := A) B i j
  change toSet A B i + toSet A B j ≤ 16
  by_contra! big
  obtain ⟨w,mw,iw,jw⟩ : ∃ w ∈ B, A i w = 1 ∧ A j w = 1 := by
    by_contra! no
    have zero : commonIn A B i j = 0 := by
      apply sum_eq_zero
      intro w mw
      rcases h.binary i w with f | f
      · simp [f]
      have := no w mw f
      rcases h.binary j w with e | e <;> simp_all only [mul_zero]
    omega
  have each {a b} (bR : b ∈ R) (ab : A a b = 1) (aw : A a w = 1) (bw : A b w = 1) :
      commonIn A B a w ≤ 2 := by
    have lo := single_le_sum (f := fun k => A a k * A w k)
      (fun k _ => mul_nonneg (Gram.Apos h _ _) (Gram.Apos h _ _)) bR
    rw [ab,h.symm w b,bw] at lo
    change 1 * 1 ≤ commonIn A (redSet A u) a w at lo
    have eq := joint_split h u a w
    rw [h.symm w u,(mem_filter.mp mw).2.2,mul_zero] at eq
    have := h.red_cap _ _ aw
    unfold B; omega
  have count : toSet A B w ≤ blueIn A B i j + commonIn A B i w + commonIn A B j w := by
    unfold toSet blueIn commonIn
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    rcases h.binary i k with x | x <;> rcases h.binary j k with y | y <;>
      rcases h.binary w k with z | z <;> rw [x,y,z] <;> decide
  have := each mj ij iw jw
  have := each mi ((h.symm j i).trans ij) jw iw
  have out : 5 ≤ toSet A B w := (t.outside mw).2
  omega

end

section
open Finset Generate Catalog Lanes

def leafTerms : List Dual.Term :=
  [⟨0,8,1⟩,⟨8,2,1⟩,⟨2,6,1⟩,⟨6,11,1⟩,⟨11,0,1⟩,⟨3,7,1⟩,⟨0,3,1⟩,⟨0,7,1⟩,⟨2,3,1⟩,⟨2,7,1⟩,⟨6,3,1⟩,⟨6,7,1⟩,⟨8,3,1⟩,⟨8,7,1⟩,⟨11,3,1⟩,⟨11,7,1⟩]

theorem leaf_point : ∀ x0 x2 x3 x6 x7 x8 x11 : Bool,
    5 ≤ 2*(x3.toNat+x7.toNat) +
      (x0.toNat*x8.toNat +
       x8.toNat*x2.toNat +
       x2.toNat*x6.toNat +
       x6.toNat*x11.toNat +
       x11.toNat*x0.toNat +
       x3.toNat*x7.toNat +
       (1-x0.toNat)*(1-x3.toNat) +
       (1-x0.toNat)*(1-x7.toNat) +
       (1-x2.toNat)*(1-x3.toNat) +
       (1-x2.toNat)*(1-x7.toNat) +
       (1-x6.toNat)*(1-x3.toNat) +
       (1-x6.toNat)*(1-x7.toNat) +
       (1-x8.toNat)*(1-x3.toNat) +
       (1-x8.toNat)*(1-x7.toNat) +
       (1-x11.toNat)*(1-x3.toNat) +
       (1-x11.toNat)*(1-x7.toNat) + 0) := by decide +kernel

theorem no_leaf_pair {A : M} {u} (t : Root A 12 u) (he : full t = graph12 0) : False := by
  let i := t.red.atV 3
  let j := t.red.atV 7
  let B := blueSet A u
  have eq (k) (hk : k < 12) : t.graph k = graph12 0 k := by
    rw [← he,full,ite_eq_left hk]
  have ij : A i j = 1 := by
    have test : (t.graph 3).testBit 7 = true := by rw [eq 3 (by decide)]; decide +kernel
    exact of_decide_eq_true ((t.red.test _ (by decide : 7 < 12)).symm.trans test)
  have lim : toSet A B i + toSet A B j ≤ 16 := row_pair12 t
    (t.red.mem (by decide : 3 < 12)) (t.red.mem (by decide : 7 < 12)) ij
  have e0 := eq 0 (by decide)
  have e2 := eq 2 (by decide)
  have e3 := eq 3 (by decide)
  have e6 := eq 6 (by decide)
  have e7 := eq 7 (by decide)
  have e8 := eq 8 (by decide)
  have e11 := eq 11 (by decide)
  have cost : Dual.cost 12 t.graph leafTerms = 42 := by
    simp only [leafTerms,Dual.cost,Dual.rhs,Dual.hit,e0,e2,e3,e6,e7,e8,e11]
    decide +kernel
  have up : ∑ w ∈ B, (Dual.eval t.graph (t.red.row A w) leafTerms : ℤ) ≤ 42 :=
    (Dual.cost_bound t leafTerms (by decide)).trans_eq cost
  have per (w) (_ : w ∈ B) :
      5 ≤ 2 * (A i w + A j w) + (Dual.eval t.graph (t.red.row A w) leafTerms : ℤ) := by
    let m := t.red.row A w
    have ei : (bit m 3 : ℤ) = A i w := (t.red.entry t.avoid w (by decide)).trans (t.avoid.symm _ _)
    have ej : (bit m 7 : ℤ) = A j w := (t.red.entry t.avoid w (by decide)).trans (t.avoid.symm _ _)
    rw [← ei,← ej]
    suffices p : 5 ≤ 2 * (bit m 3 + bit m 7) + Dual.eval t.graph m leafTerms by exact_mod_cast p
    have low := leaf_point (m.testBit 0) (m.testBit 2) (m.testBit 3) (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 11)
    simp only [leafTerms,Dual.eval,Dual.indicator,Dual.hit,e0,e2,e3,e6,e8,e11,one_mul]
    simpa only [bit,add_assoc] using! low
  have total := sum_le_sum per
  have cb : (B.card : ℤ) = 15 := by exact_mod_cast t.blueCard
  rw [sum_const,nsmul_eq_mul,cb,sum_add_distrib,← mul_sum,sum_add_distrib] at total
  unfold toSet at lim
  omega

end

section
open Finset Generate Lanes LeapsInBounds.Proofs.B410.Dual

def weight {A : M} {u} (t : Root A 12 u) (i : ℕ) :=
  ∑ w ∈ blueSet A u, (bit (t.red.row A w) i : ℤ)

def linear12 (g : Rows) (y i k a b c j d l f p : ℕ) (ts : List Term) (v : ℤ) :=
  let U := units 32 12
  valid 12 ts && i < 12 && j < 12 && l < 12 && p < 12 && wt ts + k + d + f < 2^31 && y+a+b+c < 2^31 &&
  cost 12 g ts == v &&
  (ge 31 12 (words 12 g ts + k * plane 32 12 i + d * plane 32 12 j + f * plane 32 12 l)
    (y * U + a * plane 32 12 p + b * plane 32 12 1 + c * plane 32 12 3) |||
   ge 31 12 (countWord 32 12 4095) (8 * U)) == U

theorem linear12_sound {A : M} {u} (t : Root A 12 u) {g : Rows} (hg : full t = g)
    (y i k j d l f p a b c ts v) (h : linear12 g y i k a b c j d l f p ts v = true) :
    15 * (y : ℤ) + a * weight t p + b * weight t 1 + c * weight t 3 ≤
      v + k * weight t i + d * weight t j + f * weight t l := by
  subst g
  simp only [linear12,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv,hi⟩,hj⟩,hmL⟩,hp⟩,hl⟩,hr⟩,rfl⟩,he⟩ := h
  have eq (l) (hl : Dual.valid 12 l = true) :
      Dual.cost 12 t.graph l = Dual.cost 12 (full t) l ∧
      Dual.words 12 t.graph l = Dual.words 12 (full t) l := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons d l ih =>
      simp only [Dual.valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      have ei : full t d.i = t.graph d.i := by rw [full, ite_eq_left hl.1.1]
      have ej : full t d.j = t.graph d.j := by rw [full, ite_eq_left hl.1.2]
      simp only [Dual.cost, Dual.words, (ih hl.2).1, (ih hl.2).2, Dual.rhs, Dual.lane,
        Dual.hit, ei, ej]
      exact ⟨rfl,rfl⟩
  rw [← (eq ts hv).2] at he
  rw [← (eq ts hv).1]
  let lhs (m) := eval t.graph m ts + k * bit m i + d * bit m j + f * bit m l
  let r (m) := y + a * bit m p + b * bit m 1 + c * bit m 3
  have h1 (m) (_ : m < 2^12) : lhs m < 2^31 := by
    have := eval_le t.graph m ts
    have hm := Nat.mul_le_mul_left k (bit_le m i)
    have := Nat.mul_le_mul_left d (bit_le m j)
    have := Nat.mul_le_mul_left f (bit_le m l)
    unfold lhs; omega
  have h2 (m) (_ : m < 2^12) : r m < 2^31 := by
    have := Nat.mul_le_mul_left a (bit_le m p)
    have := Nat.mul_le_mul_left b (bit_le m 1)
    have := Nat.mul_le_mul_left c (bit_le m 3)
    unfold r; omega
  have h3 (m) (_ : m < 2^12) : countBits 12 m < 2^31 := by have := count_le 12 m; omega
  have point (w) (hw : w ∈ blueSet A u) :
      (r (t.red.row A w) : ℤ) ≤ lhs (t.red.row A w) := by
    let m := t.red.row A w
    have hm : m < 2^12 := mask_lt _ _
    have hs : (countBits 12 m : ℤ) ≤ 7 := (t.red.size t.avoid w).trans_le (t.outside hw).1
    have e := congrArg (fun z : ℕ => z.testBit (32*m)) he
    rw [words_eq hv,plane_eq _ _ i hi,plane_eq _ _ j hj,plane_eq _ _ l hmL,plane_eq _ _ p hp,plane_eq _ _ 1 (by decide),
      plane_eq _ _ 3 (by decide),scalar,scale,scale,scale,scale,scale,scale,plus,plus,plus,plus,plus,plus,
      show 4095 = (1 <<< 12) - (1 : ℕ) by decide,countWord_eq,scalar] at e
    simp only [Nat.testBit_or,count_ones] at e
    rw [test_units 31 12 _ hm,test_ge hm h1 h2,test_ge hm h3 (fun _ _ => by decide)] at e
    simp only [Bool.or_eq_true,decide_eq_true_eq] at e
    exact Nat.cast_le.mpr (e.resolve_right (by omega))
  have hs := sum_le_sum point
  have cb : ((blueSet A u).card : ℤ) = 15 := by exact_mod_cast t.blueCard
  simp only [r,lhs,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,cb] at hs
  exact hs.trans (add_le_add (add_le_add (add_le_add (cost_bound t ts hv) le_rfl) le_rfl) le_rfl)

end

section
open Generate

theorem no_fork {A : M} {u} (t : Root A 12 u) (h : full t = graph12 3) : False := by
  have x := linear12_sound t h (j:=0) (d:=0) (l:=0) (f:=0) (p:=0) (y:=123) (i:=0) (k:=14) (a:=0) (b:=0) (c:=0)
    (ts:=terms12 824 (number ["BU4)9#6x[i1ZAc2u(_M=@$UO8RFeceqr;&E6x2XhtA8o9ZW.JY",
      "&mH$R<'6n[vpChW&(?:I[uIMQD[D3_3@dfW-?>=c^caPB=HG+*","L/M86,H=K+fxms()L3XP)b"])) (v:=1745) (by decide +kernel)
  have y := linear12_sound t h (j:=0) (d:=0) (l:=0) (f:=0) (p:=0) (y:=328) (i:=1) (k:=54) (a:=0) (b:=0) (c:=0)
    (ts:=terms12 1080 (number ["'MYt(Y/oRboZ/`CVFuN#$OcTKJtu75V16=d/iBC:A5n,M@Pw@k",
      "NK_/PGH$wB]_Y:LW6+pc8F;o?):?+bpP''sEOf/UN9/OI>g:^c",
      "(03=g^0Bn1#$wPVSol5raR)PtQ9,j.8;B1j[%%+r"])) (v:=4532) (by decide +kernel)
  have z := linear12_sound t h (j:=0) (d:=0) (l:=0) (f:=0) (p:=0) (y:=328) (i:=3) (k:=54) (a:=0) (b:=0) (c:=0)
    (ts:=terms12 1080 (number ["$%[@0BM5wksJl(Gc8*qjt^avM08-[>r:vV)7;j^VSk&7&`OgO&",
      "Raj<``:5n9K054Tn^Pb^hVPCv`D<6Efw2TZjlb/s3LWY'E2vKK",
      "k7*7;8.^C4UdTC:^rZ+0qHWq*fA;Vo*u[uu(X[2."])) (v:=4532) (by decide +kernel)
  have s := linear12_sound t h (j:=0) (d:=0) (l:=0) (f:=0) (p:=0) (y:=25) (i:=0) (k:=0) (a:=1) (b:=3) (c:=3)
    (ts:=terms12 549 (number ["ApBoF-aO-*)U16W2qw#VqhjNZQr.mrW@)@*25&Uu/%$I82gx/%","r3eb75ei8MUoUunv-Hp"])) (v:=430) (by decide +kernel)
  norm_num at x y z s
  omega

end

namespace Trace
open Finset Lanes Generate

structure Cap where
  mask : ℕ
  lim : ℕ
  exactN : Bool

def Has (s m : ℕ) := s.testBit (8*m) = true

instance (s m : ℕ) : Decidable (Has s m) := inferInstanceAs (Decidable (_ = true))

def Holds (T : V → ℕ) (S : Finset V) (c : Cap) :=
  let n := (S.filter fun w => Has c.mask (T w)).card
  n ≤ c.lim ∧ (c.exactN = true → c.lim ≤ n)

def remove (s b : ℕ) := s ^^^ (s &&& b)

theorem has_remove {s b m} : Has (remove s b) m ↔ Has s m ∧ ¬ Has b m := by
  simp only [Has,remove,Nat.testBit_xor,Nat.testBit_and]
  cases s.testBit (8*m) <;> cases b.testBit (8*m) <;> decide

def narrow : List Cap → ℕ → ℕ
  | [], s => s
  | c::cs, s => narrow cs (if c.lim == 0 then remove s c.mask else s)

def debit (m : ℕ) (c : Cap) : Cap :=
  if c.mask.testBit (8*m) then ⟨c.mask,c.lim-1,c.exactN⟩ else c

def branches (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 0
  | n+1, s, x => x == 0 || (let m := Gram.pick x; let b := 1 <<< (8*m)
    f m s && branches f n (remove s b) (x ^^^ b))

variable {T : V → ℕ} {S : Finset V} {s : ℕ} {cs : List Cap}

theorem narrow_sound (ok : ∀ c ∈ cs, Holds T S c) (av : ∀ w ∈ S, Has s (T w)) :
    ∀ w ∈ S, Has (narrow cs s) (T w) := by
  induction cs generalizing s with
  | nil => exact av
  | cons c cs ih =>
    rw [narrow]
    apply ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    intro w hw
    split
    next hc =>
      refine has_remove.mpr ⟨av w hw,fun f => ?_⟩
      have : 0 < (S.filter fun z => Has c.mask (T z)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,f⟩⟩
      exact (not_lt.mpr ((ok c (by simp)).1.trans_eq (beq_iff_eq.mp hc))) this
    exact av w hw

theorem debit_sound (w) (hw : w ∈ S) (c) (ok : Holds T S c) :
    Holds T (S.erase w) (debit (T w) c) := by
  have eq : ((S.erase w).filter fun z => Has c.mask (T z)) =
      (S.filter fun z => Has c.mask (T z)).erase w := by ext; simp [and_assoc]
  unfold Holds at *
  unfold debit
  split
  next e =>
    have mem : w ∈ S.filter (fun z => Has c.mask (T z)) := mem_filter.mpr ⟨hw,e⟩
    simp only [eq,card_erase_of_mem mem]
    exact ⟨Nat.sub_le_sub_right ok.1 _,fun b => Nat.sub_le_sub_right (ok.2 b) _⟩
  next e =>
    have ne : w ∉ S.filter (fun z => Has c.mask (T z)) := fun h => e (mem_filter.mp h).2
    simp only [eq,erase_eq_of_notMem ne]
    exact ok

theorem branch_sound {f n x} (ok : branches f n s x = true)
    (av : ∀ w ∈ S, Has s (T w)) (ex : ∃ w ∈ S, Has x (T w)) :
    ∃ w ∈ S, ∃ d, (∀ z ∈ S, Has d (T z)) ∧ f (T w) d = true := by
  have ne : x ≠ 0 := by obtain ⟨w,_,h⟩ := ex; intro e; simp [Has,e] at h
  induction n generalizing s x with
  | zero => simp [branches,ne] at ok
  | succ n ih =>
    simp only [branches,beq_eq_false_iff_ne.mpr ne,Bool.false_or,Bool.and_eq_true] at ok
    by_cases h : ∃ w ∈ S, T w = Gram.pick x
    · obtain ⟨w,hw,e⟩ := h
      exact ⟨w,hw,s,av,by rw [e]; exact ok.1⟩
    push Not at h
    have skip (z) (hz : z ∈ S) : ¬ Has (1 <<< (8*Gram.pick x)) (T z) := by
      simp [Has,Nat.shiftLeft_eq,Ne.symm (h z hz)]
    obtain ⟨w,hw,hh⟩ := ex
    have e : Has (x ^^^ (1 <<< (8*Gram.pick x))) (T w) := by
      have := skip w hw
      simp only [Has, Nat.testBit_xor] at *
      simp [hh,this]
    exact ih ok.2 (fun z hz => has_remove.mpr ⟨av z hz,skip z hz⟩) ⟨w,hw,e⟩
      (by intro eq; simp [Has,eq] at e)

def select (s : ℕ) : List Cap → ℕ → ℕ
  | [], b => b
  | c::cs, b =>
    if c.exactN && c.lim != 0 then
      let x := s &&& c.mask
      if x == 0 then 0 else
        select s cs (if pressure x < pressure b then x else b)
    else select s cs b
where
  pressure (m : ℕ) := m % 255

theorem selected (ok : ∀ c ∈ cs, Holds T S c) (av : ∀ w ∈ S, Has s (T w))
    (b) (ex : ∃ w ∈ S, Has b (T w)) : ∃ w ∈ S, Has (select s cs b) (T w) := by
  induction cs generalizing b with
  | nil => exact ex
  | cons c cs ih =>
    specialize ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    rw [select]
    split
    next h =>
      simp only [Bool.and_eq_true,bne_iff_ne] at h
      obtain ⟨w,hw⟩ := card_pos.mp ((Nat.pos_of_ne_zero h.2).trans_le ((ok c (by simp)).2 h.1))
      obtain ⟨hw,hc⟩ := mem_filter.mp hw
      have hx : Has (s &&& c.mask) (T w) := by
        have e := av w hw; simp only [Has,Nat.testBit_and,Bool.and_eq_true] at *; exact ⟨e,hc⟩
      rw [ite_eq_right (show ¬ (s &&& c.mask == 0) = true by
        intro e; simp [Has,beq_iff_eq.mp e] at hx)]
      apply ih; split
      · exact ⟨w,hw,hx⟩
      exact ex
    exact ih b ex

def walk (done : Rows → Bool) : ℕ → Rows → List Cap → ℕ → Bool
  | 0, g, _, _ => done g
  | n+1, g, cs, s =>
    let d := narrow cs s
    branches (fun m a => walk done n (fun i => if i = n then m else g i)
      (cs.map (debit m)) a) 128 d (select d cs d)

theorem walk_sound {n g done} (size : S.card = n) (ok : ∀ c ∈ cs, Holds T S c)
    (av : ∀ w ∈ S, Has s (T w)) (h : walk done n g cs s = true) :
    ∃ (e : Label S n) (x : Rows), done x = true ∧
      (∀ i < n, x i = T (e.atV i)) ∧ ∀ i ≥ n, x i = g i := by
  induction n generalizing S g cs s with
  | zero =>
    obtain ⟨e⟩ := Label.exists_label size
    exact ⟨e,g,h,by simp,fun _ _ => rfl⟩
  | succ n ih =>
    rw [walk] at h
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    have hd := narrow_sound ok av
    obtain ⟨w,hw,d,ad,hn⟩ := branch_sound h hd (selected ok hd _ ⟨v,hv,hd v hv⟩)
    obtain ⟨e,x,done,hx,rest⟩ := ih (S:=S.erase w)
      (by rw [card_erase_of_mem hw,size,Nat.add_sub_cancel])
      (by intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact debit_sound w hw c (ok c hc))
      (fun z hz => ad z (mem_erase.mp hz).2) hn
    let f (i) := if i = n then w else e.atV i
    have onto : (range (n+1)).image f = S := by
      have eq : (range n).image f = S.erase w := (image_congr (show ∀ i ∈ range n, f i = e.atV i by
        intro i hi; simp [f,ne_of_lt (mem_range.mp hi)])).trans e.onto
      rw [range_add_one,image_insert,eq,show f n = w by simp [f],insert_erase hw]
    have inj : Set.InjOn f ↑(range (n+1)) := card_image_iff.mp (by rw [onto,card_range,size])
    refine ⟨⟨f,inj,onto⟩,x,done,?_,?_⟩
    · intro i hi
      change x i = T (f i)
      by_cases he : i = n
      · subst i; simp [rest n le_rfl,f]
      simpa only [f,ite_eq_right he] using hx i (by omega)
    intro i hi
    rw [rest i (by omega),ite_eq_right (by omega : i ≠ n)]

end Trace

namespace Trace
open Finset Lanes Generate PairKernel

def transpose (x : Rows) (i : ℕ) := mask (fun j => (x j).testBit i) 15

def instance12 (g x : Rows) (p q : ℕ) (ys zs : List ℕ) : Instance :=
  let l := List.range 12
  ⟨28,12,l.map g,l.map (transpose x),
   l.map (fun i => 1 + countBits 12 (g i) + countBits 15 (transpose x i)),p,q,ys,zs⟩

def pair (g x : Rows) (p q : ℕ) (ys zs : List ℕ) :=
  p < 15 && q < 15 && p != q && blockedPair (instance12 g x p q ys zs)

def single (g x : Rows) :=
  !(Catalog.every (fun i => choices (instance12 g x 0 0 [] []) i != 0) 15)

variable {A : M} {u : V} (t : Root A 12 u) {g x : Rows} (h : full t = g)
    (e : Label (blueSet A u) 15) (hx : ∀ i < 15, x i = t.red.row A (e.atV i))

include h hx

theorem models (p q ys zs) : Models (a:=instance12 g x p q ys zs) t e := by
  have eq (i) (hi : i < 12) : g i = t.graph i := by rw [← h,full,ite_eq_left hi]
  have tx (i) (hi : i < 12) : transpose x i = e.row A (t.red.atV i) := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 15
    · simp [transpose,test_mask,hj,hx j hj,t.red.test _ hi,e.test _ hj,t.avoid.symm (e.atV j)]
    simp [transpose,Label.row,test_mask,hj]
  have get (f : Rows) (i) (hi : i < 12) : ((List.range 12).map f)[i]! = f i := by
    rw [getElem!_pos _ _ (by simpa using hi),List.getElem_map,List.getElem_range]
  refine ⟨rfl,rfl,rfl,.inr rfl,fun i hi => (get g i hi).trans (eq i hi),
    fun i hi => (get _ i hi).trans (tx i hi),?_⟩
  intro i hi
  simp only [instance12,get _ i hi,eq i hi,tx i hi,Root.graph,Nat.cast_add,Nat.cast_one,
    t.red.size t.avoid,e.size t.avoid]
  rw [deg,split_univ t.avoid u,t.avoid.symm _ u,t.hit hi]
  rfl

theorem pair_false {p q ys zs} (ok : pair g x p q ys zs = true) : False := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  exact (models t h e hx p q ys zs).blockedPair_false ok.1.1.1 ok.1.1.2 ok.1.2 ok.2

theorem single_false (ok : single g x = true) : False := by
  have live (i) (hi : i < 15) : choices (instance12 g x 0 0 [] []) i ≠ 0 := by
    have := (models t h e hx 0 0 [] []).actual_choice (w:=i) hi
    intro z; simp [z] at this
  have f := (Catalog.every_eq (f:=fun i => choices (instance12 g x 0 0 [] []) i != 0)
    (n:=15)).mpr (fun i hi => bne_iff_ne.mpr (live i hi))
  simp [single,f] at ok
