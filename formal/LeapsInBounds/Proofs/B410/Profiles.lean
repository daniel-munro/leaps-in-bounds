module
public import LeapsInBounds.Proofs.B410.Forms

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Balance
open Finset Lanes Generate Catalog Ext

def score (f : ℕ → ℤ) := total (fun i => (12 - f i).toNat <<< (3*i)) 12

def ambient (g : Rows) (m i : ℕ) : ℤ := 1 + (countBits 12 (g i) : ℤ) + wtAt m i

def canonical (n m : ℕ) :=
  let d := ambient (graph12 n) m
  ∀ a : Action, legal (key12 n) a = true → score d ≤ score (d ∘ unpack 4 a.2)

theorem score_eq {d e : ℕ → ℤ} (h : ∀ i < 12, d i = e i) : score d = score e := by
  rw [score,score,total_eq,total_eq]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def lo (n : ℕ) := if n = 5 then 0x646666695566 else 0x666666666666
def hi (n : ℕ) := if n = 5 then 0x8688888a8888 else 0x888888888888

def shortfall (n m : ℕ) := ∑ i ∈ range 12, (12 - ambient (graph12 n) m i)

def Ready (n m : ℕ) := m < 16^12 ∧
  (∀ i < 12, unpack 4 (lo n) i ≤ unpack 4 m i ∧ unpack 4 m i ≤ unpack 4 (hi n) i) ∧
  canonical n m ∧ shortfall n m ≤ 11 ∧
  ∀ s k, 0 ≤ gap (graph12 n) m s k

theorem packed_weights {A : M} {u} (t : Root A 12 u) {l r} (b : InBox t l r) :
    ∃ m < 16^12, Weighted t m := by
  suffices ∀ j ≤ 12, ∃ m < 16^j, ∀ i < j, weight t i = (unpack 4 m i : ℤ)
    from this 12 le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨0,by decide,by intros; omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨m,hm,hw⟩ := ih (by omega)
    have lim := b j hj
    have ub : unpack 4 r j < 16 := lt_of_le_of_lt Nat.and_le_right (by decide)
    let w := (weight t j).toNat
    have lw : w < 16 := by unfold w; omega
    refine ⟨m + 16^j*w,?_,fun i hi => ?_⟩
    · rw [pow_succ]
      nlinarith
    have dec (a i) : unpack 4 a i = a / 16^i % 16 := by
      rw [unpack,field,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
        pow_mul,show 2^4 = (16 : ℕ) by decide]
    rw [dec]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
      rw [hw _ lt,dec,e,pow_add,pow_succ,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _
        (by positivity),Nat.add_mul_mod_self_left]
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hm,zero_add,Nat.mod_eq_of_lt lw]
    unfold w; omega

theorem high_limit {A : M} {u} (t : Root A 12 u) :
    (∑ i ∈ range 12, loss A (t.red.atV i)) ≤ 11 := by
  let R := redSet A u
  have low := rooted_row t.avoid u 5
  rw [t.degree] at low
  have pt (v) (hv : v ∈ R) :
      W 10 28 12 5 (common A u v) (deg A v) ≤ 66 - 72 * loss A v := by
    have := t.avoid.red_cap _ _ (mem_filter.mp hv).2
    have nn : 0 ≤ common A u v := by rw [← card_redCommon t.avoid]; omega
    have := max12 t.avoid v
    interval_cases common A u v <;> norm_num [W,loss] <;> omega
  have h := low.trans (sum_le_sum pt)
  have size : (R.card : ℤ) = 12 := (redSet_card t.avoid u).trans t.degree
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,size,← mul_sum,t.red.sum] at h
  omega

theorem profile {A : M} (h : Avoid A) {u} (hu : deg A u = 12) :
    ∃ n < 8, 5 ≤ n ∧ ∃ m, Ready n m ∧ ∃ t : Root A 12 u, full t = graph12 n ∧ Weighted t m := by
  classical
  obtain ⟨n,hn,pos,a,ha,_⟩ := remaining_three h hu
  let d (b : Root A 12 u) := deg A ∘ b.red.atV
  let P (k : ℕ) := ∃ b : Root A 12 u, full b = graph12 n ∧ score (d b) = k
  have ex : ∃ k, P k := ⟨_,a,ha,rfl⟩
  obtain ⟨t,hg,he⟩ := Nat.find_spec ex
  have box : InBox t (lo n) (hi n) := by
    have := (last_three t hn (by omega) hg).2
    unfold lo hi
    unfold finalBox at this
    split_ifs at * <;> assumption
  obtain ⟨m,limit,hm⟩ := packed_weights t box
  have eq (i) (i12 : i < 12) : d t i = ambient (graph12 n) m i := by
    unfold d ambient wtAt
    rw [Function.comp_apply,weight_degree t hg i12,hm _ i12]
  have sameLoss : shortfall n m = ∑ i ∈ range 12, loss A (t.red.atV i) := by
    apply sum_congr rfl
    intro i hi
    rw [← eq _ (mem_range.mp hi)]
    rfl
  refine ⟨n,hn,pos,m,⟨limit,?_,?_,?_,?_⟩,t,hg,hm⟩
  · intro i hi
    have := box i hi
    rw [hm _ hi] at this
    exact_mod_cast this
  · intro p law
    obtain ⟨b,hb,hp⟩ := permute t hg law
    have same : score (d b) = score (ambient (graph12 n) m ∘ unpack 4 p.2) := by
      apply score_eq
      intro i i12
      have v := every_eq.mp (Bool.and_eq_true_iff.mp law).1 i i12
      simp only [Bool.and_eq_true,decide_eq_true_eq] at v
      change deg A (b.red.atV i) = _
      rw [hp]
      exact eq _ v.1.1
    rw [← score_eq eq,he,← same]
    exact Nat.find_min' ex ⟨b,hb,rfl⟩
  · rw [sameLoss]; exact high_limit t
  · intro s k
    rw [← hg]
    exact (moment t hm s k).1

abbrev Rule := ℤ × (ℕ → ℕ → ℤ)
def obey (m : ℕ) (r : Rule) := 0 ≤ r.1 + ∑ i ∈ range 12, r.2 i (unpack 4 m i)

def low (n i) := unpack 4 (lo n) i
def width (n i) := unpack 4 (hi n) i - low n i + 1

def best (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | j+1 => max (f j) (best f j)

def opt (n) (r : Rule) (i) := best (fun v => r.2 i (low n i + v)) (width n i)
def start (n) (r : Rule) := r.1 + W17.sumOn 4095 (opt n r) 12

def combine (f : Rule → ℤ) : List Rule → ℤ
  | [] => 0
  | r::l => f r + 2^42 * combine f l

theorem clear_flags {f : Rule → ℤ} {l} (h : ∀ r ∈ l, 0 ≤ f r ∧ f r < 2^41) :
    0 ≤ combine f l ∧
    (combine f l).toNat &&& (combine (fun _ => 2^41) l).toNat = 0 := by
  induction l with
  | nil => simp [combine]
  | cons r l ih =>
    obtain ⟨le,lt⟩ := h r (by simp)
    obtain ⟨pos,eq⟩ := ih (fun a ha => h a (by simp [ha]))
    rw [combine,combine]
    refine ⟨by omega,?_⟩
    have split (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        (a + 2^42*b).toNat = 2^42*b.toNat+a.toNat := by omega
    have pos' : 0 ≤ combine (fun _ => 2^41) l := by
      clear * - l
      induction l with
      | nil => simp [combine]
      | cons a t e => rw [combine]; omega
    rw [split _ _ le pos,split _ _ (by decide) pos']
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (by omega : (f r).toNat < 2^42),
      Nat.testBit_two_pow_mul_add _ (by decide : (2^41 : ℤ).toNat < 2^42)]
    split
    · change (_ && (2^41 : ℕ).testBit k) = _
      by_cases e : k = 41
      · subst k; rw [Nat.testBit_lt_two_pow (by omega : (f r).toNat < 2^41)]; simp
      rw [Nat.testBit_two_pow]; simp [Ne.symm e]
    rw [← Nat.testBit_and,eq]; simp

def inc (n i v) (r : Rule) := r.2 i v - opt n r i
def sweep (n : ℕ) (l : List Rule) : ℕ → ℕ → ℤ → List ℕ
  | 0, m, _ => [m]
  | i+1, m, s => (List.range (width n i)).flatMap fun d =>
    let v := low n i + d
    let a := s + combine (inc n i v) l
    if a < 0 || (a.toNat &&& (combine (fun _ => 2^41) l).toNat != 0) then []
    else sweep n l i (16*m+v) a

def scanWeights (n : ℕ) (l : List Rule) := sweep n l 12 0 (combine (start n) l)

theorem scan_sound {n m l} (h : Ready n m) (rules : ∀ r ∈ l, obey m r)
    (ok : l.all (fun r => start n r < 2^41) = true) : m ∈ scanWeights n l := by
  rw [List.all_eq_true] at ok
  let w := unpack 4 m
  have b (i) (hi : i < 12) : low n i ≤ w i ∧ w i - low n i < width n i := by
    have := h.2.1 i hi
    unfold width low w; omega
  have le (r : Rule) (i) (hi : i < 12) : r.2 i (w i) ≤ opt n r i := by
    have step (g : ℕ → ℤ) (a j : ℕ) (hj : j < a) : g j ≤ best g a := by
      induction a with
      | zero => omega
      | succ a ih =>
        rw [best]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
        · exact le_max_of_le_right (ih lt)
        exact le_max_left _ _
    have := step (fun v => r.2 i (low n i+v)) _ _ (b i hi).2
    simpa only [opt,Nat.add_sub_of_le (b i hi).1] using this
  have init (r : Rule) : start n r = r.1 + ∑ i ∈ range 12, opt n r i := by
    rw [start,W17.sum_eq,show W17.sel 4095 12 = range 12 by decide]
  let rem (j : ℕ) (r : Rule) := ∑ i ∈ range j, (opt n r i - r.2 i (w i))
  have aux (j : ℕ) (hj : j ≤ 12) (u : Rule → ℤ)
      (hu : ∀ r ∈ l, rem j r ≤ u r ∧ u r < 2^41) :
      m ∈ sweep n l j (m/16^j) (combine u l) := by
    induction j generalizing u with
    | zero => simp [sweep]
    | succ j ih =>
      have dj : w j = m/16^j%16 := by
        rw [show w j = unpack 4 m j from rfl,unpack,field,Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]; rfl
      let v := fun r => u r + inc n j (w j) r
      have hv (r) (hr : r ∈ l) : rem j r ≤ v r ∧ v r < 2^41 := by
        have := hu r hr
        simp only [rem,sum_range_succ] at this
        have := le r j hj
        unfold rem v inc; omega
      have z := clear_flags (f:=v) (l:=l) (fun r hr => ⟨le_trans
        (sum_nonneg fun i hi => sub_nonneg.mpr (le r i ((mem_range.mp hi).trans hj)))
        (hv r hr).1,(hv r hr).2⟩)
      rw [sweep,List.mem_flatMap]
      refine ⟨_,List.mem_range.mpr (b j hj).2,?_⟩
      have add (a) : combine u a + combine (inc n j (w j)) a = combine v a := by
        induction a with
        | nil => simp [combine]
        | cons r a hi => simp only [combine,← hi,v]; ring
      have eq : 16*(m/16^(j+1))+w j = m/16^j := by
        rw [dj,pow_succ,← Nat.div_div_eq_div_mul]; omega
      simp only [Nat.add_sub_of_le (b j hj).1,add,z.2,eq,decide_eq_false (not_lt.mpr z.1),
        bne_self_eq_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]
      exact ih (by omega) v hv
  unfold scanWeights
  have bound := Nat.div_eq_of_lt h.1
  refine (show m ∈ sweep n l 12 (m/16^12) (combine (start n) l) → _ by rw [bound]; exact id)
    (aux 12 le_rfl (start n) ?_)
  intro r hr
  have := rules r hr
  unfold obey at this
  refine ⟨?_,of_decide_eq_true (ok r hr)⟩
  unfold rem w; rw [init,sum_sub_distrib]; omega

def miss (g : Rows) (i j : ℕ) : ℤ := if i = j ∨ (g i).testBit j then 0 else 1

def slope (g : Rows) (s i : ℕ) (k : ℤ) :=
  W17.sumOn s (fun j => miss g i j + miss g j i) 12 - 2*k

def momentRule (g : Rows) (s : ℕ) (k : ℤ) : Rule :=
  (gap g 0 s k, fun i v => if s.testBit i then slope g s i k * v else 0)

theorem momentRule_ok {n m} (h : Ready n m) (s k) : obey m (momentRule (graph12 n) s k) := by
  let g := graph12 n
  let S := W17.sel s 12
  have pair (i j) : cap g m i j = cap g 0 i j + (if i = j then wtAt m i else 0) +
      miss g i j * wtAt m i + miss g i j * wtAt m j := by
    simp only [cap,miss,wtAt,unpack,field,Nat.zero_shiftRight,Nat.zero_and,Nat.cast_zero]
    split_ifs <;> first | ring1 | simp_all
  have e : gap g m s k = gap g 0 s k + ∑ i ∈ S, slope g s i k * wtAt m i := by
    have d : ∑ i ∈ S, ∑ j ∈ S, (if i = j then wtAt m i else 0) = ∑ i ∈ S, wtAt m i :=
      sum_congr rfl fun i hi => by simp [hi]
    have z (i) : wtAt 0 i = 0 := by simp [wtAt,unpack,field]
    simp only [S,gap,slope,W17.sum_eq,pair,sum_add_distrib,sub_mul,add_mul,sum_mul,sum_sub_distrib,z,sum_const_zero]
    dsimp only [S] at d
    rw [d,sum_comm (f:=fun i j => miss g i j * wtAt m j),← mul_sum]
    ring
  have v := h.2.2.2.2 s k
  rw [e] at v
  simpa only [obey,momentRule,S,W17.sel,sum_filter,wtAt] using v

def lack (g : Rows) (i v : ℕ) : ℤ := 11 - (countBits 12 (g i) : ℤ) - v

def symRule (g : Rows) (a : Action) : Rule :=
  (0, fun i v =>
    let x := (lack g i v).toNat
    ((x <<< (3*unpack 4 a.1 i) : ℕ) : ℤ) - ((x <<< (3*i) : ℕ) : ℤ))

theorem permFacts {n a} (law : legal (key12 n) a = true) :
    let p := unpack 4 a.2
    (∀ i ∈ range 12, unpack 4 a.1 (p i) = i) ∧ (∀ i ∈ range 12, p i ∈ range 12) ∧
    Set.InjOn p ↑(range 12) ∧ (range 12).image p = range 12 := by
  let p := unpack 4 a.2
  have step (i) (hi : i ∈ range 12) := every_eq.mp (Bool.and_eq_true_iff.mp law).1 i (mem_range.mp hi)
  have inv (i) (hi : i ∈ range 12) : unpack 4 a.1 (p i) = i :=
    beq_iff_eq.mp (every_eq.mp (Bool.and_eq_true_iff.mp law).2 i (mem_range.mp hi))
  have mem (i) (hi : i ∈ range 12) : p i ∈ range 12 :=
    mem_range.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (step i hi)).1).1)
  have inj : Set.InjOn p ↑(range 12) := fun i hi j hj e =>
    (inv i hi).symm.trans ((congrArg (unpack 4 a.1) e).trans (inv j hj))
  have onto : (range 12).image p = range 12 := eq_of_subset_of_card_le
    (image_subset_iff.mpr mem) (card_image_iff.mpr inj).ge
  exact ⟨inv,mem,inj,onto⟩

theorem symRule_ok {n m a} (h : Ready n m) (law : legal (key12 n) a = true) :
    obey m (symRule (graph12 n) a) := by
  have s := h.2.2.1 a law
  let p := unpack 4 a.2
  obtain ⟨inv,_,inj,onto⟩ := permFacts law
  let x (i) := (12 - ambient (graph12 n) m i).toNat
  have eq : ∑ i ∈ range 12, (x i <<< (3*unpack 4 a.1 i)) =
      ∑ i ∈ range 12, (x (p i) <<< (3*i)) := by
    conv => lhs; arg 1; rw [← onto]
    rw [sum_image inj]
    exact sum_congr rfl fun i hi => by rw [inv i hi]
  have e (i) : lack (graph12 n) i (unpack 4 m i) = 12 - ambient (graph12 n) m i := by
    unfold lack ambient wtAt; ring
  simp only [obey,symRule,e,zero_add,sum_sub_distrib,← Nat.cast_sum,sub_nonneg,Nat.cast_le]
  rw [eq]
  simpa only [score,total_eq,Function.comp_apply] using s

def filters (n : ℕ) (ps : List Action) (ws : List Trace.Window) : List Rule :=
  let g := graph12 n
  (11,fun i v => -lack g i v) ::
    (ps.map (symRule g) ++ ws.map fun z => momentRule g z.1 z.2)

theorem filters_ok {n m ps ws} (h : Ready n m) (law : List.all ps (legal (key12 n)) = true) :
    ∀ r ∈ filters n ps ws, obey m r := by
  have e (i) : lack (graph12 n) i (unpack 4 m i) = 12 - ambient (graph12 n) m i := by
    unfold lack ambient wtAt; ring
  intro r hr
  simp only [filters,List.mem_cons,List.mem_append,List.mem_map] at hr
  rcases hr with rfl | ⟨a,ha,rfl⟩ | ⟨z,_,rfl⟩
  · simp only [obey,e,sum_neg_distrib]; have := h.2.2.2.1; unfold shortfall at this; omega
  · exact symRule_ok h (List.all_eq_true.mp law a ha)
  exact momentRule_ok h _ _

open Finset Generate Catalog Ext LeapsInBounds.Proofs.B410.Dual

def slopeAt (c : Cut) (i : ℕ) :=
  let f (d : Term) : ℤ := if d.i = i then 1 else 0
  amount (fun d => if d.i = d.j then f d else 0) c.plus - amount f c.minus

def priceRule (g : Rows) (c : Cut) (a : Action) : Rule :=
  (budget g 0 c,fun i v => slopeAt c (unpack 4 a.1 i) * v)

theorem price_eq {g D c} (ok : check 12 g D c = true) (m) :
    budget g m c = budget g 0 c + ∑ i ∈ range 12, slopeAt c i * wtAt m i := by
  have split (p : Term → Prop) [DecidablePred p] (f : Term → ℤ) (l : List Term)
      (h : valid 12 l = true) :
      amount (fun d => if p d then exactRow m d else f d) l =
      amount (fun d => if p d then exactRow 0 d else f d) l +
        ∑ i ∈ range 12, amount (fun d => if p d then if d.i = i then 1 else 0 else 0) l * wtAt m i := by
    induction l with
    | nil => simp [amount]
    | cons d l ih =>
      simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [amount,amount,ih h.2]
      by_cases e : p d
      · simp only [amount,e,↓reduceIte,add_mul,sum_add_distrib,mul_ite,mul_one,mul_zero,
          ite_mul,zero_mul,sum_ite_eq,mem_range,h.1.1,exactRow,unpack,field,Nat.zero_shiftRight,
          Nat.zero_and,Nat.cast_zero,wtAt]
        ring
      simp only [amount,e,↓reduceIte,mul_zero,zero_add]; ring
  simp only [check,Bool.and_eq_true] at ok
  have x := split (fun d => d.i = d.j) (rhs 12 g) c.plus ok.1.1.1.1.1
  have y := split (fun _ => True) (fun _ => 0) c.minus ok.1.1.1.1.2
  simp only [↓reduceIte] at y
  unfold budget charge base
  simp only [slopeAt,x,y,sub_mul,sum_sub_distrib]
  ring

def accepts (n : ℕ) (pc : Cut) (cs : List Cut) :=
  let g := graph12 n
  check 12 g small pc && budget g 0 pc == 0 && every (fun i => slopeAt pc i == 0) 12 &&
    cs.all (check 12 g (tight 12 g small pc))

theorem prices_ok {n m ps pc cs} (hn : n < 8) (lo' : 5 ≤ n)
    (law : List.all ps (legal (key12 n)) = true) (ok : accepts n pc cs = true)
    {A : M} {u} (t : Root A 12 u) (hg : full t = graph12 n) (h : Weighted t m) :
    ∀ r ∈ ps.flatMap (fun a => cs.map (fun c => priceRule (graph12 n) c a)), obey m r := by
  intro r hr
  simp only [List.mem_flatMap,List.mem_map] at hr
  obtain ⟨a,ha,c,hc,rfl⟩ := hr
  have la := List.all_eq_true.mp law a ha
  obtain ⟨b,hb,hp⟩ := permute t hg la
  change full b = graph12 n at hb
  have box := (last_three b hn (by omega) hb).2
  unfold finalBox at box
  obtain ⟨k,_,hw⟩ := packed_weights b (l:=lo n) (r:=hi n) (by unfold lo hi; split_ifs at * <;> assumption)
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,every_eq,beq_iff_eq] at ok
  have zero : budget (graph12 n) k pc = 0 := by
    rw [price_eq ok.1.1.1,ok.1.1.2,zero_add]
    exact sum_eq_zero fun i hi => by rw [ok.1.2 i (mem_range.mp hi),zero_mul]
  have pos : 0 ≤ budget (graph12 n) k c := by
    by_contra! neg
    exact chain_sound (first:=pc) (steps:=[]) (last:=c) (by
      simp [chain,run,ok.1.1.1,zero,ok.2 c hc,neg]) b hb hw
  let p := unpack 4 a.2
  obtain ⟨inv,mem,inj,onto⟩ := permFacts la
  rw [price_eq (ok.2 c hc)] at pos
  simp only [obey,priceRule]
  conv => rhs; rhs; arg 1; rw [← onto]
  rw [sum_image inj]
  refine pos.trans_eq (congrArg (_ + ·) (sum_congr rfl fun i hi => ?_))
  rw [inv _ hi,wtAt,← hw i (mem_range.mp hi),← h _ (mem_range.mp (mem i hi))]
  congr 1
  exact sum_congr rfl fun w _ => by
    rw [b.red.entry b.avoid w (mem_range.mp hi),t.red.entry t.avoid w (mem_range.mp (mem i hi)),hp]

structure Batch where
  group : List Action
  windows : List Trace.Window
  first : Cut
  cuts : List Cut

def Batch.rules (b : Batch) (n) :=
  filters n b.group b.windows ++
    b.group.flatMap fun a => b.cuts.map fun c => priceRule (graph12 n) c a

def Batch.valid (b : Batch) (n) :=
  b.group.all (legal (key12 n)) && accepts n b.first b.cuts &&
    (b.rules n).all fun r => start n r < 2^41

def Batch.rows (b : Batch) (n) := scanWeights n (b.rules n)

theorem covered {b : Batch} {n m} (hn : n < 8) (lo' : 5 ≤ n) (ok : b.valid n = true)
    (r : Ready n m) {A : M} {u} (t : Root A 12 u) (hg : full t = graph12 n) (h : Weighted t m) :
    m ∈ b.rows n := by
  simp only [Batch.valid,Bool.and_eq_true] at ok
  apply scan_sound r _ ok.2
  intro c hc
  exact (List.mem_append.mp hc).elim (filters_ok r ok.1.1 c)
    (prices_ok hn lo' ok.1.1 ok.1.2 t hg h c)

-- A hint chooses one inequality to test. Out-of-range indices keep the row.
def pricePass (rs : List Rule) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m::ms, z =>
    let tail := pricePass rs ms (z >>> 11)
    if (rs[z % 2048]?).any (fun r =>
        r.1 + W17.sumOn 4095 (fun i => r.2 i (unpack 4 m i)) 12 < 0)
    then tail else m::tail

theorem pass_mem {m rs} (h : ∀ r ∈ rs, obey m r) {ms : List ℕ} (hm : m ∈ ms) (z) :
    m ∈ pricePass rs ms z := by
  induction ms generalizing z with
  | nil => contradiction
  | cons k ks ih =>
    rw [pricePass]
    split
    next e =>
      apply ih
      rcases List.mem_cons.mp hm with rfl | t
      · simp only [Option.any_eq_true,decide_eq_true_eq] at e
        obtain ⟨r,hr,v⟩ := e
        rw [W17.sum_eq,show W17.sel 4095 12 = range 12 by decide] at v
        exact (v.not_ge (h r (List.mem_of_getElem? hr))).elim
      exact t
    exact List.mem_cons.mpr ((List.mem_cons.mp hm).imp_right fun t => ih t _)

structure Prices where
  cuts : List Cut
  hints : ℕ

-- Lower diagonal coefficients follow the 78 upper triangular entries.
def rate (y w x : ℕ) : Cut :=
  let r := List.range 12
  let term (i j k : ℕ) : List Term :=
    let a := unpack w x k
    if a = 0 then [] else [⟨i,j,a⟩]
  ⟨y,r.flatMap (fun j => (List.range (j+1)).flatMap fun i => term i j (j*(j+1)/2+i)),
    r.flatMap fun i => term i i (78+i)⟩

-- Eight bits for the threshold, three for the coefficient width.
def priceData (n x : Nat) :=
  let read := fun m : Nat =>
    let b := field 3 (m >>> 8) 0
    ((m % 256,b,field (90*b) (m >>> 11) 0),m >>> (11+90*b))
  (readMany read n x).1

def rates (n x : ℕ) := (priceData n x).map fun (y,b,p) => rate y b p

def Prices.rows (p : Prices) (b : Batch) (n) :=
  pricePass (b.group.flatMap fun a => p.cuts.map fun c => priceRule (graph12 n) c a)
    (b.rows n) p.hints

theorem priced {p : Prices} {b : Batch} {n m} (hn : n < 8) (lo' : 5 ≤ n)
    (ok : b.valid n = true) (cert : accepts n b.first p.cuts = true)
    (r : Ready n m) {A : M} {u} (t : Root A 12 u) (hg : full t = graph12 n) (h : Weighted t m) :
    m ∈ p.rows b n := by
  have mem := covered hn lo' ok r t hg h
  simp only [Batch.valid,Bool.and_eq_true] at ok
  exact pass_mem (prices_ok hn lo' ok.1.1 cert t hg h) mem _
