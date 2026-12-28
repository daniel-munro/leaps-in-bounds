module
public import LeapsInBounds.Proofs.C1584.Eliminate

/-! A checked acceleration of the original private-column search. An advice
byte chooses a subset of the eight rows. Any excess beyond the total
slack can be deleted. No correctness condition is imposed on the advice. -/
@[expose] public section
namespace C1584.Scan.Cut
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- Lane k contains the whole domain with at most k marks on the
selected rows. Moving a mask up one lane accounts for a set bit. -/
def repeatMask (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a ||| (repeatMask a n <<< 256)

def lanes (s : ℕ) : ℕ → ℕ
  | 0 => 2^2304 - 1
  | n+1 =>
    let m := lanes s n
    if s.testBit n then (m &&& repeatMask (rowBits n false) 9) |||
      ((m &&& repeatMask (rowBits n true) 9) <<< 256) else m

def atMost (m k : ℕ) := (m >>> (k*256)) &&& (2^256-1)

def find (m d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | n+1, k => if d &&& atMost m k == 0 then find m d n (k+1) else k

def cost (m d : ℕ) := find m d 8 0

def trim (m slack : ℕ) (d : Item) : Item :=
  let k := cost m d.2 + slack
  (d.1, if k < 8 then d.2 &&& atMost m k else d.2)

def cut (s : ℕ) (u ds : List Item) : Option (List Item) :=
  let m := memo 8 (fun a => lanes a 8) s
  let need := (u.map fun i => wt (s &&& i.2)).sum + (ds.map fun d => cost m d.2).sum
  if need > 7 * wt s then none
  else some (ds.map (trim m (7 * wt s - need)))

def next (u : List Item) (i : Item) (r : ℕ) (ds : List Item) :=
  ds.map (restrict u i r (room (i::u) ds.length))

/-- Zero signals failure. A nonzero result is the remaining advice, passed
to the next sibling. Only high nodes consume a byte, zero for branching. -/
def scan : ℕ → List Item → ℕ → List Item → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | _+1, _, _, [], _ => 0
  | n+1, u, r, (t,d)::ds, c =>
    if c == 0 then 0 else
    if ((t,d)::ds).any (fun v => v.2 == 0) then c else
    if t.2 || c % 256 == 0 then
      (choices 256 (d &&& ties u)).foldl (fun h b =>
        let rem := r - extra t b
        scan n ((t,b)::u) rem (next u (t,b) rem ds) h) (if t.2 then c else c / 256)
    else
      match cut (c%256) u ((t,d)::ds) with
      | none => c / 256
      | some vs => scan n u r vs (c / 256)

def check (ts : List Tag) (c : ℕ) :=
  let r := budget ts
  scan 20 [] r (ts.map fun t => (t,possible t r)) c != 0

variable {u xs ds : List Item} {x d : Item} {s : ℕ}

private def count (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count s n + (s.testBit n).toNat

private theorem pop : ∀ b ∈ List.range 256, count b 8 = wt b := by decide +kernel

private theorem sums (hs : s < 256) (bal : rows xs) :
    (xs.map fun x => wt (s &&& x.2)).sum = 7 * wt s := by
  have bit (k : ℕ) (hk : k < 8) :
      (xs.map fun x => ((s &&& x.2).testBit k).toNat).sum = 7 * (s.testBit k).toNat := by
    rw [← bal k (List.mem_range.mpr hk)]
    clear bal
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases a : s.testBit k <;> cases b : x.2.testBit k <;>
        simp [Nat.testBit_and,a,b] at ih ⊢ <;> omega
  have partialSum (n : ℕ) (hn : n ≤ 8) :
      (xs.map fun x => count (s &&& x.2) n).sum = 7 * count s n := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have plus (f g : Item → ℕ) :
          (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
        clear bal bit ih
        induction xs <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] <;> omega
      simp only [count,plus,ih (by omega),bit n (by omega),Nat.mul_add]
  rw [← pop s (List.mem_range.mpr hs),← partialSum 8 (by decide)]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (pop _ (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left hs))).symm

private theorem repeatBit {n k b a : ℕ} (hk : k < n) (hb : b < 256) (ha : a < 2^256) :
    (repeatMask a n).testBit (k*256+b) = a.testBit b := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [repeatMask,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases k with
    | zero => simp [Nat.not_le.mpr hb]
    | succ k =>
      have lt : a < 2^((k+1)*256+b) :=
        ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow lt,decide_eq_true (by omega : (k+1)*256+b ≥ 256),
        show (k+1)*256+b-256 = k*256+b by omega,ih (by omega)]
      simp

private theorem laneBit (s : ℕ) {b k n : ℕ} (hb : b < 256) (hn : n ≤ 8) (hk : k ≤ 8) :
    (lanes s n).testBit (k*256+b) = true ↔ count (s &&& b) n ≤ k := by
  induction n generalizing k with
  | zero =>
    rw [lanes,count,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  | succ n ih =>
    have hn' : n < 8 := by omega
    have bit (z : Bool) (j : ℕ) (hj : j ≤ 8) :
        (repeatMask (rowBits n z) 9).testBit (j*256+b) = true ↔ b.testBit n = z := by
      have bound : rowBits n z < 2^256 := by
        exact (show ∀ n ∈ List.range 8, ∀ z : Bool, rowBits n z < 2^256 by decide +kernel)
          n (List.mem_range.mpr hn') z
      rw [repeatBit (by omega) hb bound,rowBits,memo_eq 3 _ n hn',bitsBit,and_iff_right hb,
        beq_iff_eq]
    rw [lanes,count,Nat.testBit_and]
    cases e : s.testBit n
    · simp [ih hn'.le hk]
    simp only [ite_true,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,Nat.testBit_and,ih hn'.le hk,bit _ k hk,decide_eq_true_eq,Bool.true_and]
    cases k with
    | zero => cases a : b.testBit n <;> simp [Nat.not_le.mpr hb]
    | succ k =>
      rw [show (k+1)*256+b-256 = k*256+b by omega,ih hn'.le (by omega),bit _ k (by omega)]
      cases a : b.testBit n <;> simp ; omega

private theorem maskBit (hs : s < 256) {b k : ℕ} (hb : b < 256) (hk : k ≤ 8) :
    (atMost (lanes s 8) k).testBit b = true ↔ wt (s &&& b) ≤ k := by
  rw [atMost,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hb,Bool.and_true,laneBit _ hb le_rfl hk,
    pop _ (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left hs))]

private theorem possibleCost (hs : s < 256) (h : allows x d) (lt : x.2 < 256) :
    cost (lanes s 8) d.2 ≤ wt (s &&& x.2) ∧
    ∀ r, wt (s &&& x.2) ≤ cost (lanes s 8) d.2 + r →
      allows x (trim (lanes s 8) r d) := by
  constructor
  · have le (n k : ℕ) (len : k+n = 8) (lo : k ≤ wt (s &&& x.2)) :
        find (lanes s 8) d.2 n k ≤ wt (s &&& x.2) := by
      induction n generalizing k with
      | zero => exact lo
      | succ n ih =>
        rw [find]
        split
        · rename_i eq
          apply ih _ (by omega)
          by_contra! bad
          have bit := (maskBit hs lt (by omega : k ≤ 8)).mpr (by omega)
          have := Nat.testBit_and d.2 (atMost (lanes s 8) k) x.2
          rw [eq_of_beq eq,Nat.zero_testBit,h.2,bit] at this
          contradiction
        · exact lo
    exact le 8 0 rfl (Nat.zero_le _)
  · intro r upper
    refine ⟨h.1,?_⟩
    unfold trim
    dsimp only
    split
    · rw [Nat.testBit_and,h.2,(maskBit hs lt (by omega)).mpr upper]; rfl
    · exact h.2

private theorem bounds (hs : s < 256) (h : List.Forall₂ allows xs ds)
    (lt : ∀ x ∈ xs, x.2 < 256) :
    let n := (ds.map fun d => cost (lanes s 8) d.2).sum
    let m := (xs.map fun x => wt (s &&& x.2)).sum
    n ≤ m ∧ ∀ r, m ≤ n + r →
      List.Forall₂ allows xs (ds.map (trim (lanes s 8) r)) := by
  induction h with
  | nil => exact ⟨le_rfl,fun _ _ => .nil⟩
  | cons a _ ih =>
    obtain ⟨le,ok⟩ := possibleCost hs a (lt _ (.head _))
    obtain ⟨le',ok'⟩ := ih (fun _ hx => lt _ (.tail _ hx))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add le le',fun s eq =>
      .cons (ok s (by omega)) (ok' s (by omega))⟩

private theorem safe (hs : s < 256) (h : List.Forall₂ allows xs ds)
    (lt : ∀ x ∈ xs, x.2 < 256) (bal : rows (u ++ xs)) :
    ∃ vs, cut s u ds = some vs ∧ List.Forall₂ allows xs vs := by
  have sum := sums hs bal
  rw [List.map_append,List.sum_append] at sum
  obtain ⟨lo,ok⟩ := bounds hs h lt
  rw [cut,memo_eq 8 _ s hs]
  split
  · omega
  · exact ⟨_,rfl,ok _ (by omega)⟩

/- Recover a hypothetical surviving branch of the OLD search. A branch
must still have room to reach seven marks in each row. Thus the final
counts are equalities, even without appealing to a geometric witness. -/
private theorem chosen {n d b : ℕ} (h : b ∈ choices n d) : d.testBit b = true := by
  induction n generalizing d with
  | zero => simp [choices] at h
  | succ n ih =>
    rw [choices] at h
    split at h
    · contradiction
    · rename_i ne
      rcases List.mem_cons.mp h with rfl|mem
      · exact Nat.testBit_log2 ne
      · have := ih mem
        simp [Nat.testBit_mod_two_pow] at this
        tauto

private theorem inside {b : ℕ} (h : (ties u).testBit b = true) : b < 256 := by
  unfold ties at h
  generalize List.range 7 = l at h
  induction l with
  | nil => simpa only [List.foldr_nil,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using h
  | cons k ks ih =>
    apply ih
    rw [List.foldr_cons] at h
    split at h
    · exact (Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ h)).1
    · exact h

private theorem factor (u : List Item) (i : Item) (r m : ℕ) (x d : Item) :
    allows x (restrict u i r m d) ↔ allows x d ∧
      allows x (restrict u i r m (x.1,m)) := by
  have swap (a b c : ℕ) : a &&& b &&& c = a &&& c &&& b := by
    rw [Nat.and_assoc,Nat.and_comm b c,← Nat.and_assoc]
  have step (l : List Item) (a b : ℕ) (t : Tag) :
      let f := fun y => l.foldr (fun j v =>
        if j.1.1 &&& (i.1.1 &&& t.1) == 0 then v &&& hits (j.2 &&& i.2) else v) y
      f (a &&& b) = f a &&& b := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      dsimp only [List.foldr_cons] at *
      split <;> simp only [ih,swap _ b]
  rcases x with ⟨t,b⟩
  rcases d with ⟨s,c⟩
  by_cases e : t = s
  · subst s
    simp only [allows,restrict,true_and,Nat.and_self]
    split <;> simp only [swap _ c,step,Nat.testBit_and,Bool.and_eq_true] <;> tauto
  · simp [allows,restrict,e]

private def guardBit (u : List Item) (x : Item) (r n : ℕ) (y : Item) :=
  let m := room (x::u) n
  allows y (restrict u x r m (y.1,m))

private def branchOK : List Item → ℕ → List Item → Prop
  | _, _, [] => True
  | u, r, x::xs =>
    let a := r - extra x.1 x.2
    (ties u).testBit x.2 = true ∧
    (∀ y ∈ xs, guardBit u x a xs.length y) ∧ branchOK (x::u) a xs

private theorem next_iff (u : List Item) (i : Item) (r : ℕ) :
    List.Forall₂ allows xs (next u i r ds) ↔
    List.Forall₂ allows xs ds ∧ ∀ y ∈ xs, guardBit u i r xs.length y := by
  rw [next,List.forall₂_map_right_iff]
  generalize hm : room (i :: u) ds.length = m
  constructor
  · intro h
    have len := h.length_eq
    refine ⟨strengthen h (fun y _ d a => ((factor ..).mp a).1),?_⟩
    rw [len]
    unfold guardBit
    rw [hm]
    clear hm len
    induction h with
    | nil => simp
    | cons a _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact ((factor ..).mp a).2
      · exact ih y mem
  · rintro ⟨h,b⟩
    unfold guardBit at b
    rw [h.length_eq,hm] at b
    exact strengthen h (fun y hy d a => (factor ..).mpr ⟨a,b y hy⟩)

private def feasible (u xs : List Item) : Prop :=
  ∀ k ∈ List.range 8,
    let a := (u.filter fun i => i.2.testBit k).length
    a ≤ 7 ∧ 7 ≤ a + xs.length

private theorem finish {r : ℕ} (ok : branchOK u r xs) (f : feasible u xs)
    (av : ∀ x ∈ xs, (room u xs.length).testBit x.2 = true) : rows (u ++ xs) := by
  induction xs generalizing u r with
  | nil =>
    intro k hk
    simpa using (show (u.filter fun i => i.2.testBit k).length = 7 from by
      have := f k hk
      simp only [List.length_nil] at this
      omega)
  | cons x xs ih =>
    rw [branchOK] at ok
    obtain ⟨_,g,h⟩ := ok
    have allow : ∀ y ∈ xs, (room (x::u) xs.length).testBit y.2 = true := by
      intro y hy
      exact ((factor ..).mp (g y hy)).1.2
    have f' : feasible (x::u) xs := by
      intro k hk
      have le := f k hk
      have b := av x (.head _)
      unfold room at b
      have lt := List.mem_range.mp hk
      generalize List.range 8 = l at b hk
      induction l with
      | nil => contradiction
      | cons a l ih =>
        simp only [List.foldr_cons] at b
        rcases List.mem_cons.mp hk with rfl|mem
        · have rule (w : Bool) (m : ℕ) (bit : (m &&& rowBits k w).testBit x.2 = true) :
              x.2.testBit k = w := by
            rw [Nat.testBit_and,rowBits,memo_eq 3 _ k lt] at bit
            exact beq_iff_eq.mp ((bitsBit ..).mp (Bool.and_eq_true_iff.mp bit).2).2
          simp only [List.length_cons,List.filter_cons] at le b ⊢
          split at b
          · rename_i h
            rw [ite_eq_right (by simp [rule _ _ b])]
            have := eq_of_beq h
            omega
          · rename_i h
            have ne := mt beq_iff_eq.mpr h
            split at b
            · rw [ite_eq_left (rule _ _ b),List.length_cons]
              omega
            · rename_i e
              have := mt beq_iff_eq.mpr e
              split <;> (try rw [List.length_cons]) <;> omega
        · refine ih ?_ mem
          split at b
          · rw [Nat.testBit_and] at b; exact (Bool.and_eq_true_iff.mp b).1
          · split at b
            · rw [Nat.testBit_and] at b; exact (Bool.and_eq_true_iff.mp b).1
            · exact b
    intro k hk
    rw [(List.perm_middle (a:=x) (l₁:=u) (l₂:=xs) |>.filter _).length_eq]
    exact ih h f' allow k hk

private theorem extract {n r : ℕ} (fuel : ds.length = n) (h : dead n u r ds = false) :
    ∃ xs, List.Forall₂ allows xs ds ∧ branchOK u r xs := by
  induction n generalizing ds u r with
  | zero =>
    have : ds = [] := List.length_eq_zero_iff.mp fuel
    subst ds
    exact ⟨[],.nil,trivial⟩
  | succ n ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨t,d⟩ := d
      rw [dead,List.all_eq_false] at h
      obtain ⟨b,hb,ok⟩ := h
      have good := chosen hb
      rw [Nat.testBit_and,Bool.and_eq_true] at good
      have ok := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ok)
      obtain ⟨xs,valid,rest⟩ := ih (ds:=next u (t,b) (r - extra t b) ds)
        (by simp [next]; simpa using fuel) ok.2
      obtain ⟨a,g⟩ := (next_iff ..).mp valid
      exact ⟨(t,b)::xs,.cons ⟨rfl,good.1⟩ a,good.2,g,rest⟩

private theorem fold {f : ℕ → ℕ → ℕ} {l : List ℕ} {b : ℕ} (m : b ∈ l)
    (hz : ∀ k, f 0 k = 0) (hb : ∀ c, f c b = 0) (c : ℕ) : l.foldl f c = 0 := by
  have zero (l : List ℕ) : l.foldl f 0 = 0 := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons,hz,ih]
  induction l generalizing c with
  | nil => contradiction
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp m with rfl|h
    · rw [hb,zero]
    · exact ih h _

private theorem noAdvice (n : ℕ) (u : List Item) (r : ℕ) (ds : List Item) :
    scan n u r ds 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases ds with
    | nil => rfl
    | cons d ds => cases d; rw [scan]; rfl

private theorem small {r : ℕ} (ok : branchOK u r xs) : ∀ x ∈ xs, x.2 < 256 := by
  induction xs generalizing u r with
  | nil => simp
  | cons a xs ih =>
    rw [branchOK] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact inside ok.1
    · exact ih ok.2.2 _ mem

private theorem sound {r : ℕ} (n : ℕ) (c : ℕ) (ok : branchOK u r xs)
    (bal : rows (u ++ xs))
    (h : List.Forall₂ allows xs ds) : scan n u r ds c = 0 := by
  induction n generalizing u xs r ds c with
  | zero => rfl
  | succ n ih =>
    cases h with
    | nil => rfl
    | @cons i d xs ds a tail =>
      obtain ⟨t,mask⟩ := d
      obtain ⟨s,b⟩ := i
      have eq : s = t := a.1
      subst s
      have hd : mask.testBit b = true := a.2
      rw [scan,noEmpty (.cons a tail)]
      simp only [Bool.false_eq_true,ite_false]
      split
      · rfl
      split
      · rw [branchOK] at ok
        have lim : ties u < 2^256 := by
          unfold ties
          generalize List.range 7 = l
          induction l with
          | nil => exact (show 2^256-1 < (2:ℕ)^256 by decide)
          | cons _ _ h =>
            rw [List.foldr_cons]
            split
            · exact Nat.lt_of_le_of_lt Nat.and_le_left h
            · exact h
        have mem : b ∈ choices 256 (mask &&& ties u) := by
          apply choicesMem _ (Nat.lt_of_le_of_lt Nat.and_le_right lim)
          rw [Nat.testBit_and,hd,ok.1]; rfl
        apply fold mem (fun _ => noAdvice ..)
        intro k
        have perm : (u ++ (t,b)::xs).Perm (((t,b)::u) ++ xs) := List.perm_middle
        exact ih k ok.2.2
          (fun j hj => (perm.filter _).length_eq.symm.trans (bal j hj))
          ((next_iff ..).mpr ⟨tail,ok.2.1⟩)
      · obtain ⟨vs,e,g⟩ := safe (Nat.mod_lt c (by decide : 0 < 256))
          (.cons a tail) (small ok) bal
        rw [e]
        exact ih _ ok bal g

theorem blocked_of_check {ts : List Tag} {c : ℕ} (len : ts.length = 13)
    (pass : check ts c = true) : blocked ts = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  obtain ⟨xs,h,ok⟩ := extract (ds:=ts.map fun t => (t,possible t (budget ts)))
    (u:=[]) (r:=budget ts) (n:=13) (by simpa using len) bad
  have size : xs.length = 13 := by simpa [len] using h.length_eq
  have bal : rows ([] ++ xs) := by
    apply finish ok
    · intro k _
      simp [size]
    · intro x hx
      have := small ok x hx
      rw [size]
      exact (show room [] 13 = 2^256-1 by decide +kernel) ▸
        (show (2^256-1 : ℕ).testBit x.2 = true by
          rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact this)
  exact bne_iff_ne.mp pass (sound 20 c ok bal h)

/-- An omitted path would change the left side of the resulting equality.
The final join checks the concatenation against the original plan list. -/
def verify : List (List Tag) → List ℕ → Bool
  | [], [] => true
  | p::ps, c::cs => p.length == 13 && check p c && verify ps cs
  | _, _ => false

theorem verified {ps : List (List Tag)} {cs : List ℕ} (ok : verify ps cs = true) :
    ps.all blocked = true := by
  induction ps generalizing cs with
  | nil => rfl
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
      rw [List.all_cons,blocked_of_check ok.1.1 ok.1.2,ih ok.2]; rfl

end C1584.Scan.Cut
