module
public import LeapsInBounds.Proofs.C1584.Domain

/-! Correctness of the filters used at one node of the column search. -/
@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def sizeOK (i : Item) : Prop :=
  i.2 < 256 ∧ wt i.1.1 < 16 ∧
  (if i.1.2 then wt i.1.1 + wt i.2 = 7 else 8 ≤ wt i.1.1 + wt i.2)

def couple (i j : Item) : Prop :=
  i.1.2 = true → j.1.2 = true →
    wt (i.1.1 &&& j.1.1) + wt (i.2 &&& j.2) = 3

def triple (j i k : Item) : Prop :=
  j.1.1 &&& (i.1.1 &&& k.1.1) = 0 → j.2 &&& i.2 &&& k.2 ≠ 0

def supply (xs : List Item) := (xs.map (fun i => extra i.1 i.2)).sum

def rows (xs : List Item) := ∀ n ∈ List.range 8,
  (xs.filter fun i => i.2.testBit n).length = 7

def ordered : List Item → List Item → Prop
  | _, [] => True
  | u, i::is => ascending u i.2 ∧ ordered (i::u) is

theorem available {x : Item} (good : sizeOK x) {r : ℕ}
    (enough : extra x.1 x.2 ≤ r) (small : r < 16) :
    (possible x.1 r).testBit x.2 = true := by
  obtain ⟨b,w,h⟩ := good
  unfold possible
  unfold extra at enough
  split
  · rename_i e
    rw [ite_eq_left e] at h
    rw [memo_eq _ _ _ w,bitsBit]
    exact ⟨b,beq_iff_eq.mpr h⟩
  · rename_i e
    rw [ite_eq_right e] at h enough
    rw [memo_eq _ _ _ w,memo_eq _ _ _ small,bitsBit]
    exact ⟨b,Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,decide_eq_true (by omega)⟩⟩

theorem flexible {x : Item} {xs : List Item} (hx : x ∈ xs) :
    extra x.1 x.2 ≤ supply xs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem fits {xs u : List Item} (counts : rows (u ++ xs)) {x : Item}
    (hx : x ∈ xs) (small : x.2 < 256) :
    (room u xs.length).testBit x.2 = true := by
  unfold room
  generalize h : List.range 8 = L
  have lim : ∀ n ∈ L, n < 8 := by subst L; simp
  have sz : ∀ n ∈ L, ((u ++ xs).filter fun i => i.2.testBit n).length = 7 := h ▸ counts
  clear h
  induction L with
  | nil => exact by simp only [List.foldr_nil,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,small]
  | cons n ns ih =>
    have b := lim n (by simp)
    have e := sz n (by simp)
    rw [List.filter_append,List.length_append] at e
    have rest := ih (fun i h => lim i (List.mem_cons_of_mem _ h))
      (fun i h => sz i (List.mem_cons_of_mem _ h))
    simp only [List.foldr_cons]
    split
    · rename_i full
      have eq := eq_of_beq full
      have no : x.2.testBit n ≠ true := by
        intro yes
        have pos := List.length_filter_pos_iff.mpr
          (show ∃ a ∈ xs, a.2.testBit n = true from ⟨x,hx,yes⟩)
        omega
      rw [Nat.testBit_and,rest,rowBits,memo_eq _ _ _ b]
      simp [bitsBit,small,no]
    · split
      · rename_i last
        have eq := eq_of_beq last
        have all : (xs.filter fun i => i.2.testBit n).length = xs.length := by omega
        have yes := List.length_filter_eq_length_iff.mp all x hx
        rw [Nat.testBit_and,rest,rowBits,memo_eq _ _ _ b]
        simp [bitsBit,small,yes]
      · exact rest

theorem tiesAllowed {u : List Item} {b : ℕ} (small : b < 256)
    (ord : ascending u b) : (ties u).testBit b = true := by
  unfold ties
  unfold ascending at ord
  generalize h : List.range 7 = L at *
  have lim : ∀ n ∈ L, n < 8 := by subst L; simp; omega
  clear h
  induction L with
  | nil => simp only [List.foldr_nil,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,small]
  | cons n ns ih =>
    have rest := ih (fun i h => ord i (List.mem_cons_of_mem _ h))
      (fun i h => lim i (List.mem_cons_of_mem _ h))
    rw [List.foldr_cons]
    split
    · rename_i yes
      have a := ord n (by simp) (List.all_eq_true.mp yes)
      rw [Nat.testBit_and,rest,memo_eq _ _ _ (show n < 2^3 from lim n (by simp))]
      simp only [Bool.true_and,bitsBit]
      exact ⟨small,by cases e : b.testBit (n+1) <;> simp_all⟩
    · exact rest

theorem preserve {xs u : List Item} {i x : Item}
    (counts : rows (i :: (u ++ xs))) (hx : x ∈ xs) (good : sizeOK x)
    (pair : couple i x) (tri : ∀ j ∈ u, triple j i x) (bi : i.2 < 256)
    (small : supply xs < 16) (d : ℕ) (mem : d.testBit x.2 = true) :
    (restrict u i (supply xs) (room (i::u) xs.length) (x.1,d)).2.testBit x.2 = true := by
  have ok := fits (u := i::u) counts hx good.1
  have init : (room (i::u) xs.length &&& d &&& possible x.1 (supply xs)).testBit x.2 = true := by
    simp only [Nat.testBit_and,ok,mem,available good (flexible hx) small,Bool.and_self]
  have step (m : ℕ) (h : m.testBit x.2 = true) (L : List Item)
      (cover : ∀ j ∈ L, triple j i x) :
      (L.foldr (fun j y => if j.1.1 &&& (i.1.1 &&& x.1.1) == 0 then
        y &&& hits (j.2 &&& i.2) else y) m).testBit x.2 = true := by
    induction L with
    | nil => exact h
    | cons j js ih =>
      have rest := ih fun k hk => cover k (List.mem_cons_of_mem _ hk)
      rw [List.foldr_cons]
      split
      · rename_i eq
        have ne := cover j (by simp) (eq_of_beq eq)
        have bd : j.2 &&& i.2 < 2^8 := Nat.lt_of_le_of_lt Nat.and_le_right bi
        rw [Nat.testBit_and,rest,hits,memo_eq _ _ _ bd,Bool.true_and,bitsBit]
        exact ⟨good.1,bne_iff_ne.mpr ne⟩
      · exact rest
  unfold restrict
  dsimp only
  apply step _ _ u tri
  split
  · rename_i eq
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp eq
    have val := pair a b
    rw [Nat.testBit_and,init,equalCost,memo_eq _ _ _ bi,
      memo_eq _ _ _ (show wt (i.1.1 &&& x.1.1) < 2^4 by omega),Bool.true_and,bitsBit]
    exact ⟨good.1,beq_iff_eq.mpr val⟩
  · exact init

end C1584.Scan
