module
public import LeapsInBounds.Proofs.TripleSix.Branch
public import LeapsInBounds.Proofs.CoveringDesignMoments

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def fan (B : Family) (x : Point) := B.filter (x ∈ ·)

def degree (B : Family) (x : Point) := (fan B x).card

structure Rows (B : Family) (x : Point) (R : Fin 9 → Block) : Prop where
  good : ∀ i, R i ∈ fan B x
  inj : Function.Injective R
  all : ∀ b ∈ fan B x, ∃ i, R i = b

theorem rows_exist {B : Family} {x : Point} (h : degree B x = 9) :
    ∃ R, Rows B x R := by
  let e : Fin 9 ≃ ↥(fan B x) := (equivFinOfCardEq h).symm
  refine ⟨fun i => (e i).val, fun i => (e i).property, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro b hb
    exact ⟨e.symm ⟨b,hb⟩,by simp⟩

def Columns (x : Point) (Y : List Point) :=
    Y.Perm (univ.erase x).toList

theorem Columns.nodup {x Y} (h : Columns x Y) : Y.Nodup :=
  (List.Perm.nodup_iff (show Y.Perm (univ.erase x).toList from h)).mpr (nodup_toList _)

theorem Columns.len {x Y} (h : Columns x Y) : Y.length = 12 := by
  unfold Columns at h
  rw [h.length_eq,length_toList,card_erase_of_mem (mem_univ _)]
  simp

theorem Columns.mem {x Y} (h : Columns x Y) (v : Point) : v ∈ Y ↔ v ≠ x := by
  unfold Columns at h
  rw [h.mem_iff]
  simp

def slot (i : ℕ) : Fin 9 := ⟨i % 9,Nat.mod_lt _ (by decide)⟩

theorem slot_val {i : ℕ} (hi : i < 9) : (slot i).val = i := Nat.mod_eq_of_lt hi

theorem slot_fin (i : Fin 9) : slot i.val = i := Fin.ext (slot_val i.isLt)

def col (R : Fin 9 → Block) (y : Point) :=
  recordBits (fun j => decide (y ∈ R (slot j))) 9

theorem col_bit (R : Fin 9 → Block) (y : Point) {j : ℕ} (hj : j < 9) :
    (col R y).testBit j = true ↔ y ∈ R (slot j) := by
  rw [col,recordBits_eq]
  simp [hj]

theorem record_small (p : ℕ → Bool) (n : ℕ) : recordBits p n < 2^n := by
  by_cases e : recordBits p n = 0
  · rw [e];exact Nat.two_pow_pos n
  exact (Nat.log2_lt e).mp ((recordBits_eq _ _ _).mp (Nat.testBit_log2 e)).1

theorem col_small (R : Fin 9 → Block) (y : Point) : col R y < 512 :=
  record_small (fun j => decide (y ∈ R (slot j))) 9

theorem any_three {B : Family} (h : IsCovering 13 6 3 B)
    (x y z : Point) : ∃ b ∈ fan B x, y ∈ b ∧ z ∈ b := by
  have l : ({x,y,z} : Block).card ≤ 3 := by
    have h1 := card_insert_le x ({y,z} : Block)
    have h2 := card_insert_le y ({z} : Block)
    simp only [card_singleton] at h2
    omega
  obtain ⟨T,hT,ht⟩ := exists_superset_card_eq l (by simp)
  obtain ⟨b,hb,s⟩ := h.2 T ht
  exact ⟨b,mem_filter.mpr ⟨hb,s (hT (by simp))⟩,s (hT (by simp)),s (hT (by simp))⟩

theorem usedAt_col {B : Family} (h : IsCovering 13 6 3 B) {x R Y}
    (hr : Rows B x R) (hy : Columns x Y) (j : ℕ) (hj : j < 9) :
    usedAt j (Y.map (col R)) = 5 := by
  have hf : Y.toFinset = univ.erase x := by ext y; simp [hy.mem]
  unfold usedAt
  rw [List.map_map,← List.sum_toFinset _ hy.nodup,hf]
  simp only [Function.comp_apply,col_bit _ _ hj]
  rw [← card_filter]
  have g : ((univ.erase x).filter (· ∈ R (slot j))) = (R (slot j)).erase x := by
    ext v
    simp
  obtain ⟨ha,hb⟩ := mem_filter.mp (hr.good (slot j))
  rw [g,card_erase_of_mem hb,h.1 _ ha]

theorem cols_touch {B : Family} (h : IsCovering 13 6 3 B) {x R}
    (hr : Rows B x R) (y z : Point) : 1 ≤ wt (col R y &&& col R z) := by
  obtain ⟨b,hb,u,v⟩ := any_three h x y z
  obtain ⟨i,rfl⟩ := hr.all _ hb
  have hi : (col R y &&& col R z).testBit i.val = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,col_bit _ _ i.isLt,col_bit _ _ i.isLt,slot_fin]
    exact ⟨u,v⟩
  rw [wt_sum (Nat.lt_of_le_of_lt Nat.and_le_left (col_small R y))]
  exact (show 1 ≤ if (col R y &&& col R z).testBit i.val then 1 else 0 by simp [hi]).trans
    (single_le_sum (f:=fun j => if (col R y &&& col R z).testBit j then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt))

theorem col_lb {B : Family} (h : IsCovering 13 6 3 B) {x R Y}
    (hr : Rows B x R) (hy : Columns x Y) (y : Point) : 3 ≤ wt (col R y) := by
  let c := col R y
  have hs : c < 512 := col_small _ _
  have hits : ∀ t ∈ Y.map (col R), 1 ≤ wt (c &&& t) := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact cols_touch h hr y z
  have a := bill_add hits
  rw [List.length_map,hy.len,bond_sum _ _ hs] at a
  have e : (∑ j ∈ range 9, if c.testBit j then usedAt j (Y.map (col R)) else 0) =
      5*wt c := by
    rw [wt_sum hs,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [usedAt_col h hr hy _ (mem_range.mp hj)]
    split <;> simp
  change 3 ≤ wt c
  omega

def price : List ℕ → ℕ
  | [] => 0
  | x::T => key x * 8192^T.length + price T

theorem price_lt {X : List ℕ} (hs : ∀ x ∈ X, x < 512) :
    price X < 8192^X.length := by
  induction X with
  | nil => decide
  | cons x T ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hs
    have le := wt_le hx
    have a : key x + 1 ≤ 8192 := by unfold key; omega
    have b := Nat.mul_le_mul_right (8192^T.length) a
    rw [Nat.succ_mul] at b
    rw [price,List.length_cons,pow_succ']
    specialize ih ht
    omega

theorem cheaper (P : List ℕ) {x y : ℕ} {T V : List ℕ}
    (len : T.length = V.length) (low : key y < key x) (hs : ∀ z ∈ V, z < 512) :
    price (P ++ y::V) < price (P ++ x::T) := by
  induction P with
  | nil =>
    rw [List.nil_append,List.nil_append,price,price,len]
    have a := Nat.mul_le_mul_right (8192^V.length) low
    have b := price_lt hs
    rw [Nat.succ_mul] at a
    omega
  | cons a P ih =>
    simp only [List.cons_append,price,List.length_append,List.length_cons,len]
    exact Nat.add_lt_add_left ih _

structure Optimal (B : Family) (x : Point) (R : Fin 9 → Block) (Y : List Point) : Prop where
  rows : Rows B x R
  cols : Columns x Y
  best : ∀ R' Y', Rows B x R' → Columns x Y' →
    price (Y.map (col R)) ≤ price (Y'.map (col R'))

theorem optimal {B : Family} {x : Point} (h : degree B x = 9) : ∃ R Y, Optimal B x R Y := by
  classical
  let ok := fun n => ∃ R Y, Rows B x R ∧ Columns x Y ∧ price (Y.map (col R)) = n
  have witness : ∃ n, ok n := by
    obtain ⟨R,hR⟩ := rows_exist h
    exact ⟨_,R,_,hR,List.Perm.refl _,rfl⟩
  obtain ⟨R,Y,hr,hy,q⟩ := Nat.find_spec witness
  exact ⟨R,Y,hr,hy,fun A Z ha hz => q.symm ▸ Nat.find_min' witness ⟨A,Z,ha,hz,rfl⟩⟩
