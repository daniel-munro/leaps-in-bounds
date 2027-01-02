import LeapsInBounds.Proofs.ZJBase

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

def marks (n z : ℕ) := (range n).filter fun i => z.testBit i
def cells (z : ℕ) := marks 12 z

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => pop n z + if z.testBit n then 1 else 0

def weight (z : ℕ) := pop 12 z

@[simp] theorem mark_iff {n z i : ℕ} : i ∈ marks n z ↔ i < n ∧ z.testBit i = true := by
  simp [marks]

theorem pop_eq (n z : ℕ) : pop n z = (marks n z).card := by
  rw [marks,card_filter]
  induction n with
  | zero => simp [pop]
  | succ n ih => rw [sum_range_succ,pop,ih]

theorem cells_all (z : ℕ) : cells z ⊆ range 12 := filter_subset _ _

theorem all_points : cells 4095 = range 12 := by
  change marks 12 (2^12-1) = _
  ext i
  rw [mark_iff,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range,and_self]

theorem have_points {S : Finset ℕ} (h : S ⊆ range 12) :
    ∃ z : ℕ, z < 4096 ∧ cells z = S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by decide,by ext i; simp [cells]⟩
  | @insert a s _ ih =>
    obtain ⟨z,lt,eq⟩ := ih (Subset.trans (subset_insert _ _) h)
    have ha := mem_range.mp (h (mem_insert_self a s))
    have bit : 2^a < 2^12 := Nat.pow_lt_pow_right (by decide) ha
    refine ⟨2^a ||| z,Nat.or_lt_two_pow bit lt,?_⟩
    rw [← eq]
    ext i
    simp only [cells,mark_iff,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,mem_insert]
    constructor
    · rintro ⟨hi,hz|hz⟩
      · exact Or.inl hz.symm
      · exact Or.inr ⟨hi,hz⟩
    · rintro (rfl|⟨l,t⟩)
      · exact ⟨ha,Or.inl rfl⟩
      · exact ⟨l,Or.inr t⟩

theorem combine (m n : ℕ) : cells (m ||| n) = cells m ∪ cells n := by
  ext i
  simp only [cells,mark_iff,mem_union,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem overlap (m n : ℕ) : cells (m &&& n) = cells m ∩ cells n := by
  ext i
  simp only [cells,mark_iff,mem_inter,Nat.testBit_and,Bool.and_eq_true]
  tauto

theorem smaller {z u : ℕ} (h : z < 4096) :
    cells z ⊆ cells u ↔ z &&& u = z := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases lt : i < 12
    · cases e : z.testBit i with
      | false => rfl
      | true => exact congrArg (fun v => true && v) (mark_iff.mp (sub (mark_iff.mpr ⟨lt,e⟩))).2
    · have l : z < 2^i := lt_of_lt_of_le h (Nat.pow_le_pow_right (n:=2) (i:=12) (by decide) (le_of_not_gt lt))
      rw [Nat.testBit_lt_two_pow l]
      rfl
  · intro eq
    exact inter_eq_left.mp (by rw [← overlap,eq])

def board (φ : ℕ → I) (m : ℕ) : F := (cells m).image φ
def Matches (P : F) (φ : ℕ → I) := (range 12).image φ = P

variable {φ : ℕ → I}

theorem name_board (w : P.card = 12) : ∃ φ, Matches P φ := by
  let e := P.equivFinOfCardEq w
  let φ (k : ℕ) : I := if h : k < 12 then (e.symm ⟨k,h⟩).val else 0
  refine ⟨φ,?_⟩
  unfold Matches
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [φ,dite_eq_left (mem_range.mp hk)]
    exact (e.symm _).property
  · intro hx
    let k := e ⟨x,hx⟩
    apply mem_image.mpr
    refine ⟨k.val,mem_range.mpr k.isLt,?_⟩
    simp [φ,k]

theorem Matches.inj (h : Matches P φ) (w : P.card = 12) :
    Set.InjOn φ (↑(range 12)) := by
  apply card_image_iff.mp
  unfold Matches at h
  rw [h,w,card_range]

theorem Matches.sub (h : Matches P φ) (z : ℕ) : board φ z ⊆ P :=
  (image_subset_image (f:=φ) (cells_all z)).trans_eq h

theorem Matches.find (h : Matches P φ) (sub : A ⊆ P) :
    ∃ z : ℕ, z < 4096 ∧ board φ z = A := by
  obtain ⟨z,l,e⟩ := have_points (filter_subset (fun i => φ i ∈ A) (range 12))
  refine ⟨z,l,?_⟩
  unfold Matches at h
  rw [board,e,← filter_image (p:=fun j => j ∈ A),h]
  ext i
  simp only [mem_filter,and_iff_right_of_imp (show i ∈ A → i ∈ P from fun t => sub t)]

theorem board_size (h : Matches P φ) (w : P.card = 12) (z : ℕ) :
    (board φ z).card = weight z := by
  rw [board,card_image_of_injOn ((h.inj w).mono (cells_all z)),weight,pop_eq]
  rfl

theorem board_join (φ : ℕ → I) (z u : ℕ) :
    board φ (z ||| u) = board φ z ∪ board φ u := by
  rw [board,combine,image_union];rfl

theorem board_meet (h : Matches P φ) (w : P.card = 12) (z u : ℕ) :
    board φ (z &&& u) = board φ z ∩ board φ u := by
  unfold board
  rw [overlap,image_inter_of_injOn]
  exact (h.inj w).mono (Set.union_subset (cells_all z) (cells_all u))

theorem board_sub (h : Matches P φ) (w : P.card = 12) {z : ℕ} (l : z < 4096) (u : ℕ) :
    board φ z ⊆ board φ u ↔ z &&& u = z :=
  (image_subset_image_iff_of_injOn (h.inj w) (cells_all z) (cells_all u)).trans (smaller l)

/-- Slots hold base 65536 digits. -/
def table (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 65536^i
def plane (n : ℕ) (f : ℕ → ℕ) := table (2^n) f

theorem table_head (n : ℕ) (f : ℕ → ℕ) :
    table (n+1) f = f 0 + 65536 * table n (fun j => f (j+1)) := by
  unfold table
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem table_high {f : ℕ → ℕ} {n i : ℕ}
    (h : ∀ j < n, f j < 65536) (hi : i < n) :
    (table n f).testBit (16*i+15) = true ↔ 32768 ≤ f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [table_head]
    have l := h 0 (by omega)
    cases i with
    | zero =>
      have e (b : ℕ) : (f 0 + 65536*b) % 2^16 = f 0 := by omega
      have d (b : ℕ) : (f 0 + 65536*b).testBit 15 = (f 0).testBit 15 := by
        have t := Nat.testBit_mod_two_pow (f 0 + 65536*b) 16 15
        rw [e] at t
        exact t.symm
      change (_:ℕ).testBit 15 = true ↔ _
      rw [d,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      omega
    | succ i =>
      have e (b : ℕ) : (f 0 + 65536*b) / 2^16 = b := by omega
      rw [show 16*(i+1)+15=16*i+15+16 by omega, ←Nat.testBit_div_two_pow,e]
      exact ih (f:=fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)

theorem plane_cut (n : ℕ) (f : ℕ → ℕ) :
    plane (n+1) f = plane n f + (plane n (fun i => f (2^n+i)) <<< (16*2^n)) := by
  unfold plane table
  rw [pow_succ (2:ℕ) n,Nat.mul_two,sum_range_add,Nat.shiftLeft_eq,pow_mul,
    sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  change _ = _ * 65536^(2^n)
  ring

theorem plane_eq (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < 2^n, f i = g i) :
    plane n f = plane n g := by
  unfold plane table
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem plane_plus (n : ℕ) (f g : ℕ → ℕ) :
    plane n f + plane n g = plane n (fun i => f i + g i) := by
  unfold plane table
  simp only [add_mul,sum_add_distrib]

theorem plane_times (n c : ℕ) (f : ℕ → ℕ) :
    c * plane n f = plane n (fun i => c*f i) := by
  unfold plane table
  simp only [mul_sum,mul_assoc]

theorem plane_nil (n : ℕ) : plane n (fun _ => 0) = 0 := by simp [plane,table]

theorem plane_single (f : ℕ → ℕ) : plane 0 f = f 0 := by simp [plane,table]

theorem marks_prev (n z : ℕ) : marks (n+1) z =
    if z.testBit n then insert n (marks n z) else marks n z := by
  unfold marks
  rw [range_add_one,filter_insert]

theorem marks_low {n z : ℕ} (l : z < 2^n) : marks (n+1) z = marks n z := by
  rw [marks_prev,Nat.testBit_lt_two_pow l]
  rfl

theorem marks_high {n z : ℕ} (l : z < 2^n) :
    marks (n+1) (2^n+z) = insert n (marks n z) := by
  have same : marks n (2^n+z) = marks n z := by
    ext i
    rw [mark_iff,mark_iff]
    by_cases lt : i < n
    · rw [Nat.testBit_two_pow_add_gt lt]
    · simp [lt]
  rw [marks_prev,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,same]
  rfl

theorem pop_low {n z : ℕ} (l : z < 2^n) : pop (n+1) z = pop n z := by
  rw [pop_eq,marks_low l,pop_eq]

theorem pop_high {n z : ℕ} (l : z < 2^n) : pop (n+1) (2^n+z) = pop n z + 1 := by
  rw [pop_eq,marks_high l,pop_eq,card_insert_of_notMem (by simp)]

def level : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => level n k + ((if k = 0 then 0 else level n (k-1)) <<< (16*2^n))

def lane (n k i : ℕ) := if pop n i = k then 1 else 0

theorem level_eq (n k : ℕ) : level n k = plane n (lane n k) := by
  induction n generalizing k with
  | zero => rw [plane_single,level]; simp [lane,pop,eq_comm]
  | succ n ih =>
    rw [plane_cut,level,ih]
    congr 1
    · exact plane_eq _ (fun i hi => by rw [lane,lane,pop_low hi])
    · congr 1
      by_cases e : k = 0
      · rw [ite_eq_left e,← plane_nil n]
        apply plane_eq
        intro i hi
        simp [lane,pop_high hi,e]
      rw [ite_eq_right e,ih]
      apply plane_eq
      intro i hi
      rw [lane,lane,pop_high hi]
      split_ifs <;> omega

def fill : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := fill n; v + (v <<< (16*2^n))

theorem fill_eq (n : ℕ) : fill n = plane n (fun _ => 1) := by
  induction n with
  | zero => rw [plane_single];rfl
  | succ n ih => rw [plane_cut,fill,ih]

def zone : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a =>
    let v := zone n a
    v + ((if a.testBit n then v else 0) <<< (16*2^n))

def inward (n a i : ℕ) := if marks n i ⊆ marks n a then 1 else 0

theorem section_low (n a : ℕ) : marks (n+1) a ∩ range n = marks n a := by
  ext i
  simp only [mem_inter,mem_range,mark_iff]
  exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨Nat.lt_succ_of_lt e.1,e.2⟩,e.1⟩⟩

theorem inside_next (n a i : ℕ) : marks n i ⊆ marks (n+1) a ↔ marks n i ⊆ marks n a := by
  rw [← section_low n a]
  exact ⟨fun h => subset_inter h (filter_subset _ _),fun h => h.trans inter_subset_left⟩

theorem zone_eq (n a : ℕ) : zone n a = plane n (inward n a) := by
  induction n with
  | zero => rw [plane_single,zone];simp [inward,marks]
  | succ n ih =>
    rw [zone,ih,plane_cut]
    dsimp only
    congr 1
    · apply plane_eq
      intro i hi
      simp only [inward,marks_low hi,inside_next]
    · congr 1
      split
      next h =>
        apply plane_eq
        intro i hi
        simp [inward,marks_high hi,insert_subset_iff,inside_next,h]
      next h =>
        rw [← plane_nil n]
        apply plane_eq
        intro i hi
        simp [inward,marks_high hi,insert_subset_iff,inside_next,h]

theorem zone_test (a : ℕ) : zone 12 a = plane 12 (fun i => if i &&& a = i then 1 else 0) := by
  rw [zone_eq]
  apply plane_eq
  intro z hz
  change (if cells z ⊆ cells a then 1 else 0) = _
  simp only [smaller hz]

def grades : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a =>
    let v := grades n a
    let extra := if a.testBit n then fill n else 0
    v + ((v + extra) <<< (16*2^n))

theorem pop_cross (a : ℕ) {n z : ℕ} (l : z < 2^n) :
    pop (n+1) ((2^n+z) &&& a) = pop n (z &&& a) + if a.testBit n then 1 else 0 := by
  have f : marks n ((2^n+z) &&& a) = marks n (z &&& a) := by
    ext i
    rw [mark_iff,mark_iff]
    by_cases h : i < n
    · rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_add_gt h]
    · simp [h]
  rw [pop,Nat.testBit_and,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,
    pop_eq,f,pop_eq]
  simp

theorem grades_ok (a n : ℕ) : grades n a = plane n (fun i => pop n (i &&& a)) := by
  induction n with
  | zero => rw [plane_single];rfl
  | succ n ih =>
    rw [grades,ih,plane_cut]
    dsimp only
    have e : (if a.testBit n then fill n else 0) =
        plane n (fun _ => if a.testBit n then 1 else 0) := by
      split
      · exact fill_eq n
      · exact (plane_nil n).symm
    rw [e,plane_plus]
    congr 1
    · apply plane_eq
      intro i hi
      rw [pop,Nat.testBit_and,Nat.testBit_lt_two_pow hi]
      simp
    · congr 1
      apply plane_eq
      exact fun i hi => (pop_cross a hi).symm

theorem weight_at_most (a : ℕ) : weight a ≤ 12 := by
  rw [weight,pop_eq]
  exact (card_le_card (cells_all a)).trans_eq (card_range _)

theorem inter_le (i a : ℕ) : weight (i &&& a) ≤ weight a := by
  simp only [weight,pop_eq]
  change (cells (i &&& a)).card ≤ (cells a).card
  rw [overlap]
  exact card_le_card inter_subset_right

theorem reverse_grades (a : ℕ) : weight a * fill 12 - grades 12 a =
    plane 12 (fun i => weight a - weight (i &&& a)) := by
  rw [fill_eq,grades_ok,plane_times]
  apply Nat.sub_eq_of_eq_add
  rw [plane_plus]
  apply plane_eq
  intro i _
  rw [mul_one]
  exact (Nat.sub_add_cancel (inter_le i a)).symm

def exceeds (v k n : ℕ) : Bool :=
  decide (n ≤ 32768) &&
    let L := 32768 * level 12 k
    (v + (32768-n)*fill 12) &&& L == L

theorem exceeds_ok {v k b i : ℕ} {f : ℕ → ℕ}
    (pass : exceeds v k b = true) (eq : v = plane 12 f)
    (small : ∀ z < 4096, f z < 32768) (hi : i < 4096) (sz : weight i = k) : b ≤ f i := by
  unfold exceeds at pass
  obtain ⟨h,u⟩ := Bool.and_eq_true_iff.mp pass
  have low := of_decide_eq_true h
  have ok := eq_of_beq u
  change (v+(32768-b)*fill 12) &&& (32768*level 12 k) = (32768*level 12 k) at ok
  rw [eq,fill_eq,plane_times,plane_plus,level_eq,plane_times] at ok
  have t := congrArg (fun v : ℕ => v.testBit (16*i+15)) ok
  have bar : (plane 12 (fun j => 32768 * lane 12 k j)).testBit (16*i+15) = true := by
    apply (table_high _ hi).mpr
    · unfold weight at sz
      simp [lane,sz]
    · intros
      unfold lane
      split <;> decide
  rw [Nat.testBit_and,bar,Bool.and_true] at t
  have cap : ∀ j < 4096, f j + (32768-b)*1 < 65536 := by
    intro j hj
    have := small j hj
    omega
  have e := (table_high cap hi).mp t
  omega

end Span
end LeapsInBounds.Proofs.EdgeNeighborhood
