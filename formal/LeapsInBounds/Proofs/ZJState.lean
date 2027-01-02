import LeapsInBounds.Proofs.ZJMove

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

/-- A problem instance for a rectangle with five columns. -/
structure Rules where
  width : ℕ
  rows : ℕ
  total : ℕ
  limit : ℕ

def Rules.full (u : Rules) : ℕ := 2^u.width-1

def Rules.cap (u : Rules) (a : ℕ) : ℕ :=
  if weight a ≤ u.width-8 then u.limit-1 else u.limit

def nextMin (L : List ℕ) : ℕ := (L.map weight).foldr max 0
def spent (L : List ℕ) : ℕ := (L.map weight).sum
def nextMax (u : Rules) (L : List ℕ) := (u.total - spent L) / (u.rows - L.length)

structure Game (u : Rules) (p : I → F) (D : F) : Prop where
  len : D.card = u.rows
  bound : (∑ x ∈ D, (p x).card) ≤ u.total
  tight : ∀ A : F, A.card ≤ u.width-5 → (inside p D A).card ≤ u.limit
  short : ∀ A : F, A.card ≤ u.width-8 → (inside p D A).card ≤ u.limit-1

structure State (u : Rules) (p : I → F) (D C P : F) (φ : ℕ → I) (L : List ℕ) : Prop where
  game : Game u p D
  space : P.card = 12
  matchP : Matches P φ
  enum : Tracks p C φ L
  named : ∀ i ∈ D, p i ⊆ board φ u.full
  subset : C ⊆ D
  sorted : ∀ i ∈ D, i ∉ C → nextMin L ≤ (p i).card

def Reject (u : Rules) (L : List ℕ) : Prop :=
  ∀ {p : I → F} {D C P : F} {φ : ℕ → I}, State u p D C P φ L → False

variable {u : Rules}

theorem Game.capacity (g : Game u p D) (h : Matches P φ) (w : P.card=12)
    (a : ℕ) (k : weight a ≤ u.width-5) : (inside p D (board φ a)).card ≤ u.cap a := by
  have e := board_size h w a
  unfold Rules.cap
  split
  · exact g.short _ (by omega)
  · exact g.tight _ (by omega)

theorem State.amount (r : State u p D C P φ L) : ∑ x ∈ C, (p x).card = spent L := by
  rw [r.enum (fun x => x.card),spent]
  simp only [board_size r.matchP r.space]

theorem State.leaves (r : State u p D C P φ L) :
    (D \ C).card = u.rows-L.length ∧
    (∑ x ∈ D \ C, (p x).card) + spent L ≤ u.total := by
  rw [card_sdiff_of_subset r.subset,r.enum.length,r.game.len,←r.amount,sum_sdiff r.subset]
  exact ⟨rfl,r.game.bound⟩

theorem State.minimal (r : State u p D C P φ L) (rem : L.length < u.rows) :
    ∃ x ∈ D, x ∉ C ∧ (p x).card ≤ nextMax u L ∧
      ∀ y ∈ D, y ∉ C → (p x).card ≤ (p y).card := by
  obtain ⟨c,b⟩ := r.leaves
  obtain ⟨x,hx,t⟩ := exists_min_image (D \ C) (fun x => (p x).card)
    (card_pos.mp (by omega))
  have f := sum_le_sum t
  rw [sum_const,smul_eq_mul,c,mul_comm] at f
  obtain ⟨d,l⟩ := mem_sdiff.mp hx
  refine ⟨x,d,l,?_,fun y hy n => t y (mem_sdiff.mpr ⟨hy,n⟩)⟩
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  omega

theorem State.code (r : State u p D C P φ L) (hx : x ∈ D) :
    ∃ z : ℕ, z < 4096 ∧ p x = board φ z ∧ weight z = (p x).card ∧ z &&& u.full = z := by
  obtain ⟨z,hz,e⟩ := r.matchP.find ((r.named x hx).trans (r.matchP.sub _))
  exact ⟨z,hz,e.symm, (board_size r.matchP r.space z).symm.trans (congrArg Finset.card e),
    (board_sub r.matchP r.space hz _).mp (by rw [e];exact r.named _ hx)⟩

theorem nextMin_le {a : ℕ} (L : List ℕ) (h : ∀ t ∈ L, weight t ≤ a) :
    nextMin L ≤ a := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    change max (weight t) (nextMin L) ≤ a
    exact max_le (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem le_nextMin {a : ℕ} (h : a ∈ L) : weight a ≤ nextMin L := by
  induction L with
  | nil => contradiction
  | cons t L ih =>
    change _ ≤ max (weight t) (nextMin L)
    rcases List.mem_cons.mp h with rfl|hh
    · exact le_max_left _ _
    · exact le_trans (ih hh) (le_max_right _ _)

theorem State.extend (r : State u p D C P φ L)
    (hx : x ∈ D) (out : x ∉ C) (small : ∀ y ∈ D, y ∉ C → (p x).card ≤ (p y).card)
    {z : ℕ} (e : p x = board φ z) :
    State u p D (insert x C) P φ (z::L) := by
  refine ⟨r.game,r.space,r.matchP,r.enum.add out e,r.named,insert_subset hx r.subset,?_⟩
  intro y hy ny
  change max (weight z) (nextMin L) ≤ (p y).card
  have f : y ∉ C := fun t => ny (mem_insert_of_mem t)
  have k := small _ hy f
  rw [e,board_size r.matchP r.space] at k
  exact max_le k (r.sorted _ hy f)

variable {u : Rules}

def lips : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,a => (a%4096)::lips n (a >>> 12)

structure Deck where
  depth : ℕ
  count : ℕ
  data : ℕ

def Deck.row (B : Deck) (i : ℕ) : List ℕ :=
  lips B.depth (B.data >>> (12*B.depth*i))

def Safe (u : Rules) (B : Deck) := ∀ i < B.count, Reject u (B.row i)

def turnCode (x : ℕ) := (x >>> 11) % 2^53 + 12*2^53

def route (u : Rules) (L : List ℕ) (B : Deck) (x : ℕ) : ℕ :=
  let c := turnCode x
  if x%65536 < B.count ∧ move c 4095 = 4095 ∧ move c u.full = u.full then
    match extra L ((B.row (x%65536)).map (move c)) with
    | some z => 2^(16*z+15)
    | none => 0
  else 0

theorem State.change {c : ℕ} (r : State u p D C P φ L)
    (h : move c 4095 = 4095) (t : move c u.full = u.full)
    (eq : (J.map (move c)).Perm L) : State u p D C P (φ ∘ digit c) J := by
  have naming := r.matchP.relabel h
  refine ⟨r.game,r.space,naming,?_,?_,r.subset,?_⟩
  · intro cost
    have s := (eq.map (fun a => cost (board φ a))).sum_eq
    rw [r.enum,← s,List.map_map]
    simp only [Function.comp_def,rename]
  · intro i hi
    rw [← rename,t]
    exact r.named i hi
  · intro i hi out
    apply nextMin_le
    intro a ha
    have mem := eq.mem_iff.mp (List.mem_map_of_mem (f:=move c) ha)
    have e := (le_nextMin mem).trans (r.sorted i hi out)
    rw [← board_size r.matchP r.space,rename,board_size naming r.space] at e
    exact e

theorem route_ok {B : Deck} {z x : ℕ} (t : Safe u B) (r : State u p D C P φ (z::L))
    (e : (route u L B x).testBit (16*z+15) = true) : False := by
  unfold route at e
  dsimp only at e
  split at e
  next h =>
    obtain ⟨i,m,g⟩ := h
    cases k : extra L ((B.row (x%65536)).map (move (turnCode x))) with
    | none => simp [k] at e
    | some a =>
      simp only [k,Nat.testBit_two_pow,decide_eq_true_eq] at e
      have : a=z := by omega
      subst a
      exact t _ i (r.change m g (extra_ok k))
  next => simp at e

def exclude (u : Rules) (L : List ℕ) (a : ℕ) : ℕ :=
  if weight a ≤ u.width-5 ∧ u.cap a ≤ covered L a then
    32768 * zone 12 a else 0

theorem exclude_ok {z a : ℕ} (r : State u p D C P φ L) (sz : narrow L = true)
    (hx : x ∈ D) (out : x ∉ C) (hz : z < 4096) (e : p x = board φ z)
    (bad : (exclude u L a).testBit (16*z+15) = true) : False := by
  unfold exclude at bad
  split at bad
  next h =>
    have f := zone_bit hz a bad
    have b := inc_new r.subset hx out (p:=p) (A:=board φ a)
      (by rw [e];exact (board_sub r.matchP r.space hz a).mpr f)
    rw [r.enum.in_count r.matchP r.space sz] at b
    exact (Nat.not_lt_of_ge h.2) (b.trans (r.game.capacity r.matchP r.space _ h.1))
  next => simp at bad

def band (l : ℕ) : ℕ → ℕ
  | 0 => if l=0 then 32768*level 12 0 else 0
  | i+1 => if l ≤ i+1 then (32768*level 12 (i+1)) ||| band l i else 0

theorem in_band {z l m : ℕ} (h : z < 4096) (left : l ≤ weight z) (right : weight z ≤ m) :
    (band l m).testBit (16*z+15)=true := by
  induction m with
  | zero =>
    rw [band,ite_eq_left (by omega)]
    exact level_bit h (by omega)
  | succ m ih =>
    rw [band,ite_eq_left (by omega),Nat.testBit_or,Bool.or_eq_true]
    by_cases w : weight z = m+1
    · exact Or.inl (level_bit h w)
    · exact Or.inr (ih (by omega))

def need (u : Rules) (L : List ℕ) (m : ℕ) :=
  (32768*zone 12 u.full) &&& band (nextMin L) m

theorem needed {z m : ℕ} (h : z < 4096) (e : z &&& u.full=z)
    (left : nextMin L ≤ weight z) (right : weight z ≤ m) :
    (need u L m).testBit (16*z+15) = true := by
  rw [need,Nat.testBit_and,in_band h left right,Bool.and_true,zone_test,plane_times]
  apply (table_high _ h).mpr
  · rw [ite_eq_left e]
  · intros;split <;> decide

def step (u : Rules) (L : List ℕ) (B : Deck) (X Y : List ℕ) : Bool :=
  let W := need u L (nextMax u L)
  let a := collectBits (exclude u L) X
  let b := collectBits (route u L B) Y
  narrow L && decide (L.length < u.rows) && ((a ||| b) &&& W == W)

theorem resolve {B : Deck} (t : Safe u B) {X Y : List ℕ}
    (ok : step u L B X Y = true) : Reject u L := by
  intro p D C P φ r
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨f,g⟩,b⟩ := ok
  obtain ⟨x,hx,out,small,least⟩ := r.minimal g
  obtain ⟨z,hz,e,w,tz⟩ := r.code hx
  have m := needed hz tz (w.symm ▸ r.sorted _ hx out : nextMin L ≤ weight z)
    (show weight z ≤ nextMax u L by omega)
  have h := congrArg (fun a : ℕ => a.testBit (16*z+15)) (eq_of_beq b)
  simp only [Nat.testBit_and,m,Bool.and_true,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with a|d
  · obtain ⟨v,vh⟩ := one_bit a
    exact exclude_ok r f hx out hz e (a:=v) vh
  · obtain ⟨v,vh⟩ := one_bit d
    exact route_ok t (r.extend hx out least e) (x:=v) vh

end Span
end LeapsInBounds.Proofs.EdgeNeighborhood
