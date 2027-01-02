import LeapsInBounds.Proofs.ZAdvance
import LeapsInBounds.Proofs.ZGrades
import LeapsInBounds.Proofs.ZCutFinal

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

/-- The two small rectangular problems are checked by one argument. -/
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
  space : P.card = 13
  matchP : Matches P φ
  enum : Tracks p C φ L
  named : ∀ i ∈ D, p i ⊆ board φ u.full
  subset : C ⊆ D
  sorted : ∀ i ∈ D, i ∉ C → nextMin L ≤ (p i).card

def Reject (u : Rules) (L : List ℕ) : Prop :=
  ∀ {p : I → F} {D C P : F} {φ : ℕ → I}, State u p D C P φ L → False

variable {u : Rules}

theorem Game.capacity (g : Game u p D) (h : Matches P φ) (w : P.card=13)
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
    ∃ z : ℕ, z < 8192 ∧ p x = board φ z ∧ weight z = (p x).card ∧ z &&& u.full = z := by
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

end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
