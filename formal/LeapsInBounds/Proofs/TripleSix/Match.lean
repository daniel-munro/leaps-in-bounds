module
public import LeapsInBounds.Proofs.TripleSix.Marks


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- Entry i,j stores a number of blocks of the pair of marked points
that also contain the two indicated ordinary points. -/
def common (k i j : ℕ) := (matrix k >>> (3*(11*i+j))) &&& 7

def color (k i : ℕ) := (colors k >>> (22*i)) &&& 4194303

def tagOf (i y : ℕ) := tag (12*i+y)

def flavor (a : ℕ) := a &&& 127

def basis (a : ℕ) := (a >>> 7) &&& 127

def points (a : ℕ) := a >>> 14

def blocks (a : ℕ) := a >>> 110

def privateAt (D a r t : ℕ) := D.testBit (12 * at4 (blocks a) r + t)

def basisWord (a : ℕ) := pattern (flavor a) (basis a)

def cellOK (D a : ℕ) :=
  allTo (fun i => allTo (fun j =>
    common (flavor a) i j ==
      tripleDeg D (at4 (points a) 11) (at4 (points a) i) (at4 (points a) j)) 11) 11

def tagOK (D y a : ℕ) : Bool :=
  decide (flavor a < 66) && decide (basis a < sizeBases (flavor a)) &&
  bijCheck 12 (points a) && bijCheck 9 (blocks a) &&
  (at4 (points a) 11 == y) &&
  (width (flavor a) + wt (plate D y) == 9) &&
  allTo (fun r => privateAt D a r y == decide (width (flavor a) ≤ r)) 9 &&
  allTo (fun r => allTo (fun j => privateAt D a r (at4 (points a) j) ==
      (basisWord a).testBit (11*r+j)) 11) (width (flavor a)) &&
  cellOK D a

def active (i y : ℕ) := decide (4 ≤ wt (plate (diagram i) y))

def checkMarks (i : ℕ) :=
  allTo (fun y => !active i y || tagOK (diagram i) y (tagOf i y)) 12

def Marked (i : ℕ) : Prop := checkMarks i = true

def AllMarked : Prop := ∀ i < 107, Marked i

structure Valid (D y a : ℕ) : Prop where
  k : flavor a < 66
  b : basis a < sizeBases (flavor a)
  perm : bijCheck 12 (points a) = true
  rows : bijCheck 9 (blocks a) = true
  last : at4 (points a) 11 = y
  total : width (flavor a) + wt (plate D y) = 9
  which : ∀ r < 9, privateAt D a r y = decide (width (flavor a) ≤ r)
  cell : ∀ r < width (flavor a), ∀ j < 11, privateAt D a r (at4 (points a) j) =
      (basisWord a).testBit (11*r+j)
  pair : ∀ i < 11, ∀ j < 11, common (flavor a) i j =
      tripleDeg D y (at4 (points a) i) (at4 (points a) j)

theorem checked_mark {i y : ℕ} (h : Marked i) (hy : y < 12)
    (act : 4 ≤ wt (plate (diagram i) y)) : Valid (diagram i) y (tagOf i y) := by
  have e := allTo_ok h hy
  simp only [active,decide_eq_true act, Bool.not_true, Bool.false_or,tagOK,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k,b⟩,p⟩,q⟩,j⟩,c⟩,w⟩,v⟩,s⟩ := e
  refine ⟨k,b,p,q,j,c,fun _ hr => beq_iff_eq.mp (allTo_ok w hr),
      fun _ hr _ ht => beq_iff_eq.mp (allTo_ok (allTo_ok v hr) ht), ?_⟩
  intro m hm n hn
  have e := beq_iff_eq.mp (allTo_ok (allTo_ok s hm) hn)
  rw [j] at e
  exact e

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) :
    sumTo f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih,sum_range_succ]

def scoreAt (k i j : ℕ) := (common k i j + 7 * common k j j + 2)^3

def tableOK (k : ℕ) :=
  (decide (4 ≤ width k ∧ width k ≤ 5) &&
    allTo (fun i => color k i == sumTo (scoreAt k i) 11) 11) &&
  (fingerprint k == sumTo (fun i => (color k i)^2) 11)

set_option maxHeartbeats 0 in
theorem table_ok : ∀ k : Fin 66, tableOK k.val = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fingerprintUnique : ∀ k l : Fin 66, fingerprint k.val = fingerprint l.val → k = l := by
  decide +kernel

theorem tableFacts {k : ℕ} (hk : k < 66) :
    (4 ≤ width k ∧ width k ≤ 5) ∧
    (∀ i : Fin 11, color k i.val = ∑ j : Fin 11, scoreAt k i.val j.val) ∧
    fingerprint k = ∑ i : Fin 11, (color k i.val)^2 := by
  have h : tableOK k = true := table_ok ⟨k,hk⟩
  simp only [tableOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,fun i => (beq_iff_eq.mp (allTo_ok h.1.2 i.isLt)).trans ?_,h.2.trans ?_⟩
  · exact sumTo_eq _ _
  · exact sumTo_eq _ _

def Matches (k t : ℕ) (f : Equiv.Perm (Fin 11)) : Prop :=
  ∀ i j : Fin 11, common k i.val j.val = common t (f i).val (f j).val

theorem equal_color {k t : ℕ} (hk : k < 66) (ht : t < 66)
    {f : Equiv.Perm (Fin 11)} (h : Matches k t f) (i : Fin 11) :
    color k i.val = color t (f i).val := by
  rw [(tableFacts hk).2.1,(tableFacts ht).2.1]
  refine Eq.trans ?_ (Equiv.sum_comp f (fun j => scoreAt t (f i).val j.val))
  apply sum_congr rfl
  intro j _
  rw [scoreAt,h i j,h j j]
  rfl

theorem equal_type {k t : ℕ} (hk : k < 66) (ht : t < 66)
    {f : Equiv.Perm (Fin 11)} (h : Matches k t f) : k = t := by
  suffices e : fingerprint k = fingerprint t from
    congrArg Fin.val (fingerprintUnique ⟨k,hk⟩ ⟨t,ht⟩ e)
  rw [(tableFacts hk).2.2,(tableFacts ht).2.2]
  refine Eq.trans ?_ (Equiv.sum_comp f (fun j => (color t j.val)^2))
  apply sum_congr rfl
  intro i _
  rw [equal_color hk ht h i]
