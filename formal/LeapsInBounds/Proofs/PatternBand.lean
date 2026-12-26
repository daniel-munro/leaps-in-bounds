module
public import LeapsInBounds.Proofs.SlotBands

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases rankEquiv rankEquiv_lt rankEquiv_cross)
set_option maxHeartbeats 3000000

def origin (m n : ℕ) : Fin (m+1) × Fin (n+1) := (0,0)
def Pattern (p : ℕ) := Rooted (origin 0 (p+1))
def aux {p : ℕ} (j : Fin (p+1)) : Fin 1 × Fin (p+2) :=
  (0,⟨j.val+1, by have := j.isLt; omega⟩)

theorem pattern_pos {p : ℕ} (u : Pattern p) (j : Fin (p+1)) :
    0 < (u.val.val (aux j)).val := by
  by_contra hh
  have hz : (u.val.val (aux j)).val = 0 := by omega
  have h : u.val.val (aux j) = u.val.val (origin 0 (p+1)) :=
    Fin.ext (hz.trans u.property.symm)
  have hi := u.val.val.injective h
  have he := congrArg (fun z : Fin 1 × Fin (p+2) => z.2.val) hi
  simp [aux, origin] at he

def pos {p : ℕ} (u : Pattern p) (j : Fin (p+1)) : ℕ :=
  (u.val.val (aux j)).val - 1

theorem pos_lt {p : ℕ} (u : Pattern p) (j : Fin (p+1)) :
    pos u j < p+1 := by
  have h := (u.val.val (aux j)).isLt
  have h' := pattern_pos u j
  simp only [Nat.zero_add, Nat.one_mul] at h
  unfold pos; omega

theorem pos_succ {p : ℕ} (u : Pattern p) (j : Fin (p+1)) :
    pos u j + 1 = (u.val.val (aux j)).val := by
  have h := pattern_pos u j
  unfold pos; omega

theorem pos_injective {p : ℕ} (u : Pattern p) : Function.Injective (pos u) := by
  intro a b h
  have h' := congrArg (fun x : ℕ => x+1) h
  rw [pos_succ, pos_succ] at h'
  have he := u.val.val.injective (Fin.ext h')
  apply Fin.ext
  have hv := congrArg (fun z : Fin 1 × Fin (p+2) => z.2.val) he
  change a.val+1 = b.val+1 at hv
  omega

theorem pattern_noncross {p : ℕ} (u : Pattern p) (a b c d : Fin (p+1))
    (hab : b.val=a.val+1) (hcd : d.val=c.val+1)
    (hpar : a.val%2=c.val%2) :
    ¬ Cross (pos u a) (pos u b) (pos u c) (pos u d) := by
  have hh := u.val.property.2 (aux a) (aux b) (aux c) (aux d)
    (by change b.val+1=a.val+1+1; omega) rfl
    (by change d.val+1=c.val+1+1; omega) rfl
    (by change (a.val+1)%2=(c.val+1)%2; omega)
  rw [← pos_succ u a, ← pos_succ u b, ← pos_succ u c, ← pos_succ u d] at hh
  simp only [cross_cases, Nat.add_lt_add_iff_right] at hh ⊢
  exact hh

theorem pattern_exposed {p : ℕ} (u : Pattern p) (a b : Fin (p+1))
    (hab : b.val = a.val+1) (hodd : a.val%2=1) :
    ¬ ((pos u a < pos u 0 ∧ pos u 0 < pos u b) ∨
      (pos u b < pos u 0 ∧ pos u 0 < pos u a)) := by
  have hh := u.val.property.2 (origin 0 (p+1)) (aux 0) (aux a) (aux b)
    (by rfl) rfl (by change b.val+1=a.val+1+1; omega) rfl
    (by change 0%2=(a.val+1)%2; omega)
  rw [u.property, ← pos_succ u 0, ← pos_succ u a, ← pos_succ u b] at hh
  rw [cross_cases] at hh
  omega

/-- Clamp a fine column onto the last coarse column. Fine width n+p+1,
    coarse width n+1, packet width p+1. -/
def bandParent {m n p : ℕ} (x : Fin m × Fin (n+p+1)) : Fin m × Fin (n+1) :=
  (x.1,⟨min x.2.val n, by omega⟩)

def offset {m n p : ℕ} (x : Fin m × Fin (n+p+1)) : Fin (p+1) :=
  ⟨x.2.val-n, by have := x.2.isLt; omega⟩

def bandSlot {m n p : ℕ} (u : Pattern p) (x : Fin m × Fin (n+p+1)) : ℕ :=
  if x.2.val<n then 0 else if x.1.val%2=0 then pos u (offset x) else p-pos u (offset x)

theorem bandSlot_lt {m n p : ℕ} (u : Pattern p) (x : Fin m × Fin (n+p+1)) :
    bandSlot u x < p+1 := by
  unfold bandSlot
  split <;> try omega
  split
  · exact pos_lt u (offset x)
  · have h := pos_lt u (offset x); omega

def bandRaw {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (x : Fin m × Fin (n+p+1)) : ℕ :=
  (p+1)*(l (bandParent x)).val + bandSlot u x

theorem bandRaw_injective {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) : Function.Injective (bandRaw l u) := by
  intro a b h
  have h' := block_eq (bandSlot_lt u a) (bandSlot_lt u b) h
  have hp := l.injective (Fin.ext h'.1)
  have hs := h'.2
  have hr : a.1 = b.1 := congrArg (fun z : Fin m × Fin (n+1) => z.1) hp
  have hc : min a.2.val n = min b.2.val n := congrArg (fun z => z.2.val) hp
  apply Prod.ext hr
  apply Fin.ext
  by_cases ha : a.2.val<n
  · rw [min_eq_left (Nat.le_of_lt ha)] at hc
    by_cases hb : b.2.val<n
    · simpa [min_eq_left (Nat.le_of_lt hb)] using hc
    · rw [min_eq_right (by omega)] at hc; omega
  · rw [min_eq_right (by omega)] at hc
    have hb : ¬ b.2.val<n := by
      intro hb; rw [min_eq_left (Nat.le_of_lt hb)] at hc; omega
    have hpos : pos u (offset a) = pos u (offset b) := by
      have ha0 := pos_lt u (offset a)
      have hb0 := pos_lt u (offset b)
      simp only [bandSlot, ha,hb,ite_false,hr] at hs
      split at hs <;> omega
    have hei := congrArg Fin.val (pos_injective u hpos)
    change a.2.val-n = b.2.val-n at hei
    omega

theorem bandSlot_complement {m n p : ℕ} (u : Pattern p)
    (a b : Fin m × Fin (n+p+1)) (hr : b.1.val = a.1.val+1)
    (hc : b.2 = a.2) (ha : n ≤ a.2.val) :
    bandSlot u a + bandSlot u b + 1 = p+1 := by
  have hb := congrArg Fin.val hc
  have h0 := pos_lt u (offset a)
  have ho : offset b = offset a := Fin.ext (by change b.2.val-n=a.2.val-n; omega)
  simp only [bandSlot, not_lt_of_ge ha, ite_false, show ¬b.2.val<n by omega, ho]
  split <;> split <;> omega

noncomputable def fineBand {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p) :
    Fin m × Fin (n+p+1) ≃ Fin (m*(n+p+1)) :=
  (rankEquiv (bandRaw l u) (bandRaw_injective l u)).trans (finCongr (by simp))

end LeapsInBounds.Proofs.BoundaryBand
