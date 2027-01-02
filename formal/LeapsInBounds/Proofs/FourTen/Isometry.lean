module
public import LeapsInBounds.Proofs.FourTen.Masks
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-!
The usual isometries of four-coordinate words. The same map is used
on the projected rows and on inputs. Consequently every change of
coordinates preserves all the extension conditions.
-/

abbrev Quad := Fin 4 → Fin 4
def toQuad (x : ℕ) : Quad := fun j => ⟨digit x j, Nat.mod_lt _ (by decide)⟩
def fromQuad (w : Quad) : ℕ := w 0 + 4*(w 1 : ℕ) + 16*(w 2 : ℕ) + 64*(w 3 : ℕ)

theorem quad_bound (w : Quad) : fromQuad w < 256 := by
  unfold fromQuad
  omega

theorem decode_encode (w : Quad) : toQuad (fromQuad w) = w := by
  funext j
  apply Fin.ext
  fin_cases j <;> simp [toQuad,fromQuad,digit] <;> omega

theorem encode_decode {x : ℕ} (hx : x < 256) : fromQuad (toQuad x) = x := by
  simp [toQuad,fromQuad,digit]
  omega

theorem score_sum (x y : ℕ) : score x y =
    ∑ i : Fin 4, if toQuad x i = toQuad y i then 1 else 0 := by
  simp only [Fin.sum_univ_succ]
  simp [score,toQuad,add_assoc]

structure Iso (f : ℕ → ℕ) : Prop where
  small : ∀ x, f x < 256
  preserve : ∀ x y, score (f x) (f y) = score x y
  onto : ∀ y < 256, ∃ x < 256, f x = y

def twist (p : Equiv.Perm (Fin 4)) (q : Fin 4 → Equiv.Perm (Fin 4)) (x : ℕ) :=
  fromQuad (fun i => q i (toQuad x (p i)))

theorem twist_iso (p : Equiv.Perm (Fin 4)) (q : Fin 4 → Equiv.Perm (Fin 4)) :
    Iso (twist p q) := by
  constructor
  · exact fun _ => quad_bound _
  · intro x y
    rw [score_sum,score_sum]
    simp only [twist,decode_encode,Equiv.apply_eq_iff_eq]
    exact Equiv.sum_comp p (fun i => if toQuad x i = toQuad y i then 1 else 0)
  · intro y hy
    let w : Quad := fun j => (q (p.symm j)).symm (toQuad y (p.symm j))
    refine ⟨fromQuad w,quad_bound _,?_⟩
    rw [twist,decode_encode]
    have e : (fun i => q i (w (p i))) = toQuad y := by
      funext i
      simp [w]
    rw [e,encode_decode hy]

theorem Iso.comp {f g : ℕ → ℕ} (hf : Iso f) (hg : Iso g) : Iso (f ∘ g) := by
  constructor
  · exact fun x => hf.small (g x)
  · exact fun x y => (hf.preserve _ _).trans (hg.preserve x y)
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := hf.onto _ hy
    obtain ⟨x,hx,rfl⟩ := hg.onto _ hv
    exact ⟨x,hx,rfl⟩

theorem id_iso : Iso (fun x => x%256) := by
  have e : (fun x : ℕ => x%256) = twist (Equiv.refl _) (fun _ => Equiv.refl _) := by
    funext x
    simp [twist,fromQuad,toQuad,digit]
    omega
  rw [e]
  exact twist_iso _ _

def leader : ℕ → ℕ
  | 0 => 85
  | 1 => 21
  | 2 => 5
  | 3 => 1
  | _ => 0

def agreePositions (x y : ℕ) := univ.filter fun i : Fin 4 => toQuad x i = toQuad y i
theorem agree_card (x y : ℕ) : (agreePositions x y).card = score x y := by
  rw [score_sum,Finset.sum_boole]
  rfl

def firstBits (t : ℕ) : Finset (Fin 4) := univ.filter (fun i => 4 ≤ i.val + t)

theorem score_le (x y : ℕ) : score x y ≤ 4 := by
  rw [← agree_card]
  exact (card_le_univ _).trans (by simp)

private theorem send (a b : Fin 4) :
    ∃ e : Equiv.Perm (Fin 4), e a = 0 ∧ e b = if a = b then 0 else 1 := by
  by_cases h : a = b
  · subst b
    exact ⟨Equiv.swap a 0,by simp,by simp⟩
  have e : Equiv.swap a 0 b ≠ 0 := by
    intro hb
    exact h ((Equiv.swap a 0).injective ((Equiv.swap_apply_left a 0).trans hb.symm))
  refine ⟨(Equiv.swap a 0).trans (Equiv.swap (Equiv.swap a 0 b) 1),?_,?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (show (0 : Fin 4) ≠ 1 by decide)]
  · simp [h]

/-- Every ordered pair can start with zero followed by a representative
depending only on its number of agreements. -/
theorem at_front (x y : ℕ) : ∃ f, Iso f ∧ f x = 0 ∧ f y = leader (score x y) := by
  let t := score x y
  have h : t ≤ 4 := score_le _ _
  have card : (firstBits t).card = (agreePositions x y).card := by
    rw [agree_card]
    change (firstBits t).card = t
    interval_cases t <;> decide
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq _ _ card
  have hp' (i : Fin 4) : toQuad x (p i) = toQuad y (p i) ↔ i ∈ firstBits t := by
    have e : p i ∈ agreePositions x y ↔ i ∈ firstBits t := by
      rw [← hp]
      simp
    simpa [agreePositions] using e
  choose q hq using fun i => send (toQuad x (p i)) (toQuad y (p i))
  refine ⟨twist p q,twist_iso _ _,?_,?_⟩
  · have e : (fun i => q i (toQuad x (p i))) = fun _ => 0 := funext fun i => (hq i).1
    rw [twist,e]
    rfl
  · have e : (fun i => q i (toQuad y (p i))) = fun i =>
          if i ∈ firstBits t then 0 else 1 := by
      funext i
      simp only [(hq i).2,hp' i]
    rw [twist,e]
    change fromQuad _ = leader t
    interval_cases t <;> decide

/- A five-byte description of four symbol permutations and a
permutation of the coordinate positions. -/
def wordPerm (v : ℕ) := toQuad v
def entry (k i : ℕ) := k / (256 ^ i) % 256
def acts (k x : ℕ) :=
  fromQuad (fun i => wordPerm (entry k (i.val+1)) (toQuad x (wordPerm (entry k 0) i)))

def bij (v : ℕ) : Bool :=
  let a := digit v 0
  let b := digit v 1
  let c := digit v 2
  let d := digit v 3
  a != b && a != c && a != d && b != c && b != d && c != d

def validMap (k : ℕ) := allBelow (fun i => bij (entry k i)) 5

theorem bij_ok {v : ℕ} (h : bij v = true) : Function.Bijective (wordPerm v) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro a b he
  simp only [bij,Bool.and_eq_true,bne_iff_ne] at h
  fin_cases a <;> fin_cases b <;> simp [wordPerm,toQuad] at he ⊢ <;> grind

theorem valid_iso {k : ℕ} (h : validMap k = true) : Iso (acts k) := by
  let p (i : ℕ) (hi : i < 5) := Equiv.ofBijective (wordPerm (entry k i))
    (bij_ok (allBelow_ok h _ hi))
  exact twist_iso (p 0 (by decide)) (fun i => p (i.val+1) (by omega))

end LeapsInBounds.Proofs.FourTen
