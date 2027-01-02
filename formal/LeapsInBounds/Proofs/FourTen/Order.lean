module
public import LeapsInBounds.Proofs.FourTen.Isometry
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

/-!
Choose the least list of active words over all relabelings of the
active rows and all isometries. No claim of uniqueness is needed.
-/

def Short (A : List ℕ) : Prop := ∀ v ∈ A, v < 256

def rank : List ℕ → ℕ
  | [] => 0
  | u::t => u * 256^t.length + rank t

theorem rank_lt {A : List ℕ} (h : Short A) : rank A < 256^A.length := by
  induction A with
  | nil => decide
  | cons u A ih =>
    have ht := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have hl : (u+1) * 256^A.length ≤ 256 * 256^A.length :=
      Nat.mul_le_mul_right _ (h _ List.mem_cons_self)
    rw [Nat.add_mul,one_mul] at hl
    rw [rank,List.length_cons,pow_succ']
    omega

theorem rank_head {u v : ℕ} {A B : List ℕ} (hb : Short B) (len : A.length = B.length)
    (h : rank (u::A) ≤ rank (v::B)) : u ≤ v := by
  by_contra! l
  have t := rank_lt hb
  have e := Nat.mul_le_mul_right (256^B.length) l
  rw [rank,rank,len] at h
  rw [show v.succ = v+1 from rfl,Nat.add_mul,one_mul] at e
  omega

theorem rank_append (A B : List ℕ) : rank (A ++ B) = rank A * 256^B.length + rank B := by
  induction A with
  | nil => simp [rank]
  | cons u A ih =>
    rw [List.cons_append,rank,List.length_append,pow_add,ih,rank,Nat.add_mul]
    ac_rfl

def Best (A : List ℕ) : Prop :=
  ∀ B, A.Perm B → ∀ f, Iso f → rank A ≤ rank (B.map f)

theorem Short.map_iso (B : List ℕ) {f} (hf : Iso f) : Short (B.map f) := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact hf.small _

theorem Short.left {P T : List ℕ} (h : Short (P ++ T)) : Short P :=
  fun _ hx => h _ (List.mem_append_left _ hx)
theorem Short.right {P T : List ℕ} (h : Short (P ++ T)) : Short T :=
  fun _ hx => h _ (List.mem_append_right _ hx)
theorem Short.tail {a : ℕ} {L : List ℕ} (h : Short (a :: L)) : Short L :=
  fun _ hx => h _ (List.mem_cons_of_mem _ hx)

theorem Short.reduce {B : List ℕ} (h : Short B) : B.map (fun x => x % 256) = B := by
  simpa using (List.map_congr_left (g := id) (fun x hx => Nat.mod_eq_of_lt (h x hx)))

theorem exists_best (A : List ℕ) :
    ∃ (f : ℕ → ℕ) (B : List ℕ), Iso f ∧ (A.map f).Perm B ∧ Best B := by
  classical
  let pred := fun n => ∃ (f : ℕ → ℕ) (B : List ℕ), Iso f ∧ (A.map f).Perm B ∧ rank B = n
  have ex : ∃ n, pred n := ⟨_,_,_,id_iso,List.Perm.refl _,rfl⟩
  obtain ⟨f,B,hf,hb,eq⟩ := Nat.find_spec ex
  refine ⟨f,B,hf,hb,?_⟩
  intro C hC g hg
  rw [eq]
  exact Nat.find_min' ex ⟨_,_,hg.comp hf,by rw [← List.map_map];exact (hb.trans hC).map g,rfl⟩

theorem Best.front {P T : List ℕ} (h : Best (P ++ T)) : Best P := by
  intro A ha f hf
  have hh := h (A ++ T) (ha.append_right _) _ hf
  rw [List.map_append,rank_append,rank_append,List.length_map] at hh
  by_contra! ne
  have lt := rank_lt (Short.map_iso T hf)
  rw [List.length_map] at lt
  have e := Nat.mul_le_mul_right (256^T.length) ne
  rw [Nat.succ_mul] at e
  omega

theorem Best.last {P : List ℕ} {u : ℕ} (h : Best (P ++ [u]))
    {f : ℕ → ℕ} (hf : Iso f) (same : P.map f = P) : u ≤ f u := by
  have e := h _ (List.Perm.refl _) _ hf
  rw [List.map_append,same,rank_append,rank_append] at e
  simpa [rank] using e

theorem Best.sorted {P T : List ℕ} {u v : ℕ} (h : Best (P ++ u::v::T))
    (small : Short (P ++ u::v::T)) : u ≤ v := by
  have e := h _ ((List.Perm.swap v u T).append_left P) _ id_iso
  rw [List.map_append, small.left.reduce, rank_append,rank_append,List.length_map] at e
  have hh : Short (v::u::T) := fun _ hx =>
    small.right _ ((List.Perm.swap v u T).mem_iff.mpr hx)
  simp only [hh.reduce,List.length_cons] at e
  exact rank_head (A := v::T) hh.tail rfl (by omega)

private theorem pairwise_of_front {d : ℕ} {A : List ℕ}
    (h : ∀ x y t, A.Perm (x :: y :: t) → d ≤ leader (score y x)) :
    A.Pairwise (fun x y => d ≤ leader (score y x)) := by
  induction A with
  | nil => simp
  | cons x a ih =>
    rw [List.pairwise_cons]
    refine ⟨fun y hy => h x y _ (List.Perm.cons _ (List.perm_cons_erase hy)),?_⟩
    apply ih
    intro y z l he
    exact h y z (x::l) ((he.cons x).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))))

theorem Best.separation {a b : ℕ} {T : List ℕ} (h : Best (a :: b :: T)) :
    (a::b::T).Pairwise (fun x y => b ≤ leader (score y x)) := by
  refine pairwise_of_front ?_
  intro x y t he
  obtain ⟨f,hf,hx,hy⟩ := at_front x y
  have e := h _ he _ hf
  have len := he.length_eq
  simp only [List.length_cons,Nat.succ.injEq] at len
  simp only [List.map_cons,hx,hy,rank,zero_mul,zero_add] at e
  rw [score_comm y x]
  exact rank_head (A := T) (Short.map_iso t hf) (by simp [len]) (by rw [rank,rank];omega)

end LeapsInBounds.Proofs.FourTen
