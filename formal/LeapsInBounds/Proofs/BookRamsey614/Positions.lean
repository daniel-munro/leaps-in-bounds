module

public import LeapsInBounds.Proofs.BookRamsey614.TwinsCycles

@[expose] public section

/-!
# Positions of the possible common-neighbour exception
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y u v w : V}

def Ordinary (A : Graph) (o : V) :=
  ∀ i ∈ N A o, ∀ j ∈ N A o, i ≠ j → (co A o i j).card ≤ 2

def Centre (A : Graph) (o z : V) :=
  ∀ i ∈ N A o, ∀ j ∈ N A o, i ≠ j → 3 ≤ (co A o i j).card → z = i ∨ z = j

theorem Ordinary.any {z : V} (n : Ordinary A o) : Centre A o z :=
  fun i a j b e t => by have := n i a j b e; omega

theorem co_comm (A : Graph) (o x y : V) : co A o x y = co A o y x := by
  ext
  rw [mem_co,mem_co]
  tauto

theorem co_count (A : Graph) (o x y : V) (h : Root A o) :
    ((co A o x y).card : ℤ) = ∑ j ∈ joins A o x, A y j := by
  have t : co A o x y = (joins A o x).filter fun j => A y j = 1 := by
    ext; simp [joins,and_assoc]
  rw [t,← sum_boole]
  exact sum_congr rfl fun j _ => by rcases h.ok.binary y j with e|e <;> simp [e]

variable (h : Root A o)
include h

theorem Root.nsize : (N A o).card = 18 := by
  have t := h.size o
  have := h.ho
  omega

theorem Root.some (x : V) : ∃ y ∈ N A o, x ≠ y := by
  have s := h.nsize
  by_contra! e
  have t : N A o ⊆ {x} := fun y hy => mem_singleton.mpr (e y hy).symm
  have := card_le_card t
  rw [card_singleton] at this
  omega

theorem Root.exceptional (b : ¬ Ordinary A o) :
    ∃ x ∈ N A o, ∃ y ∈ N A o, x ≠ y ∧ A x y = 0 ∧ 3 ≤ (co A o x y).card ∧
    D A o x = 0 ∧ 2 ≤ loss A x ∧ Centre A o x := by
  unfold Ordinary at b
  push Not at b
  obtain ⟨x,hx,y,hy,ne,k⟩ := b
  obtain ⟨e,a,r,s⟩ := h.bigPair hx hy ne k
  have c (i) (hi : i ∈ N A o) (m : 2 ≤ loss A i) : Centre A o i :=
    fun _ hj _ hz v f => h.hub hj hz v f hi m
  by_cases m : 2 ≤ loss A x
  · exact ⟨x,hx,y,hy,ne,e,k,r,m,c _ hx m⟩
  have t : 2 ≤ loss A y := by omega
  exact ⟨y,hy,x,hx,ne.symm,(h.ok.symm y x).trans e,by rw [co_comm];exact k,s,t,c _ hy t⟩

theorem Root.pair (a : x ∈ N A o) (reg : ∀ i ∈ N A o, D A o i = 0) :
    ∃ y ∈ N A o, x ≠ y ∧ A x y = 0 ∧ (co A o x y).card ≤ 1 := by
  have sz := h.count a
  rw [reg x a] at sz
  have t : (∑ y ∈ N A o, ((co A o x y).card:ℤ)) = 25 := by
    simp only [fun y => co_count A o x y h]
    rw [sum_comm]
    have e (j : V) (hj : j ∈ joins A o x) : ∑ y ∈ N A o, A y j = 5 := by
      have u := (mem_inter.mp hj).1
      rw [sum_congr rfl (fun y _ => h.ok.symm y j),h.nb u,reg _ u,sub_zero]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,sz]
    norm_num
  by_contra! fail
  have p (y : V) (hy : y ∈ N A o) :
      2 + (if x = y then (3:ℤ) else 0) - 2*A x y ≤ (co A o x y).card := by
    by_cases e : x = y
    · subst y
      have v : co A o x x = joins A o x := by ext; simp [joins]
      rw [v,sz,h.ok.loopless x,ite_eq_left rfl]
      norm_num
    rw [ite_eq_right e]
    have := fail y hy e
    have := h.ok.binary x y
    omega
  have q := sum_le_sum p
  rw [t,sum_sub_distrib,sum_add_distrib,← mul_sum,h.nb a,reg _ a,sum_const,nsmul_eq_mul,
    h.nsize,sum_ite_eq,ite_eq_left a] at q
  norm_num at q
end LeapsInBounds.Proofs.BookRamsey614
