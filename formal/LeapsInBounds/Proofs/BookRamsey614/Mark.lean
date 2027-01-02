module

public import LeapsInBounds.Proofs.BookRamsey614.Labels

@[expose] public section

/-!
# Selecting the type and distinguished vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {f : ℕ → V} {c i j v r : ℕ}

structure Mark (A : Graph) (o : V) (c : ℕ) (f : ℕ → V) : Prop extends Naming A o c f where
  type : c ≤ 4
  regular : c ≤ 1 → (∀ x ∈ N A o, D A o x = 0) ∧ A (f 0) (f 1) = 0
  small : c = 0 → (co A o (f 0) (f 1)).card ≤ 1
  large : c = 1 → 3 ≤ (co A o (f 0) (f 1)).card
  once : c = 2 → Twins A o (f 0) (f 0)
  twice : 3 ≤ c → Twins A o (f 0) (f 1)
  normal : c = 0 ∨ c = 3 → Ordinary A o
  special : c = 1 ∨ c = 2 ∨ c = 4 → Centre A o (f (centre c))
  heavy : c = 4 → 2 ≤ loss A (f 2)

variable (h : Root A o)
include h

theorem Root.chooseMark : ∃ c f, Mark A o c f := by
  by_cases b : 0 < bill A o
  · obtain ⟨x,y,p⟩ := h.split b
    by_cases eq : x = y
    · subst y
      obtain ⟨w,a,d,t⟩ : ∃ w ∈ N A o, x ≠ w ∧ Centre A o w := by
        by_cases n : Ordinary A o
        · obtain ⟨w,a,d⟩ := h.some x
          exact ⟨w,a,d,n.any⟩
        obtain ⟨w,a,_,_,_,_,_,q,_,u⟩ := h.exceptional n
        have z := p.units
        rw [ite_eq_left rfl] at z
        exact ⟨w,a,fun e => by rw [e] at z; omega,u⟩
      obtain ⟨f,n,fx,fw,_⟩ := h.name (c:=2) (z:=o) p.first a d (by intro t;omega)
      refine ⟨2,f,n,by decide,by omega,by omega,by omega,?_,by omega,by omega,?_,by omega⟩
      · rw [fx]; exact fun _ => p
      intro _
      rw [show centre 2 = 1 by decide,fw]
      exact t
    by_cases n : Ordinary A o
    · obtain ⟨f,k,fx,fy,_⟩ := h.name (c:=3) (z:=o) p.first p.second eq (by intro t;omega)
      refine ⟨3,f,k,by decide,by omega,by omega,by omega,by omega,?_,fun _ => n,by omega,by omega⟩
      rw [fx,fy]
      exact fun _ => p
    obtain ⟨z,hz,_,_,_,_,_,u,t,w⟩ := h.exceptional n
    have a := p.units
    rw [ite_eq_right eq] at a
    have zx : z ≠ x := by intro d;rw [d] at u;omega
    have zy : z ≠ y := by intro d;rw [d] at u;omega
    obtain ⟨f,k,fx,fy,fz⟩ := h.name (c:=4) p.first p.second eq (z:=z) (fun _ => ⟨hz,zx,zy⟩)
    have z2 := fz rfl
    refine ⟨4,f,k,by decide,by omega,by omega,by omega,by omega,?_,by omega,?_,?_⟩
    · rw [fx,fy]; exact fun _ => p
    · rw [show centre 4 = 2 by decide,z2];exact fun _ => w
    rw [z2];exact fun _ => t
  have reg (i) (hi : i ∈ N A o) : D A o i = 0 := by
    have t := single_le_sum (f:=D A o) (fun j _ => h.def_nonneg j) hi
    have := h.def_nonneg i
    unfold bill at b
    omega
  by_cases n : Ordinary A o
  · obtain ⟨x,hx,_⟩ := h.some o
    obtain ⟨y,hy,ne,e,k⟩ := h.pair hx reg
    obtain ⟨f,r,fx,fy,_⟩ := h.name (c:=0) (z:=o) hx hy ne (by intro t;omega)
    refine ⟨0,f,r,by decide,?_,?_,by omega,by omega,by omega,fun _ => n,by omega,by omega⟩
    · rw [fx,fy]; exact fun _ => ⟨reg,e⟩
    rw [fx,fy];exact fun _ => k
  obtain ⟨x,hx,y,hy,ne,e,k,_,_,p⟩ := h.exceptional n
  obtain ⟨f,r,fx,fy,_⟩ := h.name (c:=1) (z:=o) hx hy ne (by intro t;omega)
  refine ⟨1,f,r,by decide,?_,by omega,?_,by omega,by omega,by omega,?_,by omega⟩
  · rw [fx,fy]; exact fun _ => ⟨reg,e⟩
  · rw [fx,fy];exact fun _ => k
  rw [show centre 1 = 0 by decide,fx]
  exact fun _ => p
end LeapsInBounds.Proofs.BookRamsey614
