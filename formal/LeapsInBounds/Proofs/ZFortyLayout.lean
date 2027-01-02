import LeapsInBounds.Proofs.ZFortyNet

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

abbrev Square := Cell → F

def Different (L : Square) (p q : Cell) :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ L p ≠ L q

structure Reduced (L : Square) : Prop where
  vert : ∀ x, L (x,0) = x
  hor : ∀ y, L (0,y) = y
  row : ∀ x, Function.Injective fun y => L (x,y)
  col : ∀ y, Function.Injective fun x => L (x,y)

structure Chart (M : Board 40) where
  square : Square
  norm : Reduced square
  rep : Cell ≃ Points M
  free : ∀ p q, p ≠ q → Joined M (rep p) (rep q) → Different square p q

theorem layout (h : Full M) : Nonempty (Chart M) := by
  obtain ⟨D⟩ := net h
  let A : Points M ≃ Cell := Equiv.ofBijective (fun u => (D.x u,D.y u))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨D.xy,by
      rw [Fintype.card_coe,high_count h];decide⟩)
  let B := A.symm
  let Q := Equiv.swap (D.z (B (0,0))) 0
  let L : Square := fun p => Q (D.z (B p))
  have xp (p : Cell) : D.x (B p) = p.1 := congrArg Prod.fst (A.apply_symm_apply p)
  have yp (p : Cell) : D.y (B p) = p.2 := congrArg Prod.snd (A.apply_symm_apply p)
  have h0 : L (0,0) = 0 := Equiv.swap_apply_left _ _
  have u (x : F) : Function.Injective fun y => L (x,y) := by
    intro a b r
    have z : D.z (B (x,a)) = D.z (B (x,b)) := Q.injective r
    have t : B (x,a) = B (x,b) := D.xz (Prod.ext ((xp (x,a)).trans (xp (x,b)).symm) z)
    exact congrArg Prod.snd (B.injective t)
  have v (y : F) : Function.Injective fun x => L (x,y) := by
    intro a b r
    have z : D.z (B (a,y)) = D.z (B (b,y)) := Q.injective r
    have t : B (a,y) = B (b,y) := D.yz (Prod.ext ((yp (a,y)).trans (yp (b,y)).symm) z)
    exact congrArg Prod.fst (B.injective t)
  let U : F ≃ F := Equiv.ofBijective (fun x => L (x,0))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨v 0,rfl⟩)
  let V : F ≃ F := Equiv.ofBijective (fun y => L (0,y))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨u 0,rfl⟩)
  have u0 : U.symm 0 = 0 := U.symm_apply_eq.mpr h0.symm
  have v0 : V.symm 0 = 0 := V.symm_apply_eq.mpr h0.symm
  let C := Equiv.prodCongr U.symm V.symm
  refine ⟨⟨fun p => L (C p),?_,C.trans B,?_⟩⟩
  · constructor
    · intro x
      change L (U.symm x,V.symm 0) = x
      rw [v0]
      exact U.apply_symm_apply x
    · intro y
      change L (U.symm 0,V.symm y) = y
      rw [u0]
      exact V.apply_symm_apply y
    · intro x a b r
      exact V.symm.injective (u (U.symm x) r)
    · intro y a b r
      exact U.symm.injective (v (V.symm y) r)
  · intro p q d t
    obtain ⟨a,b,c⟩ := D.distinct (B (C p)) (B (C q))
      (fun z => d (C.injective (B.injective z))) t
    rw [xp,xp] at a
    rw [yp,yp] at b
    exact ⟨fun z => a (congrArg U.symm z),fun z => b (congrArg V.symm z),
      fun z => c (Q.injective z)⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
