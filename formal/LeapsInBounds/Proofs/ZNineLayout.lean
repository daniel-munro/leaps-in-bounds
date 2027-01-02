import LeapsInBounds.Proofs.ZNineNet

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

variable {M : Board 39} {i j k p a b c : I} {S T : Finset I}

abbrev Square := Cell → F
def Different (A B : Square) (p q : Cell) :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ A p ≠ A q ∧ B p ≠ B q

structure Latin (L : Square) : Prop where
  hor : ∀ y, L (0,y) = y
  row : ∀ x, Function.Injective fun y => L (x,y)
  col : ∀ y, Function.Injective fun x => L (x,y)

structure Reduced (A B : Square) : Prop where
  first : Latin A
  second : Latin B
  vert : ∀ x : G, A (x,0) = x.castSucc
  pair : Function.Injective fun p => (A p,B p)

structure Chart (M : Board 39) where
  first : Square
  second : Square
  norm : Reduced first second
  rep : Cell ≃ Points M
  free : ∀ p q, p ≠ q → Joined M (rep p) (rep q) → Different first second p q

theorem complete (f : G → F) (u : Function.Injective f) :
    ∃ t : F ≃ F, ∀ x : G, t (f x) = x.castSucc := by
  obtain ⟨z,_,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image f).card < (univ : Finset F).card by
      rw [card_image_of_injective _ u];decide)
  have n (x : G) : f x ≠ z := fun e => nz (mem_image.mpr ⟨x,mem_univ _,e⟩)
  let v : F → F := Fin.lastCases (motive:=fun _ => F) z f
  have e (x : G) : v x.castSucc = f x := Fin.lastCases_castSucc x
  have a : v (Fin.last 4) = z := Fin.lastCases_last
  have r : Function.Injective v := by
    intro x y
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · exact fun _ => rfl
    · rename_i y
      rw [e,a];exact fun h => False.elim (n y h.symm)
    · rename_i x
      rw [e,a];exact fun h => False.elim (n x h)
    rename_i x y
    rw [e,e]
    exact fun t => congrArg Fin.castSucc (u t)
  let V := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨r,rfl⟩)
  exact ⟨V.symm,fun x => V.symm_apply_eq.mpr (e x).symm⟩

theorem layout (h : Full M) : Nonempty (Chart M) := by
  obtain ⟨D⟩ := net h
  let U : Points M ≃ Cell := Equiv.ofBijective (fun u => (D.x u,D.y u))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨D.xy,by
      rw [Fintype.card_coe,high_count h];decide⟩)
  let R := U.symm
  have xp (p : Cell) : D.x (R p) = p.1 := congrArg Prod.fst (U.apply_symm_apply p)
  have yp (p : Cell) : D.y (R p) = p.2 := congrArg Prod.snd (U.apply_symm_apply p)
  have rows (x : G) : Function.Injective (fun y => D.z (R (x,y))) := by
    intro a b r
    have t : R (x,a) = R (x,b) := D.xz
      (Prod.ext ((xp (x,a)).trans (xp (x,b)).symm) r)
    exact congrArg Prod.snd (R.injective t)
  have cols (y : F) : Function.Injective (fun x => D.z (R (x,y))) := by
    intro a b r
    have t : R (a,y) = R (b,y) := D.yz (Prod.ext ((yp (a,y)).trans (yp (b,y)).symm) r)
    exact congrArg Prod.fst (R.injective t)
  obtain ⟨Q,g⟩ := complete _ (cols 0)
  let V : F ≃ F := Equiv.ofBijective (fun y => Q (D.z (R (0,y))))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Q.injective.comp (rows 0),rfl⟩)
  have v0 : V.symm 0 = 0 := V.symm_apply_eq.mpr (g 0).symm
  let C : Cell ≃ Points M := (Equiv.prodCongr (Equiv.refl G) V.symm).trans R
  have xq (p : Cell) : D.x (C p) = p.1 := xp (p.1,V.symm p.2)
  have yq (p : Cell) : D.y (C p) = V.symm p.2 := yp (p.1,V.symm p.2)
  have zrow (x : G) : Function.Injective (fun y => D.w (C (x,y))) := by
    intro a b r
    have t : C (x,a) = C (x,b) := D.xw (Prod.ext ((xq (x,a)).trans (xq (x,b)).symm) r)
    exact congrArg Prod.snd (C.injective t)
  have zcol (y : F) : Function.Injective (fun x => D.w (C (x,y))) := by
    intro a b r
    have t : C (a,y) = C (b,y) := D.yw (Prod.ext ((yq (a,y)).trans (yq (b,y)).symm) r)
    exact congrArg Prod.fst (C.injective t)
  let T := Equiv.ofBijective (fun y => D.w (C (0,y)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨zrow 0,rfl⟩)
  refine ⟨⟨fun p => Q (D.z (C p)),fun p => T.symm (D.w (C p)),?_,C,?_⟩⟩
  · refine ⟨⟨fun y => V.apply_symm_apply y,?_,?_⟩,
      ⟨fun y => T.symm_apply_apply y,fun x => T.symm.injective.comp (zrow x),
        fun y => T.symm.injective.comp (zcol y)⟩,?_,?_⟩
    · exact fun x => Q.injective.comp ((rows x).comp V.symm.injective)
    · exact fun y => Q.injective.comp (cols (V.symm y))
    · intro x
      change Q (D.z (R (x,V.symm 0))) = x.castSucc
      rw [v0]
      exact g x
    intro a b eq
    exact C.injective (D.zw (Prod.ext (Q.injective (congrArg Prod.fst eq))
      (T.symm.injective (congrArg Prod.snd eq))))
  intro p q d t
  obtain ⟨x,y,z,w⟩ := D.distinct (C p) (C q) (C.injective.ne d) t
  rw [xq,xq] at x
  rw [yq,yq] at y
  exact ⟨x,fun e => y (congrArg V.symm e),Q.injective.ne z,T.symm.injective.ne w⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
