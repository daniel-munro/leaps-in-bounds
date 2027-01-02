import LeapsInBounds.Proofs.ZFortyLocal

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

def contains (C : Chart M) (j : I) (q : Cell) := j ∈ adj M (C.rep q).val

theorem lifts {C : Chart M} {j : I} {p : Cell}
    (h : Full M) (a : j ∈ high (flipBoard M)) (t : contains C j p) :
    ∃ v ∈ triangles C.square p, ∀ q ∈ vertices v, p ≠ q ∧ contains C j q := by
  classical
  let B := part (flipBoard M) j (high M)
  have y : B.card = 4 := high_part (reverse h) a
  have z : (C.rep p).val ∈ B := mem_inter.mpr
    ⟨mem_adj.mpr (show M (C.rep p).val j = true from mem_adj.mp t),(C.rep p).property⟩
  let X := B.erase (C.rep p).val
  have size : X.card = 3 := by unfold X; rw [card_erase_of_mem z,y]
  have get (x : ↥X) : x.val ∈ high M :=
    (mem_inter.mp (mem_of_mem_erase x.property)).2
  let pos := fun (x : ↥X) => C.rep.symm ⟨x.val,get x⟩
  have inv (x : ↥X) : (C.rep (pos x)).val = x.val := by
    unfold pos
    rw [Equiv.apply_symm_apply]
  have inj : Function.Injective pos := by
    intro x y e
    apply Subtype.ext
    rw [←inv x,←inv y,e]
  let U := univ.image pos
  have cnt : U.card = 3 := by
    unfold U
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact size
  have loc (q) (w : q ∈ U) : p ≠ q ∧ contains C j q := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp w
    have bx := mem_erase.mp x.property
    constructor
    · intro f
      exact bx.1 ((inv x).symm.trans (congrArg (fun q => (C.rep q).val) f.symm))
    · unfold contains
      rw [inv]
      exact mem_adj.mpr (show M x.val j = true from (mem_adj (M:=flipBoard M)).mp (mem_inter.mp bx.2).1)
  have ok (u v : Cell) (l : contains C j u) (r : contains C j v) (ne : u ≠ v) :
      Different C.square u v := C.free u v ne ⟨j,a,l,r⟩
  have node x (w : x ∈ U) := ok p x t (loc x w).2 (loc x w).1
  obtain ⟨v,r,g⟩ := have_triangle cnt node
    (fun x wx y wy => ok x y (loc x wx).2 (loc y wy).2)
  exact ⟨v,r,fun q a => loc q (g q a)⟩

theorem contradiction (h : Full M) (C : Chart M) (bad : obstructed C.square) : False := by
  classical
  obtain ⟨p,f,no⟩ := bad
  let S := part M (C.rep p).val (high (flipBoard M))
  have u : S.card = 4 := high_part h (C.rep p).property
  have r (j : ↥S) : ∃ t ∈ triangles C.square p,
      ∀ q ∈ vertices t, p ≠ q ∧ contains C j.val q :=
    lifts h (mem_inter.mp j.property).2 (mem_inter.mp j.property).1
  choose w a b using r
  have count : (univ : Finset (Fin 3)).card < (univ : Finset ↥S).card := by
    rw [card_univ,card_univ,Fintype.card_coe,u];decide
  obtain ⟨x,_,y,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to count
    (f:=fun j => f (w j)) (fun _ _ => mem_univ _)
  obtain ⟨q,qx,qy⟩ := no _ (a x) _ (a y) eq
  have t : (C.rep p).val ≠ (C.rep q).val :=
    fun e => (b x q qx).1 (C.rep.injective (Subtype.ext e))
  exact ne (Subtype.ext (common_unique h t (mem_inter.mp x.property).1 (b x q qx).2
    (mem_inter.mp y.property).1 (b y q qy).2))

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
