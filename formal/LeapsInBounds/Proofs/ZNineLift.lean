import LeapsInBounds.Proofs.ZNineLocal

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3900000
set_option maxRecDepth 45000

variable {M : Board 39} {i j k p a b c : I} {S T : Finset I}

def contains (C : Chart M) (j : I) (q : Cell) := j ∈ adj M (C.rep q).val

def valid (C : Chart M) (j : I) (x : Cell) := start ≠ x ∧ contains C j x

theorem lifts {C : Chart M} {j : I} (h : Full M) (a : j ∈ high (flipBoard M))
    (t : contains C j start) :
    ∃ v ∈ options C.first C.second, valid C j v.1 ∧ valid C j v.2 := by
  classical
  let p := start
  let B := part (flipBoard M) j (high M)
  have y : B.card = 3 := high_part (reverse h) a
  have z : (C.rep p).val ∈ B := mem_inter.mpr
    ⟨mem_adj.mpr (show M (C.rep p).val j = true from mem_adj.mp t),(C.rep p).property⟩
  let X := B.erase (C.rep p).val
  have size : X.card = 2 := by unfold X; rw [card_erase_of_mem z,y]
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
  have cnt : U.card = 2 := by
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
      Different C.first C.second u v := C.free u v ne ⟨j,a,l,r⟩
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp cnt
  have b₁ := loc x (by rw [e];simp)
  have b₂ := loc y (by rw [e];simp)
  exact ⟨(x,y),opt (ok p x t b₁.2 b₁.1) (ok p y t b₂.2 b₂.1)
    (ok x y b₁.2 b₂.2 ne),b₁,b₂⟩

theorem contradiction (h : Full M) (C : Chart M) (bad : blocked C.first C.second) : False := by
  classical
  let i := (C.rep start).val
  let S := part M i (high (flipBoard M))
  have u : S.card = 3 := high_part h (C.rep start).property
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp u
  have q (j : I) (m : j ∈ S) :
      ∃ v ∈ options C.first C.second, valid C j v.1 ∧ valid C j v.2 :=
    lifts h (mem_inter.mp m).2 (mem_inter.mp m).1
  have no (j k : I) (mj : j ∈ S) (mk : k ∈ S) (ne : j ≠ k) (x y : Cell)
      (vx : valid C j x) (vy : valid C k y) : x ≠ y := by
    rintro rfl
    have l : i ≠ (C.rep x).val := fun r => vx.1 (C.rep.injective (Subtype.ext r))
    exact ne (common_unique h l (mem_inter.mp mj).1 vx.2 (mem_inter.mp mk).1 vy.2)
  have split (j k : I) (mj : j ∈ S) (mk : k ∈ S) (ne : j ≠ k) {x y : Pair}
      (r : valid C j x.1 ∧ valid C j x.2) (t : valid C k y.1 ∧ valid C k y.2) :
      touches x y = false := by
    simp [touches,no j k mj mk ne _ _ r.1 t.1,no j k mj mk ne _ _ r.1 t.2,
      no j k mj mk ne _ _ r.2 t.1,no j k mj mk ne _ _ r.2 t.2]
  have ma : a ∈ S := by rw [e];simp
  have mb : b ∈ S := by rw [e];simp
  have mc : c ∈ S := by rw [e];simp
  obtain ⟨x,hx,vx⟩ := q a ma
  obtain ⟨y,hy,vy⟩ := q b mb
  obtain ⟨z,hz,vz⟩ := q c mc
  exact cannot bad hx hy hz (split a b ma mb ab vx vy)
    (split a c ma mc ac vx vz) (split b c mb mc bc vy vz)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
