module
public import LeapsInBounds.Proofs.TripleSix.Match


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- The coordinates used when two low points are both distinguished. -/
structure View (x y : Point) where
  pt : Fin 11 → Point
  inj : Function.Injective pt
  avoid : ∀ i, pt i ≠ x ∧ pt i ≠ y

theorem View.find {x y : Point} (A : View x y) (xy : x ≠ y) {w : Point}
    (hx : w ≠ x) (hy : w ≠ y) : ∃ i, A.pt i = w := by
  have eq : univ.image A.pt = (univ.erase x).erase y := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_erase.mpr ⟨(A.avoid i).2,mem_erase.mpr ⟨(A.avoid i).1,mem_univ _⟩⟩
    · rw [card_image_of_injective _ A.inj,
        card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,mem_univ _⟩),
        card_erase_of_mem (mem_univ _)]
      simp
  have : w ∈ univ.image A.pt := by rw [eq];simp [hx,hy]
  obtain ⟨i,_,he⟩ := mem_image.mp this
  exact ⟨i,he⟩

theorem change_view {x y : Point} (xy : x ≠ y) (A : View x y) (B : View y x) :
    ∃ f : Equiv.Perm (Fin 11), ∀ i, A.pt i = B.pt (f i) := by
  choose f hf using fun i => B.find xy.symm (A.avoid i).2 (A.avoid i).1
  have inj : Function.Injective f := by
    intro i j h
    exact A.inj ((hf i).symm.trans ((congrArg B.pt h).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i => (hf i).symm⟩

namespace Valid
variable {D a : ℕ} {j : Fin 12}

def place (g : Valid D j.val a) (i : Fin 11) : Fin 12 :=
  ⟨at4 (points a) i.val,bijCheck_lt g.perm (by omega)⟩

def line (g : Valid D j.val a) (r : Fin 9) : Fin 9 :=
  ⟨at4 (blocks a) r.val,bijCheck_lt g.rows r.isLt⟩

theorem place_inj (g : Valid D j.val a) : Function.Injective g.place :=
  fun _ _ e => Fin.ext (bijCheck_inj g.perm (by omega) (by omega) (congrArg Fin.val e))

theorem line_inj (g : Valid D j.val a) : Function.Injective g.line :=
  fun _ _ e => Fin.ext (bijCheck_inj g.rows (by omega) (by omega) (congrArg Fin.val e))

theorem place_ne (g : Valid D j.val a) (i : Fin 11) : g.place i ≠ j := by
  intro e
  have t : at4 (points a) i.val = at4 (points a) 11 :=
    (congrArg Fin.val e).trans g.last.symm
  have r := bijCheck_inj g.perm (show i.val < 12 by omega) (by decide) t
  omega

theorem place_all (g : Valid D j.val a) (r : Fin 12) :
    r = j ∨ ∃ i : Fin 11, g.place i = r := by
  let f : Fin 12 → Fin 12 := fun z => ⟨at4 (points a) z.val,bijCheck_lt g.perm z.isLt⟩
  have fi : Function.Injective f :=
    fun t u e => Fin.ext (bijCheck_inj g.perm t.isLt u.isLt (congrArg Fin.val e))
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp fi) r
  by_cases hi : i.val < 11
  · exact Or.inr ⟨⟨i.val,hi⟩,rfl⟩
  · left
    apply Fin.ext
    change at4 (points a) i.val = _
    rw [show i.val = 11 by omega,g.last]

def view {B x} (g : Valid D j.val a) (A : Star B x D) : View x (A.pt j) where
  pt := A.pt ∘ g.place
  inj := A.inj.comp g.place_inj
  avoid i := ⟨A.skip _,fun e => g.place_ne i (A.inj e)⟩

theorem cell_eq {B x} (g : Valid D j.val a) (A : Star B x D) (i k : Fin 11) :
    common (flavor a) i.val k.val =
      through B x (A.pt j) ((g.view A).pt i) ((g.view A).pt k) :=
  (g.pair _ i.isLt _ k.isLt).trans (star_count A j (g.place i) (g.place k))

theorem when_private {B x} (g : Valid D j.val a) (A : Star B x D) (r : Fin 9) :
    A.pt j ∉ A.row (g.line r) ↔ r.val < width (flavor a) := by
  rw [← A.entry (g.line r) j]
  change privateAt D a r.val j.val ≠ true ↔ _
  rw [g.which _ r.isLt]
  simp

theorem basis_bit {B x} (g : Valid D j.val a) (A : Star B x D)
    {r : Fin 9} (hr : r.val < width (flavor a)) (i : Fin 11) :
    (basisWord a).testBit (11*r.val+i.val) = true ↔ (g.view A).pt i ∈ A.row (g.line r) := by
  rw [← g.cell _ hr _ i.isLt]
  exact A.entry (g.line r) (g.place i)

end Valid

theorem matched {B x y D D' a b} (A : Star B x D) (C : Star B y D')
    {j t : Fin 12} (g : Valid D j.val a) (g' : Valid D' t.val b)
    (hy : A.pt j = y) (hx : C.pt t = x)
    {f : Equiv.Perm (Fin 11)} (hf : ∀ i, (g.view A).pt i = (g'.view C).pt (f i)) :
    Matches (flavor a) (flavor b) f := by
  intro i k
  rw [g.cell_eq A,g'.cell_eq C,hf i,hf k]
  simp only [Valid.view, Function.comp_apply]
  rw [hy,hx,through_comm]

def twelve (i : ℕ) : Fin 12 := ⟨i%12,Nat.mod_lt _ (by decide)⟩
def eleven (i : ℕ) : Fin 11 := ⟨i%11,Nat.mod_lt _ (by decide)⟩

def blockID {x : Point} (F : Frame x) (b : Block) :=
  recordBits (fun i => decide (F.pt (twelve i) ∈ b)) 12

theorem id_bit {x} (F : Frame x) (b : Block) (i : Fin 12) :
    (blockID F b).testBit i.val = true ↔ F.pt i ∈ b := by
  rw [blockID,recordBits_eq,show twelve i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  simp [i.isLt]

def restricted {x y : Point} (F : View x y) (b : Block) :=
  recordBits (fun i => decide (F.pt (eleven i) ∈ b)) 11

theorem restricted_bit {x y} (F : View x y) (b : Block) (i : Fin 11) :
    (restricted F b).testBit i.val = true ↔ F.pt i ∈ b := by
  rw [restricted,recordBits_eq,show eleven i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  simp [i.isLt]

theorem restricted_inj {x y} (F : View x y) (xy : x ≠ y) {b c : Block}
    (xb : x ∉ b) (xc : x ∉ c) (yb : y ∈ b) (yc : y ∈ c)
    (e : restricted F b = restricted F c) : b = c := by
  ext w
  by_cases hx : w = x
  · simp [hx,xb,xc]
  by_cases hy : w = y
  · simp [hy,yb,yc]
  obtain ⟨i,rfl⟩ := F.find xy hx hy
  rw [← restricted_bit F,← restricted_bit F,e]

def strip (a T : ℕ) := recordBits (fun i => T.testBit (at4 (points a) i)) 11

theorem strip_id {B x D j a} (A : Star B x D) (g : Valid D (Fin.val (j : Fin 12)) a)
    (b : Block) : strip a (blockID A.toFrame b) = restricted (g.view A) b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,strip,recordBits_eq,restricted,recordBits_eq]
  by_cases h : i < 11
  · simp only [h,true_and,decide_eq_true_eq]
    rw [show eleven i = ⟨i,h⟩ from Fin.ext (Nat.mod_eq_of_lt h)]
    exact id_bit _ _ (g.place ⟨i,h⟩)
  · simp [h]

theorem strip_inj {D a} {j : Fin 12} (g : Valid D j.val a)
    {s t : ℕ} (hs : s < 4096) (ht : t < 4096) (si : s.testBit j.val = true)
    (ti : t.testBit j.val = true) (e : strip a s = strip a t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases hv : v < 12
  · let r : Fin 12 := ⟨v,hv⟩
    change s.testBit r.val = t.testBit r.val
    rcases g.place_all r with h|⟨i,h⟩
    · rw [h,si,ti]
    · rw [← h]
      have z := congrArg (fun n : ℕ => n.testBit i.val) e
      rw [Bool.eq_iff_iff,strip,strip,recordBits_eq,recordBits_eq] at z
      simp only [i.isLt,true_and] at z
      rw [Bool.eq_iff_iff]
      exact z
  · have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ v by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs u),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht u)]
