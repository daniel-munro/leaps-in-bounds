module
public import LeapsInBounds.Proofs.TripleSix.Labels
public import LeapsInBounds.Proofs.TripleSix.Proposals


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

theorem encode_snoc (P : List ℕ) (x : ℕ) :
    encode (P ++ [x]) = encode P * 512 + x := by simp [encode]

theorem encode_bit (X : List ℕ) (h : ∀ x ∈ X, x < 512) (j : ℕ) (hj : j < X.reverse.length)
    (i : ℕ) (hi : i < 9) :
    (encode X).testBit (9*j + i) = X.reverse[j].testBit i := by
  induction X using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton A x ih =>
    have hx := h x (by simp)
    rw [encode_snoc]
    cases j with
    | zero =>
      have e : (encode A * 512 + x) % 2^9 = x := by
        change (encode A * 512 + x) % 512 = x
        omega
      have t := Nat.testBit_mod_two_pow (encode A * 512 + x) 9 i
      rw [e,decide_eq_true hi,Bool.true_and] at t
      simpa using t.symm
    | succ j =>
      have t : (encode A * 512 + x) >>> 9 = encode A := by
        rw [Nat.shiftRight_eq_div_pow]
        change (encode A * 512 + x) / 512 = encode A
        omega
      have aj : j < A.reverse.length := by simpa using hj
      rw [show 9*j.succ+i = 9 + (9*j+i) by omega,← Nat.testBit_shiftRight,t]
      simpa using ih (fun y hy => h _ (by simp [hy])) _ aj

/-- A frame numbers the other twelve points around a distinguished point. -/
structure Frame (x : Point) where
  pt : Fin 12 → Point
  inj : Function.Injective pt
  skip : ∀ i, pt i ≠ x

theorem Frame.find {x : Point} (A : Frame x) {y : Point} (hy : y ≠ x) :
    ∃ i, A.pt i = y := by
  have eq : univ.image A.pt = univ.erase x := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_erase.mpr ⟨A.skip i,mem_univ _⟩
    · rw [card_image_of_injective _ A.inj,card_erase_of_mem (mem_univ _)]
      simp
  have : y ∈ univ.image A.pt := by rw [eq];simp [hy]
  obtain ⟨i,_,he⟩ := mem_image.mp this
  exact ⟨i,he⟩

structure Star (B : Family) (x : Point) (D : ℕ) extends Frame x where
  row : Fin 9 → Block
  rows : Rows B x row
  entry : ∀ (r : Fin 9) (j : Fin 12), D.testBit (12*r.val + j.val) = true ↔ pt j ∈ row r

def CompleteCatalogue : Prop := ∀ X, Link X →
    ∃ i < 107, ∃ p q, Permutes (encode X) (diagram i) p q

theorem star_of_perm {B : Family} {x R Y} (hr : Rows B x R) (hc : Columns x Y)
    {D p q : ℕ} (h : Permutes (encode (Y.map (col R))) D p q) :
    Nonempty (Star B x D) := by
  let f : Fin 9 → Fin 9 := fun r => ⟨at4 p r.val,bijCheck_lt h.rows r.isLt⟩
  have fi : Function.Injective f := by
    intro r s hr
    exact Fin.ext (bijCheck_inj h.rows r.isLt s.isLt (congrArg Fin.val hr))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have jq (j : Fin 12) : at4 q j.val < Y.reverse.length := by
    rw [List.length_reverse,hc.len]
    exact bijCheck_lt h.cols j.isLt
  let g : Fin 12 → Point := fun j => Y.reverse[at4 q j.val]'(jq j)
  have gi : Function.Injective g := by
    intro i j hq
    exact Fin.ext (bijCheck_inj h.cols i.isLt j.isLt ((show Y.reverse.Nodup by simpa using hc.nodup).getElem_inj_iff.mp hq))
  have skip (j) : g j ≠ x := by
    apply (hc.mem _).mp
    exact List.mem_reverse.mp (List.getElem_mem (l:=Y.reverse) (jq j))
  refine ⟨⟨⟨g,gi,skip⟩,R ∘ e, ?_, ?_⟩⟩
  · refine ⟨fun i => hr.good _, hr.inj.comp e.injective, ?_⟩
    intro b hb
    obtain ⟨i,rfl⟩ := hr.all _ hb
    exact ⟨e.symm i,by simp⟩
  · intro r j
    have hx : ∀ x ∈ Y.map (col R), x < 512 := by
      intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact col_small _ _
    have hl : at4 q j.val < (Y.map (col R)).reverse.length := by simpa using jq j
    rw [h.cell _ r.isLt _ j.isLt,encode_bit _ hx _ hl _ (bijCheck_lt h.rows r.isLt)]
    simp only [← List.map_reverse,List.getElem_map]
    change (col R (g j)).testBit (f r).val = true ↔ g j ∈ R (f r)
    rw [col_bit _ _ (f r).isLt,slot_fin]
