import LeapsInBounds.Proofs.ZarankiewiczProjectionCore

/- Adapted from the MIT-licensed Leaps in Bounds projection proofs
by Aze-Sh, including the eleven-point encoding and witness tables.
The new packing bound covers 24 and 25 blocks. -/
namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
structure Sparse (F Q : Family) : Prop where
  a : Apart F
  b : Apart Q
  c : ∀ x ∈ Q, ∀ y ∈ F, (x ∩ y).card ≤ 2
  p : ∀ x ∈ F, x.card=5
  q : ∀ x ∈ Q, x.card=4
  lo : 7 ≤ F.card
  hi : 32 ≤ 2*F.card+Q.card

def Strong (s : List ℕ) := ∀ (F Q : Family), Sparse F Q →
  ∀ f : V → V, Function.Injective f → (∀ x ∈ s, R f x ∈ F) → False
theorem extend (s : List ℕ) (c : List (List ℕ)) (W : List Witness) (t : Tree)
    (hc : ∀ a ∈ c, Strong a)
    (exts : links s c (cand 5 s) W)
    (cover : s.length < 7 ∨ (s.length ≤ 15 ∧ verify (cand 4 s) (31-2*s.length) t)) :
    Strong s := by
  intro F Q bad f hf ss
  by_cases le : F.card ≤ s.length
  · have cQ : Fits Q f (cand 4 s) := by
      intro u hu
      obtain ⟨x,hx,e⟩ := label hf (bad.q u hu)
      exact ⟨x,List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr fun y hy =>
          (okR hf x y).mpr (by rw [e]; exact bad.c _ hu _ (ss y hy))⟩, e⟩
    have l := bad.lo
    have u := bad.hi
    rcases cover with z | ⟨z,k⟩
    · omega
    have := cert hf t bad.b cQ k
    omega
  have small : (s.map (R f)).toFinset.card < F.card := by
    have b := List.toFinset_card_le (s.map (R f))
    rw [List.length_map] at b; omega
  obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨x,mem,e⟩ := label hf (bad.p u hu)
  have cm : x ∈ cand 5 s := List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr (by
    intro y hy
    rw [okR hf,e]
    exact bad.a _ hu _ (ss y hy) (fun en => ne (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨y,hy,en.symm⟩))))⟩
  obtain ⟨⟨p,q,j⟩,li⟩ := allLinks exts x cm
  simp only [link,Bool.and_eq_true] at li
  cases hget : c[j]? with
  | none => simp [hget] at li
  | some v =>
    rw [hget] at li
    apply hc _ (List.mem_of_getElem? hget) F Q bad (f ∘ πm p) (hf.comp (permInj li.1))
    intro y hy
    obtain ⟨z,hz,ez⟩ := List.any_eq_true.mp (List.all_eq_true.mp (show
      v.all (fun y => (x::s).any (chk p y)) = true from li.2) _ hy)
    rw [R, ← image_image,renameD li.1 ez]
    rcases List.mem_cons.mp hz with rfl|mz
    · change R f z ∈ F; rw [e]; exact hu
    · exact ss _ mz

end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
