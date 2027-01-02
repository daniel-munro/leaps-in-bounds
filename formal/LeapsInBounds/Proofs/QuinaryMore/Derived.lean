module
public import LeapsInBounds.Proofs.QuinaryMore.Moves
public import LeapsInBounds.Proofs.QuinaryMore.Full
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 7200000

open LeapsInBounds.Proofs.QuinarySeven (Quad Alpha fromQuad toQuad CanFill
  uncovered score score_sum decode_encode hole_small)

/-! The three reductions act successively. Each fixes the earlier
columns up to symbol permutations. The last column is arbitrary. -/
def Plan (p q : ℕ) (accept : ℕ → Prop) : Prop :=
  ∀ x ∈ words, ∃ y, accept y ∧ ∃ r : Equiv.Perm Place, Pass r p p ∧ Pass r q q ∧ Pass r x y
def Third (p q : ℕ) := Plan p q (fun s => check p q s = true)
def Second (p : ℕ) := Plan p 0 (Third p)
def First := Plan 0 0 Second

theorem plan_of_path {p q : ℕ} {A : List ℕ} (p0 : Path p q A)
    {accept : ℕ → Prop} (valid : ∀ x ∈ A, accept x) : Plan p q accept := by
  intro x hx
  obtain ⟨y,hy,yr⟩ := p0 _ hx
  exact ⟨y,valid y hy,yr⟩

/-! Route the first three columns by permutations of the seven marked
rows and the alphabet in each coordinate. Relabel the last column.
The packing checks then guarantee seven holes for six unmarked rows. -/

theorem impossible (first : First) {D : Finset Row} {v : Row → Quad} (size : D.card = 7)
    (mix : Mixed D v) : False := by
  let h : D ≃ Place := equivFinOfCardEq size
  let g : Fin 4 → Place → Alpha := fun j i => v (h.symm i) j
  have full (j : Fin 4) : Function.Surjective (g j) := by
    intro a
    obtain ⟨r,hr,ha⟩ := full_column size mix j a
    exact ⟨h ⟨r,hr⟩,by simp [g,ha]⟩
  obtain ⟨x,hx,px⟩ := normalized _ (full 0)
  obtain ⟨p,second,r,_,_,rr⟩ := first x hx
  have pp := rr _ px
  obtain ⟨y,hy,py⟩ := normalized _ ((full 1).comp r.surjective)
  obtain ⟨q,third,j,pj,_,qj⟩ := second y hy
  have pq := pj _ pp
  have qq := qj _ py
  let rj := j.trans r
  obtain ⟨z,hz,pz⟩ := normalized _ ((full 2).comp rj.surjective)
  obtain ⟨s,cert,k,pk,qk,sk⟩ := third z hz
  let all := k.trans rj
  obtain ⟨e₀,h₀⟩ := pk _ pq
  obtain ⟨e₁,h₁⟩ := qk _ qq
  obtain ⟨e₂,h₂⟩ := sk _ pz
  obtain ⟨t,ht,e₃,h₃⟩ := normalized _ ((full 3).comp all.surjective)
  let row : Place → Row := fun i => (h.symm (all i)).val
  have hits : ∀ r ∈ D, ∃ i, row i = r := by
    intro a ha
    exact ⟨all.symm (h ⟨a,ha⟩),by simp [row]⟩
  let L : Fin 4 → Equiv.Perm Alpha := ![e₀,e₁,e₂,e₃]
  let f (r : Row) := fromQuad (fun j => L j (v r j))
  have val (i : Place) : f (row i) = word p q s t i.val := by
    change (e₀ ((((g 0 ∘ r) ∘ j) ∘ k) i)).val + 5*(e₁ ((((g 1 ∘ r) ∘ j) ∘ k) i)).val +
      25*(e₂ (((g 2 ∘ rj) ∘ k) i)).val + 125*(e₃ ((g 3 ∘ all) i)).val = _
    rw [h₀,h₁,h₂,h₃]
    rfl
  have active (r : Row) (hr : r ∈ D) : f r ∈ rows p q s t := by
    obtain ⟨i,rfl⟩ := hits _ hr
    rw [val]
    fin_cases i <;> simp [rows]
  let P := Dᶜ.toList.map f
  have len : P.length = 6 := by
    simp [P,card_compl,size,Row]
  have fill : CanFill (uncovered (rows p q s t)) P := by
    intro x hx
    let y : Quad := fun j => (L j).symm (toQuad x j)
    obtain ⟨r,hr⟩ := mix y
    have sc : score x (f r) = ∑ j, if v r j = y j then 1 else 0 := by
      rw [score_sum]
      apply sum_congr rfl
      intro j _
      simp only [f,decode_encode,y]
      have e : toQuad x j = L j (v r j) ↔ v r j = (L j).symm (toQuad x j) := by
        rw [← (L j).apply_eq_iff_eq (x := v r j) (y := (L j).symm (toQuad x j)),
          Equiv.apply_symm_apply,eq_comm]
      simp only [e]
    rw [← sc] at hr
    by_cases m : r ∈ D
    · have hlt := hole_small hx (active r m)
      simp only [grant,m,↓reduceIte] at hr
      omega
    · simp only [grant,m,↓reduceIte,Nat.add_zero] at hr
      exact ⟨f r,List.mem_map_of_mem (mem_toList.mpr (mem_compl.mpr m)),hr⟩
  exact check_sound cert ht len fill


end LeapsInBounds.Proofs.QuinaryMore
