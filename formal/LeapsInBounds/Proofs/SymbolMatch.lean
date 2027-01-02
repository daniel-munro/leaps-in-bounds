module
public import LeapsInBounds.Proofs.SymbolMoves
import Mathlib.Tactic

/-!
The table reduces play to ordinary steps and two uses of the same
three-column lemma at different agreement levels.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.PairColumns.Matching
open Finset QaryCoveringGame QaryCoveringGreedy LeapsInBounds.CoveringCode
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem good (w : Words) (hw : Regular w) (t : ℕ) :
    ∀ (S : Indices) (m : Score) (d : ℕ), S.card = t → d + t = 10 →
      (∀ j, m j < 4) → inG matchTable 8 d (lev m) = true → Safe w S m := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro S m d hs hd hm hG
    by_cases ht : t = 0
    · have hempty := card_eq_zero.mp (hs.trans ht)
      exact ⟨fun _ => 0,fun j => by simpa [hempty] using hm j⟩
    have exception (e : ℕ) (he : e ≤ 1) (hed : d = stage e) (hr : lev m = rare e) :
        Safe w S m := by
      have hs' : 2 < S.card := by unfold stage at hed; omega
      obtain ⟨hrange,ha,hc⟩ := rareShape hm he hr
      rcases choosePairs hw hrange ha hc hs' with ⟨i,hi,x,y,B,hx,hy⟩ |
          ⟨i,hi,k,hk,hik,x,y,u,v,p,q,hxu,hyv⟩
      · obtain ⟨hz,hg⟩ := rareOne he
        have P := pair_part B hx hy
        obtain ⟨ha,hl⟩ := lev_step m hm (fun j => w j i) (w x i) (P.symm ▸ hz)
        rw [hr,P] at hl
        apply play (a := w x i) hi
        apply ih (t-1) (by omega) _ _ (d+1) (by rw [card_erase_of_mem hi,hs]) (by omega) ha
        rw [hl,hed]
        exact hg
      · obtain ⟨hz,hg⟩ := rareTwo he
        obtain ⟨B,hx,hy⟩ := p
        obtain ⟨B',hu,hv⟩ := q
        have P := pair_part B hx hy
        let m' := add w i (w x i) m
        obtain ⟨ha,hl⟩ := lev_step m hm (fun j => w j i) (w x i) (P.symm ▸ hz)
        change lev m' = _ at hl
        rw [hr,P] at hl
        have hu' : m' u = e := (untouched B (Ne.symm hxu) (by intro h; subst u; omega)).trans hu
        have hv' : m' v = e+1 := (untouched B (by intro h; subst v; omega) (Ne.symm hyv)).trans hv
        have Q := pair_part B' hu' hv'
        obtain ⟨ha',hl'⟩ := lev_step m' ha (fun j => w j k) (w u k) (Q.symm ▸ hz)
        rw [hl,Q] at hl'
        have hk' : k ∈ S.erase i := mem_erase.mpr ⟨Ne.symm hik,hk⟩
        apply play (a := w x i) hi
        apply play (a := w u k) hk'
        apply ih (t-2) (by omega) _ _ (d+2) ?_ (by omega) ha'
        · rw [hl',hed]
          exact hg
        · rw [card_erase_of_mem hk',card_erase_of_mem hi,hs]
          omega
    rcases matchState d (by omega) (lev m) (lev_sum m hm) hG with ⟨hd',h⟩ | ⟨hd',h⟩ | hok
    · exact exception 0 (by decide) hd' h
    · exact exception 1 (by decide) hd' h
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨a,hz,hg⟩ := ordinary hm (fun j => w j i) (fun a => (hw i a).ge) hok
      obtain ⟨ha,hl⟩ := lev_step m hm (fun j => w j i) a hz
      apply play (a := a) hi
      apply ih (t-1) (by omega) _ _ (d+1) (by rw [card_erase_of_mem hi,hs]) (by omega) ha
      rw [hl]
      exact hg

theorem avoid (w : Words) (hw : Regular w) : ¬ AvoidImpossible w := by
  intro h
  have start : lev (fun _ : Fin 8 => 0) = (8,0,0,0) := by simp [lev]
  obtain ⟨x,hx⟩ := good w hw 10 univ (fun _ => 0) 0 (by simp) rfl
    (fun _ => by decide) (by rw [start]; decide +kernel)
  apply h (Equiv.refl _) x
  intro j
  simpa [agr] using hx j

theorem lower_4_10_6 : LowerBound 4 10 6 9 := by
  classical
  intro C hC
  by_contra! hlt
  obtain ⟨c₀, hc₀, -⟩ := hC (fun _ => 0)
  let w := fun j : Fin 8 => C.toList.getD j.val c₀
  have rep : ∀ c ∈ C, ∃ r, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    have hlen : C.toList.length ≤ 8 := by rw [length_toList]; omega
    exact ⟨⟨i,by omega⟩,by simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, hci]⟩
  have cover : AvoidImpossible w := by
    intro e x hx
    obtain ⟨c,hc,hd⟩ := hC (fun i => x (e.symm i))
    obtain ⟨j,rfl⟩ := rep c hc
    have hj := hx j
    have hagr : agr x (fun i => w j (e i)) 10 =
        (univ.filter fun i : Fin 10 => x (e.symm i) = w j i).card := by
      unfold agr
      apply Finset.card_equiv e
      intro i
      simp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10)))
      (fun i => x (e.symm i) = w j i)
    rw [card_univ,Fintype.card_fin] at hsum
    change (univ.filter fun i : Fin 10 => ¬ x (e.symm i) = w j i).card ≤ 6 at hd
    omega
  have hmin := minimum w cover (by decide) first10_valid first10_ready
  exact avoid w (regular hmin) cover
end LeapsInBounds.Proofs.PairColumns.Matching
