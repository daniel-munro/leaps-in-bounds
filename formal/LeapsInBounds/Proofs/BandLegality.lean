module
public import LeapsInBounds.Proofs.PatternBand

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases rankEquiv rankEquiv_lt rankEquiv_cross)
set_option maxHeartbeats 5000000

theorem bandParent_row {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (bandParent x).1.val = x.1.val := rfl
theorem bandParent_col {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (bandParent x).2.val = min x.2.val n := rfl
theorem bandParent_col_left {m n p : ℕ} (x : Fin m × Fin (n+p+1)) (h : x.2.val≤n) :
    (bandParent x).2.val = x.2.val := by exact min_eq_left h
theorem bandParent_col_right {m n p : ℕ} (x : Fin m × Fin (n+p+1)) (h : n≤x.2.val) :
    (bandParent x).2.val = n := by exact min_eq_right h
theorem level_ne {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    {a b : Fin m × Fin (n+p+1)} (h : bandParent a ≠ bandParent b) :
    (l (bandParent a)).val ≠ (l (bandParent b)).val := by
  intro hh; exact h (l.injective (Fin.ext hh))

theorem vertical_band {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) (hl : IsFolding l) (a b c d : Fin m × Fin (n+p+1))
    (hab : b.1.val = a.1.val+1) (habc : b.2 = a.2)
    (hcd : d.1.val = c.1.val+1) (hcdc : d.2 = c.2)
    (hpar : a.1.val % 2 = c.1.val % 2) :
    ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
  have hpb : (bandParent b).2 = (bandParent a).2 := Fin.ext (by simp [bandParent_col,habc])
  have hpd : (bandParent d).2 = (bandParent c).2 := Fin.ext (by simp [bandParent_col,hcdc])
  have hab' : (bandParent b).1.val = (bandParent a).1.val+1 := hab
  have hcd' : (bandParent d).1.val = (bandParent c).1.val+1 := hcd
  have hnab : bandParent a ≠ bandParent b := by
    intro h
    have he := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
    change a.1.val=b.1.val at he
    omega
  have hncd : bandParent c ≠ bandParent d := by
    intro h
    have he := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
    change c.1.val=d.1.val at he
    omega
  by_cases heq : bandParent a = bandParent c
  · have hrac : a.1.val = c.1.val := congrArg (fun x => x.1.val) heq
    have hcac : min a.2.val n = min c.2.val n := congrArg (fun x => x.2.val) heq
    have heq' : bandParent b = bandParent d := by
      apply Prod.ext
      · exact Fin.ext (by change b.1.val=d.1.val; omega)
      · exact hpb.trans (by rw [heq]; exact hpd.symm)
    by_cases hbnd : n ≤ a.2.val
    · have hbnd' : n ≤ c.2.val := by
        rw [min_eq_right hbnd] at hcac
        by_contra h
        rw [min_eq_left (show c.2.val≤n by omega)] at hcac
        omega
      have hs1 := bandSlot_complement u a b hab habc hbnd
      have hs2 := bandSlot_complement u c d hcd hcdc hbnd'
      unfold bandRaw
      rw [←heq, ←heq']
      exact cross_nesting (bandSlot_lt u a) (bandSlot_lt u b) (bandSlot_lt u c)
        (bandSlot_lt u d) (level_ne l hnab) hs1 hs2
    · have hla : a.2.val < n := by omega
      have hlc : c.2.val < n := by
        rw [min_eq_left (show a.2.val≤n by omega)] at hcac
        by_contra h
        rw [min_eq_right (show n≤c.2.val by omega)] at hcac
        omega
      have hcolac : a.2 = c.2 := Fin.ext (by
        rw [min_eq_left (show a.2.val≤n by omega), min_eq_left (show c.2.val≤n by omega)] at hcac
        exact hcac)
      have hac : a=c := Prod.ext (Fin.ext hrac) hcolac
      have hbd : b=d := Prod.ext (Fin.ext (by omega)) (habc.trans (hcolac.trans hcdc.symm))
      rw [hac,hbd,cross_cases]
      omega
  · have hnad : bandParent a ≠ bandParent d := by
      intro h
      have he := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
      change a.1.val=d.1.val at he
      omega
    have hnbc : bandParent b ≠ bandParent c := by
      intro h
      have he := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
      change b.1.val=c.1.val at he
      omega
    have hnbd : bandParent b ≠ bandParent d := by
      intro h
      apply heq
      apply Prod.ext
      · apply Fin.ext
        have he := congrArg (fun x => x.1.val) h
        change b.1.val=d.1.val at he
        change a.1.val=c.1.val
        omega
      · exact hpb.symm.trans ((congrArg Prod.snd h).trans hpd)
    unfold bandRaw
    rw [cross_blocks (bandSlot_lt u a) (bandSlot_lt u b) (bandSlot_lt u c) (bandSlot_lt u d)
      (level_ne l hnab) (level_ne l heq) (level_ne l hnad) (level_ne l hnbc)
      (level_ne l hnbd) (level_ne l hncd)]
    exact hl.1 (bandParent a) (bandParent b) (bandParent c) (bandParent d)
      hab' hpb hcd' hpd hpar

theorem internal_parent {m n p : ℕ} {a b : Fin m × Fin (n+p+1)}
    (ha : n≤a.2.val) (hab : b.2.val=a.2.val+1) (hr : b.1=a.1) :
    bandParent a = bandParent b := by
  refine Prod.ext ?_ ?_
  · exact hr.symm
  apply Fin.ext
  rw [bandParent_col_right a ha, bandParent_col_right b (by omega)]

theorem exterior_noncross {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) (hl : IsFolding l) (a b c d : Fin m × Fin (n+p+1))
    (hab : b.2.val = a.2.val+1) (habr : b.1 = a.1)
    (hcd : d.2.val = c.2.val+1) (hcdr : d.1 = c.1)
    (hpar : a.2.val % 2 = c.2.val % 2) (ha : a.2.val<n) (hc : c.2.val<n) :
    ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
  have hpa := bandParent_col_left a (by omega)
  have hpb := bandParent_col_left b (by omega)
  have hpc := bandParent_col_left c (by omega)
  have hpd := bandParent_col_left d (by omega)
  have hab' : (bandParent b).2.val = (bandParent a).2.val+1 := by omega
  have hcd' : (bandParent d).2.val = (bandParent c).2.val+1 := by omega
  have hpar' : (bandParent a).2.val % 2 = (bandParent c).2.val % 2 := by omega
  have hprb : (bandParent b).1 = (bandParent a).1 := habr
  have hprd : (bandParent d).1 = (bandParent c).1 := hcdr
  have hnab : bandParent a ≠ bandParent b := by
    intro h
    have he := congrArg (fun x => x.2.val) h
    omega
  have hncd : bandParent c ≠ bandParent d := by
    intro h
    have he := congrArg (fun x => x.2.val) h
    omega
  by_cases heq : bandParent a = bandParent c
  · have hrow : a.1 = c.1 := congrArg (fun x : Fin m × Fin (n+1) => x.1) heq
    have hc0 := congrArg (fun x => x.2.val) heq
    have hcol : a.2 = c.2 := Fin.ext (by omega)
    have hac : a=c := Prod.ext hrow hcol
    have hbd : b=d := Prod.ext (habr.trans (hrow.trans hcdr.symm)) (Fin.ext (by omega))
    rw [hac,hbd,cross_cases]; omega
  · have hnad : bandParent a ≠ bandParent d := by
      intro h
      have h' := congrArg (fun x => x.2.val) h
      omega
    have hnbc : bandParent b ≠ bandParent c := by
      intro h
      have h' := congrArg (fun x => x.2.val) h
      omega
    have hnbd : bandParent b ≠ bandParent d := by
      intro h
      apply heq
      apply Prod.ext
      · exact hprb.symm.trans ((congrArg Prod.fst h).trans hprd)
      · have h' := congrArg (fun x => x.2.val) h
        exact Fin.ext (by omega)
    unfold bandRaw
    rw [cross_blocks (bandSlot_lt u a) (bandSlot_lt u b) (bandSlot_lt u c) (bandSlot_lt u d)
      (level_ne l hnab) (level_ne l heq) (level_ne l hnad)
      (level_ne l hnbc) (level_ne l hnbd) (level_ne l hncd)]
    exact hl.2 (bandParent a) (bandParent b) (bandParent c) (bandParent d)
      hab' hprb hcd' hprd hpar'

theorem interiors_noncross {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (a b c d : Fin m × Fin (n+p+1))
    (hab : b.2.val = a.2.val+1) (hr : b.1=a.1)
    (hcd : d.2.val = c.2.val+1) (hs : d.1=c.1)
    (hpar : a.2.val%2=c.2.val%2) (ha : n≤a.2.val) (hc : n≤c.2.val) :
    ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
  have habp := internal_parent ha hab hr
  have hcdp := internal_parent hc hcd hs
  unfold bandRaw
  rw [←habp, ←hcdp]
  by_cases h : bandParent a = bandParent c
  · rw [←h, cross_local]
    have hrow : a.1 = c.1 := congrArg (fun x : Fin m × Fin (n+1) => x.1) h
    have hp := pattern_noncross u (offset a) (offset b) (offset c) (offset d)
      (by change b.2.val-n=a.2.val-n+1; omega)
      (by change d.2.val-n=c.2.val-n+1; omega)
      (by change (a.2.val-n)%2=(c.2.val-n)%2; omega)
    simp only [bandSlot, not_lt_of_ge ha, not_lt_of_ge hc, show ¬b.2.val<n by omega,
      show ¬d.2.val<n by omega, ite_false, hr, hs, hrow]
    split
    · exact hp
    · change ¬Cross (p+1-1-pos u (offset a)) (p+1-1-pos u (offset b))
        (p+1-1-pos u (offset c)) (p+1-1-pos u (offset d))
      rw [cross_reflect (pos_lt u _) (pos_lt u _) (pos_lt u _) (pos_lt u _)]
      exact hp
  · exact cross_two_local (bandSlot_lt u a) (bandSlot_lt u b) (bandSlot_lt u c)
      (bandSlot_lt u d) (level_ne l h)

theorem interior_exterior_noncross {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (a b c d : Fin m × Fin (n+p+1))
    (hab : b.2.val=a.2.val+1) (hr : b.1=a.1)
    (hcd : d.2.val=c.2.val+1) (hs : d.1=c.1)
    (hpar : a.2.val%2=c.2.val%2) (ha : n≤a.2.val) (hc : c.2.val<n) :
    ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
  have habp := internal_parent ha hab hr
  have hpa := bandParent_col_right a ha
  have hpc := bandParent_col_left c (by omega)
  have hpd := bandParent_col_left d (by omega)
  have hnac : bandParent a ≠ bandParent c := by
    intro h
    have he := congrArg (fun x => x.2.val) h
    omega
  unfold bandRaw
  rw [←habp]
  by_cases had : bandParent a = bandParent d
  · rw [←had, cross_at_seam (bandSlot_lt u a) (bandSlot_lt u b)
      (bandSlot_lt u c) (bandSlot_lt u d) (level_ne l hnac)]
    have hd : d.2.val=n := by
      have hcol := congrArg (fun x => x.2.val) had
      omega
    have hrow : d.1=a.1 := (congrArg (fun x : Fin m × Fin (n+1) => x.1) had).symm
    have ho : offset d = (0 : Fin (p+1)) := Fin.ext (by change d.2.val-n=0; omega)
    have hex := pattern_exposed u (offset a) (offset b)
      (by change b.2.val-n=a.2.val-n+1; omega)
      (by change (a.2.val-n)%2=1; omega)
    simp only [bandSlot, not_lt_of_ge ha, show ¬b.2.val<n by omega,
      show ¬d.2.val<n by omega, ite_false, hr,hrow,ho]
    split
    · exact hex
    · have h0:=pos_lt u (offset a)
      have h1:=pos_lt u (offset b)
      have h2:=pos_lt u 0
      omega
  · exact cross_local_external (bandSlot_lt u a) (bandSlot_lt u b)
      (bandSlot_lt u c) (bandSlot_lt u d) (level_ne l hnac) (level_ne l had)

theorem horizontal_band {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) (hl : IsFolding l) (a b c d : Fin m × Fin (n+p+1))
    (hab : b.2.val=a.2.val+1) (hr : b.1=a.1)
    (hcd : d.2.val=c.2.val+1) (hs : d.1=c.1)
    (hpar : a.2.val%2=c.2.val%2) :
    ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
  by_cases ha : a.2.val<n <;> by_cases hc : c.2.val<n
  · exact exterior_noncross l u hl a b c d hab hr hcd hs hpar ha hc
  · rw [cross_swap]
    exact interior_exterior_noncross l u c d a b hcd hs hab hr hpar.symm
      (by omega) ha
  · exact interior_exterior_noncross l u a b c d hab hr hcd hs hpar
      (by omega) hc
  · exact interiors_noncross l u a b c d hab hr hcd hs hpar (by omega) (by omega)

theorem fineBand_lt {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (a b : Fin m × Fin (n+p+1)) :
    (fineBand l u a).val < (fineBand l u b).val ↔ bandRaw l u a < bandRaw l u b := by
  change (rankEquiv (bandRaw l u) (bandRaw_injective l u) a).val <
    (rankEquiv (bandRaw l u) (bandRaw_injective l u) b).val ↔ _
  exact rankEquiv_lt _ _ _ _

theorem fineBand_folding {m n p : ℕ} {l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))}
    (hl : IsFolding l) (u : Pattern p) : IsFolding (fineBand l u) := by
  constructor
  · intro a b c d hab hc hcd hcc hp
    change ¬ Cross (rankEquiv (bandRaw l u) (bandRaw_injective l u) a).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) b).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) c).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) d).val
    rw [rankEquiv_cross]
    exact vertical_band l u hl a b c d hab hc hcd hcc hp
  · intro a b c d hab hr hcd hrr hp
    change ¬ Cross (rankEquiv (bandRaw l u) (bandRaw_injective l u) a).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) b).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) c).val
      (rankEquiv (bandRaw l u) (bandRaw_injective l u) d).val
    rw [rankEquiv_cross]
    exact horizontal_band l u hl a b c d hab hr hcd hrr hp

end LeapsInBounds.Proofs.BoundaryBand
