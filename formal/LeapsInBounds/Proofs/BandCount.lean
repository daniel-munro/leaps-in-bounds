module
public import LeapsInBounds.Proofs.BandLegality

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Folding
set_option maxHeartbeats 4000000

def keep {m n p : ℕ} (a : Fin m × Fin (n+1)) : Fin m × Fin (n+p+1) :=
  (a.1,⟨a.2.val, by have := a.2.isLt; omega⟩)

theorem keep_parent {m n p : ℕ} (a : Fin m × Fin (n+1)) :
    bandParent (keep (p:=p) a)=a := by
  apply Prod.ext
  · rfl
  apply Fin.ext
  change min a.2.val n = a.2.val
  exact min_eq_left (by have := a.2.isLt; omega)

theorem fineBand_keep_lt {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (a b : Fin m × Fin (n+1)) :
    (fineBand l u (keep a)).val < (fineBand l u (keep b)).val ↔ (l a).val < (l b).val := by
  rw [fineBand_lt]
  by_cases h : a=b
  · subst b; simp
  · unfold bandRaw
    rw [keep_parent, keep_parent]
    exact block_lt_iff (bandSlot_lt u _) (bandSlot_lt u _) (fun he => h (l.injective (Fin.ext he)))

theorem fineBand_base_recover {m n p : ℕ}
    {l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))} {u v : Pattern p}
    (h : fineBand l u = fineBand k v) : l=k := by
  have hlt : ∀ a b, (l a).val < (l b).val ↔ (k a).val < (k b).val := by
    intro a b
    rw [←fineBand_keep_lt l u a b, ←fineBand_keep_lt k v a b, h]
  let g : Fin (m*(n+1)) → Fin (m*(n+1)) := fun i => k (l.symm i)
  have hmono : StrictMono g := by
    intro i j hij
    exact (hlt (l.symm i) (l.symm j)).mp (by simpa)
  have gid := hmono.eq_id
  apply Equiv.ext
  intro a
  have hv := congrFun gid (l a)
  simpa [g] using hv.symm

def packet {m n p : ℕ} (hm : 0<m) (j : Fin (p+1)) : Fin m × Fin (n+p+1) :=
  (⟨0,hm⟩,⟨n+j.val, by have := j.isLt; omega⟩)

theorem fineBand_packet_lt {m n p : ℕ} (hm : 0<m)
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (a b : Fin (p+1)) :
    (fineBand l u (packet hm a)).val < (fineBand l u (packet hm b)).val ↔ pos u a < pos u b := by
  rw [fineBand_lt]
  have hp : bandParent (packet (n:=n) hm a) = bandParent (packet hm b) := by
    apply Prod.ext
    · rfl
    apply Fin.ext
    change min (n+a.val) n = min (n+b.val) n
    omega
  have ho (j : Fin (p+1)) : offset (packet (n:=n) hm j)=j := by
    apply Fin.ext
    change n+j.val-n=j.val
    omega
  have hslot (j : Fin (p+1)) : bandSlot u (packet (n:=n) hm j)=pos u j := by
    have hj : ¬(packet (n:=n) hm j).2.val<n := by change ¬n+j.val<n; omega
    have hr : (packet (n:=n) hm j).1.val%2=0 := rfl
    simp only [bandSlot,hj,hr,ite_false,ite_true,ho]
  unfold bandRaw
  rw [hp,hslot a,hslot b,Nat.add_lt_add_iff_left]

theorem fineBand_pattern_recover {m n p : ℕ} (hm : 0<m)
    {l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))} {u v : Pattern p}
    (h : fineBand l u = fineBand k v) : u=v := by
  have hlt (a b : Fin (p+1)) : pos u a < pos u b ↔ pos v a < pos v b := by
    rw [←fineBand_packet_lt hm l u a b, ←fineBand_packet_lt hm k v a b,h]
  have hfull (a b : Fin 1 × Fin (p+2)) :
      (u.val.val a).val < (u.val.val b).val ↔ (v.val.val a).val < (v.val.val b).val := by
    by_cases ha : a.2.val=0
    · have hae : a=origin 0 (p+1) := Prod.ext (Subsingleton.elim _ _) (Fin.ext ha)
      subst a
      rw [u.property,v.property]
      by_cases hb : b.2.val=0
      · have hbe : b=origin 0 (p+1) := Prod.ext (Subsingleton.elim _ _) (Fin.ext hb)
        subst b
        rw [u.property, v.property]
      · let j : Fin (p+1) := ⟨b.2.val-1, by have := b.2.isLt; omega⟩
        have hb' : b=aux j := Prod.ext (Subsingleton.elim _ _) (Fin.ext (by change b.2.val=b.2.val-1+1; omega))
        rw [hb']
        exact ⟨fun _ => pattern_pos v j, fun _ => pattern_pos u j⟩
    · let j : Fin (p+1) := ⟨a.2.val-1, by have := a.2.isLt; omega⟩
      have ha' : a=aux j := Prod.ext (Subsingleton.elim _ _) (Fin.ext (by change a.2.val=a.2.val-1+1; omega))
      by_cases hb : b.2.val=0
      · have hb' : b=origin 0 (p+1) := Prod.ext (Subsingleton.elim _ _) (Fin.ext hb)
        rw [hb',u.property,v.property]
        omega
      · let z : Fin (p+1) := ⟨b.2.val-1, by have := b.2.isLt; omega⟩
        have hb' : b=aux z := Prod.ext (Subsingleton.elim _ _) (Fin.ext (by change b.2.val=b.2.val-1+1; omega))
        rw [ha', hb', ←pos_succ u j, ←pos_succ u z, ←pos_succ v j, ←pos_succ v z,
          Nat.add_lt_add_iff_right,Nat.add_lt_add_iff_right]
        exact hlt j z
  let g : Fin (1*(p+2)) → Fin (1*(p+2)) := fun i => v.val.val (u.val.val.symm i)
  have hmono : StrictMono g := by
    intro i j hij
    exact (hfull (u.val.val.symm i) (u.val.val.symm j)).mp (by simpa)
  have gid := hmono.eq_id
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have hv := congrFun gid (u.val.val a)
  simpa [g] using hv.symm

theorem fineBand_rooted {m n p : ℕ} (hn : 0<n)
    (l : Rooted (origin m n)) (u : Pattern p) :
    (fineBand l.val.val u (origin m (n+p))).val=0 := by
  let a : Fin (m+1) × Fin (n+p+1) := origin m (n+p)
  have hparent : bandParent a = origin m n := by
    apply Prod.ext
    · rfl
    apply Fin.ext
    change min 0 n = 0; omega
  have hraw : bandRaw l.val.val u a=0 := by
    unfold bandRaw
    rw [hparent,l.property]
    simp [bandSlot,a,origin,hn]
  by_contra hz
  let b := (fineBand l.val.val u).symm (0 : Fin ((m+1)*(n+p+1)))
  have hlt : (fineBand l.val.val u b).val < (fineBand l.val.val u a).val := by
    simp only [b,Equiv.apply_symm_apply]
    change 0 < (fineBand l.val.val u a).val
    exact Nat.pos_of_ne_zero hz
  have hbad := (fineBand_lt l.val.val u b a).mp hlt
  rw [hraw] at hbad
  omega

noncomputable def rootedBand {m n p : ℕ} (hn : 0<n)
    (q : Rooted (origin m n) × Pattern p) :
    Rooted (origin m (n+p)) :=
  ⟨⟨fineBand q.1.val.val q.2, fineBand_folding q.1.val.property q.2⟩,
    fineBand_rooted hn q.1 q.2⟩

theorem rootedBand_injective {m n p : ℕ} (hn : 0<n) :
    Function.Injective (rootedBand (m:=m) (n:=n) (p:=p) hn) := by
  intro q r h
  have hh : fineBand q.1.val.val q.2 = fineBand r.1.val.val r.2 :=
    congrArg (fun x : Rooted (origin m (n+p)) => x.val.val) h
  exact Prod.ext (Subtype.ext (Subtype.ext (fineBand_base_recover hh)))
    (fineBand_pattern_recover (Nat.zero_lt_succ m) hh)

instance finiteFold (m n : ℕ) : Finite (Fold m n) := by
  unfold Fold
  infer_instance

instance finiteRooted {m n : ℕ} (a : Fin m × Fin n) : Finite (Rooted a) := by
  unfold Rooted
  infer_instance

theorem count_rooted_band (m n p : ℕ) (hn : 0<n) :
    Nat.card (Rooted (origin m n)) * Nat.card (Pattern p) ≤
      Nat.card (Rooted (origin m (n+p))) := by
  have h := Nat.card_le_card_of_injective (rootedBand (m:=m) (p:=p) hn)
      (rootedBand_injective hn)
  rw [Nat.card_prod] at h
  exact h

/-- Cross-multiplied, normalized one-ended lower bound (no division). -/
theorem count_boundary_band (m n p : ℕ) (hn : 0<n) :
    (n+p+1) * count (m+1) (n+1) * count 1 (p+2) ≤
      (n+1) * (p+2) * count (m+1) (n+p+1) := by
  have h := count_rooted_band m n p hn
  rw [count_rooted (origin m n),count_rooted (origin 0 (p+1)),
    count_rooted (origin m (n+p))]
  change _ ≤ _
  simp only [Nat.zero_add, Nat.one_mul]
  have hmul := Nat.mul_le_mul_left ((m+1)*(n+p+1)*(n+1)*(p+2)) h
  simp only [Pattern, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at hmul ⊢
  exact hmul

end LeapsInBounds.Proofs.BoundaryBand
