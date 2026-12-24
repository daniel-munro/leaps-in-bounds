module
public import LeapsInBounds.Proofs.RootedGaps.Code

@[expose] public section
noncomputable section
open Finset
namespace Gaps
variable {k r m : ℕ} {g : Fin k → ℕ} {odd ban : Bool}
namespace Frame
variable (s : Frame r g) (c : Raw r)

/-- No closed interval can straddle a survivor. Every point of a slot is dead,
so both its mates belong to that very slot. -/
theorem slot_block (hk : c.keep = univ.image s.old) (i) : c.Block (s.Slot i) := by
  have live (j) : ¬ c.Dead (s.old j) := by
    rw [← Raw.mem_keep,hk]
    exact mem_image_of_mem _ (mem_univ _)
  have dead (x) (hx : s.Slot i x) : c.Dead x := by
    by_contra he
    have h := (c.mem_keep x).mpr he
    rw [hk] at h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact s.no_old hx j hj
  refine ⟨fun hx hz h h' => s.between hx hz h h',?_,?_⟩
  · exact fun x hx e => c.edge_alive e (dead x hx)
  · intro p x hx
    obtain ⟨X,h,hx'⟩ := dead x hx
    have hy := h.closed p x hx'
    constructor
    · by_contra! bad
      exact live i ⟨X,h,h.convex hy hx' bad (le_of_lt hx.1)⟩
    · by_contra! bad
      rcases lt_or_eq_of_le (show i.val+1 ≤ k from i.isLt) with hi | hi
      · let j : Fin k := ⟨i.val+1,hi⟩
        exact live j ⟨X,h,h.convex hx' hy (le_of_lt hx.2) bad⟩
      · rw [hi,s.stop] at bad
        exact (not_le_of_gt (c.P p x).isLt) bad

lemma factors (hc : c.Good m odd ban) (hk : c.keep = univ.image s.old) :
    ∃ (a : Raw k) (b : ∀ i, Pair (g i)), s.expand a b = c ∧ a.Reduced := by
  have mem (i) : s.old i ∈ c.keep := by rw [hk]; exact mem_image_of_mem _ (mem_univ _)
  have old (p i) : ∃ j, s.old j = c.P p (s.old i) := by
    have h := c.keep_mate hc.1 p (mem i)
    rw [hk] at h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    exact ⟨j,e⟩
  have new (i p x) : ∃ y, s.fresh i y = c.P p (s.fresh i x) :=
    s.in_slot ((s.slot_block c hk i).closed p _ (s.slot i x))
  let a : Raw k := ⟨univ.filter fun i => s.old i ∈ c.F,
    univ.filter fun i => s.old i ∈ c.L, fun p i => (old p i).choose⟩
  let b : ∀ i, Pair (g i) := fun i p x => (new i p x).choose
  have seteq (S : Finset (Fin r)) (h : ∀ x ∈ S, c.Edge x) :
      (univ.filter fun i => s.old i ∈ S).image s.old = S := by
    ext x
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hx
      have hm := (c.mem_keep x).mpr (c.edge_alive (h x hx))
      rw [hk] at hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      exact ⟨i,hx,rfl⟩
  have eq : s.expand a b = c := by
    refine Raw.ext (seteq _ fun _ h => .inl h) (seteq _ fun _ h => .inr h) ?_
    funext p x
    rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · rw [oldP]; exact (old p i).choose_spec
    · rw [newP]; exact (new i p u).choose_spec
  refine ⟨a,b,eq,?_⟩
  intro i hi
  have h := (s.old_dead a b i).2 hi
  rw [eq] at h
  exact (c.mem_keep _).mp (mem i) h

lemma expand_inj {a a' : Raw k} {b b' : ∀ i, Pair (g i)}
    (h : s.expand a b = s.expand a' b') : a = a' ∧ b = b' := by
  have hp := congrArg Raw.P h
  constructor
  · apply Raw.ext
    · ext i; rw [← s.oldF a b,h,s.oldF]
    · ext i; rw [← s.oldL a b,h,s.oldL]
    · funext p i
      apply s.strict.injective
      rw [← oldP,← s.oldP a' b',hp]
  · funext i p x
    apply (s.strictGap i).injective
    rw [← newP,← s.newP a' b',hp]

lemma expand_eq (t : Frame r g) (a : Raw k) (b : ∀ i, Pair (g i)) :
    s.expand a b = t.expand a b := by
  have o : s.old = t.old := funext fun i => Fin.ext (s.same t _ (le_of_lt i.isLt))
  have n : s.fresh = t.fresh := by
    funext i x
    apply Fin.ext
    simp only [fresh,s.same t _ (le_of_lt i.isLt)]
  apply Raw.ext
  · exact congrArg (fun u => a.F.image u) o
  · exact congrArg (fun u => a.L.image u) o
  · funext p x
    rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · rw [oldP,o,oldP]
    · rw [newP,n,newP]

end Frame

/-- No length restriction in this type except total size. Perfectness will
force every gap to have even cardinality. -/
abbrev GapsOf (k r : ℕ) :=
  Σ g : {g : Fin k → ℕ // k + ∑ i, g i = r}, ∀ i, Fill (g.val i)
abbrev Pieces (m : ℕ) (odd ban : Bool) (k r : ℕ) :=
  Core m odd ban k × GapsOf k r
abbrev Stratum (m : ℕ) (odd ban : Bool) (k r : ℕ) :=
  {c : Raw r // c.Good m odd ban ∧ c.keep.card = k}

def insertGaps (d : Pieces m odd ban k r) : Stratum m odd ban k r := by
  let s := Frame.build d.2.1.property
  let b := fun i => (d.2.2 i).val
  refine ⟨s.expand d.1.val b, (s.good_iff _ _).2 ⟨d.1.property.1, fun i => (d.2.2 i).property⟩,?_⟩
  rw [s.survivors _ _ d.1.property.2,card_image_of_injective _ s.strict.injective]
  simp

theorem insert_injective : Function.Injective (@insertGaps k r m odd ban) := by
  rintro ⟨⟨a,ha⟩,⟨⟨g,hg⟩,b⟩⟩ ⟨⟨a',ha'⟩,⟨⟨g',hg'⟩,b'⟩⟩ he
  have h := congrArg Subtype.val he
  let s := Frame.build hg
  let t := Frame.build hg'
  change s.expand a (fun i => (b i).val) = t.expand a' (fun i => (b' i).val) at h
  have hk := congrArg Raw.keep h
  rw [s.survivors _ _ ha.2,t.survivors _ _ ha'.2] at hk
  have ho : s.old = t.old := by
    apply (s.strict.range_inj_of_wellFoundedLT t.strict).mp
    simpa using congrArg (fun S : Finset (Fin r) => (S : Set (Fin r))) hk
  have eg := s.lengths t ho
  subst g'
  obtain ⟨ea,eb⟩ := s.expand_inj h
  have eb' : b = b' := funext fun i => Subtype.ext (congrFun eb i)
  subst a'; subst b'; rfl

theorem insert_surjective : Function.Surjective (@insertGaps k r m odd ban) := by
  rintro ⟨c,hc,hk⟩
  let e := c.keep.orderEmbOfFin hk
  have im : univ.image e = c.keep := image_orderEmbOfFin_univ _ _
  have ez : ∃ i, (e i).val = 0 := by
    obtain ⟨x,hx,hz⟩ := hc.2
    have h := (c.mem_keep x).2 (c.edge_alive (.inl hx))
    rw [← im] at h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,hz⟩
  obtain ⟨g,s,hs⟩ := Frame.ofOld e e.strictMono ez
  obtain ⟨a,b,h,ha⟩ := s.factors c hc (by rw [hs,im])
  have hab := (s.good_iff a b).mp (h.symm ▸ hc : (s.expand a b).Good m odd ban)
  refine ⟨⟨⟨a,hab.1,ha⟩,⟨⟨g,s.size⟩,fun i => ⟨b i,hab.2 i⟩⟩⟩,Subtype.ext ?_⟩
  exact ((Frame.build s.size).expand_eq s a b).trans h

/-- Inverse by unique preimage. The construction in insert_surjective uses
the increasing enumeration of the complement of all closed internal blocks. -/
def rootedGapEquiv : Pieces m odd ban k r ≃ Stratum m odd ban k r :=
  Equiv.ofBijective insertGaps ⟨insert_injective,insert_surjective⟩

def deleteGaps : Stratum m odd ban k r → Pieces m odd ban k r := rootedGapEquiv.symm

theorem delete_insert (d : Pieces m odd ban k r) : deleteGaps (insertGaps d) = d :=
  rootedGapEquiv.symm_apply_apply d
theorem insert_delete (c : Stratum m odd ban k r) : insertGaps (deleteGaps c) = c :=
  rootedGapEquiv.apply_symm_apply c

end Gaps
