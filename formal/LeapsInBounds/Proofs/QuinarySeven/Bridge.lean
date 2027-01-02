module
public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-!
Elementary geometry of matchings. A set of different, pairwise meeting
transversals of two disjoint edges has size at most two. This is the
small K₂,₂ obstruction used below.
-/

abbrev Row := Fin 12
abbrev Edge := Finset Row
abbrev Family := Finset Edge
abbrev Pos := Fin 7

structure Matching (M : Family) : Prop where
  size : ∀ e ∈ M, e.card = 2
  dis : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem Matching.sub {A B : Family} (h : Matching A) (sub : B ⊆ A) : Matching B :=
  ⟨fun e he => h.size e (sub he),fun e he f hf => h.dis e (sub he) f (sub hf)⟩

def avoiding (M : Family) (d : Edge) := M.filter (fun e => Disjoint e d)
theorem avoiding_mem {M : Family} {e d : Edge} :
    e ∈ avoiding M d ↔ e ∈ M ∧ Disjoint e d := mem_filter

theorem Matching.avoid {M : Family} (h : Matching M) (d : Edge) :
    Matching (avoiding M d) := h.sub (filter_subset _ _)

theorem away_count {M : Family} (h : Matching M) (D : Edge) :
    M.card ≤ (avoiding M D).card + D.card := by
  classical
  let S := M.filter fun e => ¬Disjoint e D
  have hit : ∀ e ∈ S, ∃ r, r ∈ e ∧ r ∈ D := fun e he =>
    not_disjoint_iff.mp (mem_filter.mp he).2
  choose! f hf using hit
  have c : S.card ≤ D.card := by
    apply card_le_card_of_injOn f (fun e he => (hf e he).2)
    intro e he g hg eq
    by_contra ne
    exact disjoint_left.mp (h.dis e (mem_filter.mp he).1 g (mem_filter.mp hg).1 ne)
      (hf e he).1 (eq.symm ▸ (hf g hg).1)
  have t : (avoiding M D).card + S.card = M.card :=
    card_filter_add_card_filter_not (s := M) (fun e => Disjoint e D)
  omega

theorem pair_form {e : Edge} (h : e.card = 2) {x : Row} (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,Ne.symm hab,pair_comm _ _⟩

def Bridge (a b e : Edge) := e.card = 2 ∧ ¬Disjoint e a ∧ ¬Disjoint e b

private theorem bridge_endpoints {a b e : Edge} (dis : Disjoint a b) (h : Bridge a b e) :
    ∃ x ∈ a, ∃ y ∈ b, e = {x,y} := by
  obtain ⟨x,hx,hxa⟩ := not_disjoint_iff.mp h.2.1
  obtain ⟨y,hy,hyb⟩ := not_disjoint_iff.mp h.2.2
  have ne : x ≠ y := fun t => disjoint_left.mp dis (t ▸ hxa) hyb
  have s : ({x,y} : Edge) ⊆ e := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    grind
  exact ⟨x,hxa,y,hyb,(eq_of_subset_of_card_le s (by simp [h.1,ne])).symm⟩

private theorem shared {a b : Edge} (dis : Disjoint a b)
    {x y u v : Row} (hx : x ∈ a) (hy : y ∈ b) (hu : u ∈ a) (hv : v ∈ b)
    (h : ¬Disjoint ({x,y} : Edge) {u,v}) : x = u ∨ y = v := by
  obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp h
  simp only [mem_insert,mem_singleton] at hr hr'
  have nv : x ≠ v := fun t => disjoint_left.mp dis (t ▸ hx) hv
  have nu : y ≠ u := fun t => disjoint_left.mp dis hu (t ▸ hy)
  grind

theorem bridge_limit {a b : Edge} (ha : a.card = 2) (hb : b.card = 2) (dis : Disjoint a b)
    {T : Family} (ht : ∀ e ∈ T, Bridge a b e)
    (cross : ∀ e ∈ T, ∀ f ∈ T, ¬Disjoint e f) : T.card ≤ 2 := by
  by_contra! gt
  obtain ⟨e,he,f,hf,g,hg,ef,eg,fg⟩ := two_lt_card.mp gt
  have c1 := cross e he f hf
  have c2 := cross e he g hg
  have c3 := cross f hf g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := bridge_endpoints dis (ht e he)
  obtain ⟨u,hu,v,hv,rfl⟩ := bridge_endpoints dis (ht f hf)
  obtain ⟨s,hs,t,ht',rfl⟩ := bridge_endpoints dis (ht g hg)
  have m1 := shared dis hx hy hu hv c1
  have m2 := shared dis hx hy hs ht' c2
  have m3 := shared dis hu hv hs ht' c3
  have l : x ≠ u → x ≠ s → u ≠ s → False := fun ne ne' ne'' =>
    (Nat.not_lt.mpr ha.le) (two_lt_card.mpr ⟨x,hx,u,hu,s,hs,ne,ne',ne''⟩)
  have r : y ≠ v → y ≠ t → v ≠ t → False := fun ne ne' ne'' =>
    (Nat.not_lt.mpr hb.le) (two_lt_card.mpr ⟨y,hy,v,hv,t,ht',ne,ne',ne''⟩)
  grind

def Cross (M N : Family) := ∀ e ∈ M, ∀ f ∈ N, ¬Disjoint e f

theorem Cross.symm {M N : Family} (h : Cross M N) : Cross N M :=
  fun a ha b hb e => h b hb a ha e.symm

theorem unequal {M N : Family} (hm : Matching M) (sz : 2 ≤ M.card) (cross : Cross M N)
    {e f : Edge} (he : e ∈ M) (hf : f ∈ N) : e ≠ f := by
  rintro rfl
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (M.erase e).card by rw [card_erase_of_mem he];omega)
  exact cross g (mem_erase.mp hg).2 e hf
    (hm.dis g (mem_erase.mp hg).2 e he (mem_erase.mp hg).1)

/-- Three two-edge matchings and one extra edge cannot all meet
across families. -/
theorem four_cross {A B C D : Family}
    (ma : Matching A) (mb : Matching B) (mc : Matching C) (md : Matching D)
    (la : 2 ≤ A.card) (lb : 2 ≤ B.card) (lc : 2 ≤ C.card) (ld : 1 ≤ D.card)
    (ab : Cross A B) (ac : Cross A C) (ad : Cross A D)
    (bc : Cross B C) (bd : Cross B D) (cd : Cross C D) : False := by
  obtain ⟨a,ha,a',ha',ne⟩ := one_lt_card.mp la
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨d,hd⟩ := card_pos.mp ld
  let T : Family := {b,c,d}
  have bridges : ∀ e ∈ T, Bridge a a' e := by
    intro e he
    simp only [T,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨mb.size _ hb,ab.symm _ hb _ ha,ab.symm _ hb _ ha'⟩
    · exact ⟨mc.size _ hc,ac.symm _ hc _ ha,ac.symm _ hc _ ha'⟩
    · exact ⟨md.size _ hd,ad.symm _ hd _ ha,ad.symm _ hd _ ha'⟩
  have self (e : Edge) (he : e ∈ T) : ¬Disjoint e e := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(bridges e he).1];decide)
    exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
  have meet : ∀ e ∈ T, ∀ f ∈ T, ¬Disjoint e f := by
    intro e he f hf
    by_cases eq : e = f
    · subst f; exact self _ he
    have b1 := bc _ hb _ hc
    have b2 := bd _ hb _ hd
    have c1 := cd _ hc _ hd
    have b1' := bc.symm _ hc _ hb
    have b2' := bd.symm _ hd _ hb
    have c1' := cd.symm _ hd _ hc
    simp only [T,mem_insert,mem_singleton] at he hf
    grind
  have cap := bridge_limit (ma.size _ ha) (ma.size _ ha') (ma.dis _ ha _ ha' ne) bridges meet
  have size : T.card = 3 := card_eq_three.mpr
    ⟨b,c,d,unequal mb lb bc hb hc,unequal mb lb bd hb hd,unequal mc lc cd hc hd,rfl⟩
  omega

end LeapsInBounds.Proofs.QuinarySeven
