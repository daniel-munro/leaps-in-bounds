module
public import LeapsInBounds.Proofs.TripleSix.Views
public import LeapsInBounds.Proofs.TripleSix.Move
public import LeapsInBounds.Proofs.TripleSix.Tally


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

/-- Blocks containing y but not x. -/
def leftOver (B : Family) (x y : Point) := (fan B y).filter fun b => x ∉ b

theorem leftOver_card (B : Family) (x y : Point) :
    (leftOver B x y).card + degreePair B y x = degree B y := by
  have e := card_filter_add_card_filter_not (s := fan B y) (fun b => x ∈ b)
  rw [add_comm]
  unfold degreePair leftOver degree
  have t : ((fan B y).filter fun b => x ∈ b) = B.filter (fun b => y ∈ b ∧ x ∈ b) := by
    rw [fan,filter_filter]
  rw [← t]
  exact e

def extra {B x D} (A : Star B x D) : Finset ℕ :=
  (B.filter (x ∉ ·)).image (blockID A.toFrame)

theorem extra_card {B x D} (A : Star B x D) (card : B.card = 20)
    (dx : degree B x = 9) : (extra A).card ≤ 11 := by
  have e := card_filter_add_card_filter_not (s := B) (x ∈ ·)
  change degree B x + (B.filter (x ∉ ·)).card = _ at e
  exact card_image_le.trans (by omega)

theorem change_pair {x y z : Point} (xy : x ≠ y) (hx : z = x)
    (A : View x y) (C : View y z) :
    ∃ f : Equiv.Perm (Fin 11), ∀ i, A.pt i = C.pt (f i) := by
  subst z
  exact change_view xy A C

section
variable {B : Family} {x y : Point} {D D' a b : ℕ} {j t : Fin 12}

theorem induced {A : Star B x D} {C : Star B y D'}
    {g : Valid D j.val a} {g' : Valid D' t.val b}
    {f : Equiv.Perm (Fin 11)} (hf : ∀ i, (g.view A).pt i = (g'.view C).pt (f i))
    {p : ℕ} (hp : Respects f p 11) (n : Fin 9) (hn : n.val < width (flavor b)) :
    restricted (g.view A) (C.row (g'.line n)) = mapped p (basisWord b) n.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,restricted,recordBits_eq,mapped,recordBits_eq]
  by_cases hi : i < 11
  · let r : Fin 11 := ⟨i,hi⟩
    have e : at4 p i = (f r).val := (hp r).trans (ite_eq_left hi)
    rw [show eleven i = r from Fin.ext (Nat.mod_eq_of_lt hi),hf r,e,
        g'.basis_bit C hn (f r),decide_eq_true_eq]
  · simp [hi]

theorem witness_option {A : Star B x D} {C : Star B y D'}
    {g : Valid D j.val a} {g' : Valid D' t.val b} (hx : C.pt t = x)
    {f : Equiv.Perm (Fin 11)} (hf : ∀ i, (g.view A).pt i = (g'.view C).pt (f i))
    {p r : ℕ} (hp : Respects f p 11) (ok : ∀ v < width (flavor b),
      (incidence (flavor b) (mapped p (basisWord b) v)).testBit r = true) :
    (leftOver B x y).image (restricted (g.view A)) ⊆ optionsBlock (flavor b) r := by
  intro u hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  obtain ⟨i,rfl⟩ := C.rows.all _ h1
  obtain ⟨n,rfl⟩ := (Finite.injective_iff_surjective.mp g'.line_inj) i
  have priv : C.pt t ∉ C.row (g'.line n) := by rw [hx];exact h2
  have hn := (g'.when_private C n).mp priv
  apply mem_filter.mpr
  constructor
  · exact mem_range.mpr (record_small _ 11)
  · rw [induced hf hp n hn]
    exact ok _ hn

def Realizes (E : Finset ℕ) (j a r : ℕ) : Prop :=
  (allChoices (flavor a)).testBit r = true ∧
  ∀ s < 4096, Nat.testBit s j = true →
    ((incidence (flavor a) (strip a s)).testBit r = true ↔ s ∈ E)

theorem extension (maps : MapsOK) (counts : CountsOK) (A : Star B x D) (C : Star B y D')
    (g : Valid D j.val a) (g' : Valid D' t.val b)
    (hy : A.pt j = y) (hx : C.pt t = x) (dy : degree B y = 9) :
    ∃ r, Realizes (extra A) j.val a r := by
  have xy : x ≠ A.pt j := (A.skip j).symm
  subst y
  obtain ⟨f,hf⟩ := change_pair xy hx (g.view A) (g'.view C)
  have ma := matched A C g g' rfl hx hf
  have eq := equal_type g.k g'.k ma
  rw [eq] at ma
  obtain ⟨p,r,hp,hr,ok⟩ := maps _ g'.k (basis b) (Nat.zero_le _) (by simpa using g'.b) f ma
  have subset := witness_option (A:=A) (C:=C) (g:=g) (g':=g') hx hf hp ok
  have card : (leftOver B x (A.pt j)).card = width (flavor b) := by
    have c := leftOver_card B x (A.pt j)
    have e := g'.total
    rw [portions C t,hx] at e
    omega
  have hit : Set.InjOn (restricted (g.view A)) (↑(leftOver B x (A.pt j))) := by
    intro u hu v hv h
    obtain ⟨ua,ub⟩ := mem_filter.mp hu
    obtain ⟨va,vb⟩ := mem_filter.mp hv
    exact restricted_inj _ xy ub vb (mem_filter.mp ua).2 (mem_filter.mp va).2 h
  have E := eq_of_subset_of_card_le subset
    (by rw [card_image_of_injOn hit,card];exact block_limit g'.k counts r)
  refine ⟨r, ?_, ?_⟩
  · rw [eq];exact hr
  intro s hs hsj
  rw [eq]
  constructor
  · intro hn
    have he : strip a s ∈ optionsBlock (flavor b) r :=
      mem_filter.mpr ⟨mem_range.mpr (record_small _ 11),hn⟩
    rw [← E] at he
    obtain ⟨u,hu,eu⟩ := mem_image.mp he
    obtain ⟨ua,ub⟩ := mem_filter.mp hu
    obtain ⟨uc,ud⟩ := mem_filter.mp ua
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨uc,ub⟩,?_⟩
    apply strip_inj g (record_small _ 12) hs ((id_bit _ _ j).mpr ud) hsj
    exact (strip_id A g u).trans eu
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨ua,ub⟩ := mem_filter.mp hu
    have c : u ∈ leftOver B x (A.pt j) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨ua,(id_bit _ _ j).mp hsj⟩,ub⟩
    rw [strip_id A g]
    exact (mem_filter.mp (subset (mem_image_of_mem _ c))).2

end

theorem get_option (cat : CompleteCatalogue) (tags : AllMarked) (maps : MapsOK)
    (counts : CountsOK) {B : Family} (h : IsCovering 13 6 3 B) {x i} (hi : i < 107)
    (A : Star B x (diagram i)) (j : Fin 12) (act : active i j.val = true)
    (dy : degree B (A.pt j) = 9) : ∃ r, Realizes (extra A) j.val (tagOf i j.val) r := by
  obtain ⟨l,hl,⟨C⟩⟩ := listed cat h dy
  obtain ⟨t,ht⟩ := C.find (A.skip j).symm
  have u := of_decide_eq_true act
  have w : 4 ≤ wt (plate (diagram l) t.val) := by
    rw [portions C t,ht,degreePair_comm,← portions A j]
    exact u
  exact extension maps counts A C (checked_mark (tags _ hi) j.isLt u)
    (checked_mark (tags _ hl) t.isLt w) rfl ht dy
