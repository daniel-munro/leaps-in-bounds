module
public import LeapsInBounds.Proofs.CoveringDesignLinks
public import Mathlib.Data.Finset.Powerset

/-!
# Intersecting triples of seven rows

The allowed supports are a subset of the 35 triples. At a fork, either the
specified triple is absent, or all triples disjoint from it are absent.
A leaf records one of five restrictions on the remaining family. These
restrictions need only be sufficient, so maximality is never assumed.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignSeven
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
abbrev I := Fin 7
abbrev Col := Finset I
abbrev Sets := Finset Col

def cost (U : Sets) (a : Col) := (U.filter (· ⊆ a)).card
def planeTest (U : Sets) : Prop :=
  U.card ≤ 7 ∧ ∀ a ∈ (univ : Col).powerset, 4 ≤ a.card →
    2 * cost U a + 4 ≤ 7 * (a.card - 3)
def sparseTest (U : Sets) (p : Col) : Prop :=
  p.card = 3 ∧ U.card ≤ 6 ∧ ∀ a ∈ (univ : Col).powerset, 4 ≤ a.card →
    cost U a + 3 * (p ∩ a).card ≤ 1 + 8 * (a.card - 3)


/-- For four rows of which two are marked, at least one of the four
triples uses both marks. With three marked rows every triple does. -/
theorem sparse_bound {U : Sets} {p : Col} (sz : p.card = 3) (few : U.card ≤ 6)
    (good : ∀ x ∈ U, x.card = 3 ∧ (p ∩ x).card ≤ 1) : sparseTest U p := by
  refine ⟨sz,few,?_⟩
  intro a _ big
  have limit : cost U a ≤ 6 := (card_filter_le _ _).trans few
  have hi := (card_le_card (inter_subset_left (s₁ := p) (s₂ := a))).trans_eq sz
  by_cases done : cost U a + 3 * (p ∩ a).card ≤ 1 + 8 * (a.card - 3)
  · exact done
  have four : a.card = 4 := by omega
  let Q := U.filter (· ⊆ a)
  have goodQ (x) (hx : x ∈ Q) : x ⊆ a ∧ x.card = 3 ∧ (p ∩ x).card ≤ 1 :=
    ⟨(mem_filter.mp hx).2,good x (mem_filter.mp hx).1⟩
  have has : Q.Nonempty := card_pos.mp (show 0 < cost U a by omega)
  obtain ⟨x,hx⟩ := has
  obtain ⟨sub,three,one⟩ := goodQ _ hx
  have l := card_union_add_card_inter (p ∩ a) x
  have t := (card_le_card (union_subset (inter_subset_right (s₁ := p)) sub)).trans_eq four
  rw [inter_assoc,inter_eq_right.mpr sub] at l
  have two : (p ∩ a).card = 2 := by omega
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card (show p.card < a.card by omega)
  have ss : Q ⊆ a.powersetCard 3 := by
    intro z hz; exact mem_powersetCard.mpr ⟨(goodQ _ hz).1,(goodQ _ hz).2.1⟩
  have ne : Q ≠ a.powersetCard 3 := by
    intro eq
    have z : a.erase y ∈ Q := by
      rw [eq]
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hy,four]⟩
    have h : p ∩ a ⊆ p ∩ a.erase y := by
      intro i hi
      obtain ⟨hp,ha⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨hp,mem_erase.mpr ⟨by rintro rfl; contradiction,ha⟩⟩
    have := (card_le_card h).trans (goodQ _ z).2.2
    omega
  have lt := card_lt_card (show Q ⊂ a.powersetCard 3 from ⟨ss,fun h => ne (Subset.antisymm ss h)⟩)
  rw [card_powersetCard,four,show Nat.choose 4 3 = 4 by decide] at lt
  change cost U a < 4 at lt
  omega

inductive Shape (F : Sets) : Prop
  | thin (i : I) (a : Col) (h : ∀ x ∈ F, i ∈ x → x = a)
  | miss (i : I) (a b : Col) (near : 2 ≤ (a ∩ b).card)
      (h : ∀ x ∈ F, i ∉ x → x = a ∨ x = b)
  | four (p : Col) (sz : p.card = 4) (h : ∀ x ∈ F, (p ∩ x).card ≤ 1)
  | plane (U : Sets) (sub : F ⊆ U) (ok : planeTest U)
  | sparse (p : Col) (U : Sets) (h : ∀ x ∈ F, (p ∩ x).card ≤ 1 ∧ (0 < (p ∩ x).card → x ∈ U))
      (ok : sparseTest U p)

def decode (n : ℕ) : Col := univ.filter fun i => n.testBit i.val
def codes : Finset ℕ :=
  {7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,
    76,81,82,84,88,97,98,100,104,112}
def options (m : ℕ) := (codes.filter fun j => m.testBit j).image decode
def keep (j : ℕ) := ∑ i ∈ codes, if j &&& i = 0 then 0 else 2^i
def allBits := 2^128 - 1
def without (j : ℕ) := allBits ^^^ (2^j)
theorem complete : options allBits = (univ : Col).powersetCard 3 := by decide +kernel

inductive Tree where
  | fork (j : ℕ) (no yes : Tree)
  | leaf (n : ℕ)

/-- Each preorder record occupies 24 bits. A fork stores a triple and the
length of its left subtree. A leaf stores a tag and the witnesses to try. -/
def unpack : ℕ → ℕ → Tree
  | 0, _ => .leaf 0
  | n+1, z =>
    let w := z % 16777216
    if w % 8 = 5 then
      .fork (w / 8 % 128) (unpack n (z >>> 24)) (unpack n (z >>> (24*(1+w/1024))))
    else .leaf w

def allow (m : ℕ) := codes.filter fun j => m.testBit j

def cert (m w : ℕ) : Prop :=
  let i : I := ⟨w / 8 % 8 % 7, by omega⟩
  let a := w / 64 % 128
  let b := w / 8192
  let p := decode (w / 8)
  match w % 8 with
  | 0 => ∀ j ∈ codes, m.testBit j = true → j.testBit i.val = true → j = a
  | 1 => 2 ≤ (decode a ∩ decode b).card ∧
         ∀ j ∈ codes, m.testBit j = true → j.testBit i.val ≠ true → j = a ∨ j = b
  | 2 => p.card = 4 ∧ ∀ j ∈ codes, m.testBit j = true → (p ∩ decode j).card ≤ 1
  | 3 => planeTest (options m)
  | _ => (∀ j ∈ codes, m.testBit j = true → (p ∩ decode j).card ≤ 1) ∧ p.card = 3 ∧
    ((allow m).filter fun j => 0 < (p ∩ decode j).card).card ≤ 6

instance (m w : ℕ) : Decidable (cert m w) := by
  unfold cert
  dsimp only
  split <;> (try unfold planeTest) <;> infer_instance

def check : Tree → ℕ → Bool
  | .leaf w, m => decide (cert m w)
  | .fork j l r, m => check l (m &&& without j) && check r (m &&& keep j)

theorem leaf_sound {F : Sets} {m : ℕ} (sub : F ⊆ options m) {w : ℕ} (h : cert m w) : Shape F := by
  let i : I := ⟨w / 8 % 8 % 7, by omega⟩
  let a := w / 64 % 128
  let b := w / 8192
  let p := decode (w / 8)
  unfold cert at h
  dsimp only at h
  split at h
  · apply Shape.thin i (decode a)
    intro x hx hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hx)
    exact congrArg decode (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  · apply Shape.miss i (decode a) (decode b) h.1
    intro x hx hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hx)
    exact (h.2 j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))).imp (congrArg decode) (congrArg decode)
  · apply Shape.four p h.1
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hx)
    exact h.2 j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  · exact .plane _ sub h
  · let U := (allow m).filter fun j => 0 < (p ∩ decode j).card
    apply Shape.sparse p (U.image decode)
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hx)
      exact ⟨h.1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2,
        fun pos => mem_image_of_mem _ (mem_filter.mpr ⟨hj,pos⟩)⟩
    · apply sparse_bound h.2.1 (card_image_le.trans h.2.2)
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hc,hm⟩ := mem_filter.mp (mem_filter.mp hj).1
      exact ⟨(by decide +kernel : ∀ j ∈ codes, (decode j).card = 3) j hc, h.1 j hc hm⟩

theorem sound {F : Sets} (meet : ∀ a ∈ F, ∀ b ∈ F, (a ∩ b).Nonempty)
    (t : Tree) (m : ℕ) (h : check t m = true) (sub : F ⊆ options m) : Shape F := by
  induction t generalizing m with
  | leaf w => exact leaf_sound sub (of_decide_eq_true h)
  | fork j l r il ir =>
    rw [check,Bool.and_eq_true] at h
    by_cases hj : j ∈ codes ∧ decode j ∈ F
    · apply ir _ h.2
      intro b hb
      obtain ⟨i,hi,eq⟩ := mem_image.mp (sub hb)
      obtain ⟨hc,hm⟩ := mem_filter.mp hi
      have good : ∀ u ∈ codes, ∀ v ∈ codes, (decode u ∩ decode v).Nonempty →
          (keep u).testBit v = true := by decide +kernel
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hc,?_⟩,eq⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hm,good j hj.1 i hc (meet _ hj.2 _ (eq.symm ▸ hb))⟩
    · apply il _ h.1
      intro b hb
      obtain ⟨i,hi,eq⟩ := mem_image.mp (sub hb)
      obtain ⟨hc,hm⟩ := mem_filter.mp hi
      have ne : j ≠ i := by rintro rfl; exact hj ⟨hc,eq.symm ▸ hb⟩
      have sm : i < 128 := (by decide : ∀ u ∈ codes, u < 128) i hc
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hc,?_⟩,eq⟩
      rw [without, allBits, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow,
        Nat.testBit_two_pow_sub_one]
      simp [ne,sm,show m.testBit i = true from hm]

end LeapsInBounds.Proofs.CoveringDesignSeven
