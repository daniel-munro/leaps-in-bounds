module
public import LeapsInBounds.Proofs.BandOverlapCount

/-! The first row of an intersection of overlapping end-band images has
three ordered blocks of consecutive column labels L,C,R, or reverse
block order. The constituent row words need not themselves be monotone. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases)
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 3000000

theorem rowZeroPacket_convex {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (P : Fin (m+1) × Fin (n+p+1) → Prop)
    (hP : ∀ a, P a → a.1=0) (hs : Separated x.val.val.val P) :
    RankConvex (rowCanonical hm x.val.val).val P := by
  let f := rowCanonical hm x.val.val
  have hsf : Separated f.val P := (separated_normalize _ _ P).mpr hs
  intro a b c ha hb hac hcb
  by_contra hc
  let z := rowZeroOutside m (n+p) hm
  have hz : z.1≠0 := by
    intro he
    have hv := congrArg Fin.val he
    change 1=0 at hv
    omega
  have hnpz : ¬P z := fun he => hz (hP z he)
  have hbz := rowCanonical_first hm x.val.val (row_sep hm hn h x 0) b z (hP b hb) hz
  have hnc := hsf a b c z ha hb hc hnpz
  apply hnc
  rw [cross_cases]
  exact Or.inl ⟨hac,hcb,hbz⟩

theorem packet_right_convex {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    RankConvex (rowCanonical hm x.val.val).val (rightPacket (n:=n) (p:=p) 0) :=
  rowZeroPacket_convex hm hn h x _ (fun _ ha => ha.1) (both_right_sep hn x 0)

theorem packet_left_convex {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    RankConvex (rowCanonical hm x.val.val).val (leftPacket (n:=n) (p:=p) 0) :=
  rowZeroPacket_convex hm hn h x _ (fun _ ha => ha.1) (both_left_sep hn x 0)

theorem between_blocks {α : Type*} {N : ℕ} {f : α → Fin N} {P Q : α → Prop}
    (hP : RankConvex f P) (hQ : RankConvex f Q) (hi : Function.Injective f)
    (a b c : α) (haP : P a) (haQ : ¬Q a)
    (hbP : P b) (hbQ : Q b) (hcP : ¬P c) (hcQ : Q c) :
    ((f a).val<(f b).val ↔ (f a).val<(f c).val) ∧
    ((f b).val<(f c).val ↔ (f a).val<(f c).val) := by
  have hneab : (f a).val≠(f b).val := fun he => haQ ((hi (Fin.ext he)).symm ▸ hbQ)
  have hnebc : (f b).val≠(f c).val := fun he => hcP (hi (Fin.ext he) ▸ hbP)
  have hneac : (f a).val≠(f c).val := fun he => hcP (hi (Fin.ext he) ▸ haP)
  have h1 : ¬((f b).val < (f a).val ∧ (f a).val < (f c).val) :=
    fun he => haQ (hQ b c a hbQ hcQ he.1 he.2)
  have h2 : ¬((f c).val < (f a).val ∧ (f a).val < (f b).val) :=
    fun he => haQ (hQ c b a hcQ hbQ he.1 he.2)
  have h3 : ¬((f a).val < (f c).val ∧ (f c).val < (f b).val) :=
    fun he => hcP (hP a b c haP hbP he.1 he.2)
  have h4 : ¬((f b).val < (f c).val ∧ (f c).val < (f a).val) :=
    fun he => hcP (hP b a c hbP haP he.1 he.2)
  omega

theorem left_right_compare {α : Type*} {N : ℕ} {f : α → Fin N} {P Q : α → Prop}
    (hP : RankConvex f P) (hQ : RankConvex f Q) (hi : Function.Injective f)
    (a a' b b' : α) (ha : P a) (ha' : P a') (hna : ¬Q a')
    (hb : Q b) (hb' : Q b') (hnb : ¬P b) :
    (f a).val<(f b).val ↔ (f a').val<(f b').val := by
  have h1 := convex_compare hP a a' b ha ha' hnb hi
  have h2 := convex_compare hQ b b' a' hb hb' hna hi
  have hne1 : (f a').val≠(f b).val := fun he => hna ((hi (Fin.ext he)).symm ▸ hb)
  have hne2 : (f a').val≠(f b').val := fun he => hna ((hi (Fin.ext he)).symm ▸ hb')
  omega

def region {n p : ℕ} (a : Fin (n+p+1)) : ℕ :=
  if a.val<n then 0 else if a.val≤p then 1 else 2

theorem region_zero {n p : ℕ} (a : Fin (n+p+1)) : region (n:=n) a=0 ↔ a.val<n := by
  unfold region; split <;> (try split) <;> omega

theorem region_one {n p : ℕ} (a : Fin (n+p+1)) :
    region (n:=n) a=1 ↔ n≤a.val ∧ a.val≤p := by
  unfold region; split <;> (try split) <;> omega

theorem region_two {n p : ℕ} (h : n≤p) (a : Fin (n+p+1)) :
    region (n:=n) a=2 ↔ p<a.val := by
  unfold region; split <;> (try split) <;> omega

theorem region_le {n p : ℕ} (a : Fin (n+p+1)) : region (n:=n) a≤2 := by
  unfold region; split <;> (try split) <;> omega

def farRight (n p : ℕ) : Fin (n+p+1) := ⟨n+p,by omega⟩

/-- Relative order of row-zero cells from different regions is determined
by the relative order of the extreme column labels. -/
theorem rowRegion_order {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a b : Fin (n+p+1))
    (hab : region (n:=n) a < region (n:=n) b) :
    ((rowCanonical hm x.val.val).val (0,a)).val <
      ((rowCanonical hm x.val.val).val (0,b)).val ↔
    ((rowCanonical hm x.val.val).val (0,0)).val <
      ((rowCanonical hm x.val.val).val (0,farRight n p)).val := by
  let f := (rowCanonical hm x.val.val).val
  let P := leftPacket (n:=n) (p:=p) (0 : Fin (m+1))
  let Q := rightPacket (n:=n) (p:=p) (0 : Fin (m+1))
  have hP := packet_left_convex hm hn h x
  have hQ := packet_right_convex hm hn h x
  let l : Fin (m+1) × Fin (n+p+1) := (0,0)
  let r : Fin (m+1) × Fin (n+p+1) := (0,farRight n p)
  have hlP : P l := ⟨rfl,by change 0≤p; omega⟩
  have hnlQ : ¬Q l := by intro he; have hh := he.2; change n≤0 at hh; omega
  have hrQ : Q r := ⟨rfl,by change n≤n+p; omega⟩
  have hnrP : ¬P r := by intro he; have hh := he.2; change n+p≤p at hh; omega
  have ha2 := region_le (n:=n) a
  have hb2 := region_le (n:=n) b
  have hcases : (region (n:=n) a=0 ∧ region (n:=n) b=1) ∨
      (region (n:=n) a=0 ∧ region (n:=n) b=2) ∨
      (region (n:=n) a=1 ∧ region (n:=n) b=2) := by omega
  rcases hcases with (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩)
  · have ha' := (region_zero a).mp ha
    have hb' := (region_one b).mp hb
    have haP : P (0,a) := ⟨rfl,by change a.val≤p; omega⟩
    have hnaQ : ¬Q (0,a) := by intro he; exact (Nat.not_le_of_lt ha') he.2
    have hbP : P (0,b) := ⟨rfl,hb'.2⟩
    have hbQ : Q (0,b) := ⟨rfl,hb'.1⟩
    exact (between_blocks hP hQ f.injective (0,a) (0,b) r haP hnaQ hbP hbQ hnrP hrQ).1.trans
      (left_right_compare hP hQ f.injective (0,a) l r r haP hlP hnlQ hrQ hrQ hnrP)
  · have ha' := (region_zero a).mp ha
    have hb' := (region_two h b).mp hb
    have haP : P (0,a) := ⟨rfl,by change a.val≤p; omega⟩
    have hbQ : Q (0,b) := ⟨rfl,by change n≤b.val; omega⟩
    have hnbP : ¬P (0,b) := by intro he; exact (Nat.not_le_of_lt hb') he.2
    exact left_right_compare hP hQ f.injective (0,a) l (0,b) r haP hlP hnlQ hbQ hrQ hnbP
  · have ha' := (region_one a).mp ha
    have hb' := (region_two h b).mp hb
    have haP : P (0,a) := ⟨rfl,ha'.2⟩
    have haQ : Q (0,a) := ⟨rfl,ha'.1⟩
    have hbQ : Q (0,b) := ⟨rfl,by change n≤b.val; omega⟩
    have hnbP : ¬P (0,b) := by intro he; exact (Nat.not_le_of_lt hb') he.2
    exact (between_blocks hP hQ f.injective l (0,a) (0,b) hlP hnlQ haP haQ hnbP hbQ).2.trans
      (left_right_compare hP hQ f.injective l l (0,b) r hlP hlP hnlQ hbQ hrQ hnbP)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
