module
public import LeapsInBounds.Proofs.BookRamseyClasses.Link
@[expose] public section
open Finset LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamseyClasses
structure Prm where
  m : ℕ
  n : ℕ
  M : ℕ
  k : ℕ
  lo1 : ℕ
  hi1 : ℕ
  lo2 : ℕ
  hi2 : ℕ
  root : Bool
def Prm.lo (p : Prm) (b : Bool) : ℕ := bif b then p.lo1 else p.lo2
def Prm.hi (p : Prm) (b : Bool) : ℕ := bif b then p.hi1 else p.hi2
structure Good (p : Prm) (V : Type*) [Fintype V] [DecidableEq V] (c : V → Bool)
    (adj : V → V → Bool) : Prop where
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false
  card : Fintype.card V = p.M
  trues : (univ.filter fun x => c x = true).card = p.k
  degHi : ∀ x, (p.root && c x).toNat + (univ.filter fun y => adj x y = true).card ≤ p.hi (c x)
  degLo : ∀ x, p.lo (c x) ≤ (p.root && c x).toNat + (univ.filter fun y => adj x y = true).card
  rootRed : p.root = true → ∀ x, c x = true →
    (univ.filter fun y => c y = true ∧ adj x y = true).card + 1 ≤ p.m
  rootBlue : p.root = true → ∀ x, c x = false →
    (univ.filter fun y => y ≠ x ∧ c y = false ∧ adj x y = false).card + 1 ≤ p.n
  red : ∀ x y, adj x y = true →
    (univ.filter fun z => adj x z = true ∧ adj y z = true).card
      + (p.root && c x && c y).toNat + 1 ≤ p.m
  blue : ∀ x y, x ≠ y → adj x y = false →
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false).card
      + (p.root && !c x && !c y).toNat + 1 ≤ p.n
inductive Con where
  | deg (u : ℕ)
  | mindeg (u : ℕ)
  | rootred (u : ℕ)
  | rootblue (u : ℕ)
  | red (u w : ℕ)
  | blue (u w : ℕ)
def colS (sig u : ℕ) : Bool := !sig.testBit (pos u u)
def adjS (sig u x : ℕ) : Bool := sig.testBit (pos u x)
def colE (t e : ℕ) : Bool := !e.testBit t
def adjE (e j : ℕ) : Bool := e.testBit j
def cnt (t : ℕ) (q : ℕ → Bool) : ℕ := ((List.range t).filter q).length
theorem cnt_eq (t : ℕ) (q : ℕ → Bool) : cnt t q = (univ.filter fun x : Fin t => q x = true).card := by
  have base : List.range t = (List.finRange t).map Fin.val := List.map_coe_finRange_eq_range.symm
  rw [cnt, base, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange t).filter _)]
  congr 1
  ext i
  simp
def Con.ok (p : Prm) (t sig : ℕ) : Con → Bool
  | .deg u => decide (u < t)
  | .mindeg u => decide (u < t)
  | .rootred u => p.root && decide (u < t) && colS sig u
  | .rootblue u => p.root && decide (u < t) && !colS sig u
  | .red u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && adjS sig u w
  | .blue u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && !adjS sig u w
def Con.cap (p : Prm) (t sig : ℕ) : Con → ℤ
  | .deg u => (p.hi (colS sig u) : ℤ) - (p.root && colS sig u).toNat
      - cnt t (fun x => decide (x ≠ u) && adjS sig u x)
  | .mindeg u => (p.root && colS sig u).toNat + cnt t (fun x => decide (x ≠ u) && adjS sig u x)
      - (p.lo (colS sig u) : ℤ)
  | .rootred u => (p.m : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && adjS sig u x && colS sig x)
  | .rootblue u => (p.n : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x)
  | .red u w => (p.m : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x)
      - (p.root && colS sig u && colS sig w).toNat
  | .blue u w => (p.n : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x)
      - (p.root && !colS sig u && !colS sig w).toNat
def Con.sel (t e : ℕ) : Con → Bool
  | .deg u => adjE e u
  | .mindeg u => adjE e u
  | .rootred u => colE t e && adjE e u
  | .rootblue u => !colE t e && !adjE e u
  | .red u w => adjE e u && adjE e w
  | .blue u w => !adjE e u && !adjE e w
def Con.sign : Con → ℤ
  | .mindeg _ => 1
  | _ => -1
def Con.vec (p : Prm) (t sig : ℕ) (g : Con) : Vec := fun i =>
  if i = 0 then g.cap p t sig else if g.sel t (i - 1) then g.sign else 0
def basis (e : ℕ) : Vec := fun i => if i = e then 1 else 0
inductive Item where
  | lin (y e : ℕ) (g : Con)
  | prod (y : ℕ) (g h : Con)
  | gap (y : ℕ) (a0 : ℤ) (a : List ℤ)
  | sos (y : ℕ) (v : List ℤ)
  | size (y : ℤ) (e : ℕ)
  | grp (g : Con) (w : List (ℕ × ℕ)) (h : List (ℕ × Con))
def sizeVec (p : Prm) (t sig : ℕ) : Vec := fun i =>
  if i = 0 then (p.k : ℤ) - cnt t (fun x => colS sig x)
  else if colE t (i - 1) then -1 else 0
def listVec (a0 : ℤ) (a : List ℤ) : Vec := fun i => if i = 0 then a0 else a.getD (i - 1) 0
def combo (l : List (ℕ × Vec)) : Vec := fun i => (l.map fun q => (q.1 : ℤ) * q.2 i).sum
def grpRight (p : Prm) (t sig : ℕ) (w : List (ℕ × ℕ)) (h : List (ℕ × Con)) : List (ℕ × Vec) :=
  w.map (fun q => (q.1, basis q.2)) ++
    (h.filter fun q => q.2.ok p t sig).map fun q => (q.1, q.2.vec p t sig)
def Item.tri (p : Prm) (t sig : ℕ) : Item → Tri
  | .lin y e g => if g.ok p t sig then ⟨y, basis e, g.vec p t sig⟩ else ⟨0, basis 0, basis 0⟩
  | .prod y g h =>
    if g.ok p t sig && h.ok p t sig then ⟨y, g.vec p t sig, h.vec p t sig⟩
    else ⟨0, basis 0, basis 0⟩
  | .gap y a0 a => ⟨y, listVec a0 a, listVec (a0 - 1) a⟩
  | .sos y v => ⟨y, listVec 0 v, listVec 0 v⟩
  | .size y e => ⟨y, sizeVec p t sig, basis e⟩
  | .grp g w h =>
    if g.ok p t sig then ⟨1, g.vec p t sig, combo (grpRight p t sig w h)⟩
    else ⟨0, basis 0, basis 0⟩
abbrev Items := ℕ → ℕ → List Item
def mkCase (p : Prm) (items : Items) (bnd : List ℤ) (salt : ℕ) : Case :=
  ⟨p.M, p.k, fun t s => (items t s).map (Item.tri p t s), bnd, salt⟩
section
variable {V : Type*} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}
theorem form_basis_nonneg (e : ℕ) {t : ℕ} (ψ : Fin t → V) : 0 ≤ form c adj (basis e) ψ := by
  refine add_nonneg ?_ (sum_nonneg fun w _ => ?_)
  · unfold basis; split <;> decide
  · unfold basis; split <;> decide
theorem form_sum_zero {t : ℕ} (ψ : Fin t → V) :
    form c adj (combo []) ψ = 0 := by
  simp [form, combo]
theorem form_combo_nonneg (l : List (ℕ × Vec)) {t : ℕ} (ψ : Fin t → V)
    (h : ∀ q ∈ l, 0 ≤ form c adj q.2 ψ) : 0 ≤ form c adj (combo l) ψ := by
  induction l with
  | nil => rw [form_sum_zero]
  | cons q l ih =>
    have e : form c adj (combo (q :: l)) ψ
        = (q.1 : ℤ) * form c adj q.2 ψ + form c adj (combo l) ψ := by
      unfold form combo
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (h q (List.mem_cons_self ..)))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem form_ind (cap s : ℤ) (q : ℕ → Bool) {t : ℕ} (ψ : Fin t → V) :
    form c adj (fun i => if i = 0 then cap else if q (i - 1) then s else 0) ψ
      = cap + s * ((out ψ).filter fun w => q (blk c adj ψ w) = true).card := by
  unfold form
  simp only [ite_eq_left, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ite_false]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
theorem card_split {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] :
    (univ.filter q).card = (univ.filter fun x => q (ψ x)).card + ((out ψ).filter q).card := by
  have e : (univ.filter fun x => q (ψ x)).card = ((univ.image ψ).filter q).card := by
    rw [filter_image, card_image_of_injective _ hψ]
  have d : (out ψ).filter q = univ.filter q \ (univ.image ψ).filter q := by
    ext w
    simp only [out, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [e, d, add_comm, card_sdiff_add_card_eq_card (filter_subset_filter _ (subset_univ _))]
variable {p : Prm} (G : Good p V c adj)
include G
theorem adj_blk {t : ℕ} (ψ : Fin t → V) (w : V) {u : ℕ} (hu : u < t) :
    adj (ψ ⟨u, hu⟩) w = adjE (blk c adj ψ w) u := by
  rw [adjE, testBit_blk c adj ψ w ⟨u, hu⟩, G.symm]
omit G in
theorem col_blk {t : ℕ} (ψ : Fin t → V) (w : V) : c w = colE t (blk c adj ψ w) := by
  rw [colE, testBit_blk_self, Bool.not_not]
theorem col_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u : ℕ}
    (hu : u < t) : c (ψ ⟨u, hu⟩) = colS sig u := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨u, hu⟩
  rw [ite_eq_left rfl, h] at this
  simp only at this
  rw [colS, this, Bool.not_not]
theorem adj_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u x : ℕ}
    (hu : u < t) (hx : x < t) (ne : x ≠ u) : adj (ψ ⟨u, hu⟩) (ψ ⟨x, hx⟩) = adjS sig u x := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨x, hx⟩
  rw [ite_eq_right (by simp [Fin.ext_iff, Ne.symm ne]), h] at this
  simp only at this
  rw [adjS, this]
theorem count_type {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] (r : ℕ → Bool) (h : ∀ x : Fin t, q (ψ x) ↔ r x = true) :
    (univ.filter q).card = cnt t r + ((out ψ).filter q).card := by
  rw [card_split hψ q, cnt_eq]
  congr 2
  exact filter_congr fun x _ => h x
theorem con_nonneg {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) (g : Con) (ok : g.ok p t sig = true) :
    0 ≤ form c adj (g.vec p t sig) ψ := by
  unfold Con.vec
  rw [form_ind (c := c) (adj := adj) (g.cap p t sig) g.sign (fun e => g.sel t e) ψ]
  have nbr : ∀ u (hu : u < t), (univ.filter fun y => adj (ψ ⟨u, hu⟩) y = true).card
      = cnt t (fun x => decide (x ≠ u) && adjS sig u x)
        + ((out ψ).filter fun y => adj (ψ ⟨u, hu⟩) y = true).card := fun u hu =>
    count_type G hψ _ _ fun x => by
      by_cases e : (x : ℕ) = u
      · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
        simp [this, G.irrefl, e]
      · have := adj_type G ψ h hu x.isLt e
        simp [e, this]
  cases g with
  | deg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.deg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degHi (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, nbr u ok] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | mindeg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.mindeg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degLo (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, nbr u ok] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | rootred u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hr, hu⟩, hc⟩ := ok
    have tot := count_type G hψ (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true)
      (fun x => decide (x ≠ u) && adjS sig u x && colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          simp [e, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootred u) = true)
        = (out ψ).filter (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true) :=
      filter_congr fun w _ => by
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true]
    have hd := G.rootRed hr (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | rootblue u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨hr, hu⟩, hc⟩ := ok
    have tot := count_type G hψ
      (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false)
      (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          have ne : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
          simp [e, ne, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootblue u) = true)
        = (out ψ).filter (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false) :=
      filter_congr fun w hw => by
        have ne : w ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hw) _ q.symm
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [ne]
    have hd := G.rootBlue hr (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | red u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type G hψ
      (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, G.irrefl, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        simp [e, f, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.red u w) = true)
        = (out ψ).filter (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true) :=
      filter_congr fun z _ => by
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true]
    have hd := G.red (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩)
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | blue u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type G hψ
      (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
        ∧ adj (ψ ⟨w, hw⟩) z = false)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        have n1 : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
        have n2 : ψ x ≠ ψ ⟨w, hw⟩ := fun q => f (congrArg Fin.val (hψ q))
        simp [e, f, n1, n2, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.blue u w) = true)
        = (out ψ).filter (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
            ∧ adj (ψ ⟨w, hw⟩) z = false) :=
      filter_congr fun z hz => by
        have n1 : z ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hz) _ q.symm
        have n2 : z ≠ ψ ⟨w, hw⟩ := fun q => (mem_out.mp hz) _ q.symm
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [n1, n2]
    have ne : ψ ⟨u, hu⟩ ≠ ψ ⟨w, hw⟩ := fun q => huw (congrArg Fin.val (hψ q))
    have hd := G.blue (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩) ne
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
theorem size_zero {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) : form c adj (sizeVec p t sig) ψ = 0 := by
  unfold sizeVec
  rw [form_ind (c := c) (adj := adj) _ (-1) (fun e => colE t e) ψ]
  have tot := count_type G hψ (fun y => c y = true) (fun x => colS sig x)
    (fun x => by rw [col_type G ψ h x.isLt])
  have out_eq : (out ψ).filter (fun w => colE t (blk c adj ψ w) = true)
      = (out ψ).filter (fun y => c y = true) :=
    filter_congr fun w _ => by rw [← col_blk (c := c) (adj := adj) ψ w]
  have r := G.trues
  rw [tot] at r
  rw [out_eq]
  omega
theorem item_nonneg {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) (it : Item) :
    0 ≤ (it.tri p t sig).y * form c adj (it.tri p t sig).a ψ
      * form c adj (it.tri p t sig).b ψ := by
  have con := fun g ok => con_nonneg G hψ h g ok
  cases it with
  | lin y e g =>
    by_cases ok : g.ok p t sig = true
    · simp only [Item.tri, ok, ite_true]
      exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (form_basis_nonneg e ψ)) (con g ok)
    · simp [Item.tri, ok]
  | prod y g g' =>
    by_cases ok : (g.ok p t sig && g'.ok p t sig) = true
    · simp only [Item.tri, ok, ite_true]
      rw [Bool.and_eq_true] at ok
      exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (con g ok.1)) (con g' ok.2)
    · simp only [Item.tri, ok]
      simp
  | gap y a0 a =>
    simp only [Item.tri]
    have e : form c adj (listVec (a0 - 1) a) ψ = form c adj (listVec a0 a) ψ - 1 := by
      unfold form listVec
      simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring
    rw [e, mul_assoc]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    generalize form c adj (listVec a0 a) ψ = L
    rcases le_or_gt L 0 with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos l (by omega)
    · exact mul_nonneg (by omega) (by omega)
  | sos y v =>
    simp only [Item.tri]
    rw [mul_assoc]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)
  | size y e =>
    simp only [Item.tri]
    rw [size_zero G hψ h, mul_zero, zero_mul]
  | grp g w hs =>
    by_cases ok : g.ok p t sig = true
    · simp only [Item.tri, ok, ite_true, one_mul]
      refine mul_nonneg (con g ok) (form_combo_nonneg _ ψ fun q hq => ?_)
      unfold grpRight at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        exact form_basis_nonneg _ ψ
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact con a.2 (List.mem_filter.mp ha).2
    · simp [Item.tri, ok]
end
theorem no_good {V : Type} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}
    {z : ℕ} {p : Prm} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase p items bnd salt)) (G : Good p V c adj) : False := by
  refine h V c adj G.symm G.card G.trues fun t _ ψ hψ q hq => ?_
  obtain ⟨it, _, rfl⟩ := List.mem_map.mp hq
  exact item_nonneg G hψ rfl it
end LeapsInBounds.Proofs.BookRamseyClasses
