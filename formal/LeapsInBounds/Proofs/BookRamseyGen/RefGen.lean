module

public import LeapsInBounds.Proofs.BookRamseyGen.Hist

/-!
# Book Ramsey cells: closing a histogram by refined classes (degree, row deficit)

The keys are given in groups `(degree, count, deficits)`. Every vertex's key is one of them (checked against the
admissible base states), the keys of one degree share the vertices of that degree, and the budget
`∑ rho = ∑ f(d)` holds. The size vectors satisfying these equations are enumerated (`refVecs`, a product of
bounded compositions filtered by the budget); each must occur in a table of vectors with checked certificates.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- A key group: a degree, the number of vertices of that degree, the row deficits `rs` of its keys, their budget
weights `ws = r - f(d)` and bounds `mn ≤ ws ≤ mx`. -/
structure KGroup where
  d : ℕ
  cnt : ℕ
  rs : List ℕ
  ws : List ℤ
  mn : ℤ
  mx : ℤ

def keysOf (KG : List KGroup) : List (ℕ × ℕ) := KG.flatMap (fun g => g.rs.map (fun r => (g.d, r)))

/-- Count vectors over one group with total `left`, pruned by `lo ≤ -(acc + rest of the group) ≤ hi`. -/
def enumG (mn mx lo hi : ℤ) : List ℤ → ℕ → ℤ → List (List ℕ)
  | [], left, _ => if left = 0 then [[]] else []
  | w :: ws, left, acc =>
      (List.range (left + 1)).flatMap (fun (k : ℕ) =>
        forceInt (acc + w * (k : ℤ)) (fun acc' => forceNat (left - k) (fun left' =>
          if acc' + mn * (left' : ℤ) + lo ≤ 0 ∧ 0 ≤ acc' + mx * (left' : ℤ) + hi then
            (enumG mn mx lo hi ws left' acc').map (k :: ·)
          else [])))

/-- All size vectors over the keys with the prescribed total per group and total budget `acc + ∑ w x = 0`;
`lo`, `hi` bound the contribution of the groups still to come. -/
def refVecs : List KGroup → ℤ → ℤ → ℤ → List (List ℕ)
  | [], acc, _, _ => if acc = 0 then [[]] else []
  | g :: rest, acc, lo, hi =>
      forceInt (lo - g.mn * (g.cnt : ℤ)) (fun lo' => forceInt (hi - g.mx * (g.cnt : ℤ)) (fun hi' =>
        (enumG g.mn g.mx lo' hi' g.ws g.cnt acc).flatMap (fun c =>
          forceInt (acc + dot c g.ws) (fun acc' => (refVecs rest acc' lo' hi').map (c ++ ·)))))

omit [Cell] in
theorem sum_ge_bound {α : Type} (M : ℤ) (k : α → ℕ) (f : α → ℤ) (ds : List α) (hM : ∀ d ∈ ds, M ≤ f d) :
    M * (((ds.map k).sum : ℕ) : ℤ) ≤ (ds.map (fun d => f d * (k d : ℤ))).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h1 := ih (fun d hd => hM d (List.mem_cons_of_mem _ hd))
    have h2 : M * (k d : ℤ) ≤ f d * (k d : ℤ) :=
      mul_le_mul_of_nonneg_right (hM d List.mem_cons_self) (Int.natCast_nonneg _)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

omit [Cell] in
theorem enumG_complete {α : Type} (mn mx lo hi : ℤ) (k : α → ℕ) (f : α → ℤ) :
    ∀ (ds : List α) (left : ℕ) (acc : ℤ), (∀ d ∈ ds, mn ≤ f d ∧ f d ≤ mx) → (ds.map k).sum = left →
      acc + (ds.map (fun d => f d * (k d : ℤ))).sum + lo ≤ 0 →
      0 ≤ acc + (ds.map (fun d => f d * (k d : ℤ))).sum + hi → ds.map k ∈ enumG mn mx lo hi (ds.map f) left acc
  | [], left, acc, _, hs, _, _ => by
    simp only [List.map_nil, List.sum_nil] at hs
    subst hs; simp [enumG]
  | d :: ds, left, acc, hM, hs, h1, h2 => by
    simp only [List.map_cons, List.sum_cons] at hs h1 h2
    simp only [List.map_cons, enumG, forceInt_eq, forceNat_eq, List.mem_flatMap, List.mem_range]
    have hM' : ∀ d ∈ ds, mn ≤ f d ∧ f d ≤ mx := fun d hd => hM d (List.mem_cons_of_mem _ hd)
    have hup := sum_le_bound mx k f ds (fun d hd => (hM' d hd).2)
    have hlo := sum_ge_bound mn k f ds (fun d hd => (hM' d hd).1)
    have hsub : left - k d = (ds.map k).sum := by omega
    refine ⟨k d, by omega, ?_⟩
    rw [ite_eq_left (by rw [hsub]; constructor <;> linarith)]
    exact List.mem_map.mpr ⟨_, enumG_complete mn mx lo hi k f ds _ _ hM' hsub.symm (by linarith) (by linarith), rfl⟩

/-- The budget weight of the key `(d, r)`. -/
def wOf (d r : ℕ) : ℤ := (r : ℤ) - fN d

/-- A group is consistent with the size function `x`. -/
def gOK (x : ℕ × ℕ → ℕ) (g : KGroup) : Prop :=
  g.ws = g.rs.map (wOf g.d) ∧ (∀ w ∈ g.ws, g.mn ≤ w ∧ w ≤ g.mx) ∧
    (g.rs.map (fun r => x (g.d, r))).sum = g.cnt

/-- The budget contribution of a group. -/
def gSum (x : ℕ × ℕ → ℕ) (g : KGroup) : ℤ := (g.rs.map (fun r => wOf g.d r * (x (g.d, r) : ℤ))).sum

theorem g_bounds (x : ℕ × ℕ → ℕ) (g : KGroup) (h : gOK x g) :
    g.mn * (g.cnt : ℤ) ≤ gSum x g ∧ gSum x g ≤ g.mx * (g.cnt : ℤ) := by
  obtain ⟨hws, hb, hsum⟩ := h
  have hb' : ∀ r ∈ g.rs, g.mn ≤ wOf g.d r ∧ wOf g.d r ≤ g.mx :=
    fun r hr => hb _ (by rw [hws]; exact List.mem_map_of_mem hr)
  have h1 := sum_ge_bound g.mn (fun r => x (g.d, r)) (wOf g.d) g.rs (fun r hr => (hb' r hr).1)
  have h2 := sum_le_bound g.mx (fun r => x (g.d, r)) (wOf g.d) g.rs (fun r hr => (hb' r hr).2)
  rw [hsum] at h1 h2
  exact ⟨h1, h2⟩

theorem rest_bounds (x : ℕ × ℕ → ℕ) : ∀ (KG : List KGroup), (∀ g ∈ KG, gOK x g) →
    (KG.map (fun g => g.mn * (g.cnt : ℤ))).sum ≤ (KG.map (gSum x)).sum ∧
      (KG.map (gSum x)).sum ≤ (KG.map (fun g => g.mx * (g.cnt : ℤ))).sum
  | [], _ => by simp
  | g :: rest, h => by
    have a := g_bounds x g (h g List.mem_cons_self)
    have b := rest_bounds x rest (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_cons, List.sum_cons]
    constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem refVecs_complete (x : ℕ × ℕ → ℕ) : ∀ (KG : List KGroup) (acc lo hi : ℤ), (∀ g ∈ KG, gOK x g) →
    lo = (KG.map (fun g => g.mn * (g.cnt : ℤ))).sum → hi = (KG.map (fun g => g.mx * (g.cnt : ℤ))).sum →
    acc + (KG.map (gSum x)).sum = 0 → (keysOf KG).map x ∈ refVecs KG acc lo hi
  | [], acc, lo, hi, _, _, _, h0 => by
    simp only [List.map_nil, List.sum_nil, add_zero] at h0
    simp [keysOf, refVecs, h0]
  | g :: rest, acc, lo, hi, hok, hlo, hhi, h0 => by
    have hg := hok g List.mem_cons_self
    have hrest : ∀ g' ∈ rest, gOK x g' := fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')
    have gb := g_bounds x g hg
    have rb := rest_bounds x rest hrest
    obtain ⟨hws, hb, hsum⟩ := hg
    simp only [List.map_cons, List.sum_cons] at hlo hhi h0
    have hdot : acc + dot (g.rs.map (fun r => x (g.d, r))) g.ws = acc + gSum x g := by
      rw [hws, dot_map]; rfl
    simp only [keysOf, List.flatMap_cons, List.map_append, List.map_map, refVecs, forceInt_eq, List.mem_flatMap,
      List.mem_map]
    refine ⟨g.rs.map (fun r => x (g.d, r)), ?_, (keysOf rest).map x, ?_, rfl⟩
    · rw [hws]
      refine enumG_complete _ _ _ _ (fun r => x (g.d, r)) (wOf g.d) g.rs g.cnt acc ?_ hsum ?_ ?_
      · intro r hr; exact hb _ (by rw [hws]; exact List.mem_map_of_mem hr)
      · change acc + gSum x g + (lo - g.mn * (g.cnt : ℤ)) ≤ 0; linarith [rb.1]
      · change 0 ≤ acc + gSum x g + (hi - g.mx * (g.cnt : ℤ)); linarith [rb.2]
    · rw [hdot]
      exact refVecs_complete x rest _ _ _ hrest (by linarith) (by linarith) (by linarith)

omit [Cell] in
theorem flat_sum (F : ℕ × ℕ → ℤ) : ∀ (KG : List KGroup),
    ((keysOf KG).map F).sum = (KG.map (fun g => (g.rs.map (fun r => F (g.d, r))).sum)).sum
  | [] => by simp [keysOf]
  | g :: rest => by
    have ih := flat_sum F rest
    simp only [keysOf, List.flatMap_cons, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]; rfl

/-- The refined classes (degree, deficit, size) of a size vector: the keys with a positive size. -/
def toVec (K : List (ℕ × ℕ)) (xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ((K.zip xs).filter (fun p => 0 < p.2)).map (fun p => (p.1.1, p.1.2, p.2))

omit [Cell] in
theorem toVec_map (K : List (ℕ × ℕ)) (c : ℕ × ℕ → ℕ) :
    toVec K (K.map c) = (K.filter (fun k => 0 < c k)).map (fun k => (k.1, k.2, c k)) := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    simp only [toVec, List.map_cons, List.zip_cons_cons, List.filter_cons] at ih ⊢
    by_cases h : 0 < c k <;> simp [h, ih]

/-- The data of a refined histogram is complete, and every size vector passes the test `ok` (membership in a
table of certified vectors, or a certificate check). -/
def refCheck (vals hv : List ℕ) (KG : List KGroup) (ok : List (ℕ × ℕ × ℕ) → Bool) : Bool :=
  decide (keysOf KG).Nodup && decide ((keysOf KG).length ≤ 15) && decide (KG.map (·.d)).Nodup &&
    KG.all (fun g => decide g.rs.Nodup && vals.contains g.d && decide (hv.getD (vals.idxOf g.d) 0 = g.cnt) &&
      decide (g.rs.map (wOf g.d) = g.ws) && g.ws.all (fun w => decide (g.mn ≤ w) && decide (w ≤ g.mx))) &&
    (List.range (profOf vals hv).k).all (fun a => ((profOf vals hv).states a).all (fun s =>
      (keysOf KG).contains ((profOf vals hv).deg.getD a 0, ((profOf vals hv).rho a s).toNat))) &&
    (refVecs KG 0 (KG.map (fun g => g.mn * (g.cnt : ℤ))).sum (KG.map (fun g => g.mx * (g.cnt : ℤ))).sum).all
      (fun xs => ok (toVec (keysOf KG) xs))

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem card_mem_list {α : Type} [DecidableEq α] (key : Fin Cell.N → α) : ∀ (L : List α), L.Nodup →
    #(univ.filter (fun u => key u ∈ L)) = (L.map (fun k => #(univ.filter (fun u => key u = k)))).sum
  | [], _ => by simp
  | a :: L, h => by
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ← card_mem_list key L hL, ← card_union_of_disjoint]
    · congr 1; ext u; simp [List.mem_cons]
    · rw [disjoint_filter]; intro u _ h1 h2; exact ha (h1 ▸ h2)

/-- The vertices of one degree are shared among the keys of its group. -/
theorem group_sum (KG : List KGroup) (hKG : (KG.map (·.d)).Nodup) (hmem : ∀ u, keyOf G u ∈ keysOf KG)
    (g : KGroup) (hg : g ∈ KG) (hrs : g.rs.Nodup) :
    #(univ.filter (fun u => G.degree u = g.d)) = (g.rs.map (fun r => cntK G (g.d, r))).sum := by
  have step : univ.filter (fun u => G.degree u = g.d) =
      univ.filter (fun u => keyOf G u ∈ g.rs.map (fun r => (g.d, r))) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, List.mem_map]
    constructor
    · intro h
      have := hmem u
      simp only [keysOf, List.mem_flatMap, List.mem_map] at this
      obtain ⟨g', hg', r, hr, e⟩ := this
      have e1 : g'.d = g.d := by rw [← h]; exact congrArg Prod.fst e
      have : g' = g := List.inj_on_of_nodup_map hKG hg' hg e1
      subst this
      exact ⟨r, hr, e⟩
    · rintro ⟨r, _, e⟩
      exact (congrArg Prod.fst e).symm
  rw [step, card_mem_list (keyOf G) _ (hrs.map (fun _ _ h => (Prod.mk.inj h).2)), List.map_map]
  rfl

/-- The budget, regrouped by key: `∑_k (r_k - f(d_k)) n_k = 0`. -/
theorem key_budget (K : List (ℕ × ℕ)) (hK : K.Nodup) (hmem : ∀ u, keyOf G u ∈ K)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (K.map (fun k => ((k.2 : ℤ) - fN k.1) * (cntK G k : ℤ))).sum = 0 := by
  rw [← sum_key G K hK hmem (fun k => (k.2 : ℤ) - fN k.1)]
  simp only [keyOf, fN, sum_sub_distrib]
  rw [sub_eq_zero, ← rhoAct_totalN G]
  exact sum_congr rfl (fun u _ => Int.toNat_of_nonneg (rhoAct_nonneg G red blue u))

/-- A graph with histogram `hv` fits the refined profile of a size vector that passes `ok`. -/
theorem ref_fits (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (KG : List KGroup)
    (ok : List (ℕ × ℕ × ℕ) → Bool) (hc : refCheck vals hv KG ok = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hdeg : ∀ u, G.degree u ∈ vals)
    (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) :
    ∃ vec, ok vec = true ∧ Fits G (refProf vec) (clRef G vec) := by
  simp only [refCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨hK, hKlen⟩, hKG⟩, hgr⟩, hdec⟩, henum⟩ := hc
  have F := fits_profOf G vals hv hnd hlen red blue hdeg hcount
  have hmem : ∀ u, keyOf G u ∈ keysOf KG := key_mem G vals hv (keysOf KG) hdec F
  have hOK : ∀ g ∈ KG, gOK (cntK G) g := by
    intro g hg
    obtain ⟨⟨⟨⟨hrs, hval⟩, hcnt⟩, hws⟩, hb⟩ := hgr g hg
    refine ⟨hws.symm, hb, ?_⟩
    have hi : vals.idxOf g.d < vals.length := List.idxOf_lt_length_iff.mpr hval
    have hc' := hcount _ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_idxOf] at hc'
    rw [← group_sum G KG hKG hmem g hg hrs, hc', hcnt]
  have hbud : (0 : ℤ) + (KG.map (gSum (cntK G))).sum = 0 := by
    have h := (flat_sum (fun k => ((k.2 : ℤ) - fN k.1) * (cntK G k : ℤ)) KG).symm.trans
      (key_budget G _ hK hmem red blue)
    have e : KG.map (gSum (cntK G)) = KG.map (fun g =>
        (g.rs.map (fun r => (fun k : ℕ × ℕ => ((k.2 : ℤ) - fN k.1) * (cntK G k : ℤ)) (g.d, r))).sum) :=
      List.map_congr_left (fun g _ => rfl)
    rw [zero_add, e]
    exact h
  have hin := henum _ (refVecs_complete (cntK G) KG 0 _ _ hOK rfl rfl hbud)
  rw [toVec_map] at hin
  exact ⟨_, hin, fits_ref G (keysOf KG) hK hmem hKlen red blue⟩

omit [DecidableRel G.Adj] in
/-- A histogram whose refined size vectors all have checked certificates is impossible. -/
theorem ref_noHist (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : vals.length ≤ 15) (KG : List KGroup)
    (table : List (List (ℕ × ℕ × ℕ) × Cert))
    (hc : refCheck vals hv KG (fun v => (table.map Prod.fst).contains v) = true)
    (hok : ∀ x ∈ table, certOk (refProf x.1) [] x.2 = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨vec, hmem, F⟩ := ref_fits G vals hv hnd hlen KG _ hc red blue hdeg hcount
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
  exact cert_rules_out G F (hok x hx)

/-! ## Chaining lemmas for generated tables -/

theorem table_nil : ∀ x ∈ ([] : List (List (ℕ × ℕ × ℕ) × Cert)), certOk (refProf x.1) [] x.2 = true := by simp

theorem table_cons {vec : List (ℕ × ℕ × ℕ)} {c : Cert} {l : List (List (ℕ × ℕ × ℕ) × Cert)}
    (h1 : certOk (refProf vec) [] c = true) (h2 : ∀ x ∈ l, certOk (refProf x.1) [] x.2 = true) :
    ∀ x ∈ (vec, c) :: l, certOk (refProf x.1) [] x.2 = true := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact h2 x hx

end LeapsInBounds.Proofs.BookRamseyGen
