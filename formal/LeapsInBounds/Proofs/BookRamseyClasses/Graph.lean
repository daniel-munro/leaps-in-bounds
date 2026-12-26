module
public import LeapsInBounds.Statements.BookRamsey
public import LeapsInBounds.Proofs.BookRamseyClasses.Items
@[expose] public section
open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamseyClasses
variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
theorem pages_lt {m : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (h : ¬ HasBook H m)
    {u v : Fin N} (uv : H.Adj u v) :
    (univ.filter fun w => H.Adj u w ∧ H.Adj v w).card < m := by
  by_contra c
  obtain ⟨s, hs, card⟩ := exists_subset_card_eq (le_of_not_gt c)
  exact h ⟨u, v, uv, s, card, fun w hw => (mem_filter.mp (hs hw)).2⟩
abbrev Other (v : Fin N) := {x : Fin N // x ≠ v}
theorem card_other (v : Fin N) : Fintype.card (Other v) = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
theorem card_subtype_filter (v : Fin N) (q : Fin N → Prop) [DecidablePred q] :
    (univ.filter fun x : Other v => q x.1).card = (univ.filter fun z => z ≠ v ∧ q z).card := by
  refine card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, x.2, hx.2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro z hz
    rw [mem_filter] at hz
    exact ⟨⟨z, hz.2.1⟩, mem_filter.mpr ⟨mem_univ _, hz.2.2⟩, rfl⟩
theorem degree_eq (x : Fin N) : G.degree x = (univ.filter fun z => G.Adj x z).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
theorem degree_split (v x : Fin N) (hx : x ≠ v) :
    (decide (G.Adj v x)).toNat + (univ.filter fun y : Other v => decide (G.Adj x y.1) = true).card
      = G.degree x := by
  simp only [decide_eq_true_eq]
  rw [card_subtype_filter v (fun z => G.Adj x z), degree_eq]
  have e : (univ.filter fun z => z ≠ v ∧ G.Adj x z)
      = (univ.filter fun z => G.Adj x z).erase v := by
    ext z
    simp [mem_erase, and_comm]
  by_cases a : G.Adj v x
  · have mem : v ∈ univ.filter fun z => G.Adj x z := by simp [a.symm]
    rw [e, card_erase_of_mem mem]
    have := card_pos.mpr ⟨v, mem⟩
    simp only [a, decide_true, Bool.toNat_true]
    omega
  · have nm : v ∉ univ.filter fun z => G.Adj x z := by
      simp only [mem_filter, mem_univ, true_and]
      exact fun h => a h.symm
    rw [e, erase_eq_of_notMem nm]
    simp [a]
theorem rootGood {m n d lo hi : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N)
    (hd : G.degree v = d) (hlo : ∀ x, x ≠ v → lo ≤ G.degree x)
    (hhi : ∀ x, x ≠ v → G.degree x ≤ hi) :
    Good ⟨m, n, N - 1, d, lo, hi, lo, hi, true⟩ (Other v) (fun x => decide (G.Adj v x.1))
      (fun x y => decide (G.Adj x.1 y.1)) where
  symm x y := by simp only [G.adj_comm]
  irrefl x := by simp
  card := card_other v
  trues := by
    simp only [decide_eq_true_eq]
    rw [card_subtype_filter v (fun z => G.Adj v z), ← hd, degree_eq]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h.ne'
  degHi x := by
    simp only [Bool.true_and, Prm.hi, Bool.cond_self]
    rw [degree_split G v x.1 x.2]
    exact hhi x.1 x.2
  degLo x := by
    simp only [Bool.true_and, Prm.lo, Bool.cond_self]
    rw [degree_split G v x.1 x.2]
    exact hlo x.1 x.2
  rootRed _ x hx := by
    simp only [decide_eq_true_eq] at hx ⊢
    rw [card_subtype_filter v (fun z => G.Adj v z ∧ G.Adj x.1 z)]
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt G hr hx)
    rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, hz.2.2⟩
  rootBlue _ x hx := by
    simp only [decide_eq_false_iff_not] at hx ⊢
    have c : Gᶜ.Adj v x.1 := ⟨Ne.symm x.2, hx⟩
    have e : (univ.filter fun y : Other v => y ≠ x ∧ ¬ G.Adj v y.1 ∧ ¬ G.Adj x.1 y.1)
        = univ.filter fun y : Other v => (y.1 ≠ x.1 ∧ ¬ G.Adj v y.1 ∧ ¬ G.Adj x.1 y.1) :=
      filter_congr fun y _ => by rw [Ne, Subtype.ext_iff]
    rw [e, card_subtype_filter v (fun z => z ≠ x.1 ∧ ¬ G.Adj v z ∧ ¬ G.Adj x.1 z)]
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt Gᶜ hb c)
    rw [mem_filter] at hz ⊢
    obtain ⟨_, zv, zx, a, b⟩ := hz
    exact ⟨mem_univ _, ⟨Ne.symm zv, a⟩, ⟨Ne.symm zx, b⟩⟩
  red x y hxy := by
    rw [Bool.true_and]
    simp only [decide_eq_true_eq] at hxy ⊢
    rw [card_subtype_filter v (fun z => G.Adj x.1 z ∧ G.Adj y.1 z)]
    have p := pages_lt G hr hxy
    set s := univ.filter fun z => G.Adj x.1 z ∧ G.Adj y.1 z with hs
    have e : (univ.filter fun z => z ≠ v ∧ G.Adj x.1 z ∧ G.Adj y.1 z) = s.erase v := by
      ext z
      simp only [hs, mem_filter, mem_univ, true_and, mem_erase]
    have mem : v ∈ s ↔ G.Adj v x.1 ∧ G.Adj v y.1 := by
      simp only [hs, mem_filter, mem_univ, true_and]
      rw [G.adj_comm x.1, G.adj_comm y.1]
    have t : (decide (G.Adj v x.1) && decide (G.Adj v y.1)).toNat = if v ∈ s then 1 else 0 := by
      by_cases h : v ∈ s
      · rw [ite_eq_left h]
        obtain ⟨a, b⟩ := mem.mp h
        simp [a, b]
      · rw [ite_eq_right h]
        rw [mem, not_and] at h
        by_cases a : G.Adj v x.1
        · simp [a, h a]
        · simp [a]
    rw [e, t]
    by_cases h : v ∈ s
    · have := card_pos.mpr ⟨v, h⟩
      rw [card_erase_of_mem h, ite_eq_left h]
      omega
    · rw [erase_eq_of_notMem h, ite_eq_right h]
      omega
  blue x y ne hxy := by
    rw [Bool.true_and]
    simp only [decide_eq_false_iff_not] at hxy ⊢
    have ne' : x.1 ≠ y.1 := fun h => ne (Subtype.ext h)
    have c : Gᶜ.Adj x.1 y.1 := ⟨ne', hxy⟩
    have e1 : (univ.filter fun z : Other v => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x.1 z.1 ∧ ¬ G.Adj y.1 z.1)
        = univ.filter fun z : Other v =>
            (z.1 ≠ x.1 ∧ z.1 ≠ y.1 ∧ ¬ G.Adj x.1 z.1 ∧ ¬ G.Adj y.1 z.1) :=
      filter_congr fun z _ => by rw [Ne, Ne, Subtype.ext_iff, Subtype.ext_iff]
    rw [e1, card_subtype_filter v
      (fun z => z ≠ x.1 ∧ z ≠ y.1 ∧ ¬ G.Adj x.1 z ∧ ¬ G.Adj y.1 z)]
    have p := pages_lt Gᶜ hb c
    set s := univ.filter fun z => Gᶜ.Adj x.1 z ∧ Gᶜ.Adj y.1 z with hs
    have e : (univ.filter fun z => z ≠ v ∧ z ≠ x.1 ∧ z ≠ y.1 ∧ ¬ G.Adj x.1 z ∧ ¬ G.Adj y.1 z)
        = s.erase v := by
      ext z
      simp only [hs, mem_filter, mem_univ, true_and, mem_erase, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨a, b, c, d, f⟩
        exact ⟨a, ⟨Ne.symm b, d⟩, ⟨Ne.symm c, f⟩⟩
      · rintro ⟨a, ⟨b, d⟩, ⟨c, f⟩⟩
        exact ⟨a, Ne.symm b, Ne.symm c, d, f⟩
    have mem : v ∈ s ↔ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := by
      simp only [hs, mem_filter, mem_univ, true_and, SimpleGraph.compl_adj]
      rw [G.adj_comm x.1, G.adj_comm y.1]
      constructor
      · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨x.2, a⟩, ⟨y.2, b⟩⟩
    have t : (!decide (G.Adj v x.1) && !decide (G.Adj v y.1)).toNat = if v ∈ s then 1 else 0 := by
      by_cases h : v ∈ s
      · rw [ite_eq_left h]
        obtain ⟨a, b⟩ := mem.mp h
        simp [a, b]
      · rw [ite_eq_right h]
        rw [mem, not_and, not_not] at h
        by_cases a : G.Adj v x.1
        · simp [a]
        · simp [a, h a]
    rw [e, t]
    by_cases h : v ∈ s
    · have := card_pos.mpr ⟨v, h⟩
      rw [card_erase_of_mem h, ite_eq_left h]
      omega
    · rw [erase_eq_of_notMem h, ite_eq_right h]
      omega
theorem blue_pages_ge (u v : Fin N) (ne : u ≠ v) (uv : ¬ G.Adj u v) :
    N - 2 - G.degree u - G.degree v ≤ (univ.filter fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w).card := by
  have e : (univ.filter fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w)
      = univ \ ({u, v} ∪ (univ.filter fun z => G.Adj u z) ∪ (univ.filter fun z => G.Adj v z)) := by
    ext w
    simp only [SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
      mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      exact ⟨⟨⟨Ne.symm a, Ne.symm c⟩, b⟩, d⟩
    · rintro ⟨⟨⟨a, c⟩, b⟩, d⟩
      exact ⟨⟨Ne.symm a, b⟩, ⟨Ne.symm c, d⟩⟩
  rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, degree_eq, degree_eq]
  have h1 := card_union_le ({u, v} ∪ univ.filter fun z => G.Adj u z) (univ.filter fun z => G.Adj v z)
  have h2 := card_union_le ({u, v} : Finset (Fin N)) (univ.filter fun z => G.Adj u z)
  have h3 : ({u, v} : Finset (Fin N)).card = 2 := card_pair ne
  omega
theorem degree_ge {m n D : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (hD : ∀ x, G.degree x ≤ D)
    (u : Fin N) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    N - 1 - n - D ≤ G.degree u ∧ N - m - 2 * n ≤ G.degree u := by
  have du : G.degree u < N := by
    have := G.degree_lt_card_verts u
    simpa using this
  constructor
  · by_cases full : ∀ w, w ≠ u → G.Adj u w
    · have : G.degree u = N - 1 := by
        rw [degree_eq]
        have : (univ.filter fun z => G.Adj u z) = univ.erase u := by
          ext z
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          exact ⟨fun h => h.ne', full z⟩
        rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · push Not at full
      obtain ⟨w, ne, nadj⟩ := full
      have c : Gᶜ.Adj u w := ⟨Ne.symm ne, nadj⟩
      have p := pages_lt Gᶜ hb c
      have q := blue_pages_ge G u w (Ne.symm ne) nadj
      have := hD w
      omega
  ·
    set B := univ.filter fun z => Gᶜ.Adj u z with hB
    have size : B.card + G.degree u + 1 = N := by
      have e : B = univ \ insert u (univ.filter fun z => G.Adj u z) := by
        ext z
        simp only [hB, SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff,
          mem_insert, not_or]
        exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
      have nm : u ∉ univ.filter fun z => G.Adj u z := by simp
      rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem nm, ← degree_eq]
      omega
    have key : B.card ≤ m + 2 * n - 1 := by
      by_contra big
      have inB : ∀ w ∈ B, (B.filter fun z => Gᶜ.Adj w z).card + 1 ≤ n := by
        intro w hw
        have uw : Gᶜ.Adj u w := (mem_filter.mp hw).2
        have p := pages_lt Gᶜ hb uw
        have : (B.filter fun z => Gᶜ.Adj w z) ⊆ univ.filter fun z => Gᶜ.Adj u z ∧ Gᶜ.Adj w z := by
          intro z hz
          rw [mem_filter] at hz ⊢
          exact ⟨mem_univ _, (mem_filter.mp hz.1).2, hz.2⟩
        have := card_le_card this
        omega
      have red : ∀ w ∈ B, B.card ≤ (B.filter fun z => G.Adj w z).card
          + (B.filter fun z => Gᶜ.Adj w z).card + 1 := by
        intro w hw
        have cover : B ⊆ (B.filter fun z => G.Adj w z) ∪ (B.filter fun z => Gᶜ.Adj w z) ∪ {w} := by
          intro z hz
          simp only [mem_union, mem_filter, mem_singleton, SimpleGraph.compl_adj]
          by_cases e : z = w
          · exact Or.inr e
          by_cases a : G.Adj w z
          · exact Or.inl (Or.inl ⟨hz, a⟩)
          · exact Or.inl (Or.inr ⟨hz, Ne.symm e, a⟩)
        have h1 := card_le_card cover
        have h2 := card_union_le ((B.filter fun z => G.Adj w z) ∪ (B.filter fun z => Gᶜ.Adj w z)) {w}
        have h3 := card_union_le (B.filter fun z => G.Adj w z) (B.filter fun z => Gᶜ.Adj w z)
        rw [card_singleton] at h2
        omega
      obtain ⟨w, hw⟩ : B.Nonempty := card_pos.mp (by omega)
      have some : (B.filter fun z => G.Adj w z).Nonempty := by
        have := red w hw
        have := inB w hw
        exact card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := some
      rw [mem_filter] at hz
      obtain ⟨zB, wz⟩ := hz
      have p := pages_lt G hr wz
      have sub : B \ ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x) ∪ {w, z})
          ⊆ univ.filter fun x => G.Adj w x ∧ G.Adj z x := by
        intro x hx
        simp only [mem_sdiff, mem_union, mem_filter, mem_insert, mem_singleton, not_or,
          SimpleGraph.compl_adj, mem_univ, true_and] at hx ⊢
        obtain ⟨xB, ⟨a, b⟩, c, d⟩ := hx
        constructor
        · by_contra h
          exact a ⟨xB, Ne.symm c, h⟩
        · by_contra h
          exact b ⟨xB, Ne.symm d, h⟩
      have h1 := card_le_card sub
      have h2 := le_card_sdiff
        ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x) ∪ {w, z}) B
      have h3 := card_union_le
        ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x)) {w, z}
      have h4 := card_union_le (B.filter fun x => Gᶜ.Adj w x) (B.filter fun x => Gᶜ.Adj z x)
      have h5 : ({w, z} : Finset (Fin N)).card ≤ 2 := card_le_two
      have h6 := inB w hw
      have h7 := inB z zB
      omega
    omega
theorem small_degree {m n D : ℕ} (hb : ¬ HasBook Gᶜ n) (hD : ∀ x, G.degree x ≤ D) (v : Fin N)
    (hv : G.degree v = D) (lt : D + 1 < N) (small : 2 * D + n + 2 ≤ N) : False := by
  have : ∃ w, w ≠ v ∧ ¬ G.Adj v w := by
    by_contra h
    push Not at h
    have : (univ.erase v : Finset (Fin N)) ⊆ univ.filter fun z => G.Adj v z := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, h z (mem_erase.mp hz).1⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← degree_eq] at this
    omega
  obtain ⟨w, ne, nadj⟩ := this
  have c : Gᶜ.Adj v w := ⟨Ne.symm ne, nadj⟩
  have p := pages_lt Gᶜ hb c
  have q := blue_pages_ge G v w (Ne.symm ne) nadj
  have := hD w
  omega
theorem large_degree {m n : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N)
    (big : n + 2 * m ≤ G.degree v) (hm : 1 ≤ m) : False := by
  set A := univ.filter fun z => G.Adj v z with hA
  have size : A.card = G.degree v := (degree_eq G v).symm
  have inA : ∀ a ∈ A, (A.filter fun z => G.Adj a z).card < m := by
    intro a ha
    have va : G.Adj v a := (mem_filter.mp ha).2
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt G hr va)
    rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, (mem_filter.mp hz.1).2, hz.2⟩
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  have : ∃ b ∈ A, b ≠ a ∧ ¬ G.Adj a b := by
    by_contra h
    push Not at h
    have : A.erase a ⊆ A.filter fun z => G.Adj a z := by
      intro z hz
      rw [mem_erase] at hz
      exact mem_filter.mpr ⟨hz.2, h z hz.2 hz.1⟩
    have := card_le_card this
    rw [card_erase_of_mem ha] at this
    have := inA a ha
    omega
  obtain ⟨b, hb', ne, nadj⟩ := this
  have c : Gᶜ.Adj a b := ⟨Ne.symm ne, nadj⟩
  have p := pages_lt Gᶜ hb c
  have sub : A \ ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z) ∪ {a, b})
      ⊆ univ.filter fun w => Gᶜ.Adj a w ∧ Gᶜ.Adj b w := by
    intro x hx
    simp only [mem_sdiff, mem_union, mem_filter, mem_insert, mem_singleton, not_or,
      SimpleGraph.compl_adj, mem_univ, true_and] at hx ⊢
    obtain ⟨xA, ⟨h1, h2⟩, h3, h4⟩ := hx
    exact ⟨⟨Ne.symm h3, fun h => h1 ⟨xA, h⟩⟩, ⟨Ne.symm h4, fun h => h2 ⟨xA, h⟩⟩⟩
  have h1 := card_le_card sub
  have h2 := le_card_sdiff
    ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z) ∪ {a, b}) A
  have h3 := card_union_le ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z)) {a, b}
  have h4 := card_union_le (A.filter fun z => G.Adj a z) (A.filter fun z => G.Adj b z)
  have h5 : ({a, b} : Finset (Fin N)).card ≤ 2 := card_le_two
  have h6 := inA a ha
  have h7 := inA b hb'
  omega
theorem no_root {z m n d lo hi : ℕ} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase ⟨m, n, N - 1, d, lo, hi, lo, hi, true⟩ items bnd salt))
    (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N) (hd : G.degree v = d)
    (hlo : ∀ x, x ≠ v → lo ≤ G.degree x) (hhi : ∀ x, x ≠ v → G.degree x ≤ hi) : False :=
  no_good h (rootGood G hr hb v hd hlo hhi)
theorem lowGood {m n e D w : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n)
    (hlo : ∀ x, e ≤ G.degree x) (hhi : ∀ x, G.degree x ≤ D)
    (hw : (univ.filter fun x => G.degree x < D).card = w) :
    Good ⟨m, n, N, w, e, D - 1, D, D, false⟩ (Fin N) (fun x => decide (G.degree x < D))
      (fun x y => decide (G.Adj x y)) where
  symm x y := by simp only [G.adj_comm]
  irrefl x := by simp
  card := Fintype.card_fin N
  trues := by simpa only [decide_eq_true_eq] using hw
  degHi x := by
    simp only [Bool.false_and, Bool.toNat_false, Nat.zero_add, decide_eq_true_eq]
    rw [← degree_eq]
    have := hhi x
    by_cases h : G.degree x < D
    · simp only [Prm.hi, h, decide_true, cond_true]; omega
    · simp only [Prm.hi, h, decide_false, cond_false]; omega
  degLo x := by
    simp only [Bool.false_and, Bool.toNat_false, Nat.zero_add, decide_eq_true_eq]
    rw [← degree_eq]
    have := hlo x
    by_cases h : G.degree x < D
    · simp only [Prm.lo, h, decide_true, cond_true]; omega
    · simp only [Prm.lo, h, decide_false, cond_false]; omega
  rootRed h := by simp at h
  rootBlue h := by simp at h
  red x y hxy := by
    simp only [decide_eq_true_eq] at hxy ⊢
    have := pages_lt G hr hxy
    simp only [Bool.false_and, Bool.toNat_false, Nat.add_zero]
    omega
  blue x y ne hxy := by
    simp only [decide_eq_false_iff_not] at hxy ⊢
    have c : Gᶜ.Adj x y := ⟨ne, hxy⟩
    have p := pages_lt Gᶜ hb c
    have s : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
        ⊆ univ.filter fun z => Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj] at hz ⊢
      exact ⟨⟨Ne.symm hz.1, hz.2.2.1⟩, ⟨Ne.symm hz.2.1, hz.2.2.2⟩⟩
    have := card_le_card s
    simp only [Bool.false_and, Bool.toNat_false, Nat.add_zero]
    omega
theorem no_low {z m n e D w : ℕ} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase ⟨m, n, N, w, e, D - 1, D, D, false⟩ items bnd salt))
    (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (hlo : ∀ x, e ≤ G.degree x)
    (hhi : ∀ x, G.degree x ≤ D) (hw : (univ.filter fun x => G.degree x < D).card = w) : False :=
  no_good h (lowGood G hr hb hlo hhi hw)
end LeapsInBounds.Proofs.BookRamseyClasses
