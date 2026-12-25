import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Root
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
structure Par where
  L : Lay
  TX : ℕ
  TD : ℕ
  EX : ℕ
  NX : ℕ
  ED : ℕ
  ND : ℕ
def Par.KX (P : Par) : ℕ := 2 ^ P.TX - 1
def Par.KD (P : Par) : ℕ := 2 ^ P.TD
def Par.ok (P : Par) : Bool :=
  decide (0 < P.L.V) && decide (P.L.B + P.L.m0 ≤ P.L.V) && decide (P.L.B + P.L.m1 ≤ P.L.V) &&
  decide (P.L.B + P.L.m2 ≤ P.L.V) && decide (P.L.B ≤ P.L.V) && decide (P.TX ≤ P.L.V) && decide (P.TD ≤ P.L.V)
structure St where
  X : ℕ
  D : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
def splitSt (P : Par) (a : ℕ) (s : St) : St × St :=
  match a with
  | 0 => (⟨(splitA P.L 0 s.X).1, (splitA P.L 0 s.D).1, 2 * s.c0, s.c1, s.c2, s.l0 + 1, s.l1, s.l2⟩,
          ⟨(splitA P.L 0 s.X).2, (splitA P.L 0 s.D).2, 2 * s.c0 + 1, s.c1, s.c2, s.l0 + 1, s.l1, s.l2⟩)
  | 1 => (⟨(splitA P.L 1 s.X).1, (splitA P.L 1 s.D).1, s.c0, 2 * s.c1, s.c2, s.l0, s.l1 + 1, s.l2⟩,
          ⟨(splitA P.L 1 s.X).2, (splitA P.L 1 s.D).2, s.c0, 2 * s.c1 + 1, s.c2, s.l0, s.l1 + 1, s.l2⟩)
  | _ => (⟨(splitA P.L 2 s.X).1, (splitA P.L 2 s.D).1, s.c0, s.c1, 2 * s.c2, s.l0, s.l1, s.l2 + 1⟩,
          ⟨(splitA P.L 2 s.X).2, (splitA P.L 2 s.D).2, s.c0, s.c1, 2 * s.c2 + 1, s.l0, s.l1, s.l2 + 1⟩)
def chL (P : Par) (a : ℕ) (s : St) : St := (splitSt P a s).1
def chR (P : Par) (a : ℕ) (s : St) : St := (splitSt P a s).2
def maskT (P : Par) (T : ℕ) : ℕ := repC (2 ^ T - 1) P.L.V P.L.F
def skipOK (s : St) : Bool :=
  decide (3 * 2 ^ s.l0 ≤ 4 * s.c0) || decide (3 * 2 ^ s.l1 ≤ 4 * s.c1) || decide (3 * 2 ^ s.l2 ≤ 4 * s.c2) ||
  decide ((s.c1 + 1) * 2 ^ s.l0 ≤ s.c0 * 2 ^ s.l1) || decide ((s.c2 + 1) * 2 ^ s.l1 ≤ s.c1 * 2 ^ s.l2) ||
  decide ((s.c2 + 1) * 2 ^ s.l0 ≤ s.c0 * 2 ^ s.l2)
def leafA (P : Par) (s : St) : Bool := (s.X &&& maskT P P.TX) == s.X
def leafB (P : Par) (s : St) : Bool := (s.D &&& maskT P P.TD) == s.D
def leafC (P : Par) (a t : ℕ) (s : St) : Bool :=
  decide (2 ^ t * P.KX + a * P.KD ≤ 2 ^ (P.L.V - 1) - 1) &&
  decide (2 ^ t * (2 ^ P.L.B - 1) + a * (2 ^ P.L.B - 1) + (2 ^ (P.L.V - 1) - 1 - (2 ^ t * P.KX + a * P.KD)) < 2 ^ P.L.V) &&
  (((s.X <<< t) + a * s.D + repC (2 ^ (P.L.V - 1) - 1 - (2 ^ t * P.KX + a * P.KD)) P.L.V P.L.F) &&& maskT P (P.L.V - 1) ==
    (s.X <<< t) + a * s.D + repC (2 ^ (P.L.V - 1) - 1 - (2 ^ t * P.KX + a * P.KD)) P.L.V P.L.F)
inductive Tr where
  | sk : Tr
  | la : Tr
  | lb : Tr
  | lc : ℕ → ℕ → Tr
  | nd : ℕ → Tr → Tr → Tr
def chk (P : Par) : St → Tr → Bool
  | s, .sk => skipOK s
  | s, .la => leafA P s
  | s, .lb => leafB P s
  | s, .lc a t => leafC P a t s
  | s, .nd ax l r => decide (ax < 3) && chk P (chL P ax s) l && chk P (chR P ax s) r
noncomputable def gfun (Q : IPoly3) (σ : ℝ) (s : St) : ℝ → ℝ → ℝ → ℝ := fun t0 t1 t2 =>
  σ * eval3 Q ((s.c0 + t0) / 2 ^ s.l0) ((s.c1 + t1) / 2 ^ s.l1) ((s.c2 + t2) / 2 ^ s.l2)
def InvSt (P : Par) (Q : IPoly3) (s : St) : Prop :=
  Inv P.L P.KX (gfun Q (2 ^ P.EX / 2 ^ P.NX) s) s.X ∧ Inv P.L P.KD (gfun DETpoly (2 ^ P.ED / 2 ^ P.ND) s) s.D
def InBox1 (c l : ℕ) (p : ℝ) : Prop := ((c : ℝ) / 2 ^ l < p ∨ (p = 0 ∧ c = 0)) ∧ p ≤ ((c : ℝ) + 1) / 2 ^ l
def InBox (s : St) (x y z : ℝ) : Prop := InBox1 s.c0 s.l0 x ∧ InBox1 s.c1 s.l1 y ∧ InBox1 s.c2 s.l2 z
def Dom3 (x y z : ℝ) : Prop := 0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ 3 / 4 ∧ 0 ≤ detX x y z
def Good (P : Par) (Q : IPoly3) (s : St) : Prop :=
  InvSt P Q s → ∀ x y z, InBox s x y z → Dom3 x y z → eval3 Q x y z ≤ 0
theorem half_left_map (c l : ℕ) (t : ℝ) :
    ((c : ℝ) + t / 2) / 2 ^ l = (((2 * c : ℕ) : ℝ) + t) / 2 ^ (l + 1) := by
  push_cast; rw [pow_succ]; field_simp
theorem half_right_map (c l : ℕ) (t : ℝ) :
    ((c : ℝ) + (1 + t) / 2) / 2 ^ l = (((2 * c + 1 : ℕ) : ℝ) + t) / 2 ^ (l + 1) := by
  push_cast; rw [pow_succ]; field_simp; ring
theorem gfun_split (Q : IPoly3) (σ : ℝ) (P : Par) (a : ℕ) (s : St) :
    halfL a (gfun Q σ s) = gfun Q σ (chL P a s) ∧ halfR a (gfun Q σ s) = gfun Q σ (chR P a s) := by
  rcases a with _ | _ | a
  · constructor
    · funext t0 t1 t2; simp only [halfL, gfun, chL, splitSt]; rw [half_left_map]
    · funext t0 t1 t2; simp only [halfR, gfun, chR, splitSt]; rw [half_right_map]
  · constructor
    · funext t0 t1 t2; simp only [halfL, gfun, chL, splitSt]; rw [half_left_map]
    · funext t0 t1 t2; simp only [halfR, gfun, chR, splitSt]; rw [half_right_map]
  · constructor
    · funext t0 t1 t2; simp only [halfL, gfun, chL, splitSt]; rw [half_left_map]
    · funext t0 t1 t2; simp only [halfR, gfun, chR, splitSt]; rw [half_right_map]
theorem invSt_split (P : Par) (hP : P.ok = true) (Q : IPoly3) (a : ℕ) (ha : a < 3) (s : St)
    (h : InvSt P Q s) : InvSt P Q (chL P a s) ∧ InvSt P Q (chR P a s) := by
  unfold Par.ok at hP
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨hV, h0⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩ := hP
  obtain ⟨hX, hD⟩ := h
  have sX := inv_split P.L P.KX hV h0 h1 h2 a ha _ _ hX
  have sD := inv_split P.L P.KD hV h0 h1 h2 a ha _ _ hD
  rw [(gfun_split Q _ P a s).1, (gfun_split Q _ P a s).2] at sX
  rw [(gfun_split DETpoly _ P a s).1, (gfun_split DETpoly _ P a s).2] at sD
  have eX : (chL P a s).X = (splitA P.L a s.X).1 ∧ (chR P a s).X = (splitA P.L a s.X).2 ∧
      (chL P a s).D = (splitA P.L a s.D).1 ∧ (chR P a s).D = (splitA P.L a s.D).2 := by
    rcases a with _ | _ | _ | a
    · simp [chL, chR, splitSt]
    · simp [chL, chR, splitSt]
    · simp [chL, chR, splitSt]
    · omega
  unfold InvSt
  rw [eX.1, eX.2.1, eX.2.2.1, eX.2.2.2]
  exact ⟨⟨sX.1, sD.1⟩, ⟨sX.2, sD.2⟩⟩
theorem inBox1_split (c l : ℕ) (p : ℝ) (h : InBox1 c l p) :
    (p ≤ (2 * (c : ℝ) + 1) / 2 ^ (l + 1) ∧ InBox1 (2 * c) (l + 1) p) ∨
    ((2 * (c : ℝ) + 1) / 2 ^ (l + 1) < p ∧ InBox1 (2 * c + 1) (l + 1) p) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : ((2 * c : ℕ) : ℝ) / 2 ^ (l + 1) = (c : ℝ) / 2 ^ l := by push_cast; rw [pow_succ]; field_simp
  have e2 : (((2 * c : ℕ) : ℝ) + 1) / 2 ^ (l + 1) = (2 * (c : ℝ) + 1) / 2 ^ (l + 1) := by push_cast; ring
  have e3 : (((2 * c + 1 : ℕ) : ℝ)) / 2 ^ (l + 1) = (2 * (c : ℝ) + 1) / 2 ^ (l + 1) := by push_cast; ring
  have e4 : (((2 * c + 1 : ℕ) : ℝ) + 1) / 2 ^ (l + 1) = ((c : ℝ) + 1) / 2 ^ l := by
    push_cast; rw [pow_succ]; field_simp; ring
  by_cases hm : p ≤ (2 * (c : ℝ) + 1) / 2 ^ (l + 1)
  · left
    refine ⟨hm, ?_, ?_⟩
    · rw [e1]; rcases h1 with h1 | ⟨hp, hc⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hp, by rw [hc]⟩
    · rw [e2]; exact hm
  · right
    push Not at hm
    refine ⟨hm, Or.inl (by rw [e3]; exact hm), by rw [e4]; exact h2⟩
theorem inBox_split (P : Par) (a : ℕ) (ha : a < 3) (s : St) (x y z : ℝ) (h : InBox s x y z) :
    InBox (chL P a s) x y z ∨ InBox (chR P a s) x y z := by
  obtain ⟨hx, hy, hz⟩ := h
  rcases a with _ | _ | _ | a
  · rcases inBox1_split _ _ _ hx with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact ⟨h, hy, hz⟩
    · right; exact ⟨h, hy, hz⟩
  · rcases inBox1_split _ _ _ hy with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact ⟨hx, h, hz⟩
    · right; exact ⟨hx, h, hz⟩
  · rcases inBox1_split _ _ _ hz with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact ⟨hx, hy, h⟩
    · right; exact ⟨hx, hy, h⟩
  · omega
theorem good_split (P : Par) (hP : P.ok = true) (Q : IPoly3) (s : St) (a : ℕ) (ha : a < 3)
    (hl : Good P Q (chL P a s)) (hr : Good P Q (chR P a s)) : Good P Q s := by
  intro hinv x y z hb hd
  obtain ⟨il, ir⟩ := invSt_split P hP Q a ha s hinv
  rcases inBox_split P a ha s x y z hb with h | h
  · exact hl il x y z h hd
  · exact hr ir x y z h hd
theorem inBox1_t (c l : ℕ) (p : ℝ) (h : InBox1 c l p) :
    I01 (p * 2 ^ l - c) ∧ p = ((c : ℝ) + (p * 2 ^ l - c)) / 2 ^ l := by
  obtain ⟨h1, h2⟩ := h
  have hpos : (0 : ℝ) < 2 ^ l := by positivity
  refine ⟨⟨?_, ?_⟩, by field_simp; ring⟩
  · rcases h1 with h1 | ⟨hp, hc⟩
    · rw [div_lt_iff₀ hpos] at h1; linarith
    · rw [hp, hc]; simp
  · rw [le_div_iff₀ hpos] at h2; linarith
theorem skip_sound (s : St) (h : skipOK s = true) (x y z : ℝ) (hb : InBox s x y z) (hd : Dom3 x y z) : False := by
  unfold skipOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ := hb
  obtain ⟨d0, dxy, dyz, dz, _⟩ := hd
  have p0 : (0 : ℝ) < 2 ^ s.l0 := by positivity
  have p1 : (0 : ℝ) < 2 ^ s.l1 := by positivity
  have p2 : (0 : ℝ) < 2 ^ s.l2 := by positivity
  have lowc : ∀ (c l : ℕ) (p : ℝ), ((c : ℝ) / 2 ^ l < p ∨ (p = 0 ∧ c = 0)) → 0 < c → (c : ℝ) < p * 2 ^ l := by
    intro c l p h hc
    rcases h with h | ⟨_, h⟩
    · rwa [div_lt_iff₀ (by positivity)] at h
    · omega
  have upc : ∀ (c l : ℕ) (p : ℝ), p ≤ ((c : ℝ) + 1) / 2 ^ l → p * 2 ^ l ≤ c + 1 := by
    intro c l p h
    rwa [le_div_iff₀ (by positivity)] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have hc : 0 < s.c0 := by
      by_contra hc; push Not at hc; have : s.c0 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l0 := Nat.two_pow_pos _; omega
    have a1 := lowc _ _ _ hx1 hc
    have a2 : (3 : ℝ) * 2 ^ s.l0 ≤ 4 * s.c0 := by exact_mod_cast h
    nlinarith
  · have hc : 0 < s.c1 := by
      by_contra hc; push Not at hc; have : s.c1 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l1 := Nat.two_pow_pos _; omega
    have a1 := lowc _ _ _ hy1 hc
    have a2 : (3 : ℝ) * 2 ^ s.l1 ≤ 4 * s.c1 := by exact_mod_cast h
    nlinarith
  · have hc : 0 < s.c2 := by
      by_contra hc; push Not at hc; have : s.c2 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l2 := Nat.two_pow_pos _; omega
    have a1 := lowc _ _ _ hz1 hc
    have a2 : (3 : ℝ) * 2 ^ s.l2 ≤ 4 * s.c2 := by exact_mod_cast h
    nlinarith
  ·
    have hc : 0 < s.c0 := by
      by_contra hc; push Not at hc; have : s.c0 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l0 := Nat.two_pow_pos _; simp at h <;> omega
    have a1 := lowc _ _ _ hx1 hc
    have a2 := upc _ _ _ hy2
    have a3 : ((s.c1 : ℝ) + 1) * 2 ^ s.l0 ≤ s.c0 * 2 ^ s.l1 := by exact_mod_cast h
    have b1 := mul_lt_mul_of_pos_right a1 p1
    have b2 := mul_le_mul_of_nonneg_right a2 p0.le
    have b3 : x * (2 ^ s.l0 * 2 ^ s.l1) ≤ y * (2 ^ s.l0 * 2 ^ s.l1) := mul_le_mul_of_nonneg_right dxy (by positivity)
    nlinarith
  · have hc : 0 < s.c1 := by
      by_contra hc; push Not at hc; have : s.c1 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l1 := Nat.two_pow_pos _; simp at h <;> omega
    have a1 := lowc _ _ _ hy1 hc
    have a2 := upc _ _ _ hz2
    have a3 : ((s.c2 : ℝ) + 1) * 2 ^ s.l1 ≤ s.c1 * 2 ^ s.l2 := by exact_mod_cast h
    have b1 := mul_lt_mul_of_pos_right a1 p2
    have b2 := mul_le_mul_of_nonneg_right a2 p1.le
    have b3 : y * (2 ^ s.l1 * 2 ^ s.l2) ≤ z * (2 ^ s.l1 * 2 ^ s.l2) := mul_le_mul_of_nonneg_right dyz (by positivity)
    nlinarith
  · have hc : 0 < s.c0 := by
      by_contra hc; push Not at hc; have : s.c0 = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l0 := Nat.two_pow_pos _; simp at h <;> omega
    have a1 := lowc _ _ _ hx1 hc
    have a2 := upc _ _ _ hz2
    have a3 : ((s.c2 : ℝ) + 1) * 2 ^ s.l0 ≤ s.c0 * 2 ^ s.l2 := by exact_mod_cast h
    have b1 := mul_lt_mul_of_pos_right a1 p2
    have b2 := mul_le_mul_of_nonneg_right a2 p0.le
    have b3 : x * (2 ^ s.l0 * 2 ^ s.l2) ≤ z * (2 ^ s.l0 * 2 ^ s.l2) := mul_le_mul_of_nonneg_right (le_trans dxy dyz) (by positivity)
    nlinarith
theorem mask_fields (P : Par) (T : ℕ) (hT : T ≤ P.L.V) (hV : 0 < P.L.V) (f : ℕ → ℕ) (hf : ∀ φ < P.L.F, f φ < 2 ^ P.L.V)
    (h : (packF P.L.V f P.L.F &&& maskT P T) == packF P.L.V f P.L.F) : ∀ φ < P.L.F, f φ < 2 ^ T := by
  unfold maskT at h
  rw [repC_packF _ _ _ hV] at h
  exact packF_valid P.L.V T f P.L.F hT hf (by simpa using h)
theorem chk_sound (P : Par) (hP : P.ok = true) (Q : IPoly3) : ∀ (T : Tr) (s : St), chk P s T = true → Good P Q s
  | .sk, s, h => fun _ x y z hb hd => (skip_sound s h x y z hb hd).elim
  | .la, s, h => by
    intro hinv x y z hb hd
    unfold Par.ok at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨⟨⟨⟨⟨hV, _⟩, _⟩, _⟩, hBV⟩, hTX⟩, _⟩ := hP
    obtain ⟨⟨f, hX, hf, hg⟩, _⟩ := hinv
    have hfV : ∀ φ < P.L.F, f φ < 2 ^ P.L.V := fun φ hφ =>
      lt_of_lt_of_le (hf φ hφ) (Nat.pow_le_pow_right (by norm_num) hBV)
    unfold chk leafA at h
    rw [hX] at h
    have hT := mask_fields P P.TX hTX hV f hfV h
    obtain ⟨tx, ex⟩ := inBox1_t _ _ _ hb.1
    obtain ⟨ty, ey⟩ := inBox1_t _ _ _ hb.2.1
    obtain ⟨tz, ez⟩ := inBox1_t _ _ _ hb.2.2
    have hb2 := hg _ _ _ tx ty tz
    have hc := bsum_comb P.L P.KX P.KX f f 1 0 0 (fun φ hφ => by
      have := hT φ hφ
      have h1 : (f φ : ℝ) ≤ P.KX := by unfold Par.KX; exact_mod_cast (by omega : f φ ≤ 2 ^ P.TX - 1)
      linarith) tx ty tz
    unfold gfun at hb2
    rw [← ex, ← ey, ← ez] at hb2
    have : (2 : ℝ) ^ P.EX / 2 ^ P.NX * eval3 Q x y z ≤ 0 := by linarith
    have hp : (0 : ℝ) < 2 ^ P.EX / 2 ^ P.NX := by positivity
    nlinarith
  | .lb, s, h => by
    intro hinv x y z hb hd
    unfold Par.ok at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨⟨⟨⟨⟨hV, _⟩, _⟩, _⟩, hBV⟩, _⟩, hTD⟩ := hP
    obtain ⟨_, ⟨f, hX, hf, hg⟩⟩ := hinv
    have hfV : ∀ φ < P.L.F, f φ < 2 ^ P.L.V := fun φ hφ =>
      lt_of_lt_of_le (hf φ hφ) (Nat.pow_le_pow_right (by norm_num) hBV)
    unfold chk leafB at h
    rw [hX] at h
    have hT := mask_fields P P.TD hTD hV f hfV h
    obtain ⟨tx, ex⟩ := inBox1_t _ _ _ hb.1
    obtain ⟨ty, ey⟩ := inBox1_t _ _ _ hb.2.1
    obtain ⟨tz, ez⟩ := inBox1_t _ _ _ hb.2.2
    have hb2 := hg _ _ _ tx ty tz
    have hc := bsum_comb P.L P.KD P.KD f f 0 1 (-1) (fun φ hφ => by
      have := hT φ hφ
      have h1 : (f φ : ℝ) + 1 ≤ P.KD := by unfold Par.KD; exact_mod_cast (by omega : f φ + 1 ≤ 2 ^ P.TD)
      linarith) tx ty tz
    unfold gfun at hb2
    rw [← ex, ← ey, ← ez, eval3_DET] at hb2
    have hp : (0 : ℝ) < 2 ^ P.ED / 2 ^ P.ND := by positivity
    have : 0 ≤ (2 : ℝ) ^ P.ED / 2 ^ P.ND * detX x y z := mul_nonneg hp.le hd.2.2.2.2
    linarith
  | .lc a t, s, h => by
    intro hinv x y z hb hd
    have hP' := hP
    unfold Par.ok at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨⟨⟨⟨⟨hV, _⟩, _⟩, _⟩, hBV⟩, _⟩, _⟩ := hP
    obtain ⟨⟨f, hX, hf, hg⟩, ⟨d, hD, hdb, hgd⟩⟩ := hinv
    unfold chk leafC at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hK, hov⟩, hm⟩ := h
    set c0 := 2 ^ (P.L.V - 1) - 1 - (2 ^ t * P.KX + a * P.KD) with hc0
    have hZ : (s.X <<< t) + a * s.D + repC c0 P.L.V P.L.F =
        packF P.L.V (fun φ => f φ * 2 ^ t + d φ * a + c0) P.L.F := by
      rw [hX, hD, Nat.shiftLeft_eq, packF_mul, mul_comm a, packF_mul, repC_packF _ _ _ hV, packF_add, packF_add]
    have hzV : ∀ φ < P.L.F, f φ * 2 ^ t + d φ * a + c0 < 2 ^ P.L.V := by
      intro φ hφ
      have a1 : f φ * 2 ^ t ≤ 2 ^ t * (2 ^ P.L.B - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by have := hf φ hφ; omega)
      have a2 : d φ * a ≤ a * (2 ^ P.L.B - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by have := hdb φ hφ; omega)
      omega
    rw [hZ] at hm
    have hT := mask_fields P (P.L.V - 1) (by omega) hV _ hzV (by simpa using hm)
    have hfield : ∀ φ < P.L.F, f φ * 2 ^ t + d φ * a ≤ 2 ^ t * P.KX + a * P.KD := by
      intro φ hφ
      have := hT φ hφ
      have h1 : 1 ≤ 2 ^ (P.L.V - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨tx, ex⟩ := inBox1_t _ _ _ hb.1
    obtain ⟨ty, ey⟩ := inBox1_t _ _ _ hb.2.1
    obtain ⟨tz, ez⟩ := inBox1_t _ _ _ hb.2.2
    have hb1 := hg _ _ _ tx ty tz
    have hb2 := hgd _ _ _ tx ty tz
    have hc := bsum_comb P.L P.KX P.KD f d (2 ^ t) a 0 (fun φ hφ => by
      have := hfield φ hφ
      have h1 : ((f φ * 2 ^ t + d φ * a : ℕ) : ℝ) ≤ ((2 ^ t * P.KX + a * P.KD : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h1
      linarith) tx ty tz
    unfold gfun at hb1 hb2
    rw [← ex, ← ey, ← ez] at hb1 hb2
    rw [eval3_DET] at hb2
    have hp : (0 : ℝ) < 2 ^ P.EX / 2 ^ P.NX := by positivity
    have hpt : (0 : ℝ) < 2 ^ t := by positivity
    have ha : (0 : ℝ) ≤ a := by positivity
    have hdet : 0 ≤ (2 : ℝ) ^ P.ED / 2 ^ P.ND * detX x y z := mul_nonneg (by positivity) hd.2.2.2.2
    have h1 : (2 : ℝ) ^ t * (2 ^ P.EX / 2 ^ P.NX * eval3 Q x y z) ≤ (2 : ℝ) ^ t * bsum P.L P.KX f (x * 2 ^ s.l0 - s.c0)
        (y * 2 ^ s.l1 - s.c1) (z * 2 ^ s.l2 - s.c2) := mul_le_mul_of_nonneg_left hb1 hpt.le
    have h2 : (a : ℝ) * (2 ^ P.ED / 2 ^ P.ND * detX x y z) ≤ (a : ℝ) * bsum P.L P.KD d (x * 2 ^ s.l0 - s.c0)
        (y * 2 ^ s.l1 - s.c1) (z * 2 ^ s.l2 - s.c2) := mul_le_mul_of_nonneg_left hb2 ha
    have h3 : 0 ≤ (a : ℝ) * (2 ^ P.ED / 2 ^ P.ND * detX x y z) := mul_nonneg ha hdet
    have h4 : (2 : ℝ) ^ t * (2 ^ P.EX / 2 ^ P.NX * eval3 Q x y z) ≤ 0 := by linarith
    have h5 : 0 < (2 : ℝ) ^ t * (2 ^ P.EX / 2 ^ P.NX) := mul_pos hpt hp
    nlinarith
  | .nd ax l r, s, h => by
    unfold chk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hax, hl⟩, hr⟩ := h
    exact good_split P hP Q s ax hax (chk_sound P hP Q l _ hl) (chk_sound P hP Q r _ hr)
def rootSt (P : Par) (Q : IPoly3) : St :=
  ⟨rootX Q P.L.V P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX, rootX DETpoly P.L.V P.L.m0 P.L.m1 P.L.m2 P.ED P.ND P.KD, 0, 0, 0, 0, 0, 0⟩
theorem rootSt_inv (P : Par) (Q : IPoly3) (hs : shapeOK Q P.L.m0 P.L.m1 P.L.m2 = true)
    (hX : allB (fun i => slabOK Q P.L.B P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX i) (P.L.m0 + 1) = true)
    (hD : allB (fun i => slabOK DETpoly P.L.B P.L.m0 P.L.m1 P.L.m2 P.ED P.ND P.KD i) (P.L.m0 + 1) = true)
    (hDs : shapeOK DETpoly P.L.m0 P.L.m1 P.L.m2 = true) :
    InvSt P Q (rootSt P Q) := by
  have e : ∀ (R : IPoly3) (σ : ℝ), gfun R σ (rootSt P Q) = fun x y z => σ * eval3 R x y z := by
    intro R σ; funext x y z; simp [gfun, rootSt]
  unfold InvSt
  rw [e, e]
  exact ⟨root_inv P.L Q P.EX P.NX P.KX hs hX, root_inv P.L DETpoly P.ED P.ND P.KD hDs hD⟩
theorem cover_of_good (P : Par) (Q : IPoly3) (s : St) (hs0 : s = rootSt P Q)
    (hs : shapeOK Q P.L.m0 P.L.m1 P.L.m2 = true)
    (hX : allB (fun i => slabOK Q P.L.B P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX i) (P.L.m0 + 1) = true)
    (hD : allB (fun i => slabOK DETpoly P.L.B P.L.m0 P.L.m1 P.L.m2 P.ED P.ND P.KD i) (P.L.m0 + 1) = true)
    (hDs : shapeOK DETpoly P.L.m0 P.L.m1 P.L.m2 = true) (hg : Good P Q s) :
    ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 3 / 4 → 0 ≤ detX x y z → eval3 Q x y z ≤ 0 := by
  intro x y z h0 h1 h2 h3 h4
  subst hs0
  refine hg (rootSt_inv P Q hs hX hD hDs) x y z ?_ ⟨h0, h1, h2, h3, h4⟩
  have ib : ∀ p : ℝ, 0 ≤ p → p ≤ 3 / 4 → InBox1 0 0 p := by
    intro p hp0 hp1
    refine ⟨?_, by simp; linarith⟩
    rcases hp0.lt_or_eq with h | h
    · left; simpa using h
    · right; exact ⟨h.symm, rfl⟩
  exact ⟨ib x h0 (by linarith), ib y (by linarith) (by linarith), ib z (by linarith) h3⟩
theorem cover_of_chk (P : Par) (hP : P.ok = true) (Q : IPoly3) (T : Tr)
    (hs : shapeOK Q P.L.m0 P.L.m1 P.L.m2 = true)
    (hX : allB (fun i => slabOK Q P.L.B P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX i) (P.L.m0 + 1) = true)
    (hD : allB (fun i => slabOK DETpoly P.L.B P.L.m0 P.L.m1 P.L.m2 P.ED P.ND P.KD i) (P.L.m0 + 1) = true)
    (hDs : shapeOK DETpoly P.L.m0 P.L.m1 P.L.m2 = true) (hc : chk P (rootSt P Q) T = true) :
    ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 3 / 4 → 0 ≤ detX x y z → eval3 Q x y z ≤ 0 :=
  cover_of_good P Q _ rfl hs hX hD hDs (chk_sound P hP Q T _ hc)
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
