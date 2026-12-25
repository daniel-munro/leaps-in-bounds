import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Check
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
structure St1 where
  X : ℕ
  c : ℕ
  l : ℕ
def chL1 (P : Par) (s : St1) : St1 := ⟨(splitA P.L 0 s.X).1, 2 * s.c, s.l + 1⟩
def chR1 (P : Par) (s : St1) : St1 := ⟨(splitA P.L 0 s.X).2, 2 * s.c + 1, s.l + 1⟩
inductive Tr1 where
  | sk : Tr1
  | la : Tr1
  | nd : Tr1 → Tr1 → Tr1
def chk1 (P : Par) : St1 → Tr1 → Bool
  | s, .sk => decide (3 * 2 ^ s.l ≤ 4 * s.c)
  | s, .la => (s.X &&& maskT P P.TX) == s.X
  | s, .nd l r => chk1 P (chL1 P s) l && chk1 P (chR1 P s) r
noncomputable def gfun1 (q : IPoly1) (σ : ℝ) (s : St1) : ℝ → ℝ → ℝ → ℝ := fun t0 t1 t2 =>
  σ * eval3 (lift1 q) ((s.c + t0) / 2 ^ s.l) t1 t2
def Good1 (P : Par) (q : IPoly1) (s : St1) : Prop :=
  Inv P.L P.KX (gfun1 q (2 ^ P.EX / 2 ^ P.NX) s) s.X → ∀ x, InBox1 s.c s.l x → x ≤ 3 / 4 → eval1 q x ≤ 0
theorem chk1_sound (P : Par) (hP : P.ok = true) (q : IPoly1) : ∀ (T : Tr1) (s : St1), chk1 P s T = true → Good1 P q s
  | .sk, s, h => by
    intro _ x hb hx
    exfalso
    unfold chk1 at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, _⟩ := hb
    have hc : 0 < s.c := by
      by_contra hc; push Not at hc; have : s.c = 0 := by omega
      rw [this] at h; have : 0 < 2 ^ s.l := Nat.two_pow_pos _; omega
    have p0 : (0 : ℝ) < 2 ^ s.l := by positivity
    have a1 : (s.c : ℝ) < x * 2 ^ s.l := by
      rcases h1 with h1 | ⟨_, h1⟩
      · rwa [div_lt_iff₀ p0] at h1
      · omega
    have a2 : (3 : ℝ) * 2 ^ s.l ≤ 4 * s.c := by exact_mod_cast h
    nlinarith
  | .la, s, h => by
    intro hinv x hb hx
    unfold Par.ok at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨⟨⟨⟨⟨hV, _⟩, _⟩, _⟩, hBV⟩, hTX⟩, _⟩ := hP
    obtain ⟨f, hX, hf, hg⟩ := hinv
    have hfV : ∀ φ < P.L.F, f φ < 2 ^ P.L.V := fun φ hφ =>
      lt_of_lt_of_le (hf φ hφ) (Nat.pow_le_pow_right (by norm_num) hBV)
    unfold chk1 at h
    rw [hX] at h
    have hT := mask_fields P P.TX hTX hV f hfV h
    obtain ⟨tx, ex⟩ := inBox1_t _ _ _ hb
    have t0 : I01 0 := ⟨le_rfl, zero_le_one⟩
    have hb2 := hg _ 0 0 tx t0 t0
    have hc := bsum_comb P.L P.KX P.KX f f 1 0 0 (fun φ hφ => by
      have := hT φ hφ
      have h1 : (f φ : ℝ) ≤ P.KX := by unfold Par.KX; exact_mod_cast (by omega : f φ ≤ 2 ^ P.TX - 1)
      linarith) tx t0 t0
    unfold gfun1 at hb2
    rw [← ex, eval3_lift1] at hb2
    have : (2 : ℝ) ^ P.EX / 2 ^ P.NX * eval1 q x ≤ 0 := by linarith
    have hp : (0 : ℝ) < 2 ^ P.EX / 2 ^ P.NX := by positivity
    nlinarith
  | .nd l r, s, h => by
    unfold chk1 at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    have gl := chk1_sound P hP q l _ hl
    have gr := chk1_sound P hP q r _ hr
    intro hinv x hb hx
    have hP' := hP
    unfold Par.ok at hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨⟨⟨⟨⟨hV, h0⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩ := hP
    have sX := inv_split P.L P.KX hV h0 h1 h2 0 (by norm_num) _ _ hinv
    have eL : halfL 0 (gfun1 q (2 ^ P.EX / 2 ^ P.NX) s) = gfun1 q (2 ^ P.EX / 2 ^ P.NX) (chL1 P s) := by
      funext t0 t1 t2; simp only [halfL, gfun1, chL1]; rw [half_left_map]
    have eR : halfR 0 (gfun1 q (2 ^ P.EX / 2 ^ P.NX) s) = gfun1 q (2 ^ P.EX / 2 ^ P.NX) (chR1 P s) := by
      funext t0 t1 t2; simp only [halfR, gfun1, chR1]; rw [half_right_map]
    rw [eL, eR] at sX
    rcases inBox1_split _ _ _ hb with ⟨_, hb'⟩ | ⟨_, hb'⟩
    · exact gl sX.1 x hb' hx
    · exact gr sX.2 x hb' hx
def root1 (P : Par) (q : IPoly1) : St1 := ⟨rootX (lift1 q) P.L.V P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX, 0, 0⟩
theorem cover1_of_good (P : Par) (q : IPoly1) (s : St1) (hs0 : s = root1 P q)
    (hs : shapeOK (lift1 q) P.L.m0 P.L.m1 P.L.m2 = true)
    (hX : allB (fun i => slabOK (lift1 q) P.L.B P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX i) (P.L.m0 + 1) = true)
    (hg : Good1 P q s) : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → eval1 q x ≤ 0 := by
  intro x h0 h1
  subst hs0
  have hinv : Inv P.L P.KX (gfun1 q (2 ^ P.EX / 2 ^ P.NX) (root1 P q)) (root1 P q).X := by
    have e : gfun1 q (2 ^ P.EX / 2 ^ P.NX) (root1 P q) = fun x y z => (2 ^ P.EX / 2 ^ P.NX : ℝ) * eval3 (lift1 q) x y z := by
      funext x y z; simp [gfun1, root1]
    rw [e]
    exact root_inv P.L (lift1 q) P.EX P.NX P.KX hs hX
  refine hg hinv x ⟨?_, by simp [root1]; linarith⟩ h1
  rcases h0.lt_or_eq with h | h
  · left; simpa [root1] using h
  · right; exact ⟨h.symm, rfl⟩
theorem cover1_of_chk (P : Par) (hP : P.ok = true) (q : IPoly1) (T : Tr1)
    (hs : shapeOK (lift1 q) P.L.m0 P.L.m1 P.L.m2 = true)
    (hX : allB (fun i => slabOK (lift1 q) P.L.B P.L.m0 P.L.m1 P.L.m2 P.EX P.NX P.KX i) (P.L.m0 + 1) = true)
    (hc : chk1 P (root1 P q) T = true) : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → eval1 q x ≤ 0 :=
  cover1_of_good P q _ rfl hs hX (chk1_sound P hP q T _ hc)
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
