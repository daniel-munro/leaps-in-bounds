import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Check
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
inductive TT where
  | lf : TT
  | nd : TT → TT → TT
def TT.ps : TT → List (List Bool)
  | .lf => [[]]
  | .nd l r => l.ps.map (false :: ·) ++ r.ps.map (true :: ·)
def dTT : ℕ → ℕ → TT × ℕ
  | 0, n => (.lf, n)
  | f + 1, n =>
    if n % 2 = 1 then
      match dTT f (n / 2) with
      | (l, n1) => match dTT f n1 with
        | (r, n2) => (.nd l r, n2)
    else (.lf, n / 2)
def tt (n : ℕ) : TT := (dTT 64 n).1
def dtr : ℕ → ℕ → ℕ → Tr × ℕ
  | 0, _, n => (.sk, n)
  | f + 1, d, n =>
    if n % 2 = 1 then
      match dtr f (d + 1) (n / 2) with
      | (l, n1) => match dtr f (d + 1) n1 with
        | (r, n2) => (.nd (d % 3) l r, n2)
    else if n / 2 % 4 = 0 then (.sk, n / 8)
    else if n / 2 % 4 = 1 then (.la, n / 8)
    else if n / 2 % 4 = 2 then (.lb, n / 8)
    else (.lc (n / 8 % 2 ^ 40) (n / 8 / 2 ^ 40 % 64), n / 8 / 2 ^ 46)
def walk (P : Par) : ℕ → St → List Bool → St
  | _, s, [] => s
  | d, s, b :: p => walk P (d + 1) (if b then chR P (d % 3) s else chL P (d % 3) s) p
def chkP (P : Par) (s : St) (p : List Bool) (n : ℕ) : Bool :=
  chk P (walk P 0 s p) (dtr 64 p.length n).1
theorem top_good (P : Par) (hP : P.ok = true) (Q : IPoly3) :
    ∀ (T : TT) (d : ℕ) (s : St), (∀ p ∈ T.ps, Good P Q (walk P d s p)) → Good P Q s
  | .lf, _, _, h => h [] (by simp [TT.ps])
  | .nd l r, d, s, h =>
    good_split P hP Q s (d % 3) (Nat.mod_lt _ (by norm_num))
      (top_good P hP Q l (d + 1) _ fun p hp => h (false :: p) (by simp [TT.ps, hp]))
      (top_good P hP Q r (d + 1) _ fun p hp => h (true :: p) (by simp [TT.ps, hp]))
theorem good_chunks (P : Par) (hP : P.ok = true) (Q : IPoly3) (s : St) (T : TT) (cs : List ℕ) (n : ℕ)
    (hn : T.ps.length = n) (h : ∀ k < n, chkP P s (T.ps.getD k []) (cs.getD k 0) = true) : Good P Q s :=
  top_good P hP Q T 0 s fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have := h k (hn ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at this
    exact chk_sound P hP Q _ _ this
theorem rj {p : ℕ → Prop} {a b c : ℕ} (h1 : ∀ k, a ≤ k → k < b → p k) (h2 : ∀ k, b ≤ k → k < c → p k) :
    ∀ k, a ≤ k → k < c → p k := fun k h h' => (Nat.lt_or_ge k b).elim (h1 k h) (h2 k · h')
theorem r1 {p : ℕ → Prop} {a : ℕ} (h : p a) : ∀ k, a ≤ k → k < a + 1 → p k := fun k h1 h2 => by
  obtain rfl : k = a := by omega
  exact h
def sc3 (c : ℤ) (Q : IPoly3) : IPoly3 := Q.map fun s => s.map fun r => r.map (c * ·)
theorem eval3_sc3 (c : ℤ) (Q : IPoly3) (x y z : ℝ) : eval3 (sc3 c Q) x y z = c * eval3 Q x y z := by
  have h1 : ∀ (r : IPoly1), eval1 (r.map (c * ·)) z = c * eval1 r z := by
    intro r; induction r with
    | nil => simp [eval1]
    | cons a r ih => simp_all [eval1]; ring
  have h2 : ∀ (s : IPoly2), eval2 (s.map fun r => r.map (c * ·)) y z = c * eval2 s y z := by
    intro s; induction s with
    | nil => simp [eval2]
    | cons a s ih => simp_all [eval2]; ring
  unfold sc3; induction Q with
  | nil => simp [eval3]
  | cons a Q ih => simp_all [eval3]; ring
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
