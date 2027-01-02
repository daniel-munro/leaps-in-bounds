module

public import LeapsInBounds.Proofs.BookRamsey418.Branch

@[expose] public section

/-!
# Short closed walks in a labelled neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


/-- Two restrictions preserved by deleting edges. The second forbids
    a five-step closed walk, including one with a repeated vertex. -/
structure Sparse (G : Pattern) : Prop where
  symm : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = false
  quad : ∀ i j a b, i ≠ j → G i a → G a j → G i b → G b j → a = b
  walk : ∀ i j k a b, G i a → G a j → G i b → G b k → G j k → False

theorem Sparse.tri {G : Pattern} (s : Sparse G) {i j k : I}
    (ij : G i j) (jk : G j k) (ik : G i k) : False :=
  s.walk i k i j j ij jk ij ((s.symm j i).trans ij) ((s.symm k i).trans ik)

theorem Sparse.sub {G H : Pattern} (s : Sparse G) (sy : ∀ i j, H i j = H j i)
    (h : ∀ i j, H i j → G i j) : Sparse H where
  symm := sy
  loop i := by
    cases e : H i i with
    | false => rfl
    | true => have := h i i e; simp [s.loop] at this
  quad i j a b ne ia aj ib bj :=
    s.quad i j a b ne (h _ _ ia) (h _ _ aj) (h _ _ ib) (h _ _ bj)
  walk i j k a b ia aj ib bk jk :=
    s.walk i j k a b (h _ _ ia) (h _ _ aj) (h _ _ ib) (h _ _ bk) (h _ _ jk)

variable {o : V} {f : I → V} {G : Pattern}
    (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o) (L : Label A o f G)
include h hk cl L

theorem sparse : Sparse G := by
  have sy (i j : I) : G i j = G j i := by
    have z := h.symm (f i) (f j)
    rw [L.edge,L.edge] at z
    cases e : G i j <;> cases e' : G j i <;> simp [e,e'] at z ⊢
  have lp (i : I) : G i i = false := by
    have z := h.loopless (f i)
    rw [L.edge] at z
    cases e : G i i <;> simp [e] at z ⊢
  have red {i j : I} (r : G i j) : A (f i) (f j) = 1 := by rw [L.edge,r];rfl
  have flip {i j : I} (r : G i j) : G j i := (sy _ _).trans r
  have zig {i j k : I} (ij : G i j) (jk : G j k) : A (f i) (f k) = 0 :=
    cl _ (L.root j) _ (mem_redCommon.mpr ⟨L.root i,red (flip ij)⟩) _
      (mem_redCommon.mpr ⟨L.root k,red jk⟩)
  refine ⟨sy,lp,?_,?_⟩
  · intro i j a b ne ia aj ib bj
    by_contra ab
    exact BookRamseyRow4.no_c4 (n:=18) h (four_bound hk)
      (L.root i) (L.root a) (L.root j) (L.root b) (red ia) (red aj)
      (red (flip bj)) (red (flip ib)) (zig ia aj) (zig (flip ia) ib) (L.one.ne ne) (L.one.ne ab)
  · intro i j k a b ia aj ib bk jk
    have nij : f i ≠ f j := by
      intro e
      have u := zig ib bk
      rw [e,red jk] at u
      contradiction
    have nik : f i ≠ f k := by
      intro e
      have u := zig ia aj
      rw [e,red (flip jk)] at u
      contradiction
    have nak : f a ≠ f k := by
      intro e
      have u := zig ib bk
      rw [← e,red ia] at u
      contradiction
    have nab : f a ≠ f b := by
      intro e
      have u := zig (flip aj) (show G a k by rwa [L.one e])
      rw [red jk] at u
      contradiction
    have njb : f j ≠ f b := by
      intro e
      have u := zig ia aj
      rw [e,red ib] at u
      contradiction
    exact BookRamseyRow4.no_c5 (n:=18) h (five_bound hk)
      (L.root i) (L.root a) (L.root j) (L.root k) (L.root b)
      (red ia) (red aj) (red jk) (red (flip bk)) (red (flip ib))
      (zig ia aj) (zig ib bk) (zig aj jk) (zig (flip ia) ib)
      (zig jk (flip bk)) nij nik nak nab njb

end LeapsInBounds.Proofs.BookRamsey418
