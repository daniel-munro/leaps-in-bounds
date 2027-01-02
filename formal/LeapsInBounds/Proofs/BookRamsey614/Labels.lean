module

public import LeapsInBounds.Proofs.BookRamsey614.Corners

@[expose] public section

/-!
# Transport of adjacency and squares to the ordered vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {f : ℕ → V} {c i j v r : ℕ}

variable (n : Naming A o c f)
include n

theorem Naming.equal (hi : i < 18) (hj : j < 18) : f i = f j ↔ i = j :=
  ⟨n.inj _ hi _ hj,congrArg f⟩

theorem Naming.ne (hi : i < 18) (hj : j < 18) (e : i ≠ j) : f i ≠ f j :=
  fun q => e (n.inj _ hi _ hj q)

theorem Naming.length (h : Root A o) (hi : i < 18) :
    ((adj (link A f) 18 i).card:ℤ) = 5 - D A o (f i) := by
  rw [← h.count (n.into _ hi)]
  apply congrArg Nat.cast
  refine card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj,a⟩ := mem_adj.mp hj
    exact mem_inter.mpr ⟨n.into _ hj,mem_N.mpr a⟩
  · intro j hj k hk eq
    exact n.inj _ (mem_adj.mp hj).1 _ (mem_adj.mp hk).1 eq
  intro x hx
  obtain ⟨hx,a⟩ := mem_inter.mp hx
  obtain ⟨j,jb,hj⟩ := n.onto _ hx
  exact ⟨j,mem_adj.mpr ⟨jb,by rw [link,hj];exact mem_N.mp a⟩,hj⟩

theorem Naming.count (i j : ℕ) :
    (both (link A f) i j).card = (co A o (f i) (f j)).card := by
  refine card_bij (fun t _ => f t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,a⟩ := mem_both.mp ht
    exact mem_co.mpr ⟨n.into _ ht,a⟩
  · intro t ht k hk eq
    exact n.inj _ (mem_both.mp ht).1 _ (mem_both.mp hk).1 eq
  intro x hx
  obtain ⟨hx,a⟩ := mem_co.mp hx
  obtain ⟨t,tb,ht⟩ := n.onto _ hx
  exact ⟨t,mem_both.mpr ⟨tb,by rw [link,link,ht];exact a⟩,ht⟩

theorem Naming.square (p : Box (link A f) v j i r) :
    Square A o (f v) (f j) (f i) (f r) := by
  obtain ⟨a,x⟩ := mem_both.mp p.left
  obtain ⟨b,y⟩ := mem_both.mp p.right
  exact ⟨n.into _ p.one,n.into _ p.two,n.ne p.one p.two p.apart,
    mem_co.mpr ⟨n.into _ a,x⟩,mem_co.mpr ⟨n.into _ b,y⟩,n.ne a b p.diff⟩

theorem Naming.member (p : Box (link A f) v j i r) {s : ℕ} (hs : s < 18) :
    s ∈ cell v j i r ↔ f s ∈ points (f v) (f j) (f i) (f r) := by
  simp only [cell,points,mem_insert,mem_singleton,n.equal hs p.one,n.equal hs p.two,
    n.equal hs (mem_both.mp p.left).1,n.equal hs (mem_both.mp p.right).1]

theorem Naming.overlap {u a b w : ℕ}
    (p : Box (link A f) v j i r) (q : Box (link A f) w u a b)
    (h : ¬ Disjoint (points (f v) (f j) (f i) (f r)) (points (f w) (f u) (f a) (f b))) :
    ¬ Disjoint (cell v j i r) (cell w u a b) := by
  intro d
  apply h
  have e (v j i r : ℕ) : points (f v) (f j) (f i) (f r) = (cell v j i r).image f := by
    simp [points,cell]
  rw [e,e]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,e⟩ := mem_image.mp hy
  have z := n.inj _ (q.inside ht) _ (p.inside hs) e
  subst t
  exact disjoint_left.mp d hs ht

theorem Naming.triangle (h : Root A o) (i j k : ℕ) (hi : i < 18) (hj : j < 18)
    (hk : k < 18) (a : link A f i j = 1) (b : link A f i k = 1) : link A f j k = 0 :=
  h.independent (n.into _ hj) (n.into _ hk) (n.into _ hi)
    ((h.ok.symm _ _).trans a) ((h.ok.symm _ _).trans b)
end LeapsInBounds.Proofs.BookRamsey614
