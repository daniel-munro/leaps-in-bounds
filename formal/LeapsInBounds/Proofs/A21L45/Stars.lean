import LeapsInBounds.Proofs.A21L45.Odd
namespace A21L45
open Finset
set_option maxHeartbeats 3000000
variable {x : Code} {i j k : R}

/-- Select all arms other than a designated one. -/
theorem otherArms (x : Code) (e : D x i j = 16) (h : deg x 16 i = 3) :
    ∃ k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ D x i k = 16 ∧ D x i l = 16 := by
  obtain ⟨k,l,ne,kj,lj,ek,el⟩ := next_two x ((Dsymm x j i).trans e) h
  exact ⟨k,l,kj.symm,lj.symm,ne,ek,el⟩

/-- Odd combination of weight 17, squared norm at most 5. -/
theorem noBranch3 (g : Good x) (ej : D x i j = 16) (hi : deg x 16 i = 3)
    (hc : deg x 14 i = 3) : deg x 16 j ≤ 2 := by
  have hh := degCap g j
  have hf := starLeaf g ((Dsymm x j i).trans ej)
  by_contra bad
  obtain ⟨k,l,jk,jl,kl,ek,el⟩ := otherArms x ej hi
  obtain ⟨u,v,uv,ui,vi,ju,jv⟩ := next_two x ej (by omega)
  have iu := ends10 g ej ju ui; have iv := ends10 g ej jv vi
  rw [deg_count] at hc
  obtain ⟨a,b,c,ab,ac,bc,Q⟩ := card_eq_three.mp (show (univ.filter fun j => D x i j = 14).card = 3 by omega)
  have ea := (mem_filter.mp (show a ∈ univ.filter fun j => D x i j = 14 by rw [Q]; simp)).2
  have eb := (mem_filter.mp (show b ∈ univ.filter fun j => D x i j = 14 by rw [Q]; simp)).2
  have ec := (mem_filter.mp (show c ∈ univ.filter fun j => D x i j = 14 by rw [Q]; simp)).2
  have djk := (g j k jk).1
  have djl := (g j l jl).1
  have dja := (g j a (by intro h; have t := congrArg (D x i) h; omega)).1
  have djb := (g j b (by intro h; have t := congrArg (D x i) h; omega)).1
  have djc := (g j c (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkl := (g k l kl).1
  have dka := (g k a (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkb := (g k b (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkc := (g k c (by intro h; have t := congrArg (D x i) h; omega)).1
  have dku := (g k u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkv := (g k v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dla := (g l a (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlb := (g l b (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlc := (g l c (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlu := (g l u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlv := (g l v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dab := (g a b ab).1
  have dac := (g a c ac).1
  have dau := (g a u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dav := (g a v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbc := (g b c bc).1
  have dbu := (g b u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbv := (g b v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dcu := (g c u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dcv := (g c v (by intro h; have t := congrArg (D x i) h; omega)).1
  have duv := (g u v uv).1
  have bound := oddBound x [(i,5),(j,3),(k,2),(l,2),(a,1),(b,1),(c,1),(u,1),(v,1)] (by norm_num [mass])
  simp only [gram,against,dot_dist] at bound
  omega

/-- Odd combination of weight 19, squared norm at most 13. -/
theorem uniqueBranch2 (g : Good x) (ej : D x i j = 16) (ek : D x i k = 16)
    (hi : deg x 16 i = 3) (hc : deg x 14 i = 2) (hj : deg x 16 j = 3)
    (hk : deg x 16 k = 3) : j = k := by
  by_contra jk
  obtain ⟨l,jl,kl,el⟩ : ∃ l, j ≠ l ∧ k ≠ l ∧ D x i l = 16 := by
    obtain ⟨r,s,jr,js,rs,er,es⟩ := otherArms x ej hi
    by_cases h : k=r
    · subst k; exact ⟨s,js,rs,es⟩
    · exact ⟨r,jr,h,er⟩
  obtain ⟨u,v,uv,ui,vi,ju,jv⟩ := next_two x ej hj
  obtain ⟨w,z,wz,wi,zi,kw,kz⟩ := next_two x ek hk
  have iu := ends10 g ej ju ui; have iv := ends10 g ej jv vi
  have iw := ends10 g ek kw wi; have iz := ends10 g ek kz zi
  rw [deg_count] at hc
  obtain ⟨a,b,ab,Q⟩ := card_eq_two.mp (show (univ.filter fun j => D x i j = 14).card = 2 by omega)
  have ea := (mem_filter.mp (show a ∈ univ.filter fun j => D x i j = 14 by rw [Q]; simp)).2
  have eb := (mem_filter.mp (show b ∈ univ.filter fun j => D x i j = 14 by rw [Q]; simp)).2
  have djk := (g j k jk).1
  have djl := (g j l jl).1
  have dja := (g j a (by intro h; have t := congrArg (D x i) h; omega)).1
  have djb := (g j b (by intro h; have t := congrArg (D x i) h; omega)).1
  have djw := (g j w (by intro h; have t := congrArg (D x i) h; omega)).1
  have djz := (g j z (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkl := (g k l kl).1
  have dka := (g k a (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkb := (g k b (by intro h; have t := congrArg (D x i) h; omega)).1
  have dku := (g k u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dkv := (g k v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dla := (g l a (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlb := (g l b (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlu := (g l u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlv := (g l v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlw := (g l w (by intro h; have t := congrArg (D x i) h; omega)).1
  have dlz := (g l z (by intro h; have t := congrArg (D x i) h; omega)).1
  have dab := (g a b ab).1
  have dau := (g a u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dav := (g a v (by intro h; have t := congrArg (D x i) h; omega)).1
  have daw := (g a w (by intro h; have t := congrArg (D x i) h; omega)).1
  have daz := (g a z (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbu := (g b u (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbv := (g b v (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbw := (g b w (by intro h; have t := congrArg (D x i) h; omega)).1
  have dbz := (g b z (by intro h; have t := congrArg (D x i) h; omega)).1
  have duv := (g u v uv).1
  have duw := (g u w (distinctTips g ej ek el jk jl kl ju kw ui)).1
  have duz := (g u z (distinctTips g ej ek el jk jl kl ju kz ui)).1
  have dvw := (g v w (distinctTips g ej ek el jk jl kl jv kw vi)).1
  have dvz := (g v z (distinctTips g ej ek el jk jl kl jv kz vi)).1
  have dwz := (g w z wz).1
  have bound := oddBound x [(i,5),(j,3),(k,3),(l,2),(a,1),(b,1),(u,1),(v,1),(w,1),(z,1)] (by norm_num [mass])
  simp only [gram,against,dot_dist] at bound
  omega

end A21L45