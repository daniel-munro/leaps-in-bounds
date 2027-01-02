import LeapsInBounds.Proofs.ZSixPairs

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

variable {M : Board 36} {i j k p a b c : I} {S T : Finset I}

structure Words (M : Board 36) extends Pairs M where
  word : I → ℕ
  here : ∀ j ∈ low (flipBoard M), word j ∈ pool
  bits : ∀ j ∈ low (flipBoard M), ∀ z, (word j).testBit z ↔
    ∃ i ∈ low M, M i j = true ∧ val i = z

theorem words (h : Full M) : Nonempty (Words M) := by
  obtain ⟨L⟩ := pairs h
  have g (j : I) : ∃ a : ℕ, j ∈ low (flipBoard M) → a ∈ pool ∧
      ∀ z, a.testBit z ↔ ∃ i ∈ low M, M i j = true ∧ L.val i = z := by
    by_cases m : j ∈ low (flipBoard M)
    · let U := part (flipBoard M) j (low M)
      let V := U.image L.val
      have c : V.card = 4 := by
        rw [show V=U.image L.val from rfl,card_image_of_injOn (s:=U) (fun i hi k hk =>
          L.inj i (mem_inter.mp hi).2 k (mem_inter.mp hk).2)]
        exact low_low (reverse h) m
      have cl : clean V := by
        intro x hx y hy ne
        obtain ⟨i,ii,rfl⟩ := mem_image.mp hx
        obtain ⟨k,kk,rfl⟩ := mem_image.mp hy
        exact L.disjoint i (mem_inter.mp ii).2 k (mem_inter.mp kk).2
          (fun e => ne (congrArg L.val e)) j m
          ((mem_adj (M:=flipBoard M)).mp (mem_inter.mp ii).1)
          ((mem_adj (M:=flipBoard M)).mp (mem_inter.mp kk).1)
      have inside (z : ℕ) (mz : z ∈ V) : z ∈ labels := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp mz
        exact L.member x (mem_inter.mp hx).2
      obtain ⟨a,r,d⟩ := fill_all c cl inside
      rw [known_pool] at r
      refine ⟨a,fun _ => ⟨r,fun z => ?_⟩⟩
      rw [d,mem_image]
      constructor
      · rintro ⟨i,u,t⟩
        exact ⟨i,(mem_inter.mp u).2,((mem_adj (M:=flipBoard M)).mp (mem_inter.mp u).1),t⟩
      rintro ⟨i,u,t,s⟩
      exact ⟨i,mem_inter.mpr ⟨mem_adj.mpr t,u⟩,s⟩
    exact ⟨0,fun x => False.elim (m x)⟩
  choose v e using g
  exact ⟨⟨L,v,fun j mj => (e j mj).1,fun j mj => (e j mj).2⟩⟩

namespace Words
variable (L : Words M)

theorem decode (x : j ∈ low (flipBoard M)) (y : k ∈ low (flipBoard M))
    {z : ℕ} (p : (L.word j).testBit z) (q : (L.word k).testBit z) :
    ∃ i ∈ low M, M i j = true ∧ M i k = true ∧ L.val i = z := by
  obtain ⟨i,mi,v,b⟩ := (L.bits j x z).mp p
  obtain ⟨a,ma,w,c⟩ := (L.bits k y z).mp q
  have s := L.inj i mi a ma (b.trans c.symm)
  subst a
  exact ⟨i,mi,v,w,b⟩

theorem weak (h : Full M) (x : j ∈ low (flipBoard M)) (y : k ∈ low (flipBoard M))
    (ne : j ≠ k) : ok (L.word j) (L.word k) := by
  apply single
  intro z jz kz w jw kw
  obtain ⟨r,_,a,b,u⟩ := L.decode x y jz kz
  obtain ⟨s,_,c,d,v⟩ := L.decode x y jw kw
  have t : r=s := only_common (reverse h) ne a b c d
  subst s
  exact u.symm.trans v

theorem apart (h : Full M) (ui : i ∈ high M) (x : j ∈ adj M i) (y : k ∈ adj M i)
    (ne : j ≠ k) : L.word j &&& L.word k = 0 := by
  apply disjoint_bits
  intro z jz kz
  obtain ⟨r,ur,a,b,_⟩ := L.decode (high_column h ui x) (high_column h ui y) jz kz
  have ir : i ≠ r := by rintro rfl;exact (low_iff h).mp ur ui
  exact ne (only_common h ir (mem_adj.mp x) a (mem_adj.mp y) b)

theorem inj_word (h : Full M) (ui : i ∈ high M) (x : j ∈ adj M i)
    (y : k ∈ adj M i) (e : L.word j = L.word k) : j=k := by
  by_contra ne
  have a := L.apart h ui x y ne
  rw [e,Nat.and_self] at a
  have p : 0 ∈ pool := a ▸ L.here k (high_column h ui y)
  exact (by decide : 0 ∉ pool) p

def star (i : I) := (adj M i).image L.word

theorem star_size (h : Full M) (ui : i ∈ high M) : (L.star i).card=7 := by
  unfold star
  rw [card_image_of_injOn (fun _ x _ y => L.inj_word h ui x y)]
  exact high_deg.mp ui

theorem star_clean (h : Full M) (ui : i ∈ high M) : clean (L.star i) := by
  intro x hx y hy ne
  obtain ⟨j,mj,rfl⟩ := mem_image.mp hx
  obtain ⟨k,mk,rfl⟩ := mem_image.mp hy
  exact L.apart h ui mj mk (fun eq => ne (congrArg L.word eq))

theorem covered (h : Full M) (ui : i ∈ high M) {z : ℕ} (mz : z ∈ labels) :
    ∃ j ∈ adj M i, L.word j ∈ bucket z := by
  obtain ⟨k,mk,v⟩ := all_labels h L.toPairs mz
  obtain ⟨j,mj,w⟩ := share h ui mk
  have p := high_column h ui mj
  exact ⟨j,mj,List.mem_filter.mpr ⟨L.here j p,(L.bits j p z).mpr ⟨k,mk,w,v⟩⟩⟩
end Words

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
