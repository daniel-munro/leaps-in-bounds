module

public import LeapsInBounds.Proofs.BookRamsey418.Girth

@[expose] public section

/-!
# The fourteen tree vertices and the two remaining labels
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


/-- Labels 0 and 1 root the two halves. Labels 2 through 5 are the children,
    6 through 13 the leaves and 14 and 15 the remaining vertices. -/
def parent (i : I) : I := ⟨(i.val-2)/2,by omega⟩

def Frame (G : Pattern) : Prop := ∀ i : I, 0 < i.val → i.val < 14 → G (parent i) i

def Fits (A : V → V → ℤ) (o : V) (G : Pattern) : Prop :=
  Frame G ∧ ∃ f, Label A o f G

theorem Label.map {o : V} {f : I → V} {G : Pattern} (L : Label A o f G)
    {π : I → I} (inj : Function.Injective π) : Label A o (f ∘ π) (fun i j => G (π i) (π j)) :=
  ⟨L.one.comp inj,fun i => L.root (π i),fun i j => L.edge (π i) (π j)⟩

theorem frame_exists {o : V} (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o) :
    ∃ G, Fits A o G := by
  obtain ⟨x,hx,sx,y,hy,sy⟩ := solid_edge h hk cl
  have ox := mem_redNeighbors.mp hx
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  obtain ⟨a,b,c,d,p,q,r,s,t,u,v,w,xa,xb,yc,yd,ap,aq,br,bs,ct,cu,dv,dw,adj,nd⟩ :=
    BookRamseyRow4.double_tree (n:=18) h ox oy xy
      ((BookRamseyRow4.common_eq_cX h _ _).symm.trans sx.1)
      ((BookRamseyRow4.common_eq_cX h _ _).symm.trans sy.1)
      (fun i oi xi => (BookRamseyRow4.common_eq_cX h _ _).symm.trans
        (sx.2 i (mem_redCommon.mpr ⟨oi,xi⟩)))
      (fun i oi yi => (BookRamseyRow4.common_eq_cX h _ _).symm.trans
        (sy.2 i (mem_redCommon.mpr ⟨oi,yi⟩)))
      (fun i j oi oj xi xj => cl x ox i (mem_redCommon.mpr ⟨oi,xi⟩) j (mem_redCommon.mpr ⟨oj,xj⟩))
      (fun i j oi oj yi yj => cl y oy i (mem_redCommon.mpr ⟨oi,yi⟩) j (mem_redCommon.mpr ⟨oj,yj⟩))
      (four_bound hk) (five_bound hk)
  let l := [x,y,a,b,c,d,p,q,r,s,t,u,v,w]
  have sub : l.toFinset ⊆ redNeighbors A o := by
    intro i hi
    exact mem_redNeighbors.mpr (adj i (List.mem_toFinset.mp hi))
  have two : (redNeighbors A o \ l.toFinset).card = 2 := by
    have lc : l.length = 14 := rfl
    have hc := card_redNeighbors h o
    rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nd,lc]
    omega
  obtain ⟨m,n,ne,eq⟩ := card_eq_two.mp two
  have outside (i : V) (hi : i ∈ [m,n]) : A o i = 1 ∧ i ∉ l := by
    have mem : i ∈ redNeighbors A o \ l.toFinset := by rw [eq]; simpa using hi
    simpa using mem_sdiff.mp mem
  have nd' : (l ++ [m,n]).Nodup := by
    refine List.nodup_append.mpr ⟨nd, by simp [ne],?_⟩
    intro i hi j hj ij
    exact (outside j hj).2 (ij ▸ hi)
  let f : I → V := fun i => (l ++ [m,n]).get i
  have inj : Function.Injective f := fun i j e => nd'.get_inj_iff.mp e
  let G : Pattern := fun i j => decide (A (f i) (f j) = 1)
  refine ⟨G,?_,f,inj,?_,?_⟩
  · intro i lo hi
    apply decide_eq_true
    fin_cases i <;> first
      | exact xy | exact xa | exact xb | exact yc | exact yd
      | exact ap | exact aq | exact br | exact bs | exact ct | exact cu | exact dv | exact dw
      | (first | solve | norm_num at lo | norm_num at hi)
  · intro i
    rcases List.mem_append.mp ((l ++ [m,n]).get_mem i) with z|z
    · exact adj _ z
    · exact (outside _ z).1
  · intro i j
    rcases h.binary (f i) (f j) with z|z <;> simp [G,z]

end LeapsInBounds.Proofs.BookRamsey418
