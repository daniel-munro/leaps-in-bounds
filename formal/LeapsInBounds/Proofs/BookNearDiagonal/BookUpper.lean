import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookNearDiagonal.Portable
namespace BookUpper
open LeapsInBounds.BookRamsey
noncomputable def edge {N : Nat} (G : SimpleGraph (Fin N)) (x y : Nat) : Bool := by
  classical
  exact if hx : x < N then if hy : y < N then decide (G.Adj ⟨x,hx⟩ ⟨y,hy⟩) else false else false
theorem edge_symm (G : SimpleGraph (Fin N)) : ∀ x y, edge G x y = edge G y x := by
  classical
  intro x y
  by_cases hx : x<N <;> by_cases hy : y<N <;> simp [edge,hx,hy,SimpleGraph.adj_comm]
theorem edge_true {G : SimpleGraph (Fin N)} (x y : Fin N) :
    edge G x y = true ↔ G.Adj x y := by
  classical
  simp [edge,x.isLt,y.isLt]
theorem edge_false {G : SimpleGraph (Fin N)} (x y : Fin N) :
    edge G x y = false ↔ ¬ G.Adj x y := by
  classical
  simp [edge,x.isLt,y.isLt]
theorem embed_pages (G H : SimpleGraph (Fin N)) (c : Bool)
    (rel : ∀ x y : Fin N, x ≠ y → edge G x y=c → H.Adj x y)
    (has : BookPortable.Has (List.range N) (edge G) c k) : HasBook H k := by
  classical
  obtain ⟨x,hx,y,hy,xy,color,L,nd,len,sub,adj⟩ := has
  let X : Fin N := ⟨x,List.mem_range.mp hx⟩
  let Y : Fin N := ⟨y,List.mem_range.mp hy⟩
  let S := Finset.univ.filter (fun w : Fin N => w.val ∈ L)
  have eq : S.image Fin.val = L.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    · intro hw
      have hm := List.mem_toFinset.mp hw
      have hn := List.mem_range.mp (sub hm)
      exact Finset.mem_image.mpr ⟨⟨w,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩
  have card : S.card=k := by
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ = L.toFinset.card := congrArg Finset.card eq
      _ = L.length := List.toFinset_card_of_nodup nd
      _ = k := len
  refine ⟨X,Y,rel X Y (fun h => xy (congrArg Fin.val h)) color,S,card,?_⟩
  intro w hw
  obtain ⟨xw,yw,ex,ey⟩ := adj w.val (Finset.mem_filter.mp hw).2
  exact ⟨rel X w (fun h => xw (congrArg Fin.val h)) ex,
         rel Y w (fun h => yw (congrArg Fin.val h)) ey⟩
theorem toOfficial (h : BookPortable.Upper p q N) : UpperBound p q N := by
  intro G
  rcases h (edge G) (edge_symm G) with red | blue
  · exact Or.inl (embed_pages G G true (fun x y _ h => (edge_true x y).mp h) red)
  · exact Or.inr (embed_pages G Gᶜ false (fun x y ne h => ⟨ne,(edge_false x y).mp h⟩) blue)
theorem upper_4_8 : LeapsInBounds.BookRamsey.UpperBound 4 8 25 := toOfficial BookPortable.upper_4_8
theorem upper_5_8 : LeapsInBounds.BookRamsey.UpperBound 5 8 27 := toOfficial BookPortable.upper_5_8
theorem upper_6_9 : LeapsInBounds.BookRamsey.UpperBound 6 9 31 := toOfficial BookPortable.upper_6_9
theorem upper_6_10 : LeapsInBounds.BookRamsey.UpperBound 6 10 33 := toOfficial BookPortable.upper_6_10
#print axioms upper_4_8
#print axioms upper_5_8
#print axioms upper_6_9
#print axioms upper_6_10
end BookUpper
