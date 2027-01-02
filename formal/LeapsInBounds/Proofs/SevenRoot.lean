import LeapsInBounds.Proofs.SevenDegree
import LeapsInBounds.Proofs.SevenReduction

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

def mount (D : List ℕ) : List Item → List ℕ
  | [] => 0::D
  | a::as => (2^as.length * (2*a.code+1)) :: mount D as

def growFrom (D : List ℕ) (t d low : ℕ) :=
  (options D t d (low-1) (t-1) (d*(t-1))).map (mount D)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


omit [DecidableEq V] in
theorem row_skip (zs : List V) (h : ∀ y ∈ ys, ¬ G.Adj x y) :
    row G (ys++zs) x = 2^ys.length * row G zs x := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
    have e : row G ((a::ys)++zs) x = 2 * row G (ys++zs) x := by
      simp [row,tag,ha]
    rw [e,ih h,List.length_cons,pow_succ]
    ring

theorem joined (x : V) (quiet : Stable G ys.toFinset)
    (hits : ∀ y ∈ ys, G.Adj x y) (miss : ∀ y ∈ xs, ¬ G.Adj x y) :
    deck G (ys ++ x::xs) = mount (deck G xs) (links G xs ys) := by
  induction ys with
  | nil =>
    have z : row G xs x = 0 := by simpa [row,tag] using row_skip ([] : List V) miss
    simp [deck,mount,links,z]
  | cons y ys ih =>
    obtain ⟨h,g⟩ := List.forall_mem_cons.mp hits
    have sub : ys.toFinset ⊆ (y::ys).toFinset := by rw [List.toFinset_cons];exact subset_insert _ _
    have noedge : ∀ z ∈ ys, ¬ G.Adj y z := fun z hz =>
      quiet _ (by simp) _ (sub (List.mem_toFinset.mpr hz))
    have t : row G (x::xs) y = 2*row G xs y + 1 := by
      simp [row,tag,h.symm]
    rw [List.cons_append,deck,row_skip (x::xs) noedge,t,ih (quiet.mono sub) g]
    change _ = mount _ (linkItem G xs y :: links G xs ys)
    rw [mount,links_length,link_code]

theorem root_partition (hx : x ∈ S) : nb G S x ∪ insert x (nonN G S x) = S := by
  ext y
  simp only [mem_union,mem_nb,mem_insert,mem_nonN]
  by_cases e : y=x
  · simp [e,hx]
  · tauto

theorem apart : Disjoint (nonN G S x) (nb G S x) :=
  Finset.disjoint_left.mpr fun _ h g => (mem_nonN.mp h).2.2 (mem_nb.mp g).2

theorem join_model (hx : x ∈ S) (tr : Tri G)
    (ny : ys.Nodup) (nd : xs.Nodup) (hy : ys.toFinset = nb G S x)
    (hd : xs.toFinset = nonN G S x) :
    Model G S (mount (deck G xs) (links G xs ys)) := by
  have ss : Stable G ys.toFinset := hy.symm ▸ stable_nb tr _ _
  have hit : ∀ y ∈ ys, G.Adj x y := by
    intro y h
    exact (mem_nb.mp (hy ▸ List.mem_toFinset.mpr h)).2
  have no : ∀ y ∈ xs, ¬ G.Adj x y := by
    intro y h
    exact (mem_nonN.mp (hd ▸ List.mem_toFinset.mpr h)).2.2
  refine ⟨ys++x::xs,?_,?_,joined x ss hit no⟩
  · rw [List.nodup_append,List.nodup_cons]
    refine ⟨ny,⟨?_,nd⟩,?_⟩
    · intro h
      have v : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      rw [hd] at v
      exact (mem_nonN.mp v).2.1 rfl
    · intro y h z hz e
      subst z
      rcases List.mem_cons.mp hz with rfl|u
      · exact G.irrefl (hit _ h)
      · exact no _ u (hit _ h)
  · rw [List.toFinset_append,List.toFinset_cons,hy,hd,root_partition hx]

theorem next_degree (tr : Tri G) (hx : x ∈ S) (hy : y ∈ nb G S x) :
    dS G S y = dS G (nonN G S x) y + 1 := by
  have hxy := (mem_nb.mp hy).2
  have e : nb G S y = insert x (nb G (nonN G S x) y) := by
    ext z
    rw [mem_nb,mem_insert,mem_nb,mem_nonN]
    constructor
    · rintro ⟨hz,h⟩
      by_cases eq : z=x
      · exact Or.inl eq
      · exact Or.inr ⟨⟨hz,eq,fun hz' => tr hxy hz' h⟩,h⟩
    · rintro (rfl|⟨⟨u,_,_⟩,v⟩)
      · exact ⟨hx,hxy.symm⟩
      · exact ⟨u,v⟩
  have ne : x ∉ nb G (nonN G S x) y := fun h => notMem_nonN S x (mem_nb.mp h).1
  rw [dS,e,card_insert_of_notMem ne]
  rfl

end LeapsInBounds.Proofs.Seven
