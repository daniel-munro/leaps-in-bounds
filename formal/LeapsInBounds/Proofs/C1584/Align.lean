module
public import LeapsInBounds.Proofs.C1584.Fields
public import LeapsInBounds.Proofs.C1584.Reduction

/-! Individual row permutations send all 131 completions to the
six arrays in the supplement. Column order is compared as a multiset. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def cols (j : Fin 6) := (representatives j).map decode

abbrev Route := Fin 6 × (I → I)
def routes : Bool → List Route
  | true => [(0,vec 3 0 4 1 5 2 6),
    (0,vec 3 0 4 5 1 2 6),
    (0,vec 3 0 4 1 5 6 2),
    (0,vec 3 0 4 5 1 6 2),
    (0,vec 3 4 0 1 5 2 6),
    (0,vec 3 4 0 5 1 2 6),
    (0,vec 3 4 0 1 5 6 2),
    (0,vec 3 4 0 5 1 6 2),
    (0,vec 3 1 5 0 4 2 6),
    (0,vec 3 5 1 0 4 2 6),
    (0,vec 3 1 5 0 4 6 2),
    (0,vec 3 5 1 0 4 6 2),
    (0,vec 3 1 5 4 0 2 6),
    (0,vec 3 5 1 4 0 2 6),
    (0,vec 3 1 5 4 0 6 2),
    (0,vec 3 5 1 4 0 6 2),
    (0,vec 3 1 5 2 6 0 4),
    (0,vec 3 1 5 2 6 4 0),
    (4,vec 0 1 2 3 4 5 6),
    (1,vec 3 1 5 0 4 2 6),
    (1,vec 3 2 6 4 0 1 5),
    (1,vec 3 1 5 2 6 0 4),
    (1,vec 3 2 6 1 5 4 0),
    (1,vec 3 0 4 1 5 2 6),
    (1,vec 3 4 0 2 6 1 5),
    (5,vec 0 2 1 5 6 3 4),
    (5,vec 0 1 2 3 4 5 6),
    (1,vec 3 2 6 1 5 0 4),
    (1,vec 3 1 5 2 6 4 0),
    (4,vec 0 1 2 3 4 6 5),
    (1,vec 3 1 5 0 4 6 2),
    (1,vec 3 2 6 4 0 5 1),
    (5,vec 0 1 2 3 4 6 5),
    (5,vec 0 2 1 5 6 4 3),
    (1,vec 3 0 4 1 5 6 2),
    (1,vec 3 4 0 2 6 5 1),
    (0,vec 3 5 1 2 6 0 4),
    (0,vec 3 5 1 2 6 4 0),
    (1,vec 3 0 4 2 6 1 5),
    (1,vec 3 4 0 1 5 2 6),
    (5,vec 0 2 1 3 4 5 6),
    (5,vec 0 1 2 5 6 3 4),
    (4,vec 0 2 1 3 4 5 6),
    (1,vec 3 5 1 0 4 2 6),
    (1,vec 3 6 2 4 0 1 5),
    (1,vec 3 5 1 2 6 0 4),
    (1,vec 3 6 2 1 5 4 0),
    (5,vec 0 1 2 5 6 4 3),
    (5,vec 0 2 1 3 4 6 5),
    (1,vec 3 0 4 2 6 5 1),
    (1,vec 3 4 0 1 5 6 2),
    (1,vec 3 6 2 1 5 0 4),
    (1,vec 3 5 1 2 6 4 0),
    (4,vec 0 2 1 3 4 6 5),
    (1,vec 3 6 2 4 0 5 1),
    (1,vec 3 5 1 0 4 6 2),
    (0,vec 3 1 5 6 2 0 4),
    (0,vec 3 1 5 6 2 4 0),
    (1,vec 3 2 6 0 4 1 5),
    (1,vec 3 1 5 4 0 2 6),
    (4,vec 0 1 2 4 3 5 6),
    (1,vec 3 1 5 6 2 0 4),
    (1,vec 3 2 6 5 1 4 0),
    (1,vec 3 0 4 5 1 2 6),
    (1,vec 3 4 0 6 2 1 5),
    (5,vec 0 1 2 4 3 5 6),
    (5,vec 0 2 1 6 5 3 4),
    (1,vec 3 2 6 5 1 0 4),
    (1,vec 3 1 5 6 2 4 0),
    (1,vec 3 2 6 0 4 5 1),
    (1,vec 3 1 5 4 0 6 2),
    (4,vec 0 1 2 4 3 6 5),
    (5,vec 0 2 1 6 5 4 3),
    (5,vec 0 1 2 4 3 6 5),
    (1,vec 3 4 0 6 2 5 1),
    (1,vec 3 0 4 5 1 6 2),
    (0,vec 3 5 1 6 2 0 4),
    (0,vec 3 5 1 6 2 4 0),
    (1,vec 3 0 4 6 2 1 5),
    (1,vec 3 4 0 5 1 2 6),
    (5,vec 0 1 2 6 5 3 4),
    (5,vec 0 2 1 4 3 5 6),
    (1,vec 3 6 2 0 4 1 5),
    (1,vec 3 5 1 4 0 2 6),
    (4,vec 0 2 1 4 3 5 6),
    (1,vec 3 6 2 5 1 4 0),
    (1,vec 3 5 1 6 2 0 4),
    (5,vec 0 2 1 4 3 6 5),
    (5,vec 0 1 2 6 5 4 3),
    (1,vec 3 4 0 5 1 6 2),
    (1,vec 3 0 4 6 2 5 1),
    (1,vec 3 5 1 6 2 4 0),
    (1,vec 3 6 2 5 1 0 4),
    (1,vec 3 5 1 4 0 6 2),
    (1,vec 3 6 2 0 4 5 1),
    (4,vec 0 2 1 4 3 6 5)]
  | false => [(0,vec 1 2 0 3 5 6 4),
    (0,vec 1 3 5 2 0 6 4),
    (0,vec 3 1 5 2 6 0 4),
    (0,vec 0 3 4 1 2 5 6),
    (0,vec 3 0 4 1 5 2 6),
    (1,vec 0 3 4 1 2 5 6),
    (2,vec 3 1 5 0 4 2 6),
    (2,vec 1 3 5 0 2 4 6),
    (1,vec 3 0 4 1 5 2 6),
    (1,vec 2 3 6 1 0 5 4),
    (1,vec 3 2 6 1 5 0 4),
    (0,vec 0 1 2 3 4 5 6),
    (0,vec 3 1 5 0 4 2 6),
    (1,vec 0 1 2 3 4 5 6),
    (2,vec 3 0 4 1 5 2 6),
    (2,vec 1 0 2 3 5 4 6),
    (1,vec 3 1 5 0 4 2 6),
    (1,vec 2 1 0 3 6 5 4),
    (1,vec 3 1 5 2 6 0 4),
    (0,vec 1 0 2 3 5 4 6),
    (1,vec 1 0 2 3 5 4 6),
    (2,vec 0 1 2 3 4 5 6),
    (1,vec 1 2 0 3 5 6 4),
    (1,vec 0 2 1 3 4 6 5),
    (1,vec 2 0 1 3 6 4 5),
    (3,vec 0 3 4 1 2 5 6),
    (1,vec 3 0 4 2 6 1 5),
    (0,vec 1 3 5 0 2 4 6),
    (2,vec 0 3 4 1 2 5 6),
    (1,vec 1 3 5 0 2 4 6),
    (1,vec 1 3 5 2 0 6 4),
    (1,vec 0 3 4 2 1 6 5),
    (3,vec 0 1 2 3 4 5 6),
    (1,vec 2 3 6 0 1 4 5),
    (1,vec 3 2 6 0 4 1 5)]

def verify (s : Bool) : List (List ℕ) → List Route → Bool
  | [], _ => true
  | _::_, [] => false
  | t::ts, (j,e)::cs =>
    decide ((univ : Col).image e = univ) &&
    decide (((shapeList s t).map (fun a => a.image e)).Perm (cols j)) &&
    verify s ts cs

theorem routed : ∀ s, verify s (tails s) (routes s) = true := by decide +kernel

theorem dispatch {s : Bool} {L : List (List ℕ)} {R : List Route}
    (pass : verify s L R = true) {t : List ℕ} (ht : t ∈ L) :
    ∃ (j : Fin 6) (e : I ≃ I),
      (shapeList s t).map (fun a => a.map e.toEmbedding) |>.Perm (cols j) := by
  induction L generalizing R with
  | nil => simp at ht
  | cons u L ih =>
    cases R with
    | nil => simp [verify] at pass
    | cons route R =>
      obtain ⟨j,m⟩ := route
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
      obtain ⟨⟨all,perm⟩,rest⟩ := pass
      rcases List.mem_cons.mp ht with eq|inL
      · have onto : Function.Surjective m := by
          intro i
          obtain ⟨r,_,hr⟩ := mem_image.mp (show i ∈ univ.image m by rw [all]; exact mem_univ _)
          exact ⟨r,hr⟩
        let e := Equiv.ofBijective m ((Fintype.bijective_iff_surjective_and_card m).mpr ⟨onto,rfl⟩)
        refine ⟨j,e,?_⟩
        simp only [eq,map_eq_image]
        exact perm
      · exact ih rest inL

theorem classifySeven {P : Block} {f : Label → Col} (h : Seven P f 6) :
    ∃ (j : Fin 6) (e : I ≃ I), P.val.map (fun i => (f i).map e.toEmbedding) = ↑(cols j) := by
  obtain ⟨e,s,ta,tb,tc⟩ := fixed h
  obtain ⟨r,hr,rep⟩ := normalized (recolor h e) ta tb tc
  obtain ⟨j,m,perm⟩ := dispatch (routed s) hr
  refine ⟨j,e.trans m,?_⟩
  have eq := congrArg (Multiset.map (fun a : Col => a.map m.toEmbedding)) rep
  rw [Multiset.map_map,Multiset.map_coe,Multiset.coe_eq_coe.mpr perm] at eq
  simp only [Function.comp_def,map_map] at eq
  exact eq

end C1584.Packed
