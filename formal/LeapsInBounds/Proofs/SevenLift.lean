import LeapsInBounds.Proofs.SevenRoot

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37
def passFamily (dest : List (List ℕ)) (t d lo : ℕ) :
    List (List ℕ) → List (List (List ℕ)) → Bool
  | [], [] => true
  | g::gs, q::qs => matchList dest (growFrom g t d lo) q && passFamily dest t d lo gs qs
  | _, _ => false

def Allows (dest src : List (List ℕ)) (t d lo : ℕ) :=
  ∀ g ∈ src, ∃ q, matchList dest (growFrom g t d lo) q = true

theorem allows_ok {dest src : List (List ℕ)} {t d lo : ℕ} (a : List (List (List ℕ)))
    (h : passFamily dest t d lo src a = true) : Allows dest src t d lo := by
  induction src generalizing a with
  | nil => simp [Allows]
  | cons g gs ih =>
    cases a with
    | nil => simp [passFamily] at h
    | cons q qs =>
      simp only [passFamily,Bool.and_eq_true] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl|p
      · exact ⟨_,h.1⟩
      · exact ih qs h.2 _ p

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


variable {t d lo cap : ℕ} {g : List ℕ}

theorem root_menu (hx : x ∈ S) (tr : Tri G) (ht : t ≤ 7)
    (hi : IndepLt G S (t+1)) (lower : ∀ y ∈ S, lo ≤ dS G S y)
    (count : dS G S x = d) (model : Model G (nonN G S x) g)
    (budget : ∑ y ∈ nb G S x, dS G (nonN G S x) y ≤ cap) :
    ∃ L ∈ options g t d (lo-1) (t-1) cap, Model G S (mount g L) := by
  obtain ⟨xs,nd,hd,rfl⟩ := model
  obtain ⟨ys,ne,hy,ord⟩ := ordered_list (nb G S x) G xs
  refine ⟨links G xs ys,?_,join_model hx tr ne nd hy hd⟩
  apply options_links tr ht nd ne _ _ _ _ hi _ _ ord
  · rw [←List.toFinset_card_of_nodup ne,hy]
    exact count
  · rw [hd]
    exact filter_subset _ _
  · rw [hy]
    exact filter_subset _ _
  · rw [hd,hy]
    exact apart
  · rw [hy]
    exact stable_nb tr _ _
  · rw [hy,hd]
    intro y h
    have := lower y (mem_nb.mp h).1
    have := dS_le tr hi y
    have := next_degree tr hx h
    omega
  · rwa [links_weight ne,hy,hd]

theorem lifting {dest src : List (List ℕ)}
    (hx : x ∈ S) (tr : Tri G) (ht : t ≤ 7) (hi : IndepLt G S (t+1))
    (lower : ∀ y ∈ S, lo ≤ dS G S y) (count : dS G S x = d)
    (old : Covered G (nonN G S x) src) (step : Allows dest src t d lo) :
    Covered G S dest := by
  obtain ⟨g,hg,b⟩ := old
  obtain ⟨q,target⟩ := step g hg
  have bd : ∑ y ∈ nb G S x, dS G (nonN G S x) y ≤ d*(t-1) := by
    have h := sum_le_sum (s:=nb G S x) (fun y hy =>
      show dS G (nonN G S x) y ≤ t-1 by
        have := dS_le tr hi y
        have := next_degree tr hx hy
        omega)
    rw [sum_const,smul_eq_mul] at h
    rw [←count]
    exact h
  obtain ⟨L,mok,p⟩ := root_menu hx tr ht hi lower count b bd
  exact matches_ok x target (List.mem_map.mpr ⟨_,mok,rfl⟩) p

end LeapsInBounds.Proofs.Seven
