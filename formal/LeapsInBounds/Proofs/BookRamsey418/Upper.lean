module

public import LeapsInBounds.Proofs.BookRamsey418.TableA
public import LeapsInBounds.Proofs.BookRamsey418.TableB
public import LeapsInBounds.Proofs.BookRamsey418.TableC
public import LeapsInBounds.Proofs.BookRamsey418.TableD
public import LeapsInBounds.Proofs.BookRamsey418.TableE
public import LeapsInBounds.Proofs.BookRamsey418.TableF

@[expose] public section

/-!
# The upper bound for four pages against eighteen
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem all_cases (x : ℕ) (hx : x ∈ Grid.choices) : ClosedCase x := by
  simp only [Grid.choices,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0
  · exact case32768
  · exact case32800
  · exact case33280
  · exact case33344
  · exact case33345
  · exact case33792
  · exact case33824
  · exact case33825
  · exact case40960
  · exact case41024
  · exact case41025
  · exact case41040
  · exact case41088
  · exact case41089
  · exact case41104
  · exact case41984
  · exact case42000
  · exact case42016
  · exact case42017
  · exact case42048
  · exact case42049
  · exact case42064
  · exact case42066
  · exact case42080
  · exact case42112
  · exact case42113
  · exact case42128
  · exact case42130
  · exact case42240
  · exact case42368
  · exact case42369
  · exact case42370
  · exact case42372
  · exact case42384
  · exact case42388
  · exact case42390

theorem no_avoiding {A : Fin 43 → Fin 43 → ℤ} (h : Avoiding 3 17 A) : False := by
  obtain ⟨o,hk,cl⟩ := clean_root h
  obtain ⟨G,⟨tr,f,L⟩,ord⟩ := first_exists h hk cl
  have sp := sparse h hk cl L
  have bd (i : I) : q G i ≤ 3 := (q_bound h hk L i).2
  have eq := encode sp tr bd
  have hx : cross G < 2^16 := word_lt _ _
  have hy : extra G < 2^17 := word_lt _ _
  have c : RuledOut (graph (cross G) (extra G)) := by
    have g : Sparse (graph (cross G) (extra G)) := eq ▸ sp
    have a : First (graph (cross G) (extra G)) := eq ▸ ord
    have v := all_cases _ (Grid.base_mem hx g a)
    refine @v _ hy g a ?_ ?_
    · rw [← eq]; exact bd
    · rw [← eq]; exact budget h hk cl L
  rw [← eq] at c
  exact c h hk cl L

theorem book_ramsey_4_18_upper : LeapsInBounds.BookRamsey.UpperBound 4 18 43 :=
  upperBound_of_no_avoiding (r:=3) (b:=17) (by decide) (by decide) (fun _ => no_avoiding)

end LeapsInBounds.Proofs.BookRamsey418
