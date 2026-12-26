import LeapsInBounds.Proofs.B410.Local
import LeapsInBounds.Proofs.B410.Rows5
import LeapsInBounds.Proofs.B410.Rows6
import LeapsInBounds.Proofs.B410.Rows7

namespace LeapsInBounds.Proofs.B410

open Balance

theorem deny_pending : ∀ n < 8, 5 ≤ n → ∀ m ∈ pending n, Denied n m := by
  intro n hn lo m hm A u
  interval_cases n
  · have h : m ∈ proved5 := of_decide_eq_true (List.all_eq_true.mp covers5 m hm)
    rcases List.mem_append.mp h with left | right
    · exact fromLifts lifts5 left
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp right
    exact x.property
  · exact fromLifts lifts6 (of_decide_eq_true (List.all_eq_true.mp covers6 m hm))
  exact fromLifts lifts7 (of_decide_eq_true (List.all_eq_true.mp covers7 m hm))

theorem upper28 : LeapsInBounds.BookRamsey.UpperBound 4 10 28 := by
  apply upperBound_of_no_avoiding (r:=3) (b:=9) (by decide) (by decide)
  intro A h
  -- The regular case is impossible. At a degree-12 root it remains to
  -- exclude the profiles surviving the local inequalities and the search.
  obtain ⟨u,du⟩ := full_root h
  obtain ⟨n,hn,pos,m,ok,t,hg,hm⟩ := Balance.profile h du
  exact deny_ready deny_pending n hn pos m ok t hg hm
