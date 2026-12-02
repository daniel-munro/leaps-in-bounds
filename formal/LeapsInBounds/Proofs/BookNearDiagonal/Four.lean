import LeapsInBounds.Proofs.BookNearDiagonal.SRG
namespace Goodman
theorem trace_forced (nd : V.Nodup) (sym : ∀ u v, e u v=e v u)
    (cap : ∀ x∈V, ∀ y∈V, actual V e x y ≤ allowance e r b x y)
    (prof : profile V.length r b k) (j : Nat) :
    PrimeWalk.trace V (PrimeWalk.powerSucc V (red e) j) =
      (coeff k r (2*k+b-(V.length-2)) j).a*V.length := by
  have forced := force nd sym cap prof
  have deg := fun x hx => (forced x hx).1
  have sat := fun x hx => (forced x hx).2
  exact trace_coeff nd sym deg (fun _ hx _ hy => overlap nd hx hy sym deg sat) j
theorem red_diag (e : Nat → Nat → Bool) : ∀ x, red e x x=0 := by simp [red,ind]
theorem impossible_4_8 (nd : V.Nodup) (order : V.length=25) (sym : ∀ u v, e u v=e v u) :
    ¬ (∀ x∈V, ∀ y∈V, actual V e x y ≤ allowance e 3 7 x y) := by
  intro cap
  have prof : profile V.length 3 7 12 := order ▸ force_4_8
  have trace := trace_forced nd sym cap prof 6
  have dv := PrimeWalk.trace7_dvd V (red e) (red_diag _)
  rw [trace,order] at dv
  exact (by decide +kernel : ¬ 7 ∣ (coeff 12 3 (2*12+7-(25-2)) 6).a*25) dv
theorem impossible_5_8 (nd : V.Nodup) (order : V.length=27) (sym : ∀ u v, e u v=e v u) :
    ¬ (∀ x∈V, ∀ y∈V, actual V e x y ≤ allowance e 4 7 x y) := by
  intro cap
  have prof : profile V.length 4 7 12 := order ▸ force_5_8
  have trace := trace_forced nd sym cap prof 4
  have dv := PrimeWalk.trace5_dvd V (red e) (red_diag _)
  rw [trace,order] at dv
  exact (by decide +kernel : ¬ 5 ∣ (coeff 12 4 (2*12+7-(27-2)) 4).a*27) dv
theorem impossible_6_10 (nd : V.Nodup) (order : V.length=33) (sym : ∀ u v, e u v=e v u) :
    ¬ (∀ x∈V, ∀ y∈V, actual V e x y ≤ allowance e 5 9 x y) := by
  intro cap
  have prof : profile V.length 5 9 16 := order ▸ force_6_10
  have trace := trace_forced nd sym cap prof 6
  have dv := PrimeWalk.trace7_dvd V (red e) (red_diag _)
  rw [trace,order] at dv
  exact (by decide +kernel : ¬ 7 ∣ (coeff 16 5 (2*16+9-(33-2)) 6).a*33) dv
#print axioms impossible_4_8
#print axioms impossible_5_8
#print axioms impossible_6_10
end Goodman
