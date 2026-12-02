import LeapsInBounds.Proofs.BookNearDiagonal.Parity
namespace Goodman
def score (r b d t : Nat) := r*d+b*t+3*(d*t)
def floorSlack (r b d t : Nat) := (r*d)%2 + (b*t)%2
def profile (N r b k : Nat) : Prop :=
  ∀ d : Fin N, let t := N-1-d.val
               let floor := floorSlack r b d.val t
               let cost := score r b d.val t
               let budget := (N-2)*(N-1)
               cost ≤ budget+floor ∧ (budget+floor ≤ cost → d.val=k ∧ floor=0)
theorem tight_total (V : List Nat) (f g : Nat → Nat) (le : ∀ x ∈ V, f x ≤ g x) :
    total V f ≤ total V g ∧
    (total V f = total V g → ∀ x ∈ V, f x = g x) := by
  induction V with
  | nil => simp [total]
  | cons x xs ih =>
    have atx := le x (by simp)
    obtain ⟨tail,eq⟩ := ih (fun y hy => le y (by simp [hy]))
    change f x + total xs f ≤ g x + total xs g ∧ _
    constructor
    · omega
    · intro h y hy
      change f x + total xs f = g x + total xs g at h
      rcases List.mem_cons.mp hy with hxy|ht
      · subst y; omega
      · exact eq (by omega) y ht
theorem force (nd : V.Nodup) (sym : ∀ u v, e u v = e v u)
    (cap : ∀ x ∈ V, ∀ y ∈ V, actual V e x y ≤ allowance e r b x y)
    (prof : profile V.length r b k) :
    ∀ x ∈ V, degree V e x = k ∧ ∀ y ∈ V, actual V e x y = allowance e r b x y := by
  let B := (V.length-2)*(V.length-1)
  let val := fun x => score r b (degree V e x) (codegree V e x)
  have localFacts (x) (hx : x ∈ V) :
      val x ≤ B + slack V e r b x ∧
      (val x = B + slack V e r b x → degree V e x = k ∧ slack V e r b x = 0) := by
    let d := degree V e x
    let t := codegree V e x
    have deg : d+t = V.length-1 := degrees nd hx
    have len : 0 < V.length := List.length_pos_of_mem hx
    have lt : d < V.length := by omega
    have num := prof ⟨d,lt⟩
    have comp : V.length-1-d = t := by omega
    change score r b d (V.length-1-d) ≤ B + floorSlack r b d (V.length-1-d) ∧
      (B + floorSlack r b d (V.length-1-d) ≤ score r b d (V.length-1-d) →
      d=k ∧ floorSlack r b d (V.length-1-d)=0) at num
    rw [comp] at num
    obtain ⟨a,ha⟩ := color_parity sym hx cap true
    obtain ⟨z,hz⟩ := color_parity sym hx cap false
    change slackColor V e r b true x + 2*a = r*d at ha
    change slackColor V e r b false x + 2*z = b*t at hz
    have floor : floorSlack r b d t ≤ slack V e r b x := by
      rw [split_slack];unfold floorSlack; omega
    change score r b d t ≤ B + slack V e r b x ∧
      (score r b d t = B + slack V e r b x → d=k ∧ slack V e r b x=0)
    constructor
    · omega
    · intro h
      obtain ⟨hk,hf⟩ := num.2 (by omega)
      exact ⟨hk,by omega⟩
  have all := (tight_total V val (fun x => B + slack V e r b x) (fun x hx => (localFacts x hx).1)).2
  have eq : total V val = total V (fun x => B+slack V e r b x) := by
    rw [add,constant]
    exact (deficit nd sym cap).symm
  intro x hx
  obtain ⟨dk,s0⟩ := (localFacts x hx).2 (all eq x hx)
  refine ⟨dk,?_⟩
  have each := (tight_total V (fun _ => 0) (fun y => allowance e r b x y - actual V e x y)
    (fun _ _ => Nat.zero_le _)).2
  have h := each ((zero V).trans s0.symm)
  intro y hy; have := h y hy; have := cap x hx y hy; omega
theorem force_4_8 : profile 25 3 7 12 := by unfold profile; decide +kernel
theorem force_5_8 : profile 27 4 7 12 := by unfold profile; decide +kernel
theorem force_6_9 : profile 31 5 8 14 := by unfold profile; decide +kernel
theorem force_6_10 : profile 33 5 9 16 := by unfold profile; decide +kernel
#print axioms force
end Goodman
