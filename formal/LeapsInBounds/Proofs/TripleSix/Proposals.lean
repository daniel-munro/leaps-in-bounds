module
public meta import LeapsInBounds.Proofs.TripleSix.Images
public import LeapsInBounds.Proofs.TripleSix.Branch

/-! The tables propose isomorphisms. The checker tests both inverse maps
and all 108 incidence bits for each leaf of the support search. -/

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def diagram (x : ℕ) : ℕ := imageData% 0 x
def bucket (x : ℕ) : ℕ := imageData% 1 x
def proposal (x : ℕ) : ℕ := imageData% 2 x

def hint (w : ℕ) := proposal ((w / 1021 % 1000015 + bucket (w % 1021)) % 4096)

def accepts (w : ℕ) : Bool :=
  let a := hint w
  decide (a % 128 < 107) && relabelOK w (diagram (a % 128)) (a >>> 7) (a >>> 79)

theorem accepted {w : ℕ} (h : accepts w = true) :
    ∃ i < 107, ∃ p q, Permutes w (diagram i) p q := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨_,h.1,_,_,relabel_ok h.2⟩

end LeapsInBounds.Proofs.TripleSix
