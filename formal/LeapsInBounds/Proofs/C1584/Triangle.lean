module
public import LeapsInBounds.Proofs.C1584.Enumerate
@[expose] public section
namespace C1584.Packed
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem outTriangle : outputs false = tails false := by decide +kernel
end C1584.Packed
