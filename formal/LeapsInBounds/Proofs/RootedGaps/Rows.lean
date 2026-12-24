module
public import LeapsInBounds.Proofs.RootedGaps.Arithmetic
namespace Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
public theorem verified_rows : rowsOK 126 = true := by decide +kernel
end Gaps.Audit
