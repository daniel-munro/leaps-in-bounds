module
public import LeapsInBounds.Proofs.BookRamsey717.SixO0_0
public import LeapsInBounds.Proofs.BookRamsey717.SixData
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ord1_0 : ordersOk sixL 1 0 2 = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey717
