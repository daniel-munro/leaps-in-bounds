module
public import LeapsInBounds.Proofs.BookRamsey717.SixO4_9
public import LeapsInBounds.Proofs.BookRamsey717.SixData
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ord4_10 : ordersOk sixL 4 480 48 = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey717
