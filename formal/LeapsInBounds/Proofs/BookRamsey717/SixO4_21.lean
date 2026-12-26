module
public import LeapsInBounds.Proofs.BookRamsey717.SixO4_20
public import LeapsInBounds.Proofs.BookRamsey717.SixData
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ord4_21 : ordersOk sixL 4 1008 16 = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey717
