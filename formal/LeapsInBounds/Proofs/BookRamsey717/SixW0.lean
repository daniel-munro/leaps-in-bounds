module
public import LeapsInBounds.Proofs.BookRamsey717.SixBnd
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover6
public import LeapsInBounds.Proofs.BookRamsey717.SixOrders
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_0 : chkS sixL 49 sixOff sixS ((reps6.drop 0).take 64) = true := by decide +kernel
