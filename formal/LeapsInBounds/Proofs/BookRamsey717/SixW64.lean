module
public import LeapsInBounds.Proofs.BookRamsey717.SixW63
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_64 : chkS sixL 49 sixOff sixS ((reps6.drop 4096).take 64) = true := by decide +kernel
