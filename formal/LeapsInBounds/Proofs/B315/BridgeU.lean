module

import LeapsInBounds.Proofs.B315.Terms11
public import LeapsInBounds.Proofs.B315.Costs
public import LeapsInBounds.Proofs.B315.Charts
public import LeapsInBounds.Proofs.B315.Weights
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.B315.Costs
meta import LeapsInBounds.Proofs.B315.Charts
meta import LeapsInBounds.Proofs.B315.Weights

@[expose] public section

namespace LeapsInBounds.Proofs.B315.Sample
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Flags
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

weight_rows 4 "
OAJ0ijEfaSM0IDRCNUBELEsVHyIjzZi2LmvRbO8Nfy/oZS/DaCQZIz9ZgovhH61O8uie7YyvgxzZ4K/aQ+3JJxe5k9NSYMEwOQLw
IQwX3cERwAFqQrvzsqVh4Z2MMm0Umk5EavzCfVADgTojEa7+ZfZfRY6GdjGMPbit90UAYhwL7kkKeMO7UE/QhuvINgxShI2L/X+M
yYpwSBGZsUYpALLWvueFu5yyEmHg3/gPgn/gPgn/gkOMian9exriXFZd3nuPdsu7T3nO22poG0aJN3nRCxdSg3YAAsNSwRWWX+pF
B+zCAw2f8pJ5jyNJmNCEAAgFBZFgxFn8d97Ya3iOj92bhMWBYcxJfHTv+1to3enxWILBJV8spnWviNm0xk+cc5ZaF7q0X9WCe8b3
4xvdjXAbDyJvB+wAPHIGgTeD8ZgHOQkgm8G4zAxBeQC
"

end LeapsInBounds.Proofs.B315.Sample
