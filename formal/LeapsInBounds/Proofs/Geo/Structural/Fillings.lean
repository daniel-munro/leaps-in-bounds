import LeapsInBounds.Proofs.Geo.Structural.Premises
namespace C1584.Geo.Structural
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 131072
def fills (v : List Nat × Nat) :=
  let t := v.1
  let r := (t.find? fun a => size13 a == 6).getD 0
  if (t.filter fun a => size13 a == 6).length == 1 && !r.testBit v.2 && v.2 < 13 then
    ((List.range 13).filter fun j => j != v.2 && !r.testBit j).map fun j =>
      sortRows ((r ||| 2^j)::t.erase r)
  else []
def sixteen : List (List Nat × Nat) := [
  ([981,1894,3305,3418,5034,5657,6453,7318],8),
  ([982,1893,3306,3417,5033,5658,6454,7317],8),
  ([985,1898,3301,3414,5030,5653,6457,7322],8),
  ([986,1897,3302,3413,5029,5654,6458,7321],8),
  ([997,1878,3289,3434,5018,5673,6453,7334],8),
  ([998,1877,3290,3433,5017,5674,6454,7333],8),
  ([1001,1882,3285,3430,5014,5669,6457,7338],8),
  ([1002,1881,3286,3429,5013,5670,6458,7337],8),
  ([1749,1894,2537,3418,4921,5802,6550,7205],8),
  ([1750,1893,2538,3417,4922,5801,6549,7206],8),
  ([1753,1898,2533,3414,4917,5798,6554,7209],8),
  ([1754,1897,2534,3413,4918,5797,6553,7210],8),
  ([1765,1878,2521,3434,4921,5786,6566,7189],8),
  ([1766,1877,2522,3433,4922,5785,6565,7190],8),
  ([1769,1882,2517,3430,4917,5782,6570,7193],8),
  ([1770,1881,2518,3429,4918,5781,6569,7194],8)]
theorem classThreeFillings :
    sixteen.length = 16 ∧ (sixteen.map Prod.fst).Nodup ∧
    (∀ t ∈ sixteen, (fills t).length = 6) ∧
    (sixteen.flatMap fills).length = 96 ∧ (sixteen.flatMap fills).Nodup ∧
    (∀ u ∈ sixteen.flatMap fills, u ∈ catalog.map sortRows) ∧
    (catalog.filter fun t => !(t.all (fun r => size13 r == 7))).length = 16 := by
  decide +kernel

end C1584.Geo.Structural
