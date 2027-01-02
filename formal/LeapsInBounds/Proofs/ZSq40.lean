import LeapsInBounds.Proofs.ZSqRules

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square40
open LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem wide : width 40 265 14 := by decide

private def proof0 : Rule 40 265 :=
  let x := lead 40 265 11851959751 7876430085 2852118644 (table [0,0,0,0,14777542,65677966,103442797,103346211,158774718,169456215,335760946,176865704,180619053,182842243,184038339]) (table [0,0,0,0,0,82168079,76076977,52542373,57468220,19703390,152701271,46631356,20250706,0,132997881])
  x

theorem rule0 : Known 40 265 (table [0,6,5,4,3,2,1]) 33 :=
  collect wide proof0 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof1 : Rule 40 265 :=
  let x := lead 40 265 3150953122 6050071673 1340973340 (table [0,0,0,0,6957157,12373108,40624322,162657694,340381613,347075241,418502236,375559744,419832131,389672233,453343928]) (table [0,0,0,0,3916837,0,7694969,15389939,201267931,177979616,185372779,207775297,243554401,197834917,227126279])
  let x := plus x 5004541 false (use_pair (table [0,0,0,0,0,0,1,3,9,0,20,26,33]) rule0)
  let x := plus x 4672019 true (use_pair (table [0,0,0,0,0,0,1,3,9,0,20,26,33]) rule0)
  let x := plus x 4814392 false (use_pair (table [0,0,0,0,0,0,1,3,9,14,0,0,0,38]) rule0)
  let x := plus x 5029290 true (use_pair (table [0,0,0,0,0,0,1,3,9,14,0,0,0,38]) rule0)
  let x := plus x 4168117 false (use_pair (table [0,0,0,0,0,0,1,3,9,14,20,0,0,0,44]) rule0)
  let x := plus x 1464524 false (use_pair (table [0,0,0,0,0,0,1,3,9,14,20,26,0,0,44]) rule0)
  let x := plus x 3876634 true (use_pair (table [0,0,0,0,0,0,1,3,9,14,20,26,0,0,44]) rule0)
  x

theorem rule1 : Known 40 265 (table [0,0,0,0,0,0,0,0,1,2,3,4,5,6,7]) 12 :=
  collect wide proof1 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof2 : Rule 40 265 :=
  let x := lead 40 265 8331034360 3260610293 1666647891 (table [0,0,0,0,37483201,0,0,31397224,126716306,165073392,193068395,227484457,290280468,389970263,464985721]) (table [0,0,0,0,0,0,4530685,16872849,248188787,107857605,99963336,101779256,107461234,902634229,125898878])
  let x := plus x 3821016 false (use_pair (table [0,0,0,0,0,5,2]) rule1)
  let x := plus x 401524 false (use_pair (table [0,0,0,0,0,0,0,3,9,0,20,0,32,38,44]) rule0)
  let x := plus x 1032633 false (use_pair (table [0,0,0,0,0,0,0,3,9,15,0,0,0,38,44]) rule0)
  let x := plus x 18871422 true (use_pair (table [0,0,2,6,4,4,3,1]) rule1)
  let x := plus x 7482841 true (use_pair (table [0,0,12,0,4,5,2,1]) rule1)
  x

theorem rule2 : Known 40 265 (table [0,1,1,1,1,1,1]) 22 :=
  collect wide proof2 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof3 : Rule 40 265 :=
  let x := lead 40 265 2370680414 4800342327 1057062644 (table [0,0,0,0,0,0,0,89466412,192531037,165143870,193931453,245078184,313219790,396293091,498185534]) (table [0,0,0,0,0,0,0,51461307,79559013,107656719,135754425,163852131,159567589,186478034,235350300])
  let x := plus x 99520 false (use_pair (table [0,7,13,0,0,3,2]) rule1)
  let x := plus x 5488602 true (use_pair (table [0,7,13,0,0,3,2]) rule1)
  let x := plus x 337833 false (use_pair (table [0,0,10,0,10,4,2]) rule1)
  let x := plus x 86506 false (use_pair (table [0,0,0,13,4,3,2]) rule1)
  let x := plus x 506740 true (use_pair (table [0,0,0,13,4,3,2]) rule1)
  let x := plus x 1239841 true (use_pair (table [0,0,0,0,0,0,0,3,7,0,10,10,0,12]) rule2)
  let x := plus x 1002781 false (use_pair (table [0,0,10,9,11,4,2]) rule1)
  let x := plus x 2230861 false (use_pair (table [0,0,0,3,4,3,2]) rule1)
  let x := plus x 24599426 true (use_pair (table [0,0,0,3,4,3,2]) rule1)
  let x := plus x 7546112 true (use_pair (table [0,0,0,0,0,0,0,3,7,9,10,0,11]) rule2)
  let x := plus x 2983579 false (use_pair (table [0,0,11,12,5,4,1]) rule1)
  let x := plus x 5002485 true (use_pair (table [0,0,11,12,5,4,1]) rule1)
  let x := plus x 3031416 false (use_pair (table [0,0,0,0,0,0,0,3,6,0,0,0,0,0,8]) rule2)
  let x := plus x 162593 true (use_pair (table [0,0,0,0,0,0,0,3,6,0,0,0,0,0,8]) rule2)
  let x := plus x 1976697 true (use_pair (table [0,0,13,0,4,4,1]) rule1)
  let x := plus x 4217296 true (use_pair (table [0,0,0,0,0,0,0,3,6,9,0,10,0,12]) rule2)
  x

theorem rule3 : Known 40 265 (table [0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]) 6 :=
  collect wide proof3 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof4 : Rule 40 265 :=
  let x := lead 40 265 29789760 38726688 9929920 (table [0,0,0,0,0,0,0,496496,0,248248,451360,527527,567424,591976,608608]) (table [0,0,0,0,0,0,0,992992,992992,992992,992992,992992,992992,992992,992992])
  x

theorem rule4 : Known 40 265 (table [0,0,0,0,0,0,0,1]) 31 :=
  collect wide proof4 _ _ 3475472 (by decide +kernel) (by decide +kernel)

private def proof5 : Rule 40 265 :=
  let x := lead 40 265 10259943144 10542430766 3106766171 (table [0,0,0,0,0,0,0,192837944,392145069,285457680,587043320,272121757,270216625,269044236,268250037]) (table [0,0,0,0,23691780,0,0,122158491,83277070,161969844,314942406,286182291,331129615,390836659,461835909])
  let x := plus x 963897 false (use_pair (table [0,0,0,13,4,3,2]) rule1)
  let x := plus x 7611671 false (use_pair (table [0,0,0,3,4,3,2]) rule1)
  let x := plus x 17456018 true (use_pair (table [0,0,0,0,0,5,1]) rule3)
  let x := plus x 3686188 false (use_pair (table [0,0,7,8,7,3,3]) rule1)
  let x := plus x 6055794 false (use_pair (table [0,0,13,8,4,3,3]) rule1)
  let x := plus x 30132704 false (use_pair (table [0,0,2,2,1,1,1]) rule3)
  let x := plus x 1377270 false (use_pair (table [0,0,7,0,5,3,2]) rule1)
  x

theorem rule5 : Known 40 265 (table [0,5,4,3,2,1]) 8 :=
  collect wide proof5 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof6 : Rule 40 265 :=
  let x := lead 40 265 68 5990659663 790768284 (table [0,0,0,0,0,0,0,105834521,230075524,166782604,161028702,158870989,157740758,157045232,156574069]) (table [0,0,0,0,0,0,0,85859131,54785606,236250475,319316149,245065600,235395308,236243318,274590175])
  let x := plus x 393259380 false (spend rule5)
  let x := plus x 13022944 true (use_pair (table [0,0,0,0,0,5,1]) rule3)
  let x := plus x 23305144 false (use_pair (table [0,0,2,2,1,1,1]) rule3)
  let x := plus x 5479724 true (use_pair (table [0,0,0,0,0,0,0,1,0,6,11,16]) rule5)
  let x := plus x 4053159 true (use_pair (table [0,0,0,0,0,0,0,1,0,6,11,0,20]) rule5)
  let x := plus x 3188398 true (use_pair (table [0,0,0,0,0,0,0,1,0,6,11,0,0,25]) rule5)
  let x := plus x 355449 false (use_pair (table [0,0,0,12,7,2,3]) rule1)
  let x := plus x 9483246 false (use_pair (table [0,0,0,1,1,1,1]) rule3)
  let x := plus x 2460033 true (use_pair (table [0,0,0,0,0,0,0,1,0,6,11,0,0,0,30]) rule5)
  x

theorem rule6 : Known 40 265 (table [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8]) 33 :=
  collect wide proof6 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof7 : Rule 40 265 :=
  let x := lead 40 265 7759246141 4757583310 1865564625 (table [0,0,0,0,0,0,0,74996536,96096865,120166712,128789060,145025790,183466502,215953980,210621383]) (table [0,0,0,0,13051322,0,0,59802094,86735216,79144856,388788327,184614908,159944220,150455494,145432051])
  let x := plus x 1934276 true (use_pair (table [0,0,0,0,0,0,0,1,4,6,11]) rule5)
  let x := plus x 6493493 true (use_pair (table [0,0,0,0,0,10,6,5,3]) rule6)
  let x := plus x 937768 true (use_pair (table [0,0,0,0,0,0,5,5,3]) rule4)
  let x := plus x 1248524 true (use_pair (table [0,0,0,0,19,0,6,5,3]) rule6)
  let x := plus x 3321066 true (use_pair (table [0,0,0,23,8,5,7,5]) rule6)
  let x := plus x 2125836 true (use_pair (table [0,0,0,0,0,0,5,5]) rule4)
  let x := plus x 232826 false (use_pair (table [0,0,0,0,0,0,0,0,1,13,0,0,0,25,32]) rule5)
  let x := plus x 2806896 true (use_pair (table [0,0,15,6,10,0,6,5]) rule6)
  x

theorem rule7 : Known 40 265 (table [0,1,1,1,1,1]) 6 :=
  collect wide proof7 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof8 : Rule 40 265 :=
  let x := lead 40 265 514324716 3077055289 427346256 (table [0,0,0,0,0,0,0,58915064,146679008,19221330,11336183,11435538,14393080,19220383,26106673]) (table [0,0,0,0,0,0,0,14421271,23582348,51811030,62036787,72329109,85558467,94311790,96830408])
  let x := plus x 82940 true (use_pair (table [0,0,0,0,0,0,0,1,4,6,0,15,20]) rule5)
  let x := plus x 33774 false (use_pair (table [0,0,0,0,0,0,0,0,1,0,0,0,28,32,36]) rule5)
  let x := plus x 73693 false (use_pair (table [0,0,0,0,11,1]) rule1)
  let x := plus x 4613023 true (use_pair (table [0,0,0,0,0,3,5,5,3]) rule4)
  let x := plus x 2800654 true (use_pair (table [0,0,0,0,0,6,6,5,3]) rule6)
  let x := plus x 1205820 true (use_pair (table [0,0,0,0,0,0,0,0,0,10,10,15,20,25,30]) rule5)
  let x := plus x 1346646 true (use_pair (table [0,0,0,0,0,0,5,4,3,2]) rule4)
  let x := plus x 381216 true (use_pair (table [0,0,0,0,0,0,0,0,4,8,10,15,0,25]) rule5)
  let x := plus x 160664 true (use_pair (table [0,0,0,0,0,0,0,0,4,6,9,10,0,12]) rule7)
  let x := plus x 13944461 true (use_pair (table [0,0,0,0,0,3,5,4,3,2]) rule4)
  let x := plus x 257610 true (use_pair (table [0,0,0,0,0,0,0,0,4,8,10,0,20]) rule5)
  let x := plus x 4979670 true (use_pair (table [0,0,0,0,7,6,6,4,3,2]) rule6)
  x

theorem rule8 : Known 40 265 (table [0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]) 30 :=
  collect wide proof8 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof9 : Rule 40 265 :=
  let x := lead 40 265 7429316981 2926481833 1495471797 (table [0,0,0,0,0,0,0,21563764,179088313,204306474,213876787,220045490,205309848,200655871,236669558]) (table [0,0,0,0,0,0,0,0,385990517,128615222,105230637,96497629,91971480,89241868,87453520])
  let x := plus x 127091 false (use_pair (table [0,0,0,0,0,0,0,0,4,8,10,15,0,25]) rule5)
  let x := plus x 1989584 false (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,0,0,0,30]) rule5)
  let x := plus x 3699553 false (use_pair (table [0,0,0,0,4,4,5,4,2]) rule8)
  let x := plus x 29531701 true (use_pair (table [0,0,0,3,3,1,1]) rule3)
  let x := plus x 1035071 false (use_pair (table [0,0,0,0,0,0,0,0,3,11,0,20,24]) rule5)
  let x := plus x 222768 false (use_pair (table [0,0,0,0,4,0,5,4,2,5,0,4,3]) rule8)
  let x := plus x 31523686 true (use_pair (table [0,0,0,3,3,3,1]) rule3)
  let x := plus x 716201 false (use_pair (table [0,0,0,0,0,0,0,0,3,0,15,18,0,27]) rule5)
  let x := plus x 72425 false (use_pair (table [0,0,0,0,8,0,6,4,2,0,4,2,0,1]) rule6)
  let x := plus x 2866714 false (use_pair (table [0,0,0,0,4,0,6,4,2,0,4,2,0,1]) rule8)
  let x := plus x 3983969 true (use_pair (table [0,0,0,3,4,2,1]) rule3)
  x

theorem rule9 : Known 40 265 (table [0,0,0,0,0,0,1]) 17 :=
  collect wide proof9 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof10 : Rule 40 265 :=
  let x := lead 40 265 7338116716 4784521160 1804560268 (table [0,0,0,0,0,0,0,94072816,165343541,163605469,181202803,213173010,247668553,278699945,324437363]) (table [0,0,0,0,0,0,0,36898908,80571835,122646685,138180060,235661517,191113303,173979374,164908471])
  let x := plus x 1022989 false (use_pair (table [0,0,0,0,0,0,0,0,3,0,0,16,20]) rule5)
  let x := plus x 9669217 true (use_pair (table [0,0,15,6,8,7,6,4,2]) rule6)
  let x := plus x 1474526 true (use_pair (table [0,0,0,0,0,0,0,0,3,6]) rule7)
  let x := plus x 1171348 true (use_pair (table [0,0,2,3,4,5,6,4,1]) rule8)
  let x := plus x 799038 false (use_pair (table [0,0,0,0,3,2,1,0,1,0,0,0,0,2,2]) rule3)
  let x := plus x 2761993 true (use_pair (table [0,0,2,3,4,2,0,0,1]) rule3)
  let x := plus x 8661684 true (use_pair (table [0,0,4,12,8,7,6,4,2]) rule6)
  let x := plus x 5537949 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,9]) rule7)
  let x := plus x 8711507 true (use_pair (table [0,0,4,6,7,7,6,4,1]) rule6)
  x

theorem rule10 : Known 40 265 (table [0,1,1,1,1,1,0,0,1,1,1,1,1,1,1]) 6 :=
  collect wide proof10 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof11 : Rule 40 265 :=
  let x := lead 40 265 7078890086 4463134228 1717928398 (table [0,0,0,0,0,0,0,86094153,153854202,202565910,244216047,285500672,359614137,377275014,430093181]) (table [0,0,0,0,0,0,0,37992732,71446122,98765075,128916495,144021549,165649104,172800743,235746248])
  let x := plus x 45599292 false (spend rule10)
  let x := plus x 1022350 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,0,0,0,30]) rule5)
  let x := plus x 8224511 true (use_pair (table [0,0,15,6,8,7,6,4,2]) rule6)
  let x := plus x 780246 true (use_pair (table [0,0,2,3,4,5,6,4,1]) rule8)
  let x := plus x 5885952 true (use_pair (table [0,0,4,12,8,7,6,4,2]) rule6)
  let x := plus x 3919425 true (use_pair (table [0,0,4,6,7,7,6,4,1]) rule6)
  let x := plus x 518174 true (use_pair (table [0,0,0,0,0,0,0,0,4,6,0,15,20,0,30]) rule5)
  let x := plus x 1468227 true (use_pair (table [0,0,1,3,4,1,0,0,1]) rule3)
  let x := plus x 3016120 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25,30]) rule5)
  let x := plus x 2193696 true (use_pair (table [0,7,4,5,8,6,6,4,2]) rule6)
  let x := plus x 4083649 true (use_pair (table [0,0,2,3,3,2,0,0,1]) rule3)
  let x := plus x 507718 true (use_pair (table [0,0,0,0,0,0,0,0,5,6,10]) rule5)
  let x := plus x 6214612 true (use_pair (table [0,7,6,5,8,7,6,4,2]) rule6)
  x

theorem rule11 : Known 40 265 (table [0,5,4,3,2,1,0,0,1,2,3,4,5,6,7]) 6 :=
  collect wide proof11 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof12 : Rule 40 265 :=
  let x := lead 40 265 225798347 1985845368 323508017 (table [0,0,0,0,0,0,0,17200394,164300366,39179329,31552621,32239220,31082318,23775965,22413951]) (table [0,0,0,0,0,0,0,0,0,3564195,5178980,5505690,7303573,10290417,11663216])
  let x := plus x 134906429 true (spend rule11)
  let x := plus x 591493 false (use_pair (table [0,0,0,0,0,0,0,0,3,0,0,16,20]) rule5)
  let x := plus x 251804 true (use_pair (table [0,0,0,3,4,3,1]) rule3)
  let x := plus x 29742568 true (use_pair (table [0,0,0,3,3,1,1]) rule3)
  let x := plus x 32626308 true (use_pair (table [0,0,0,3,3,3,1]) rule3)
  let x := plus x 6019284 true (use_pair (table [0,0,0,3,4,2,1]) rule3)
  let x := plus x 169812 false (use_pair (table [0,0,15,6,8,7,6,4,2]) rule6)
  let x := plus x 351103 false (use_pair (table [0,0,4,12,8,7,6,4,2]) rule6)
  let x := plus x 223623 false (use_pair (table [0,7,4,5,8,6,6,4,2]) rule6)
  let x := plus x 1319315 false (use_pair (table [0,7,6,5,8,7,6,4,2]) rule6)
  let x := plus x 339054 false (use_pair (table [0,7,15,10,0,7,6,4,2]) rule6)
  let x := plus x 362016 true (use_pair (table [0,0,0,0,0,0,0,3,6,6,0,0,0,0,6]) rule9)
  let x := plus x 52104 false (use_pair (table [0,0,10,23,7,6,7,4,2]) rule6)
  let x := plus x 347044 true (use_pair (table [0,0,0,0,0,0,0,3,6,0,0,0,0,0,5]) rule9)
  x

theorem rule12 : Known 40 265 (table [0,0,0,0,0,0,0,0,1]) 3 :=
  collect wide proof12 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof13 : Rule 40 265 :=
  let x := lead 40 265 7491303129 2926049745 1502956732 (table [0,0,0,0,0,0,0,29795149,184381543,199628795,225324837,205235967,209060982,254504980,220380628]) (table [0,0,0,0,0,1453529,0,0,5911983,19457920,22765208,26631961,27027197,51425155,65320288])
  let x := plus x 20792830 true (spend rule11)
  let x := plus x 38021 false (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,0,0,0,30]) rule5)
  let x := plus x 2912652 true (use_pair (table [0,0,0,3,3,1,1]) rule3)
  let x := plus x 12473606 true (use_pair (table [0,0,0,3,3,3,1]) rule3)
  let x := plus x 1726580 false (use_pair (table [0,0,0,0,0,0,0,0,2,6,10,0,0,25]) rule5)
  let x := plus x 2284390 false (use_pair (table [0,0,4,6,7,7,6,4,1]) rule6)
  let x := plus x 866891 false (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25,30]) rule5)
  let x := plus x 940451 false (use_pair (table [0,7,6,5,8,7,6,4,2]) rule6)
  let x := plus x 18769 false (use_pair (table [0,7,15,10,0,7,6,4,2]) rule6)
  let x := plus x 44763593 true (use_pair (table [0,0,0,3,3,2,1]) rule3)
  let x := plus x 875613 false (use_pair (table [0,0,0,0,2,2,1]) rule12)
  let x := plus x 1132175 false (use_pair (table [0,0,1,2,1,1,1]) rule12)
  let x := plus x 1235200 false (use_pair (table [0,7,11,9,6,6,6,4,2]) rule6)
  let x := plus x 511853 false (use_pair (table [0,0,0,1,1,1,1]) rule12)
  let x := plus x 879776 true (use_pair (table [0,0,0,0,0,0,0,3,6,6,0,0,5,4,7]) rule9)
  let x := plus x 393397 true (use_pair (table [0,0,0,3,5,0,1,0,1,6,0,0,20,25,30]) rule11)
  let x := plus x 7715035 true (use_pair (table [0,0,0,2,2]) rule12)
  let x := plus x 548218 false (use_pair (table [0,0,0,0,0,0,0,0,2,7,0,15]) rule5)
  let x := plus x 89350 false (use_pair (table [0,0,7,10,0,7,6,4,1,1]) rule6)
  let x := plus x 270845 false (use_pair (table [0,0,0,0,0,0,0,0,2,7,10,0,20]) rule5)
  let x := plus x 1560964 false (use_pair (table [0,7,6,8,7,6,6,4,1,1]) rule6)
  let x := plus x 436350 false (use_pair (table [0,0,1,1,3,2,1]) rule12)
  let x := plus x 556997 true (use_pair (table [0,0,0,3,4,0,1,0,1,6,10,15,0,25,30]) rule11)
  x

theorem rule13 : Known 40 265 (table [0,6,5,4,3,2,1]) 18 :=
  collect wide proof13 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof14 : Rule 40 265 :=
  let x := lead 40 265 903420414 2478440392 500397278 (table [0,0,0,0,0,0,0,76486167,225547319,301688947,316982322,339901156,371644574,413819374,532684902]) (table [0,0,0,0,0,0,0,26851019,93985435,95825344,111953153,119841757,130738464,142907831,198431112])
  let x := plus x 799867 true (use_pair (table [0,0,0,0,0,0,0,3,7,7,0,0,0,0,5]) rule9)
  let x := plus x 2175907 true (use_pair (table [0,0,0,0,2,2,1]) rule12)
  let x := plus x 8052649 true (use_pair (table [0,0,1,2,1,1,1]) rule12)
  let x := plus x 1752099 false (use_pair (table [0,0,0,0,0,0,0,3,9,15,0,0,0,0,44]) rule13)
  let x := plus x 1887158 true (use_pair (table [0,0,0,0,0,0,0,3,9,15,0,0,0,0,44]) rule13)
  let x := plus x 7523985 false (use_pair (table [0,0,0,0,0,0,0,3,9,14,20,26,32,38,44]) rule13)
  let x := plus x 2959505 true (use_pair (table [0,0,0,0,0,0,0,3,9,14,20,26,32,38,44]) rule13)
  let x := plus x 5945709 true (use_pair (table [0,0,0,0,2,2]) rule12)
  let x := plus x 251737 false (use_pair (table [0,0,0,0,1,0,0,3,9,14]) rule13)
  let x := plus x 15304 false (use_pair (table [0,0,0,0,0,3,5,4,2]) rule8)
  let x := plus x 340471 false (use_pair (table [0,0,0,0,0,3]) rule12)
  let x := plus x 966301 true (use_pair (table [0,0,0,3,0,0,0,3,9]) rule13)
  let x := plus x 1583172 false (use_pair (table [0,0,0,0,2,4,5,4,2]) rule8)
  let x := plus x 14067326 true (use_pair (table [0,0,0,3,2,1,1]) rule12)
  let x := plus x 549387 false (use_pair (table [0,0,0,3,1,0,0,3,9,14]) rule13)
  let x := plus x 289160 false (use_pair (table [0,0,0,0,2,3]) rule12)
  x

theorem rule14 : Known 40 265 (table [0,0,0,0,0,0,0,0,1,2,3,4,5,6,7]) 2 :=
  collect wide proof14 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof15 : Rule 40 265 :=
  let x := lead 40 265 0 0 0 (table []) (table [])
  let x := plus x 1 false (spend rule14)
  x

theorem rule15 : Known 40 265 (table [0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]) 2 :=
  collect wide proof15 _ _ 1 (by decide +kernel) (by decide +kernel)

private def proof16 : Rule 40 265 :=
  let x := lead 40 265 529935616 2351500392 326047697 (table [0,0,0,0,0,0,0,44012126]) (table [0,0,0,0,0,0,0,17664512,41915927,50748182,67334614,50134710,54307375,63215646,70099880])
  let x := plus x 15419159 true (use_pair (table [0,0,0,0,4,4,5,4,2]) rule8)
  let x := plus x 4912248 true (use_pair (table [0,0,0,6]) rule14)
  let x := plus x 1122676 false (use_pair (table [0,0,0,2,2]) rule15)
  let x := plus x 146717 false (use_pair (table [0,0,0,6,3]) rule14)
  let x := plus x 259825 false (use_pair (table [0,0,0,3,1]) rule15)
  let x := plus x 15419159 true (use_pair (table [0,0,0,0,0,5,5,4,3,3]) rule8)
  let x := plus x 8646113 false (use_pair (table [0,0,2,2]) rule15)
  let x := plus x 654534 false (use_pair (table [0,0,5,5,3]) rule14)
  let x := plus x 9229152 false (use_pair (table [0,0,2,1,1]) rule15)
  x

theorem rule16 : Known 40 265 (table [0,0,0,0,0,0,0,1]) 28 :=
  collect wide proof16 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof17 : Rule 40 265 :=
  let x := lead 40 265 4434019986 1970378756 956184237 (table [0,0,0,0,0,0,0,43630247,47478497,47845359,57996586,48444936,49061361,49793892,52524087]) (table [0,0,0,0,4610373,0,0,2393638,19203866,24623319,32159630,40987713,48801830,53610518,58173783])
  let x := plus x 290310725 false (spend rule11)
  let x := plus x 37333 true (use_pair (table [0,0,0,0,0,0,0,0,4,8,10,15,0,25]) rule5)
  let x := plus x 773570 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25,30]) rule5)
  let x := plus x 142834 true (use_pair (table [0,1,2,3,3,5,6,4,3]) rule8)
  let x := plus x 79346 false (use_pair (table [0,0,0,0,0,0,0,3,9,15,0,0,0,0,44]) rule13)
  let x := plus x 91444 false (use_pair (table [0,0,0,0,0,0,0,3,9,14,20,26,32,38,44]) rule13)
  let x := plus x 4897152 true (use_pair (table [0,0,0,0,2,5,5,4,2]) rule8)
  let x := plus x 109950 false (use_pair (table [0,0,0,0,0,1,0,3,9]) rule13)
  let x := plus x 4156009 true (use_pair (table [0,0,0,0,0,5,5,4,3,3]) rule8)
  let x := plus x 8477383 false (use_pair (table [0,0,2,1,1]) rule15)
  let x := plus x 752960 true (use_pair (table [0,0,0,0,3,5,5,4,4,1,5]) rule8)
  let x := plus x 2044352 false (use_pair (table [0,0,0,1,0,1]) rule15)
  let x := plus x 2194340 false (use_pair (table [0,0,1,2,1,1]) rule15)
  let x := plus x 44674 false (use_pair (table [0,0,2,1,0,2]) rule15)
  let x := plus x 8063545 true (use_pair (table [0,0,0,0,4,5,5,4,2,2]) rule8)
  let x := plus x 1052496 false (use_pair (table [0,0,2,1,0,1]) rule15)
  let x := plus x 4014388 true (use_pair (table [0,0,0,0,3,5,5,4,4,1,1]) rule8)
  let x := plus x 119842 true (use_pair (table [0,0,0,0,0,2,0,0,5,7,12,15,20]) rule11)
  x

theorem rule17 : Known 40 265 (table [0,5,4,3,2,1]) 4 :=
  collect wide proof17 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof18 : Rule 40 265 :=
  let x := lead 40 265 135 3558657294 426385568 (table [0,0,0,0,0,0,0,91771893,139998060,142155969,145285639,158954919,327816855,187498707,232204981]) (table [0,0,0,0,6817865,0,0,7925366,33247164,68416105,98127650,106612028,112002476,114358880,115149326])
  let x := plus x 54049669 false (spend rule17)
  let x := plus x 130952 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25,30]) rule5)
  let x := plus x 2098143 true (use_pair (table [0,7,4,5,8,6,6,4,2]) rule6)
  let x := plus x 2842909 true (use_pair (table [0,1,2,3,3,5,6,4,3]) rule8)
  let x := plus x 671167 false (use_pair (table [0,0,0,0,0,0,0,3,9,15,0,0,0,0,44]) rule13)
  let x := plus x 1899790 false (use_pair (table [0,0,0,0,0,0,0,3,9,14,20,26,32,38,44]) rule13)
  let x := plus x 1040861 true (use_pair (table [0,0,0,0,0,0,0,3,9,14,20,26,32,38,44]) rule13)
  let x := plus x 22700895 true (use_pair (table [0,0,0,0,2,5,5,4,2]) rule8)
  let x := plus x 1408956 false (use_pair (table [0,0,0,0,0,1,0,3,9]) rule13)
  let x := plus x 233604 true (use_pair (table [0,0,0,0,3,1,0,0,5,7,16,0,20,25,30]) rule11)
  let x := plus x 1442044 true (use_pair (table [0,0,0,0,0,0,0,0,3,7,10,15]) rule17)
  let x := plus x 607551 true (use_pair (table [0,0,0,0,0,0,0,0,0,7,10,0,20]) rule17)
  let x := plus x 186337 true (use_pair (table [0,0,0,0,0,0,0,0,0,7,10,0,0,25]) rule17)
  let x := plus x 120572 true (use_pair (table [0,0,0,0,0,0,0,0,4,6,0,15,20,25]) rule17)
  x

theorem rule18 : Known 40 265 (table [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8]) 29 :=
  collect wide proof18 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof19 : Rule 40 265 :=
  let x := lead 40 265 6321173287 3301295079 1441539732 (table [0,0,0,0,54224358,0,0,71869693,105012476,125889846,110477180,129190610,151564094,179259503,226731112]) (table [0,0,0,0,11120717,0,0,6381118,47202761,81585768,96654134,177397290,138931549,125353039,118208697])
  let x := plus x 9101499 true (use_pair (table [0,0,0,0,2,4,5,4,2]) rule16)
  let x := plus x 376383 true (use_pair (table [0,0,0,0,0,6,6,4,1,0,0,6,0,0,1]) rule18)
  let x := plus x 580229 true (use_pair (table [0,0,0,0,3,3,5,4,2]) rule16)
  let x := plus x 2007107 true (use_pair (table [0,0,0,0,0,0,0,0,3,5]) rule17)
  let x := plus x 1964007 true (use_pair (table [0,0,0,16,4,6,6,4,2]) rule18)
  let x := plus x 1212211 false (use_pair (table [0,0,0,0,0,1,0,0,0,0,3,0,0,2,2]) rule15)
  let x := plus x 75498 false (use_pair (table [0,0,0,0,0,0,0,0,2,0,19,0,0,32,35]) rule17)
  let x := plus x 8800374 true (use_pair (table [0,0,0,7,5,5,6,4,2,2]) rule18)
  let x := plus x 634509 false (use_pair (table [0,0,0,0,0,0,0,0,1,0,0,0,0,0,37]) rule17)
  let x := plus x 4392430 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10]) rule17)
  let x := plus x 7162152 true (use_pair (table [0,0,15,7,7,7,5,4,2]) rule18)
  x

theorem rule19 : Known 40 265 (table [0,1,1,1,1,1]) 2 :=
  collect wide proof19 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof20 : Rule 40 265 :=
  let x := lead 40 265 281637201 2442313044 307482659 (table [0,0,0,0,0,0,0,50484886,95010132,30315430,33871696,40341664,49468300,61107552,75172416]) (table [0,0,0,0,0,0,0,8118723,28318915,42920283,55887802,38577597,59491138,67906769,64885267])
  let x := plus x 342464 false (use_pair (table [0,0,2,2]) rule15)
  let x := plus x 6765042 true (use_pair (table [0,0,0,0,2,4,5,4,2]) rule16)
  let x := plus x 4059362 true (use_pair (table [0,0,0,0,3,3,5,4,2]) rule16)
  let x := plus x 74096 true (use_pair (table [0,0,0,0,0,0,0,0,6,11,0,15,0,0,30]) rule17)
  let x := plus x 422783 true (use_pair (table [0,0,0,0,0,0,0,0,4,10,15,15,20,25]) rule17)
  let x := plus x 1043166 true (use_pair (table [0,0,15,23,7,5,5,4,3,4,4]) rule18)
  let x := plus x 1490636 true (use_pair (table [0,0,0,0,0,0,0,0,2,4,5,5,11,12]) rule19)
  let x := plus x 7091330 false (use_pair (table [0,0,1,2,1]) rule15)
  let x := plus x 436530 true (use_pair (table [0,0,0,0,0,0,0,0,2,8,15,0,20,25,30]) rule17)
  let x := plus x 1932317 true (use_pair (table [0,0,0,3,7,5,5,4,1,2,4]) rule18)
  let x := plus x 3952052 true (use_pair (table [0,0,0,2,3,4,5,4,4,2]) rule16)
  let x := plus x 8123059 true (use_pair (table [0,0,0,2,4,5,5,4,4,2]) rule18)
  let x := plus x 398245 true (use_pair (table [0,0,0,0,0,0,0,0,2,2,0,0,0,7,7]) rule19)
  let x := plus x 3426806 true (use_pair (table [0,0,0,2,0,4,5,4,2,5]) rule16)
  let x := plus x 1656785 true (use_pair (table [0,0,0,0,0,0,0,0,2,3,3,0,0,0,13]) rule19)
  x

theorem rule20 : Known 40 265 (table [0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]) 27 :=
  collect wide proof20 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof21 : Rule 40 265 :=
  let x := lead 40 265 6753082188 4118383091 1628393068 (table [0,0,0,0,0,0,0,87378284,171313897,210575833,257608118,274088650,331169324,371956948,445906977]) (table [0,0,0,0,0,0,0,16013525,82015746,102975956,125608009,146758139,125320613,129380281,145916935])
  let x := plus x 22129572 false (use_pair (table [0,0,2,1,1]) rule15)
  let x := plus x 12617097 false (use_pair (table [0,0,1,2,1]) rule15)
  let x := plus x 15693114 false (use_pair (table [0,0,0,0,0,0,0,0,1,3,5,0,5,6,9]) rule19)
  let x := plus x 2257523 true (use_pair (table [0,0,2,2,2,1]) rule15)
  let x := plus x 6342855 true (use_pair (table [0,0,9,5,6,6,6,4]) rule18)
  let x := plus x 8907330 false (use_pair (table [0,0,2,2,0,1,0,0,0,0,0,3,0,4,3]) rule15)
  let x := plus x 567499 false (use_pair (table [0,0,0,0,0,0,0,0,1,0,0,22,0,34,37]) rule17)
  let x := plus x 588565 true (use_pair (table [0,7,14,8,0,6,6,4,2]) rule18)
  let x := plus x 3019643 false (use_pair (table [0,0,2,1,1,1,0,0,0,4,0,0,0,0,2]) rule15)
  let x := plus x 19990477 true (use_pair (table [0,0,1,2,3,1]) rule15)
  let x := plus x 1123544 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25]) rule17)
  let x := plus x 474916 true (use_pair (table [0,7,15,6,11,6,6,4,2]) rule18)
  let x := plus x 2337034 true (use_pair (table [0,0,0,0,0,0,0,0,1,2,6,7,5,6]) rule19)
  let x := plus x 517845 true (use_pair (table [0,0,0,0,0,0,0,0,2,5,10,15,0,0,30]) rule17)
  let x := plus x 8865967 true (use_pair (table [0,0,0,8,6,6,6,4,1]) rule18)
  let x := plus x 3140549 false (use_pair (table [0,0,0,0,0,0,0,0,1,2,3,5,0,0,8]) rule19)
  let x := plus x 12081311 true (use_pair (table [0,0,0,0,0,0,0,0,1,2,3,5,0,0,8]) rule19)
  let x := plus x 918484 false (use_pair (table [0,0,2,1,3,0,0,0,0,0,0,0,4,0,3]) rule15)
  let x := plus x 318645 false (use_pair (table [0,0,0,0,0,0,0,0,1,11,0,0,29,0,38]) rule17)
  let x := plus x 2249471 true (use_pair (table [0,0,0,0,0,0,0,0,1,2,0,0,7,0,9]) rule19)
  let x := plus x 475203 true (use_pair (table [0,0,10,23,6,6,6,4,2]) rule18)
  let x := plus x 1721335 true (use_pair (table [0,0,2,2,4,5,5,4,1]) rule20)
  let x := plus x 8239778 true (use_pair (table [0,0,11,5,6,6,6,4,2]) rule18)
  x

theorem rule21 : Known 40 265 (table [0,5,4,3,2,1,0,0,1,2,3,4,5,6,7]) 3 :=
  collect wide proof21 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof22 : Rule 40 265 :=
  let x := lead 40 265 264346742 2345797853 294335431 (table [0,0,0,0,0,0,0,48500555]) (table [0,0,0,0,0,0,0,7774898,29427880,50715921,46740186,54314900,55197076,61580548,67027004])
  let x := plus x 1295816 false (use_pair (table [0,0,0,2,1]) rule15)
  let x := plus x 647908 true (use_pair (table [0,0,0,0,0,0,0,0,2,4,5,5,11,12]) rule19)
  let x := plus x 2866797 true (use_pair (table [0,6,12,5,0,1]) rule14)
  let x := plus x 14068863 true (use_pair (table [0,0,1,2,3,5,5,4,2]) rule20)
  let x := plus x 3564911 true (use_pair (table [0,0,0,0,0,4,5,4,5,4,4]) rule20)
  let x := plus x 229980 true (use_pair (table [0,0,0,0,0,0,0,0,6,10,15,0,0,25]) rule21)
  let x := plus x 2437431 true (use_pair (table [0,0,0,0,0,4,5,4,3,5,2]) rule20)
  let x := plus x 308466 true (use_pair (table [0,0,0,0,0,0,0,0,4,11,13,0,20,0,30]) rule21)
  let x := plus x 1050116 true (use_pair (table [0,0,0,0,0,0,0,0,4,8,10,20]) rule21)
  let x := plus x 8066522 true (use_pair (table [0,0,0,0,0,4,5,4,3,2]) rule20)
  let x := plus x 679117 true (use_pair (table [0,0,0,0,0,0,0,0,4,8,0,0,20,25,30]) rule21)
  x

theorem rule22 : Known 40 265 (table [0,0,0,0,0,0,0,1]) 26 :=
  collect wide proof22 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof23 : Rule 40 265 :=
  let x := lead 40 265 4204698177 1724151624 891264980 (table [0,0,0,0,0,0,0,37932831,38750651,39295865,40163250,41204112,42930621,44727029,46688317]) (table [0,0,0,0,0,0,0,817820,16829195,21458617,37110407,39126529,45867172,50015260,52825255])
  let x := plus x 317365592 false (spend rule21)
  let x := plus x 699572 false (use_pair (table [0,0,2,1,0,2]) rule15)
  let x := plus x 3269298 false (use_pair (table [0,0,2,1,0,1]) rule15)
  let x := plus x 98894 true (use_pair (table [0,0,1,3,0,5,5,4,2]) rule20)
  let x := plus x 432120 true (use_pair (table [0,0,0,0,0,0,0,0,3,6,10,15,20,25]) rule17)
  let x := plus x 197522 true (use_pair (table [0,0,0,0,0,0,0,0,3,0,10,15,0,25,30]) rule17)
  let x := plus x 38755 false (use_pair (table [0,1,1,1,4,2]) rule15)
  let x := plus x 2473758 true (use_pair (table [0,0,0,0,0,4,5,4,3,2]) rule20)
  let x := plus x 7898985 false (use_pair (table [0,0,1,1,1]) rule15)
  let x := plus x 7497883 true (use_pair (table [0,0,0,0,3,5,5,4,2,2]) rule20)
  let x := plus x 47692 true (use_pair (table [0,0,0,0,0,0,0,0,4,7,16,15,20,0,30]) rule17)
  let x := plus x 293729 true (use_pair (table [0,0,0,0,0,1,0,0,4,7,16,15,20,0,30]) rule21)
  let x := plus x 5822133 true (use_pair (table [0,0,0,0,0,5,5,4,3,1]) rule20)
  let x := plus x 41302 true (use_pair (table [0,0,0,0,0,1,0,0,4,7,10,15,0,25,30]) rule21)
  let x := plus x 80371 true (use_pair (table [0,0,0,0,0,0,0,0,4,7,13,0,20,25,30]) rule17)
  let x := plus x 3482657 true (use_pair (table [0,0,0,0,3,5,5,4,3,1,2]) rule20)
  let x := plus x 73879 true (use_pair (table [0,0,0,0,14,1,0,0,4,7,13,0,20,25,30]) rule21)
  x

theorem rule23 : Known 40 265 (table [0,5,4,3,2,1]) 1 :=
  collect wide proof23 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof24 : Rule 40 265 :=
  let x := lead 40 265 114 3306818182 397727273 (table [0,0,0,0,0,0,0,79545455,102272727,108766234,110389610,116582492,124311295,133741259,146635461]) (table [0,0,0,0,0,0,0,0,60550606,99441532,97097355,118747581,138039881,115380350,174114430])
  let x := plus x 60606061 false (spend rule23)
  let x := plus x 1971243 true (use_pair (table [0,0,0,16,4,6,6,4,2]) rule18)
  let x := plus x 1600186 true (use_pair (table [0,7,15,6,11,6,6,4,2]) rule18)
  let x := plus x 64476 true (use_pair (table [0,0,1,2,3,5,5,4,2]) rule20)
  let x := plus x 11363636 false (use_pair (table [0,0,1,2,1,1,0,0,0,0,0,0,0,0,2]) rule15)
  let x := plus x 1930688 true (use_pair (table [0,0,0,8,6,6,6,4,1]) rule18)
  let x := plus x 16980978 true (use_pair (table [0,0,0,2,4,5,5,4,1]) rule20)
  let x := plus x 179701 true (use_pair (table [0,0,10,23,6,6,6,4,2]) rule18)
  let x := plus x 3843333 false (use_pair (table [0,0,2,2,0,0,0,0,0,0,0,0,0,0,1]) rule15)
  let x := plus x 15040606 false (use_pair (table [0,0,1,1,1]) rule15)
  let x := plus x 10435993 false (use_pair (table [0,0,0,0,0,0,0,0,1]) rule23)
  let x := plus x 3339716 true (use_pair (table [0,0,0,0,0,0,0,0,3,7,10,15,20,0,30]) rule23)
  let x := plus x 5681818 true (use_pair (table [0,0,0,0,0,5,5,3,2,1]) rule20)
  let x := plus x 927644 false (use_pair (table [0,0,0,0,0,0,0,0,1,7]) rule23)
  let x := plus x 1701546 true (use_pair (table [0,0,0,0,0,0,0,0,3,7,0,0,0,25]) rule23)
  x

theorem rule24 : Known 40 265 (table [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8]) 26 :=
  collect wide proof24 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof25 : Rule 40 265 :=
  let x := lead 40 265 6000000544 2432432432 1270270270 (table [0,0,0,0,39111235,0,0,54054054,81376931,94698772,101167607,142522613,179592237,212332778,412116895]) (table [0,0,0,0,7474669,0,0,0,131317392,101721028,76269551,67567568,83655084,83160083,111159547])
  let x := plus x 61589 true (use_pair (table [0,0,0,0,15]) rule1)
  let x := plus x 18735683 true (use_pair (table [0,0,0,3]) rule15)
  let x := plus x 38351355 true (use_pair (table [0,0,0,0,0,0,0,0,1]) rule23)
  let x := plus x 747542 false (use_pair (table [0,0,0,0,0,0,0,0,3,7,10,15,20,0,30]) rule23)
  let x := plus x 1527087 true (use_pair (table [0,0,0,0,0,0,0,0,3,7,10,15,20,0,30]) rule23)
  let x := plus x 2210815 true (use_pair (table [0,0,0,0,0,0,0,0,1,7]) rule23)
  let x := plus x 3292911 false (use_pair (table [0,0,0,0,0,0,0,0,3,9,0,17,21,25,30]) rule23)
  let x := plus x 146364 false (use_pair (table [0,0,0,0,0,0,0,0,3,5,13,15,20,25,30]) rule23)
  let x := plus x 725165 true (use_pair (table [0,0,0,0,0,0,0,0,3,5,13,15,20,25,30]) rule23)
  let x := plus x 5069952 true (use_pair (table [0,0,15,2,5,5,5,4]) rule24)
  let x := plus x 6132299 true (use_pair (table [0,0,2,2,3,5,5,4]) rule22)
  let x := plus x 15824776 true (use_pair (table [0,0,2,5,4,5,5,4]) rule24)
  x

theorem rule25 : Known 40 265 (table [0,1,1,1,1,1]) 0 :=
  collect wide proof25 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof26 : Rule 40 265 :=
  let x := lead 40 265 0 312792480 14894880 (table [0,0,0,0,0,0,0,0,335134800,55855800,30466800,20945925,15958800,12889800,10810800]) (table [0,0,0,0,0,0,0,29789760,44684640,32768736,27661920,24824800,23019360,21769440,20852832])
  let x := plus x 312792480 false (spend rule25)
  let x := plus x 2763000240 true (spend rule25)
  let x := plus x 7447440 true (use_pair (table [0,0,0,1,0,0,5,3]) rule22)
  x

theorem rule26 : Known 40 265 (table [0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]) 25 :=
  collect wide proof26 _ _ 335134800 (by decide +kernel) (by decide +kernel)

private def proof27 : Rule 40 265 :=
  let x := lead 40 265 2606604 0 372372 (table [0,0,0,0,0,0,0,0,372372,124124,101556,93093,88660,85932,84084]) (table [])
  let x := plus x 3351348 true (spend rule25)
  x

theorem rule27 : Known 40 265 (table [0,0,0,0,0,0,1]) 15 :=
  collect wide proof27 _ _ 372372 (by decide +kernel) (by decide +kernel)

private def proof28 : Rule 40 265 :=
  let x := lead 40 265 0 0 0 (table [0,0,0,0,0,0,0,0,1489488,248248,135408,93093,70928,57288,48048]) (table [])
  let x := plus x 1489488 false (spend rule25)
  let x := plus x 13405392 true (spend rule25)
  x

theorem rule28 : Known 40 265 (table [0,1,1,1,1,1,0,0,1,1,1,1,1,1,1]) 0 :=
  collect wide proof28 _ _ 1489488 (by decide +kernel) (by decide +kernel)

private def proof29 : Rule 40 265 :=
  let x := lead 40 265 0 28 0 (table []) (table [0,0,0,0,0,0,0,4])
  let x := plus x 2 true (spend rule27)
  let x := plus x 574 false (spend rule28)
  let x := plus x 112 true (spend rule28)
  let x := plus x 1 true (use_pair (table [0,0,0,0,0,0,5,3]) rule26)
  x

theorem rule29 : Known 40 265 (table [0,0,0,0,0,0,0,1,3,5,7,9,11,13,15]) 25 :=
  collect wide proof29 _ _ 46 (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square40
