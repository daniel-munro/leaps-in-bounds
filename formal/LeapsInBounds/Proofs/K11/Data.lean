module

public import LeapsInBounds.Proofs.K11.Groups
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Kissing11Field

/- The two integer coefficients in a coordinate give its numerator in ℤ[√2].
Each nine-bit mask flips selected head coordinates and optionally the entire tail. -/

def group0 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,3), (0,3)], [0,256]⟩
def group1 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,1), (0,-4), (0,1)], [0,256]⟩
def group2 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,1), (0,-1), (0,4)], [0,256]⟩
def group3 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,3), (0,0), (0,-3)], [0,256]⟩
def group4 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,3), (0,3), (0,0)], [0,256]⟩
def group5 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,4), (0,-1), (0,1)], [0,256]⟩
def group6 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,0), (0,0), (0,0), (0,0)], [0,128]⟩
def group7 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,0), (0,0), (0,0), (0,0), (0,0)], [0,64]⟩
def group8 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (0,0), (6,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,32]⟩
def group9 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (3,0), (3,0), (0,0), (0,0), (3,0)], [0,16,64,80,128,144,192,208,256,272,320,336,384,400,448,464]⟩
def group10 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (3,0), (3,0), (0,0), (3,0), (0,0), (3,0), (0,0)], [0,16,32,48,128,144,160,176,256,272,288,304,384,400,416,432]⟩
def group11 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (3,0), (3,0), (3,0), (0,0), (3,0), (0,0), (0,0)], [0,16,32,48,64,80,96,112,256,272,288,304,320,336,352,368]⟩
def group12 : SignGroup := ⟨![(0,0), (0,0), (0,0), (0,0), (6,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,16]⟩
def group13 : SignGroup := ⟨![(0,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,1), (0,2), (0,-2)], [0,8,128,136,256,264,384,392]⟩
def group14 : SignGroup := ⟨![(0,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,2), (0,-2), (0,-1)], [0,8,128,136,256,264,384,392]⟩
def group15 : SignGroup := ⟨![(0,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,2), (0,1), (0,2)], [0,8,128,136,256,264,384,392]⟩
def group16 : SignGroup := ⟨![(0,0), (0,0), (0,0), (3,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (3,0)], [0,8,32,40,64,72,96,104,256,264,288,296,320,328,352,360]⟩
def group17 : SignGroup := ⟨![(0,0), (0,0), (0,0), (3,0), (3,0), (0,0), (3,0), (0,0), (0,0), (3,0), (0,0)], [0,8,16,24,64,72,80,88,256,264,272,280,320,328,336,344]⟩
def group18 : SignGroup := ⟨![(0,0), (0,0), (0,0), (6,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,8]⟩
def group19 : SignGroup := ⟨![(0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (3,0), (0,0), (3,0), (0,0)], [0,4,64,68,128,132,192,196,256,260,320,324,384,388,448,452]⟩
def group20 : SignGroup := ⟨![(0,0), (0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,1), (0,2), (0,-2)], [0,4,32,36,256,260,288,292]⟩
def group21 : SignGroup := ⟨![(0,0), (0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,2), (0,-2), (0,-1)], [0,4,32,36,256,260,288,292]⟩
def group22 : SignGroup := ⟨![(0,0), (0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,2), (0,1), (0,2)], [0,4,32,36,256,260,288,292]⟩
def group23 : SignGroup := ⟨![(0,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0)], [0,4,16,20,128,132,144,148,256,260,272,276,384,388,400,404]⟩
def group24 : SignGroup := ⟨![(0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0)], [0,4,8,12,64,68,72,76,256,260,264,268,320,324,328,332]⟩
def group25 : SignGroup := ⟨![(0,0), (0,0), (3,0), (3,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (0,0)], [0,4,8,12,32,36,40,44,128,132,136,140,160,164,168,172]⟩
def group26 : SignGroup := ⟨![(0,0), (0,0), (3,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0)], [0,4,8,12,16,20,24,28,256,260,264,268,272,276,280,284]⟩
def group27 : SignGroup := ⟨![(0,0), (0,0), (6,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,4]⟩
def group28 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (0,0), (0,0), (3,0), (3,0), (3,0), (0,0), (0,0)], [0,2,64,66,128,130,192,194,256,258,320,322,384,386,448,450]⟩
def group29 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (3,0)], [0,2,32,34,128,130,160,162,256,258,288,290,384,386,416,418]⟩
def group30 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (3,0), (0,0)], [0,2,32,34,64,66,96,98,256,258,288,290,320,322,352,354]⟩
def group31 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,1), (0,2), (0,-2)], [0,2,16,18,256,258,272,274]⟩
def group32 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,2), (0,-2), (0,-1)], [0,2,16,18,256,258,272,274]⟩
def group33 : SignGroup := ⟨![(0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,2), (0,1), (0,2)], [0,2,16,18,256,258,272,274]⟩
def group34 : SignGroup := ⟨![(0,0), (3,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0)], [0,2,8,10,32,34,40,42,256,258,264,266,288,290,296,298]⟩
def group35 : SignGroup := ⟨![(0,0), (3,0), (0,0), (3,0), (3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0)], [0,2,8,10,16,18,24,26,128,130,136,138,144,146,152,154]⟩
def group36 : SignGroup := ⟨![(0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0)], [0,2,4,6,64,66,68,70,256,258,260,262,320,322,324,326]⟩
def group37 : SignGroup := ⟨![(0,0), (3,0), (3,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,2,4,6,16,18,20,22,32,34,36,38,48,50,52,54]⟩
def group38 : SignGroup := ⟨![(0,0), (3,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0)], [0,2,4,6,8,10,12,14,256,258,260,262,264,266,268,270]⟩
def group39 : SignGroup := ⟨![(0,0), (6,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,2]⟩
def group40 : SignGroup := ⟨![(3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,1), (0,2), (0,-2)], [0,1,64,65,256,257,320,321]⟩
def group41 : SignGroup := ⟨![(3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,2), (0,-2), (0,-1)], [0,1,64,65,256,257,320,321]⟩
def group42 : SignGroup := ⟨![(3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,2), (0,1), (0,2)], [0,1,64,65,256,257,320,321]⟩
def group43 : SignGroup := ⟨![(3,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (3,0), (3,0), (0,0), (0,0)], [0,1,32,33,128,129,160,161,256,257,288,289,384,385,416,417]⟩
def group44 : SignGroup := ⟨![(3,0), (0,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (3,0)], [0,1,16,17,32,33,48,49,256,257,272,273,288,289,304,305]⟩
def group45 : SignGroup := ⟨![(3,0), (0,0), (0,0), (3,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0)], [0,1,8,9,64,65,72,73,128,129,136,137,192,193,200,201]⟩
def group46 : SignGroup := ⟨![(3,0), (0,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,0)], [0,1,8,9,32,33,40,41,256,257,264,265,288,289,296,297]⟩
def group47 : SignGroup := ⟨![(3,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,0)], [0,1,8,9,16,17,24,25,256,257,264,265,272,273,280,281]⟩
def group48 : SignGroup := ⟨![(3,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,0), (3,0)], [0,1,4,5,128,129,132,133,256,257,260,261,384,385,388,389]⟩
def group49 : SignGroup := ⟨![(3,0), (0,0), (3,0), (0,0), (0,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0)], [0,1,4,5,32,33,36,37,64,65,68,69,96,97,100,101]⟩
def group50 : SignGroup := ⟨![(3,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0)], [0,1,4,5,16,17,20,21,256,257,260,261,272,273,276,277]⟩
def group51 : SignGroup := ⟨![(3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (3,0), (0,0)], [0,1,2,3,128,129,130,131,256,257,258,259,384,385,386,387]⟩
def group52 : SignGroup := ⟨![(3,0), (3,0), (0,0), (0,0), (3,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,0)], [0,1,2,3,16,17,18,19,64,65,66,67,80,81,82,83]⟩
def group53 : SignGroup := ⟨![(3,0), (3,0), (0,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0)], [0,1,2,3,8,9,10,11,256,257,258,259,264,265,266,267]⟩
def group54 : SignGroup := ⟨![(3,0), (3,0), (3,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,0), (0,0), (0,0)], [0,1,2,3,4,5,6,7,256,257,258,259,260,261,262,263]⟩
def group55 : SignGroup := ⟨![(6,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)], [0,1]⟩

def tail56 : List SignGroup := []
def tail55 : List SignGroup := group55 :: tail56
def tail54 : List SignGroup := group54 :: tail55
def tail53 : List SignGroup := group53 :: tail54
def tail52 : List SignGroup := group52 :: tail53
def tail51 : List SignGroup := group51 :: tail52
def tail50 : List SignGroup := group50 :: tail51
def tail49 : List SignGroup := group49 :: tail50
def tail48 : List SignGroup := group48 :: tail49
def tail47 : List SignGroup := group47 :: tail48
def tail46 : List SignGroup := group46 :: tail47
def tail45 : List SignGroup := group45 :: tail46
def tail44 : List SignGroup := group44 :: tail45
def tail43 : List SignGroup := group43 :: tail44
def tail42 : List SignGroup := group42 :: tail43
def tail41 : List SignGroup := group41 :: tail42
def tail40 : List SignGroup := group40 :: tail41
def tail39 : List SignGroup := group39 :: tail40
def tail38 : List SignGroup := group38 :: tail39
def tail37 : List SignGroup := group37 :: tail38
def tail36 : List SignGroup := group36 :: tail37
def tail35 : List SignGroup := group35 :: tail36
def tail34 : List SignGroup := group34 :: tail35
def tail33 : List SignGroup := group33 :: tail34
def tail32 : List SignGroup := group32 :: tail33
def tail31 : List SignGroup := group31 :: tail32
def tail30 : List SignGroup := group30 :: tail31
def tail29 : List SignGroup := group29 :: tail30
def tail28 : List SignGroup := group28 :: tail29
def tail27 : List SignGroup := group27 :: tail28
def tail26 : List SignGroup := group26 :: tail27
def tail25 : List SignGroup := group25 :: tail26
def tail24 : List SignGroup := group24 :: tail25
def tail23 : List SignGroup := group23 :: tail24
def tail22 : List SignGroup := group22 :: tail23
def tail21 : List SignGroup := group21 :: tail22
def tail20 : List SignGroup := group20 :: tail21
def tail19 : List SignGroup := group19 :: tail20
def tail18 : List SignGroup := group18 :: tail19
def tail17 : List SignGroup := group17 :: tail18
def tail16 : List SignGroup := group16 :: tail17
def tail15 : List SignGroup := group15 :: tail16
def tail14 : List SignGroup := group14 :: tail15
def tail13 : List SignGroup := group13 :: tail14
def tail12 : List SignGroup := group12 :: tail13
def tail11 : List SignGroup := group11 :: tail12
def tail10 : List SignGroup := group10 :: tail11
def tail9 : List SignGroup := group9 :: tail10
def tail8 : List SignGroup := group8 :: tail9
def tail7 : List SignGroup := group7 :: tail8
def tail6 : List SignGroup := group6 :: tail7
def tail5 : List SignGroup := group5 :: tail6
def tail4 : List SignGroup := group4 :: tail5
def tail3 : List SignGroup := group3 :: tail4
def tail2 : List SignGroup := group2 :: tail3
def tail1 : List SignGroup := group1 :: tail2
def tail0 : List SignGroup := group0 :: tail1

def witnessGroups : List SignGroup := tail0

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem good56 : groupsGood tail56 = true := by decide +kernel
private theorem step55 : groupStep group55 tail56 = true := by decide +kernel
private theorem good55 : groupsGood tail55 = true :=
  groupsGood_cons group55 tail56 step55 good56
private theorem step54 : groupStep group54 tail55 = true := by decide +kernel
private theorem good54 : groupsGood tail54 = true :=
  groupsGood_cons group54 tail55 step54 good55
private theorem step53 : groupStep group53 tail54 = true := by decide +kernel
private theorem good53 : groupsGood tail53 = true :=
  groupsGood_cons group53 tail54 step53 good54
private theorem step52 : groupStep group52 tail53 = true := by decide +kernel
private theorem good52 : groupsGood tail52 = true :=
  groupsGood_cons group52 tail53 step52 good53
private theorem step51 : groupStep group51 tail52 = true := by decide +kernel
private theorem good51 : groupsGood tail51 = true :=
  groupsGood_cons group51 tail52 step51 good52
private theorem step50 : groupStep group50 tail51 = true := by decide +kernel
private theorem good50 : groupsGood tail50 = true :=
  groupsGood_cons group50 tail51 step50 good51
private theorem step49 : groupStep group49 tail50 = true := by decide +kernel
private theorem good49 : groupsGood tail49 = true :=
  groupsGood_cons group49 tail50 step49 good50
private theorem step48 : groupStep group48 tail49 = true := by decide +kernel
private theorem good48 : groupsGood tail48 = true :=
  groupsGood_cons group48 tail49 step48 good49
private theorem step47 : groupStep group47 tail48 = true := by decide +kernel
private theorem good47 : groupsGood tail47 = true :=
  groupsGood_cons group47 tail48 step47 good48
private theorem step46 : groupStep group46 tail47 = true := by decide +kernel
private theorem good46 : groupsGood tail46 = true :=
  groupsGood_cons group46 tail47 step46 good47
private theorem step45 : groupStep group45 tail46 = true := by decide +kernel
private theorem good45 : groupsGood tail45 = true :=
  groupsGood_cons group45 tail46 step45 good46
private theorem step44 : groupStep group44 tail45 = true := by decide +kernel
private theorem good44 : groupsGood tail44 = true :=
  groupsGood_cons group44 tail45 step44 good45
private theorem step43 : groupStep group43 tail44 = true := by decide +kernel
private theorem good43 : groupsGood tail43 = true :=
  groupsGood_cons group43 tail44 step43 good44
private theorem step42 : groupStep group42 tail43 = true := by decide +kernel
private theorem good42 : groupsGood tail42 = true :=
  groupsGood_cons group42 tail43 step42 good43
private theorem step41 : groupStep group41 tail42 = true := by decide +kernel
private theorem good41 : groupsGood tail41 = true :=
  groupsGood_cons group41 tail42 step41 good42
private theorem step40 : groupStep group40 tail41 = true := by decide +kernel
private theorem good40 : groupsGood tail40 = true :=
  groupsGood_cons group40 tail41 step40 good41
private theorem step39 : groupStep group39 tail40 = true := by decide +kernel
private theorem good39 : groupsGood tail39 = true :=
  groupsGood_cons group39 tail40 step39 good40
private theorem step38 : groupStep group38 tail39 = true := by decide +kernel
private theorem good38 : groupsGood tail38 = true :=
  groupsGood_cons group38 tail39 step38 good39
private theorem step37 : groupStep group37 tail38 = true := by decide +kernel
private theorem good37 : groupsGood tail37 = true :=
  groupsGood_cons group37 tail38 step37 good38
private theorem step36 : groupStep group36 tail37 = true := by decide +kernel
private theorem good36 : groupsGood tail36 = true :=
  groupsGood_cons group36 tail37 step36 good37
private theorem step35 : groupStep group35 tail36 = true := by decide +kernel
private theorem good35 : groupsGood tail35 = true :=
  groupsGood_cons group35 tail36 step35 good36
private theorem step34 : groupStep group34 tail35 = true := by decide +kernel
private theorem good34 : groupsGood tail34 = true :=
  groupsGood_cons group34 tail35 step34 good35
private theorem step33 : groupStep group33 tail34 = true := by decide +kernel
private theorem good33 : groupsGood tail33 = true :=
  groupsGood_cons group33 tail34 step33 good34
private theorem step32 : groupStep group32 tail33 = true := by decide +kernel
private theorem good32 : groupsGood tail32 = true :=
  groupsGood_cons group32 tail33 step32 good33
private theorem step31 : groupStep group31 tail32 = true := by decide +kernel
private theorem good31 : groupsGood tail31 = true :=
  groupsGood_cons group31 tail32 step31 good32
private theorem step30 : groupStep group30 tail31 = true := by decide +kernel
private theorem good30 : groupsGood tail30 = true :=
  groupsGood_cons group30 tail31 step30 good31
private theorem step29 : groupStep group29 tail30 = true := by decide +kernel
private theorem good29 : groupsGood tail29 = true :=
  groupsGood_cons group29 tail30 step29 good30
private theorem step28 : groupStep group28 tail29 = true := by decide +kernel
private theorem good28 : groupsGood tail28 = true :=
  groupsGood_cons group28 tail29 step28 good29
private theorem step27 : groupStep group27 tail28 = true := by decide +kernel
private theorem good27 : groupsGood tail27 = true :=
  groupsGood_cons group27 tail28 step27 good28
private theorem step26 : groupStep group26 tail27 = true := by decide +kernel
private theorem good26 : groupsGood tail26 = true :=
  groupsGood_cons group26 tail27 step26 good27
private theorem step25 : groupStep group25 tail26 = true := by decide +kernel
private theorem good25 : groupsGood tail25 = true :=
  groupsGood_cons group25 tail26 step25 good26
private theorem step24 : groupStep group24 tail25 = true := by decide +kernel
private theorem good24 : groupsGood tail24 = true :=
  groupsGood_cons group24 tail25 step24 good25
private theorem step23 : groupStep group23 tail24 = true := by decide +kernel
private theorem good23 : groupsGood tail23 = true :=
  groupsGood_cons group23 tail24 step23 good24
private theorem step22 : groupStep group22 tail23 = true := by decide +kernel
private theorem good22 : groupsGood tail22 = true :=
  groupsGood_cons group22 tail23 step22 good23
private theorem step21 : groupStep group21 tail22 = true := by decide +kernel
private theorem good21 : groupsGood tail21 = true :=
  groupsGood_cons group21 tail22 step21 good22
private theorem step20 : groupStep group20 tail21 = true := by decide +kernel
private theorem good20 : groupsGood tail20 = true :=
  groupsGood_cons group20 tail21 step20 good21
private theorem step19 : groupStep group19 tail20 = true := by decide +kernel
private theorem good19 : groupsGood tail19 = true :=
  groupsGood_cons group19 tail20 step19 good20
private theorem step18 : groupStep group18 tail19 = true := by decide +kernel
private theorem good18 : groupsGood tail18 = true :=
  groupsGood_cons group18 tail19 step18 good19
private theorem step17 : groupStep group17 tail18 = true := by decide +kernel
private theorem good17 : groupsGood tail17 = true :=
  groupsGood_cons group17 tail18 step17 good18
private theorem step16 : groupStep group16 tail17 = true := by decide +kernel
private theorem good16 : groupsGood tail16 = true :=
  groupsGood_cons group16 tail17 step16 good17
private theorem step15 : groupStep group15 tail16 = true := by decide +kernel
private theorem good15 : groupsGood tail15 = true :=
  groupsGood_cons group15 tail16 step15 good16
private theorem step14 : groupStep group14 tail15 = true := by decide +kernel
private theorem good14 : groupsGood tail14 = true :=
  groupsGood_cons group14 tail15 step14 good15
private theorem step13 : groupStep group13 tail14 = true := by decide +kernel
private theorem good13 : groupsGood tail13 = true :=
  groupsGood_cons group13 tail14 step13 good14
private theorem step12 : groupStep group12 tail13 = true := by decide +kernel
private theorem good12 : groupsGood tail12 = true :=
  groupsGood_cons group12 tail13 step12 good13
private theorem step11 : groupStep group11 tail12 = true := by decide +kernel
private theorem good11 : groupsGood tail11 = true :=
  groupsGood_cons group11 tail12 step11 good12
private theorem step10 : groupStep group10 tail11 = true := by decide +kernel
private theorem good10 : groupsGood tail10 = true :=
  groupsGood_cons group10 tail11 step10 good11
private theorem step9 : groupStep group9 tail10 = true := by decide +kernel
private theorem good9 : groupsGood tail9 = true :=
  groupsGood_cons group9 tail10 step9 good10
private theorem step8 : groupStep group8 tail9 = true := by decide +kernel
private theorem good8 : groupsGood tail8 = true :=
  groupsGood_cons group8 tail9 step8 good9
private theorem step7 : groupStep group7 tail8 = true := by decide +kernel
private theorem good7 : groupsGood tail7 = true :=
  groupsGood_cons group7 tail8 step7 good8
private theorem step6 : groupStep group6 tail7 = true := by decide +kernel
private theorem good6 : groupsGood tail6 = true :=
  groupsGood_cons group6 tail7 step6 good7
private theorem step5 : groupStep group5 tail6 = true := by decide +kernel
private theorem good5 : groupsGood tail5 = true :=
  groupsGood_cons group5 tail6 step5 good6
private theorem step4 : groupStep group4 tail5 = true := by decide +kernel
private theorem good4 : groupsGood tail4 = true :=
  groupsGood_cons group4 tail5 step4 good5
private theorem step3 : groupStep group3 tail4 = true := by decide +kernel
private theorem good3 : groupsGood tail3 = true :=
  groupsGood_cons group3 tail4 step3 good4
private theorem step2 : groupStep group2 tail3 = true := by decide +kernel
private theorem good2 : groupsGood tail2 = true :=
  groupsGood_cons group2 tail3 step2 good3
private theorem step1 : groupStep group1 tail2 = true := by decide +kernel
private theorem good1 : groupsGood tail1 = true :=
  groupsGood_cons group1 tail2 step1 good2
private theorem step0 : groupStep group0 tail1 = true := by decide +kernel
private theorem good0 : groupsGood tail0 = true :=
  groupsGood_cons group0 tail1 step0 good1

theorem certificateGood : groupsGood witnessGroups = true := good0
theorem certificateCount : (witnessGroups.flatMap members).length = 604 := by decide +kernel

end Kissing11Field
