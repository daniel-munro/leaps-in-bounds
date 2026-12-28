module
public import LeapsInBounds.Proofs.BandMasks18

/- The known strip count for 13 stamps, in both directions.
   Group the completions of the 174 rooted eight-stamp prefixes into
   small subtotals to limit the size of each kernel reduction. -/

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.Stamp13
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def tab := (schedule (rules 1 13) 1 12).map (·.map packRule)
private def front := tab.take 7
private def back := tab.drop 7
private def totals (xs : List ℕ) := (xs.map fun x => maskedCount back 8 x 11019960576).sum

private def nodes0 : List ℕ := [686364318, 1264572126]
private theorem sum0 : totals nodes0 = 628 := by decide +kernel

private def nodes1 : List ℕ := [2487017646, 3711451554, 1328817438]
private theorem sum1 : totals nodes1 = 477 := by decide +kernel

private def nodes2 : List ℕ := [1907025246, 2621060334]
private theorem sum2 : totals nodes2 = 618 := by decide +kernel

private def nodes3 : List ℕ := [3199268142, 3913524162]
private theorem sum3 : totals nodes3 = 582 := by decide +kernel

private def nodes4 : List ℕ := [4491731970, 1334171214, 1912379022]
private theorem sum4 : totals nodes4 = 570 := by decide +kernel

private def nodes5 : List ℕ := [754178814, 1976624334]
private theorem sum5 : totals nodes5 = 501 := by decide +kernel

private def nodes6 : List ℕ := [2554832142, 3779266050, 1405962486]
private theorem sum6 : totals nodes6 = 537 := by decide +kernel

private def nodes7 : List ℕ := [2630396394, 3208604202, 825970086]
private theorem sum7 : totals nodes7 = 649 := by decide +kernel

private def nodes8 : List ℕ := [3272849514, 3851057322, 1334567790]
private theorem sum8 : totals nodes8 = 598 := by decide +kernel

private def nodes9 : List ℕ := [1912775598, 3135221118, 1977020910]
private theorem sum9 : totals nodes9 = 568 := by decide +kernel

private def nodes10 : List ℕ := [2555228718, 690131790]
private theorem sum10 : totals nodes10 = 525 := by decide +kernel

private def nodes11 : List ℕ := [1268339598, 3715219026]
private theorem sum11 : totals nodes11 = 357 := by decide +kernel

private def nodes12 : List ℕ := [1982374686, 2560582494]
private theorem sum12 : totals nodes12 = 560 := by decide +kernel

private def nodes13 : List ℕ := [1402382286, 2624827806]
private theorem sum13 : totals nodes13 = 305 := by decide +kernel

private def nodes14 : List ℕ := [3203035614, 3917291634]
private theorem sum14 : totals nodes14 = 640 := by decide +kernel

private def nodes15 : List ℕ := [4495499442, 1338556194]
private theorem sum15 : totals nodes15 = 458 := by decide +kernel

private def nodes16 : List ℕ := [1916764002, 2631020022, 3209227830]
private theorem sum16 : totals nodes16 = 650 := by decide +kernel

private def nodes17 : List ℕ := [4431673350, 3273473142, 3851680950]
private theorem sum17 : totals nodes17 = 631 := by decide +kernel

private def nodes18 : List ℕ := [694120194, 1272328002, 2496761910]
private theorem sum18 : totals nodes18 = 562 := by decide +kernel

private def nodes19 : List ℕ := [3278826918, 3857034726, 2698834518]
private theorem sum19 : totals nodes19 = 636 := by decide +kernel

private def nodes20 : List ℕ := [3921280038, 4499487846]
private theorem sum20 : totals nodes20 = 471 := by decide +kernel

private def nodes21 : List ℕ := [1334595330, 1912803138, 3135248658]
private theorem sum21 : totals nodes21 = 594 := by decide +kernel

private def nodes22 : List ℕ := [1977048450, 2555256258, 822411918]
private theorem sum22 : totals nodes22 = 634 := by decide +kernel

private def nodes23 : List ℕ := [3269291346, 3847499154, 1982402226]
private theorem sum23 : totals nodes23 = 635 := by decide +kernel

private def nodes24 : List ℕ := [2560610034, 1402409826, 2624855346]
private theorem sum24 : totals nodes24 = 466 := by decide +kernel

private def nodes25 : List ℕ := [3203063154, 686573622]
private theorem sum25 : totals nodes25 = 517 := by decide +kernel

private def nodes26 : List ℕ := [1264781430, 3711660858, 1329026742]
private theorem sum26 : totals nodes26 = 499 := by decide +kernel

private def nodes27 : List ℕ := [1907234550, 3131668458, 3913733466]
private theorem sum27 : totals nodes27 = 646 := by decide +kernel

private def nodes28 : List ℕ := [4491941274, 758364894]
private theorem sum28 : totals nodes28 = 435 := by decide +kernel

private def nodes29 : List ℕ := [1982798802, 2561006610, 3783452130]
private theorem sum29 : totals nodes29 = 654 := by decide +kernel

private def nodes30 : List ℕ := [2625251922, 3203459730, 1338362802]
private theorem sum30 : totals nodes30 = 567 := by decide +kernel

private def nodes31 : List ℕ := [1916570610, 2630605698, 3208813506]
private theorem sum31 : totals nodes31 = 606 := by decide +kernel

private def nodes32 : List ℕ := [826179390, 2050613298, 3273058818]
private theorem sum32 : totals nodes32 = 585 := by decide +kernel

private def nodes33 : List ℕ := [3851266626, 1334597166]
private theorem sum33 : totals nodes33 = 656 := by decide +kernel

private def nodes34 : List ℕ := [1912804974, 3135250494, 4359684402]
private theorem sum34 : totals nodes34 = 585 := by decide +kernel

private def nodes35 : List ℕ := [1977050286, 2555258094, 3269293182]
private theorem sum35 : totals nodes35 = 606 := by decide +kernel

private def nodes36 : List ℕ := [3847500990, 1982404062, 2560611870]
private theorem sum36 : totals nodes36 = 567 := by decide +kernel

private def nodes37 : List ℕ := [1402411662, 2624857182, 3203064990]
private theorem sum37 : totals nodes37 = 654 := by decide +kernel

private def nodes38 : List ℕ := [4427498898, 693922518, 1272130326]
private theorem sum38 : totals nodes38 = 628 := by decide +kernel

private def nodes39 : List ℕ := [2054195334, 3278629242, 3856837050]
private theorem sum39 : totals nodes39 = 594 := by decide +kernel

private def nodes40 : List ℕ := [1474202934, 3921082362]
private theorem sum40 : totals nodes40 = 358 := by decide +kernel

private def nodes41 : List ℕ := [4499290170, 1982800638, 2561008446]
private theorem sum41 : totals nodes41 = 656 := by decide +kernel

private def nodes42 : List ℕ := [3783453966, 2625253758, 3203461566]
private theorem sum42 : totals nodes42 = 520 := by decide +kernel

private def nodes43 : List ℕ := [1338364638, 1916572446, 4363451874]
private theorem sum43 : totals nodes43 = 646 := by decide +kernel

private def nodes44 : List ℕ := [2630607534, 3208815342, 2050615134]
private theorem sum44 : totals nodes44 = 565 := by decide +kernel

private def nodes45 : List ℕ := [3273060654, 3851268462]
private theorem sum45 : totals nodes45 = 459 := by decide +kernel

private def nodes46 : List ℕ := [686375946, 1264583754]
private theorem sum46 : totals nodes46 = 471 := by decide +kernel

private def nodes47 : List ℕ := [2487029274, 1328829066, 1907036874]
private theorem sum47 : totals nodes47 = 636 := by decide +kernel

private def nodes48 : List ℕ := [2689101882, 3913535790, 4491743598]
private theorem sum48 : totals nodes48 = 562 := by decide +kernel

private def nodes49 : List ℕ := [1334182842, 1912390650, 754190442]
private theorem sum49 : totals nodes49 = 631 := by decide +kernel

private def nodes50 : List ℕ := [1976635962, 2554843770, 3269099790]
private theorem sum50 : totals nodes50 = 650 := by decide +kernel

private def nodes51 : List ℕ := [3847307598, 690364350]
private theorem sum51 : totals nodes51 = 458 := by decide +kernel

private def nodes52 : List ℕ := [1268572158, 1982828178]
private theorem sum52 : totals nodes52 = 640 := by decide +kernel

private def nodes53 : List ℕ := [2561035986, 3783481506, 2625281298]
private theorem sum53 : totals nodes53 = 435 := by decide +kernel

private def nodes54 : List ℕ := [3203489106, 1470644766]
private theorem sum54 : totals nodes54 = 575 := by decide +kernel

private def nodes55 : List ℕ := [3917524194, 4495732002]
private theorem sum55 : totals nodes55 = 531 := by decide +kernel

private def nodes56 : List ℕ := [2630635074, 3208842882, 2050642674]
private theorem sum56 : totals nodes56 = 622 := by decide +kernel

private def nodes57 : List ℕ := [3273088194, 3851296002, 1334806470]
private theorem sum57 : totals nodes57 = 598 := by decide +kernel

private def nodes58 : List ℕ := [1913014278, 4359893706, 1977259590]
private theorem sum58 : totals nodes58 = 569 := by decide +kernel

private def nodes59 : List ℕ := [2555467398, 3779901306, 1406597742]
private theorem sum59 : totals nodes59 = 525 := by decide +kernel

private def nodes60 : List ℕ := [2631031650, 3209239458]
private theorem sum60 : totals nodes60 = 426 := by decide +kernel

private def nodes61 : List ℕ := [4431684978, 3273484770, 3851692578]
private theorem sum61 : totals nodes61 = 657 := by decide +kernel

private def nodes62 : List ℕ := [694131822, 1272339630]
private theorem sum62 : totals nodes62 = 496 := by decide +kernel

private def nodes63 : List ℕ := [1986595650, 2564803458]
private theorem sum63 : totals nodes63 = 502 := by decide +kernel

private def nodes64 : List ℕ := [3278838546, 3857046354]
private theorem sum64 : totals nodes64 = 564 := by decide +kernel

private def nodes65 : List ℕ := [1474412238, 2698846146, 3921291666]
private theorem sum65 : totals nodes65 = 533 := by decide +kernel

private def nodes66 : List ℕ := [4499499474]
private theorem sum66 : totals nodes66 = 442 := by decide +kernel

private def plan : List (List ℕ × ℕ) :=
   [(nodes0, 628),
    (nodes1, 477),
    (nodes2, 618),
    (nodes3, 582),
    (nodes4, 570),
    (nodes5, 501),
    (nodes6, 537),
    (nodes7, 649),
    (nodes8, 598),
    (nodes9, 568),
    (nodes10, 525),
    (nodes11, 357),
    (nodes12, 560),
    (nodes13, 305),
    (nodes14, 640),
    (nodes15, 458),
    (nodes16, 650),
    (nodes17, 631),
    (nodes18, 562),
    (nodes19, 636),
    (nodes20, 471),
    (nodes21, 594),
    (nodes22, 634),
    (nodes23, 635),
    (nodes24, 466),
    (nodes25, 517),
    (nodes26, 499),
    (nodes27, 646),
    (nodes28, 435),
    (nodes29, 654),
    (nodes30, 567),
    (nodes31, 606),
    (nodes32, 585),
    (nodes33, 656),
    (nodes34, 585),
    (nodes35, 606),
    (nodes36, 567),
    (nodes37, 654),
    (nodes38, 628),
    (nodes39, 594),
    (nodes40, 358),
    (nodes41, 656),
    (nodes42, 520),
    (nodes43, 646),
    (nodes44, 565),
    (nodes45, 459),
    (nodes46, 471),
    (nodes47, 636),
    (nodes48, 562),
    (nodes49, 631),
    (nodes50, 650),
    (nodes51, 458),
    (nodes52, 640),
    (nodes53, 435),
    (nodes54, 575),
    (nodes55, 531),
    (nodes56, 622),
    (nodes57, 598),
    (nodes58, 569),
    (nodes59, 525),
    (nodes60, 426),
    (nodes61, 657),
    (nodes62, 496),
    (nodes63, 502),
    (nodes64, 564),
    (nodes65, 533),
    (nodes66, 442)]

private theorem cats : frontier front 1 0 18 = plan.flatMap Prod.fst := by decide +kernel
private theorem checked : BlockCounts totals plan :=
  ⟨sum0, sum1, sum2, sum3, sum4, sum5, sum6, sum7,
    sum8, sum9, sum10, sum11, sum12, sum13, sum14, sum15,
    sum16, sum17, sum18, sum19, sum20, sum21, sum22, sum23,
    sum24, sum25, sum26, sum27, sum28, sum29, sum30, sum31,
    sum32, sum33, sum34, sum35, sum36, sum37, sum38, sum39,
    sum40, sum41, sum42, sum43, sum44, sum45, sum46, sum47,
    sum48, sum49, sum50, sum51, sum52, sum53, sum54, sum55,
    sum56, sum57, sum58, sum59, sum60, sum61, sum62, sum63,
    sum64, sum65, sum66, True.intro⟩

theorem exact_stamp_13 : count 1 13 = 485914 := by
  apply count_from_table 1 13 (by decide) (by decide) (front ++ back) 37378 485914
  · exact (List.take_append_drop 7 tab).symm
  · exact assembleMasked front back 8 11019960576 plan 37378 rfl rfl cats checked (by decide +kernel)
  · rfl

end LeapsInBounds.Proofs.BoundaryBand.Stamp13
