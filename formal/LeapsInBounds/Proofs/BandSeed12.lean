module
public import LeapsInBounds.Proofs.BandMasks18

/- The known strip count for 12 stamps, in both directions.
   Group the completions of the 174 rooted eight-stamp prefixes into
   small subtotals to limit the size of each kernel reduction. -/

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.Stamp12
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def tab := (schedule (rules 1 12) 1 11).map (·.map packRule)
private def front := tab.take 7
private def back := tab.drop 7
private def totals (xs : List ℕ) := (xs.map fun x => maskedCount back 8 x 11019960576).sum

private def nodes0 : List ℕ := [686364318, 1264572126, 2487017646, 3711451554, 1328817438, 1907025246, 2621060334, 3199268142]
private theorem sum0 : totals nodes0 = 641 := by decide +kernel

private def nodes1 : List ℕ := [3913524162, 4491731970, 1334171214, 1912379022, 754178814, 1976624334, 2554832142, 3779266050, 1405962486]
private theorem sum1 : totals nodes1 = 622 := by decide +kernel

private def nodes2 : List ℕ := [2630396394, 3208604202, 825970086, 3272849514, 3851057322, 1334567790, 1912775598, 3135221118, 1977020910]
private theorem sum2 : totals nodes2 = 598 := by decide +kernel

private def nodes3 : List ℕ := [2555228718, 690131790, 1268339598, 3715219026, 1982374686, 2560582494, 1402382286, 2624827806]
private theorem sum3 : totals nodes3 = 553 := by decide +kernel

private def nodes4 : List ℕ := [3203035614, 3917291634, 4495499442, 1338556194, 1916764002, 2631020022, 3209227830, 4431673350]
private theorem sum4 : totals nodes4 = 624 := by decide +kernel

private def nodes5 : List ℕ := [3273473142, 3851680950, 694120194, 1272328002, 2496761910, 3278826918, 3857034726, 2698834518, 3921280038]
private theorem sum5 : totals nodes5 = 575 := by decide +kernel

private def nodes6 : List ℕ := [4499487846, 1334595330, 1912803138, 3135248658, 1977048450, 2555256258, 822411918, 3269291346, 3847499154]
private theorem sum6 : totals nodes6 = 650 := by decide +kernel

private def nodes7 : List ℕ := [1982402226, 2560610034, 1402409826, 2624855346, 3203063154, 686573622, 1264781430, 3711660858, 1329026742]
private theorem sum7 : totals nodes7 = 561 := by decide +kernel

private def nodes8 : List ℕ := [1907234550, 3131668458, 3913733466, 4491941274, 758364894, 1982798802, 2561006610, 3783452130, 2625251922]
private theorem sum8 : totals nodes8 = 618 := by decide +kernel

private def nodes9 : List ℕ := [3203459730, 1338362802, 1916570610, 2630605698, 3208813506, 826179390, 2050613298, 3273058818, 3851266626]
private theorem sum9 : totals nodes9 = 657 := by decide +kernel

private def nodes10 : List ℕ := [1334597166, 1912804974, 3135250494, 4359684402, 1977050286, 2555258094, 3269293182, 3847500990, 1982404062]
private theorem sum10 : totals nodes10 = 657 := by decide +kernel

private def nodes11 : List ℕ := [2560611870, 1402411662, 2624857182, 3203064990, 4427498898, 693922518, 1272130326, 2054195334, 3278629242]
private theorem sum11 : totals nodes11 = 618 := by decide +kernel

private def nodes12 : List ℕ := [3856837050, 1474202934, 3921082362, 4499290170, 1982800638, 2561008446, 3783453966, 2625253758, 3203461566, 1338364638]
private theorem sum12 : totals nodes12 = 639 := by decide +kernel

private def nodes13 : List ℕ := [1916572446, 4363451874, 2630607534, 3208815342, 2050615134, 3273060654, 3851268462, 686375946, 1264583754]
private theorem sum13 : totals nodes13 = 623 := by decide +kernel

private def nodes14 : List ℕ := [2487029274, 1328829066, 1907036874, 2689101882, 3913535790, 4491743598, 1334182842, 1912390650, 754190442, 1976635962]
private theorem sum14 : totals nodes14 = 651 := by decide +kernel

private def nodes15 : List ℕ := [2554843770, 3269099790, 3847307598, 690364350, 1268572158, 1982828178, 2561035986, 3783481506, 2625281298]
private theorem sum15 : totals nodes15 = 638 := by decide +kernel

private def nodes16 : List ℕ := [3203489106, 1470644766, 3917524194, 4495732002, 2630635074, 3208842882, 2050642674, 3273088194]
private theorem sum16 : totals nodes16 = 598 := by decide +kernel

private def nodes17 : List ℕ := [3851296002, 1334806470, 1913014278, 4359893706, 1977259590, 2555467398, 3779901306, 1406597742, 2631031650]
private theorem sum17 : totals nodes17 = 598 := by decide +kernel

private def nodes18 : List ℕ := [3209239458, 4431684978, 3273484770, 3851692578, 694131822, 1272339630, 1986595650, 2564803458]
private theorem sum18 : totals nodes18 = 595 := by decide +kernel

private def nodes19 : List ℕ := [3278838546, 3857046354, 1474412238, 2698846146, 3921291666, 4499499474]
private theorem sum19 : totals nodes19 = 482 := by decide +kernel

private def plan : List (List ℕ × ℕ) :=
   [(nodes0, 641),
    (nodes1, 622),
    (nodes2, 598),
    (nodes3, 553),
    (nodes4, 624),
    (nodes5, 575),
    (nodes6, 650),
    (nodes7, 561),
    (nodes8, 618),
    (nodes9, 657),
    (nodes10, 657),
    (nodes11, 618),
    (nodes12, 639),
    (nodes13, 623),
    (nodes14, 651),
    (nodes15, 638),
    (nodes16, 598),
    (nodes17, 598),
    (nodes18, 595),
    (nodes19, 482)]

private theorem cats : frontier front 1 0 18 = plan.flatMap Prod.fst := by decide +kernel
private theorem checked : BlockCounts totals plan :=
  ⟨sum0, sum1, sum2, sum3, sum4, sum5, sum6, sum7,
    sum8, sum9, sum10, sum11, sum12, sum13, sum14, sum15,
    sum16, sum17, sum18, sum19, True.intro⟩

theorem exact_stamp_12 : count 1 12 = 146376 := by
  apply count_from_table 1 12 (by decide) (by decide) (front ++ back) 12198 146376
  · exact (List.take_append_drop 7 tab).symm
  · exact assembleMasked front back 8 11019960576 plan 12198 rfl rfl cats checked (by decide +kernel)
  · rfl

end LeapsInBounds.Proofs.BoundaryBand.Stamp12
