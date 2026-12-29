module
public import LeapsInBounds.Proofs.HadamardContrastTest
public import LeapsInBounds.Proofs.HadamardGapSpectral

/-! Twelve upper bounds using two independent error directions, parity
of the regular-column constant and a support-restricted second moment. -/
namespace LeapsInBounds.Proofs.HadamardContrastBounds
open LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.HadamardGap (from_excess nonsquare)
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

public theorem upper_65 : UpperBound 65 70612838456720217802128568293679744933807010965517353615360 := by
  apply from_excess (p := 10377490433255416511961773547304265363427206230936547195707153467661539569595023781043776795619738483) (q := 10^100) (H := 320) (by decide)
  · exact HadamardContrast.lower (n := 65) (M := 38) (by decide)
      (nonsquare 65 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_69 : UpperBound 69 2343043661040293666877621158455280656480508161430110676193378304 := by
  apply from_excess (p := 10351865789300646387566183600751396500537776041378835521921520743560483721408946393917667096913054177) (q := 10^100) (H := 336) (by decide)
  · exact HadamardContrast.lower (n := 69) (M := 40) (by decide)
      (nonsquare 69 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_73 : UpperBound 73 87268670770840538457711982058722475779828583877249562517569376616448 := by
  apply from_excess (p := 10344154004558092458763471625561918342181306040791344309591078872365645835653381567832264200814328142) (q := 10^100) (H := 368) (by decide)
  · exact HadamardContrast.lower (n := 73) (M := 44) (by decide)
      (nonsquare 73 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_77 : UpperBound 77 3628311429807102872100529734195877001123053809520374916763223884914753536 := by
  apply from_excess (p := 10322880372911338780635601112647852571715513693758069790730096424461131011324835261326791495339555407) (q := 10^100) (H := 384) (by decide)
  · exact HadamardContrast.lower (n := 77) (M := 46) (by decide)
      (nonsquare 77 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_81 : UpperBound 81 167314041296282855229147334601534714990231407656733360955830297783178438377472 := by
  apply from_excess (p := 10315995011942364887914334679802122508130007492316667281159884370828502232443314667756661953864619894) (q := 10^100) (H := 416) (by decide)
  · exact HadamardContrast.lower (n := 81) (M := 50) (by decide)
      (nonsquare 81 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_89 : UpperBound 89 476444906971659731059850130868086001517264183918019037200238821401267448337229317931008 := by
  apply from_excess (p := 10291958640899491085243798545412483333845173104751675333462992002268514920965048713643563008756100200) (q := 10^100) (H := 464) (by decide)
  · exact HadamardContrast.lower (n := 89) (M := 56) (by decide)
      (nonsquare 89 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_93 : UpperBound 93 29159792310400318133992855197826800012782810944343726991503096590696056357568262056861237248 := by
  apply from_excess (p := 10276677389930954360075282491091935283771825554446566089643351396832081194163231070055218532476330234) (q := 10^100) (H := 480) (by decide)
  · exact HadamardContrast.lower (n := 93) (M := 58) (by decide)
      (nonsquare 93 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_97 : UpperBound 97 1945370872310591615662782448305898398032953871569358732233298866237873581535160691710875343519744 := by
  apply from_excess (p := 10254493608913983420853848217852555401414429510770064844391189283760342451673594225827174467277517067) (q := 10^100) (H := 480) (by decide)
  · exact HadamardContrast.lower (n := 97) (M := 58) (by decide)
      (nonsquare 97 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_101 : UpperBound 101 140935373807222807165801574270624450185514842091202452841003697729312866923852607358303865947981611008 := by
  apply from_excess (p := 10234865668269650156153608519728428255230202409573839545553049792264899066172193084246127234253156326) (q := 10^100) (H := 480) (by decide)
  · exact HadamardContrast.lower (n := 101) (M := 58) (by decide)
      (nonsquare 101 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_105 : UpperBound 105 11045482289541451182379059615533440524884321335126140364173425163197525051800845508411194888175887077867520 := by
  apply from_excess (p := 10238904474364668823098455517665220407072224828652156171521980594978198455333299068836368636411024670) (q := 10^100) (H := 528) (by decide)
  · exact HadamardContrast.lower (n := 105) (M := 64) (by decide)
      (nonsquare 105 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_109 : UpperBound 109 934716181985351603008304919611506162801994332641352036552160697681268276855390137496448395208376195523996024832 := by
  apply from_excess (p := 10221801170249705394484388787985649291832037547101238716352461490585968515639011877420321048957189781) (q := 10^100) (H := 528) (by decide)
  · exact HadamardContrast.lower (n := 109) (M := 64) (by decide)
      (nonsquare 109 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_117 : UpperBound 117 8316476073085072482082650328023127241491362546514732722629666557248887423247713127510664437551706306479059904387453288448 := by
  apply from_excess (p := 10209996661617413417833326804329022225343998747118354681887181482044980987717356168535166204201710826) (q := 10^100) (H := 576) (by decide)
  · exact HadamardContrast.lower (n := 117) (M := 70) (by decide)
      (nonsquare 117 15 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

end LeapsInBounds.Proofs.HadamardContrastBounds
