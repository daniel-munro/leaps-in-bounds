module
public import LeapsInBounds.Proofs.HadamardSupportTest
public import LeapsInBounds.Proofs.HadamardGapSpectral

/-! Upper bounds from the minimum support and the incidence of Gram errors.
Each finite test and each spectral rounding step is evaluated by the kernel. -/
namespace LeapsInBounds.Proofs.HadamardSupportBounds
open LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.HadamardGap (from_excess nonsquare)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

public theorem upper_65 : UpperBound 65 70781421103381872508174253898232331572595817645691367325696 := by
  apply from_excess (p := 1028441689009302895590615) (q := 1000000000000000000000000) (H := 240) (by decide)
  · exact HadamardIncidence.lower (n := 65) (M := 28) (by decide)
      (nonsquare 65 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_69 : UpperBound 69 2348004960439158511154978469250900128932007407674097147110752256 := by
  apply from_excess (p := 1026918183117189376614087) (q := 1000000000000000000000000) (H := 256) (by decide)
  · exact HadamardIncidence.lower (n := 69) (M := 30) (by decide)
      (nonsquare 69 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_73 : UpperBound 73 87466651776945450820797990285289809454177066954565917429377729036288 := by
  apply from_excess (p := 1025548819178055416464447) (q := 1000000000000000000000000) (H := 272) (by decide)
  · exact HadamardIncidence.lower (n := 73) (M := 32) (by decide)
      (nonsquare 73 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_77 : UpperBound 77 3634471117979788877615197158943090092808323751420482605004201752604442624 := by
  apply from_excess (p := 1025645188136741539528019) (q := 1000000000000000000000000) (H := 304) (by decide)
  · exact HadamardIncidence.lower (n := 77) (M := 36) (by decide)
      (nonsquare 77 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_81 : UpperBound 81 167673390770150542788636954658234052304486959473235176170236686430666666016768 := by
  apply from_excess (p := 1023187949619674508531040) (q := 1000000000000000000000000) (H := 304) (by decide)
  · exact HadamardIncidence.lower (n := 81) (M := 36) (by decide)
      (nonsquare 81 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_89 : UpperBound 89 477291570111034709858486190145650928639631614055014182748098806596883990954931887538176 := by
  apply from_excess (p := 1022224936217425240483627) (q := 1000000000000000000000000) (H := 352) (by decide)
  · exact HadamardIncidence.lower (n := 89) (M := 42) (by decide)
      (nonsquare 89 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_93 : UpperBound 93 29207238079568066460955709339181686678856507326300211218973875340941150097123701472463159296 := by
  apply from_excess (p := 1021278978873144163674527) (q := 1000000000000000000000000) (H := 368) (by decide)
  · exact HadamardIncidence.lower (n := 93) (M := 44) (by decide)
      (nonsquare 93 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_97 : UpperBound 97 1947864556942752647793440613006761657485472551884795230524650852355066607991014339964944015949824 := by
  apply from_excess (p := 1020410267197494370482994) (q := 1000000000000000000000000) (H := 384) (by decide)
  · exact HadamardIncidence.lower (n := 97) (M := 46) (by decide)
      (nonsquare 97 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_101 : UpperBound 101 141074218790770040275686615847211141812700905822400327179763798232918789455801628822883553963585568768 := by
  apply from_excess (p := 1019609709838053476331727) (q := 1000000000000000000000000) (H := 400) (by decide)
  · exact HadamardIncidence.lower (n := 101) (M := 48) (by decide)
      (nonsquare 101 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_105 : UpperBound 105 11059573004818406307065710938732393113014819452990770467786205017138595259950768000441693385837871047376896 := by
  apply from_excess (p := 1018869588365085168831640) (q := 1000000000000000000000000) (H := 416) (by decide)
  · exact HadamardIncidence.lower (n := 105) (M := 50) (by decide)
      (nonsquare 105 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_109 : UpperBound 109 935664531260228768922596391051042794667138150135167643742636154366934196759115059899125006759779601995530240000 := by
  apply from_excess (p := 1018183307517080648367598) (q := 1000000000000000000000000) (H := 432) (by decide)
  · exact HadamardIncidence.lower (n := 109) (M := 52) (by decide)
      (nonsquare 109 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_117 : UpperBound 117 8325016780539721119321352687498577673633971140066952693784337604968021775643357309105104073147413426956721703576448008192 := by
  apply from_excess (p := 1016950359746253390366959) (q := 1000000000000000000000000) (H := 464) (by decide)
  · exact HadamardIncidence.lower (n := 117) (M := 56) (by decide)
      (nonsquare 117 15 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

end LeapsInBounds.Proofs.HadamardSupportBounds
