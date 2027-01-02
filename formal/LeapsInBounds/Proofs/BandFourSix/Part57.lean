module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u456 : List ℕ := [75715026423089156105089,85159758825878493111169,94604455762820764574593]
theorem v456 : block u456 = 3462 := by decide +kernel
def u457 : List ℕ := [9892433025837724910593]
theorem v457 : block u457 = 6050 := by decide +kernel
def u458 : List ℕ := [19334860148567801644033,28632019161717415658497,66410951015741044859905,85300416947217478230913]
theorem v458 : block u458 = 4376 := by decide +kernel
def u459 : List ℕ := [94745113884159749694337]
theorem v459 : block u459 = 5226 := by decide +kernel
def u460 : List ℕ := [104189846286949086700417]
theorem v460 : block u460 = 2176 := by decide +kernel
def u461 : List ℕ := [9897044694263966254081,66415562684167286203393,85305028615643719574401]
theorem v461 : block u461 = 4854 := by decide +kernel
def u462 : List ℕ := [94749725552585991037825,104194457955375328043905,104049154951558487647105]
theorem v462 : block u462 = 2554 := by decide +kernel
def u463 : List ℕ := [113493887354347824653185,104489570957384771216257,113934303360174108222337,104784718862564123509633]
theorem v463 : block u463 = 4728 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
