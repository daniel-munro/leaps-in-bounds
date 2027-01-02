module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u16 : List ℕ := [56832259658298621519361,66274686781028698252801,104053618635052327454209,29235930524026951263744]
theorem v16 : block u16 = 3274 := by decide +kernel
def u17 : List ℕ := [38680627460969222727168]
theorem v17 : block u17 = 654 := by decide +kernel
def u18 : List ℕ := [48125359863758559733248]
theorem v18 : block u18 = 4220 := by decide +kernel
def u19 : List ℕ := [57422518876908173747712,66864945999638250481152]
theorem v19 : block u19 = 1075 := by decide +kernel
def u20 : List ℕ := [104643877853661879682560,38676234744203294369281]
theorem v20 : block u20 = 2741 := by decide +kernel
def u21 : List ℕ := [48118661866933371102721,57415820880082985117185,76305286802765472425473]
theorem v21 : block u21 = 3788 := by decide +kernel
def u22 : List ℕ := [85749983739707743888897,95194716142497080894977,38680846412629535712769]
theorem v22 : block u22 = 4972 := by decide +kernel
def u23 : List ℕ := [76309898471191713768961,85754595408133985232385,95199327810923322238465,38830726208228424771073]
theorem v23 : block u23 = 4208 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
