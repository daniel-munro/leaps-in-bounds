module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u64 : List ℕ := [29231317131860681762304]
theorem v64 : block u64 = 2489 := by decide +kernel
def u65 : List ℕ := [38676014068802953225728,48118441191533029959168,57415600204682643973632]
theorem v65 : block u65 = 2925 := by decide +kernel
def u66 : List ℕ := [76305066127365131281920]
theorem v66 : block u66 = 1165 := by decide +kernel
def u67 : List ℕ := [95194532058706273175040]
theorem v67 : block u67 = 1934 := by decide +kernel
def u68 : List ℕ := [114083997990182706546048,19500876350843895473664]
theorem v68 : block u68 = 2268 := by decide +kernel
def u69 : List ℕ := [28945608753633232479744]
theorem v69 : block u69 = 3784 := by decide +kernel
def u70 : List ℕ := [38242767766782846494208,57132233689465333802496,76021699620806475695616]
theorem v70 : block u70 = 1232 := by decide +kernel
def u71 : List ℕ := [85464126743536552429056,94908823680478823892480]
theorem v71 : block u71 = 1924 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
