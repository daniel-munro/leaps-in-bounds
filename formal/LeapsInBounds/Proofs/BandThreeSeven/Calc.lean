module
public import LeapsInBounds.Proofs.BandThreeSeven.Quick

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
set_option maxHeartbeats 2000000

def tl := tab.drop 11
def calcOne := fun x => quick tl 12 x 4722366482869645213696


end LeapsInBounds.Proofs.BandThreeSeven
