module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set108 : List Job :=
  [⟨[0,5,26,97],0,[],[]⟩]
theorem done108 : set108.all runJob = true := by decide +kernel

def set109 : List Job :=
  [⟨[0,5,26,98],0,[],[]⟩]
theorem done109 : set109.all runJob = true := by decide +kernel

def set110 : List Job :=
  [⟨[0,5,26,99],0,[],[]⟩,
   ⟨[0,5,26,101],983092552164,[5,0,26,101],[]⟩,
   ⟨[0,5,26,102],983092552164,[5,0,26,102],[]⟩,
   ⟨[0,5,26,103],983092552164,[5,0,26,103],[]⟩]
theorem done110 : set110.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
