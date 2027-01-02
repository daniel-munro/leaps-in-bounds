module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set99 : List Job :=
  [⟨[0,5,26,43],0,[],[]⟩]
theorem done99 : set99.all runJob = true := by decide +kernel

def set100 : List Job :=
  [⟨[0,5,26,47],0,[],[]⟩,
   ⟨[0,5,26,65],983092749492,[0,5,65,26],[]⟩,
   ⟨[0,5,26,66],983092749492,[0,5,66,26],[]⟩,
   ⟨[0,5,26,67],983092737204,[0,5,67,26],[]⟩,
   ⟨[0,5,26,70],983092552116,[5,0,70,26],[]⟩,
   ⟨[0,5,26,71],983092539828,[5,0,71,26],[]⟩,
   ⟨[0,5,26,74],0,[],[]⟩]
theorem done100 : set100.all runJob = true := by decide +kernel

def set101 : List Job :=
  [⟨[0,5,26,75],0,[],[]⟩]
theorem done101 : set101.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
