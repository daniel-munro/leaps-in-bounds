module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set24 : List Job :=
  [⟨[0,1,6,24],0,[],[]⟩,
   ⟨[0,1,6,25],983092748772,[1,0,6,25],[]⟩]
theorem done24 : set24.all runJob = true := by decide +kernel

def set25 : List Job :=
  [⟨[0,1,6,26],0,[],[]⟩]
theorem done25 : set25.all runJob = true := by decide +kernel

def set26 : List Job :=
  [⟨[0,1,6,27],0,[],[]⟩]
theorem done26 : set26.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
