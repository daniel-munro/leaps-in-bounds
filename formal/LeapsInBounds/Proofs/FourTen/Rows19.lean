module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set57 : List Job :=
  [⟨[0,1,22,91],0,[],[]⟩]
theorem done57 : set57.all runJob = true := by decide +kernel

def set58 : List Job :=
  [⟨[0,1,22,104],0,[],[]⟩,
   ⟨[0,1,22,105],983092748772,[1,0,22,105],[]⟩]
theorem done58 : set58.all runJob = true := by decide +kernel

def set59 : List Job :=
  [⟨[0,1,22,106],0,[],[]⟩]
theorem done59 : set59.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
