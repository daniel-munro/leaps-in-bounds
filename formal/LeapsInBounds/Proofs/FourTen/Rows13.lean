module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set39 : List Job :=
  [⟨[0,1,20,84],0,[],[]⟩,
   ⟨[0,1,20,85],0,[],[]⟩,
   ⟨[0,1,20,86],0,[],[]⟩]
theorem done39 : set39.all runJob = true := by decide +kernel

def set40 : List Job :=
  [⟨[0,1,20,88],0,[],[]⟩]
theorem done40 : set40.all runJob = true := by decide +kernel

def set41 : List Job :=
  [⟨[0,1,20,89],0,[],[]⟩]
theorem done41 : set41.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
