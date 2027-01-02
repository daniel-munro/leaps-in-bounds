module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set9 : List Job :=
  [⟨[0,0,21,74],0,[],[]⟩,
   ⟨[0,0,21,85],0,[],[]⟩,
   ⟨[0,0,21,86],0,[],[]⟩]
theorem done9 : set9.all runJob = true := by decide +kernel

def set10 : List Job :=
  [⟨[0,0,21,90],0,[],[]⟩,
   ⟨[0,0,21,106],0,[],[]⟩,
   ⟨[0,0,85,85],0,[],[]⟩,
   ⟨[0,0,85,86],0,[],[]⟩,
   ⟨[0,0,85,90],0,[],[]⟩]
theorem done10 : set10.all runJob = true := by decide +kernel

def set11 : List Job :=
  [⟨[0,0,85,106],0,[],[]⟩,
   ⟨[0,0,85,170],0,[],[]⟩,
   ⟨[0,1,2,3],0,[],[]⟩,
   ⟨[0,1,2,4],0,[],[]⟩,
   ⟨[0,1,2,5],983092748772,[1,0,2,5],[]⟩,
   ⟨[0,1,2,6],983092742628,[2,0,1,6],[]⟩,
   ⟨[0,1,2,7],0,[],[]⟩]
theorem done11 : set11.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
