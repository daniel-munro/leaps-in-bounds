module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set21 : List Job :=
  [⟨[0,1,6,20],0,[],[]⟩,
   ⟨[0,1,6,21],983092748772,[1,0,6,21],[]⟩]
theorem done21 : set21.all runJob = true := by decide +kernel

def set22 : List Job :=
  [⟨[0,1,6,22],0,[],[]⟩]
theorem done22 : set22.all runJob = true := by decide +kernel

def set23 : List Job :=
  [⟨[0,1,6,23],0,[],[]⟩]
theorem done23 : set23.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
