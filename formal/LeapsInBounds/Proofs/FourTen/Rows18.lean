module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set54 : List Job :=
  [⟨[0,1,22,84],0,[],[]⟩,
   ⟨[0,1,22,85],983092748772,[1,0,22,85],[]⟩,
   ⟨[0,1,22,86],0,[],[]⟩,
   ⟨[0,1,22,87],0,[],[]⟩]
theorem done54 : set54.all runJob = true := by decide +kernel

def set55 : List Job :=
  [⟨[0,1,22,88],0,[],[]⟩,
   ⟨[0,1,22,89],983092748772,[1,0,22,89],[]⟩]
theorem done55 : set55.all runJob = true := by decide +kernel

def set56 : List Job :=
  [⟨[0,1,22,90],0,[],[]⟩]
theorem done56 : set56.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
