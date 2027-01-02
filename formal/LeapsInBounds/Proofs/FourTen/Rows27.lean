module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set81 : List Job :=
  [⟨[0,5,18,41],0,[],[]⟩,
   ⟨[0,5,18,42],983092746456,[0,18,5,42],[]⟩]
theorem done81 : set81.all runJob = true := by decide +kernel

def set82 : List Job :=
  [⟨[0,5,18,43],0,[],[]⟩,
   ⟨[0,5,18,65],983092749492,[0,5,65,18],[]⟩,
   ⟨[0,5,18,66],983092746360,[0,18,66,5],[]⟩]
theorem done82 : set82.all runJob = true := by decide +kernel

def set83 : List Job :=
  [⟨[0,5,18,67],0,[],[]⟩,
   ⟨[0,5,18,68],983092552116,[5,0,68,18],[]⟩]
theorem done83 : set83.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
