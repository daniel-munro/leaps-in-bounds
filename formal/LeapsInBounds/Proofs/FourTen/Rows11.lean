module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set33 : List Job :=
  [⟨[0,1,20,42],0,[],[]⟩,
   ⟨[0,1,20,64],983092749468,[0,1,64,20],[]⟩,
   ⟨[0,1,20,65],983092748700,[1,0,65,20],[]⟩,
   ⟨[0,1,20,66],983092749468,[0,1,66,20],[]⟩]
theorem done33 : set33.all runJob = true := by decide +kernel

def set34 : List Job :=
  [⟨[0,1,20,68],0,[],[]⟩,
   ⟨[0,1,20,69],0,[],[]⟩]
theorem done34 : set34.all runJob = true := by decide +kernel

def set35 : List Job :=
  [⟨[0,1,20,70],0,[],[]⟩]
theorem done35 : set35.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
