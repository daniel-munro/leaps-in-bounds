module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set48 : List Job :=
  [⟨[0,1,22,42],0,[],[]⟩]
theorem done48 : set48.all runJob = true := by decide +kernel

def set49 : List Job :=
  [⟨[0,1,22,43],0,[],[]⟩,
   ⟨[0,1,22,64],983092749468,[0,1,64,22],[]⟩,
   ⟨[0,1,22,65],983092748700,[1,0,65,22],[]⟩,
   ⟨[0,1,22,66],983092749468,[0,1,66,22],[]⟩,
   ⟨[0,1,22,67],983092737180,[0,1,67,22],[]⟩,
   ⟨[0,1,22,68],983092749492,[0,1,68,22],[]⟩,
   ⟨[0,1,22,69],983092748724,[1,0,69,22],[]⟩]
theorem done49 : set49.all runJob = true := by decide +kernel

def set50 : List Job :=
  [⟨[0,1,22,70],0,[],[]⟩]
theorem done50 : set50.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
