module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set84 : List Job :=
  [⟨[0,5,18,70],0,[],[]⟩,
   ⟨[0,5,18,71],0,[],[]⟩]
theorem done84 : set84.all runJob = true := by decide +kernel

def set85 : List Job :=
  [⟨[0,5,18,72],0,[],[]⟩]
theorem done85 : set85.all runJob = true := by decide +kernel

def set86 : List Job :=
  [⟨[0,5,18,73],0,[],[]⟩]
theorem done86 : set86.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
