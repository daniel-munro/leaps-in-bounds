module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set36 : List Job :=
  [⟨[0,1,20,72],0,[],[]⟩]
theorem done36 : set36.all runJob = true := by decide +kernel

def set37 : List Job :=
  [⟨[0,1,20,73],0,[],[]⟩]
theorem done37 : set37.all runJob = true := by decide +kernel

def set38 : List Job :=
  [⟨[0,1,20,74],0,[],[]⟩]
theorem done38 : set38.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
