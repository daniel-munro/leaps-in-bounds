module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set90 : List Job :=
  [⟨[0,5,18,87],0,[],[]⟩]
theorem done90 : set90.all runJob = true := by decide +kernel

def set91 : List Job :=
  [⟨[0,5,18,88],0,[],[]⟩]
theorem done91 : set91.all runJob = true := by decide +kernel

def set92 : List Job :=
  [⟨[0,5,18,89],0,[],[]⟩]
theorem done92 : set92.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
