module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set102 : List Job :=
  [⟨[0,5,26,79],0,[],[]⟩,
   ⟨[0,5,26,80],0,[],[]⟩]
theorem done102 : set102.all runJob = true := by decide +kernel

def set103 : List Job :=
  [⟨[0,5,26,81],0,[],[]⟩]
theorem done103 : set103.all runJob = true := by decide +kernel

def set104 : List Job :=
  [⟨[0,5,26,82],0,[],[]⟩]
theorem done104 : set104.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
