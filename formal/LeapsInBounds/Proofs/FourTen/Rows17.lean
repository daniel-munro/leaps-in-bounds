module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set51 : List Job :=
  [⟨[0,1,22,71],0,[],[]⟩,
   ⟨[0,1,22,72],983091963060,[0,1,72,22],[]⟩,
   ⟨[0,1,22,73],983091962292,[1,0,73,22],[]⟩]
theorem done51 : set51.all runJob = true := by decide +kernel

def set52 : List Job :=
  [⟨[0,1,22,74],0,[],[]⟩]
theorem done52 : set52.all runJob = true := by decide +kernel

def set53 : List Job :=
  [⟨[0,1,22,75],0,[],[]⟩]
theorem done53 : set53.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
