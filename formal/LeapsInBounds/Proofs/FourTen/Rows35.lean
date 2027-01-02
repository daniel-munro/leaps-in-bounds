module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set105 : List Job :=
  [⟨[0,5,26,83],0,[],[]⟩,
   ⟨[0,5,26,85],983092552164,[5,0,26,85],[]⟩,
   ⟨[0,5,26,86],983092552164,[5,0,26,86],[]⟩,
   ⟨[0,5,26,87],983092552164,[5,0,26,87],[]⟩]
theorem done105 : set105.all runJob = true := by decide +kernel

def set106 : List Job :=
  [⟨[0,5,26,91],0,[],[]⟩,
   ⟨[0,5,26,95],0,[],[]⟩]
theorem done106 : set106.all runJob = true := by decide +kernel

def set107 : List Job :=
  [⟨[0,5,26,96],0,[],[]⟩]
theorem done107 : set107.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
