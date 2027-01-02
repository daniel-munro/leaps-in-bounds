module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set87 : List Job :=
  [⟨[0,5,18,74],0,[],[]⟩]
theorem done87 : set87.all runJob = true := by decide +kernel

def set88 : List Job :=
  [⟨[0,5,18,75],0,[],[]⟩,
   ⟨[0,5,18,80],983092545912,[18,0,80,5],[]⟩,
   ⟨[0,5,18,81],983092746456,[0,18,5,81],[]⟩,
   ⟨[0,5,18,83],983092746456,[0,18,5,83],[]⟩]
theorem done88 : set88.all runJob = true := by decide +kernel

def set89 : List Job :=
  [⟨[0,5,18,84],0,[],[]⟩,
   ⟨[0,5,18,85],0,[],[]⟩,
   ⟨[0,5,18,86],983092746456,[0,18,5,86],[]⟩]
theorem done89 : set89.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
