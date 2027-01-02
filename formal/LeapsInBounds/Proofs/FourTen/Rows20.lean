module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set60 : List Job :=
  [⟨[0,1,22,107],0,[],[]⟩,
   ⟨[0,1,84,85],0,[],[]⟩,
   ⟨[0,1,84,86],0,[],[]⟩,
   ⟨[0,1,84,88],983042216505,[84,88,0,1],[]⟩,
   ⟨[0,1,84,89],0,[],[]⟩]
theorem done60 : set60.all runJob = true := by decide +kernel

def set61 : List Job :=
  [⟨[0,1,84,90],0,[],[]⟩,
   ⟨[0,1,84,104],0,[],[]⟩]
theorem done61 : set61.all runJob = true := by decide +kernel

def set62 : List Job :=
  [⟨[0,1,84,105],0,[],[]⟩,
   ⟨[0,1,84,106],0,[],[]⟩,
   ⟨[0,1,84,168],0,[],[]⟩]
theorem done62 : set62.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
