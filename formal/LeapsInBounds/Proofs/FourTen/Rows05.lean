module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set15 : List Job :=
  [⟨[0,1,4,21],0,[],[]⟩,
   ⟨[0,1,4,22],0,[],[]⟩,
   ⟨[0,1,4,24],983092749537,[0,4,1,24],[]⟩,
   ⟨[0,1,4,25],983092749537,[0,4,1,25],[]⟩]
theorem done15 : set15.all runJob = true := by decide +kernel

def set16 : List Job :=
  [⟨[0,1,4,26],0,[],[]⟩,
   ⟨[0,1,4,80],0,[],[]⟩]
theorem done16 : set16.all runJob = true := by decide +kernel

def set17 : List Job :=
  [⟨[0,1,4,81],0,[],[]⟩,
   ⟨[0,1,4,82],0,[],[]⟩,
   ⟨[0,1,4,84],983092749537,[0,4,1,84],[]⟩,
   ⟨[0,1,4,85],0,[],[]⟩,
   ⟨[0,1,4,86],0,[],[]⟩,
   ⟨[0,1,4,88],983092749537,[0,4,1,88],[]⟩,
   ⟨[0,1,4,89],983092749537,[0,4,1,89],[]⟩]
theorem done17 : set17.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
