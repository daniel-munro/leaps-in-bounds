module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set6 : List Job :=
  [⟨[0,0,5,85],0,[],[]⟩,
   ⟨[0,0,5,86],0,[],[]⟩,
   ⟨[0,0,5,90],0,[],[]⟩,
   ⟨[0,0,21,21],0,[],[]⟩,
   ⟨[0,0,21,22],0,[],[]⟩]
theorem done6 : set6.all runJob = true := by decide +kernel

def set7 : List Job :=
  [⟨[0,0,21,26],0,[],[]⟩,
   ⟨[0,0,21,42],0,[],[]⟩,
   ⟨[0,0,21,64],983092749459,[0,0,64,21],[]⟩,
   ⟨[0,0,21,65],983092749468,[0,0,65,21],[]⟩,
   ⟨[0,0,21,66],983092746396,[0,0,66,21],[]⟩,
   ⟨[0,0,21,69],0,[],[]⟩]
theorem done7 : set7.all runJob = true := by decide +kernel

def set8 : List Job :=
  [⟨[0,0,21,70],0,[],[]⟩]
theorem done8 : set8.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
