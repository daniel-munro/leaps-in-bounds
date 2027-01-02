module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set0 : List Job :=
  [⟨[0,0,0,0],0,[],[]⟩,
   ⟨[0,0,0,1],0,[],[]⟩,
   ⟨[0,0,0,5],0,[],[]⟩,
   ⟨[0,0,0,21],0,[],[]⟩,
   ⟨[0,0,0,85],0,[],[]⟩,
   ⟨[0,0,1,1],0,[],[]⟩,
   ⟨[0,0,1,2],0,[],[]⟩,
   ⟨[0,0,1,4],0,[],[]⟩,
   ⟨[0,0,1,5],0,[],[]⟩,
   ⟨[0,0,1,6],0,[],[]⟩]
theorem done0 : set0.all runJob = true := by decide +kernel

def set1 : List Job :=
  [⟨[0,0,1,20],0,[],[]⟩,
   ⟨[0,0,1,21],0,[],[]⟩,
   ⟨[0,0,1,22],0,[],[]⟩,
   ⟨[0,0,1,84],0,[],[]⟩,
   ⟨[0,0,1,85],0,[],[]⟩,
   ⟨[0,0,1,86],0,[],[]⟩,
   ⟨[0,0,5,5],0,[],[]⟩]
theorem done1 : set1.all runJob = true := by decide +kernel

def set2 : List Job :=
  [⟨[0,0,5,6],0,[],[]⟩,
   ⟨[0,0,5,10],0,[],[]⟩,
   ⟨[0,0,5,16],983092749522,[0,0,16,5],[]⟩,
   ⟨[0,0,5,17],0,[],[]⟩]
theorem done2 : set2.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
