module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set12 : List Job :=
  [⟨[0,1,2,20],0,[],[]⟩,
   ⟨[0,1,2,21],983092748772,[1,0,2,21],[]⟩,
   ⟨[0,1,2,22],983092742628,[2,0,1,22],[]⟩,
   ⟨[0,1,2,23],0,[],[]⟩,
   ⟨[0,1,2,84],0,[],[]⟩,
   ⟨[0,1,2,85],983092748772,[1,0,2,85],[]⟩,
   ⟨[0,1,2,86],983092742628,[2,0,1,86],[]⟩,
   ⟨[0,1,2,87],0,[],[]⟩,
   ⟨[0,1,4,5],0,[],[]⟩]
theorem done12 : set12.all runJob = true := by decide +kernel

def set13 : List Job :=
  [⟨[0,1,4,6],0,[],[]⟩,
   ⟨[0,1,4,8],983092749537,[0,4,8,1],[]⟩,
   ⟨[0,1,4,9],983092749537,[0,4,1,9],[]⟩,
   ⟨[0,1,4,10],0,[],[]⟩,
   ⟨[0,1,4,16],0,[],[]⟩]
theorem done13 : set13.all runJob = true := by decide +kernel

def set14 : List Job :=
  [⟨[0,1,4,17],0,[],[]⟩,
   ⟨[0,1,4,18],0,[],[]⟩,
   ⟨[0,1,4,20],983092749537,[0,4,1,20],[]⟩]
theorem done14 : set14.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
