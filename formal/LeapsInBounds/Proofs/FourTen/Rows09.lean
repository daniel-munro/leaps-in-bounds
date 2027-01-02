module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set27 : List Job :=
  [⟨[0,1,6,80],0,[],[]⟩,
   ⟨[0,1,6,81],983092748772,[1,0,6,81],[]⟩,
   ⟨[0,1,6,82],0,[],[]⟩,
   ⟨[0,1,6,83],0,[],[]⟩,
   ⟨[0,1,6,84],0,[],[]⟩,
   ⟨[0,1,6,85],983092748772,[1,0,6,85],[]⟩]
theorem done27 : set27.all runJob = true := by decide +kernel

def set28 : List Job :=
  [⟨[0,1,6,86],0,[],[]⟩,
   ⟨[0,1,6,87],0,[],[]⟩,
   ⟨[0,1,6,88],0,[],[]⟩,
   ⟨[0,1,6,89],983092748772,[1,0,6,89],[]⟩]
theorem done28 : set28.all runJob = true := by decide +kernel

def set29 : List Job :=
  [⟨[0,1,6,90],0,[],[]⟩,
   ⟨[0,1,6,91],0,[],[]⟩,
   ⟨[0,1,20,21],0,[],[]⟩]
theorem done29 : set29.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
