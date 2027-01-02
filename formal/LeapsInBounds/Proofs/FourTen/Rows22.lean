module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set66 : List Job :=
  [⟨[0,5,10,17],0,[],[]⟩,
   ⟨[0,5,10,18],983091960036,[0,10,5,18],[]⟩]
theorem done66 : set66.all runJob = true := by decide +kernel

def set67 : List Job :=
  [⟨[0,5,10,19],0,[],[]⟩,
   ⟨[0,5,10,22],983091565284,[5,10,0,22],[]⟩,
   ⟨[0,5,10,23],983092552164,[5,0,10,23],[]⟩,
   ⟨[0,5,10,27],983090973156,[10,0,5,27],[]⟩,
   ⟨[0,5,10,31],0,[],[]⟩]
theorem done67 : set67.all runJob = true := by decide +kernel

def set68 : List Job :=
  [⟨[0,5,10,80],0,[],[]⟩,
   ⟨[0,5,10,81],0,[],[]⟩,
   ⟨[0,5,10,82],983091960036,[0,10,5,82],[]⟩,
   ⟨[0,5,10,83],0,[],[]⟩,
   ⟨[0,5,10,85],983092552164,[5,0,10,85],[]⟩,
   ⟨[0,5,10,86],983091565284,[5,10,0,86],[]⟩,
   ⟨[0,5,10,87],983092552164,[5,0,10,87],[]⟩,
   ⟨[0,5,10,90],983090973156,[10,0,5,90],[]⟩,
   ⟨[0,5,10,91],983090973156,[10,0,5,91],[]⟩,
   ⟨[0,5,10,95],0,[],[]⟩]
theorem done68 : set68.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
