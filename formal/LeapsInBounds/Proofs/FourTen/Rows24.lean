module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set72 : List Job :=
  [⟨[0,5,17,65],0,[],[]⟩,
   ⟨[0,5,17,66],0,[],[]⟩]
theorem done72 : set72.all runJob = true := by decide +kernel

def set73 : List Job :=
  [⟨[0,5,17,68],0,[],[]⟩,
   ⟨[0,5,17,70],0,[],[]⟩,
   ⟨[0,5,17,72],983092552161,[5,0,17,72],[]⟩,
   ⟨[0,5,17,73],983092552161,[5,0,17,73],[]⟩]
theorem done73 : set73.all runJob = true := by decide +kernel

def set74 : List Job :=
  [⟨[0,5,17,74],0,[],[]⟩,
   ⟨[0,5,17,80],983092749528,[0,17,5,80],[]⟩,
   ⟨[0,5,17,82],983092749528,[0,17,5,82],[]⟩]
theorem done74 : set74.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
