module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set3 : List Job :=
  [⟨[0,0,5,18],0,[],[]⟩,
   ⟨[0,0,5,21],0,[],[]⟩]
theorem done3 : set3.all runJob = true := by decide +kernel

def set4 : List Job :=
  [⟨[0,0,5,22],0,[],[]⟩]
theorem done4 : set4.all runJob = true := by decide +kernel

def set5 : List Job :=
  [⟨[0,0,5,26],0,[],[]⟩,
   ⟨[0,0,5,80],0,[],[]⟩,
   ⟨[0,0,5,81],0,[],[]⟩,
   ⟨[0,0,5,82],0,[],[]⟩]
theorem done5 : set5.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
