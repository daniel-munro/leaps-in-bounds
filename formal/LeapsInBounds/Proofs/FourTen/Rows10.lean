module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set30 : List Job :=
  [⟨[0,1,20,22],0,[],[]⟩,
   ⟨[0,1,20,24],983092548297,[20,24,0,1],[]⟩,
   ⟨[0,1,20,25],0,[],[]⟩]
theorem done30 : set30.all runJob = true := by decide +kernel

def set31 : List Job :=
  [⟨[0,1,20,26],0,[],[]⟩]
theorem done31 : set31.all runJob = true := by decide +kernel

def set32 : List Job :=
  [⟨[0,1,20,40],0,[],[]⟩,
   ⟨[0,1,20,41],0,[],[]⟩]
theorem done32 : set32.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
