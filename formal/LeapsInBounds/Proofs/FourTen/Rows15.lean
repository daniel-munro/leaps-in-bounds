module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set45 : List Job :=
  [⟨[0,1,22,23],0,[],[]⟩,
   ⟨[0,1,22,24],983091963108,[0,1,24,22],[]⟩,
   ⟨[0,1,22,25],983091962340,[1,0,25,22],[]⟩]
theorem done45 : set45.all runJob = true := by decide +kernel

def set46 : List Job :=
  [⟨[0,1,22,26],0,[],[]⟩]
theorem done46 : set46.all runJob = true := by decide +kernel

def set47 : List Job :=
  [⟨[0,1,22,27],0,[],[]⟩,
   ⟨[0,1,22,40],982890636516,[0,1,40,22],[]⟩,
   ⟨[0,1,22,41],982890635748,[1,0,41,22],[]⟩]
theorem done47 : set47.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
