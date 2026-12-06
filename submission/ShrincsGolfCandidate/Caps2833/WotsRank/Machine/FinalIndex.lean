import Std

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalIndex
abbrev Word := BitVec 64
def allOnes : Word := 18446744073709551615#64
theorem cancelOne : 1#64+allOnes = 0#64 := by decide +kernel
theorem index (buf : Word) (j : Nat) :
    (buf+BitVec.ofNat 64 (j+1))+allOnes=buf+BitVec.ofNat 64 j := by
  have split : BitVec.ofNat 64 (j+1)=BitVec.ofNat 64 j+1#64 := BitVec.ofNat_add ..
  have cancel : (BitVec.ofNat 64 j+1#64)+allOnes=BitVec.ofNat 64 j :=
    (BitVec.add_assoc ..).trans ((congrArg (fun x : Word=>BitVec.ofNat 64 j+x) cancelOne).trans (BitVec.add_zero _))
  exact (BitVec.add_assoc ..).trans (congrArg (fun x : Word=>buf+x)
    ((congrArg (fun x : Word=>x+allOnes) split).trans cancel))
#print axioms index
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalIndex
