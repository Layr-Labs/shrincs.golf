import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterContract
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardInner
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf V3 PublicSign

def nativeOwner (row:Fin 11):Nat:=SignGuardInner.cost row+if row.val=10 then 8*(11+2) else 16*(6+2)
def nativeRow (row:Fin 11):Nat:=(if row.val=0 then 64 else 256)*nativeOwner row

theorem native_owner (row:Fin 11):nativeOwner row=if row.val=10 then SignCost.ownerRate terminalShape else SignCost.ownerRate middleShape:=by
  revert row;decide +kernel
theorem native_middle (row:Fin 10):nativeRow row.castSucc=SignCost.middleRate row:=by revert row;decide +kernel
theorem native_terminal:nativeRow 10=256*SignCost.ownerRate terminalShape:=by decide +kernel
theorem native_crown (h:Hash)(sk:SecretKey)(t:SampleTape.Fields)(b:Bool):
    SignController.cost b h (PublicSign.forestSign sk t)=((List.finRange 11).reverse.map nativeRow).sum+63:=
  (forest_cost h sk t b).trans (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.native_crown
