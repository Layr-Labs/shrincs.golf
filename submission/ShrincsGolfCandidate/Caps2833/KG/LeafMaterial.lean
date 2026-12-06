import ShrincsGolfCandidate.Caps2833.Signer.KGLayerDigitStore
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.KG.Heap
import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.KG.LeafMaterial
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer Signer.KGLayer Verify.ChainModel
open PacketContract
set_option autoImplicit false
set_option maxHeartbeats 420000

abbrev body (tape:List Dig) (j:Nat) :=
  let loc:=KG.Pool.physicalLocation j
  PacketModel.node loc.size (fun i=>tape[loc.first+i]?.getD 0) loc.slot

def PoolAt (s:MachineState) (tape:List Dig) : Prop := ∀ j<6484,∀ k:Fin 3,
  s.getMem (slot 0x220000#64 j k.val)=field (body tape j) k.val

private theorem numeric (r:Bool) (k:Fin 23) (live:k.val<(params r 3).len) : 0<(params r 3).cap k.val ∧ (params r 3).cap k.val<70 :=by
  cases r <;> fin_cases k <;> first | decide | contradiction

private theorem address (lf k:Nat) (leaf:lf<318) (ok:k<(params (leafRoute false 3 lf) 3).len) :
  let c:=leafRoute false 3 lf
  Signer.Pool.base c 3 lf+k=KG.Pool.physicalIndex lf k ∧ KG.Pool.physicalIndex lf k<6484 ∧
  k<(if lf<124 then 21 else 20) :=by
  by_cases d : lf<124
  · have no : ¬124≤lf:=by omega
    simp [Signer.Pool.base,KG.Pool.physicalIndex,leafRoute,d,no,params] at ok ⊢;omega
  · have yes : 124≤lf:=by omega
    simp [Signer.Pool.base,KG.Pool.physicalIndex,leafRoute,d,yes,params] at ok ⊢;omega

private theorem sameSlot (j : Nat) (k:Fin 3) :
    SeedLoad.addr j+BitVec.ofNat 64 (8*k.val)=slot 0x220000#64 j k.val :=by
  change BitVec.ofNat 64 (0x220000+24*j)+BitVec.ofNat 64 (8*k.val)=BitVec.ofNat 64 0x220000+BitVec.ofNat 64 (24*j+8*k.val)
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.add_assoc]

private theorem words (x:Nat) : (field x 0,field x 1,field x 2)=nodeOf x :=by
  unfold field nodeOf
  simp only [if_true,Nat.reduceEqDiff,if_false]
  apply congrArg (fun w:Word => (w,BitVec.ofNat 64 (x/2^64%2^49),BitVec.ofNat 64 (x/2^113)))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,Nat.mod_mod]

theorem material (s:MachineState) (tape:List Dig) (all:PoolAt s tape) (caps:Caps.TopTable s) (lf:Nat) (leaf:lf<318) :
    let r:=leafRoute false 3 lf
    Private.Material s (Signer.Pool.base r 3 lf) (params r 3).len (LeafBegin.capSrc r 3) (params r 3).cap
      (startsFrom tape r 3 0 lf) :=by
  dsimp only
  let r:=leafRoute false 3 lf
  change Private.Material s (Signer.Pool.base r 3 lf) (params r 3).len (LeafBegin.capSrc r 3) (params r 3).cap (startsFrom tape r 3 0 lf)
  have len : (params r 3).len≤23:=by cases r <;> decide
  have cap: LeafBegin.capSrc r 3=TopData.cap r:=by cases r <;> rfl
  have valid (k:Nat) (hk:k<(params r 3).len) := address lf k leaf hk
  refine ⟨?_,fun k hk=>numeric r ⟨k,by omega⟩ hk,?_,?_,?_,?_⟩
  · have pos:0<(params r 3).len:=by cases r <;> decide
    have bound:=valid ((params r 3).len-1) (by omega)
    rcases bound with ⟨eq,small,_⟩
    change Signer.Pool.base r 3 lf+((params r 3).len-1)=_ at eq
    omega
  · intro j hj;unfold Private.capAt;rw [cap];exact TopData.value _ caps r ⟨j,by omega⟩ hj
  · intro j hj;unfold Private.capAt;rw [cap]
    obtain ⟨access,out⟩:=TopData.valid r ⟨j,by omega⟩
    exact ⟨access,Or.inr (le_trans (by decide) out)⟩
  · intro j hj
    unfold startsFrom
    exact lt_of_lt_of_eq (PacketModel.node_lt _ _ _) (by decide : PacketModel.lowRadix*PacketModel.radix=ChainSize)
  · intro j hj
    dsimp only
    obtain ⟨p,small,active⟩:=valid j hj
    have location:=KG.Pool.full_pool tape r lf j leaf active 0
    change body tape (KG.Pool.physicalIndex lf j)=_ at location
    have fieldAt (k:Fin 3) : s.getMem (SeedLoad.addr (KG.Pool.physicalIndex lf j)+BitVec.ofNat 64 (8*k.val))=field (body tape (KG.Pool.physicalIndex lf j)) k.val:=by
      rw [sameSlot];exact all _ small k
    rw [p,←location]
    exact (congrArg₂ Prod.mk (by simpa using fieldAt 0) (congrArg₂ Prod.mk (fieldAt 1) (fieldAt 2))).trans (words _)
#print axioms material
end ShrincsGolfCandidate.Caps2833.KG.LeafMaterial
