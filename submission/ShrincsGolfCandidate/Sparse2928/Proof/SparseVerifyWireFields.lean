import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireHigh
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWirePayload VerifyWireHigh
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option exponentiation.threshold 30000

def PublicWords (s : MachineState) (w : Wire.Signature) : Prop :=
  ∀ k : Fin 366,s.getMem (BitVec.ofNat 64 (80+8*k.val))=w.extractLsb' (64*k.val) 64

theorem public_start (m : Message) (pk : PublicKey) (w : Wire.Signature) : PublicWords (PublicPadding.start m pk w) w := by
  intro k
  rw [show 64*k.val=8*(8*k.val) by omega]
  exact written_value 2928 w 80 (8*k.val) _ (by decide) (by omega) (by omega)

theorem low_source (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (i : Fin 180) :
    s.getMem (addr i)=((Wire.rawView w).nodes i).1 := by
  rw [Wire.raw_low]
  let j : Fin 366 := ⟨2+2*i.val,by omega⟩
  have ha : addr i=BitVec.ofNat 64 (80+8*j.val) := congrArg (BitVec.ofNat 64) (by dsimp [j];omega)
  rw [ha,mem j]; congr 1;dsimp [j];omega

theorem high_source (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (i : Fin 180) :
    s.getMem (addr i+8)=((Wire.rawView w).nodes i).2.1 := by
  rw [Wire.raw_high]
  let j : Fin 366:=⟨3+2*i.val,by omega⟩
  have ha : addr i+8=BitVec.ofNat 64 (80+8*j.val) := by
    dsimp [j];clear j mem w s;revert i;decide +kernel
  rw [ha,mem j];congr 1;dsimp [j];omega

def single (x : BitVec 8) (j : Fin 8) : Word :=
  BinOp.eval .and (BinOp.eval (.w .srl) (x.zeroExtend 64) (BitVec.ofNat 64 j.val)) 1

theorem single_bit (x : BitVec 8) (j : Fin 8) : single x j=(x.extractLsb' j.val 1).setWidth 64 := by
  have all : ∀ a : Fin 256,∀ k : Fin 8,single ⟨a⟩ k=((⟨a⟩ : BitVec 8).extractLsb' k.val 1).setWidth 64 := by decide +kernel
  exact all x.toFin j

theorem top_source (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (i : Fin 180) :
    (expr i).eval s=(((Wire.rawView w).nodes i).2.2).setWidth 64 := by
  cases wide : Wire.lane i with
  | none => rw [Wire.raw_narrow w i wide];simp only [expr,wide,E.eval];rfl
  | some j =>
    rw [Wire.raw_top w i j wide]
    let k:=23168+j.val
    let off : Fin 8:=⟨k%8,by omega⟩
    let n : Fin 366:=⟨k/64,by dsimp [k];omega⟩
    have addrEq : BitVec.ofNat 64 (80+k/64*8)=BitVec.ofNat 64 (80+8*n.val) := by dsimp [n];congr 1;omega
    simp only [expr,wide,E.eval]
    change single (extractByte (s.getMem (BitVec.ofNat 64 (80+k/64*8))) (k/8%8)) off=_
    rw [addrEq,mem n,single_bit]
    change (((w.extractLsb' (64*(k/64)) 64).extractLsb' ((k/8%8)*8) 8).extractLsb' (k%8) 1).setWidth 64=(w.extractLsb' k 1).setWidth 64
    simp (disch:=omega) only [Wire.composeSlice]
    congr 2 <;> omega

end ShrincsGolfCandidate.Sparse2928.VerifyWireFields
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireFields.top_source
