import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsHeader
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open VerifyWotsBlocks
set_option maxHeartbeats 800000
set_option maxRecDepth 19000

private def putWord (z x : Word) : Word :=
  let a := replaceByte (replaceByte z 0 (VerifyWotsHeader.byte x 0)) 1 (VerifyWotsHeader.byte x 1)
  let b := replaceByte (replaceByte a 2 (VerifyWotsHeader.byte x 2)) 3 (VerifyWotsHeader.byte x 3)
  let c := replaceByte (replaceByte b 4 (VerifyWotsHeader.byte x 4)) 5 (VerifyWotsHeader.byte x 5)
  replaceByte (replaceByte c 6 (VerifyWotsHeader.byte x 6)) 7 (VerifyWotsHeader.byte x 7)

private theorem stored (z x : Word) : putWord z x=x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [putWord, VerifyWotsHeader.byte, replaceByte,BitVec.truncate,BitVec.zeroExtend]

theorem rawHeader (s : MachineState) :
    (request.res.toState s).getMem 0xffea10 = VerifyWotsHeader.physical
      (s.getMem 0xffea10) (s.getReg .x11) (s.getReg .x13) (s.getReg .x14) (s.getMem 0xffea80) := by rfl

theorem rawAddress (s : MachineState) : (request.res.toState s).getMem 0xffea18=s.getReg .x12 := by
  change putWord (s.getMem 0xffea18) (s.getReg .x12)=_
  exact stored _ _

private theorem low_flat (x : Node129) : (PublicVerify.flatten x).extractLsb' 0 64=x.1 :=
  BitVec.extractLsb'_append_eq_right
private theorem high_flat (x : Node129) : (PublicVerify.flatten x).extractLsb' 64 64=x.2.1 := by
  unfold PublicVerify.flatten
  rw [BitVec.extractLsb'_append_eq_of_le (xhi := x.2.2 ++ x.2.1) (xlo := x.1) (by decide)]
  exact BitVec.extractLsb'_append_eq_right
private theorem top_flat (x : Node129) : (PublicVerify.flatten x).extractLsb' 128 1=x.2.2 := by
  unfold PublicVerify.flatten
  rw [BitVec.extractLsb'_append_eq_of_le (xhi := x.2.2 ++ x.2.1) (xlo := x.1) (by decide)]
  exact BitVec.extractLsb'_append_eq_left

structure Input (s : MachineState) (l : Fin 4) (leaf : BitVec 12) (ctr : BitVec 24) (tree : Word) (n : Node129) : Prop where
  pc : s.pc=0x144c
  stack : s.getReg .x2=caller
  nodePtr : s.getReg .x15=caller
  digitsPtr : s.getReg .x16=digits
  layer : s.getReg .x11=(BitVec.ofNat 4 l.val).setWidth 64
  leafReg : s.getReg .x13=leaf.setWidth 64
  counter : s.getReg .x14=ctr.setWidth 64
  address : s.getReg .x12=tree
  nodeLo : s.getMem 0xffea70=n.1
  nodeHi : s.getMem 0xffea78=n.2.1
  nodeTop : s.getMem 0xffea80=n.2.2.setWidth 64

theorem issued {s : MachineState} {l : Fin 4} {lf : BitVec 12} {c : BitVec 24} {ta : Word} {n : Node129}
    (start : Input s l lf c ta n) :
    hashInput (request.res.toState s) = _root_.Sparse2928.wordQ l lf.toNat c.toNat ta (PublicVerify.flatten n) := by
  let t := request.res.toState s
  have h0 : t.getMem 0xffea10 = _root_.Sparse2928.wHeader l.val lf.toNat c.toNat n.2.2 := by
    rw [rawHeader, start.layer,start.leafReg,start.counter,start.nodeTop,VerifyWotsHeader.packet,VerifyWotsHeader.arithmetic]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show l.val<2^4 by omega)]
  rw [hashInput_words t src 0 rfl rfl (by decide) (by decide)]
  unfold _root_.Sparse2928.wordQ
  change qBlock1 (t.getMem 0xffea10) (t.getMem 0xffea18) (t.getMem 0xffea20) (t.getMem 0xffea28)
    (t.getMem 0xffea30) (t.getMem 0xffea38) (t.getMem 0xffea40) (t.getMem 0xffea48) = _
  rw [low_flat,high_flat,top_flat]
  exact qBlock1_congr h0 ((rawAddress s).trans start.address) start.nodeLo start.nodeHi rfl rfl rfl rfl

theorem query {s : MachineState} {l : Fin 4} {lf : BitVec 12} {c : BitVec 24} {ta : Word} {n : Node129}
    (start : Input s l lf c ta n) (answer : Tape) (i : Nat) :
    let q := _root_.Sparse2928.wordQ l lf.toNat c.toNat ta (PublicVerify.flatten n)
    let u := writeHash (request.res.toState s) (answer i q)
    Trace Images.verifyImage answer i s 55 184 1 1 u ∧ u.pc=0x1528 ∧ u.getReg .x2=sp ∧
    u.getReg .x16=digits ∧ u.getReg .x17=s.getReg .x11 := by
  intro q u
  obtain ⟨run,fetch,service,_,_,_,_,_,_⟩ := dispatch s start.pc start.stack start.nodePtr start.digitsPtr
  have event : Trace Images.verifyImage answer i (request.res.toState s) 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 u :=
    Trace.oneHash fetch service (valid s) (issued start) (show 0<6 by decide)
  exact ⟨Trace.ordinary run event,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Sparse2928.VerifyWotsRequest
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsRequest.query
