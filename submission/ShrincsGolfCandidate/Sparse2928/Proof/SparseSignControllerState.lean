import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtNative
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtControllerFrame
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsAgreement
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireInterface
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestEnter
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
abbrev W:=BitVec.ofNat 64
def layerPosition (pos:Position) (l:Fin 4):Nat:=pos.val/2^(_root_.Sparse2928.layerShift l)
def inner (pos:Position) (l:Fin 4):Nat:=layerPosition pos l%2^htH l
def address (pos:Position) (l:Fin 4):Word:=W (layerPosition pos l/2^htH l)
def coord (pos:Position) (l:Fin 4):BitVec 12:=BitVec.ofNat 12 (inner pos l)
theorem coord_small (pos:Position) (l:Fin 4):inner pos l<htN l:=by
  rw [(SignHtResult.physical l).2.2.2.1];exact Nat.mod_lt _ (by positivity)
theorem coord_val (pos:Position) (l:Fin 4):(coord pos l).toNat=inner pos l:=by
  rw [coord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt];have :=coord_small pos l;have:htN l≤1024:=(SignHtResult.physical l).2.1;omega

structure Static (s:MachineState) (sk:SecretKey) (r:BitVec 128) (f:Nat):Prop where
  keyPtr:s.getMem 0xffdee8=16
  ctrPtr:s.getMem 0xffdef0=0xfff25c
  nodePtr:s.getMem 0xffdef8=0xffe178
  secretLo:s.getMem 16=(Frames.seed sk).1
  secretHi:s.getMem 24=(Frames.seed sk).2
  nonce(i:Fin 2):s.getMem (W (0xffe168+8*i.val))=r.extractLsb' (64*i.val) 64
  digest:s.getWord32 0xfff258=BitVec.ofNat 32 f
  ra:s.getMem (SignPrep.address 0)=0x2df8
  out:s.getMem (SignPrep.address 1)=80
  finalRa:s.getMem 0xfffde8=0x1010
  data:SignDecodeData.Present s

structure Partial (s:MachineState) (sk:SecretKey) (r:BitVec 128) (f:Nat) (acc:Acc) (length:Nat):Prop where
  fixed:Static s sk r f
  root:SignWotsCall.Source s acc.current
  size:acc.nodes.length=length
  nodes(i:Fin 180):i.val<length→SignHtWalk.Stored s i (outputNode acc.nodes i)
  ctrs(j:Fin 4):s.getWord32 (SignWotsCall.addr j)=BitVec.ofNat 32 (acc.counters j)

structure Header (s:MachineState) (pos:Position) (l:Fin 4):Prop where
  pc:s.pc=0x295c
  sp:s.getReg .x2=0xffdee0
  layer:s.getReg .x21=W l.val
  cursor:s.getReg .x24=W (SignTreeEntry.cursor l)
  position:s.getReg .x9=W (layerPosition pos l)
  layerTable:s.getReg .x23=0xfffe18
  one:s.getReg .x25=1
  widths:s.getReg .x26=0xfffe58
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.coord_val
