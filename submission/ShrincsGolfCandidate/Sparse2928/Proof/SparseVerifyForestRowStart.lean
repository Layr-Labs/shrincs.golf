import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestBoundary
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsStart
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
def offset (l : Nat) := if l=10 then 0xffffffffffffffff else BitVec.ofNat 64 (4+5*(9-l))
def baseSlot (l : Nat) := if l=10 then 0 else 4+5*(9-l)
def depth (l : Nat) := if l=10 then 3 else 4
def recordAddr (l j : Nat) := BitVec.ofNat 64 (0xffecb8+16+24*(baseSlot l+j))
def wordAddr (l j : Nat) := BitVec.ofNat 64 (0xffeb08+100+20*l+4*j)
def ownerAddr (l : Nat) := BitVec.ofNat 64 (0xffeb08+12+4*l)
def edgeAddr (l : Nat) := BitVec.ofNat 64 (0xffeb08+56+4*l)
def start (l : Nat) : SymState :=
  let reg := pin (pin (pin (pin (pin (pin (pin (pin pinned .x6 (offset l)) .x8 0xffecc8) .x9 0xffe868) .x10 (BitVec.ofNat 64 l))
    .x18 reader) .x21 10) .x25 0xffe810) .x26 3
  pinWord (pinWord (pinWord reg (sp+16) 0xffeb40) (sp+24) 0xffeb6c) (sp+32) 0xffeb14
structure Start (s : MachineState) (l : Fin 11) : Prop where
  pc : s.pc=0x177c
  stack : s.getReg .x2=sp
  indexBase : s.getReg .x6=offset l.val
  beginNodes : s.getReg .x8=0xffecc8
  endScratch : s.getReg .x9=0xffe868
  layer : s.getReg .x10=BitVec.ofNat 64 l.val
  read : s.getReg .x18=reader
  ten : s.getReg .x21=10
  digBuf : s.getReg .x25=0xffe810
  three : s.getReg .x26=3
  edgePointer : s.getMem (sp+16)=0xffeb40
  wordsPointer : s.getMem (sp+24)=0xffeb6c
  ownerPointer : s.getMem (sp+32)=0xffeb14

theorem entered (s : MachineState) (l : Fin 11) (h : Start s l) : (start l.val).toState s 0x177c=s := by
  exact pinWord_entry (pinWord_entry (pinWord_entry (pin_entry (pin_entry (pin_entry (pin_entry
    (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.indexBase) h.beginNodes)
    h.endScratch) h.layer) h.read) h.ten) h.digBuf) h.three) h.edgePointer) h.wordsPointer) h.ownerPointer

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
