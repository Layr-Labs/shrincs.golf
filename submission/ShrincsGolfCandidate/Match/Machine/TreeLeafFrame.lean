import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame
set_option debug.skipKernelTC true
section E1TreeLeafBase
namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
set_option maxRecDepth 8000
end ShrincsGolfCandidate.S2769.Machine.TreeT
end E1TreeLeafBase
section E1TreeLeafBlocks
namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
set_option maxRecDepth 8000
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c
def lfArg : List (BitVec 32) := (CODE_ht_leaf.drop 26).take 7
shrincs_block lfArgSym := symRun {} lfArg 0x1000#64 30
shrincs_block lfNextSym := symRun {} (leafC4.take 10) 0x1000#64 30
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT
end
end ShrincsGolfCandidate.S2769.Machine.TreeT
end E1TreeLeafBlocks
section E1TreeLeafFrame
namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
set_option maxRecDepth 8000
def lfInit : List (BitVec 32) := CODE_ht_leaf.take 22
shrincs_block lfInitSym := symRun {} lfInit 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 5
def lfU : List (BitVec 32) := (leafC5.drop 5).take 10
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfUSym := symRun {} lfU 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word}
include hT
end
end ShrincsGolfCandidate.S2769.Machine.TreeT
end E1TreeLeafFrame
