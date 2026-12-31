import ShrincsGolfCandidate.S2795.Machine.TreeLeafBlocks
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def lfP : List (BitVec 32) := (CODE_ht_leaf_s0.drop 0).take 23
def lfZ : List (BitVec 32) := (CODE_ht_leaf_s0.drop 26).take 1
def lfQ : List (BitVec 32) := (CODE_ht_leaf_s4.drop 10).take 15
def lfX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
shrincs_block lfPSym := symRun {} lfP 0x1000#64 30
shrincs_block lfZSym := symRun {} lfZ 0x1000#64 30
shrincs_block lfQSym := symRun {} lfQ 0x1000#64 30
shrincs_block lfXSym := symRun {} lfX 0x1000#64 30
def Saved (L : List (Reg × Nat)) (F : Nat) (s t : MachineState) : Prop := ∀ p ∈ L, t.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1
def leafSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x24, 72), (.x27, 96)]
def leafAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27]
section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word}
include hT
end
end ShrincsGolfCandidate.S2795.Machine.TreeT
