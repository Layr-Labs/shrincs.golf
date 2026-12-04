import ShrincsGolfCandidate.Bgs4.Machine.WidthSignWots
import ShrincsGolfCandidate.Bgs4.WidthPublic

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof

/-- Memory and registers on return from the last layer, or at the shared failure branch. -/
def Finish (skSeed r : BitVec 128) (ctrFts : Nat) (t : MachineState) : Option WidthPublic.Acc → Prop
  | none => t.pc = SG_PC_sign_fail
  | some ((ns,cs),fs) =>
    t.pc = 0x13c4#64 ∧ t.getReg .x2 = SP_INIT ∧
    SigPrefixInv skSeed r TOTAL_NODES ns t ∧ WidthRoute.SignFlags fs t ∧ fs.length=TOTAL_NODES ∧
    ∃ hn : cs.length=D_LAYERS,t.getMem ADDR_CTRS=BitVec.ofNat 64 ctrFts ∧
      ∀ j (hj : j<D_LAYERS),(cs[j]'(by omega)).toNat<htMaxCtr j ∧
        t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8*(j+1)))=BitVec.ofNat 64 (cs[j]'(by omega)).toNat

def treeLimit := 2*BuildTree.htBuildTreeMaxCycles 10

def stepBound : Nat → Nat
  | 0 => 0
  | r+1 => 560*htMaxCtr (D_LAYERS-(r+1))+1120+treeLimit+60+stepBound r

def cycleBound : Nat → Nat
  | 0 => 0
  | r+1 => 830*htMaxCtr (D_LAYERS-(r+1))+1140+treeLimit+60+cycleBound r

#reduce treeLimit
#reduce stepBound 4
#reduce cycleBound 4
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignHt
