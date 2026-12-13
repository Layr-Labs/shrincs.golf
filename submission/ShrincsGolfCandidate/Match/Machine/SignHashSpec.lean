import ShrincsGolfCandidate.Match.Machine.FoldSpec

/-! Native sign and verify fold proofs adapted from GumbiiDigital's submission
588a0097 (Layr-Labs/shrincs.golf PR 809). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace SharedSign

def CODE_chain : List (BitVec 32) := [
  0x04080663#32, 0x000012b7#32, 0x00e2b423#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x03400fef#32, 0x00001537#32, 0x00079663#32,
  0x00088463#32, 0x08f00713#32, 0x028f1f93#32, 0x00dfefb3#32, 0x3850036f#32, 0xfe081ae3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32,
  0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x02179393#32, 0x0076e6b3#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32,
  0x01b59393#32, 0x000f8067#32
]
def CODE_core : List (BitVec 32) := [
  0x01f53023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32, 0x08700713#32, 0x007e9e93#32,
  0x007ede93#32, 0x039f9f13#32, 0x01eeeeb3#32, 0x007fdf13#32, 0x007686b3#32, 0xfff80813#32, 0x00030067#32
]
def CODE_fold : List (BitVec 32) := [
  0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0xfe72e6e3#32, 0x04729c63#32, 0x00001e37#32, 0x000033b7#32, 0x000c0f13#32, 0x00930e93#32,
  0x003f7f93#32, 0x029f9f93#32, 0x61f3b023#32, 0x60e3b823#32, 0x610e3f83#32, 0x63f3b423#32, 0x618e3f83#32, 0x63f3b823#32, 0x620e3f83#32, 0x63f3bc23#32,
  0x628e3f83#32, 0x65f3b023#32, 0x002f5f13#32, 0x020e0e13#32, 0x04838393#32, 0xfffe8e93#32, 0xfc0e90e3#32, 0xc8080ae3#32, 0x00129893#32, 0x005888b3#32,
  0x02288893#32, 0x40f888b3#32, 0xdd5fefef#32, 0x00930f93#32, 0x03f8f533#32, 0x04800793#32, 0x02f50533#32, 0x02ff87b3#32, 0x000038b7#32, 0x60888893#32,
  0x01150533#32, 0xff853303#32, 0x028f1f93#32, 0x01f36fb3#32, 0x00dfefb3#32, 0x90dff36f#32, 0x01151463#32, 0x00f50533#32, 0xfb850513#32, 0xfe0810e3#32,
  0xd7dfe06f#32
]
structure Layout (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_fold
  adj : rc = b + 0xffffffffffffee04#64
  chain : CodeAt image rc CODE_chain
  worker : CodeAt image (rc + 3004#64) CODE_core
  ret : CodeAt image (b + 0xfffffffffffffd00#64) [0x00008067#32]
  go : CodeAt image (b + 0xfffffffffffffffc#64) [0xe09fe06f#32]
/-- Arguments of `run_fold`; `x17` is read only by a chain that starts at step zero. -/
structure ChainArgsW (s : MachineState) (l tree lf c start n : Nat) (x : Node) : Prop where
  node : NodeRegs s .x10 .x11 .x12 x
  hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  tree : s.getReg .x14 = BitVec.ofNat 64 tree
  st : s.getReg .x15 = BitVec.ofNat 64 start
  n : s.getReg .x16 = BitVec.ofNat 64 n
  z : start = 0 → s.getReg .x17 = 0#64
def Low (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgsW s l tree lf c st n x →
    SimRun image s (htChainM l tree lf c st n x) (34 + 21 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (34 + 23 * n) n

def foldCycles (l c : Nat) : Nat := if c = foldA l then 221 else 46

def High (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgsW s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SimRun image s (foldChainM l tree lf c es st n x) (foldCycles l c + 26 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldCycles l c + 28 * n) n


end SharedSign
end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
/-- The two low words of a node in two registers (no high-bit register). -/
def NR2 (s : MachineState) (a b : Reg) (nd : Node) : Prop :=
  s.getReg a = nodeLo0 nd ∧ s.getReg b = nodeLo1 nd
end ShrincsGolfCandidate.S2795.Machine.Specs
