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
  0x00088463#32, 0x08f00713#32, 0x028f1f93#32, 0x00dfefb3#32, 0x0e90036f#32, 0xfe081ae3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32,
  0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x02179393#32, 0x0076e6b3#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32,
  0x01b59393#32, 0x000f8067#32
]
def CODE_core : List (BitVec 32) := [
  0x01f53023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32, 0x08700713#32, 0x007e9e93#32,
  0x007ede93#32, 0x039f9f13#32, 0x01eeeeb3#32, 0x007fdf13#32, 0x007686b3#32, 0xfff80813#32, 0x00030067#32
]
def CODE_fold : List (BitVec 32) := [
  0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0xa272e863#32, 0x04729c63#32, 0x00001e37#32, 0x000033b7#32, 0x000c0f13#32, 0x00930e93#32,
  0x003f7f93#32, 0x029f9f93#32, 0x61f3b023#32, 0x60e3b823#32, 0x610e3f83#32, 0x63f3b423#32, 0x618e3f83#32, 0x63f3b823#32, 0x620e3f83#32, 0x63f3bc23#32,
  0x628e3f83#32, 0x65f3b023#32, 0x002f5f13#32, 0x020e0e13#32, 0x04838393#32, 0xfffe8e93#32, 0xfc0e90e3#32, 0xa2080063#32, 0x00129893#32, 0x005888b3#32,
  0x02288893#32, 0x40f888b3#32, 0xa10fffef#32, 0x00930f93#32, 0x03f8f533#32, 0x04800793#32, 0x02f50533#32, 0x02ff87b3#32, 0x000038b7#32, 0x60888893#32,
  0x01150533#32, 0xff853303#32, 0x028f1f93#32, 0x01f36fb3#32, 0x00dfefb3#32, 0xaadff36f#32, 0xa3151863#32, 0xa28ff06f#32
]
/-- The end of the signing loop occupies the four former padding words at 0x1eac. -/
def CODE_foldTail : List (BitVec 32) := [
  0x00f50533#32, 0xfb850513#32, 0x5a081ce3#32, 0xf91ff06f#32
]
structure Layout (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_fold
  tail : CodeAt image (b + 0xfffffffffffff2e4#64) CODE_foldTail
  adj : rc = b + 0xfffffffffffff240#64
  chain : CodeAt image rc CODE_chain
  worker : CodeAt image (rc + 2336#64) CODE_core
def Low (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
    SimRun image s (htChainM l tree lf c st n x) (34 + 21 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (34 + 23 * n) n

def foldCycles (l c : Nat) : Nat := if c = foldA l then 221 else 46

/-- Direct calls pay for entry. The hybrid VM budgets entry separately. -/
def HighBudget (image : Image) (b : Word) (extra : Nat) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SimRun image s (foldChainM l tree lf c es st n x) (foldCycles l c + extra + 26 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldCycles l c + extra + 28 * n) n


abbrev High (image : Image) (b : Word) := HighBudget image b 0
abbrev NativeHigh (image : Image) (b : Word) := HighBudget image b 1

end SharedSign
end ShrincsGolfCandidate.S2769.Machine
