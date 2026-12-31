import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def lfA : List (BitVec 32) := (CODE_ht_leaf_s0.drop 27).take 6
def lfB : List (BitVec 32) := (CODE_ht_leaf_s1.drop 0).take 6
def lfC : List (BitVec 32) := (CODE_ht_leaf_s1.drop 6).take 12
def lfE : List (BitVec 32) := (CODE_ht_leaf_s3.drop 0).take 1
def lfG : List (BitVec 32) := (CODE_ht_leaf_s3.drop 1).take 4
def lfH : List (BitVec 32) := (CODE_ht_leaf_s4.drop 0).take 10
shrincs_block lfASym := symRun {} lfA 0x1000#64 30
shrincs_block lfBSym := symRun {} lfB 0x1000#64 30
shrincs_block lfCSym := symRun { noAlias := true } lfC 0x1000#64 30
shrincs_block lfDSym := symRun { noAlias := true } CODE_ht_leaf_s2 0x1000#64 30
shrincs_block lfESym := symRun {} lfE 0x1000#64 30
shrincs_block lfGSym := symRun {} lfG 0x1000#64 30
shrincs_block lfHSym := symRun {} lfH 0x1000#64 30
macro "natw" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] $(loc)?)
macro "oblw" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | exact True.intro
    | (apply accessValid_of_nat <;> natw <;> omega)
    | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))
macro "memw" : tactic => `(tactic| (
  repeat first
    | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; natw; (try omega); done))
    | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega))
  try rfl))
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
section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT
end
end ShrincsGolfCandidate.S2795.Machine.TreeT
