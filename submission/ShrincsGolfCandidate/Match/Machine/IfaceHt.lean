import ShrincsGolfCandidate.Match.Machine.Rod

/-! # `ht_verify` interface with global `gp`/`tp` pointers -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- `ht_verify` (`midout_1blk` + `k_top = 3` + global `gp = 0x1000`, `tp = 0x2000`):
the four layers and the `b ∈ [0, 1, 2]` root check against `pk`. -/
def HtTopSpecGp : Prop :=
  ∀ (s : MachineState) (pk : PublicKey) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (msg : Node × Node),
    s.pc = VF_PC_ht_verify → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x2000#64 →
    Encodable p → carry < HMSG_T →
    (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX →
    PkInMem s pk → RodataAt s → SigInMem s p → DigestInMem s gd → SlotsInMem s gd.pos p →
    TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry) →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackOK s 208 → (s.getReg .x2).toNat ≤ RODATA_LO →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (layersTopM pk gd.pos p carry msg) 118500 (fun t ok c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), (0x3900, 0x3bd0), stk s 208] ∧
      Cost c 116000 1740 ∧
      match ok with
      | false => t.getReg .x10 = 0#64
      | true => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
