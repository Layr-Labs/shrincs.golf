import ShrincsGolfCandidate.Match.Machine.PkMath
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.CodeWDig

/-!
# Statements of the routines that the main program calls

`VerifyTop` takes these as hypotheses, so that the routines can be proved apart. Each is one theorem in the end:
`UnpackSpec` in `Unpack.lean`, `HtSpec` in `HtVer.lean`, `PathSpec` in `PathSlots.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- `unpack_sig`. The signature itself (bytes 80 through 2834) is not changed. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 S_BYTES = sig → StackOK s 80 → (s.getReg .x2).toNat ≤ RODATA_LO →
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps verifyImage s k cyc t ∧ Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] ∧
      match decodeSig sig with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p

/-- The digest in memory as the verify routines read it: `Defs.DigestInMem` without the single nodes, with the middle ranks given as numbers of plain
words (`CodeW.Dig.plainNo`). -/
structure DigMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)

/-- `path_slots`: the 36 path nodes. No stream bit is unused, so the answer is always 1. -/
def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (gd : GoodDigest), s.pc = VF_PC_path_slots → RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMem s p → DigMem s gd →
    ∃ t k cyc, k ≤ 1700 ∧ cyc ≤ 1700 ∧ Steps verifyImage s k cyc t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧
      if padOK gd.pos p then t.getReg .x10 = 1#64 ∧ SlotsInMem t gd.pos p else t.getReg .x10 = 0#64

/-- `ht_verify`: the four layers. The caller compares the first two words of the last hash with the public key. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlot s authTop →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackOK s 208 → (s.getReg .x2).toNat ≤ RODATA_LO →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (layersM gd.pos p (pkSumIn s) authTop 3 0 msg) 112000 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s 208] ∧ Cost c 110000 1740 ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some k => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
