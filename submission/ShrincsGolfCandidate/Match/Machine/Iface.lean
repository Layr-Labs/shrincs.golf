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
open ShrincsGolfCandidate.S2769.Machine.GpRun

/-- `unpack_sig`. The signature itself (bytes 80 to 2845) is not changed. A rejected one ends at the failing exit of `vf_start`.
`t6` holds `0x1000000`, as the start-up code leaves it: the routine takes the address of the radix table from it. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → GpOk GP3 GP4 s → RodataAt s → readBuffer s 80 S_BYTES = sig → StackOK s 80 → (s.getReg .x2).toNat ≤ RODATA_LO → s.getReg .x31 = 0x1000000#64 →
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0x1120#64
      | some p => (t.pc = 0x1010#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] s t) ∧ SigInMem t p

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

/-- `path_slots`: the 36 path nodes. No stream bit is unused, so it has nothing to answer: `padOK` always holds. -/
def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (gd : GoodDigest), s.pc = VF_PC_path_slots → GpOk GP3 GP4 s → RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMem s p → DigMem s gd →
    ∃ t k cyc, k ≤ 1700 ∧ cyc ≤ 1700 ∧ Steps verifyImage s k cyc t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧ padOK gd.pos p = true ∧ SlotsInMem t gd.pos p

/-- `ht_verify`: the four layers. It ends at the comparison of the first two words of the last hash with the public key, or, when a
layer fails, at the failing exit of `vf_start`. The stack pointer is not restored: nothing reads it afterwards. `s6` holds the
address of the path slots, as `bgs_verify` leaves it. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → GpOk GP3 GP4 s → Encodable p →
    authTop * 2 ^ mBit 3 1 < MERKLE_RADIX → RodataAt s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlot s authTop →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackOK s 208 → (s.getReg .x2).toNat ≤ RODATA_LO → s.getReg .x22 = 0x30a0#64 →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 112000 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), stk s 208] s t) ∧ Cost c 110000 1740 ∧
      match r with
      | none => t.pc = 0x1120#64
      | some k => t.pc = 0x10fc#64 ∧ t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
