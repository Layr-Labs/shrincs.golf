import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.CodeWDig

/-!
# Statements of the routines that the main program calls

`VerifyTopStart` takes these as hypotheses, so that the routines can be proved apart. Each is one theorem in the end:
`UnpackSpec` in `Unpack.lean`, `HtSpec` in `HtVerRun.lean`, `PathSpec` in `PathSlots.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

theorem pkSum_words (pk : PublicKey) :
    pkUnpackSum pk = (pk.toNat % 2^64 % 5 + pk.toNat / 2^64 % 5) % 5 := by
  have he := Nat.mod_add_div pk.toNat (2^64)
  apply_fun (· % 5) at he
  rw [Nat.add_mod, Nat.mul_mod, show 2^64 % 5 = 1 by decide, one_mul, Nat.mod_mod] at he
  exact he.symm

theorem topSlot_range (u : Nat) :
    u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX ↔ u < 27 * 2^101 := by
  change u * (5 * 2^19) < 135 * 2^120 ↔ _
  omega

def pkSumIn (s : MachineState) : Nat :=
  ((s.getMem 32#64).toNat % 5 + (s.getMem 40#64).toNat % 5) % 5

theorem pkSumIn_eq {s : MachineState} {pk : PublicKey} (h : PkInMem s pk) :
    pkSumIn s = pkUnpackSum pk := by
  rw [pkSumIn, h.1, h.2, pkSum_words, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (show pk.toNat / 2^64 < 2^64 by have := pk.isLt; omega)]

def PackedAt (t : MachineState) (pk : PublicKey) : Prop :=
  t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64

/-- Top sibling slot in Wave 2 verify: stores `v * 2^19` at `0x3520`/`0x3528` and sentinel `-1` at `0x3538`. -/
structure TopSlotV (s : MachineState) (v : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (v * 2 ^ mBit 3 1)
  hi : s.getMem (BitVec.ofNat 64 (mnodeA 36 + 8)) = BitVec.ofNat 64 (v * 2 ^ mBit 3 1 / 2 ^ 64)
  sent : s.getMem (BitVec.ofNat 64 (mnodeA 36 + 24)) = 0xffffffffffffffff#64

/-- `unpack_sig`. The signature itself (bytes 80 to 2836) is not changed. A rejected one ends at the failing exit `0xffc`. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → readBuffer s 80 S_BYTES = sig →
    (∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64) → StackOK s 80 → (s.getReg .x2).toNat ≤ RO_R0 →
    ∃ t k cyc, k ≤ 47243 ∧ cyc ≤ 47243 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] s t) ∧ SigInMem t p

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

/-- `path_slots`: the 36 path nodes. No stream bit is unused, so `padOK` always holds. -/
def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (gd : GoodDigest), s.pc = VF_PC_path_slots → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 →
    s.getReg .x5 = 0x3000#64 → RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMem s p → DigMem s gd →
    ∃ t k cyc, k ≤ 1340 ∧ cyc ≤ 1340 ∧ Steps verifyImage s k cyc t ∧ (t.pc = VF_PC_path_slots + BitVec.ofNat 64 (4 * 49) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(0x30a0, 0x3520)] s t) ∧
      padOK gd.pos p = true ∧ SlotsInMem t gd.pos p

/-- `ht_verify`: the four layers plus `pk_chainV`. Ends at `VF_PC_vf_end` with packed key in `x13`/`x14`, or at `0xffc` on failure. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlotV s authTop →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → s.getMem 0x1378#64 = 0#64 →
    NodeRegs s .x12 .x13 .x14 msg.1 → NodeRegs s .x15 .x16 .x17 msg.2 →
    s.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) → nodeHiBit msg.1 = 0 → nodeHiBit msg.2 = 0 →
    SimRun verifyImage s (layersM gd.pos p (pkSumIn s) authTop 3 0 msg) 109000 (fun t r c =>
      (RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0)] s t) ∧ Cost c 105200 1740 ∧
      match r with
      | none => t.pc = 0xffc#64
      | some k => t.pc = VF_PC_vf_end ∧ t.getReg .x13 = k.extractLsb' 0 64 ∧ t.getReg .x14 = k.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
