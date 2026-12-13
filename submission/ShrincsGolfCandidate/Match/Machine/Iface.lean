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

/-- What `unpack_sig` writes in Verify Wave 2, besides `r` (which goes straight to `0x1008..0x1017`). -/
structure SigInMemV (s : MachineState) (p : ParsedSig) : Prop where
  ctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 (p.non t)
  hi : ∀ j : Fin N_MERKLE, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j.val))) = BitVec.ofNat 64 (p.hi j)

/-- `unpack_sig`. The signature itself (bytes 80 to 2836) is not changed. A rejected one ends at the failing exit `0xffc`. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → readBuffer s 80 S_BYTES = sig →
    (∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64) → StackOK s 80 → (s.getReg .x2).toNat ≤ RO_R0 →
    ∃ t k cyc, k ≤ 45050 ∧ cyc ≤ 45050 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1008, 0x1018), (0x1070, 0x10e0), (0x1800, 0x30a0), stk s 80] s t) ∧
          t.getMem 0x1008#64 = p.r.extractLsb' 0 64 ∧ t.getMem 0x1010#64 = (p.r.extractLsb' 64 SALT_HI).setWidth 64 ∧ SigInMemV t p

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
    s.getReg .x5 = 0x3000#64 → s.getReg .x20 = BitVec.ofNat 64 (RODATA_LO + 1280 + 36 * shallow 1 gd.pos.lf1.val + 72 * shallow 3 gd.pos.lf3.val) →
    RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMemV s p → DigMem s gd →
    ∃ t k cyc, k ≤ 1332 ∧ cyc ≤ 1332 ∧ Steps verifyImage s k cyc t ∧ (t.pc = VF_PC_path_slots + BitVec.ofNat 64 (4 * 40) ∧ RegsPreserved (allClob) s t ∧ MemEqOutside [(0x30a0, 0x3520)] s t) ∧
      padOK gd.pos p = true ∧ SlotsInMem t gd.pos p

/-- `ht_verify`: the four layers plus `pk_chainV`. Ends at `VF_PC_vf_end` with packed key in `x13`/`x14`, or at `0xffc` on failure. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → SigInMemV s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlotV s authTop →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) →
    NodeRegs s .x12 .x13 .x14 msg.1 → NodeRegs s .x15 .x16 .x17 msg.2 →
    s.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) → nodeHiBit msg.1 = 0 → nodeHiBit msg.2 = 0 →
    SimRun verifyImage s (layersM gd.pos p (pkSumIn s) authTop 3 0 msg) 109800 (fun t r c =>
      (RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0)] s t) ∧ Cost c 106000 1740 ∧
      match r with
      | none => t.pc = 0xffc#64
      | some k => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = k.extractLsb' 0 64 ∧ t.getReg .x11 = k.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
