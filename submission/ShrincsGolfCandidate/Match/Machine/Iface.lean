-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Prove direct initialization of the shorter verifier input.
-- Modified 2026-12-17. Use the new verifier startup cost of 93554 instructions and 98684 cycles in both early rejection proofs.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier start-up is 972 steps shorter: the two query-free rejections take 124,108 and 110,808 cycles.
-- Modified by ty-perbole. Derive both shallow-leaf offsets and their sum for a single shared path route.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-17 (Yukon, pad chain): the path dispatcher also loads the chain base into x28 and branches on its two classification bits; the path budget follows the chain.
-- Modified 2026-12-17 (Yukon, path links): the path dispatcher also starts the digit pointer and the bit offset of the shared path core.
-- Modified 2026-12-16 (Yukon, digit calls): prove the base-register divisor loads and the shared digit routine of the unrolled groups; later code addresses move down and the unpacker takes 223 more cycles.
-- Modified 2026-12-16 (Yukon, scan loop): prove the long-division scan as a loop over limb pairs; later code addresses move down and the unpacker takes 1,091 more cycles.
-- Modified 2026-12-16 (Yukon, limb loop): prove the nineteen-pass loop that copies the suffix limbs; later code addresses move down and the unpacker saves 88 cycles.
-- Modified 2026-12-16 (Yukon, group loop): prove the loop over the 32 suffix groups that divide by 135^4 and move the later code addresses.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Place the shared scan after the unpack return to remove one jump, as in PR 981.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker. Prove the shared scan and its return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Use the compact read-only data layout. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.PkMath
import ShrincsGolfCandidate.Match.Machine.VdpStart
import ShrincsGolfCandidate.Match.CodeWDig
set_option debug.skipKernelTC true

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

/-- `unpack_sig`. The signature itself (bytes 80 through 2833) is not changed. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 S_BYTES = sig → StackOK s 80 → (s.getReg .x2).toNat ≤ RODATA_LO →
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps legacyVerifyImage s k cyc t ∧ Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] ∧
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
    ∃ t k cyc, k ≤ 1700 ∧ cyc ≤ 1700 ∧ Steps legacyVerifyImage s k cyc t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧
      if padOK gd.pos p then t.getReg .x10 = 1#64 ∧ SlotsInMem t gd.pos p else t.getReg .x10 = 0#64

/-- `ht_verify`: the four layers. The caller compares the first two words of the last hash with the public key. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlot s authTop →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackOK s 208 → (s.getReg .x2).toNat ≤ RODATA_LO →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun legacyVerifyImage s (layersM gd.pos p (pkSumIn s) authTop 3 0 msg) 112000 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s 208] ∧ Cost c 110000 1740 ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some k => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)

namespace Survive

/-- Values written by the survive unpacker before digest-dependent carries are restored. -/
structure RawSigAt (s : MachineState) (x : RawFields) : Prop where
  salt : W2At s 0x1060#64 x.salt
  digits : ∀ i < 179, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * i)) = BitVec.ofNat 64 (x.digits.getD i 0)
  nonces : ∀ i < 5, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * i)) = BitVec.ofNat 64 (x.digits.getD i 0)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (x.chains i)
  top : W2At s 0x1090#64 x.topQuot
  carried : ∀ l : Fin 4, W2At s (BitVec.ofNat 64 (0x10a0 + 16 * l.val)) (x.carriedQuot l)

/-- The unpacker returns on success and jumps to the caller's reject label on malformed input. -/
def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 2753 = sig →
    ∃ t k cyc, k ≤ 16997 ∧ cyc ≤ 16997 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10e0), (0x1a20, 0x1a48),
        (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)] s t ∧
      match decodeSig sig with
      | none => t.pc = VF_PC_vf_fail
      | some _ => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
          ∃ ds, FracCodec.decodeChecked smallRad (sig.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
            RawSigAt t (rawFields sig ds)

/-- The slot routine reads the two leaf indices and the 36 high digits in their fixed suffix order. -/
def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (pos : HTPos),
    s.pc = VF_PC_path_slots → readBuffer s 80 2753 = sig → decodeSig sig = some p →
    s.getMem 0x10f0#64 = BitVec.ofNat 64 pos.lf1.val →
    s.getMem 0x1100#64 = BitVec.ofNat 64 pos.lf3.val →
    (∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)) →
    ∃ t k cyc, k ≤ 2443 ∧ cyc ≤ 2443 ∧ Steps verifyImage s k cyc t ∧
      Ret s t allClob [(0x30a0, 0x3520)] ∧ t.getReg .x10 = 1#64 ∧ SlotsInMem t pos p

end Survive

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8192

private def saltCode : List (BitVec 32) := CODE_unpack.take 15
private def saltRejectCode : List (BitVec 32) := (CODE_unpack.drop 15).take 1

abbrev VF_PC_suffix : Word := 0x2250#64

shrincs_block unpackSaltBlock := symRun {} saltCode VF_PC_unpack_sig 15
shrincs_block unpackSaltRejectBlock := symRun {} saltRejectCode 0x224c#64 1

private theorem codeAt_salt : CodeAt verifyImage VF_PC_unpack_sig saltCode :=
  CodeAt.sub codeAt_unpack 0 15 (by rw [code_unpack_length]; decide)

private theorem codeAt_saltReject : CodeAt verifyImage 0x224c#64 saltRejectCode :=
  CodeAt.sub codeAt_unpack 15 1 (by rw [code_unpack_length]; decide)

private theorem saltHigh (raw : Sig) :
    (raw.extractLsb' 64 64 <<< 37) >>> 37 = BitVec.ofNat 64 ((raw.extractLsb' 0 91).toNat / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem saltLow (raw : Sig) :
    raw.extractLsb' 0 64 = BitVec.ofNat 64 (raw.extractLsb' 0 91).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

/-- Adding the carry from the low-word comparison detects exactly the noncanonical salts. -/
private theorem saltBranch (x : Nat) (hx : x < 2 ^ 91) :
    (((BitVec.ofNat 64 (x / 2 ^ 64) +
      ((if (BitVec.ofNat 64 x).ult 18446744073709551571#64 then 1#64 else 0#64) ^^^ 1#64)) >>> 27) == 0#64)
      = decide (x < SALT_P) := by
  have hcmp : (BitVec.ofNat 64 x).ult 18446744073709551571#64 =
      decide (x % 2 ^ 64 < 2 ^ 64 - 45) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      show (18446744073709551571#64 : Word).toNat = 2 ^ 64 - 45 by decide]
  rw [hcmp]
  simp only [decide_eq_true_eq, SALT_P]
  by_cases h : x % 2 ^ 64 < 2 ^ 64 - 45
  · have hv : x < 2 ^ 91 - 45 := by omega
    have hz : (BitVec.ofNat 64 (x / 2 ^ 64) >>> 27) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    simp only [if_pos h, show (1#64 : Word) ^^^ 1#64 = 0#64 by decide, BitVec.add_zero, hz,
      beq_self_eq_true, decide_eq_true hv]
  · have hd : ((BitVec.ofNat 64 (x / 2 ^ 64) + 1#64) >>> 27) =
        BitVec.ofNat 64 (if x < 2 ^ 91 - 45 then 0 else 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      split_ifs <;> omega
    simp only [if_neg h, show (0#64 : Word) ^^^ 1#64 = 1#64 by decide, hd]
    split_ifs <;> simp_all

/-- The prologue stores the salt and sets the base registers without touching the suffix. -/
theorem unpack_salt_prefix (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) :
    let x := (raw.extractLsb' OFF_SALT SALT_BITS).toNat
    ∃ t, Steps verifyImage s 15 15 t ∧
      t.pc = (if x < SALT_P then VF_PC_suffix else 0x224c#64) ∧
      W2At t 0x1060#64 x ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x1070)] s t ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x19 = 0x5000#64 := by
  intro x
  let t := unpackSaltBlock.res.toState s
  have hsteps := symRun_sound unpackSaltBlock codeAt_salt s hpc (by
    simp [Result.obligs, unpackSaltBlock.res, Oblig.all])
  have hlo : s.getMem 80#64 = BitVec.ofNat 64 x := (sig_word hraw 0 (by decide)).trans (saltLow raw)
  have hhi : (s.getMem 88#64 <<< 37) >>> 37 = BitVec.ofNat 64 (x / 2 ^ 64) := by
    rw [show s.getMem 88#64 = raw.extractLsb' 64 64 from sig_word hraw 1 (by decide)]
    exact saltHigh raw
  have hbranch : t.pc = (if x < SALT_P then VF_PC_suffix else 0x224c#64) := by
    simp only [t, Result.toState_pc, unpackSaltBlock.res, E.eval, CmpOp.eval, BinOp.eval]
    change (if (((s.getMem 88#64 <<< 37 >>> 37) +
        ((if (s.getMem 80#64).ult 18446744073709551571#64 then 1#64 else 0#64) ^^^ 1#64)) >>> 27) == 0#64
      then VF_PC_suffix else 0x224c#64) = if x < SALT_P then VF_PC_suffix else 0x224c#64
    rw [hlo, hhi, saltBranch x (BitVec.isLt _)]
    simp only [decide_eq_true_eq]
  refine ⟨t, hsteps, hbranch, ⟨?_, ?_⟩, SymState.regsPreserved rfl s _, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact hlo
  · exact hhi
  · intro a ha
    apply Result.toState_getMem_frame
    intro p hp
    simp only [unpackSaltBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro e
      change a = 0x1068#64 at e
      subst a
      exact absurd (ha (0x1060, 0x1070) List.mem_cons_self) (by decide)
    · intro e
      change a = 0x1060#64 at e
      subst a
      exact absurd (ha (0x1060, 0x1070) List.mem_cons_self) (by decide)

/-- A noncanonical salt jumps directly to the verifier rejection code. -/
theorem unpack_salt_reject (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw)
    (hbad : SALT_P ≤ (raw.extractLsb' OFF_SALT SALT_BITS).toNat) :
    decodeSig raw = none ∧
      ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = VF_PC_vf_fail ∧
        RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x1070)] s t := by
  obtain ⟨u, hsteps, hpc', _, hregs, hmem, _⟩ := unpack_salt_prefix s raw hpc hraw
  rw [if_neg (Nat.not_lt.mpr hbad)] at hpc'
  have hjump := symRun_sound unpackSaltRejectBlock codeAt_saltReject u hpc'
    (by simp [Result.obligs, unpackSaltRejectBlock.res, Oblig.all])
  refine ⟨?_, unpackSaltRejectBlock.res.toState u, hsteps.trans hjump, rfl, ?_, ?_⟩
  · unfold decodeSig
    dsimp only
    rw [if_neg (Nat.not_lt.mpr hbad)]
  · exact hregs.trans (SymState.regsPreserved (clob := []) rfl u _) (fun _ h => h) (by simp)
  · exact hmem

open ShrincsGolfCandidate.S2795.FracCodec

theorem suffixGroups_flatten : suffixGroups.flatten = smallRad := by decide +kernel

theorem suffixGroups_products : suffixGroups.map List.prod = suffixDivisors := by decide +kernel

theorem suffixDivisors_bounds (d : Nat) (h : d ∈ suffixDivisors) : 0 < d ∧ d < 2 ^ 32 := by
  have hall : suffixDivisors.all (fun d => decide (0 < d ∧ d < 2 ^ 32)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall d h)

private theorem decode_mod_product (radices : List Nat) (n : Nat) :
    decode radices (n % radices.prod) = decode radices n := by
  induction radices generalizing n with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.prod_cons, decode_cons, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

private theorem decode_append (left right : List Nat) (n : Nat) :
    decode (left ++ right) n = decode left n ++ decode right (n / left.prod) := by
  induction left generalizing n with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append, decode_cons, ih, List.prod_cons, Nat.div_div_eq_div_mul]

/-- The arithmetic of the unrolled suffix code, one division per installed divisor. -/
def decodeSuffixGroups : List (List Nat) → Nat → List Nat × Nat
  | [], n => ([], n)
  | rs :: rest, n =>
    let tail := decodeSuffixGroups rest (n / rs.prod)
    (decode rs (n % rs.prod) ++ tail.1, tail.2)

private theorem decodeSuffixGroups_spec (groups : List (List Nat)) (n : Nat) :
    decodeSuffixGroups groups n = (decode groups.flatten n, n / groups.flatten.prod) := by
  induction groups generalizing n with
  | nil => simp [decodeSuffixGroups]
  | cons rs rest ih =>
    simp only [decodeSuffixGroups, ih, List.flatten_cons, decode_mod_product, decode_append,
      List.prod_append, Nat.div_div_eq_div_mul]

/-- Testing the last quotient for zero implements the wire decoder's canonicality test. -/
theorem decodeSuffixGroups_checked (n : Nat) :
    let result := decodeSuffixGroups suffixGroups n
    (if result.2 = 0 then some result.1 else none) = decodeChecked smallRad n := by
  rw [decodeSuffixGroups_spec, suffixGroups_flatten]
  have hp : 0 < smallRad.prod := by decide +kernel
  simp only [decodeChecked, Nat.div_eq_zero_iff, Nat.ne_of_gt hp, false_or]

theorem suffixLimbCounts_total :
    suffixLimbCounts.length = 43 ∧ suffixLimbCounts.sum = 844 ∧ suffixLimits.getLast? = some 1 := by
  decide +kernel

open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- The suffix scratch area packs two 32-bit limbs in each memory doubleword. -/
def suffixLimb (s : MachineState) (i : Nat) : BitVec 32 :=
  extractWord32 (s.getMem (BitVec.ofNat 64 (0x5000 + 8 * (i / 2)))) (i % 2)

private theorem extract_replace_word32 (w : Word) (v : BitVec 32) (a b : Nat)
    (ha : a < 2) (hb : b < 2) :
    extractWord32 (replaceWord32 w a v) b = if a = b then v else extractWord32 w b := by
  have hmask (j : Nat) : (4294967295 : Nat).testBit j = decide (j < 32) :=
    Nat.testBit_two_pow_sub_one 32 j
  interval_cases a <;> interval_cases b <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [extractWord32, replaceWord32, Nat.zero_mul, Nat.one_mul, ite_true, Nat.not_lt_zero,
      show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, if_false,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hmask,
      Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_left, hi, show i < 64 by omega,
      show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, show i - 32 = 0 by omega,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]
  rw [BitVec.getLsbD_eq_getMsbD v]
  simp [show ¬ 32 + i < 32 by omega]

def suffixLimbDigit (N i : Nat) : Nat := N / 2 ^ (32 * i) % 2 ^ 32

private theorem suffix_division_step (N d i : Nat) (hd : 0 < d) :
    let x := suffixLimbDigit N i + ((N / 2 ^ (32 * (i + 1))) % d) * 2 ^ 32
    x / d = suffixLimbDigit (N / d) i ∧ x % d = (N / 2 ^ (32 * i)) % d := by
  intro x
  let above := N / 2 ^ (32 * (i + 1))
  let here := N / 2 ^ (32 * i)
  have hsplit : here = x + (above / d * 2 ^ 32) * d := by
    have h₁ := Nat.div_add_mod here (2 ^ 32)
    have hp : here / 2 ^ 32 = above := by
      dsimp [here, above]
      rw [Nat.div_div_eq_div_mul]
      change N / (2 ^ (32 * i) * 2 ^ 32) = _
      rw [← pow_add, show 32 * i + 32 = 32 * (i + 1) by omega]
    rw [hp] at h₁
    have h₂ := Nat.div_add_mod above d
    change here = here % 2 ^ 32 + above % d * 2 ^ 32 + (above / d * 2 ^ 32) * d
    nlinarith
  have hlt : x / d < 2 ^ 32 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have ha := Nat.mod_lt above hd
    have hb := Nat.mod_lt here (by decide : 0 < 2 ^ 32)
    change here % 2 ^ 32 + above % d * 2 ^ 32 < 2 ^ 32 * d
    omega
  have hdiv : (N / d) / 2 ^ (32 * i) = here / d := by
    dsimp [here]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  constructor
  · unfold suffixLimbDigit
    rw [hdiv, hsplit, Nat.add_mul_div_right _ _ hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · change x % d = here % d
    rw [hsplit, Nat.add_mul_mod_self_right]

abbrev suffixPC (offset : Nat) : Word := VF_PC_unpack_sig + BitVec.ofNat 64 (4 * offset)

private theorem suffixPC_add (i n : Nat) :
    suffixPC i + BitVec.ofNat 64 (4 * n) = suffixPC (i + n) := by
  unfold suffixPC
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]

private def halfResult (h : Nat) : Result :=
  let base : E := .reg .x6
  let key : Addr := ⟨some base, BitVec.ofNat 64 (8 * (h / 2))⟩
  let byte := 4 * (h % 2)
  let old := E.ld key.toE
  let lo := E.un (.ld .wu byte) old
  let wide := E.bin .or (.bin .sll (.reg .x11) (.c 32#64)) lo
  let q := E.bin .divu wide (.reg .x5)
  let r := E.bin .remu wide (.reg .x5)
  ⟨⟨(RegFile.init.set .x7 q).set .x11 r,
     [(key, .bin (.st .w byte) old q)],
     [.align8 base, .valid ⟨some base, BitVec.ofNat 64 (4 * h)⟩ 4]⟩,
   .c 0x1018#64, .fuel, 6, 12⟩

private theorem halfRun (h : Fin 2) :
    symRun {} (suffixHalfCode h.val) 0x1000#64 6 = some (halfResult h.val) ∧
      allPcIndep (suffixHalfCode h.val) = true := by
  fin_cases h <;> exact ⟨rfl, rfl⟩

/-- The six instructions of one half perform one step of base-2^32 long division on the limb
in that half of the doubleword at x6. -/
theorem suffix_limb_step (s : MachineState) (pc : Word) (i r d : Nat) (hi : i < 38)
    (hcode : CodeAt verifyImage pc (suffixHalfCode (i % 2))) (hpc : s.pc = pc)
    (hptr : s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (i / 2)))
    (hr : s.getReg .x11 = BitVec.ofNat 64 r)
    (hd : s.getReg .x5 = BitVec.ofNat 64 d) (hrd : r < d) (hd32 : d < 2 ^ 32) :
    let x := (suffixLimb s i).toNat + r * 2 ^ 32
    ∃ t, Steps verifyImage s 6 12 t ∧ t.pc = pc + 24#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (x % d) ∧ RegsPreserved [.x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j = if j = i then BitVec.ofNat 32 (x / d) else suffixLimb s j := by
  intro x
  let result := halfResult (i % 2)
  let t := result.st.toState s (pc + 24#64)
  have hlt2 : i % 2 < 2 := Nat.mod_lt _ (by decide)
  have halign : accessValid (BitVec.ofNat 64 (0x5000 + 8 * (i / 2) + 4 * (i % 2))) 4 = true := by
    simp only [accessValid, rangeValid,
      bv_ofNat_toNat_of_lt (by omega : 0x5000 + 8 * (i / 2) + 4 * (i % 2) < 2 ^ 64),
      Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES]
    omega
  have hobl : result.obligs s := by
    change (s.getReg .x6).toNat % 8 = 0 ∧
      accessValid (s.getReg .x6 + BitVec.ofNat 64 (4 * (i % 2))) 4 = true
    rw [hptr, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨by omega, halign⟩
  have hrun := halfRun ⟨i % 2, hlt2⟩
  have hsteps := symRun_reloc hrun.1 hrun.2 hcode s hpc hobl
  have hnext : (0x1018#64 : Word) + (pc - 0x1000#64) = pc + 24#64 := by
    rw [BitVec.add_comm (0x1018#64 : Word), BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change Steps verifyImage s 6 12 (result.st.toState s (0x1018#64 + (pc - 0x1000#64))) at hsteps
  rw [hnext] at hsteps
  have hregs : RegsPreserved [.x7, .x11] s t := SymState.regsPreserved rfl s _
  let key := BitVec.ofNat 64 (0x5000 + 8 * (i / 2))
  have hk : s.getReg .x6 + BitVec.ofNat 64 (8 * (i % 2 / 2)) = key := by
    rw [hptr, bv_ofNat_add]
    congr 1
    omega
  have hpos : (4 * (i % 2 % 2)) / 4 = i % 2 := by omega
  have hlo : (LoadKind.wu.fromWord (s.getMem key) (4 * (i % 2 % 2))) =
      BitVec.ofNat 64 (suffixLimb s i).toNat := by
    simp only [LoadKind.fromWord, hpos, suffixLimb, key, BitVec.zeroExtend]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hor : (s.getReg .x11 <<< 32) ||| LoadKind.wu.fromWord (s.getMem key) (4 * (i % 2 % 2)) =
      BitVec.ofNat 64 x := by
    rw [hr, hlo, BitVec.or_comm]
    exact bv_or_shift_eq_add (BitVec.isLt _) (by decide) (by omega)
  have hx : x < 2 ^ 64 := by
    have hl := (suffixLimb s i).isLt
    dsimp [x]
    omega
  have hrem : t.getReg .x11 = BitVec.ofNat 64 (x % d) := by
    simp only [t, result, halfResult, SymState.toState_getReg, RegFile.get, RegFile.set,
      E.eval, Addr.toE, addC_eval, BinOp.eval, UnOp.eval, show (32#64 : Word).toNat % 64 = 32 from rfl, hk]
    rw [hor, hd, rv64_remu_ofNat _ _ hx (by omega) (by omega)]
  have hmem : ∀ a, t.getMem a = if a = key then
      replaceWord32 (s.getMem key) (i % 2) (BitVec.ofNat 32 (x / d)) else s.getMem a := by
    intro a
    simp only [t, result, halfResult, SymState.toState_getMem, memEval, Addr.eval, Addr.toE,
      addC_eval, E.eval, BinOp.eval, UnOp.eval, show (32#64 : Word).toNat % 64 = 32 from rfl,
      hk, StoreKind.merge, hpos]
    rw [hor, hd, rv64_divu_ofNat _ _ hx (by omega) (by omega)]
    simp [BitVec.truncate_eq_setWidth]
  refine ⟨t, hsteps, rfl, hrem, hregs, ?_, ?_⟩
  · intro a ha
    rw [hmem, if_neg]
    intro he
    subst a
    have hout := ha _ List.mem_cons_self
    rw [show key.toNat = 0x5000 + 8 * (i / 2) from bv_ofNat_toNat_of_lt (by omega)] at hout
    omega
  · intro j h38
    by_cases hj : j / 2 = i / 2
    · simp only [suffixLimb, hmem, hj, key, ite_true]
      rw [extract_replace_word32 _ _ _ _ (by omega) (by omega)]
      simp only [show (i % 2 = j % 2) ↔ j = i by omega]
    · have hne : BitVec.ofNat 64 (0x5000 + 8 * (j / 2)) ≠ key := by
        intro h
        have he := congrArg BitVec.toNat h
        simp only [key, BitVec.toNat_ofNat] at he
        omega
      simp [suffixLimb, hmem, hne, show j ≠ i by omega]

private def suffixScanCut (k n : Nat) : List (BitVec 32) := (suffixShared.drop k).take n

private theorem codeAt_suffixScanCut (k n : Nat) (h : k + n ≤ 21) :
    CodeAt verifyImage (suffixPC (293 + k)) (suffixScanCut k n) := by
  have hc := CodeAt.sub codeAt_suffixShared k n h
  rwa [suffixPC_add] at hc

private theorem codeAt_suffixHalf (h : Nat) (hh : h < 2) :
    CodeAt verifyImage (suffixPC (305 - 6 * h)) (suffixHalfCode h) := by
  interval_cases h
  · exact codeAt_suffixScanCut 12 6 (by decide)
  · exact codeAt_suffixScanCut 6 6 (by decide)

shrincs_block suffixScanEnter := symRun {} (suffixScanCut 0 6) (suffixPC 293) 6
shrincs_block suffixScanBack := symRun {} (suffixScanCut 18 2) (suffixPC 311) 2

/-- Where the scan stands while `n` limbs remain. -/
private def scanPos (n : Nat) : Nat := if n = 0 then 313 else 305 - 6 * ((n - 1) % 2)

private theorem scan_enter_facts : ∀ k : Fin 38,
    ((BitVec.ofNat 64 k.val >>> 1) <<< 3) + 0x5000#64 = BitVec.ofNat 64 (0x5000 + 8 * (k.val / 2)) ∧
    (if ((BitVec.ofNat 64 k.val &&& 1#64) == 0#64) = true then suffixPC 305 else suffixPC 299) =
      suffixPC (scanPos (k.val + 1)) := by decide +kernel

private theorem scan_back_facts : ∀ k : Fin 19,
    (if (!(BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64).ult 0x5000#64) = true
      then suffixPC 299 else suffixPC 313) = suffixPC (scanPos (2 * k.val)) ∧
    (k.val ≠ 0 → BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64 =
      BitVec.ofNat 64 (0x5000 + 8 * (k.val - 1))) := by decide +kernel

/-- The scan head clears the remainder and points at the doubleword of the top limb. -/
private theorem suffix_scan_enter (s : MachineState) (m : Nat) (hm : m < 38)
    (hpc : s.pc = suffixPC 293) (hb : s.getReg .x19 = 0x5000#64)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 m) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = suffixPC (scanPos (m + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (m / 2)) ∧ t.getReg .x11 = 0#64 ∧
      RegsPreserved [.x6, .x7, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixScanEnter.res.toState s
  have ht : Steps verifyImage s 6 6 t :=
    symRun_sound suffixScanEnter (codeAt_suffixScanCut 0 6 (by decide)) s hpc trivial
  obtain ⟨e1, e2⟩ := scan_enter_facts ⟨m, hm⟩
  have h6 : t.getReg .x6 = ((s.getReg .x31 >>> 1) <<< 3) + s.getReg .x19 := rfl
  refine ⟨t, ht, ?_, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change (if ((s.getReg .x31 &&& 1#64) == 0#64) = true then suffixPC 305 else suffixPC 299) = _
    rw [h31]
    exact e2
  · rw [h6, h31, hb]
    exact e1

/-- The loop tail steps down one doubleword and leaves once it is below the limb array. -/
private theorem suffix_scan_back (s : MachineState) (k : Nat) (hk : k < 19)
    (hpc : s.pc = suffixPC 311) (hb : s.getReg .x19 = 0x5000#64)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * k)) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = suffixPC (scanPos (2 * k)) ∧
      (k ≠ 0 → t.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (k - 1))) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixScanBack.res.toState s
  have ht : Steps verifyImage s 2 2 t :=
    symRun_sound suffixScanBack (codeAt_suffixScanCut 18 2 (by decide)) s hpc trivial
  obtain ⟨e1, e2⟩ := scan_back_facts ⟨k, hk⟩
  have h6' : t.getReg .x6 = s.getReg .x6 + 18446744073709551608#64 := rfl
  refine ⟨t, ht, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change (if (!(s.getReg .x6 + 18446744073709551608#64).ult (s.getReg .x19)) = true
      then suffixPC 299 else suffixPC 313) = _
    rw [h6, hb]
    exact e1
  · intro h
    rw [h6', h6]
    exact e2 h

private theorem suffix_scan_aux (n : Nat) : ∀ (s : MachineState) (N d : Nat), n ≤ 38 →
    s.pc = suffixPC (scanPos n) → s.getReg .x19 = 0x5000#64 →
    (n ≠ 0 → s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * ((n - 1) / 2))) →
    0 < d → d < 2 ^ 32 → s.getReg .x5 = BitVec.ofNat 64 d →
    s.getReg .x11 = BitVec.ofNat 64 ((N / 2 ^ (32 * n)) % d) →
    (∀ i < n, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) →
    ∃ t, Steps verifyImage s (6 * n + 2 * ((n + 1) / 2)) (12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 313 ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x6, .x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < 38, suffixLimb t i = if i < n then BitVec.ofNat 32 (suffixLimbDigit (N / d) i) else suffixLimb s i := by
  induction n with
  | zero =>
    intro s N d hn hp hb h6 hd hd32 hdiv hr hx
    refine ⟨s, Steps.refl s, hp, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · simpa using hr
    · intro i hi; simp
  | succ n ih =>
    intro s N d hn hp hb h6 hd hd32 hdiv hr hx
    have hpos : scanPos (n + 1) = 305 - 6 * (n % 2) := by
      unfold scanPos
      rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [hpos] at hp
    have h6' : s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (n / 2)) := by
      have h := h6 (by omega)
      rwa [Nat.add_sub_cancel] at h
    obtain ⟨u, hst, hpc, hrem, hreg, hmem, hlimbs⟩ :=
      suffix_limb_step s _ n ((N / 2 ^ (32 * (n + 1))) % d) d (by omega)
        (codeAt_suffixHalf (n % 2) (Nat.mod_lt _ (by decide))) hp h6' hr hdiv (Nat.mod_lt _ hd) hd32
    have hn32 : (suffixLimb s n).toNat = suffixLimbDigit N n := by
      rw [hx n (by omega), BitVec.toNat_ofNat, suffixLimbDigit, Nat.mod_mod]
    have he := suffix_division_step N d n hd
    dsimp only at hrem he
    rw [hn32, he.2] at hrem
    have hub : u.getReg .x19 = 0x5000#64 := (hreg .x19 (by decide)).trans hb
    have hu6 : u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (n / 2)) := (hreg .x6 (by decide)).trans h6'
    have hpu : u.pc = suffixPC (311 - 6 * (n % 2)) := by
      rw [hpc, show (24#64 : Word) = BitVec.ofNat 64 (4 * 6) from rfl, suffixPC_add]
      congr 1
      omega
    -- after an even limb the loop tail runs; after an odd limb the low half follows directly
    obtain ⟨v, hsv, hpv, hv6, hrv, hmv⟩ : ∃ v,
        Steps verifyImage u (2 * ((n + 1) % 2)) (2 * ((n + 1) % 2)) v ∧
        v.pc = suffixPC (scanPos n) ∧
        (n ≠ 0 → v.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * ((n - 1) / 2))) ∧
        RegsPreserved [.x6] u v ∧ ∀ a, v.getMem a = u.getMem a := by
      by_cases hodd : n % 2 = 1
      · refine ⟨u, (Steps.refl u).of_eq (by omega) (by omega), ?_, ?_, fun _ _ => rfl, fun _ => rfl⟩
        · rw [hpu, hodd]
          unfold scanPos
          rw [if_neg (by omega), show (n - 1) % 2 = 0 by omega]
        · intro _
          rw [hu6]
          congr 2
          omega
      · have h0 : n % 2 = 0 := by omega
        rw [h0] at hpu
        obtain ⟨v, hsv, hpv, hv6, hrv, hmv⟩ := suffix_scan_back u (n / 2) (by omega) hpu hub hu6
        refine ⟨v, hsv.of_eq (by omega) (by omega), ?_, ?_, hrv, hmv⟩
        · rw [hpv, show 2 * (n / 2) = n by omega]
        · intro hn0
          rw [hv6 (by omega)]
          congr 2
          omega
    have hlv : ∀ i, suffixLimb v i = suffixLimb u i := fun i => by simp only [suffixLimb, hmv]
    obtain ⟨t, hst', hpc', hrem', hreg', hmem', hlimbs'⟩ :=
      ih v N d (by omega) hpv ((hrv .x19 (by decide)).trans hub) hv6
        hd hd32 ((hrv .x5 (by decide)).trans ((hreg .x5 (by decide)).trans hdiv))
        ((hrv .x11 (by decide)).trans hrem) (fun i hi => by
          rw [hlv, hlimbs i (by omega), if_neg (by omega), hx i (by omega)])
    have hreg2 : RegsPreserved [.x6, .x7, .x11] s v :=
      hreg.trans (c := [.x6, .x7, .x11]) hrv (by decide) (by decide)
    refine ⟨t, ((hst.trans hsv).trans hst').of_eq (by omega) (by omega), hpc', hrem',
      hreg2.trans hreg' (fun _ h => h) (fun _ h => h),
      fun a ha => ((hmem' a ha).trans (hmv a)).trans (hmem a ha), ?_⟩
    intro i hi
    rw [hlimbs' i hi]
    by_cases hin : i < n
    · rw [if_pos hin, if_pos (by omega)]
    · rw [if_neg hin, hlv, hlimbs i hi]
      by_cases heq : i = n
      · subst i
        rw [if_pos rfl, if_pos (by omega), hn32, he.1]
      · rw [if_neg heq, if_neg (by omega)]

/-- A scan of a value fitting in the scheduled limbs leaves its quotient in scratch and its
remainder in a1. The caller passes the index of the top limb in t6; zero high limbs beyond the
scan stay untouched. -/
theorem suffix_scan (s : MachineState) (n N d : Nat) (h1 : 1 ≤ n) (hn : n ≤ 38)
    (hp : s.pc = suffixPC 293) (hb : s.getReg .x19 = 0x5000#64)
    (hd : 0 < d) (hd32 : d < 2 ^ 32) (hdiv : s.getReg .x5 = BitVec.ofNat 64 d)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (n - 1)) (hN : N < 2 ^ (32 * n))
    (hlimbs : ∀ i < 38, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) :
    ∃ t, Steps verifyImage s (6 + 6 * n + 2 * ((n + 1) / 2)) (6 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 313 ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x6, .x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < 38, suffixLimb t i = BitVec.ofNat 32 (suffixLimbDigit (N / d) i) := by
  obtain ⟨u, hsu, hpu, hu6, hu11, hru, hmu⟩ := suffix_scan_enter s (n - 1) (by omega) hp hb h31
  rw [show n - 1 + 1 = n by omega] at hpu
  have hlu : ∀ i, suffixLimb u i = suffixLimb s i := fun i => by simp only [suffixLimb, hmu]
  obtain ⟨t, hst, hpt, hr, hreg, hmem, hl⟩ := suffix_scan_aux n u N d hn hpu
    ((hru .x19 (by decide)).trans hb) (fun _ => hu6) hd hd32 ((hru .x5 (by decide)).trans hdiv)
    (by rw [Nat.div_eq_of_lt hN, Nat.zero_mod]; exact hu11)
    (fun i hi => by rw [hlu]; exact hlimbs i (by omega))
  refine ⟨t, (hsu.trans hst).of_eq (by omega) (by omega), hpt, hr,
    hru.trans hreg (fun _ h => h) (fun _ h => h), fun a ha => (hmem a ha).trans (hmu a), fun i hi => ?_⟩
  rw [hl i hi]
  by_cases hn' : i < n
  · rw [if_pos hn']
  · have hpow : 2 ^ (32 * n) ≤ 2 ^ (32 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    have hiN := hN.trans_le hpow
    rw [if_neg hn', hlu, hlimbs i hi, suffixLimbDigit, suffixLimbDigit, Nat.div_eq_of_lt hiN,
      Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hiN)]

private theorem codeAt_suffixCall (i : Fin 43) (hu : suffixInLoop i.val = false) :
    CodeAt verifyImage (suffixPC (suffixGroupOffset i.val + 2)) [suffixCallWord i.val] := by
  have h := CodeAt.sub (codeAt_suffixGroup i hu) 2 1 (by
    simp only [suffixGroupCode, List.length_append, show (suffixDivisorCode i.val).length = 2 by rfl,
      List.length_cons, List.length_nil]
    omega)
  rw [← suffixPC_add]
  exact h

set_option exponentiation.threshold 1300 in
set_option maxHeartbeats 4000000 in
private theorem scan_links (i : Fin 43) :
    let p := suffixPC (suffixGroupOffset i.val + 2)
    let off := BitVec.ofNat 21 (suffixCallDelta i.val)
    decodeInstruction (suffixCallWord i.val) = some (.base (.JAL .x28 off)) ∧
    p + signExtend21 off = suffixPC 293 ∧
    p + 4#64 = suffixPC (suffixGroupOffset i.val + 3) ∧
    (p + 4#64) &&& ~~~1#64 = p + 4#64 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem scan_enter (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false)
    (hp : s.pc = suffixPC (suffixGroupOffset i.val + 2)) :
    let dst := suffixPC 293
    let link := suffixPC (suffixGroupOffset i.val + 3)
    Steps verifyImage s 1 1 ((s.setReg .x28 link).setPC dst) := by
  intro dst link
  let p := suffixPC (suffixGroupOffset i.val + 2)
  let off := BitVec.ofNat 21 (suffixCallDelta i.val)
  obtain ⟨hd, hto, hra, _⟩ := scan_links i
  have hf := (CodeAt.fetch_at (codeAt_suffixCall i hu) 0 _ rfl s (by simpa using hp)).trans hd
  have hs : ordinaryStep s (.base (.JAL .x28 off)) =
      some ((s.setReg .x28 (p + 4#64)).setPC (p + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, p]
  change p + signExtend21 off = dst at hto
  change p + 4#64 = link at hra
  rw [hto, hra] at hs
  exact Steps.step hf hs (Steps.refl _)

/-- The shared scan returns through its link register, wherever the call came from. -/
private theorem scan_return_to (s : MachineState) (dst : Word)
    (hp : s.pc = suffixPC 313) (hr : s.getReg .x28 = dst) (hmask : dst &&& ~~~1#64 = dst) :
    Steps verifyImage s 1 1 (s.setPC dst) := by
  have hc : CodeAt verifyImage (suffixPC 313) [0x000e0067#32] :=
    codeAt_suffixScanCut 20 1 (by decide)
  have hf : fetch verifyImage s = some (.base (.JALR .x0 .x28 0)) :=
    CodeAt.fetch_at hc 0 0x000e0067#32 rfl s (by simpa using hp)
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z, hr]
    exact congrArg s.setPC hmask
  exact Steps.step hf hs (Steps.refl _)

private theorem scan_return (s : MachineState) (i : Fin 43)
    (hp : s.pc = suffixPC 313)
    (hr : s.getReg .x28 = suffixPC (suffixGroupOffset i.val + 3)) :
    Steps verifyImage s 1 1 (s.setPC (suffixPC (suffixGroupOffset i.val + 3))) := by
  obtain ⟨_, _, h, hm⟩ := scan_links i
  exact scan_return_to s _ hp hr (by rwa [h] at hm)

/-- The offset of group `i`'s divisor from the base register x15. -/
private def suffixDivisorOff (i : Nat) : Word :=
  BitVec.ofNat 64 (RODATA_LO - 16 * (i + 1)) - 0xfff800#64

private def suffixDivisorResult (i : Nat) : Result :=
  let key : Addr := ⟨some (.reg .x15), suffixDivisorOff i⟩
  ⟨⟨((RegFile.init.set .x5 key.toE.ld).set .x31 (.c (BitVec.ofNat 64 (suffixLimbCounts.getD i 0 - 1)))), [],
     [.valid key 8]⟩,
   .c 0x1008#64, .fuel, 2, 2⟩

set_option exponentiation.threshold 1300 in
private theorem suffixDivisorRun (i : Fin 43) :
    symRun {} (suffixDivisorCode i.val) 0x1000#64 2 = some (suffixDivisorResult i.val) ∧
      allPcIndep (suffixDivisorCode i.val) = true := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem suffixDivisorCode_length (i : Nat) : (suffixDivisorCode i).length = 2 := rfl

private theorem suffixDivisorAddr : ∀ i : Fin 43,
    0xfff800#64 + suffixDivisorOff i.val = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 1)) := by
  decide +kernel

theorem suffix_load_divisor (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s)
    (h15 : s.getReg .x15 = 0xfff800#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = suffixPC (suffixGroupOffset i.val + 2) ∧
      t.getReg .x5 = BitVec.ofNat 64 (suffixDivisors.getD i.val 0) ∧
      t.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i.val 0 - 1) ∧
      RegsPreserved [.x5, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let pc := suffixPC (suffixGroupOffset i.val)
  have hc : CodeAt verifyImage pc (suffixDivisorCode i.val) := by
    have hs := CodeAt.sub (codeAt_suffixGroup i hu) 0 2 (by
      simp only [suffixGroupCode, List.length_append, suffixDivisorCode_length]; omega)
    rw [show (BitVec.ofNat 64 (4 * 0)) = 0#64 from rfl, BitVec.add_zero, List.drop_zero] at hs
    have he : (suffixGroupCode i.val).take 2 = suffixDivisorCode i.val := by
      unfold suffixGroupCode
      rw [List.append_assoc, List.take_append_of_le_length (by rw [suffixDivisorCode_length]),
        ← suffixDivisorCode_length, List.take_length]
    rwa [he] at hs
  have haddr : s.getReg .x15 + suffixDivisorOff i.val = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 1)) := by
    rw [h15]
    exact suffixDivisorAddr i
  have hlo : RODATA_LO = 0xfffa70 := rfl
  have hobl : (suffixDivisorResult i.val).obligs s := by
    change accessValid (s.getReg .x15 + suffixDivisorOff i.val) 8 = true
    rw [haddr]
    exact accessValid_of_align8 (by have := i.isLt; omega) (by have := i.isLt; unfold MEMORY_BYTES; omega)
  have hrun := suffixDivisorRun i
  have hst := symRun_reloc hrun.1 hrun.2 hc s hpc hobl
  have hnext : (0x1008#64 : Word) + (pc - 0x1000#64) = suffixPC (suffixGroupOffset i.val + 2) := by
    change 0x1008#64 + (pc - 0x1000#64) = VF_PC_unpack_sig +
      BitVec.ofNat 64 (4 * (suffixGroupOffset i.val + 2))
    rw [BitVec.add_comm (0x1008#64 : Word), BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-(0x1000#64 : Word) + 0x1008#64) = 8#64 by rfl]
    dsimp [pc]
    rw [BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
  let t := (suffixDivisorResult i.val).st.toState s (suffixPC (suffixGroupOffset i.val + 2))
  change Steps verifyImage s 2 2 ((suffixDivisorResult i.val).st.toState s (0x1008#64 + (pc - 0x1000#64))) at hst
  rw [hnext] at hst
  have h5 : t.getReg .x5 = s.getMem (s.getReg .x15 + suffixDivisorOff i.val) := by
    simp only [t, suffixDivisorResult, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval,
      Addr.toE, addC_eval]
  refine ⟨t, hst, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  rw [h5, haddr]
  exact hro.suffixDivisor i.val i.isLt

private theorem suffixDivisors_length : suffixDivisors.length = 43 := by decide +kernel

/-- Load the divisor from the linked read-only data, then execute this group's entire packed scan. -/
theorem suffix_group_scan (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (h15 : s.getReg .x15 = 0xfff800#64)
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let n := suffixLimbCounts.getD i.val 0
    let d := suffixDivisors.getD i.val 0
    ∃ t, Steps verifyImage s (10 + 6 * n + 2 * ((n + 1) / 2)) (10 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC (suffixGroupOffset i.val + 3) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / d) j) := by
  intro n d
  have hn : 1 ≤ n ∧ n ≤ 38 := by
    have hvalid : ∀ i : Fin 43, 1 ≤ suffixLimbCounts.getD i.val 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38 := by
      decide +kernel
    exact hvalid i
  have hd : 0 < d ∧ d < 2 ^ 32 := by
    apply suffixDivisors_bounds
    have hi : i.val < suffixDivisors.length := by rw [suffixDivisors_length]; exact i.isLt
    rw [show d = suffixDivisors[i.val] from (List.getElem_eq_getD (h := hi) 0).symm]
    exact List.getElem_mem hi
  obtain ⟨u, hsteps, hp, hdiv, h31, hreg, hmem⟩ := suffix_load_divisor s i hu hpc hro h15
  let link := suffixPC (suffixGroupOffset i.val + 3)
  let v := (u.setReg .x28 link).setPC (suffixPC 293)
  have he : Steps verifyImage u 1 1 v := scan_enter u i hu hp
  have hrv : RegsPreserved [.x28] u v := by
    intro r hr
    cases r <;> first | rfl | contradiction
  obtain ⟨w, hst, hpw, hrem, hregs, hm, hl⟩ := suffix_scan v n N d hn.1 hn.2 rfl
    ((hrv .x19 (by decide)).trans ((hreg .x19 (by decide)).trans hbase)) hd.1 hd.2
    ((hrv .x5 (by decide)).trans hdiv) ((hrv .x31 (by decide)).trans h31) hN (fun j hj => by
      change suffixLimb u j = _
      simpa only [suffixLimb, hmem] using hlimbs j hj)
  have hlk : w.getReg .x28 = link := (hregs .x28 (by decide)).trans rfl
  have hret := scan_return w i hpw hlk
  have hkeep : RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x31] s w :=
    (hreg.trans (c := [.x5, .x28, .x31]) hrv (by decide) (by decide)).trans hregs
      (by decide) (by decide)
  refine ⟨_, (((hsteps.trans he).trans hst).trans hret).of_eq (by omega) (by omega),
    rfl, hrem, ?_, ?_, hl⟩
  · intro r hr
    exact hkeep r hr
  · intro a ha
    exact (hm a ha).trans (hmem a)

/-- The installed limb count covers every value in the input range of its group. -/
theorem suffix_group_capacity (i : Fin 43) :
    suffixLimits.getD i.val 0 < 2 ^ (32 * suffixLimbCounts.getD i.val 0) := by
  fin_cases i <;> decide +kernel

abbrev VF_PC_unpack_canonical : Word := suffixPC 176

private theorem relPC (pc : Word) (n : Nat) :
    (0x1000#64 + BitVec.ofNat 64 n) + (pc - 0x1000#64) = pc + BitVec.ofNat 64 n := by
  rw [BitVec.add_comm (0x1000#64 : Word), BitVec.add_assoc, BitVec.add_comm (0x1000#64 : Word),
    BitVec.sub_add_cancel, BitVec.add_comm]

private theorem suffix_wire_limb (raw : Bytes 2753) (i : Nat) (hi : i < 38) :
    let w := suffixLoadWidth i
    ((raw.extractLsb' (20820 + 32 * i) w).zeroExtend 32) =
      BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20820 1204).toNat i) := by
  intro w
  have he : BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20820 1204).toNat i) =
      (raw.extractLsb' 20820 1204).extractLsb' (32 * i) 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [suffixLimbDigit, BitVec.toNat_ofNat, Nat.mod_mod, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [he]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hj,
    Bool.true_and, Nat.add_assoc]
  have hh : 32 * i + j < 1204 ↔ j < w := by
    unfold w suffixLoadWidth
    split_ifs <;> omega
  simp only [hh]

private def suffixCutCut (k n : Nat) : List (BitVec 32) := (suffixCutCode.drop k).take n

private theorem codeAt_suffixCutCut (k n : Nat) (h : k + n ≤ 16) :
    CodeAt verifyImage (suffixPC (16 + k)) (suffixCutCut k n) := by
  have hc := CodeAt.sub codeAt_suffixCut k n h
  rwa [suffixPC_add] at hc

shrincs_block suffixCutSetup := symRun {} (suffixCutCut 0 3) (suffixPC 16) 3
shrincs_block suffixCutBody := symRun {} (suffixCutCut 3 9) (suffixPC 19) 9
shrincs_block suffixCutTail := symRun {} (suffixCutCut 12 4) (suffixPC 28) 4

/-- A doubleword put together from two aligned words, read bit by bit. -/
private theorem cut_bit (lo hi : Word) (i : Nat) (h64 : i < 64) :
    ((lo >>> 20) ||| (hi <<< 44)).getLsbD i =
      if i < 44 then lo.getLsbD (20 + i) else hi.getLsbD (i - 44) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split_ifs with h
  · simp only [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · simp only [decide_eq_true h64, decide_eq_false h, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge lo _ (by omega : 64 ≤ 20 + i), Bool.false_or]

private theorem wire_bit (lo hi extra : Word) (i : Nat) (h : i < 128) :
    ((extra ++ hi) ++ lo).getLsbD i = if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) := by
  simp only [BitVec.getLsbD_append]
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

/-- Either half of a copied doubleword is the 32-bit wire field at its place. -/
private theorem cut_limb (lo hi extra : Word) (q : Nat) (hq : q < 2) :
    extractWord32 ((lo >>> 20) ||| (hi <<< 44)) q =
      (((extra ++ hi) ++ lo).extractLsb' (20 + 32 * q) 32).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rw [cut_bit lo hi _ (by omega), wire_bit lo hi extra _ (by omega)]
  have e1 : q * 32 + j < 44 ↔ 20 + 32 * q + j < 64 := by omega
  have e2 : 20 + (q * 32 + j) = 20 + 32 * q + j := by omega
  have e3 : q * 32 + j - 44 = 20 + 32 * q + j - 64 := by omega
  rw [e2, e3]
  simp only [e1]

/-- The last doubleword keeps 52 bits: a full limb and the final 20-bit limb. -/
private theorem cut_limb_last (lo hi extra : Word) (q : Nat) (hq : q < 2) :
    extractWord32 ((((lo >>> 20) ||| (hi <<< 44)) <<< 12) >>> 12) q =
      (((extra ++ hi) ++ lo).extractLsb' (20 + 32 * q) (32 - 12 * q)).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_shiftLeft, show 12 + (q * 32 + j) - 12 = q * 32 + j by omega,
    cut_bit lo hi _ (by omega), wire_bit lo hi extra _ (by omega)]
  have e1 : q * 32 + j < 44 ↔ 20 + 32 * q + j < 64 := by omega
  have e2 : 20 + (q * 32 + j) = 20 + 32 * q + j := by omega
  have e3 : q * 32 + j - 44 = 20 + 32 * q + j - 64 := by omega
  rw [e2, e3]
  by_cases h : j < 32 - 12 * q
  · simp only [decide_eq_true h, decide_eq_true (by omega : 12 + (q * 32 + j) < 64),
      decide_eq_false (by omega : ¬ 12 + (q * 32 + j) < 12), Bool.not_false, Bool.true_and, e1]
  · simp only [decide_eq_false h, decide_eq_false (by omega : ¬ 12 + (q * 32 + j) < 64), Bool.false_and]

private theorem suffix_cut_setup (s : MachineState) (hpc : s.pc = VF_PC_suffix)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = suffixPC 19 ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xa78 + 8 * 0) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * 0) ∧
      t.getReg .x7 = BitVec.ofNat 64 0x5098 ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixCutSetup.res.toState s
  have ht : Steps verifyImage s 3 3 t :=
    symRun_sound suffixCutSetup (codeAt_suffixCutCut 0 3 (by decide)) s hpc trivial
  have h5 : t.getReg .x5 = s.getReg .x8 + 1576#64 := rfl
  have h6 : t.getReg .x6 = s.getReg .x19 := rfl
  have h7 : t.getReg .x7 = s.getReg .x19 + 152#64 := rfl
  refine ⟨t, ht, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · rw [h5, hs]; rfl
  · rw [h6, hb]
  · rw [h7, hb]; rfl

/-- One pass of the copy loop: two loads, the shifted join and one store. -/
private theorem suffix_cut_body (s : MachineState) (k : Nat) (hk : k < 19)
    (hpc : s.pc = suffixPC 19)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0xa78 + 8 * k))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * k))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 0x5098) :
    ∃ t, Steps verifyImage s 9 9 t ∧
      t.pc = (if k = 18 then suffixPC 28 else suffixPC 19) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xa78 + 8 * (k + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * (k + 1)) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧
      ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (0x5000 + 8 * k) then
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * k)) >>> 20) |||
            (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (k + 1))) <<< 44)
        else s.getMem a := by
  have a0 : s.getReg .x5 + 0#64 = BitVec.ofNat 64 (0xa78 + 8 * k) := by
    rw [h5]; exact BitVec.add_zero _
  have a1 : s.getReg .x5 + 8#64 = BitVec.ofNat 64 (0xa78 + 8 * (k + 1)) := by
    rw [h5, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have b0 : s.getReg .x6 + 0#64 = BitVec.ofNat 64 (0x5000 + 8 * k) := by
    rw [h6]; exact BitVec.add_zero _
  have b1 : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (0x5000 + 8 * (k + 1)) := by
    rw [h6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have hv (j : Nat) (hj : j ≤ 19) : accessValid (BitVec.ofNat 64 (0xa78 + 8 * j)) 8 = true :=
    accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hvs : accessValid (BitVec.ofNat 64 (0x5000 + 8 * k)) 8 = true :=
    accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hobl : suffixCutBody.res.obligs s := by
    simp only [Result.obligs, suffixCutBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a0, a1, b0]
    exact ⟨hvs, hv (k + 1) (by omega), hv k (by omega)⟩
  let t := suffixCutBody.res.toState s
  have ht : Steps verifyImage s 9 9 t :=
    symRun_sound suffixCutBody (codeAt_suffixCutCut 3 9 (by decide)) s hpc hobl
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (0x5000 + 8 * k) then
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * k)) >>> 20) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (k + 1))) <<< 44)
      else s.getMem a := by
    intro a
    simp only [t, Result.toState_getMem, suffixCutBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
      a1, b0, show (20#64 : Word).toNat % 64 = 20 from rfl,
      show (44#64 : Word).toNat % 64 = 44 from rfl]
    rw [h5]
  have hpcv : t.pc = if k = 18 then suffixPC 28 else suffixPC 19 := by
    change (if (s.getReg .x6 + 8#64 != s.getReg .x7) = true then suffixPC 19 else suffixPC 28) = _
    rw [b1, h7]
    by_cases h18 : k = 18
    · rw [if_pos h18, h18]; rfl
    · rw [if_neg h18, if_pos]
      rw [bne_iff_ne]
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
      omega
  exact ⟨t, ht, hpcv, a1, b1, SymState.regsPreserved rfl s _, hmem⟩

/-- After the loop the last doubleword is cut to the 52 bits that belong to the suffix. -/
private theorem suffix_cut_tail (s : MachineState) (hpc : s.pc = suffixPC 28)
    (hb : s.getReg .x19 = 0x5000#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = suffixPC 32 ∧ RegsPreserved [.x28] s t ∧
      ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (0x5000 + 8 * 18) then
          (s.getMem (BitVec.ofNat 64 (0x5000 + 8 * 18)) <<< 12) >>> 12
        else s.getMem a := by
  have a18 : s.getReg .x19 + 144#64 = BitVec.ofNat 64 (0x5000 + 8 * 18) := by rw [hb]; rfl
  have hv : accessValid (BitVec.ofNat 64 (0x5000 + 8 * 18)) 8 = true :=
    accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hobl : suffixCutTail.res.obligs s := by
    simp only [Result.obligs, suffixCutTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a18]
    exact hv
  let t := suffixCutTail.res.toState s
  have ht : Steps verifyImage s 4 4 t :=
    symRun_sound suffixCutTail (codeAt_suffixCutCut 12 4 (by decide)) s hpc hobl
  refine ⟨t, ht, rfl, SymState.regsPreserved rfl s _, ?_⟩
  intro a
  simp only [t, Result.toState_getMem, suffixCutTail.res, memEval, Addr.eval, E.eval, BinOp.eval, a18,
    show (12#64 : Word).toNat % 64 = 12 from rfl]

private theorem keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2833 ≤ r.1) :
    readBuffer t 80 2753 = readBuffer s 80 2753 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2753))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

/-- The copy loop, pass by pass: the signature words stay in place and each finished
doubleword holds its two joined halves. -/
private theorem suffix_cut_aux (s : MachineState) (hpc : s.pc = suffixPC 19)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0xa78 + 8 * 0))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * 0))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 0x5098) :
    ∀ k ≤ 19, ∃ t, Steps verifyImage s (9 * k) (9 * k) t ∧
      t.pc = (if k = 19 then suffixPC 28 else suffixPC 19) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xa78 + 8 * k) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * k) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (0x5000 + 8 * i)) =
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * i)) >>> 20) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (i + 1))) <<< 44) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by rw [if_neg (by decide)]; exact hpc, h5, h6, fun _ _ => rfl,
      MemEqOutside.refl _ s, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hst, hp, h5u, h6u, hreg, hm, hl⟩ := ih (by omega)
    rw [if_neg (by omega)] at hp
    obtain ⟨t, hst', hp', h5t, h6t, hreg', hmem⟩ :=
      suffix_cut_body u k (by omega) hp h5u h6u ((hreg .x7 (by decide)).trans h7)
    have hsig (j : Nat) (hj : j ≤ 19) : u.getMem (BitVec.ofNat 64 (0xa78 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0xa78 + 8 * j)) := by
      apply hm
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      refine .inl ?_
      show (BitVec.ofNat 64 (0xa78 + 8 * j)).toNat < 0x5000
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hm' : MemEqOutside [(0x5000, 0x5098)] u t := by
      intro a ha
      have hout : a.toNat < 0x5000 ∨ 0x5098 ≤ a.toNat := ha _ List.mem_cons_self
      rw [hmem, if_neg]
      intro he
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, h5t, h6t,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), hm.trans hm', ?_⟩
    · rw [hp']
      by_cases h18 : k = 18
      · rw [if_pos h18, if_pos (by omega)]
      · rw [if_neg h18, if_neg (by omega)]
    · intro i hi
      rw [hmem]
      by_cases he : i = k
      · rw [he, if_pos rfl, hsig k (by omega), hsig (k + 1) (by omega)]
      · have hne : BitVec.ofNat 64 (0x5000 + 8 * i) ≠ BitVec.ofNat 64 (0x5000 + 8 * k) := by
          intro e
          have h' := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega
        rw [if_neg hne]
        exact hl i (by omega)

/-- The suffix scratch area is fully initialized, regardless of its prior contents. -/
theorem suffix_load_run (s : MachineState) (raw : Bytes 2753)
    (hpc : s.pc = VF_PC_suffix) (hraw : readBuffer s 80 2753 = raw)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    ∃ t, Steps verifyImage s 178 178 t ∧ t.pc = suffixPC 32 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧ MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j =
        BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat j) := by
  obtain ⟨u, hsu, hpu, h5, h6, h7, hru, hmu⟩ := suffix_cut_setup s hpc hs hb
  obtain ⟨v, hsv, hpv, -, -, hrv, hmv, hlv⟩ := suffix_cut_aux u hpu h5 h6 h7 19 le_rfl
  rw [if_pos rfl] at hpv
  have hbv : v.getReg .x19 = 0x5000#64 :=
    (hrv .x19 (by decide)).trans ((hru .x19 (by decide)).trans hb)
  obtain ⟨t, hst, hpt, hrt, hmt⟩ := suffix_cut_tail v hpv hbv
  have hmsv : MemEqOutside [(0x5000, 0x5098)] s v := by
    intro a ha
    exact (hmv a ha).trans (hmu a)
  have hmvt : MemEqOutside [(0x5000, 0x5098)] v t := by
    intro a ha
    have hout : a.toNat < 0x5000 ∨ 0x5098 ≤ a.toNat := ha _ List.mem_cons_self
    rw [hmt, if_neg]
    intro he
    rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
    omega
  refine ⟨t, ((hsu.trans hsv).trans hst).of_eq (by decide) (by decide), hpt, ?_, hmsv.trans hmvt, ?_⟩
  · exact (hru.trans (c := [.x5, .x6, .x7, .x28, .x29]) hrv (by decide) (by decide)).trans hrt
      (fun _ h => h) (by decide)
  · intro j hj
    have hD (i : Nat) (hi : i < 19) : v.getMem (BitVec.ofNat 64 (0x5000 + 8 * i)) =
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * i)) >>> 20) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (i + 1))) <<< 44) := by
      rw [hlv i hi, hmu, hmu]
    have hoff : (20820 + 32 * j) / 64 = 325 + j / 2 := by omega
    have hmod : (20820 + 32 * j) % 64 = 20 + 32 * (j % 2) := by omega
    have hw1 : (20820 + 32 * j) % 64 + suffixLoadWidth j ≤ 192 := by
      unfold suffixLoadWidth; split_ifs <;> omega
    have hw2 : 20820 + 32 * j + suffixLoadWidth j ≤ 8 * 2753 := by
      unfold suffixLoadWidth; split_ifs <;> omega
    have hwire : ((s.getMem (BitVec.ofNat 64 (80 + 8 * ((20820 + 32 * j) / 64 + 2))) ++
          s.getMem (BitVec.ofNat 64 (80 + 8 * ((20820 + 32 * j) / 64 + 1)))) ++
          s.getMem (BitVec.ofNat 64 (80 + 8 * ((20820 + 32 * j) / 64 + 0)))).extractLsb'
          ((20820 + 32 * j) % 64) (suffixLoadWidth j) =
        raw.extractLsb' (20820 + 32 * j) (suffixLoadWidth j) :=
      sig_window hraw (20820 + 32 * j) (suffixLoadWidth j) hw1 hw2
    rw [hoff, hmod, show 80 + 8 * (325 + j / 2 + 0) = 0xa78 + 8 * (j / 2) by omega,
      show 80 + 8 * (325 + j / 2 + 1) = 0xa78 + 8 * (j / 2 + 1) by omega] at hwire
    have hlimb : (raw.extractLsb' (20820 + 32 * j) (suffixLoadWidth j)).zeroExtend 32 =
        BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20820 1204).toNat j) :=
      suffix_wire_limb raw j hj
    change extractWord32 (t.getMem (BitVec.ofNat 64 (0x5000 + 8 * (j / 2)))) (j % 2) =
      BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20820 1204).toNat j)
    rw [← hlimb, ← hwire, hmt]
    by_cases h18 : j / 2 = 18
    · rw [show suffixLoadWidth j = 32 - 12 * (j % 2) by unfold suffixLoadWidth; split_ifs <;> omega,
        h18, if_pos rfl, hD 18 (by decide)]
      exact cut_limb_last _ _ _ _ (by omega)
    · have hne : BitVec.ofNat 64 (0x5000 + 8 * (j / 2)) ≠ BitVec.ofNat 64 (0x5000 + 8 * 18) := by
        intro e
        have h' := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
        omega
      rw [if_neg hne, hD (j / 2) (by omega),
        show suffixLoadWidth j = 32 by unfold suffixLoadWidth; split_ifs <;> omega]
      exact cut_limb _ _ _ _ (by omega)

private def digitRadices : List Nat := [1, 3, 5, 8, 9, 15, 27, 78, 81, 94, 135, 143, 612]

def suffixDigitAddr (i : Nat) : Nat := 0x4000 + 8 * i

private theorem codeAt_append {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt verifyImage pc (a ++ b)) :
    CodeAt verifyImage pc a ∧ CodeAt verifyImage (pc + BitVec.ofNat 64 (4 * a.length)) b := by
  constructor
  · have h' := CodeAt.sub h 0 a.length (by simp)
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.drop_zero,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length] using h'
  · have h' := CodeAt.sub h a.length b.length (by simp)
    have hdrop : (a ++ b).drop a.length = b := by simp
    simpa only [hdrop, List.take_length] using h'

/-- The suffix digits are stored as aligned doublewords in codec order. -/
def SuffixDigitsAt (s : MachineState) (start : Nat) (digits : List Nat) : Prop :=
  ∀ j < digits.length, s.getMem (BitVec.ofNat 64 (suffixDigitAddr (start + j))) =
    BitVec.ofNat 64 (digits.getD j 0)

private def suffixInitCut (k n : Nat) : List (BitVec 32) := (suffixInitCode.drop k).take n

private theorem codeAt_suffixInitCut (k n : Nat) (h : k + n ≤ 10) :
    CodeAt verifyImage (suffixPC (32 + k)) (suffixInitCut k n) := by
  have hc := CodeAt.sub codeAt_suffixInit k n h
  rwa [suffixPC_add] at hc

shrincs_block suffixInitBlock := symRun {} (suffixInitCut 0 4) (suffixPC 32) 4
shrincs_block suffixDigitLi := symRun {} (suffixInitCut 4 1) (suffixPC 36) 1
shrincs_block suffixDigitAny := symRun {} (suffixInitCut 5 5) (suffixPC 37) 5

/-- The four instructions before the first group set the two base registers and the digit pointer. -/
private theorem suffix_init (s : MachineState) (hpc : s.pc = suffixPC 32) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = suffixPC 42 ∧
      t.getReg .x14 = suffixPC 36 ∧ t.getReg .x15 = 0xfff800#64 ∧ t.getReg .x30 = s.getReg .x9 ∧
      RegsPreserved [.x14, .x15, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixInitBlock.res.toState s
  have ht : Steps verifyImage s 4 4 t :=
    symRun_sound suffixInitBlock (codeAt_suffixInitCut 0 4 (by decide)) s hpc trivial
  exact ⟨t, ht, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem suffix_digit_li (s : MachineState) (hpc : s.pc = suffixPC 36) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = suffixPC 37 ∧ t.getReg .x5 = BitVec.ofNat 64 135 ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixDigitLi.res.toState s
  have ht : Steps verifyImage s 1 1 t :=
    symRun_sound suffixDigitLi (codeAt_suffixInitCut 4 1 (by decide)) s hpc trivial
  exact ⟨t, ht, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem digit_entries :
    (suffixPC 36 + signExtend12 0) &&& ~~~1#64 = suffixPC 36 ∧
    (suffixPC 36 + signExtend12 4) &&& ~~~1#64 = suffixPC 37 := by decide +kernel

private theorem suffixPC_even : ∀ k : Fin 512,
    suffixPC k.val &&& 18446744073709551614#64 = suffixPC k.val := by decide +kernel

/-- The digit routine entered with a radix in x5: one digit of the remainder is split off, stored
through x30, and control returns through x28. -/
private theorem suffix_digit_routine (s : MachineState) (r N j : Nat) (hr : 0 < r) (hr64 : r < 2 ^ 64)
    (hN : N < 2 ^ 64) (hj : j < 179) (ret : Word)
    (hret : ret &&& 18446744073709551614#64 = ret)
    (hpc : s.pc = suffixPC 37) (h5 : s.getReg .x5 = BitVec.ofNat 64 r)
    (hv : s.getReg .x11 = BitVec.ofNat 64 N) (h28 : s.getReg .x28 = ret)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s 5 11 t ∧ t.pc = ret ∧
      t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x6, .x11, .x30] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r)
        else s.getMem a := by
  have k0 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (suffixDigitAddr j) := by
    rw [BitVec.add_zero, h30]
  have hobl : suffixDigitAny.res.obligs s := by
    simp only [Result.obligs, suffixDigitAny.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k0]
    exact accessValid_of_align8 (by unfold suffixDigitAddr; omega) (by unfold MEMORY_BYTES suffixDigitAddr; omega)
  let t := suffixDigitAny.res.toState s
  have ht : Steps verifyImage s 5 11 t :=
    symRun_sound suffixDigitAny (codeAt_suffixInitCut 5 5 (by decide)) s hpc hobl
  have hd : rv64_divu (s.getReg .x11) (s.getReg .x5) = BitVec.ofNat 64 (N / r) := by
    rw [hv, h5, rv64_divu_ofNat _ _ hN hr hr64]
  have hm : rv64_remu (s.getReg .x11) (s.getReg .x5) = BitVec.ofNat 64 (N % r) := by
    rw [hv, h5, rv64_remu_ofNat _ _ hN hr hr64]
  have h11 : t.getReg .x11 = BitVec.ofNat 64 (N / r) := hd
  refine ⟨t, ht, ?_, h11, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · change s.getReg .x28 &&& 18446744073709551614#64 = ret
    rw [h28]
    exact hret
  · change s.getReg .x30 + 8#64 = _
    rw [h30, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    rfl
  · intro a
    simp only [t, Result.toState_getMem, suffixDigitAny.res, memEval, Addr.eval, E.eval, BinOp.eval, k0, hm]

/-- A call through x14 links in x28 and enters the digit routine at the given offset. -/
private theorem digit_call_step (s : MachineState) (pc : Word) (w : BitVec 32) (off : BitVec 12)
    (hdec : decodeInstruction w = some (.base (.JALR .x28 .x14 off)))
    (hc : CodeAt verifyImage pc [w]) (hp : s.pc = pc) :
    Steps verifyImage s 1 1
      ((s.setReg .x28 (pc + 4#64)).setPC ((s.getReg .x14 + signExtend12 off) &&& ~~~1#64)) := by
  have hf : fetch verifyImage s = some (.base (.JALR .x28 .x14 off)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans hdec
  have hs : ordinaryStep s (.base (.JALR .x28 .x14 off)) =
      some ((s.setReg .x28 (pc + 4#64)).setPC ((s.getReg .x14 + signExtend12 off) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]
  exact Steps.step hf hs (Steps.refl _)

private def loadRadixResult (r : Nat) : Result :=
  ⟨⟨RegFile.init.set .x5 (.c (BitVec.ofNat 64 r)), [], []⟩, .c 0x1004#64, .fuel, 1, 1⟩

private theorem loadRadixRun (r : Nat) (hr : r ∈ digitRadices) :
    symRun {} [BitVec.ofNat 32 (r * 2 ^ 20 + 0x293)] 0x1000#64 1 = some (loadRadixResult r) ∧
      allPcIndep [BitVec.ofNat 32 (r * 2 ^ 20 + 0x293)] = true := by
  simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

/-- One digit: the call for radix `r` at code offset `k`, the routine, and the return. -/
private theorem suffix_digit (s : MachineState) (k r N j : Nat) (hk : k < 500)
    (hr : r ∈ digitRadices) (hN : N < 2 ^ 64) (hj : j < 179)
    (hc : CodeAt verifyImage (suffixPC k) (suffixDigitCall r)) (hp : s.pc = suffixPC k)
    (h14 : s.getReg .x14 = suffixPC 36) (hv : s.getReg .x11 = BitVec.ofNat 64 N)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s 7 13 t ∧ t.pc = suffixPC (k + (suffixDigitCall r).length) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x28, .x30] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r)
        else s.getMem a := by
  have hr' : 0 < r ∧ r < 2 ^ 64 := by
    simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  by_cases h135 : r = 135
  · -- the entry that loads the radix 135 itself
    have hcode : suffixDigitCall r = [0x00070e67#32] := by rw [suffixDigitCall, if_pos h135]
    rw [hcode] at hc ⊢
    have hcall := digit_call_step s (suffixPC k) 0x00070e67#32 0 rfl hc hp
    rw [h14, digit_entries.1] at hcall
    let u := (s.setReg .x28 (suffixPC k + 4#64)).setPC (suffixPC 36)
    have hru : RegsPreserved [.x28] s u := by
      intro x hx
      cases x <;> first | rfl | contradiction
    obtain ⟨v, hsv, hpv, v5, hrv, hmv⟩ := suffix_digit_li u rfl
    have hlink : v.getReg .x28 = suffixPC (k + 1) := by
      rw [hrv .x28 (by decide)]
      change suffixPC k + 4#64 = _
      rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, suffixPC_add]
    obtain ⟨t, hst, hpt, t11, t30, hrt, hmt⟩ := suffix_digit_routine v r N j hr'.1 hr'.2 hN hj
      (suffixPC (k + 1)) (suffixPC_even ⟨k + 1, by omega⟩) hpv (by rw [h135]; exact v5)
      ((hrv .x11 (by decide)).trans ((hru .x11 (by decide)).trans hv)) hlink
      ((hrv .x30 (by decide)).trans ((hru .x30 (by decide)).trans h30))
    refine ⟨t, ((hcall.trans hsv).trans hst).of_eq rfl rfl, hpt, t11, t30,
      (hru.trans (c := [.x5, .x28]) hrv (by decide) (by decide)).trans hrt (by decide) (by decide), ?_⟩
    intro a
    rw [hmt a, hmv a]
    rfl
  · -- any other radix is loaded by the caller
    have hcode : suffixDigitCall r = [BitVec.ofNat 32 (r * 2 ^ 20 + 0x293)] ++ [0x00470e67#32] := by
      rw [suffixDigitCall, if_neg h135]
      rfl
    rw [hcode] at hc ⊢
    have hca := codeAt_append hc
    have hrun := loadRadixRun r hr
    have hsu := symRun_reloc hrun.1 hrun.2 hca.1 s hp (show (loadRadixResult r).obligs s from trivial)
    change Steps verifyImage s 1 1 ((loadRadixResult r).st.toState s ((0x1000#64 + 4#64) +
      (suffixPC k - 0x1000#64))) at hsu
    rw [relPC (suffixPC k) 4] at hsu
    let u := (loadRadixResult r).st.toState s (suffixPC k + 4#64)
    have hru : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
    have hpu : u.pc = suffixPC (k + 1) := by
      change suffixPC k + 4#64 = _
      rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, suffixPC_add]
    have hcb : CodeAt verifyImage (suffixPC (k + 1)) [0x00470e67#32] := by
      have h := hca.2
      rwa [suffixPC_add] at h
    have hcall := digit_call_step u (suffixPC (k + 1)) 0x00470e67#32 4 rfl hcb hpu
    rw [(hru .x14 (by decide)).trans h14, digit_entries.2] at hcall
    let v := (u.setReg .x28 (suffixPC (k + 1) + 4#64)).setPC (suffixPC 37)
    have hrv : RegsPreserved [.x28] u v := by
      intro x hx
      cases x <;> first | rfl | contradiction
    have hlink : v.getReg .x28 = suffixPC (k + 2) := by
      change suffixPC (k + 1) + 4#64 = _
      rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, suffixPC_add]
    obtain ⟨t, hst, hpt, t11, t30, hrt, hmt⟩ := suffix_digit_routine v r N j hr'.1 hr'.2 hN hj
      (suffixPC (k + 2)) (suffixPC_even ⟨k + 2, by omega⟩) rfl
      ((hrv .x5 (by decide)).trans rfl)
      ((hrv .x11 (by decide)).trans ((hru .x11 (by decide)).trans hv)) hlink
      ((hrv .x30 (by decide)).trans ((hru .x30 (by decide)).trans h30))
    refine ⟨t, ((hsu.trans hcall).trans hst).of_eq rfl rfl, hpt, t11, t30,
      (hru.trans (c := [.x5, .x28]) hrv (by decide) (by decide)).trans hrt (by decide) (by decide), ?_⟩
    intro a
    rw [hmt a]
    rfl

/-- The calls of a group split its remainder into digits and store them in wire order. -/
private theorem suffix_digits (rs : List Nat) :
    ∀ (s : MachineState) (k i N : Nat), i + rs.length ≤ 179 →
    k + (suffixDigitCode rs).length < 500 →
    (∀ r ∈ rs, r ∈ digitRadices) → N < 2 ^ 64 →
    CodeAt verifyImage (suffixPC k) (suffixDigitCode rs) → s.pc = suffixPC k →
    s.getReg .x14 = suffixPC 36 → s.getReg .x11 = BitVec.ofNat 64 N →
    s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr i) →
    ∃ t, Steps verifyImage s (7 * rs.length) (13 * rs.length) t ∧
      t.pc = suffixPC (k + (suffixDigitCode rs).length) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (i + rs.length)) ∧
      RegsPreserved [.x5, .x6, .x11, .x28, .x30] s t ∧
      MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + rs.length))] s t ∧
      SuffixDigitsAt t i (decode rs N) := by
  induction rs with
  | nil =>
    intro s k i N _ _ _ _ _ hp _ _ h30
    refine ⟨s, Steps.refl s, hp, h30, fun _ _ => rfl, MemEqOutside.refl _ s, ?_⟩
    intro j hj
    simp only [decode_nil, List.length_nil] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons r rs ih =>
    intro s k i N hi hk hrs hN hc hp h14 hn h30
    have hlen : (suffixDigitCode (r :: rs)).length =
        (suffixDigitCall r).length + (suffixDigitCode rs).length := by
      simp only [suffixDigitCode, List.length_append]
    have hi' : i + 1 + rs.length ≤ 179 := by
      simp only [List.length_cons] at hi
      omega
    rw [hlen] at hk
    change CodeAt verifyImage (suffixPC k) (suffixDigitCall r ++ suffixDigitCode rs) at hc
    have hca := codeAt_append hc
    obtain ⟨u, hst, hpu, hq, h30u, hreg, hmem⟩ := suffix_digit s k r N i (by omega)
      (hrs r List.mem_cons_self) hN (by omega) hca.1 hp h14 hn h30
    have hcb : CodeAt verifyImage (suffixPC (k + (suffixDigitCall r).length)) (suffixDigitCode rs) := by
      have h := hca.2
      rwa [suffixPC_add] at h
    obtain ⟨t, hst', hpt, h30t, hreg', hmem', hd⟩ := ih u (k + (suffixDigitCall r).length) (i + 1) (N / r) hi'
      (by omega) (fun d hd => hrs d (List.mem_cons_of_mem _ hd))
      ((Nat.div_le_self _ _).trans_lt hN) hcb hpu ((hreg .x14 (by decide)).trans h14) hq h30u
    have hend : i + (r :: rs).length = i + 1 + rs.length := by
      simp only [List.length_cons]
      omega
    refine ⟨t, (hst.trans hst').of_eq (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega), ?_, ?_,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · rw [hpt, hlen, Nat.add_assoc]
    · rw [h30t, hend]
    · intro a ha
      have hh : a.toNat < suffixDigitAddr i ∨ suffixDigitAddr (i + (r :: rs).length) ≤ a.toNat :=
        ha _ List.mem_cons_self
      rw [hend] at hh
      have hne : a ≠ BitVec.ofNat 64 (suffixDigitAddr i) := by
        intro e
        rw [e, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at hh
        unfold suffixDigitAddr at hh
        omega
      rw [hmem' a (by
        intro rg hrg
        simp only [List.mem_singleton] at hrg
        subst rg
        show a.toNat < suffixDigitAddr (i + 1) ∨ suffixDigitAddr (i + 1 + rs.length) ≤ a.toNat
        unfold suffixDigitAddr at hh ⊢
        omega), hmem, if_neg hne]
    · intro j hj
      rw [decode_cons] at hj ⊢
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        have he : (BitVec.ofNat 64 (suffixDigitAddr i)).toNat = suffixDigitAddr i :=
          bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)
        rw [hmem' _ (by
          simp only [List.mem_singleton, forall_eq, he]
          left
          unfold suffixDigitAddr
          omega), hmem, if_pos rfl]
      | succ j =>
        rw [List.length_cons] at hj
        rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact hd j (by omega)

private theorem suffixGroupShape (i : Fin 43) :
    let rs := suffixGroups.getD i.val []
    rs ≠ [] ∧ rs.prod = suffixDivisors.getD i.val 0 ∧ 0 < rs.prod ∧ rs.prod < 2 ^ 32 ∧
      suffixDigitStart i.val + rs.length ≤ 179 ∧ rs.all (digitRadices.contains ·) = true ∧
      suffixDigitStart (i.val + 1) = suffixDigitStart i.val + rs.length := by
  fin_cases i <;> decide +kernel

/-- After the grouped division, this is the code that stores the digits of its remainder. -/
theorem codeAt_suffixDigits (i : Fin 43) (hu : suffixInLoop i.val = false) :
    CodeAt verifyImage (suffixPC (suffixGroupOffset i.val + 3))
      (suffixDigitCode (suffixGroups.getD i.val [])) := by
  have hc := (codeAt_append (codeAt_suffixGroup i hu)).2
  rw [← suffixPC_add]
  exact hc

/-- An unrolled group's instruction count includes its call, the shared scan and the return,
and seven instructions per digit. -/
def suffixPlainSteps (i : Nat) : Nat :=
  10 + 6 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    7 * (suffixGroups.getD i []).length

def suffixPlainCycles (i : Nat) : Nat :=
  10 + 12 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    13 * (suffixGroups.getD i []).length

private theorem suffixGroupOffset_small : ∀ k : Fin 44, suffixGroupOffset k.val < 500 := by
  decide +kernel

/-- A full group updates the packed quotient and writes exactly its contiguous run of digits. -/
theorem suffix_group (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64)
    (h14 : s.getReg .x14 = suffixPC 36) (h15 : s.getReg .x15 = 0xfff800#64)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)))
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixPlainSteps i.val) (suffixPlainCycles i.val) t ∧
      t.pc = suffixPC (suffixGroupOffset (i.val + 1)) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x30, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart (i.val + 1))) := by
  intro rs j
  obtain ⟨hne, hprod, hpos, h32, hlen, hrs, hnext⟩ := suffixGroupShape i
  obtain ⟨u, hst, hp, hrem, hreg, hm, hl⟩ := suffix_group_scan s i hu N hpc hro hbase h15 hN hlimbs
  have hr : ∀ r ∈ rs, r ∈ digitRadices := by
    intro r hr
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hrs r hr)
  change j + rs.length ≤ 179 at hlen
  rw [← hprod] at hrem hl
  have hoff : suffixGroupOffset (i.val + 1) = suffixGroupOffset i.val + 3 + (suffixDigitCode rs).length := by
    rw [suffixGroupOffset_next, suffixSlotCode_plain i.val hu]
    simp only [suffixGroupCode, List.length_append, show (suffixDivisorCode i.val).length = 2 from rfl,
      List.length_cons, List.length_nil, rs]
    all_goals omega
  have hbound : suffixGroupOffset i.val + 3 + (suffixDigitCode rs).length < 500 := by
    rw [← hoff]
    exact suffixGroupOffset_small ⟨i.val + 1, by omega⟩
  obtain ⟨t, hst', hp', h30', hreg', hm', hd⟩ := suffix_digits rs u (suffixGroupOffset i.val + 3) j
    (N % rs.prod) hlen hbound hr ((Nat.mod_lt _ hpos).trans (h32.trans (by decide)))
    (codeAt_suffixDigits i hu) hp ((hreg .x14 (by decide)).trans h14) hrem
    ((hreg .x30 (by decide)).trans h30)
  refine ⟨t, (hst.trans hst').of_eq rfl rfl, ?_, hreg.trans hreg' (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩
  · rw [hp', hoff]
  · intro a ha
    rw [hm' a (fun x hx => ha x (List.mem_cons_of_mem _ hx)), hm a (fun x hx => ha x (by
      simp only [List.mem_singleton] at hx
      subst x
      exact List.mem_cons_self))]
  · intro k hk
    have e : (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))).toNat = 0x5000 + 8 * (k / 2) :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [suffixLimb, hm' _ (by
      simp only [List.mem_singleton, forall_eq, e]
      right
      unfold suffixDigitAddr
      omega)]
    exact hl k hk
  · simpa only [decode_mod_product] using hd
  · rw [h30', hnext]

/-! ### The loop over the 32 groups that divide by 135^4 -/

/-- Bit `k` is set when group `k + 3` enters the scan where group `k + 2` did. -/
def suffixLoopMask : Nat := 0x4020201

def suffixLoopAdv (i : Nat) : Nat := if suffixLoopMask / 2 ^ (i - 2) % 2 = 1 then 0 else 1

/-- Where the machine stands before group `i`: at its own code, or at the head of the loop. -/
def suffixGroupPos (i : Nat) : Nat :=
  if suffixInLoop i && decide (i ≠ 2) then 79 else suffixGroupOffset i

private theorem suffixLoopShape (i : Fin 43) (h : suffixInLoop i.val = true) :
    suffixGroups.getD i.val [] = [135, 135, 135, 135] ∧ suffixDivisors.getD i.val 0 = 332150625 ∧
      suffixDigitStart i.val = 4 * i.val + 3 ∧ suffixDigitStart (i.val + 1) = 4 * i.val + 7 ∧
      suffixLimbCounts.getD (i.val + 1) 0 + suffixLoopAdv i.val = suffixLimbCounts.getD i.val 0 ∧
      (1 ≤ suffixLimbCounts.getD (i.val + 1) 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38) ∧
      suffixGroupPos i.val = (if i.val = 2 then 70 else 79) ∧
      suffixGroupPos (i.val + 1) = (if i.val = 33 then 96 else 79) := by
  revert h
  fin_cases i <;> decide +kernel

private theorem suffixPlainPos (i : Fin 43) (h : suffixInLoop i.val = false) :
    suffixGroupPos i.val = suffixGroupOffset i.val ∧
      suffixGroupPos (i.val + 1) = suffixGroupOffset (i.val + 1) ∧
      (suffixInLoop (i.val + 1) = true → i.val + 1 = 2) := by
  revert h
  fin_cases i <;> decide +kernel

private def suffixLoopCut (k n : Nat) : List (BitVec 32) := (suffixLoopCode.drop k).take n

private theorem codeAt_suffixLoopCut (k n : Nat) (h : k + n ≤ 26) :
    CodeAt verifyImage (suffixPC (70 + k)) (suffixLoopCut k n) := by
  have hc := CodeAt.sub codeAt_suffixLoop k n h
  rwa [suffixPC_add] at hc

shrincs_block suffixLoopSetup := symRun {} (suffixLoopCut 0 9) (suffixPC 70) 9
shrincs_block suffixLoopCall := symRun {} (suffixLoopCut 9 1) (suffixPC 79) 1
shrincs_block suffixLoopDigits := symRun {} (suffixLoopCut 10 14) (suffixPC 80) 14
shrincs_block suffixLoopStep := symRun {} (suffixLoopCut 24 1) (suffixPC 94) 1
shrincs_block suffixLoopBack := symRun {} (suffixLoopCut 25 1) (suffixPC 95) 1

private theorem suffix_loop_setup (s : MachineState) (hpc : s.pc = suffixPC 70) (hro : RodataAt s)
    (hdigits : s.getReg .x9 = 0x4000#64) :
    ∃ t, Steps verifyImage s 9 9 t ∧ t.pc = suffixPC 79 ∧
      t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 suffixLoopMask ∧
      t.getReg .x31 = BitVec.ofNat 64 35 ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr 11) ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) ∧
      RegsPreserved [.x5, .x12, .x13, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixLoopSetup.res.toState s
  have ht : Steps verifyImage s 9 9 t :=
    symRun_sound suffixLoopSetup (codeAt_suffixLoopCut 0 9 (by decide)) s hpc trivial
  have h30 : t.getReg .x30 = s.getReg .x9 + 88#64 := rfl
  have h13 : t.getReg .x13 = s.getReg .x9 + 1112#64 := rfl
  refine ⟨t, ht, rfl, hro.suffixDivisor 2 (by decide), rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · rw [h30, hdigits]; rfl
  · rw [h13, hdigits]; rfl

private theorem bv_and_one (m : Nat) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m &&& 1#64 = BitVec.ofNat 64 (m % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm, show (1#64 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]

private theorem bv_shr_one (m : Nat) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m >>> 1 = BitVec.ofNat 64 (m / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hm, bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]

/-- The loop body after the scan: three splits by 135, four stores, and the mask shift. -/
private theorem suffix_loop_digits (s : MachineState) (j r m : Nat) (hj : j + 4 ≤ 179)
    (hr : r < 332150625) (hm : m < 2 ^ 64)
    (hpc : s.pc = suffixPC 80) (hv : s.getReg .x11 = BitVec.ofNat 64 r)
    (h29 : s.getReg .x29 = 135#64) (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 m) :
    ∃ t, Steps verifyImage s 14 32 t ∧
      t.pc = (if m % 2 = 1 then suffixPC 95 else suffixPC 94) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 4)) ∧
      t.getReg .x12 = BitVec.ofNat 64 (m / 2) ∧
      RegsPreserved [.x6, .x11, .x12, .x30] s t ∧
      MemEqOutside [(suffixDigitAddr j, suffixDigitAddr (j + 4))] s t ∧
      SuffixDigitsAt t j (decode [135, 135, 135, 135] r) := by
  have hr64 : r < 2 ^ 64 := by omega
  have key (k : Nat) (hk : k < 5) :
      s.getReg .x30 + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (suffixDigitAddr (j + k)) := by
    rw [h30, bv_ofNat_add]; congr 1; unfold suffixDigitAddr; omega
  have k0 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (suffixDigitAddr j) := key 0 (by decide)
  have k1 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) := key 1 (by decide)
  have k2 : s.getReg .x30 + 16#64 = BitVec.ofNat 64 (suffixDigitAddr (j + 2)) := key 2 (by decide)
  have k3 : s.getReg .x30 + 24#64 = BitVec.ofNat 64 (suffixDigitAddr (j + 3)) := key 3 (by decide)
  have hval (k : Nat) (hk : k < 4) :
      accessValid (BitVec.ofNat 64 (suffixDigitAddr (j + k))) 8 = true :=
    accessValid_of_align8 (by unfold suffixDigitAddr; omega) (by unfold MEMORY_BYTES suffixDigitAddr; omega)
  have hobl : suffixLoopDigits.res.obligs s := by
    simp only [Result.obligs, suffixLoopDigits.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k0, k1, k2, k3]
    exact ⟨hval 3 (by decide), hval 2 (by decide), hval 1 (by decide), hval 0 (by decide)⟩
  have h135 : s.getReg .x29 = BitVec.ofNat 64 135 := h29
  have d1 : rv64_divu (s.getReg .x11) (s.getReg .x29) = BitVec.ofNat 64 (r / 135) := by
    rw [hv, h135, rv64_divu_ofNat _ _ hr64 (by decide) (by decide)]
  have d2 : rv64_divu (BitVec.ofNat 64 (r / 135)) (s.getReg .x29) = BitVec.ofNat 64 (r / 135 / 135) := by
    rw [h135, rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)]
  have d3 : rv64_divu (BitVec.ofNat 64 (r / 135 / 135)) (s.getReg .x29) =
      BitVec.ofNat 64 (r / 135 / 135 / 135) := by
    rw [h135, rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)]
  have m0 : rv64_remu (s.getReg .x11) (s.getReg .x29) = BitVec.ofNat 64 (r % 135) := by
    rw [hv, h135, rv64_remu_ofNat _ _ hr64 (by decide) (by decide)]
  have m1 : rv64_remu (BitVec.ofNat 64 (r / 135)) (s.getReg .x29) = BitVec.ofNat 64 (r / 135 % 135) := by
    rw [h135, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)]
  have m2 : rv64_remu (BitVec.ofNat 64 (r / 135 / 135)) (s.getReg .x29) =
      BitVec.ofNat 64 (r / 135 / 135 % 135) := by
    rw [h135, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)]
  let t := suffixLoopDigits.res.toState s
  have ht : Steps verifyImage s 14 32 t :=
    symRun_sound suffixLoopDigits (codeAt_suffixLoopCut 10 14 (by decide)) s hpc hobl
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (suffixDigitAddr (j + 3)) then BitVec.ofNat 64 (r / 135 / 135 / 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 2)) then BitVec.ofNat 64 (r / 135 / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) then BitVec.ofNat 64 (r / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (r % 135)
      else s.getMem a := by
    intro a
    simp only [t, Result.toState_getMem, suffixLoopDigits.res, memEval, Addr.eval, E.eval, BinOp.eval,
      k0, k1, k2, k3, d1, d2, d3, m0, m1, m2]
  have hpcv : t.pc = if m % 2 = 1 then suffixPC 95 else suffixPC 94 := by
    change (if (s.getReg .x12 &&& 1#64 != 0#64) = true then suffixPC 95 else suffixPC 94) = _
    rw [h12, bv_and_one m hm]
    by_cases hb : m % 2 = 1
    · rw [if_pos hb, hb]; rfl
    · have h0 : m % 2 = 0 := by omega
      rw [if_neg hb, h0]; rfl
  have h30' : t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 4)) := key 4 (by decide)
  have h12' : t.getReg .x12 = BitVec.ofNat 64 (m / 2) := by
    change s.getReg .x12 >>> 1 = _
    rw [h12]; exact bv_shr_one m hm
  refine ⟨t, ht, hpcv, h30', h12', SymState.regsPreserved rfl s _, ?_, ?_⟩
  · intro a ha
    have h : a.toNat < suffixDigitAddr j ∨ suffixDigitAddr (j + 4) ≤ a.toNat := ha _ List.mem_cons_self
    have hout (k : Nat) (hk : k < 4) : a ≠ BitVec.ofNat 64 (suffixDigitAddr (j + k)) := by
      intro e
      rw [e, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at h
      unfold suffixDigitAddr at h
      omega
    have hout0 : a ≠ BitVec.ofNat 64 (suffixDigitAddr j) := hout 0 (by decide)
    rw [hmem, if_neg (hout 3 (by decide)), if_neg (hout 2 (by decide)), if_neg (hout 1 (by decide)),
      if_neg hout0]
  · intro k hk
    have hk4 : k < 4 := by simpa using hk
    have hne (x y : Nat) (hx : x < 179) (hy : y < 179) (h : x ≠ y) :
        BitVec.ofNat 64 (suffixDigitAddr x) ≠ BitVec.ofNat 64 (suffixDigitAddr y) := by
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega),
        bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at h'
      unfold suffixDigitAddr at h'
      omega
    have hlast : r / 135 / 135 / 135 % 135 = r / 135 / 135 / 135 := Nat.mod_eq_of_lt (by omega)
    rw [hmem]
    simp only [decode_cons, decode_nil, hlast]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero]
      rw [if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_neg (hne _ _ (by omega) (by omega) (by omega)), if_true]
      rfl
    · rw [if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_pos rfl]
      rfl
    · rw [if_neg (hne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
      rfl
    · rw [if_pos rfl]
      rfl

def suffixLoopSteps (i : Nat) : Nat :=
  23 + 6 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) + suffixLoopAdv i

def suffixLoopCycles (i : Nat) : Nat :=
  41 + 12 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) + suffixLoopAdv i

private theorem bv_ofNat_pred (m : Nat) :
    BitVec.ofNat 64 (m + 1) + 18446744073709551615#64 = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change ((m + 1) % 2 ^ 64 + 18446744073709551615) % 2 ^ 64 = m % 2 ^ 64
  omega

/-- One turn of the loop: scan, split the remainder into four digits, and step to the next group. -/
private theorem suffix_loop_group (s : MachineState) (i : Fin 43) (hin : suffixInLoop i.val = true) (N : Nat)
    (hpc : s.pc = suffixPC 79) (hbase : s.getReg .x19 = 0x5000#64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 332150625) (h29 : s.getReg .x29 = 135#64)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i.val - 2)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i.val 0 - 1))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139))
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixLoopSteps i.val) (suffixLoopCycles i.val) t ∧
      t.pc = suffixPC (if i.val = 33 then 96 else 79) ∧
      RegsPreserved [.x6, .x7, .x11, .x12, .x28, .x30, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧
      t.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i.val + 1 - 2)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD (i.val + 1) 0 - 1) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart (i.val + 1))) := by
  intro rs j
  obtain ⟨hrs, _, hstart, hstart', hnext, ⟨hn1, hn⟩, _, _⟩ := suffixLoopShape i hin
  have hn0 : 1 ≤ suffixLimbCounts.getD i.val 0 := by omega
  have hi2 : 2 ≤ i.val ∧ i.val < 34 := by
    simpa [suffixInLoop] using hin
  have hrs' : rs = [135, 135, 135, 135] := hrs
  have hjv : j = 4 * i.val + 3 := hstart
  have hj' : suffixDigitStart i.val = j := rfl
  clear_value rs j
  subst hrs'
  rw [hj'] at h30
  have hprod : ([135, 135, 135, 135] : List Nat).prod = 332150625 := by decide +kernel
  have hadv : suffixLoopAdv i.val = if suffixLoopMask / 2 ^ (i.val - 2) % 2 = 1 then 0 else 1 := rfl
  have hm2 : suffixLoopMask / 2 ^ (i.val - 2) / 2 = suffixLoopMask / 2 ^ (i.val + 1 - 2) := by
    rw [Nat.div_div_eq_div_mul, show i.val + 1 - 2 = (i.val - 2) + 1 by omega, pow_succ]
  have hsteps : suffixLoopSteps i.val = 23 + 6 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + suffixLoopAdv i.val := rfl
  have hcycles : suffixLoopCycles i.val = 41 + 12 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + suffixLoopAdv i.val := rfl
  have hm : suffixLoopMask / 2 ^ (i.val - 2) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  generalize suffixLoopMask / 2 ^ (i.val - 2) = m at h12 hadv hm2 hm
  generalize suffixLimbCounts.getD i.val 0 = n at h31 hN hnext hn hn0 hsteps hcycles
  -- enter the scan
  let u := suffixLoopCall.res.toState s
  have hu : Steps verifyImage s 1 1 u :=
    symRun_sound suffixLoopCall (codeAt_suffixLoopCut 9 1 (by decide)) s hpc trivial
  have hru : RegsPreserved [.x28] s u := SymState.regsPreserved rfl s _
  have hpu : u.pc = suffixPC 293 := rfl
  obtain ⟨w, hst, hpw, hrem, hregs, hmw, hl⟩ := suffix_scan u n N 332150625 hn0 hn hpu
    ((hru .x19 (by decide)).trans hbase) (by decide) (by decide)
    ((hru .x5 (by decide)).trans h5) ((hru .x31 (by decide)).trans h31) hN (fun k hk => hlimbs k hk)
  have hlk : w.getReg .x28 = suffixPC 80 := (hregs .x28 (by decide)).trans rfl
  have hret := scan_return_to w (suffixPC 80) hpw hlk (by decide)
  have hsw : RegsPreserved [.x6, .x7, .x11, .x28] s w := hru.trans hregs (by decide) (by decide)
  have hjlen : j + 4 ≤ 179 := by omega
  obtain ⟨y, hsy, hpy, hy30, hy12, hry, hmy, hdy⟩ :=
    suffix_loop_digits (w.setPC (suffixPC 80)) j (N % 332150625) m hjlen (Nat.mod_lt _ (by decide)) hm rfl
      hrem ((hsw .x29 (by decide)).trans h29) ((hsw .x30 (by decide)).trans h30)
      ((hsw .x12 (by decide)).trans h12)
  have hsy' : RegsPreserved [.x6, .x7, .x11, .x12, .x28, .x30] s y :=
    RegsPreserved.trans (t := w.setPC (suffixPC 80)) hsw hry (by decide) (by decide)
  have hy31 : y.getReg .x31 = BitVec.ofNat 64 (n - 1) := (hsy' .x31 (by decide)).trans h31
  -- step the scan entry unless the mask bit keeps it
  obtain ⟨z, hsz, hpz, hrz, hmz, hz31⟩ : ∃ z,
      Steps verifyImage y (suffixLoopAdv i.val) (suffixLoopAdv i.val) z ∧
      z.pc = suffixPC 95 ∧ RegsPreserved [.x31] y z ∧ (∀ a, z.getMem a = y.getMem a) ∧
      z.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD (i.val + 1) 0 - 1) := by
    by_cases hb : m % 2 = 1
    · have hadv0 : suffixLoopAdv i.val = 0 := by rw [hadv, if_pos hb]
      rw [if_pos hb] at hpy
      rw [hadv0] at hnext ⊢
      refine ⟨y, Steps.refl y, hpy, fun _ _ => rfl, fun _ => rfl, ?_⟩
      rw [hy31, show suffixLimbCounts.getD (i.val + 1) 0 = n by omega]
    · have hadv1 : suffixLoopAdv i.val = 1 := by rw [hadv, if_neg hb]
      rw [if_neg hb] at hpy
      rw [hadv1] at hnext ⊢
      let z := suffixLoopStep.res.toState y
      have hz : Steps verifyImage y 1 1 z :=
        symRun_sound suffixLoopStep (codeAt_suffixLoopCut 24 1 (by decide)) y hpy trivial
      refine ⟨z, hz, rfl, SymState.regsPreserved rfl y _, fun _ => rfl, ?_⟩
      change y.getReg .x31 + 18446744073709551615#64 = _
      rw [hy31, show n - 1 = (suffixLimbCounts.getD (i.val + 1) 0 - 1) + 1 by omega]
      exact bv_ofNat_pred _
  -- the closing branch
  let t := suffixLoopBack.res.toState z
  have ht : Steps verifyImage z 1 1 t :=
    symRun_sound suffixLoopBack (codeAt_suffixLoopCut 25 1 (by decide)) z hpz trivial
  have hrt : RegsPreserved [] z t := SymState.regsPreserved rfl z _
  have hz30 : z.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 4)) := (hrz .x30 (by decide)).trans hy30
  have hz13 : z.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) :=
    (hrz .x13 (by decide)).trans ((hsy' .x13 (by decide)).trans h13)
  have hpt : t.pc = suffixPC (if i.val = 33 then 96 else 79) := by
    change (if (z.getReg .x30 != z.getReg .x13) = true then suffixPC 79 else suffixPC 96) = _
    rw [hz30, hz13]
    by_cases h33 : i.val = 33
    · rw [if_pos h33, show j + 4 = 139 by omega]; rfl
    · rw [if_neg h33, if_pos]
      rw [bne_iff_ne]
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega),
        bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at h'
      unfold suffixDigitAddr at h'
      omega
  have hmt : ∀ a, t.getMem a = y.getMem a := fun a => hmz a
  refine ⟨t, (((((hu.trans hst).trans hret).trans hsy).trans hsz).trans ht).of_eq (by omega) (by omega),
    hpt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsy'.trans (c := [.x6, .x7, .x11, .x12, .x28, .x30, .x31]) hrz (by decide) (by decide)).trans hrt
      (fun _ h => h) (by decide)
  · intro a ha
    have h1 : y.getMem a = w.getMem a := hmy a (by
      intro rg hrg
      simp only [List.mem_singleton] at hrg
      subst rg
      exact ha _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 : w.getMem a = s.getMem a := hmw a (by
      intro rg hrg
      simp only [List.mem_singleton] at hrg
      subst rg
      exact ha _ List.mem_cons_self)
    exact (hmt a).trans (h1.trans h2)
  · intro k hk
    have e : (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))).toNat = 0x5000 + 8 * (k / 2) :=
      bv_ofNat_toNat_of_lt (by omega)
    have h1 : y.getMem (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))) =
        w.getMem (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))) := hmy _ (by
      simp only [List.mem_singleton, forall_eq, e]
      right
      unfold suffixDigitAddr
      omega)
    rw [hprod, suffixLimb, hmt, h1]
    exact hl k hk
  · intro k hk
    rw [hmt]
    have h := hdy k (by simpa using hk)
    rwa [← hprod, decode_mod_product] at h
  · rw [(hrt .x12 (by decide)).trans ((hrz .x12 (by decide)).trans hy12), hm2]
  · exact (hrt .x31 (by decide)).trans hz31
  · rw [(hrt .x30 (by decide)).trans hz30, hstart']
    congr 2
    omega

/-- Instruction counts per group. The nine setup instructions are charged to group 2. -/
def suffixGroupSteps (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 9 else 0) + suffixLoopSteps i else suffixPlainSteps i

def suffixGroupCycles (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 9 else 0) + suffixLoopCycles i else suffixPlainCycles i

def suffixClob : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- The base registers and the digit pointer before group `i`, and the registers of the group
loop while it stands at its head. -/
private def SuffixLoopInv (i : Nat) (t : MachineState) : Prop :=
  (t.getReg .x14 = suffixPC 36 ∧ t.getReg .x15 = 0xfff800#64 ∧
    t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i))) ∧
  (suffixInLoop i = true → i ≠ 2 →
    t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
    t.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i - 2)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i 0 - 1) ∧
    t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i)) ∧
    t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139))

/-- One group, whether it has its own code or is served by the loop. -/
private theorem suffix_group_any (s : MachineState) (i : Fin 43) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupPos i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hinv : SuffixLoopInv i.val s)
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixGroupSteps i.val) (suffixGroupCycles i.val) t ∧
      t.pc = suffixPC (suffixGroupPos (i.val + 1)) ∧ RegsPreserved suffixClob s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧ SuffixLoopInv (i.val + 1) t := by
  intro rs j
  obtain ⟨⟨h14, h15, h30s⟩, hinv⟩ := hinv
  by_cases hin : suffixInLoop i.val = true
  · obtain ⟨_, _, _, _, _, _, hpos, hpos'⟩ := suffixLoopShape i hin
    have hsteps : suffixGroupSteps i.val = (if i.val = 2 then 9 else 0) + suffixLoopSteps i.val := by
      simp only [suffixGroupSteps, hin, if_true]
    have hcycles : suffixGroupCycles i.val = (if i.val = 2 then 9 else 0) + suffixLoopCycles i.val := by
      simp only [suffixGroupCycles, hin, if_true]
    obtain ⟨u, hsu, hpu, hru, hmu, h5, h29, h12, h31, h30, h13⟩ :
        ∃ u, Steps verifyImage s (if i.val = 2 then 9 else 0) (if i.val = 2 then 9 else 0) u ∧
          u.pc = suffixPC 79 ∧ RegsPreserved [.x5, .x12, .x13, .x29, .x30, .x31] s u ∧
          (∀ a, u.getMem a = s.getMem a) ∧
          u.getReg .x5 = BitVec.ofNat 64 332150625 ∧ u.getReg .x29 = 135#64 ∧
          u.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i.val - 2)) ∧
          u.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i.val 0 - 1) ∧
          u.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)) ∧
          u.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) := by
      by_cases h2 : i.val = 2
      · rw [hpos, if_pos h2] at hpc
        obtain ⟨u, hsu, hpu, a5, a29, a12, a31, a30, a13, hru, hmu⟩ := suffix_loop_setup s hpc hro hdigits
        have e2 : suffixLimbCounts.getD 2 0 = 36 ∧ suffixDigitStart 2 = 11 := by decide +kernel
        rw [if_pos h2, h2, e2.1, e2.2]
        exact ⟨u, hsu, hpu, hru, hmu, a5, a29, a12, a31, a30, a13⟩
      · rw [hpos, if_neg h2] at hpc
        obtain ⟨a5, a29, a12, a31, a30, a13⟩ := hinv hin h2
        rw [if_neg h2]
        exact ⟨s, Steps.refl s, hpc, fun _ _ => rfl, fun _ => rfl, a5, a29, a12, a31, a30, a13⟩
    obtain ⟨t, hst, hpt, hrt, hmt, hlt, hdt, b12, b31, b30⟩ := suffix_loop_group u i hin N hpu
      ((hru .x19 (by decide)).trans hbase) h5 h29 h12 h31 h30 h13 hN
      (fun k hk => by simpa only [suffixLimb, hmu] using hlimbs k hk)
    refine ⟨t, (hsu.trans hst).of_eq hsteps.symm hcycles.symm, ?_, hru.trans hrt (by decide) (by decide),
      ?_, hlt, hdt, ?_⟩
    · rw [hpt, hpos']
    · intro a ha
      rw [hmt a ha, hmu]
    · exact ⟨⟨(hrt .x14 (by decide)).trans ((hru .x14 (by decide)).trans h14),
        (hrt .x15 (by decide)).trans ((hru .x15 (by decide)).trans h15), b30⟩,
        fun _ _ => ⟨(hrt .x5 (by decide)).trans h5, (hrt .x29 (by decide)).trans h29, b12, b31, b30,
          (hrt .x13 (by decide)).trans h13⟩⟩
  · have hu : suffixInLoop i.val = false := by simpa using hin
    obtain ⟨hpos, hpos', hnl⟩ := suffixPlainPos i hu
    rw [hpos] at hpc
    obtain ⟨t, hst, hpt, hrt, hmt, hlt, hdt, h30t⟩ := suffix_group s i hu N hpc hro hbase h14 h15 h30s hN hlimbs
    refine ⟨t, hst.of_eq ?_ ?_, by rw [hpt, hpos'], ?_, hmt, hlt, hdt, ?_⟩
    · simp only [suffixGroupSteps, hu, Bool.false_eq_true, if_false]
    · simp only [suffixGroupCycles, hu, Bool.false_eq_true, if_false]
    · exact hrt.trans (c₂ := []) (c := suffixClob) (fun _ _ => rfl) (by decide) (by decide)
    · exact ⟨⟨(hrt .x14 (by decide)).trans h14, (hrt .x15 (by decide)).trans h15, h30t⟩,
        fun hin' h2' => absurd (hnl hin') h2'⟩

private def suffixPrefix (i : Nat) : List Nat := (suffixGroups.take i).flatten

private def suffixRoundsSteps (i : Nat) : Nat := ((List.range i).map suffixGroupSteps).sum

private def suffixRoundsCycles (i : Nat) : Nat := ((List.range i).map suffixGroupCycles).sum

private theorem suffixGroups_length : suffixGroups.length = 43 := by decide +kernel

private theorem suffixPrefix_next (i : Fin 43) :
    suffixPrefix (i.val + 1) = suffixPrefix i.val ++ suffixGroups.getD i.val [] := by
  have hi : i.val < suffixGroups.length := by simpa only [suffixGroups_length] using i.isLt
  simp only [suffixPrefix, List.take_succ_eq_append_getElem hi, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.getElem_eq_getD []]

private theorem suffixPrefix_length (i : Nat) : (suffixPrefix i).length = suffixDigitStart i := by
  simp only [suffixPrefix, suffixDigitStart, List.length_flatten]

private theorem suffixLimit_next (i : Fin 43) :
    suffixLimits.getD (i.val + 1) 0 = suffixLimits.getD i.val 0 / suffixDivisors.getD i.val 0 := by
  fin_cases i <;> decide +kernel

private theorem suffixRoundsSteps_next (i : Nat) :
    suffixRoundsSteps (i + 1) = suffixRoundsSteps i + suffixGroupSteps i := by
  simp [suffixRoundsSteps, List.range_succ]

private theorem suffixRoundsCycles_next (i : Nat) :
    suffixRoundsCycles (i + 1) = suffixRoundsCycles i + suffixGroupCycles i := by
  simp [suffixRoundsCycles, List.range_succ]

private theorem suffixDigits_append {t : MachineState} {left right : List Nat}
    (hl : SuffixDigitsAt t 0 left) (hr : SuffixDigitsAt t left.length right) :
    SuffixDigitsAt t 0 (left ++ right) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases h : j < left.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
    exact hl j h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      show 0 + j = left.length + (j - left.length) by omega]
    exact hr (j - left.length) (by omega)

private theorem suffix_group_frame (i : Fin 43) {s t : MachineState}
    (hm : MemEqOutside [(0x5000, 0x5098),
      (suffixDigitAddr (suffixDigitStart i.val),
        suffixDigitAddr (suffixDigitStart i.val + (suffixGroups.getD i.val []).length))] s t) :
    MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t := by
  have hlen := (suffixGroupShape i).2.2.2.2.1
  apply hm.mono
  intro a ha range hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ha _ List.mem_cons_self
  · have hadd := ha (0x4000, 0x4598) (by simp)
    unfold suffixDigitAddr
    dsimp at hadd ⊢
    omega

private theorem suffix_groups_aux (s : MachineState) (N : Nat)
    (hpc : s.pc = suffixPC 42) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (h14 : s.getReg .x14 = suffixPC 36) (h15 : s.getReg .x15 = 0xfff800#64)
    (h30 : s.getReg .x30 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∀ i ≤ 43, ∃ t,
      Steps verifyImage s (suffixRoundsSteps i) (suffixRoundsCycles i) t ∧
      t.pc = suffixPC (suffixGroupPos i) ∧ RegsPreserved suffixClob s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      N / (suffixPrefix i).prod ≤ suffixLimits.getD i 0 ∧
      (∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / (suffixPrefix i).prod) j)) ∧
      SuffixDigitsAt t 0 (decode (suffixPrefix i) N) ∧ SuffixLoopInv i t := by
  intro i
  induction i with
  | zero =>
    intro _
    have hlim : suffixLimits.getD 0 0 = 2 ^ SMALL_BITS - 1 := rfl
    have hpos : suffixGroupPos 0 = 42 := by decide +kernel
    have h30' : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart 0)) := h30
    refine ⟨s, Steps.refl s, by rw [hpos]; exact hpc, fun _ _ => rfl, MemEqOutside.refl _ s, ?_, ?_, ?_,
      ⟨h14, h15, h30'⟩, fun h => absurd h (by decide)⟩
    · change N / 1 ≤ _
      rw [Nat.div_one, hlim]
      omega
    · simpa only [show (suffixPrefix 0).prod = 1 from rfl, Nat.div_one] using hlimbs
    · intro j hj
      change j < 0 at hj
      exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    intro hi
    let index : Fin 43 := ⟨i, by omega⟩
    let q := N / (suffixPrefix i).prod
    obtain ⟨u, hst, hp, hreg, hm, hq, hl, hd, hinv⟩ := ih (by omega)
    have hro' : RodataAt u := by
      intro k hk
      have hlen : 8 * k < 50032 := verifyData_length ▸ hk
      have ha : (BitVec.ofNat 64 (RO_FOLD_ODD + 8 * k)).toNat = RO_FOLD_ODD + 8 * k :=
        bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)
      rw [hm _ (by
        intro rng hrng
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> right <;> rw [ha] <;> unfold RO_FOLD_ODD <;> omega)]
      exact hro k hk
    have hqi := hq.trans_lt (suffix_group_capacity index)
    obtain ⟨t, hst', hp', hreg', hm', hl', hd', hinv'⟩ := suffix_group_any u index q hp hro'
      ((hreg .x19 (by decide)).trans hbase) ((hreg .x9 (by decide)).trans hdigits) hinv hqi hl
    dsimp [index] at hst'
    have hquot : N / (suffixPrefix (i + 1)).prod = q / (suffixGroups.getD i []).prod := by
      rw [suffixPrefix_next index, List.prod_append, ← Nat.div_div_eq_div_mul]
    refine ⟨t, (hst.trans hst').of_eq (suffixRoundsSteps_next i).symm
      (suffixRoundsCycles_next i).symm, hp', hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      hm.trans (suffix_group_frame index hm'), ?_, ?_, ?_, hinv'⟩
    · rw [hquot, suffixLimit_next index, (suffixGroupShape index).2.1]
      exact Nat.div_le_div_right hq
    · rw [hquot]
      exact hl'
    · rw [suffixPrefix_next index, decode_append]
      have hstart : (decode (suffixPrefix i) N).length = suffixDigitStart i := by
        rw [length_decode, suffixPrefix_length]
      apply suffixDigits_append
      · intro j hj
        have hj' : j < suffixDigitStart i := hstart ▸ hj
        have ha : (BitVec.ofNat 64 (suffixDigitAddr (0 + j))).toNat = suffixDigitAddr j := by
          rw [Nat.zero_add]
          apply bv_ofNat_toNat_of_lt
          have hlen := (suffixGroupShape index).2.2.2.2.1
          change suffixDigitStart i + _ ≤ 179 at hlen
          unfold suffixDigitAddr
          omega
        rw [hm' _ (by
          intro rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · left
            rw [ha]
            have hlen := (suffixGroupShape index).2.2.2.2.1
            change suffixDigitStart i + _ ≤ 179 at hlen
            unfold suffixDigitAddr
            omega
          · left
            rw [ha]
            change suffixDigitAddr j < suffixDigitAddr (suffixDigitStart i)
            unfold suffixDigitAddr
            omega)]
        exact hd j hj
      · rw [hstart]
        exact hd'

/-- The relocated group loop implements the mixed-radix decoder and leaves the final quotient
in limb scratch for its canonicality branch. -/
theorem suffix_groups_run (s : MachineState) (N : Nat)
    (hpc : s.pc = suffixPC 32) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∃ t, Steps verifyImage s 7174 13120 t ∧ t.pc = suffixPC 173 ∧
      RegsPreserved (.x14 :: .x15 :: suffixClob) s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      suffixLimb t 0 = BitVec.ofNat 32 (N / smallRad.prod) ∧
      SuffixDigitsAt t 0 (decode smallRad N) := by
  obtain ⟨u, hsu, hpu, u14, u15, u30, hru, hmu⟩ := suffix_init s hpc
  have hrou : RodataAt u := fun k hk => (hmu _).trans (hro k hk)
  obtain ⟨t, hst, hp, hreg, hm, hq, hl, hd, _⟩ := suffix_groups_aux u N hpu hrou
    ((hru .x19 (by decide)).trans hbase) ((hru .x9 (by decide)).trans hdigits) u14 u15 (u30.trans hdigits) hN
    (fun j hj => by simpa only [suffixLimb, hmu] using hlimbs j hj) 43 le_rfl
  have hpref : suffixPrefix 43 = smallRad := by
    unfold suffixPrefix
    rw [List.take_of_length_le (by rw [suffixGroups_length]), suffixGroups_flatten]
  have hn : suffixRoundsSteps 43 = 7170 := by decide +kernel
  have hcyc : suffixRoundsCycles 43 = 13116 := by decide +kernel
  have hlast : suffixLimits.getD 43 0 = 1 := by decide +kernel
  rw [hpref, hlast] at hq
  rw [hpref] at hl hd
  rw [hn, hcyc] at hst
  rw [show suffixGroupPos 43 = 173 by decide +kernel] at hp
  refine ⟨t, hsu.trans hst, hp, ?_, ?_, ?_, hd⟩
  · exact hru.trans hreg (by decide) (by decide)
  · intro a ha
    exact (hm a ha).trans (hmu a)
  rw [hl 0 (by decide), suffixLimbDigit, show 2 ^ (32 * 0) = 1 from rfl, Nat.div_one,
    Nat.mod_eq_of_lt (show N / smallRad.prod < 2 ^ 32 by omega)]

private def suffixCheckCode : List (BitVec 32) := [0x0009e283#32, 0x00028463#32]
private def suffixRejectCode : List (BitVec 32) := [0xc21fe06f#32]

shrincs_block suffixCheckBlock := symRun {} suffixCheckCode (suffixPC 173) 2
shrincs_block suffixRejectBlock := symRun {} suffixRejectCode (suffixPC 175) 1

/-- After the 43 group divisions the remaining quotient fits in the low word. The final branch
accepts zero and sends a positive quotient directly to the verifier rejection code. -/
theorem suffix_check (s : MachineState) (x : Nat) (hx : x < 2 ^ 32)
    (hpc : s.pc = suffixPC 173) (hb : s.getReg .x19 = 0x5000#64)
    (hl : suffixLimb s 0 = BitVec.ofNat 32 x) :
    ∃ t, Steps verifyImage s (if x = 0 then 2 else 3) (if x = 0 then 2 else 3) t ∧
      t.pc = (if x = 0 then VF_PC_unpack_canonical else VF_PC_vf_fail) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hobl : suffixCheckBlock.res.obligs s := by
    simp only [Result.obligs, suffixCheckBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      hb, BitVec.add_zero]
    decide
  let t := suffixCheckBlock.res.toState s
  have ht := symRun_sound suffixCheckBlock codeAt_suffixCheck s hpc hobl
  have hreg : RegsPreserved [.x5] s t := SymState.regsPreserved rfl s _
  have hmem : ∀ a, t.getMem a = s.getMem a := fun _ => rfl
  have hbranch : t.pc = if x = 0 then VF_PC_unpack_canonical else suffixPC 175 := by
    simp only [t, Result.toState_pc, suffixCheckBlock.res, E.eval, UnOp.eval, LoadKind.fromWord, CmpOp.eval,
      hb]
    have hword : extractWord32 (s.getMem 0x5000#64) 0 = BitVec.ofNat 32 x := hl
    rw [hword]
    have hbits : ((BitVec.ofNat 32 x).zeroExtend 64 == 0#64) = decide (x = 0) := by
      have he : (BitVec.ofNat 32 x).zeroExtend 64 = BitVec.ofNat 64 x := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
      rw [he]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have hn := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega : x < 2 ^ 64)] at hn
      · rintro rfl; rfl
    rw [hbits]
    simp only [decide_eq_true_eq]
    rfl
  by_cases hz : x = 0
  · simp only [if_pos hz] at hbranch ⊢
    exact ⟨t, ht, hbranch, hreg, hmem⟩
  · simp only [if_neg hz] at hbranch ⊢
    have hu := symRun_sound suffixRejectBlock codeAt_suffixReject t hbranch trivial
    refine ⟨_, ht.trans hu, rfl, ?_, hmem⟩
    exact hreg.trans (SymState.regsPreserved (clob := []) rfl t _) (fun _ h => h) (by simp)

/-- The checked wire decoder and the final machine branch use the same zero-quotient test. -/
theorem suffix_check_wire (s : MachineState) (N : Nat) (hN : N < 2 ^ SMALL_BITS)
    (hpc : s.pc = suffixPC 173) (hb : s.getReg .x19 = 0x5000#64)
    (hl : suffixLimb s 0 = BitVec.ofNat 32 (N / smallRad.prod)) :
    let k := if N < smallRad.prod then 2 else 3
    ∃ t, Steps verifyImage s k k t ∧
      t.pc = (if N < smallRad.prod then VF_PC_unpack_canonical else VF_PC_vf_fail) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let d := smallRad.prod
  have hd : 0 < d := by decide +kernel
  have hbnd : 2 ^ SMALL_BITS ≤ 2 * d := by decide +kernel
  have hdiv : N / d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (hN.trans_le hbnd)
  have he : N / d = 0 ↔ N < d := by simp [Nat.div_eq_zero_iff, Nat.ne_of_gt hd]
  simpa only [he] using suffix_check s (N / d) (hdiv.trans (by decide)) hpc hb hl

private def failCode : List (BitVec 32) := [0x00100293#32, 0x00100513#32, 0x00000073#32]

shrincs_block verifyFailBlock := symRun {} failCode VF_PC_vf_fail 3

/-- After reaching the rejection label, verification halts for three cycles and makes no queries. -/
theorem execute_reject (s : MachineState) (hpc : s.pc = VF_PC_vf_fail) (fuel : Nat) :
    ∃ t, Riscv.execute verifyImage (fuel + 3) s =
      pure { exit := .failure, state := t, cycles := 3, compressions := 0 } := by
  let t := verifyFailBlock.res.toState s
  have h := symRun_sound verifyFailBlock codeAt_fail s hpc (by
    simp [Result.obligs, verifyFailBlock.res, Oblig.all])
  have hf : fetch verifyImage t = some (.base .ECALL) :=
    symRun_ecall verifyFailBlock codeAt_fail s (by simp [Result.obligs, verifyFailBlock.res, Oblig.all]) rfl
  have h5 : t.getReg .x5 = 1#64 := rfl
  have h10 : t.getReg .x10 = 1#64 := rfl
  refine ⟨t, ?_⟩
  rw [show fuel + 3 = (fuel + 1) + verifyFailBlock.res.steps by rfl, h.execute (fuel + 1)]
  change (fun r : Execution => r.charge 2 0) <$> Riscv.execute verifyImage (fuel + 1) t = _
  simp [Riscv.execute, hf, h5, h10, Execution.charge]

/-- A nonzero residual quotient takes three branch instructions, then halts without querying. -/
theorem execute_bad_suffix (s : MachineState) (N fuel : Nat) (hN : N < 2 ^ SMALL_BITS)
    (hbad : smallRad.prod ≤ N) (hpc : s.pc = suffixPC 173) (hb : s.getReg .x19 = 0x5000#64)
    (hl : suffixLimb s 0 = BitVec.ofNat 32 (N / smallRad.prod)) :
    ∃ t, Riscv.execute verifyImage (fuel + 6) s =
      pure { exit := .failure, state := t, cycles := 6, compressions := 0 } := by
  obtain ⟨u, hsteps, hfail, _, _⟩ := suffix_check_wire s N hN hpc hb hl
  simp only [if_neg (Nat.not_lt.mpr hbad)] at hsteps hfail
  obtain ⟨t, hhalt⟩ := execute_reject u hfail fuel
  refine ⟨t, ?_⟩
  rw [show fuel + 6 = (fuel + 3) + 3 by omega, hsteps.execute, hhalt]
  simp [Execution.charge]

private theorem keep_rodata {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hhi : ∀ r ∈ ranges, r.2 ≤ RO_FOLD_ODD) (hro : RodataAt s) :
    RodataAt t := by
  intro j hj
  have hj' : 8 * j < 50032 := verifyData_length ▸ hj
  rw [hm _ (by
    intro rng hrng
    right
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    exact (hhi rng hrng).trans (Nat.le_add_right _ _))]
  exact hro j hj

def suffixFrame : List (Nat × Nat) :=
  [(0x1060, 0x1070), (0x5000, 0x5098), (0x4000, 0x4598)]

/-- Starting at the unpacker, a canonical salt reaches the suffix test with the wire digits
installed, the salt intact and the canonicality quotient in the low scratch limb. -/
theorem unpack_suffix_prefix (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P) :
    let N := (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat
    ∃ t, Steps verifyImage s 7367 13313 t ∧ t.pc = suffixPC 173 ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x19 = 0x5000#64 ∧ MemEqOutside suffixFrame s t ∧
      W2At t 0x1060#64 (raw.extractLsb' OFF_SALT SALT_BITS).toNat ∧
      suffixLimb t 0 = BitVec.ofNat 32 (N / smallRad.prod) ∧ SuffixDigitsAt t 0 (decode smallRad N) := by
  intro N
  obtain ⟨u, hst, hp, hsaltMem, hreg, hm, hra, h8, h9, h18, h19⟩ := unpack_salt_prefix s raw hpc hraw
  rw [if_pos hsalt] at hp
  have hraw' := (keep_sig hm (by decide) (by decide)).trans hraw
  obtain ⟨v, hst', hp', hreg', hm', hl⟩ := suffix_load_run u raw hp hraw' h8 h19
  have hrov := keep_rodata hm' (by decide) (keep_rodata hm (by decide) hro)
  have hbase := (hreg' .x19 (by decide)).trans h19
  have hdigs := (hreg' .x9 (by decide)).trans h9
  obtain ⟨t, hst'', hp'', hreg'', hm'', hq, hd⟩ := suffix_groups_run v N hp' hrov hbase hdigs (BitVec.isLt _) hl
  have hub : MemEqOutside suffixFrame u t :=
    (hm'.mono (by
      intro a ha r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact ha _ (by decide))).trans (hm''.mono (by
      intro a ha r hr
      exact ha r (List.mem_cons_of_mem _ hr)))
  have hframe : MemEqOutside suffixFrame s t :=
    (hm.mono (by
      intro a ha r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact ha _ List.mem_cons_self)).trans hub
  refine ⟨t, (hst.trans hst').trans hst'', hp'',
    (hreg.trans hreg' (fun _ h => h) (by decide)).trans hreg'' (fun _ h => h) (by decide),
    (hreg'' .x1 (by decide)).trans ((hreg' .x1 (by decide)).trans hra),
    (hreg'' .x8 (by decide)).trans ((hreg' .x8 (by decide)).trans h8),
    (hreg'' .x9 (by decide)).trans hdigs,
    (hreg'' .x18 (by decide)).trans ((hreg' .x18 (by decide)).trans h18),
    (hreg'' .x19 (by decide)).trans hbase, hframe, ?_, hq, hd⟩
  have hfixed (a : Word) (ha : a = 0x1060#64 ∨ a = 0x1068#64) : t.getMem a = u.getMem a := by
    rcases ha with rfl | rfl <;>
      rw [hm'' _ (by decide), hm' _ (by decide)]
  change t.getMem 0x1060#64 = _ ∧ t.getMem 0x1068#64 = _
  rw [hfixed _ (.inl rfl), hfixed _ (.inr rfl)]
  exact hsaltMem

/-- On a canonical salt and suffix, the unpacker reaches the signature field stores. -/
theorem unpack_suffix_checked (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hcanonical : (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat < smallRad.prod) :
    ∃ t, Steps verifyImage s 7369 13315 t ∧ t.pc = VF_PC_unpack_canonical ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x19 = 0x5000#64 ∧ MemEqOutside suffixFrame s t ∧
      W2At t 0x1060#64 (raw.extractLsb' OFF_SALT SALT_BITS).toNat ∧
      SuffixDigitsAt t 0 (decode smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) := by
  obtain ⟨u, hst, hp, hreg, hra, h8, hdigs, h18, hb, hm, hs, hq, hd⟩ := unpack_suffix_prefix s raw hpc hraw hro hsalt
  obtain ⟨t, hst', hp', hreg', hm'⟩ :=
    suffix_check_wire u (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat (BitVec.isLt _) hp hb hq
  rw [if_pos hcanonical] at hst' hp'
  refine ⟨t, hst.trans hst', hp', hreg.trans hreg' (fun _ h => h) (by decide),
    (hreg' .x1 (by decide)).trans hra, (hreg' .x8 (by decide)).trans h8,
    (hreg' .x9 (by decide)).trans hdigs, (hreg' .x18 (by decide)).trans h18,
    (hreg' .x19 (by decide)).trans hb, fun a ha => (hm' a).trans (hm a ha),
    ?_, fun a ha => (hm' _).trans (hd a ha)⟩
  change t.getMem 0x1060#64 = _ ∧ t.getMem 0x1068#64 = _
  rw [hm', hm']
  exact hs

/-- A canonical salt followed by a noncanonical suffix rejects before the first HASH. -/
theorem verify_bad_wire_suffix (msg : Message) (pk : PublicKey) (raw : Sig)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hbad : smallRad.prod ≤ (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) :
    vfSub.run .verify (msg, pk, raw) =
      pure { output := none, cycles := 116596, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, hro, _⟩ := verify_start_init msg pk raw
  obtain ⟨t, hst, hpt, _, _, _, _, _, hb, _, _, hq, _⟩ := unpack_suffix_prefix u raw hpc hraw hro hsalt
  obtain ⟨_, hhalt⟩ := execute_bad_suffix t _ (CYCLE_LIMIT - 110650) (BitVec.isLt _) hbad hpt hb hq
  have he := (hstart.trans hst).execute (CYCLE_LIMIT - 110650 + 6)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 110650 + 6) + (103277 + 7367)) s = _ at he
  rw [show (CYCLE_LIMIT - 110650 + 6) + (103277 + 7367) = CYCLE_LIMIT by decide] at he
  change (do
    let execution : Execution ← Riscv.execute verifyImage CYCLE_LIMIT s
    pure (⟨if execution.exit = Exit.success then some () else none, execution.cycles,
      execution.compressions⟩ : RunResult Unit)) = _
  rw [he, hhalt]
  simp [Execution.charge]
  rfl

/-- Every input with a noncanonical salt halts in 103296 cycles with no compressions. -/
theorem verify_bad_salt (msg : Message) (pk : PublicKey) (raw : Sig)
    (hbad : SALT_P ≤ (raw.extractLsb' OFF_SALT SALT_BITS).toNat) :
    vfSub.run .verify (msg, pk, raw) =
      pure { output := none, cycles := 103296, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, _, _⟩ := verify_start_init msg pk raw
  obtain ⟨_, t, hsalt, hfail, _, _⟩ := unpack_salt_reject u raw hpc hraw hbad
  obtain ⟨v, hhalt⟩ := execute_reject t hfail (CYCLE_LIMIT - 103296)
  have he := (hstart.trans hsalt).execute (CYCLE_LIMIT - 103296 + 3)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 103296 + 3) + (103277 + 16)) s = _ at he
  rw [show (CYCLE_LIMIT - 103296 + 3) + (103277 + 16) = CYCLE_LIMIT by decide] at he
  change (do
    let execution : Execution ← Riscv.execute verifyImage CYCLE_LIMIT s
    pure (⟨if execution.exit = Exit.success then some () else none, execution.cycles,
      execution.compressions⟩ : RunResult Unit)) = _
  rw [he, hhalt]
  simp [Execution.charge]
  rfl

/-- Both wire decoder failure cases are implemented by query-free rejection in the verifier. -/
theorem verify_malformed_wire (msg : Message) (pk : PublicKey) (raw : Sig)
    (hbad : decodeSig raw = none) :
    vfSub.run .verify (msg, pk, raw) =
      pure ⟨none, (if (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P then 116596 else 103296), 0⟩ := by
  by_cases hs : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P
  · rw [if_pos hs]
    apply verify_bad_wire_suffix msg pk raw hs
    by_contra! h
    unfold decodeSig at hbad
    dsimp only at hbad
    rw [if_pos hs, decodeChecked, if_pos h] at hbad
    cases hbad
  · rw [if_neg hs]
    exact verify_bad_salt msg pk raw (Nat.le_of_not_gt hs)

private def nonceCopyCode : List (BitVec 32) :=
  [0x00002a37#32, 0x0004b283#32, 0xa25a3023#32, 0x0084b283#32, 0xa25a3423#32,
    0x0104b283#32, 0xa25a3823#32, 0x0184b283#32, 0xa25a3c23#32, 0x0204b283#32, 0xa45a3023#32]

shrincs_block nonceCopyBlock := symRun { noAlias := true } nonceCopyCode VF_PC_unpack_canonical 11

abbrev VF_PC_unpack_chains : Word := suffixPC 187

/-- The nonce copies at the start of the field stores read the first five decoded digits. -/
theorem unpack_nonces (s : MachineState) (digits : List Nat)
    (hpc : s.pc = VF_PC_unpack_canonical) (hbase : s.getReg .x9 = 0x4000#64)
    (hlen : 5 ≤ digits.length) (hdigits : SuffixDigitsAt s 0 digits) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = VF_PC_unpack_chains ∧
      RegsPreserved [.x5, .x20] s t ∧ t.getReg .x20 = 0x2000#64 ∧
      MemEqOutside [(0x1a20, 0x1a48)] s t ∧
      ∀ i < 5, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * i)) = BitVec.ofNat 64 (digits.getD i 0) := by
  have hc : CodeAt verifyImage VF_PC_unpack_canonical nonceCopyCode :=
    CodeAt.sub codeAt_unpackFields 3 11 (by decide +kernel)
  have ho : nonceCopyBlock.res.obligs s := by
    simp [Result.obligs, nonceCopyBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hbase,
      BitVec.add_zero]
    decide
  let t := nonceCopyBlock.res.toState s
  have hst := symRun_sound nonceCopyBlock hc s hpc ho
  refine ⟨t, hst, rfl, SymState.regsPreserved rfl s _, rfl, ?_, ?_⟩
  · intro a ha
    apply Result.toState_getMem_frame
    intro addr haddr
    simp only [nonceCopyBlock.res, List.mem_cons, List.not_mem_nil, or_false] at haddr
    rcases haddr with rfl | rfl | rfl | rfl | rfl <;>
      intro e <;> subst a <;> exact absurd (ha _ List.mem_cons_self) (by simp [Addr.eval])
  · intro i hi
    have h := hdigits i (by omega)
    interval_cases i <;>
      simpa (config := { decide := true }) only [t, nonceCopyBlock.res, Result.toState_getMem, SymState.toState_getMem,
        memEval, Addr.eval, Addr.toE, addC_eval, E.eval, BinOp.eval, hbase, BitVec.add_zero,
        suffixDigitAddr, Nat.zero_add, if_true, if_false,
        show (0x4000#64 : Word) + 8#64 = BitVec.ofNat 64 (0x4000 + 8 * 1) from rfl,
        show (0x4000#64 : Word) + 16#64 = BitVec.ofNat 64 (0x4000 + 8 * 2) from rfl,
        show (0x4000#64 : Word) + 24#64 = BitVec.ofNat 64 (0x4000 + 8 * 3) from rfl,
        show (0x4000#64 : Word) + 32#64 = BitVec.ofNat 64 (0x4000 + 8 * 4) from rfl] using h

/-- A decoded signature reaches the chain stores with its raw input, salt, digits and nonces
available, and the destination base set to the first chain slot. -/
theorem unpack_before_chains (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (hp : decodeSig raw = some p) :
    ∃ t ds, Steps verifyImage s 7380 13326 t ∧ t.pc = VF_PC_unpack_chains ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = 0x2000#64 ∧
      MemEqOutside ((0x1a20, 0x1a48) :: suffixFrame) s t ∧ readBuffer t 80 2753 = raw ∧
      decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
      W2At t 0x1060#64 (rawFields raw ds).salt ∧ SuffixDigitsAt t 0 ds ∧
      (∀ i < 5, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * i)) = BitVec.ofNat 64 (ds.getD i 0)) := by
  obtain ⟨ds, hdec, hs, _⟩ := decodeSig_fields hp
  let N := (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat
  have he : N < smallRad.prod ∧ decode smallRad N = ds := by
    change decodeChecked smallRad N = some ds at hdec
    unfold decodeChecked at hdec
    split at hdec
    · exact ⟨by assumption, Option.some.inj hdec⟩
    · cases hdec
  obtain ⟨u, hst, hpu, hreg, hra, h8, h9, h18, _, hm, hsalt, hd⟩ :=
    unpack_suffix_checked s raw hpc hraw hro hs he.1
  change SuffixDigitsAt u 0 (decode smallRad N) at hd
  rw [he.2] at hd
  have hlen : ds.length = 179 := by
    rw [← he.2, length_decode]
    decide +kernel
  obtain ⟨t, hst', hpt, hreg', h20, hm', hn⟩ := unpack_nonces u ds hpu h9 (by omega) hd
  have hframe : MemEqOutside ((0x1a20, 0x1a48) :: suffixFrame) s t :=
    (hm.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (hm'.mono (fun _ ha r hr => by
        simp only [List.mem_singleton] at hr
        subst r
        exact ha _ List.mem_cons_self))
  refine ⟨t, ds, hst.trans hst', hpt, hreg.trans hreg' (fun _ h => h) (by decide),
    (hreg' .x1 (by decide)).trans hra, (hreg' .x8 (by decide)).trans h8, (hreg' .x9 (by decide)).trans h9,
    (hreg' .x18 (by decide)).trans h18, h20, hframe, (keep_sig hframe (by decide) (by decide)).trans hraw,
    hdec, ?_, ?_, hn⟩
  · change t.getMem 0x1060#64 = _ ∧ t.getMem 0x1068#64 = _
    rw [hm' 0x1060#64 (by decide), hm' 0x1068#64 (by decide)]
    exact hsalt
  · intro j hj
    rw [hm' _ (by
      simp only [List.mem_singleton, forall_eq, Nat.zero_add]
      right
      rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
      unfold suffixDigitAddr
      omega)]
    exact hd j hj

private abbrev pathPC (i : Nat) : Word := VF_PC_path_slots + BitVec.ofNat 64 (4 * i)

private def pathCut (i n : Nat) : List (BitVec 32) := (CODE_pathDeep.drop i).take n

private theorem pathCodeAt (i n : Nat) (h : i + n ≤ 85) :
    CodeAt verifyImage (pathPC i) (pathCut i n) :=
  CodeAt.sub codeAt_pathDeep i n (code_pathDeep_length.symm ▸ h)

shrincs_block pathHeadBlock := symRun {} (pathCut 0 11) (pathPC 0) 11

/-- The path dispatcher initializes its scratch pointers, the digit pointer in x5, the bit offset
in x19 and the chain base in x28, and leaves the two classification bits in x6 and x7:
whether the leaves of layers 1 and 3 are deep. -/
theorem path_classify_frame (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x27b0#64 ∧
      t.getReg .x6 = (if decide (p.lf1.val < 960) then 1#64 else 0#64) ∧
      t.getReg .x7 = (if decide (p.lf3.val < 312) then 1#64 else 0#64) ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x5 = 2640#64 ∧ t.getReg .x19 = 300#64 ∧ t.getReg .x28 = 16384#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem ∧ RegsPreserved allClob s t := by
  let t := pathHeadBlock.res.toState s
  have hh := symRun_sound pathHeadBlock (pathCodeAt 0 11 (by decide)) s hpc (by
    simp [Result.obligs, pathHeadBlock.res, Oblig.all])
  have hf1 : p.lf1.val < 2 ^ 64 := p.lf1.isLt.trans (by decide)
  have hf3 : p.lf3.val < 2 ^ 64 := p.lf3.isLt.trans (by decide)
  refine ⟨t, hh, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
  · change (if (s.getMem 0x10f0#64).ult 960#64 then 1#64 else 0#64) = _
    rw [h1, BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt hf1]
    rfl
  · change (if (s.getMem 0x1100#64).ult 312#64 then 1#64 else 0#64) = _
    rw [h3, BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt hf3]
    rfl

theorem path_classify (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x27b0#64 ∧
      t.getReg .x6 = (if decide (p.lf1.val < 960) then 1#64 else 0#64) ∧
      t.getReg .x7 = (if decide (p.lf3.val < 312) then 1#64 else 0#64) ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem := by
  obtain ⟨t, hs, hp, h6, h7, a, b, c, _, _, _, ra, hm, _⟩ := path_classify_frame s p hpc h1 h3
  exact ⟨t, hs, hp, h6, h7, a, b, c, ra, hm⟩

/-- The flags count the shallow leaves; the classification bits mark the deep ones. -/
private theorem path_flags (p : HTPos) :
    p.flags = (if decide (p.lf1.val < 960) then 0 else 1) + (if decide (p.lf3.val < 312) then 0 else 2) := by
  by_cases a : p.lf1.val < 960 <;> by_cases b : p.lf3.val < 312 <;>
    simp [HTPos.flags, shallow, htDeep, a, b, Nat.not_le_of_lt, Nat.le_of_not_gt]

shrincs_block pathOffsetBlock := symRun {} (pathCut 11 5) (pathPC 11) 5

/-- Invert the two deep bits and bias the digit cursor by one word per shallow leaf. -/
private theorem path_offsets (s : MachineState) (n : Nat) (c1 c3 : Bool)
    (h6 : s.getReg .x6 = if c1 then 1#64 else 0#64)
    (h7 : s.getReg .x7 = if c3 then 1#64 else 0#64)
    (hf : n = (if c1 then 0 else 1) + (if c3 then 0 else 2)) :
    let t := pathOffsetBlock.res.toState s
    t.getReg .x17 = BitVec.ofNat 64 (8 * (n % 2)) ∧
    t.getReg .x29 = BitVec.ofNat 64 (8 * (n / 2)) ∧
    t.getReg .x15 = BitVec.ofNat 64 (8 * (n % 2 + n / 2)) := by
  intro t
  change ((s.getReg .x6 ^^^ 1#64) <<< 3) = BitVec.ofNat 64 (8 * (n % 2)) ∧
    ((s.getReg .x7 ^^^ 1#64) <<< 3) = BitVec.ofNat 64 (8 * (n / 2)) ∧
    ((s.getReg .x6 ^^^ 1#64) <<< 3) + ((s.getReg .x7 ^^^ 1#64) <<< 3) =
      BitVec.ofNat 64 (8 * (n % 2 + n / 2))
  rw [h6, h7, hf]
  cases c1 <;> cases c3 <;> exact ⟨rfl, rfl, rfl⟩

/-- Every classification reaches the common route after exactly sixteen instructions. -/
theorem path_dispatch_frame (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t k, k ≤ 16 ∧ Steps verifyImage s k k t ∧
      t.pc = pathRouteEntry ⟨p.flags, (slot_mod_spec p).1⟩ ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x5 = 2640#64 ∧ t.getReg .x19 = 300#64 ∧ t.getReg .x28 = 16384#64 ∧
      t.getReg .x17 = BitVec.ofNat 64 (8 * (p.flags % 2)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (8 * (p.flags / 2)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * (p.flags % 2 + p.flags / 2)) ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem ∧ RegsPreserved allClob s t := by
  obtain ⟨u, hstep, hp, h6, h7, a, b, c, d, e, g, ra, hm, ru⟩ := path_classify_frame s p hpc h1 h3
  let t := pathOffsetBlock.res.toState u
  have hs := symRun_sound pathOffsetBlock (pathCodeAt 11 5 (by decide)) u hp trivial
  have rt : RegsPreserved allClob u t := SymState.regsPreserved rfl u _
  obtain ⟨u17, u29, u15⟩ := path_offsets u p.flags _ _ h6 h7 (path_flags p)
  exact ⟨t, 16, le_rfl, hstep.trans hs, rfl, a, b, c, d, e, g, u17, u29, u15, ra, hm,
    ru.trans rt (fun _ h => h) (fun _ h => h)⟩

theorem path_dispatch (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t k, k ≤ 16 ∧ Steps verifyImage s k k t ∧
      t.pc = pathRouteEntry ⟨p.flags, (slot_mod_spec p).1⟩ ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem := by
  obtain ⟨t, k, hk, hs, hp, a, b, c, _, _, _, _, _, _, ra, hm, _⟩ := path_dispatch_frame s p hpc h1 h3
  exact ⟨t, k, hk, hs, hp, a, b, c, ra, hm⟩

end ShrincsGolfCandidate.S2769.Machine.Survive

-- 2026-12-18, Kasimir. Direct data load for the 2753-byte verifier.
-- Loaded-memory proof adapted from Rod at PR 1008, 95b69c39d6fd,
-- with the slot layout of PR 1012 and the proof conventions of PiHiker,
-- ty-perbole, Sikloon-btc, yukonautominer and matejbester.

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Direct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open WDp.Dual (split_loaded)
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
abbrev diskBase : Nat := 0xfe9cc0
def entry : List (BitVec 32) := [0x0d9010ef#32]
def setup : List (BitVec 32) := [0x00fa0137#32, 0x935ff06f#32]
def disk (extra : List Byte) := extra ++ (List.replicate 4896 (0#8) ++ verifyData)

structure Layout where
  extra : List Byte
  blob : List Byte
  contents : blob = disk extra
  front : List (BitVec 32)
  tail : List (BitVec 32)
  ext : List (BitVec 32)
  plen : front.length = 1589
  tlen : tail.length = 399
  elen : ext.length = 366
  data : extra.length = 36016

def Layout.code (p : Layout) := entry ++ p.front ++ setup ++ p.tail ++ p.ext
def Layout.image (p : Layout) : Image := ⟨p.code, p.blob⟩
def Layout.sub (p : Layout) : Submission := ⟨⟨2753⟩, layout69, fun _ => p.image⟩

attribute [local irreducible] verifyData

private theorem total_length (x y z : List Byte)
    (hx : x.length = 36016) (hy : y.length = 4896) (hz : z.length = 50032) :
    (x ++ (y ++ z)).length = 90944 := by
  rw [List.length_append,List.length_append,hx,hy,hz]

private theorem split_disk {s : MachineState} (x y z : List Byte)
    (hx : x.length = 36016) (hy : y.length = 4896)
    (h : DataAt (x ++ (y ++ z)) diskBase s) :
    DataAt x diskBase s ∧ DataAt z RO_FOLD_ODD s := by
  obtain ⟨first,last⟩ := split_loaded h (by rw [hx])
  have third := (split_loaded last (by rw [hy])).2
  rw [hx,hy] at third
  exact ⟨first,third⟩

private theorem bytes_len (extra : List Byte) (data : extra.length = 36016) :
    (disk extra).length = 90944 :=
  total_length extra (List.replicate 4896 (0#8)) verifyData
    data List.length_replicate verifyData_length

private theorem bytes_split {s : MachineState} (extra : List Byte) (data : extra.length = 36016)
    (h : DataAt (disk extra) diskBase s) :
    DataAt extra diskBase s ∧ RodataAt s :=
  split_disk extra (List.replicate 4896 (0#8)) verifyData data List.length_replicate h

theorem Layout.disk_length (p : Layout) : p.blob.length = 90944 :=
  (congrArg List.length p.contents).trans (bytes_len p.extra p.data)

theorem Layout.split {s : MachineState} (p : Layout) (h : DataAt p.blob diskBase s) :
    DataAt p.extra diskBase s ∧ RodataAt s :=
  bytes_split p.extra p.data (Eq.mp (congrArg (fun z => DataAt z diskBase s) p.contents) h)

theorem Layout.size (p : Layout) : p.image.byteSize = 100372 := by
  change 4*p.code.length + p.blob.length = _
  rw [p.disk_length,Layout.code,List.length_append,List.length_append,List.length_append,
    List.length_append,p.elen,p.tlen,p.plen]
  rfl

theorem Layout.base (p : Layout) : dataBase p.image = diskBase := by
  change 16*((MEMORY_BYTES - p.blob.length)/16) = _
  rw [p.disk_length]
  rfl

theorem Layout.valid (p : Layout) : p.image.Valid p.sub.sizes layout69 := by
  refine ⟨p.size.trans_lt (by decide), ?_⟩
  change LayoutValid layout69 ⟨2753⟩ p.image
  unfold LayoutValid
  rw [p.base]
  decide

theorem Layout.sites (p : Layout) :
    CodeAt p.image VF_PC_vf_start entry ∧ CodeAt p.image 0x28d8#64 setup ∧
    CodeAt p.image VF_PC_boot p.ext := by
  refine ⟨?_,?_,?_⟩
  · apply CodeAt.of_append (pre := []) (post := p.front ++ setup ++ p.tail ++ p.ext)
    · simp [Layout.image,Layout.code,List.append_assoc]
    · rfl
    · decide
  · apply CodeAt.of_append (pre := entry ++ p.front) (post := p.tail ++ p.ext)
    · simp [Layout.image,Layout.code,List.append_assoc]
    · rw [List.length_append,p.plen]; rfl
    · rw [List.length_append,p.plen]; decide
  · apply CodeAt.of_append (pre := entry ++ p.front ++ setup ++ p.tail) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_append,List.length_append,List.length_append,p.plen,p.tlen]; rfl
    · rw [List.length_append,List.length_append,List.length_append,p.plen,p.tlen,p.elen]; decide

private def loadedVerify (base : Nat) (data : List Byte) (msg : Message) (pk : PublicKey)
    (sig : Bytes 2753) : MachineState :=
  let d := RodInit.dataSt base data
  let m := d.writeBytesAsWords 48#64 (bytes msg)
  let p := m.writeBytesAsWords 32#64 (bytes pk)
  (p.writeBytesAsWords 80#64 (bytes sig)).setReg .x2 (BitVec.ofNat 64 base)

private theorem fold_image (image : Image) (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    initialState ⟨⟨2753⟩, layout69, fun _ => image⟩ .verify (msg, pk, sig) =
      loadedVerify (dataBase image) image.data msg pk sig := rfl

private theorem loaded_spec (data : List Byte) (hlen : data.length = 90944)
    (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := loadedVerify diskBase data msg pk sig
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 diskBase ∧
      PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 2753 = sig ∧ DataAt data diskBase s ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < diskBase → s.getMem a = 0 := by
  unfold loadedVerify
  set d := RodInit.dataSt diskBase data with hd
  set s1 := d.writeBytesAsWords 48#64 (bytes msg) with h1
  set s2 := s1.writeBytesAsWords 32#64 (bytes pk) with h2
  let s3 := s2.writeBytesAsWords 80#64 (bytes sig)
  let s := s3.setReg .x2 (BitVec.ofNat 64 diskBase)
  have mem : ∀ a, s.getMem a = s3.getMem a := fun _ => rfl
  have memSig (a : Word) (h : a.toNat < 80 ∨ 2833 ≤ a.toNat) : s3.getMem a = s2.getMem a :=
    RodInit.load_ne s2 80 2753 _ _ (RodInit.len_bytes sig) (by decide) h
  have memPk (a : Word) (h : 48 ≤ a.toNat) : s2.getMem a = s1.getMem a :=
    RodInit.load_ne s1 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have memMsg (a : Word) (h : 80 ≤ a.toNat) : s1.getMem a = d.getMem a :=
    RodInit.load_ne d 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  change s.pc = _ ∧ s.getReg .x2 = _ ∧ PkInMem s pk ∧ MsgInMem s msg ∧
    readBuffer s 80 2753 = sig ∧ DataAt data diskBase s ∧ _
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s, s3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]
    rfl
  · exact ⟨(mem _).trans ((memSig _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (mem _).trans ((memSig _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩
  · intro i hi
    have addr : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [mem, memSig _ (.inl (by omega)), memPk _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · exact RodInit.load_readBuffer s2 80 sig rfl (by decide)
  · intro i hi
    have hindex : 8 * i < 90944 := hlen ▸ hi
    have addr : (BitVec.ofNat 64 (diskBase + 8 * i)).toNat = diskBase + 8 * i :=
      bv_ofNat_toNat_of_lt (by unfold diskBase; omega)
    have hb : 2833 ≤ (BitVec.ofNat 64 (diskBase + 8 * i)).toNat := by rw [addr]; unfold diskBase; omega
    rw [mem, memSig _ (.inr hb), memPk _ (by omega), memMsg _ (by omega)]
    exact RodInit.load_word data i diskBase initialMachine (by rw [hlen]; decide) hi
  · intro a ha hb
    rw [mem, memSig _ (.inr ha), memPk _ (by omega), memMsg _ (by omega)]
    exact RodInit.data_zero diskBase 90944 _ _ hlen (by decide) hb

shrincs_block directEntry := symRun {} entry VF_PC_vf_start 1
shrincs_block directSetup := symRun {} setup 0x28d8#64 2

private theorem after_load (p : Layout) (msg : Message) (pk : PublicKey) (sig : Bytes 2753)
    (s : MachineState)
    (st : s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 diskBase ∧
      PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 2753 = sig ∧ DataAt p.blob diskBase s ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < diskBase → s.getMem a = 0) :
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧
      DataAt p.extra diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hp,_,hpk,hmsg,hsig,hraw,hzero⟩ := st
  obtain ⟨ha,hb,_⟩ := p.sites
  let u := directEntry.res.toState s
  let t := directSetup.res.toState u
  have e := symRun_sound directEntry ha s hp
    (by simp [Result.obligs,directEntry.res,Oblig.all])
  have f := symRun_sound directSetup hb u rfl
    (by simp [Result.obligs,directSetup.res,Oblig.all])
  obtain ⟨hx,hro⟩ := p.split hraw
  refine ⟨t,e.trans f,rfl,rfl,rfl,hpk,hmsg,hsig,hro,hx,?_⟩
  exact fun a lo hi => hzero a lo (by unfold diskBase; omega)

theorem Layout.start (p : Layout) (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState p.sub .verify (msg, pk, sig)
    ∃ t, Steps p.image s 3 3 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧
      DataAt p.extra diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  let s := initialState p.sub .verify (msg, pk, sig)
  have hs : s = loadedVerify diskBase p.blob msg pk sig :=
    (fold_image p.image msg pk sig).trans
      (congrArg (fun base => loadedVerify base p.blob msg pk sig) p.base)
  apply after_load p msg pk sig s
  rw [hs]
  exact loaded_spec p.blob p.disk_length msg pk sig

end ShrincsGolfCandidate.S2769.Machine.Survive.Direct
