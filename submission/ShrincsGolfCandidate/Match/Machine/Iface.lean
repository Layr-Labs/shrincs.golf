-- Modified 2026-12-19 (Yukon, size trim 3): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, verify VS): groups 0, 1 and 34..42 run as op bytes through the interpreter (`op_fetch`, `op_big`, `op_digit`, `op_510`, `op_div`, `op_end`, `interp_digits`, `interp_group`); `UnpackSpec` takes `TableAt` and allows 17,564 cycles; the suffix decoder takes 7,524 steps / 13,470 cycles; the malformed-wire rejections take 124,573 and 110,923 cycles.
-- Modified 2026-12-19 (Yukon, verify VT): `UnpackSpec` allows 17,214 cycles and the write range 0x1090..0x10e8; the shared scan sits 57 words lower (unpack word 236); the path code moved down 57 words.
-- Modified 2026-12-19 (Yukon, verify T2): the start-up takes 105,730 steps and 110,860 cycles: the two early rejects cost 110,879 and 124,179 cycles.
-- Modified 2026-12-19 (Yukon, verify V2): the start-up takes 104,403 steps: rejections take 117,722 and 104,422 cycles.
-- Modified 2026-12-19 (Yukon, verify V1): the start-up takes 104,400 steps: the malformed-wire rejections take 117,719 and 104,419 cycles.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); it replaces bruce-104's PR 1025 version (compact verifier entry and scaled dictionary arithmetic, 10,508 bytes) together with its header line; verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the start-up takes 114,159 steps: the malformed-wire rejections take 127,478 and 114,178 cycles.
-- Modified 2026-12-18 (Yukon, verify tramp): the start-up takes 114,157 steps: the malformed-wire rejections take 127,476 and 114,176 cycles.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): the verifier start-up is 1,588 steps longer (114,155): the reject paths take 127,474 and 114,174 cycles; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): the verifier start-up is 1,853 steps longer (112,567): the reject paths take 125,886 and 112,586 cycles; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): the verifier start-up is 6 steps shorter (110,714): the reject paths take 124,033 and 110,733 cycles; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): the verifier start-up is 9 steps shorter (110,720): the reject paths take 124,039 and 110,739 cycles; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): the verifier start-up is 60 steps shorter (110,729): the reject paths take 124,048 and 110,748 cycles; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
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
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Use the compact read-only data layout. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Machine.PkMath
import ShrincsGolfCandidate.Match.Machine.VdpStart
import ShrincsGolfCandidate.Match.CodeWDig


namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 S_BYTES = sig → StackOK s 80 → (s.getReg .x2).toNat ≤ RODATA_LO →
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps legacyVerifyImage s k cyc t ∧ Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x30a0), stk s 80] ∧
      match decodeSig sig with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p

structure DigMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)

def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (gd : GoodDigest), s.pc = VF_PC_path_slots → RodataAt s → readBuffer s 80 S_BYTES = sig → decodeSig sig = some p →
    SigInMem s p → DigMem s gd →
    ∃ t k cyc, k ≤ 1700 ∧ cyc ≤ 1700 ∧ Steps legacyVerifyImage s k cyc t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧
      if padOK gd.pos p then t.getReg .x10 = 1#64 ∧ SlotsInMem t gd.pos p else t.getReg .x10 = 0#64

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

structure RawSigAt (s : MachineState) (x : RawFields) : Prop where
  salt : W2At s 0x1060#64 x.salt
  digits : ∀ i < 179, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * i)) = BitVec.ofNat 64 (x.digits.getD i 0)
  nonces : ∀ i < 5, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * i)) = BitVec.ofNat 64 (x.digits.getD i 0)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (x.chains i)
  top : W2At s 0x1090#64 x.topQuot
  carried : ∀ l : Fin 4, W2At s (BitVec.ofNat 64 (0x10a0 + 16 * l.val)) (x.carriedQuot l)

def UnpackSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → TableAt s → readBuffer s 80 2754 = sig →
    ∃ t k cyc, k ≤ 17564 ∧ cyc ≤ 17564 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10e8), (0x1a20, 0x1a48),
        (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)] s t ∧
      match decodeSig sig with
      | none => t.pc = VF_PC_vf_fail
      | some _ => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
          ∃ ds, FracCodec.decodeChecked smallRad (sig.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
            RawSigAt t (rawFields sig ds)

def PathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (pos : HTPos),
    s.pc = VF_PC_path_slots → readBuffer s 80 2754 = sig → decodeSig sig = some p →
    s.getMem 0x10f0#64 = BitVec.ofNat 64 pos.lf1.val →
    s.getMem 0x1100#64 = BitVec.ofNat 64 pos.lf3.val →
    (∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)) →
    ∃ t k cyc, k ≤ 2258 ∧ cyc ≤ 2258 ∧ Steps verifyImage s k cyc t ∧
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

theorem unpack_salt_prefix (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) :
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

theorem unpack_salt_reject (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw)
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
    CodeAt verifyImage (suffixPC (158 + k)) (suffixScanCut k n) := by
  have hc := CodeAt.sub codeAt_suffixShared k n h
  rwa [suffixPC_add] at hc

private theorem codeAt_suffixHalf (h : Nat) (hh : h < 2) :
    CodeAt verifyImage (suffixPC (170 - 6 * h)) (suffixHalfCode h) := by
  interval_cases h
  · exact codeAt_suffixScanCut 12 6 (by decide)
  · exact codeAt_suffixScanCut 6 6 (by decide)

shrincs_block suffixScanEnter := symRun {} (suffixScanCut 0 6) (suffixPC 158) 6
shrincs_block suffixScanBack := symRun {} (suffixScanCut 18 2) (suffixPC 176) 2

private def scanPos (n : Nat) : Nat := if n = 0 then 178 else 170 - 6 * ((n - 1) % 2)

private theorem scan_enter_facts : ∀ k : Fin 38,
    ((BitVec.ofNat 64 k.val >>> 1) <<< 3) + 0x5000#64 = BitVec.ofNat 64 (0x5000 + 8 * (k.val / 2)) ∧
    (if ((BitVec.ofNat 64 k.val &&& 1#64) == 0#64) = true then suffixPC 170 else suffixPC 164) =
      suffixPC (scanPos (k.val + 1)) := by decide +kernel

private theorem scan_back_facts : ∀ k : Fin 19,
    (if (!(BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64).ult 0x5000#64) = true
      then suffixPC 164 else suffixPC 178) = suffixPC (scanPos (2 * k.val)) ∧
    (k.val ≠ 0 → BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64 =
      BitVec.ofNat 64 (0x5000 + 8 * (k.val - 1))) := by decide +kernel

private theorem suffix_scan_enter (s : MachineState) (m : Nat) (hm : m < 38)
    (hpc : s.pc = suffixPC 158) (hb : s.getReg .x19 = 0x5000#64)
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
  · change (if ((s.getReg .x31 &&& 1#64) == 0#64) = true then suffixPC 170 else suffixPC 164) = _
    rw [h31]
    exact e2
  · rw [h6, h31, hb]
    exact e1

private theorem suffix_scan_back (s : MachineState) (k : Nat) (hk : k < 19)
    (hpc : s.pc = suffixPC 176) (hb : s.getReg .x19 = 0x5000#64)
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
      then suffixPC 164 else suffixPC 178) = _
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
      t.pc = suffixPC 178 ∧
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
    have hpos : scanPos (n + 1) = 170 - 6 * (n % 2) := by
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
    have hpu : u.pc = suffixPC (176 - 6 * (n % 2)) := by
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

theorem suffix_scan (s : MachineState) (n N d : Nat) (h1 : 1 ≤ n) (hn : n ≤ 38)
    (hp : s.pc = suffixPC 158) (hb : s.getReg .x19 = 0x5000#64)
    (hd : 0 < d) (hd32 : d < 2 ^ 32) (hdiv : s.getReg .x5 = BitVec.ofNat 64 d)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (n - 1)) (hN : N < 2 ^ (32 * n))
    (hlimbs : ∀ i < 38, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) :
    ∃ t, Steps verifyImage s (6 + 6 * n + 2 * ((n + 1) / 2)) (6 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 178 ∧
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

private theorem scan_return_to (s : MachineState) (dst : Word)
    (hp : s.pc = suffixPC 178) (hr : s.getReg .x28 = dst) (hmask : dst &&& ~~~1#64 = dst) :
    Steps verifyImage s 1 1 (s.setPC dst) := by
  have hc : CodeAt verifyImage (suffixPC 178) [0x000e0067#32] :=
    codeAt_suffixScanCut 20 1 (by decide)
  have hf : fetch verifyImage s = some (.base (.JALR .x0 .x28 0)) :=
    CodeAt.fetch_at hc 0 0x000e0067#32 rfl s (by simpa using hp)
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z, hr]
    exact congrArg s.setPC hmask
  exact Steps.step hf hs (Steps.refl _)

theorem suffix_group_capacity (i : Fin 43) :
    suffixLimits.getD i.val 0 < 2 ^ (32 * suffixLimbCounts.getD i.val 0) := by
  fin_cases i <;> decide +kernel

abbrev VF_PC_unpack_canonical : Word := suffixPC 73

private theorem relPC (pc : Word) (n : Nat) :
    (0x1000#64 + BitVec.ofNat 64 n) + (pc - 0x1000#64) = pc + BitVec.ofNat 64 n := by
  rw [BitVec.add_comm (0x1000#64 : Word), BitVec.add_assoc, BitVec.add_comm (0x1000#64 : Word),
    BitVec.sub_add_cancel, BitVec.add_comm]

private theorem suffix_wire_limb (raw : Bytes 2754) (i : Nat) (hi : i < 38) :
    let w := suffixLoadWidth i
    ((raw.extractLsb' (20829 + 32 * i) w).zeroExtend 32) =
      BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20829 1203).toNat i) := by
  intro w
  have he : BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20829 1203).toNat i) =
      (raw.extractLsb' 20829 1203).extractLsb' (32 * i) 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [suffixLimbDigit, BitVec.toNat_ofNat, Nat.mod_mod, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [he]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hj,
    Bool.true_and, Nat.add_assoc]
  have hh : 32 * i + j < 1203 ↔ j < w := by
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

private theorem cut_bit (lo hi : Word) (i : Nat) (h64 : i < 64) :
    ((lo >>> 29) ||| (hi <<< 35)).getLsbD i =
      if i < 35 then lo.getLsbD (29 + i) else hi.getLsbD (i - 35) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split_ifs with h
  · simp only [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · simp only [decide_eq_true h64, decide_eq_false h, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge lo _ (by omega : 64 ≤ 29 + i), Bool.false_or]

private theorem wire_bit (lo hi extra : Word) (i : Nat) (h : i < 128) :
    ((extra ++ hi) ++ lo).getLsbD i = if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) := by
  simp only [BitVec.getLsbD_append]
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

private theorem cut_limb (lo hi extra : Word) (q : Nat) (hq : q < 2) :
    extractWord32 ((lo >>> 29) ||| (hi <<< 35)) q =
      (((extra ++ hi) ++ lo).extractLsb' (29 + 32 * q) 32).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rw [cut_bit lo hi _ (by omega), wire_bit lo hi extra _ (by omega)]
  have e1 : q * 32 + j < 35 ↔ 29 + 32 * q + j < 64 := by omega
  have e2 : 29 + (q * 32 + j) = 29 + 32 * q + j := by omega
  have e3 : q * 32 + j - 35 = 29 + 32 * q + j - 64 := by omega
  rw [e2, e3]
  simp only [e1]

private theorem cut_limb_last (lo hi extra : Word) (q : Nat) (hq : q < 2) :
    extractWord32 ((((lo >>> 29) ||| (hi <<< 35)) <<< 13) >>> 13) q =
      (((extra ++ hi) ++ lo).extractLsb' (29 + 32 * q) (32 - 13 * q)).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_shiftLeft, show 13 + (q * 32 + j) - 13 = q * 32 + j by omega,
    cut_bit lo hi _ (by omega), wire_bit lo hi extra _ (by omega)]
  have e1 : q * 32 + j < 35 ↔ 29 + 32 * q + j < 64 := by omega
  have e2 : 29 + (q * 32 + j) = 29 + 32 * q + j := by omega
  have e3 : q * 32 + j - 35 = 29 + 32 * q + j - 64 := by omega
  rw [e2, e3]
  by_cases h : j < 32 - 13 * q
  · simp only [decide_eq_true h, decide_eq_true (by omega : 13 + (q * 32 + j) < 64),
      decide_eq_false (by omega : ¬ 13 + (q * 32 + j) < 13), Bool.not_false, Bool.true_and, e1]
  · simp only [decide_eq_false h, decide_eq_false (by omega : ¬ 13 + (q * 32 + j) < 64), Bool.false_and]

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
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * k)) >>> 29) |||
            (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (k + 1))) <<< 35)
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
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * k)) >>> 29) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (k + 1))) <<< 35)
      else s.getMem a := by
    intro a
    simp only [t, Result.toState_getMem, suffixCutBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
      a1, b0, show (29#64 : Word).toNat % 64 = 29 from rfl,
      show (35#64 : Word).toNat % 64 = 35 from rfl]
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

private theorem suffix_cut_tail (s : MachineState) (hpc : s.pc = suffixPC 28)
    (hb : s.getReg .x19 = 0x5000#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = suffixPC 32 ∧ RegsPreserved [.x28] s t ∧
      ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (0x5000 + 8 * 18) then
          (s.getMem (BitVec.ofNat 64 (0x5000 + 8 * 18)) <<< 13) >>> 13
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
    show (13#64 : Word).toNat % 64 = 13 from rfl]

private theorem keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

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
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * i)) >>> 29) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (i + 1))) <<< 35) := by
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

theorem suffix_load_run (s : MachineState) (raw : Bytes 2754)
    (hpc : s.pc = VF_PC_suffix) (hraw : readBuffer s 80 2754 = raw)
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
        (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * i)) >>> 29) |||
          (s.getMem (BitVec.ofNat 64 (0xa78 + 8 * (i + 1))) <<< 35) := by
      rw [hlv i hi, hmu, hmu]
    have hoff : (20829 + 32 * j) / 64 = 325 + j / 2 := by omega
    have hmod : (20829 + 32 * j) % 64 = 29 + 32 * (j % 2) := by omega
    have hw1 : (20829 + 32 * j) % 64 + suffixLoadWidth j ≤ 192 := by
      unfold suffixLoadWidth; split_ifs <;> omega
    have hw2 : 20829 + 32 * j + suffixLoadWidth j ≤ 8 * 2754 := by
      unfold suffixLoadWidth; split_ifs <;> omega
    have hwire : ((s.getMem (BitVec.ofNat 64 (80 + 8 * ((20829 + 32 * j) / 64 + 2))) ++
          s.getMem (BitVec.ofNat 64 (80 + 8 * ((20829 + 32 * j) / 64 + 1)))) ++
          s.getMem (BitVec.ofNat 64 (80 + 8 * ((20829 + 32 * j) / 64 + 0)))).extractLsb'
          ((20829 + 32 * j) % 64) (suffixLoadWidth j) =
        raw.extractLsb' (20829 + 32 * j) (suffixLoadWidth j) :=
      sig_window hraw (20829 + 32 * j) (suffixLoadWidth j) hw1 hw2
    rw [hoff, hmod, show 80 + 8 * (325 + j / 2 + 0) = 0xa78 + 8 * (j / 2) by omega,
      show 80 + 8 * (325 + j / 2 + 1) = 0xa78 + 8 * (j / 2 + 1) by omega] at hwire
    have hlimb : (raw.extractLsb' (20829 + 32 * j) (suffixLoadWidth j)).zeroExtend 32 =
        BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20829 1203).toNat j) :=
      suffix_wire_limb raw j hj
    change extractWord32 (t.getMem (BitVec.ofNat 64 (0x5000 + 8 * (j / 2)))) (j % 2) =
      BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20829 1203).toNat j)
    rw [← hlimb, ← hwire, hmt]
    by_cases h18 : j / 2 = 18
    · rw [show suffixLoadWidth j = 32 - 13 * (j % 2) by unfold suffixLoadWidth; split_ifs <;> omega,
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

private def digitRadices : List Nat := [1, 3, 5, 8, 9, 15, 27, 78, 81, 94, 135, 143, 510]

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

def SuffixDigitsAt (s : MachineState) (start : Nat) (digits : List Nat) : Prop :=
  ∀ j < digits.length, s.getMem (BitVec.ofNat 64 (suffixDigitAddr (start + j))) =
    BitVec.ofNat 64 (digits.getD j 0)

private def suffixInitCut (k n : Nat) : List (BitVec 32) := (suffixInitCode.drop k).take n

private theorem codeAt_suffixInitCut (k n : Nat) (h : k + n ≤ 9) :
    CodeAt verifyImage (suffixPC (32 + k)) (suffixInitCut k n) := by
  have hc := CodeAt.sub codeAt_suffixInit k n h
  rwa [suffixPC_add] at hc

shrincs_block suffixInitBlock := symRun {} (suffixInitCut 0 4) (suffixPC 32) 4
shrincs_block suffixDigitAny := symRun {} (suffixInitCut 4 5) (suffixPC 36) 5

private theorem suffix_init (s : MachineState) (hpc : s.pc = suffixPC 32) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = suffixPC 41 ∧
      t.getReg .x14 = suffixPC 36 ∧ t.getReg .x15 = 0xfff800#64 ∧ t.getReg .x30 = s.getReg .x9 ∧
      RegsPreserved [.x14, .x15, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := suffixInitBlock.res.toState s
  have ht : Steps verifyImage s 4 4 t :=
    symRun_sound suffixInitBlock (codeAt_suffixInitCut 0 4 (by decide)) s hpc trivial
  exact ⟨t, ht, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem digit_entry :
    (suffixPC 36 + signExtend12 0) &&& ~~~1#64 = suffixPC 36 := by decide +kernel

private theorem suffixPC_even : ∀ k : Fin 512,
    suffixPC k.val &&& 18446744073709551614#64 = suffixPC k.val := by decide +kernel

private theorem suffix_digit_routine (s : MachineState) (r N j : Nat) (hr : 0 < r) (hr64 : r < 2 ^ 64)
    (hN : N < 2 ^ 64) (hj : j < 179) (ret : Word)
    (hret : ret &&& 18446744073709551614#64 = ret)
    (hpc : s.pc = suffixPC 36) (h5 : s.getReg .x5 = BitVec.ofNat 64 r)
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
    symRun_sound suffixDigitAny (codeAt_suffixInitCut 4 5 (by decide)) s hpc hobl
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

private theorem suffixGroupShape (i : Fin 43) :
    let rs := suffixGroups.getD i.val []
    rs ≠ [] ∧ rs.prod = suffixDivisors.getD i.val 0 ∧ 0 < rs.prod ∧ rs.prod < 2 ^ 32 ∧
      suffixDigitStart i.val + rs.length ≤ 179 ∧ rs.all (digitRadices.contains ·) = true ∧
      suffixDigitStart (i.val + 1) = suffixDigitStart i.val + rs.length := by
  fin_cases i <;> decide +kernel


private def interpCut (k n : Nat) : List (BitVec 32) := (interpCode.drop k).take n

private theorem codeAt_interpCut (k n : Nat) (h : k + n ≤ 16) :
    CodeAt verifyImage (suffixPC (133 + k)) (interpCut k n) := by
  have hc := CodeAt.sub codeAt_interp k n h
  rwa [suffixPC_add] at hc

private def opByte (p : Nat) : Nat := (scriptTable.getD p 0).toNat
private def tableWords : List Word := [0x5eff0305080308e5#64, 0x87c7008f515e4ee4#64, 0x1b011bc605878787#64,
  0x87878787c5878787#64, 0x0587c48787870fc4#64, 0x87878703c3878787#64, 0x87c11b878787c209#64, 0x0087870fc0878787#64]
private def tableWord (p : Nat) : Word := tableWords.getD (p / 8) 0
private theorem tableWords_eq : ∀ j : Fin 8,
    bytesToWordLE ((scriptTable.drop (8 * j.val)).take 8) = tableWords.getD j.val 0 := by decide +kernel
private def fetchNext (b : Nat) : Word := if 192 ≤ b then suffixPC 140 else suffixPC 137
private def fetchSeed (p : Nat) : SymState :=
  ⟨RegFile.init.set .x20 (.c (BitVec.ofNat 64 (0xfc0 + p))),
    [(⟨none, BitVec.ofNat 64 (0xfc0 + 8 * (p / 8))⟩, .c (tableWord p))], []⟩

private def FetchOK (p : Nat) : Prop :=
  ∃ rf, symRunAux {} (interpCut 0 4) (suffixPC 133) 4 (fetchSeed p) =
      some ⟨⟨rf, (fetchSeed p).mem, []⟩, .c (fetchNext (opByte p)), .branch, 4, 4⟩ ∧
    regFilePreserved [.x5, .x20, .x31] rf = true ∧
    rf.get .x5 = .c (BitVec.ofNat 64 (opByte p)) ∧
    rf.get .x20 = .c (BitVec.ofNat 64 (0xfc0 + p + 1)) ∧
    (192 ≤ opByte p → rf.get .x31 = .c (BitVec.ofNat 64 (opByte p - 192)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem fetch_checked (p : Fin 64) : FetchOK p.val := by
  fin_cases p <;> exact ⟨_, rfl, rfl, rfl, rfl, fun h => by first | rfl | exact absurd h (by decide)⟩

set_option maxRecDepth 100000 in
private theorem op_fetch (s : MachineState) (p : Nat) (hp : p < 64) (hpc : s.pc = suffixPC 133)
    (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p)) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = fetchNext (opByte p) ∧
      t.getReg .x5 = BitVec.ofNat 64 (opByte p) ∧ t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧
      (192 ≤ opByte p → t.getReg .x31 = BitVec.ofNat 64 (opByte p - 192)) ∧
      RegsPreserved [.x5, .x20, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨rf, hc, hreg, r5, r20, r31⟩ := fetch_checked ⟨p, hp⟩
  have hw : s.getMem (BitVec.ofNat 64 (0xfc0 + 8 * (p / 8))) = tableWord p :=
    (ht (p / 8) (by rw [scriptTable_length]; omega)).trans (tableWords_eq ⟨p / 8, by omega⟩)
  have hm (a : Word) : memEval s (fetchSeed p).mem a = s.getMem a := by
    show (if a = BitVec.ofNat 64 (0xfc0 + 8 * (p / 8)) then tableWord p else s.getMem a) = s.getMem a
    by_cases he : a = BitVec.ofNat 64 (0xfc0 + 8 * (p / 8))
    · rw [if_pos he, he]; exact hw.symm
    · rw [if_neg he]
  have hseed : (fetchSeed p).toState s (suffixPC 133) = s := by
    refine MachineState.ext' ?_ ?_ rfl hpc.symm rfl rfl rfl rfl
    · funext x
      cases x <;> first | rfl | exact h20.symm
    · funext a
      exact hm a
  have run := (symRunAux_sound {} verifyImage s _ _ _ _ _ hc (codeAt_interpCut 0 4 (by decide))
    (by simp)).1
  rw [hseed] at run
  refine ⟨_, run, rfl, ?_, ?_, ?_, SymState.regsPreserved hreg s _, fun a => hm a⟩
  · rw [Result.toState_getReg]; exact congrArg (fun e : E => e.eval s) r5
  · rw [Result.toState_getReg]; exact congrArg (fun e : E => e.eval s) r20
  · intro hb; rw [Result.toState_getReg]; exact congrArg (fun e : E => e.eval s) (r31 hb)

shrincs_block interpZero := symRun {} (interpCut 4 1) (suffixPC 137) 1
shrincs_block interpBackD := symRun {} (interpCut 6 1) (suffixPC 139) 1
shrincs_block interpBig := symRun {} (interpCut 7 2) (suffixPC 140) 2
shrincs_block interpLi := symRun {} (interpCut 9 2) (suffixPC 142) 2
shrincs_block interpDiv := symRun {} (interpCut 11 3) (suffixPC 144) 3
shrincs_block interpBackS := symRun {} (interpCut 14 1) (suffixPC 147) 1
shrincs_block interpRet := symRun {} (interpCut 15 1) (suffixPC 148) 1

private def bigSeed (k : Nat) : SymState := ⟨RegFile.init.set .x31 (.c (BitVec.ofNat 64 k)), [], []⟩

private def BigOK (k : Nat) : Prop :=
  ∃ rf, symRunAux {} (interpCut 7 2) (suffixPC 140) 2 (bigSeed k) =
      some ⟨⟨rf, [], []⟩, .c (if k = 63 then suffixPC 142 else suffixPC 144), .branch, 2, 2⟩ ∧
    regFilePreserved [.x6, .x31] rf = true ∧ rf.get .x31 = .c (BitVec.ofNat 64 k)

set_option maxRecDepth 100000 in
private theorem big_checked (k : Fin 64) : BigOK k.val := by
  fin_cases k <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem op_big (s : MachineState) (k : Nat) (hk : k < 64) (hpc : s.pc = suffixPC 140)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if k = 63 then suffixPC 142 else suffixPC 144) ∧
      RegsPreserved [.x6, .x31] s t ∧ t.getReg .x31 = BitVec.ofNat 64 k ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨rf, hc, hreg, r31⟩ := big_checked ⟨k, hk⟩
  have hseed : (bigSeed k).toState s (suffixPC 140) = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext x
    cases x <;> first | rfl | exact h31.symm
  have run := (symRunAux_sound {} verifyImage s _ _ _ _ _ hc (codeAt_interpCut 7 2 (by decide))
    (by simp)).1
  rw [hseed] at run
  refine ⟨_, run, rfl, SymState.regsPreserved hreg s _, ?_, fun _ => rfl⟩
  rw [Result.toState_getReg]; exact congrArg (fun e : E => e.eval s) r31

private theorem bv_ne_zero {b : Nat} (h0 : 0 < b) (h : b < 2 ^ 64) : (BitVec.ofNat 64 b == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt h] at this
  simp at this
  omega

set_option maxRecDepth 100000 in
private theorem op_call (s : MachineState) (r N j : Nat) (hr0 : 0 < r) (hr : r < 2 ^ 64)
    (hN : N < 2 ^ 64) (hj : j < 179) (hpc : s.pc = suffixPC 138)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 r) (h14 : s.getReg .x14 = suffixPC 36)
    (hv : s.getReg .x11 = BitVec.ofNat 64 N) (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s 7 13 t ∧ t.pc = suffixPC 133 ∧
      t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧ t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x6, .x11, .x28, .x30] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r) else s.getMem a := by
  have hcall := digit_call_step s (suffixPC 138) 0x00070e67#32 0 rfl (codeAt_interpCut 5 1 (by decide)) hpc
  rw [h14, digit_entry] at hcall
  let u := (s.setReg .x28 (suffixPC 138 + 4#64)).setPC (suffixPC 36)
  have hru : RegsPreserved [.x28] s u := by
    intro x hx
    cases x <;> first | rfl | contradiction
  have hlink : u.getReg .x28 = suffixPC 139 := by
    change suffixPC 138 + 4#64 = _
    rw [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, suffixPC_add]
  obtain ⟨v, hsv, hpv, v11, v30, hrv, hmv⟩ := suffix_digit_routine u r N j hr0 hr hN hj
    (suffixPC 139) (suffixPC_even ⟨139, by omega⟩) rfl ((hru .x5 (by decide)).trans h5)
    ((hru .x11 (by decide)).trans hv) hlink ((hru .x30 (by decide)).trans h30)
  have hsb := symRun_sound interpBackD (codeAt_interpCut 6 1 (by decide)) v hpv trivial
  refine ⟨_, ((hcall.trans hsv).trans hsb).of_eq rfl rfl, rfl, v11, v30, ?_, fun a => ?_⟩
  · exact (hru.trans (c := [.x6, .x11, .x28, .x30]) hrv (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := []) rfl v _) (fun _ h => h) (by simp)
  · change v.getMem a = _
    rw [hmv a]; rfl

set_option maxRecDepth 100000 in
private theorem op_digit (s : MachineState) (p r N j : Nat) (hp : p < 64) (hb : opByte p = r)
    (hr0 : 0 < r) (hr : r < 192) (hN : N < 2 ^ 64) (hj : j < 179)
    (hpc : s.pc = suffixPC 133) (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p))
    (h14 : s.getReg .x14 = suffixPC 36) (hv : s.getReg .x11 = BitVec.ofNat 64 N)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s 12 18 t ∧ t.pc = suffixPC 133 ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x20, .x28, .x30, .x31] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r) else s.getMem a := by
  obtain ⟨u, su, pu, u5, u20, _, ru, mu⟩ := op_fetch s p hp hpc ht h20
  rw [hb] at pu u5
  have pu' : u.pc = suffixPC 137 := by rw [pu, fetchNext, if_neg (by omega)]
  have sv := symRun_sound interpZero (codeAt_interpCut 4 1 (by decide)) u pu' trivial
  let v := interpZero.res.toState u
  have pv : v.pc = suffixPC 138 := by
    simp only [v, Result.toState_pc, interpZero.res, E.eval, CmpOp.eval, u5, bv_ne_zero hr0 (by omega)] <;> rfl
  have g (x : Reg) : v.getReg x = u.getReg x := SymState.regsPreserved (clob := []) rfl u _ x (by simp)
  obtain ⟨t, st, pt, t11, t30, rt, mt⟩ := op_call v r N j hr0 (by omega) hN hj pv
    ((g .x5).trans u5) ((g .x14).trans ((ru .x14 (by decide)).trans h14))
    ((g .x11).trans ((ru .x11 (by decide)).trans hv)) ((g .x30).trans ((ru .x30 (by decide)).trans h30))
  refine ⟨t, ((su.trans sv).trans st).of_eq rfl rfl, pt, ?_, t11, t30, ?_, fun a => ?_⟩
  · exact ((rt .x20 (by decide)).trans (g .x20)).trans u20
  · exact (ru.trans (c := [.x5, .x20, .x31]) (SymState.regsPreserved (clob := []) rfl u _) (fun _ h => h)
      (by simp)).trans rt (by decide) (by decide)
  · rw [mt a]
    by_cases h : a = BitVec.ofNat 64 (suffixDigitAddr j)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact mu a

set_option maxRecDepth 100000 in
private theorem op_510 (s : MachineState) (p N j : Nat) (hp : p < 64) (hb : opByte p = 255)
    (hN : N < 2 ^ 64) (hj : j < 179)
    (hpc : s.pc = suffixPC 133) (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p))
    (h14 : s.getReg .x14 = suffixPC 36) (hv : s.getReg .x11 = BitVec.ofNat 64 N)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s 15 21 t ∧ t.pc = suffixPC 133 ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (N / 510) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x20, .x28, .x30, .x31] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % 510) else s.getMem a := by
  obtain ⟨u, su, pu, _, u20, u31, ru, mu⟩ := op_fetch s p hp hpc ht h20
  rw [hb] at pu u31
  obtain ⟨v, sv, pv, rv, _, mv⟩ := op_big u 63 (by decide) pu (u31 (by decide))
  rw [if_pos rfl] at pv
  have sw := symRun_sound interpLi (codeAt_interpCut 9 2 (by decide)) v pv trivial
  let w := interpLi.res.toState v
  have gv (x : Reg) (hx : x ∉ [.x6, .x31]) : v.getReg x = u.getReg x := rv x hx
  have gw (x : Reg) (hx : x ∉ [.x5]) : w.getReg x = v.getReg x := SymState.regsPreserved rfl v _ x hx
  obtain ⟨t, st, pt, t11, t30, rt, mt⟩ := op_call w 510 N j (by decide) (by decide) hN hj rfl rfl
    ((gw .x14 (by decide)).trans ((gv .x14 (by decide)).trans ((ru .x14 (by decide)).trans h14)))
    ((gw .x11 (by decide)).trans ((gv .x11 (by decide)).trans ((ru .x11 (by decide)).trans hv)))
    ((gw .x30 (by decide)).trans ((gv .x30 (by decide)).trans ((ru .x30 (by decide)).trans h30)))
  refine ⟨t, (((su.trans sv).trans sw).trans st).of_eq rfl rfl, pt, ?_, t11, t30, ?_, fun a => ?_⟩
  · exact ((rt .x20 (by decide)).trans ((gw .x20 (by decide)).trans (gv .x20 (by decide)))).trans u20
  · exact ((ru.trans (c := [.x5, .x6, .x20, .x31]) rv (by decide)
      (by decide)).trans (c := [.x5, .x6, .x20, .x31]) (SymState.regsPreserved (clob := [.x5]) rfl v _) (fun _ h => h)
      (by decide)).trans rt (by decide) (by decide)
  · rw [mt a]
    by_cases h : a = BitVec.ofNat 64 (suffixDigitAddr j)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact (mv a).trans (mu a)

set_option maxRecDepth 100000 in
private theorem op_end (s : MachineState) (p : Nat) (hp : p < 64) (hb : opByte p = 0)
    (hpc : s.pc = suffixPC 133) (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p)) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = s.getReg .x22 &&& ~~~1#64 ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧
      RegsPreserved [.x5, .x20, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, su, pu, u5, u20, _, ru, mu⟩ := op_fetch s p hp hpc ht h20
  rw [hb] at pu u5
  have pu' : u.pc = suffixPC 137 := by rw [pu, fetchNext, if_neg (by omega)]
  have sv := symRun_sound interpZero (codeAt_interpCut 4 1 (by decide)) u pu' trivial
  let v := interpZero.res.toState u
  have pv : v.pc = suffixPC 148 := by
    simp only [v, Result.toState_pc, interpZero.res, E.eval, CmpOp.eval, u5] <;> decide
  have sw := symRun_sound interpRet (codeAt_interpCut 15 1 (by decide)) v pv trivial
  have g (x : Reg) : v.getReg x = u.getReg x := SymState.regsPreserved (clob := []) rfl u _ x (by simp)
  refine ⟨_, ((su.trans sv).trans sw).of_eq rfl rfl, ?_, ?_, ?_, fun a => mu a⟩
  · change v.getReg .x22 &&& ~~~1#64 = _
    rw [g, ru .x22 (by decide)]
  · exact (SymState.regsPreserved (clob := []) rfl v _ .x20 (by simp)).trans ((g .x20).trans u20)
  · exact (ru.trans (c := [.x5, .x20, .x31]) (SymState.regsPreserved (clob := []) rfl u _) (fun _ h => h)
      (by simp)).trans (SymState.regsPreserved (clob := []) rfl v _) (fun _ h => h) (by simp)

set_option maxRecDepth 100000 in
private theorem op_div (s : MachineState) (p n N d a21 : Nat) (hp : p < 64) (hb : opByte p = 192 + (n - 1))
    (h1 : 1 ≤ n) (hn : n ≤ 38) (hd : 0 < d) (hd32 : d < 2 ^ 32) (hN : N < 2 ^ (32 * n))
    (hpc : s.pc = suffixPC 133) (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 a21) (ha21 : a21 % 8 = 0 ∧ a21 + 8 ≤ MEMORY_BYTES)
    (hdv : s.getMem (BitVec.ofNat 64 a21) = BitVec.ofNat 64 d) (hbase : s.getReg .x19 = 0x5000#64)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∃ t, Steps verifyImage s (17 + 6 * n + 2 * ((n + 1) / 2)) (17 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 133 ∧ t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧
      t.getReg .x21 = BitVec.ofNat 64 a21 + 0xfffffffffffffff0#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x20, .x21, .x28, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / d) j) := by
  obtain ⟨u, su, pu, _, u20, u31, ru, mu⟩ := op_fetch s p hp hpc ht h20
  rw [hb] at pu u31
  have hk : n - 1 < 63 := by omega
  have pu' : u.pc = suffixPC 140 := by rw [pu, fetchNext, if_pos (by omega)]
  have u31' : u.getReg .x31 = BitVec.ofNat 64 (n - 1) := by
    rw [u31 (by omega), Nat.add_sub_cancel_left]
  obtain ⟨v, sv, pv, rv, v31, mv⟩ := op_big u (n - 1) (by omega) pu' u31'
  rw [if_neg (by omega)] at pv
  have gv (x : Reg) (hx : x ∉ [.x6, .x31]) : v.getReg x = u.getReg x := rv x hx
  have v21 : v.getReg .x21 = BitVec.ofNat 64 a21 := (gv .x21 (by decide)).trans ((ru .x21 (by decide)).trans h21)
  have hobl : interpDiv.res.obligs v := by
    simp only [Result.obligs, interpDiv.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v21, BitVec.add_zero]
    exact accessValid_of_align8 ha21.1 ha21.2
  have sw := symRun_sound interpDiv (codeAt_interpCut 11 3 (by decide)) v pv hobl
  let w := interpDiv.res.toState v
  have w5 : w.getReg .x5 = BitVec.ofNat 64 d := by
    change v.getMem (v.getReg .x21) = _
    rw [v21]
    exact ((mv _).trans (mu _)).trans hdv
  have w31 : w.getReg .x31 = BitVec.ofNat 64 (n - 1) := v31
  have w19 : w.getReg .x19 = 0x5000#64 := (gv .x19 (by decide)).trans ((ru .x19 (by decide)).trans hbase)
  have w28 : w.getReg .x28 = suffixPC 147 := rfl
  have w21 : w.getReg .x21 = BitVec.ofNat 64 a21 + 0xfffffffffffffff0#64 := by
    change v.getReg .x21 + 0xfffffffffffffff0#64 = _
    rw [v21]
  have wm : ∀ a, w.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
  obtain ⟨y, sy, py, y11, ry, my, yl⟩ := suffix_scan w n N d h1 hn rfl w19 hd hd32 w5
    w31 hN (fun j hj => by simpa only [suffixLimb, wm] using hlimbs j hj)
  have hret := scan_return_to y (suffixPC 147) py ((ry .x28 (by decide)).trans w28) (suffixPC_even ⟨147, by omega⟩)
  have sb := symRun_sound interpBackS (codeAt_interpCut 14 1 (by decide)) (y.setPC (suffixPC 147)) rfl trivial
  have hwr : RegsPreserved [.x5, .x6, .x20, .x21, .x28, .x31] s w :=
    ((ru.trans (c := [.x5, .x6, .x20, .x31]) rv (by decide)
      (by decide)).trans (SymState.regsPreserved (clob := [.x5, .x21, .x28]) rfl v _) (by decide) (by decide))
  refine ⟨_, ((((su.trans sv).trans sw).trans sy).trans (hret.trans sb)).of_eq
    (by simp only [interpDiv.res, interpBackS.res]; omega)
    (by simp only [interpDiv.res, interpBackS.res]; omega), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ry .x20 (by decide)).trans ((gv .x20 (by decide)).trans u20)
  · exact (ry .x21 (by decide)).trans w21
  · exact y11
  · exact ((hwr.trans (c := [.x5, .x6, .x7, .x11, .x20, .x21, .x28, .x31]) ry (by decide) (by decide)).trans
      (c := [.x5, .x6, .x7, .x11, .x20, .x21, .x28, .x31]) (setPC_regsPreserved [] y _) (fun _ h => h) (by simp)).trans
      (SymState.regsPreserved (clob := []) rfl (y.setPC (suffixPC 147)) _) (fun _ h => h) (by simp)
  · intro a ha
    exact (my a ha).trans (wm a)
  · exact yl

def opOf (r : Nat) : Nat := if r = 510 then 255 else r
def opsOf (i : Nat) : List Nat :=
  (192 + (suffixLimbCounts.getD i 0 - 1)) :: (suffixGroups.getD i []).map opOf

def tablePos (i : Nat) : Nat :=
  if i < 2 then ((List.range i).map fun k => (opsOf k).length).sum
  else 1 + (opsOf 0).length + (opsOf 1).length + ((List.range (i - 34)).map fun k => (opsOf (34 + k)).length).sum

private theorem table_group (i : Fin 43) (hu : suffixInLoop i.val = false) :
    tablePos i.val + (opsOf i.val).length < 64 ∧
    (∀ m < (opsOf i.val).length, opByte (tablePos i.val + m) = (opsOf i.val).getD m 0) ∧
    (i.val ≠ 1 → i.val ≠ 42 → tablePos (i.val + 1) = tablePos i.val + (opsOf i.val).length) := by
  revert hu
  fin_cases i <;> decide +kernel

private theorem table_ends : tablePos 1 + (opsOf 1).length = 13 ∧ opByte 13 = 0 ∧ tablePos 34 = 14 ∧
    tablePos 42 + (opsOf 42).length = 63 ∧ opByte 63 = 0 ∧ tablePos 0 = 0 := by decide +kernel

def digitSteps (rs : List Nat) : Nat := (rs.map fun r => if r = 510 then 15 else 12).sum
def digitCycles (rs : List Nat) : Nat := (rs.map fun r => if r = 510 then 21 else 18).sum

private theorem table_keep {s t : MachineState} (h : TableAt s)
    (hm : ∀ a : Word, 0xfc0 ≤ a.toNat → a.toNat < 0x1000 → t.getMem a = s.getMem a) : TableAt t := by
  intro j hj
  rw [scriptTable_length] at hj
  rw [hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact h j (by rw [scriptTable_length]; omega)

private theorem op_radix (s : MachineState) (p r N j : Nat) (hp : p < 64) (hb : opByte p = opOf r)
    (hr : r ∈ digitRadices) (hN : N < 2 ^ 64) (hj : j < 179)
    (hpc : s.pc = suffixPC 133) (ht : TableAt s) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p))
    (h14 : s.getReg .x14 = suffixPC 36) (hv : s.getReg .x11 = BitVec.ofNat 64 N)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s (if r = 510 then 15 else 12) (if r = 510 then 21 else 18) t ∧ t.pc = suffixPC 133 ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x20, .x28, .x30, .x31] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r) else s.getMem a := by
  by_cases h510 : r = 510
  · subst h510
    simpa only [if_true] using op_510 s p N j hp hb hN hj hpc ht h20 h14 hv h30
  · have hr' : 0 < r ∧ r < 192 := by
      simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rw [opOf, if_neg h510] at hb
    simpa only [h510, if_false] using op_digit s p r N j hp hb hr'.1 hr'.2 hN hj hpc ht h20 h14 hv h30

private theorem interp_digits (rs : List Nat) :
    ∀ (s : MachineState) (p i N : Nat), p + rs.length ≤ 64 → i + rs.length ≤ 179 →
    (∀ m < rs.length, opByte (p + m) = (rs.map opOf).getD m 0) →
    (∀ r ∈ rs, r ∈ digitRadices) → N < 2 ^ 64 →
    s.pc = suffixPC 133 → TableAt s → s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p) →
    s.getReg .x14 = suffixPC 36 → s.getReg .x11 = BitVec.ofNat 64 N →
    s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr i) →
    ∃ t, Steps verifyImage s (digitSteps rs) (digitCycles rs) t ∧ t.pc = suffixPC 133 ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + p + rs.length) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (i + rs.length)) ∧
      RegsPreserved [.x5, .x6, .x11, .x20, .x28, .x30, .x31] s t ∧
      MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + rs.length))] s t ∧
      SuffixDigitsAt t i (decode rs N) := by
  induction rs with
  | nil =>
    intro s p i N _ _ _ _ _ hp _ h20 _ _ h30
    refine ⟨s, Steps.refl s, hp, by simpa using h20, h30, fun _ _ => rfl, MemEqOutside.refl _ s, ?_⟩
    intro j hj
    simp only [decode_nil, List.length_nil] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons r rs ih =>
    intro s p i N hp hi hops hrs hN hpc ht h20 h14 hn h30
    simp only [List.length_cons] at hp hi
    have hb : opByte p = opOf r := by simpa using hops 0 (by simp)
    obtain ⟨u, hst, hpu, h20u, hq, h30u, hreg, hmem⟩ := op_radix s p r N i (by omega) hb
      (hrs r List.mem_cons_self) hN (by omega) hpc ht h20 h14 hn h30
    have htu : TableAt u := table_keep ht (fun a lo hi' => by
      rw [hmem a, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at hi'
      unfold suffixDigitAddr at hi'
      omega)
    obtain ⟨t, hst', hpt, h20t, h30t, hreg', hmem', hd⟩ := ih u (p + 1) (i + 1) (N / r) (by omega) (by omega)
      (fun m hm => by
        have := hops (m + 1) (by simp; omega)
        rw [show p + (m + 1) = p + 1 + m by omega] at this
        exact this)
      (fun d hd => hrs d (List.mem_cons_of_mem _ hd))
      ((Nat.div_le_self _ _).trans_lt hN) hpu htu h20u ((hreg .x14 (by decide)).trans h14) hq h30u
    have hend : i + (r :: rs).length = i + 1 + rs.length := by
      simp only [List.length_cons]
      omega
    refine ⟨t, (hst.trans hst').of_eq ?_ ?_, hpt, ?_, ?_, hreg.trans hreg' (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · simp only [digitSteps, List.map_cons, List.sum_cons]
    · simp only [digitCycles, List.map_cons, List.sum_cons]
    · rw [h20t, List.length_cons]; congr 1; omega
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

def interpSteps (i : Nat) : Nat :=
  17 + 6 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    digitSteps (suffixGroups.getD i [])

def interpCycles (i : Nat) : Nat :=
  17 + 12 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    digitCycles (suffixGroups.getD i [])

set_option maxRecDepth 100000 in
theorem interp_group (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false) (N : Nat)
    (hpc : s.pc = suffixPC 133) (hro : RodataAt s) (ht : TableAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (h14 : s.getReg .x14 = suffixPC 36)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos i.val))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 1)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)))
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (interpSteps i.val) (interpCycles i.val) t ∧ t.pc = suffixPC 133 ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x20, .x21, .x28, .x30, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart (i.val + 1))) ∧
      t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos i.val + (opsOf i.val).length) ∧
      t.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 2)) := by
  intro rs j
  obtain ⟨hne, hprod, hpos, h32, hlen, hrs, hnext⟩ := suffixGroupShape i
  obtain ⟨htab, hops, _⟩ := table_group i hu
  have hn : 1 ≤ suffixLimbCounts.getD i.val 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38 := by
    have hvalid : ∀ i : Fin 43, 1 ≤ suffixLimbCounts.getD i.val 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38 := by
      decide +kernel
    exact hvalid i
  have hr : ∀ r ∈ rs, r ∈ digitRadices := by
    intro r hr
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hrs r hr)
  change j + rs.length ≤ 179 at hlen
  have hlen' : (opsOf i.val).length = rs.length + 1 := by simp [opsOf, rs]
  have hb0 : opByte (tablePos i.val) = 192 + (suffixLimbCounts.getD i.val 0 - 1) := by
    simpa [opsOf] using hops 0 (by simp [opsOf])
  have hi := i.isLt
  obtain ⟨u, hsu, hpu, u20, u21, u11, hru, hmu, hlu⟩ := op_div s (tablePos i.val) (suffixLimbCounts.getD i.val 0) N
    rs.prod (RODATA_LO - 16 * (i.val + 1)) (by omega) hb0 hn.1 hn.2 hpos h32 hN hpc ht h20 h21
    (by unfold RODATA_LO MEMORY_BYTES; omega) (by rw [hprod]; exact hro.suffixDivisor i.val i.isLt) hbase hlimbs
  have htu : TableAt u := table_keep ht (fun a lo hi' => hmu a (by
    intro rg hrg
    simp only [List.mem_singleton] at hrg
    subst rg
    left; omega))
  obtain ⟨t, hst, hpt, t20, t30, hrt, hmt, hdt⟩ := interp_digits rs u (tablePos i.val + 1) j (N % rs.prod)
    (by omega) hlen (fun m hm => by
      have := hops (m + 1) (by omega)
      rw [show tablePos i.val + (m + 1) = tablePos i.val + 1 + m by omega] at this
      exact this)
    hr ((Nat.mod_lt _ hpos).trans (h32.trans (by decide))) hpu htu (by rw [u20, Nat.add_assoc])
    ((hru .x14 (by decide)).trans h14) u11 ((hru .x30 (by decide)).trans h30)
  have hS : interpSteps i.val = 17 + 6 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + digitSteps rs := rfl
  have hC : interpCycles i.val = 17 + 12 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + digitCycles rs := rfl
  refine ⟨t, (hsu.trans hst).of_eq hS.symm hC.symm, hpt, hru.trans hrt (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hmt a (fun x hx => ha x (List.mem_cons_of_mem _ hx)), hmu a (fun x hx => ha x (by
      simp only [List.mem_singleton] at hx
      subst x
      exact List.mem_cons_self))]
  · intro k hk
    have e : (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))).toNat = 0x5000 + 8 * (k / 2) :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [suffixLimb, hmt _ (by
      simp only [List.mem_singleton, forall_eq, e]
      right
      unfold suffixDigitAddr
      omega)]
    exact hlu k hk
  · simpa only [decode_mod_product] using hdt
  · rw [t30, hnext]
  · rw [t20, hlen']; congr 1; omega
  · rw [(hrt .x21 (by decide)), u21]
    rw [show (0xfffffffffffffff0#64 : Word) = 18446744073709551600#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold RODATA_LO
    change ((16775792 - 16 * (i.val + 1)) % 2 ^ 64 + 18446744073709551600) % 2 ^ 64 = (16775792 - 16 * (i.val + 2)) % 2 ^ 64
    omega


def suffixLoopMask : Nat := 0x4020201

def suffixLoopAdv (i : Nat) : Nat := if suffixLoopMask / 2 ^ (i - 2) % 2 = 1 then 0 else 1

def suffixGroupPos (i : Nat) : Nat :=
  if i = 0 then 41 else if i = 2 then 44 else if suffixInLoop i then 51 else if i = 34 then 68
  else if i = 43 then 70 else 133

private theorem suffixLoopShape (i : Fin 43) (h : suffixInLoop i.val = true) :
    suffixGroups.getD i.val [] = [135, 135, 135, 135] ∧ suffixDivisors.getD i.val 0 = 332150625 ∧
      suffixDigitStart i.val = 4 * i.val + 3 ∧ suffixDigitStart (i.val + 1) = 4 * i.val + 7 ∧
      suffixLimbCounts.getD (i.val + 1) 0 + suffixLoopAdv i.val = suffixLimbCounts.getD i.val 0 ∧
      (1 ≤ suffixLimbCounts.getD (i.val + 1) 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38) ∧
      suffixGroupPos i.val = (if i.val = 2 then 44 else 51) ∧
      suffixGroupPos (i.val + 1) = (if i.val = 33 then 68 else 51) := by
  revert h
  fin_cases i <;> decide +kernel

private theorem suffixPlainPos (i : Fin 43) (h : suffixInLoop i.val = false) :
    suffixGroupPos i.val = (if i.val = 0 then 41 else if i.val = 34 then 68 else 133) ∧
      suffixGroupPos (i.val + 1) = (if i.val = 1 then 44 else if i.val = 42 then 70 else 133) ∧
      (suffixInLoop (i.val + 1) = true → i.val + 1 = 2) := by
  revert h
  fin_cases i <;> decide +kernel

private def suffixLoopCut (k n : Nat) : List (BitVec 32) := (suffixLoopCode.drop k).take n

private theorem codeAt_suffixLoopCut (k n : Nat) (h : k + n ≤ 24) :
    CodeAt verifyImage (suffixPC (44 + k)) (suffixLoopCut k n) := by
  have hc := CodeAt.sub codeAt_suffixLoop k n h
  rwa [suffixPC_add] at hc

shrincs_block suffixLoopSetup := symRun {} (suffixLoopCut 0 7) (suffixPC 44) 7
shrincs_block suffixLoopCall := symRun {} (suffixLoopCut 7 1) (suffixPC 51) 1
shrincs_block suffixLoopDigits := symRun {} (suffixLoopCut 8 14) (suffixPC 52) 14
shrincs_block suffixLoopStep := symRun {} (suffixLoopCut 22 1) (suffixPC 66) 1
shrincs_block suffixLoopBack := symRun {} (suffixLoopCut 23 1) (suffixPC 67) 1

private theorem suffix_loop_setup (s : MachineState) (hpc : s.pc = suffixPC 44) (hro : RodataAt s)
    (hdigits : s.getReg .x9 = 0x4000#64) (h21 : s.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * 3)) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = suffixPC 51 ∧
      t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 suffixLoopMask ∧
      t.getReg .x31 = BitVec.ofNat 64 35 ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr 11) ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) ∧
      RegsPreserved [.x5, .x12, .x13, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hobl : suffixLoopSetup.res.obligs s := by
    simp only [Result.obligs, suffixLoopSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero]
    exact accessValid_of_align8 (by unfold RODATA_LO; omega) (by unfold RODATA_LO MEMORY_BYTES; omega)
  let t := suffixLoopSetup.res.toState s
  have ht : Steps verifyImage s 7 7 t :=
    symRun_sound suffixLoopSetup (codeAt_suffixLoopCut 0 7 (by decide)) s hpc hobl
  have h30 : t.getReg .x30 = s.getReg .x9 + 88#64 := rfl
  have h13 : t.getReg .x13 = s.getReg .x9 + 1112#64 := rfl
  have h5 : t.getReg .x5 = s.getMem (s.getReg .x21) := rfl
  refine ⟨t, ht, rfl, ?_, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · rw [h5, h21]; exact hro.suffixDivisor 2 (by decide)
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

private theorem suffix_loop_digits (s : MachineState) (j r m : Nat) (hj : j + 4 ≤ 179)
    (hr : r < 332150625) (hm : m < 2 ^ 64)
    (hpc : s.pc = suffixPC 52) (hv : s.getReg .x11 = BitVec.ofNat 64 r)
    (h29 : s.getReg .x29 = 135#64) (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 m) :
    ∃ t, Steps verifyImage s 14 32 t ∧
      t.pc = (if m % 2 = 1 then suffixPC 67 else suffixPC 66) ∧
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
    symRun_sound suffixLoopDigits (codeAt_suffixLoopCut 8 14 (by decide)) s hpc hobl
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (suffixDigitAddr (j + 3)) then BitVec.ofNat 64 (r / 135 / 135 / 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 2)) then BitVec.ofNat 64 (r / 135 / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) then BitVec.ofNat 64 (r / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (r % 135)
      else s.getMem a := by
    intro a
    simp only [t, Result.toState_getMem, suffixLoopDigits.res, memEval, Addr.eval, E.eval, BinOp.eval,
      k0, k1, k2, k3, d1, d2, d3, m0, m1, m2]
  have hpcv : t.pc = if m % 2 = 1 then suffixPC 67 else suffixPC 66 := by
    change (if (s.getReg .x12 &&& 1#64 != 0#64) = true then suffixPC 67 else suffixPC 66) = _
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

private theorem suffix_loop_group (s : MachineState) (i : Fin 43) (hin : suffixInLoop i.val = true) (N : Nat)
    (hpc : s.pc = suffixPC 51) (hbase : s.getReg .x19 = 0x5000#64)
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
      t.pc = suffixPC (if i.val = 33 then 68 else 51) ∧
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
    symRun_sound suffixLoopCall (codeAt_suffixLoopCut 7 1 (by decide)) s hpc trivial
  have hru : RegsPreserved [.x28] s u := SymState.regsPreserved rfl s _
  have hpu : u.pc = suffixPC 158 := rfl
  obtain ⟨w, hst, hpw, hrem, hregs, hmw, hl⟩ := suffix_scan u n N 332150625 hn0 hn hpu
    ((hru .x19 (by decide)).trans hbase) (by decide) (by decide)
    ((hru .x5 (by decide)).trans h5) ((hru .x31 (by decide)).trans h31) hN (fun k hk => hlimbs k hk)
  have hlk : w.getReg .x28 = suffixPC 52 := (hregs .x28 (by decide)).trans rfl
  have hret := scan_return_to w (suffixPC 52) hpw hlk (by decide)
  have hsw : RegsPreserved [.x6, .x7, .x11, .x28] s w := hru.trans hregs (by decide) (by decide)
  have hjlen : j + 4 ≤ 179 := by omega
  obtain ⟨y, hsy, hpy, hy30, hy12, hry, hmy, hdy⟩ :=
    suffix_loop_digits (w.setPC (suffixPC 52)) j (N % 332150625) m hjlen (Nat.mod_lt _ (by decide)) hm rfl
      hrem ((hsw .x29 (by decide)).trans h29) ((hsw .x30 (by decide)).trans h30)
      ((hsw .x12 (by decide)).trans h12)
  have hsy' : RegsPreserved [.x6, .x7, .x11, .x12, .x28, .x30] s y :=
    RegsPreserved.trans (t := w.setPC (suffixPC 52)) hsw hry (by decide) (by decide)
  have hy31 : y.getReg .x31 = BitVec.ofNat 64 (n - 1) := (hsy' .x31 (by decide)).trans h31
  -- step the scan entry unless the mask bit keeps it
  obtain ⟨z, hsz, hpz, hrz, hmz, hz31⟩ : ∃ z,
      Steps verifyImage y (suffixLoopAdv i.val) (suffixLoopAdv i.val) z ∧
      z.pc = suffixPC 67 ∧ RegsPreserved [.x31] y z ∧ (∀ a, z.getMem a = y.getMem a) ∧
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
        symRun_sound suffixLoopStep (codeAt_suffixLoopCut 22 1 (by decide)) y hpy trivial
      refine ⟨z, hz, rfl, SymState.regsPreserved rfl y _, fun _ => rfl, ?_⟩
      change y.getReg .x31 + 18446744073709551615#64 = _
      rw [hy31, show n - 1 = (suffixLimbCounts.getD (i.val + 1) 0 - 1) + 1 by omega]
      exact bv_ofNat_pred _
  -- the closing branch
  let t := suffixLoopBack.res.toState z
  have ht : Steps verifyImage z 1 1 t :=
    symRun_sound suffixLoopBack (codeAt_suffixLoopCut 23 1 (by decide)) z hpz trivial
  have hrt : RegsPreserved [] z t := SymState.regsPreserved rfl z _
  have hz30 : z.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 4)) := (hrz .x30 (by decide)).trans hy30
  have hz13 : z.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) :=
    (hrz .x13 (by decide)).trans ((hsy' .x13 (by decide)).trans h13)
  have hpt : t.pc = suffixPC (if i.val = 33 then 68 else 51) := by
    change (if (z.getReg .x30 != z.getReg .x13) = true then suffixPC 51 else suffixPC 68) = _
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

def suffixPlainSteps (i : Nat) : Nat :=
  (if i = 0 then 3 else if i = 34 then 2 else 0) + interpSteps i + (if i = 1 ∨ i = 42 then 6 else 0)

def suffixPlainCycles (i : Nat) : Nat :=
  (if i = 0 then 3 else if i = 34 then 2 else 0) + interpCycles i + (if i = 1 ∨ i = 42 then 6 else 0)

def suffixGroupSteps (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 7 else 0) + suffixLoopSteps i else suffixPlainSteps i

def suffixGroupCycles (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 7 else 0) + suffixLoopCycles i else suffixPlainCycles i

def suffixClob : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x20, .x21, .x22, .x28, .x29, .x30, .x31]

private def SuffixLoopInv (i : Nat) (t : MachineState) : Prop :=
  (t.getReg .x14 = suffixPC 36 ∧ t.getReg .x15 = 0xfff800#64 ∧
    t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i))) ∧
  (suffixInLoop i = true → i ≠ 2 →
    t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
    t.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i - 2)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i 0 - 1) ∧
    t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i)) ∧
    t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139)) ∧
  t.getReg .x18 = 0x1000#64 ∧
  (i < 43 → suffixInLoop i = false → i ≠ 0 → i ≠ 34 →
    t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos i) ∧
    t.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * (i + 1)) ∧
    t.getReg .x22 = suffixPC (if i < 34 then 44 else 70)) ∧
  (i = 2 → t.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * 3)) ∧
  ((suffixInLoop i = true ∨ i = 34) → t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos 34))

shrincs_block scriptCallA := symRun {} ((scriptCode.drop 0).take 3) (suffixPC 41) 3
shrincs_block scriptCallB := symRun {} ((scriptCode.drop 27).take 2) (suffixPC 68) 2

private theorem codeAt_scriptCut (k n : Nat) (h : k + n ≤ 29) :
    CodeAt verifyImage (suffixPC (41 + k)) ((scriptCode.drop k).take n) := by
  have hc := CodeAt.sub codeAt_script k n h
  rwa [suffixPC_add] at hc

private theorem suffix_group_any (s : MachineState) (i : Fin 43) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupPos i.val)) (hro : RodataAt s) (ht : TableAt s)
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
  obtain ⟨⟨h14, h15, h30s⟩, hinv, h18, hint, h2, h34⟩ := hinv
  by_cases hin : suffixInLoop i.val = true
  · obtain ⟨_, _, _, _, _, _, hpos, hpos'⟩ := suffixLoopShape i hin
    have hsteps : suffixGroupSteps i.val = (if i.val = 2 then 7 else 0) + suffixLoopSteps i.val := by
      simp only [suffixGroupSteps, hin, if_true]
    have hcycles : suffixGroupCycles i.val = (if i.val = 2 then 7 else 0) + suffixLoopCycles i.val := by
      simp only [suffixGroupCycles, hin, if_true]
    obtain ⟨u, hsu, hpu, hru, hmu, h5, h29, h12, h31, h30, h13⟩ :
        ∃ u, Steps verifyImage s (if i.val = 2 then 7 else 0) (if i.val = 2 then 7 else 0) u ∧
          u.pc = suffixPC 51 ∧ RegsPreserved [.x5, .x12, .x13, .x29, .x30, .x31] s u ∧
          (∀ a, u.getMem a = s.getMem a) ∧
          u.getReg .x5 = BitVec.ofNat 64 332150625 ∧ u.getReg .x29 = 135#64 ∧
          u.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i.val - 2)) ∧
          u.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i.val 0 - 1) ∧
          u.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)) ∧
          u.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) := by
      by_cases h2' : i.val = 2
      · rw [hpos, if_pos h2'] at hpc
        obtain ⟨u, hsu, hpu, a5, a29, a12, a31, a30, a13, hru, hmu⟩ :=
          suffix_loop_setup s hpc hro hdigits (h2 h2')
        have e2 : suffixLimbCounts.getD 2 0 = 36 ∧ suffixDigitStart 2 = 11 := by decide +kernel
        rw [if_pos h2', h2', e2.1, e2.2]
        exact ⟨u, hsu, hpu, hru, hmu, a5, a29, a12, a31, a30, a13⟩
      · rw [hpos, if_neg h2'] at hpc
        obtain ⟨a5, a29, a12, a31, a30, a13⟩ := hinv hin h2'
        rw [if_neg h2']
        exact ⟨s, Steps.refl s, hpc, fun _ _ => rfl, fun _ => rfl, a5, a29, a12, a31, a30, a13⟩
    obtain ⟨t, hst, hpt, hrt, hmt, hlt, hdt, b12, b31, b30⟩ := suffix_loop_group u i hin N hpu
      ((hru .x19 (by decide)).trans hbase) h5 h29 h12 h31 h30 h13 hN
      (fun k hk => by simpa only [suffixLimb, hmu] using hlimbs k hk)
    have hr : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t :=
      hru.trans hrt (by decide) (by decide)
    have h20s : s.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos 34) := h34 (.inl hin)
    refine ⟨t, (hsu.trans hst).of_eq hsteps.symm hcycles.symm, ?_, hr.mono (by decide),
      ?_, hlt, hdt, ⟨⟨(hr .x14 (by decide)).trans h14, (hr .x15 (by decide)).trans h15, b30⟩,
        fun _ _ => ⟨(hrt .x5 (by decide)).trans h5, (hrt .x29 (by decide)).trans h29, b12, b31, b30,
          (hrt .x13 (by decide)).trans h13⟩, (hr .x18 (by decide)).trans h18, ?_, ?_, ?_⟩⟩
    · rw [hpt, hpos']
    · intro a ha
      rw [hmt a ha, hmu]
    · intro _ hu' _ h34'
      have : i.val + 1 = 34 ∨ suffixInLoop (i.val + 1) = true := by
        have := i.isLt
        simp only [suffixInLoop, Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
        omega
      rcases this with e | e
      · exact absurd e h34'
      · rw [hu'] at e; cases e
    · intro e
      have := i.isLt
      simp only [suffixInLoop, Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
    · intro _
      exact (hr .x20 (by decide)).trans h20s
  · have hu : suffixInLoop i.val = false := by simpa using hin
    obtain ⟨hpos, hpos', hnl⟩ := suffixPlainPos i hu
    rw [hpos] at hpc
    obtain ⟨htab, _, hnextpos⟩ := table_group i hu
    obtain ⟨e13, z13, e34, e63, z63, e0⟩ := table_ends
    have hi := i.isLt
    -- the script call (groups 0 and 34) or the pointers already in place
    obtain ⟨u, hsu, hpu, u20, u21, u22, hru, hmu⟩ : ∃ u,
        Steps verifyImage s (if i.val = 0 then 3 else if i.val = 34 then 2 else 0)
          (if i.val = 0 then 3 else if i.val = 34 then 2 else 0) u ∧ u.pc = suffixPC 133 ∧
        u.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos i.val) ∧
        u.getReg .x21 = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 1)) ∧
        u.getReg .x22 = suffixPC (if i.val < 34 then 44 else 70) ∧
        RegsPreserved [.x20, .x21, .x22] s u ∧ ∀ a, u.getMem a = s.getMem a := by
      by_cases h0 : i.val = 0
      · rw [if_pos h0] at hpc ⊢
        have st := symRun_sound scriptCallA (codeAt_scriptCut 0 3 (by decide)) s hpc trivial
        refine ⟨_, st, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
        · change s.getReg .x18 + 18446744073709551552#64 = _
          rw [h18, h0, e0]; rfl
        · change s.getReg .x15 + 608#64 = _
          rw [h15, h0]; rfl
        · rw [h0]; rfl
      · rw [if_neg h0] at hpc ⊢
        by_cases h34' : i.val = 34
        · rw [if_pos h34'] at hpc ⊢
          have st := symRun_sound scriptCallB (codeAt_scriptCut 27 2 (by decide)) s hpc trivial
          refine ⟨_, st, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
          · change s.getReg .x20 = _
            rw [h34 (.inr h34'), h34']
          · change s.getReg .x15 + 64#64 = _
            rw [h15, h34']; rfl
          · rw [h34']; rfl
        · rw [if_neg h34'] at hpc ⊢
          obtain ⟨a20, a21, a22⟩ := hint i.isLt hu h0 h34'
          exact ⟨s, Steps.refl s, hpc, a20, a21, a22, fun _ _ => rfl, fun _ => rfl⟩
    have hgu (x : Reg) (hx : x ∉ [.x20, .x21, .x22]) : u.getReg x = s.getReg x := hru x hx
    have htu : TableAt u := table_keep ht (fun a _ _ => hmu a)
    have hrou : RodataAt u := fun k hk => (hmu _).trans (hro k hk)
    obtain ⟨t1, st1, pt1, rt1, mt1, lt1, dt1, t30, t20, t21⟩ := interp_group u i hu N hpu hrou htu
      ((hgu .x19 (by decide)).trans hbase) ((hgu .x14 (by decide)).trans h14) u20 u21
      ((hgu .x30 (by decide)).trans h30s) hN (fun k hk => by simpa only [suffixLimb, hmu] using hlimbs k hk)
    have hr1 : RegsPreserved [.x5, .x6, .x7, .x11, .x20, .x21, .x22, .x28, .x30, .x31] s t1 :=
      hru.trans rt1 (by decide) (by decide)
    have ht1 : TableAt t1 := table_keep htu (fun a lo hi' => mt1 a (by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      have := (suffixGroupShape i).2.2.2.2.1
      rcases hrg with rfl | rfl
      · left; omega
      · left; unfold suffixDigitAddr; omega))
    -- the end op after groups 1 and 42
    obtain ⟨t, st2, pt, rt2, mt2, t20'⟩ : ∃ t,
        Steps verifyImage t1 (if i.val = 1 ∨ i.val = 42 then 6 else 0) (if i.val = 1 ∨ i.val = 42 then 6 else 0) t ∧
        t.pc = suffixPC (if i.val = 1 then 44 else if i.val = 42 then 70 else 133) ∧
        RegsPreserved [.x5, .x20, .x31] t1 t ∧ (∀ a, t.getMem a = t1.getMem a) ∧
        t.getReg .x20 = BitVec.ofNat 64 (0xfc0 + tablePos i.val + (opsOf i.val).length +
          (if i.val = 1 ∨ i.val = 42 then 1 else 0)) := by
      by_cases hend : i.val = 1 ∨ i.val = 42
      · have hp' : tablePos i.val + (opsOf i.val).length < 64 := htab
        have hz : opByte (tablePos i.val + (opsOf i.val).length) = 0 := by
          rcases hend with h | h <;> rw [h]
          · rw [e13]; exact z13
          · rw [e63]; exact z63
        obtain ⟨t, st, pt, t20e, rt, mt⟩ := op_end t1 _ hp' hz pt1 ht1 (by rw [t20, Nat.add_assoc])
        refine ⟨t, by rw [if_pos hend]; exact st, ?_, rt, mt, by rw [if_pos hend, t20e]; congr 1; omega⟩
        rw [pt, (rt1 .x22 (by decide)).trans u22]
        rcases hend with h | h <;> rw [h] <;> decide
      · rw [if_neg hend, if_neg (by tauto), if_neg (by tauto)]
        exact ⟨t1, Steps.refl t1, pt1, fun _ _ => rfl, fun _ => rfl, by rw [t20, if_neg hend, Nat.add_zero]⟩
    have hr : RegsPreserved [.x5, .x6, .x7, .x11, .x20, .x21, .x22, .x28, .x30, .x31] s t :=
      hr1.trans rt2 (fun _ h => h) (by decide)
    have hsteps : suffixGroupSteps i.val = (if i.val = 0 then 3 else if i.val = 34 then 2 else 0) +
        interpSteps i.val + (if i.val = 1 ∨ i.val = 42 then 6 else 0) := by
      simp only [suffixGroupSteps, hu, Bool.false_eq_true, if_false, suffixPlainSteps]
    have hcycles : suffixGroupCycles i.val = (if i.val = 0 then 3 else if i.val = 34 then 2 else 0) +
        interpCycles i.val + (if i.val = 1 ∨ i.val = 42 then 6 else 0) := by
      simp only [suffixGroupCycles, hu, Bool.false_eq_true, if_false, suffixPlainCycles]
    refine ⟨t, ((hsu.trans st1).trans st2).of_eq hsteps.symm hcycles.symm, ?_, hr.mono (by decide),
      fun a ha => (mt2 a).trans ((mt1 a ha).trans (hmu a)), fun k hk => ?_, fun k hk => ?_,
      ⟨⟨(hr .x14 (by decide)).trans h14, (hr .x15 (by decide)).trans h15, (rt2 .x30 (by decide)).trans t30⟩,
        fun hin' h2' => absurd (hnl hin') h2', (hr .x18 (by decide)).trans h18, ?_, ?_, ?_⟩⟩
    · rw [pt, hpos']
    · rw [suffixLimb, mt2]; exact lt1 k hk
    · rw [mt2]; exact dt1 k hk
    · intro hlt hu' h0' h34'
      have hne : ¬(i.val = 1 ∨ i.val = 42) := by
        intro h
        rcases h with h | h
        · rw [h] at hu'; exact absurd hu' (by decide)
        · rw [h] at hlt; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [t20', if_neg hne, Nat.add_zero, hnextpos (fun h => hne (.inl h)) (fun h => hne (.inr h)), Nat.add_assoc]
      · rw [(rt2 .x21 (by decide)).trans t21]
      · rw [(rt2 .x22 (by decide)).trans ((rt1 .x22 (by decide)).trans u22)]
        have : i.val ≠ 33 := by intro h; rw [h] at hu; exact absurd hu (by decide)
        have e : (if i.val < 34 then 44 else 70) = (if i.val + 1 < 34 then 44 else 70) := by split_ifs <;> omega
        rw [e]
    · intro h2'
      have h1 : i.val = 1 := by omega
      rw [(rt2 .x21 (by decide)).trans t21, h1]
    · intro h
      have h1 : i.val = 1 := by
        rcases h with h | h
        · have := hnl h; omega
        · exfalso
          have e : i.val = 33 := by omega
          rw [e] at hu
          exact absurd hu (by decide)
      rw [t20', h1]
      decide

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
    (hpc : s.pc = suffixPC 41) (hro : RodataAt s) (ht : TableAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (h14 : s.getReg .x14 = suffixPC 36) (h15 : s.getReg .x15 = 0xfff800#64)
    (h30 : s.getReg .x30 = 0x4000#64) (h18 : s.getReg .x18 = 0x1000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∀ i ≤ 43, ∃ t,
      Steps verifyImage s (suffixRoundsSteps i) (suffixRoundsCycles i) t ∧
      t.pc = suffixPC (suffixGroupPos i) ∧ RegsPreserved suffixClob s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      N / (suffixPrefix i).prod ≤ suffixLimits.getD i 0 ∧
      (∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / (suffixPrefix i).prod) j)) ∧
      SuffixDigitsAt t 0 (decode (suffixPrefix i) N) ∧ SuffixLoopInv i t ∧ TableAt t := by
  intro i
  induction i with
  | zero =>
    intro _
    have hlim : suffixLimits.getD 0 0 = 2 ^ SMALL_BITS - 1 := rfl
    have hpos : suffixGroupPos 0 = 41 := by decide +kernel
    have h30' : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart 0)) := h30
    refine ⟨s, Steps.refl s, by rw [hpos]; exact hpc, fun _ _ => rfl, MemEqOutside.refl _ s, ?_, ?_, ?_,
      ⟨⟨h14, h15, h30'⟩, fun h => absurd h (by decide), h18, fun _ _ h => absurd rfl h,
        fun h => absurd h (by decide), fun h => by simp [suffixInLoop] at h⟩, ht⟩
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
    obtain ⟨u, hst, hp, hreg, hm, hq, hl, hd, hinv, htu⟩ := ih (by omega)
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
    obtain ⟨t, hst', hp', hreg', hm', hl', hd', hinv'⟩ := suffix_group_any u index q hp hro' htu
      ((hreg .x19 (by decide)).trans hbase) ((hreg .x9 (by decide)).trans hdigits) hinv hqi hl
    have htt : TableAt t := table_keep htu (fun a lo hi' => hm' a (by
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      have := (suffixGroupShape index).2.2.2.2.1
      rcases hrng with rfl | rfl
      · left; omega
      · left; unfold suffixDigitAddr; omega))
    dsimp [index] at hst'
    have hquot : N / (suffixPrefix (i + 1)).prod = q / (suffixGroups.getD i []).prod := by
      rw [suffixPrefix_next index, List.prod_append, ← Nat.div_div_eq_div_mul]
    refine ⟨t, (hst.trans hst').of_eq (suffixRoundsSteps_next i).symm
      (suffixRoundsCycles_next i).symm, hp', hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      hm.trans (suffix_group_frame index hm'), ?_, ?_, ?_, hinv', htt⟩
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

theorem suffix_groups_run (s : MachineState) (N : Nat)
    (hpc : s.pc = suffixPC 32) (hro : RodataAt s) (ht : TableAt s) (h18 : s.getReg .x18 = 0x1000#64)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∃ t, Steps verifyImage s 7524 13470 t ∧ t.pc = suffixPC 70 ∧
      RegsPreserved (.x14 :: .x15 :: suffixClob) s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      suffixLimb t 0 = BitVec.ofNat 32 (N / smallRad.prod) ∧
      SuffixDigitsAt t 0 (decode smallRad N) := by
  obtain ⟨u, hsu, hpu, u14, u15, u30, hru, hmu⟩ := suffix_init s hpc
  have hrou : RodataAt u := fun k hk => (hmu _).trans (hro k hk)
  obtain ⟨t, hst, hp, hreg, hm, hq, hl, hd, _⟩ := suffix_groups_aux u N hpu hrou
    (table_keep ht (fun a _ _ => hmu a))
    ((hru .x19 (by decide)).trans hbase) ((hru .x9 (by decide)).trans hdigits) u14 u15 (u30.trans hdigits)
    ((hru .x18 (by decide)).trans h18) hN
    (fun j hj => by simpa only [suffixLimb, hmu] using hlimbs j hj) 43 le_rfl
  have hpref : suffixPrefix 43 = smallRad := by
    unfold suffixPrefix
    rw [List.take_of_length_le (by rw [suffixGroups_length]), suffixGroups_flatten]
  have hn : suffixRoundsSteps 43 = 7520 := by decide +kernel
  have hcyc : suffixRoundsCycles 43 = 13466 := by decide +kernel
  have hlast : suffixLimits.getD 43 0 = 1 := by decide +kernel
  rw [hpref, hlast] at hq
  rw [hpref] at hl hd
  rw [hn, hcyc] at hst
  rw [show suffixGroupPos 43 = 70 by decide +kernel] at hp
  refine ⟨t, hsu.trans hst, hp, ?_, ?_, ?_, hd⟩
  · exact hru.trans hreg (by decide) (by decide)
  · intro a ha
    exact (hm a ha).trans (hmu a)
  rw [hl 0 (by decide), suffixLimbDigit, show 2 ^ (32 * 0) = 1 from rfl, Nat.div_one,
    Nat.mod_eq_of_lt (show N / smallRad.prod < 2 ^ 32 by omega)]

private def suffixCheckCode : List (BitVec 32) := [0x0009e283#32, 0x00028463#32]
private def suffixRejectCode : List (BitVec 32) := [0xdbdfe06f#32]

shrincs_block suffixCheckBlock := symRun {} suffixCheckCode (suffixPC 70) 2
shrincs_block suffixRejectBlock := symRun {} suffixRejectCode (suffixPC 72) 1

theorem suffix_check (s : MachineState) (x : Nat) (hx : x < 2 ^ 32)
    (hpc : s.pc = suffixPC 70) (hb : s.getReg .x19 = 0x5000#64)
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
  have hbranch : t.pc = if x = 0 then VF_PC_unpack_canonical else suffixPC 72 := by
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

theorem suffix_check_wire (s : MachineState) (N : Nat) (hN : N < 2 ^ SMALL_BITS)
    (hpc : s.pc = suffixPC 70) (hb : s.getReg .x19 = 0x5000#64)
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

theorem execute_bad_suffix (s : MachineState) (N fuel : Nat) (hN : N < 2 ^ SMALL_BITS)
    (hbad : smallRad.prod ≤ N) (hpc : s.pc = suffixPC 70) (hb : s.getReg .x19 = 0x5000#64)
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

theorem unpack_suffix_prefix (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s) (htb : TableAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P) :
    let N := (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat
    ∃ t, Steps verifyImage s 7717 13663 t ∧ t.pc = suffixPC 70 ∧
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
  have htv : TableAt v := table_keep htb (fun a lo hi' => (hm' a (by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; omega)).trans (hm a (by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; omega)))
  obtain ⟨t, hst'', hp'', hreg'', hm'', hq, hd⟩ := suffix_groups_run v N hp' hrov htv
    ((hreg' .x18 (by decide)).trans h18) hbase hdigs (BitVec.isLt _) hl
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

theorem unpack_suffix_checked (s : MachineState) (raw : Sig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s) (htb : TableAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hcanonical : (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat < smallRad.prod) :
    ∃ t, Steps verifyImage s 7719 13665 t ∧ t.pc = VF_PC_unpack_canonical ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x19 = 0x5000#64 ∧ MemEqOutside suffixFrame s t ∧
      W2At t 0x1060#64 (raw.extractLsb' OFF_SALT SALT_BITS).toNat ∧
      SuffixDigitsAt t 0 (decode smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) := by
  obtain ⟨u, hst, hp, hreg, hra, h8, hdigs, h18, hb, hm, hs, hq, hd⟩ := unpack_suffix_prefix s raw hpc hraw hro htb hsalt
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

theorem verify_bad_wire_suffix (msg : Message) (pk : PublicKey) (raw : Sig)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hbad : smallRad.prod ≤ (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) :
    vfSub.run .verify (msg, pk, raw) =
      pure { output := none, cycles := 124573, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, hro, htb, _⟩ := verify_start_init msg pk raw
  obtain ⟨t, hst, hpt, _, _, _, _, _, hb, _, _, hq, _⟩ := unpack_suffix_prefix u raw hpc hraw hro htb hsalt
  obtain ⟨_, hhalt⟩ := execute_bad_suffix t _ (CYCLE_LIMIT - 113497) (BitVec.isLt _) hbad hpt hb hq
  have he := (hstart.trans hst).execute (CYCLE_LIMIT - 113497 + 6)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 113497 + 6) + (105774 + 7717)) s = _ at he
  rw [show (CYCLE_LIMIT - 113497 + 6) + (105774 + 7717) = CYCLE_LIMIT by decide] at he
  change (do
    let execution : Execution ← Riscv.execute verifyImage CYCLE_LIMIT s
    pure (⟨if execution.exit = Exit.success then some () else none, execution.cycles,
      execution.compressions⟩ : RunResult Unit)) = _
  rw [he, hhalt]
  simp [Execution.charge]
  rfl

theorem verify_bad_salt (msg : Message) (pk : PublicKey) (raw : Sig)
    (hbad : SALT_P ≤ (raw.extractLsb' OFF_SALT SALT_BITS).toNat) :
    vfSub.run .verify (msg, pk, raw) =
      pure { output := none, cycles := 110923, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, _, _, _⟩ := verify_start_init msg pk raw
  obtain ⟨_, t, hsalt, hfail, _, _⟩ := unpack_salt_reject u raw hpc hraw hbad
  obtain ⟨v, hhalt⟩ := execute_reject t hfail (CYCLE_LIMIT - 105793)
  have he := (hstart.trans hsalt).execute (CYCLE_LIMIT - 105793 + 3)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 105793 + 3) + (105774 + 16)) s = _ at he
  rw [show (CYCLE_LIMIT - 105793 + 3) + (105774 + 16) = CYCLE_LIMIT by decide] at he
  change (do
    let execution : Execution ← Riscv.execute verifyImage CYCLE_LIMIT s
    pure (⟨if execution.exit = Exit.success then some () else none, execution.cycles,
      execution.compressions⟩ : RunResult Unit)) = _
  rw [he, hhalt]
  simp [Execution.charge]
  rfl

theorem verify_malformed_wire (msg : Message) (pk : PublicKey) (raw : Sig)
    (hbad : decodeSig raw = none) :
    vfSub.run .verify (msg, pk, raw) =
      pure ⟨none, (if (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P then 124573 else 110923), 0⟩ := by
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

abbrev VF_PC_unpack_chains : Word := suffixPC 84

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

theorem unpack_before_chains (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s) (htb : TableAt s)
    (hp : decodeSig raw = some p) :
    ∃ t ds, Steps verifyImage s 7730 13676 t ∧ t.pc = VF_PC_unpack_chains ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = 0x2000#64 ∧
      MemEqOutside ((0x1a20, 0x1a48) :: suffixFrame) s t ∧ readBuffer t 80 2754 = raw ∧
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
    unpack_suffix_checked s raw hpc hraw hro htb hs he.1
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

theorem path_classify_frame (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x2594#64 ∧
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
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x2594#64 ∧
      t.getReg .x6 = (if decide (p.lf1.val < 960) then 1#64 else 0#64) ∧
      t.getReg .x7 = (if decide (p.lf3.val < 312) then 1#64 else 0#64) ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem := by
  obtain ⟨t, hs, hp, h6, h7, a, b, c, _, _, _, ra, hm, _⟩ := path_classify_frame s p hpc h1 h3
  exact ⟨t, hs, hp, h6, h7, a, b, c, ra, hm⟩

private theorem path_flags (p : HTPos) :
    p.flags = (if decide (p.lf1.val < 960) then 0 else 1) + (if decide (p.lf3.val < 312) then 0 else 2) := by
  by_cases a : p.lf1.val < 960 <;> by_cases b : p.lf3.val < 312 <;>
    simp [HTPos.flags, shallow, htDeep, a, b, Nat.not_le_of_lt, Nat.le_of_not_gt]

shrincs_block pathOffsetBlock := symRun {} (pathCut 11 5) (pathPC 11) 5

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
