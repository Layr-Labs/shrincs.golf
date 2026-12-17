-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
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
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → readBuffer s 80 2754 = sig →
    ∃ t k cyc, k ≤ 15797 ∧ cyc ≤ 15797 ∧ Steps verifyImage s k cyc t ∧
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
    s.pc = VF_PC_path_slots → readBuffer s 80 2754 = sig → decodeSig sig = some p →
    s.getMem 0x10f0#64 = BitVec.ofNat 64 pos.lf1.val →
    s.getMem 0x1100#64 = BitVec.ofNat 64 pos.lf3.val →
    (∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)) →
    ∃ t k cyc, k ≤ 1892 ∧ cyc ≤ 1892 ∧ Steps verifyImage s k cyc t ∧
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

/-- A noncanonical salt jumps directly to the verifier rejection code. -/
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

private def limbResult (i : Nat) : Result :=
  let base : E := .reg .x19
  let key : Addr := ⟨some base, BitVec.ofNat 64 (8 * (i / 2))⟩
  let byte := 4 * (i % 2)
  let old := E.ld key.toE
  let lo := E.un (.ld .wu byte) old
  let wide := E.bin .or (.bin .sll (.reg .x11) (.c 32#64)) lo
  let q := E.bin .divu wide (.reg .x5)
  let r := E.bin .remu wide (.reg .x5)
  ⟨⟨((RegFile.init.set .x6 lo).set .x7 q).set .x11 r,
     [(key, .bin (.st .w byte) old q)],
     [.align8 base, .valid ⟨some base, BitVec.ofNat 64 (4 * i)⟩ 4]⟩,
   .c 0x1018#64, .fuel, 6, 12⟩

private theorem limbRun (i : Fin 38) :
    symRun {} (suffixLimbCode i.val) 0x1000#64 6 = some (limbResult i.val) ∧
      allPcIndep (suffixLimbCode i.val) = true := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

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

/-- The six installed limb instructions perform one step of base-2^32 long division. -/
theorem suffix_limb_step (s : MachineState) (pc : Word) (i r d : Nat) (hi : i < 38)
    (hcode : CodeAt verifyImage pc (suffixLimbCode i)) (hpc : s.pc = pc)
    (hbase : s.getReg .x19 = 0x5000#64) (hr : s.getReg .x11 = BitVec.ofNat 64 r)
    (hd : s.getReg .x5 = BitVec.ofNat 64 d) (hrd : r < d) (hd32 : d < 2 ^ 32) :
    let x := (suffixLimb s i).toNat + r * 2 ^ 32
    ∃ t, Steps verifyImage s 6 12 t ∧ t.pc = pc + 24#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (x % d) ∧ RegsPreserved [.x6, .x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j = if j = i then BitVec.ofNat 32 (x / d) else suffixLimb s j := by
  intro x
  let result := limbResult i
  let t := result.st.toState s (pc + 24#64)
  have halign : accessValid (BitVec.ofNat 64 (0x5000 + 4 * i)) 4 = true := by
    simp only [accessValid, rangeValid, bv_ofNat_toNat_of_lt (by omega : 0x5000 + 4 * i < 2 ^ 64),
      Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES]
    omega
  have hobl : result.obligs s := by
    change (s.getReg .x19).toNat % 8 = 0 ∧ accessValid (s.getReg .x19 + BitVec.ofNat 64 (4 * i)) 4 = true
    rw [hbase, show (0x5000#64 : Word) = BitVec.ofNat 64 0x5000 by rfl, bv_ofNat_add]
    exact ⟨rfl, halign⟩
  have hrun := limbRun ⟨i, hi⟩
  have hsteps := symRun_reloc hrun.1 hrun.2 hcode s hpc hobl
  have hnext : (0x1018#64 : Word) + (pc - 0x1000#64) = pc + 24#64 := by
    rw [BitVec.add_comm (0x1018#64 : Word), BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change Steps verifyImage s 6 12 (result.st.toState s (0x1018#64 + (pc - 0x1000#64))) at hsteps
  rw [hnext] at hsteps
  have hregs : RegsPreserved [.x6, .x7, .x11] s t := SymState.regsPreserved rfl s _
  let key := BitVec.ofNat 64 (0x5000 + 8 * (i / 2))
  have hk : s.getReg .x19 + BitVec.ofNat 64 (8 * (i / 2)) = key := by
    rw [hbase]; exact bv_ofNat_add _ _
  have hpos : (4 * (i % 2)) / 4 = i % 2 := by omega
  have hlo : (LoadKind.wu.fromWord (s.getMem key) (4 * (i % 2))) =
      BitVec.ofNat 64 (suffixLimb s i).toNat := by
    simp only [LoadKind.fromWord, hpos, suffixLimb, key, BitVec.zeroExtend]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hor : (s.getReg .x11 <<< 32) ||| LoadKind.wu.fromWord (s.getMem key) (4 * (i % 2)) =
      BitVec.ofNat 64 x := by
    rw [hr, hlo, BitVec.or_comm]
    exact bv_or_shift_eq_add (BitVec.isLt _) (by decide) (by omega)
  have hx : x < 2 ^ 64 := by
    have hl := (suffixLimb s i).isLt
    dsimp [x]
    omega
  have hrem : t.getReg .x11 = BitVec.ofNat 64 (x % d) := by
    simp only [t, result, limbResult, SymState.toState_getReg, RegFile.get, RegFile.set,
      E.eval, Addr.toE, addC_eval, BinOp.eval, UnOp.eval, show (32#64 : Word).toNat % 64 = 32 from rfl, hk]
    rw [hor, hd, rv64_remu_ofNat _ _ hx (by omega) (by omega)]
  have hmem : ∀ a, t.getMem a = if a = key then
      replaceWord32 (s.getMem key) (i % 2) (BitVec.ofNat 32 (x / d)) else s.getMem a := by
    intro a
    simp only [t, result, limbResult, SymState.toState_getMem, memEval, Addr.eval, Addr.toE,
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

private theorem suffix_scan_aux (n : Nat) : ∀ (s : MachineState) (pc : Word) (N d : Nat), n ≤ 38 →
    CodeAt verifyImage pc (suffixScanCode n) → s.pc = pc → s.getReg .x19 = 0x5000#64 →
    0 < d → d < 2 ^ 32 → s.getReg .x5 = BitVec.ofNat 64 d →
    s.getReg .x11 = BitVec.ofNat 64 ((N / 2 ^ (32 * n)) % d) →
    (∀ i < n, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) →
    ∃ t, Steps verifyImage s (6 * n) (12 * n) t ∧ t.pc = pc + BitVec.ofNat 64 (24 * n) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x6, .x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < 38, suffixLimb t i = if i < n then BitVec.ofNat 32 (suffixLimbDigit (N / d) i) else suffixLimb s i := by
  induction n with
  | zero =>
    intro s pc N d hn hc hp hb hd hd32 hdiv hr hx
    refine ⟨s, Steps.refl s, by simpa using hp, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · simpa using hr
    · intro i hi; simp
  | succ n ih =>
    intro s pc N d hn hc hp hb hd hd32 hdiv hr hx
    have hlen : (suffixLimbCode n).length = 6 := rfl
    have hc1 : CodeAt verifyImage pc (suffixLimbCode n) := by
      have h := CodeAt.sub hc 0 6 (by rw [suffixScanCode_length]; omega)
      change CodeAt verifyImage (pc + 0#64) (((suffixLimbCode n ++ suffixScanCode n).drop 0).take 6) at h
      rw [BitVec.add_zero, List.drop_zero, List.take_append_of_le_length (by omega), ← hlen, List.take_length] at h
      exact h
    have hc2 : CodeAt verifyImage (pc + 24#64) (suffixScanCode n) := by
      have h := CodeAt.sub hc 6 (6 * n) (by rw [suffixScanCode_length]; omega)
      change CodeAt verifyImage (pc + 24#64) (((suffixLimbCode n ++ suffixScanCode n).drop 6).take (6 * n)) at h
      have hdrop : (suffixLimbCode n ++ suffixScanCode n).drop 6 = suffixScanCode n := by
        conv_lhs => rw [← hlen, ← Nat.add_zero (suffixLimbCode n).length, List.drop_length_add_append, List.drop_zero]
      rw [hdrop, ← suffixScanCode_length, List.take_length] at h
      exact h
    obtain ⟨u, hst, hpc, hrem, hreg, hmem, hlimbs⟩ :=
      suffix_limb_step s pc n ((N / 2 ^ (32 * (n + 1))) % d) d (by omega) hc1 hp hb hr hdiv
        (Nat.mod_lt _ hd) hd32
    have hn32 : (suffixLimb s n).toNat = suffixLimbDigit N n := by
      rw [hx n (by omega), BitVec.toNat_ofNat, suffixLimbDigit, Nat.mod_mod]
    have he := suffix_division_step N d n hd
    dsimp only at hrem he
    rw [hn32, he.2] at hrem
    obtain ⟨t, hst', hpc', hrem', hreg', hmem', hlimbs'⟩ :=
      ih u (pc + 24#64) N d (by omega) hc2 hpc ((hreg .x19 (by decide)).trans hb)
        hd hd32 ((hreg .x5 (by decide)).trans hdiv) hrem (fun i hi => by
          rw [hlimbs i (by omega), if_neg (by omega), hx i (by omega)])
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, hrem',
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), fun a ha => (hmem' a ha).trans (hmem a ha), ?_⟩
    · rw [hpc', BitVec.add_assoc, bv_ofNat_add]
      congr 2; omega
    · intro i hi
      rw [hlimbs' i hi]
      by_cases hin : i < n
      · rw [if_pos hin, if_pos (by omega)]
      · rw [if_neg hin, hlimbs i hi]
        by_cases heq : i = n
        · subst i
          rw [if_pos rfl, if_pos (by omega), hn32, he.1]
        · rw [if_neg heq, if_neg (by omega)]

/-- A scan of a value fitting in the scheduled limbs leaves its quotient in scratch and its
remainder in a1. The proof also covers initially zero high limbs skipped by the scan. -/
theorem suffix_scan (s : MachineState) (pc : Word) (n N d : Nat) (hn : n ≤ 38)
    (hc : CodeAt verifyImage pc (suffixScanCode n)) (hp : s.pc = pc) (hb : s.getReg .x19 = 0x5000#64)
    (hd : 0 < d) (hd32 : d < 2 ^ 32) (hdiv : s.getReg .x5 = BitVec.ofNat 64 d)
    (hzero : s.getReg .x11 = 0#64) (hN : N < 2 ^ (32 * n))
    (hlimbs : ∀ i < 38, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) :
    ∃ t, Steps verifyImage s (6 * n) (12 * n) t ∧ t.pc = pc + BitVec.ofNat 64 (24 * n) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x6, .x7, .x11] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < 38, suffixLimb t i = BitVec.ofNat 32 (suffixLimbDigit (N / d) i) := by
  obtain ⟨t, hst, hp, hr, hreg, hmem, hl⟩ := suffix_scan_aux n s pc N d hn hc hp hb hd hd32 hdiv
    (by rw [Nat.div_eq_of_lt hN, Nat.zero_mod]; exact hzero) (fun i hi => hlimbs i (by omega))
  refine ⟨t, hst, hp, hr, hreg, hmem, fun i hi => ?_⟩
  rw [hl i hi]
  by_cases hn' : i < n
  · rw [if_pos hn']
  · have hpow : 2 ^ (32 * n) ≤ 2 ^ (32 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    have hiN := hN.trans_le hpow
    rw [if_neg hn', hlimbs i hi, suffixLimbDigit, suffixLimbDigit, Nat.div_eq_of_lt hiN,
      Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hiN)]

abbrev suffixPC (offset : Nat) : Word := VF_PC_unpack_sig + BitVec.ofNat 64 (4 * offset)

private theorem suffixPC_add (i n : Nat) :
    suffixPC i + BitVec.ofNat 64 (4 * n) = suffixPC (i + n) := by
  unfold suffixPC
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]

/-- Dropping the high limbs of a descending scan leaves exactly the smaller scan. -/
private theorem drop_scan (m n : Nat) (h : n ≤ m) :
    (suffixScanCode m).drop (6 * (m - n)) = suffixScanCode n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases e : n = m + 1
    · rw [e, Nat.sub_self, Nat.mul_zero, List.drop_zero]
    · have hlen : (suffixLimbCode m).length = 6 := rfl
      have eq : 6 * (m + 1 - n) = (suffixLimbCode m).length + 6 * (m - n) := by omega
      rw [eq, suffixScanCode, List.drop_length_add_append]
      exact ih (by omega)

theorem codeAt_suffixScan (n : Nat) (hn : n ≤ 38) :
    CodeAt verifyImage (suffixPC (suffixScanOffset n)) (suffixScanCode n) := by
  have body : CodeAt verifyImage (suffixPC 1247) (suffixScanCode 38) :=
    CodeAt.sub codeAt_suffixShared 0 228 (by rw [suffixShared_length]; decide)
  have h := CodeAt.sub body (6 * (38 - n)) (6 * n) (by rw [suffixScanCode_length]; omega)
  rw [drop_scan _ _ hn, ← suffixScanCode_length n, List.take_length, suffixPC_add] at h
  exact h

private theorem codeAt_suffixCall (i : Fin 43) :
    CodeAt verifyImage (suffixPC (suffixGroupOffset i.val + 4)) [suffixCallWord i.val] := by
  have h := CodeAt.sub (codeAt_suffixGroup i) 4 1 (by
    simp only [suffixGroupCode, List.length_append, show (suffixDivisorCode i.val).length = 4 by rfl,
      List.length_cons, List.length_nil]
    omega)
  rw [← suffixPC_add]
  exact h

set_option exponentiation.threshold 1300 in
set_option maxHeartbeats 4000000 in
private theorem scan_links (i : Fin 43) :
    let p := suffixPC (suffixGroupOffset i.val + 4)
    let off := BitVec.ofNat 21 (suffixCallDelta i.val)
    decodeInstruction (suffixCallWord i.val) = some (.base (.JAL .x28 off)) ∧
    p + signExtend21 off = suffixPC (suffixScanOffset (suffixLimbCounts.getD i.val 0)) ∧
    p + 4#64 = suffixPC (suffixGroupOffset i.val + 5) ∧
    (p + 4#64) &&& ~~~1#64 = p + 4#64 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem scan_enter (s : MachineState) (i : Fin 43)
    (hp : s.pc = suffixPC (suffixGroupOffset i.val + 4)) :
    let dst := suffixPC (suffixScanOffset (suffixLimbCounts.getD i.val 0))
    let link := suffixPC (suffixGroupOffset i.val + 5)
    Steps verifyImage s 1 1 ((s.setReg .x28 link).setPC dst) := by
  intro dst link
  let p := suffixPC (suffixGroupOffset i.val + 4)
  let off := BitVec.ofNat 21 (suffixCallDelta i.val)
  obtain ⟨hd, hto, hra, _⟩ := scan_links i
  have hf := (CodeAt.fetch_at (codeAt_suffixCall i) 0 _ rfl s (by simpa using hp)).trans hd
  have hs : ordinaryStep s (.base (.JAL .x28 off)) =
      some ((s.setReg .x28 (p + 4#64)).setPC (p + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, p]
  change p + signExtend21 off = dst at hto
  change p + 4#64 = link at hra
  rw [hto, hra] at hs
  exact Steps.step hf hs (Steps.refl _)

private theorem scan_return (s : MachineState) (i : Fin 43)
    (hp : s.pc = suffixPC 1475)
    (hr : s.getReg .x28 = suffixPC (suffixGroupOffset i.val + 5)) :
    Steps verifyImage s 1 1 (s.setPC (suffixPC (suffixGroupOffset i.val + 5))) := by
  let dst := suffixPC (suffixGroupOffset i.val + 5)
  have hc : CodeAt verifyImage (suffixPC 1475) [0x000e0067#32] :=
    CodeAt.sub codeAt_suffixShared 228 1 (by rw [suffixShared_length])
  have hf : fetch verifyImage s = some (.base (.JALR .x0 .x28 0)) :=
    CodeAt.fetch_at hc 0 0x000e0067#32 rfl s (by simpa using hp)
  have hmask : dst &&& ~~~1#64 = dst := by
    obtain ⟨_, _, h, hm⟩ := scan_links i
    rwa [h] at hm
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    change s.getReg .x28 = dst at hr
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z, hr]
    exact congrArg s.setPC hmask
  exact Steps.step hf hs (Steps.refl _)

private def suffixDivisorResult (i : Nat) : Result :=
  let key : E := .c (BitVec.ofNat 64 (RODATA_LO - 16 * (i + 1)))
  ⟨⟨((RegFile.init.set .x5 key.ld).set .x11 (.c 0#64)), [], []⟩, .c 0x1010#64, .fuel, 4, 4⟩

private theorem suffixDivisorRun (i : Fin 43) :
    symRun {} (suffixDivisorCode i.val) 0x1000#64 4 = some (suffixDivisorResult i.val) ∧
      allPcIndep (suffixDivisorCode i.val) = true := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem suffixDivisorCode_length (i : Nat) : (suffixDivisorCode i).length = 4 := rfl

theorem suffix_load_divisor (s : MachineState) (i : Fin 43)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = suffixPC (suffixGroupOffset i.val + 4) ∧
      t.getReg .x5 = BitVec.ofNat 64 (suffixDivisors.getD i.val 0) ∧ t.getReg .x11 = 0#64 ∧
      RegsPreserved [.x5, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let pc := suffixPC (suffixGroupOffset i.val)
  have hc : CodeAt verifyImage pc (suffixDivisorCode i.val) := by
    have hs := CodeAt.sub (codeAt_suffixGroup i) 0 4 (by
      simp only [suffixGroupCode, List.length_append, suffixDivisorCode_length]; omega)
    rw [show (BitVec.ofNat 64 (4 * 0)) = 0#64 from rfl, BitVec.add_zero, List.drop_zero] at hs
    have he : (suffixGroupCode i.val).take 4 = suffixDivisorCode i.val := by
      unfold suffixGroupCode
      rw [List.append_assoc, List.take_append_of_le_length (by rw [suffixDivisorCode_length]),
        ← suffixDivisorCode_length, List.take_length]
    rwa [he] at hs
  have hrun := suffixDivisorRun i
  have hst := symRun_reloc hrun.1 hrun.2 hc s hpc trivial
  have hnext : (0x1010#64 : Word) + (pc - 0x1000#64) = suffixPC (suffixGroupOffset i.val + 4) := by
    change 0x1010#64 + (pc - 0x1000#64) = VF_PC_unpack_sig +
      BitVec.ofNat 64 (4 * (suffixGroupOffset i.val + 4))
    rw [BitVec.add_comm (0x1010#64 : Word), BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-(0x1000#64 : Word) + 0x1010#64) = 16#64 by rfl]
    dsimp [pc]
    rw [BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
  let t := (suffixDivisorResult i.val).st.toState s (suffixPC (suffixGroupOffset i.val + 4))
  change Steps verifyImage s 4 4 ((suffixDivisorResult i.val).st.toState s (0x1010#64 + (pc - 0x1000#64))) at hst
  rw [hnext] at hst
  refine ⟨t, hst, rfl, hro.suffixDivisor i.val i.isLt, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem suffixDivisors_length : suffixDivisors.length = 43 := by decide +kernel

/-- Load the divisor from the linked read-only data, then execute this group's entire packed scan. -/
theorem suffix_group_scan (s : MachineState) (i : Fin 43) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64)
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let n := suffixLimbCounts.getD i.val 0
    let d := suffixDivisors.getD i.val 0
    ∃ t, Steps verifyImage s (6 + 6 * n) (6 + 12 * n) t ∧
      t.pc = suffixPC (suffixGroupOffset i.val + 5) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧ RegsPreserved [.x5, .x6, .x7, .x11, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / d) j) := by
  intro n d
  have hn : n ≤ 38 := by
    have hvalid : ∀ i : Fin 43, suffixLimbCounts.getD i.val 0 ≤ 38 := by decide +kernel
    exact hvalid i
  have hd : 0 < d ∧ d < 2 ^ 32 := by
    apply suffixDivisors_bounds
    have hi : i.val < suffixDivisors.length := by rw [suffixDivisors_length]; exact i.isLt
    rw [show d = suffixDivisors[i.val] from (List.getElem_eq_getD (h := hi) 0).symm]
    exact List.getElem_mem hi
  obtain ⟨u, hsteps, hp, hdiv, hz, hreg, hmem⟩ := suffix_load_divisor s i hpc hro
  let link := suffixPC (suffixGroupOffset i.val + 5)
  let v := (u.setReg .x28 link).setPC (suffixPC (suffixScanOffset n))
  have he : Steps verifyImage u 1 1 v := scan_enter u i hp
  have hrv : RegsPreserved [.x28] u v := by
    intro r hr
    cases r <;> first | rfl | contradiction
  obtain ⟨w, hst, hpw, hrem, hregs, hm, hl⟩ := suffix_scan v _ n N d hn
    (codeAt_suffixScan n hn) rfl
    ((hrv .x19 (by decide)).trans ((hreg .x19 (by decide)).trans hbase)) hd.1 hd.2
    ((hrv .x5 (by decide)).trans hdiv) ((hrv .x11 (by decide)).trans hz) hN (fun j hj => by
      change suffixLimb u j = _
      simpa only [suffixLimb, hmem] using hlimbs j hj)
  have hend : w.pc = suffixPC 1475 := by
    rw [hpw, show 24 * n = 4 * (6 * n) by omega, suffixPC_add]
    have : suffixScanOffset n + 6 * n = 1475 := by unfold suffixScanOffset; omega
    rw [this]
  have hlk : w.getReg .x28 = link := (hregs .x28 (by decide)).trans rfl
  have hret := scan_return w i hend hlk
  have hkeep : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s w :=
    (hreg.trans (c := [.x5, .x11, .x28]) hrv (by decide) (by decide)).trans hregs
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

abbrev VF_PC_unpack_canonical : Word := suffixPC 1130

private theorem relPC (pc : Word) (n : Nat) :
    (0x1000#64 + BitVec.ofNat 64 n) + (pc - 0x1000#64) = pc + BitVec.ofNat 64 n := by
  rw [BitVec.add_comm (0x1000#64 : Word), BitVec.add_assoc, BitVec.add_comm (0x1000#64 : Word),
    BitVec.sub_add_cancel, BitVec.add_comm]

private def suffixLoadResult (i : Nat) : Result :=
  let sig : E := .reg .x8
  let base : E := .reg .x19
  let off := 1576 + 8 * (i / 2)
  let lo : Addr := ⟨some sig, BitVec.ofNat 64 off⟩
  let hi : Addr := ⟨some sig, BitVec.ofNat 64 (off + 8)⟩
  let key : Addr := ⟨some base, BitVec.ofNat 64 (8 * (i / 2))⟩
  let store : Addr := ⟨some base, BitVec.ofNat 64 (4 * i)⟩
  let upper := E.bin .sll hi.toE.ld (.c 3#64)
  let cross := i % 2 ≠ 0
  let field := if cross then E.bin .or (.bin .srl lo.toE.ld (.c 61#64)) upper
    else E.bin .srl lo.toE.ld (.c 29#64)
  let trim : E := .c (BitVec.ofNat 64 (64 - suffixLoadWidth i))
  let value := E.bin .srl (.bin .sll field trim) trim
  let regs := RegFile.init.set .x6 value
  let more := if cross then [Oblig.valid hi 8, .valid lo 8] else [.valid lo 8]
  let n := suffixLoadLen i
  ⟨⟨if cross then (regs.set .x7 (.bin .srl hi.toE.ld (.c 61#64))).set .x28 upper else regs,
     [(key, .bin (.st .w (4 * (i % 2))) key.toE.ld value)],
     .align8 base :: .valid store 4 :: more⟩,
   .c (0x1000#64 + BitVec.ofNat 64 (4 * n)), .fuel, n, n⟩

private theorem suffixLoadRun (i : Fin 38) :
    symRun {} (suffixLoadCode i.val) 0x1000#64 (suffixLoadLen i.val) = some (suffixLoadResult i.val) ∧
      allPcIndep (suffixLoadCode i.val) = true := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem suffixLoad_regFrame (i : Nat) (s : MachineState) (pc : Word) :
    RegsPreserved [.x6, .x7, .x28] s ((suffixLoadResult i).st.toState s pc) := by
  by_cases h : i % 2 = 0
  · exact SymState.regsPreserved (by simp [suffixLoadResult, h]; rfl) s _
  · exact SymState.regsPreserved (by simp [suffixLoadResult, h]; rfl) s _

private theorem suffixLoad_obligs (i : Nat) (hi : i < 38) (s : MachineState)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    (suffixLoadResult i).obligs s := by
  have ha (j : Nat) (hj : j ≤ 19) : accessValid (0x450#64 + BitVec.ofNat 64 (1576 + 8 * j)) 8 = true := by
    rw [show (0x450#64 : Word) = BitVec.ofNat 64 0x450 from rfl, bv_ofNat_add]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have hw : accessValid (0x5000#64 + BitVec.ofNat 64 (4 * i)) 4 = true := by
    rw [show (0x5000#64 : Word) = BitVec.ofNat 64 0x5000 from rfl, bv_ofNat_add]
    simp only [accessValid, rangeValid, bv_ofNat_toNat_of_lt (by omega : 0x5000 + 4 * i < 2 ^ 64),
      Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES]
    omega
  have hhi := ha (i / 2 + 1) (by omega)
  rw [Nat.mul_add] at hhi
  have hh : accessValid (0x450#64 + BitVec.ofNat 64 (1576 + 8 * (i / 2) + 8)) 8 = true := by
    simpa only [Nat.add_assoc] using hhi
  by_cases he : i % 2 = 0 <;>
    simp [suffixLoadResult, he, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs, hb, hw,
      ha (i / 2) (by omega), hh]

private theorem two_word_field (lo hi extra : Word) (k w : Nat) (hk : k < 64) (hw : w ≤ 32) :
    let data := if k + w ≤ 64 then lo >>> k else (lo >>> k) ||| (hi <<< (64 - k))
    ((data <<< (64 - w)) >>> (64 - w)).truncate 32 =
      (((extra ++ hi) ++ lo).extractLsb' k w).zeroExtend 32 := by
  intro data
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, decide_eq_true hj,
    Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  by_cases h : j < w
  · simp only [show 64 - w + j < 64 by omega, show ¬ (64 - w + j < 64 - w) by omega,
      show 64 - w + j - (64 - w) = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
    simp only [decide_eq_true h, Bool.true_and, BitVec.getLsbD_append, data]
    by_cases hleft : k + j < 64
    · simp only [if_pos hleft]
      split_ifs with hfit
      · rw [BitVec.getLsbD_ushiftRight]
      · simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          decide_eq_true (by omega : j < 64), decide_eq_true (by omega : j < 64 - k),
          Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
    · have hfit : ¬ k + w ≤ 64 := by omega
      have hh : k + j - 64 < 64 := by omega
      simp only [if_neg hleft, if_pos hh, if_neg hfit, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, decide_eq_true (by omega : j < 64), decide_eq_false (by omega : ¬ j < 64 - k),
        Bool.true_and, Bool.not_false, BitVec.getLsbD_of_ge lo _ (by omega : 64 ≤ k + j), Bool.false_or,
        show j - (64 - k) = k + j - 64 by omega]
  · simp only [decide_eq_false h, show ¬ (64 - w + j < 64) by omega, decide_false, Bool.false_and]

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

/-- Load one suffix limb from the signature, including zero-padding the final 19 bits. -/
private theorem suffix_load (s : MachineState) (raw : Bytes 2754) (i : Fin 38)
    (hpc : s.pc = suffixPC (suffixLoadOffset i.val)) (hraw : readBuffer s 80 2754 = raw)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    let N := (raw.extractLsb' 20829 1203).toNat
    ∃ t, Steps verifyImage s (suffixLoadLen i.val) (suffixLoadLen i.val) t ∧
      t.pc = suffixPC (suffixLoadOffset (i.val + 1)) ∧ RegsPreserved [.x6, .x7, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j =
        if j = i.val then BitVec.ofNat 32 (suffixLimbDigit N j) else suffixLimb s j := by
  intro N
  let k := i.val
  let pc := suffixPC (suffixLoadOffset k)
  let result := suffixLoadResult k
  let t := result.st.toState s (suffixPC (suffixLoadOffset (k + 1)))
  have hk := i.isLt
  have hst := symRun_reloc (suffixLoadRun i).1 (suffixLoadRun i).2 (codeAt_suffixLoad i) s hpc
    (suffixLoad_obligs k hk s hs hb)
  change Steps verifyImage s (suffixLoadLen k) (suffixLoadLen k)
    (result.st.toState s ((0x1000#64 + BitVec.ofNat 64 (4 * suffixLoadLen k)) + (pc - 0x1000#64))) at hst
  rw [relPC, show pc = suffixPC (suffixLoadOffset k) from rfl, BitVec.add_assoc,
    bv_ofNat_add, ← Nat.mul_add, ← suffixLoadOffset_next] at hst
  let off := 20829 + 32 * k
  let w := suffixLoadWidth k
  let key := BitVec.ofNat 64 (0x5000 + 8 * (k / 2))
  let word (j : Nat) := s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + j)))
  have hp0 : s.getReg .x8 + BitVec.ofNat 64 (1576 + 8 * (k / 2)) =
      BitVec.ofNat 64 (80 + 8 * (off / 64 + 0)) := by
    rw [hs, show (0x450#64 : Word) = BitVec.ofNat 64 0x450 from rfl, bv_ofNat_add]
    congr 1
    unfold off
    omega
  have hp1 : s.getReg .x8 + BitVec.ofNat 64 (1576 + 8 * (k / 2) + 8) =
      BitVec.ofNat 64 (80 + 8 * (off / 64 + 1)) := by
    rw [hs, show (0x450#64 : Word) = BitVec.ofNat 64 0x450 from rfl, bv_ofNat_add]
    congr 1
    unfold off
    omega
  have hkey : s.getReg .x19 + BitVec.ofNat 64 (8 * (k / 2)) = key := by
    rw [hb]; exact bv_ofNat_add _ _
  have hw : w ≤ 32 := by unfold w suffixLoadWidth; split_ifs <;> omega
  have hw0 : 0 < w := by unfold w suffixLoadWidth; split_ifs <;> omega
  have hwire := sig_window hraw off w (by omega) (by
    unfold off w suffixLoadWidth
    split_ifs <;> omega)
  have hmod : 4 * (k % 2) / 4 = k % 2 := by omega
  have htrim : (BitVec.ofNat 64 (64 - w)).toNat % 64 = 64 - w := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have heval :
      let d := if k % 2 = 0 then word 0 >>> 29 else (word 0 >>> 61) ||| (word 1 <<< 3)
      ((d <<< (64 - w)) >>> (64 - w)).truncate 32 = BitVec.ofNat 32 (suffixLimbDigit N k) := by
    intro d
    have he := two_word_field (word 0) (word 1) (word 2) (off % 64) w (by omega) hw
    dsimp only at hwire he
    rw [hwire, suffix_wire_limb raw k hk] at he
    by_cases h : k % 2 = 0
    · have h29 : off % 64 = 29 := by unfold off; omega
      simpa only [h29, if_pos (show 29 + w ≤ 64 by omega), d, h, if_true] using he
    · have h61 : off % 64 = 61 := by unfold off; omega
      have hw19 : 19 ≤ w := by unfold w suffixLoadWidth; split_ifs <;> omega
      simpa only [h61, if_neg (show ¬ 61 + w ≤ 64 by omega),
        show 64 - 61 = 3 from rfl, d, h, if_false] using he
  have hm : ∀ a, t.getMem a =
      if a = key then replaceWord32 (s.getMem key) (k % 2) (BitVec.ofNat 32 (suffixLimbDigit N k))
      else s.getMem a := by
    intro a
    have htrim' : (BitVec.ofNat 64 (64 - suffixLoadWidth k)).toNat % 64 = 64 - w := htrim
    by_cases h : k % 2 = 0
    · simp only [t, result, suffixLoadResult, SymState.toState_getMem, memEval, Addr.eval,
        Addr.toE, addC_eval, E.eval, BinOp.eval, StoreKind.merge, hkey, hp0, ne_eq,
        show (4 * 0 / 4 : Nat) = 0 from rfl, show (29#64 : Word).toNat % 64 = 29 from rfl, htrim', h, not_true_eq_false, if_false]
      have he : (((word 0 >>> 29) <<< (64 - w)) >>> (64 - w)).truncate 32 =
          BitVec.ofNat 32 (suffixLimbDigit N k) := by
        simpa only [h, if_true] using heval
      rw [show s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + 0))) = word 0 from rfl, he]
    · simp only [t, result, suffixLoadResult, SymState.toState_getMem, memEval, Addr.eval,
        Addr.toE, addC_eval, E.eval, BinOp.eval, StoreKind.merge, hmod, hkey, hp0, hp1,
        show (3#64 : Word).toNat % 64 = 3 from rfl, show (61#64 : Word).toNat % 64 = 61 from rfl,
        htrim', ne_eq, h, not_false_eq_true, if_true]
      have he : ((((word 0 >>> 61) ||| (word 1 <<< 3)) <<< (64 - w)) >>> (64 - w)).truncate 32 =
          BitVec.ofNat 32 (suffixLimbDigit N k) := by
        simpa only [h, if_false] using heval
      rw [show s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + 0))) = word 0 from rfl,
        show s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + 1))) = word 1 from rfl, he]
  refine ⟨t, hst, rfl, suffixLoad_regFrame k s _, ?_, ?_⟩
  · intro a ha
    rw [hm, if_neg]
    intro he
    subst a
    have hout := ha _ List.mem_cons_self
    rw [show key.toNat = 0x5000 + 8 * (k / 2) from bv_ofNat_toNat_of_lt (by omega)] at hout
    omega
  · intro j hj
    change suffixLimb t j = if j = k then _ else _
    by_cases he : j / 2 = k / 2
    · simp only [suffixLimb, hm, he, key, ite_true]
      rw [extract_replace_word32 _ _ _ _ (by omega) (by omega)]
      by_cases hjk : j = k
      · subst j
        simp
      · have hmj : k % 2 ≠ j % 2 := by omega
        simp [hjk, hmj]
    · have hne : BitVec.ofNat 64 (0x5000 + 8 * (j / 2)) ≠ key := by
        intro h
        have hh := congrArg BitVec.toNat h
        simp only [key, BitVec.toNat_ofNat] at hh
        omega
      simp [suffixLimb, hm, hne, show j ≠ k by omega]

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

private theorem suffix_load_aux (s : MachineState) (raw : Bytes 2754)
    (hpc : s.pc = VF_PC_suffix) (hraw : readBuffer s 80 2754 = raw)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    ∀ k ≤ 38, ∃ t, Steps verifyImage s (suffixLoadOffset k - 16) (suffixLoadOffset k - 16) t ∧
      t.pc = suffixPC (suffixLoadOffset k) ∧ RegsPreserved [.x6, .x7, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < k, suffixLimb t j =
        BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' 20829 1203).toNat j) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, hpc, fun _ _ => rfl, MemEqOutside.refl _ s,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hst, hp, hreg, hm, hl⟩ := ih (by omega)
    have hraw' : readBuffer u 80 2754 = raw := (keep_sig hm (by decide) (by decide)).trans hraw
    obtain ⟨t, hst', hp', hreg', hm', hl'⟩ := suffix_load u raw ⟨k, by omega⟩ hp hraw'
      ((hreg .x8 (by decide)).trans hs) ((hreg .x19 (by decide)).trans hb)
    have hoff : 16 ≤ suffixLoadOffset k := by unfold suffixLoadOffset; omega
    have hlen : suffixLoadOffset k - 16 + suffixLoadLen k = suffixLoadOffset (k + 1) - 16 := by
      rw [suffixLoadOffset_next]
      omega
    refine ⟨t, (hst.trans hst').of_eq hlen hlen, hp', hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      hm.trans hm', ?_⟩
    intro j hj
    rw [hl' j (by omega)]
    by_cases he : j = k
    · rw [if_pos he]
    · rw [if_neg he, hl j (by omega)]

/-- The suffix scratch area is fully initialized, regardless of its prior contents. -/
theorem suffix_load_run (s : MachineState) (raw : Bytes 2754)
    (hpc : s.pc = VF_PC_suffix) (hraw : readBuffer s 80 2754 = raw)
    (hs : s.getReg .x8 = 0x450#64) (hb : s.getReg .x19 = 0x5000#64) :
    ∃ t, Steps verifyImage s 266 266 t ∧ t.pc = suffixPC 282 ∧
      RegsPreserved [.x6, .x7, .x28] s t ∧ MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ j < 38, suffixLimb t j =
        BitVec.ofNat 32 (suffixLimbDigit (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat j) :=
  suffix_load_aux s raw hpc hraw hs hb 38 le_rfl

private def putDigitCode (i : Nat) : List (BitVec 32) :=
  let off := 8 * i
  [BitVec.ofNat 32 (0x0064b023 + (off / 32) * 2 ^ 25 + (off % 32) * 2 ^ 7)]

private def splitDigitCode (r : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 (r * 2 ^ 20 + 0x293), 0x0255f333#32, 0x0255d5b3#32]

private def putDigitResult (i : Nat) : Result :=
  let key : Addr := ⟨some (.reg .x9), BitVec.ofNat 64 (8 * i)⟩
  ⟨⟨RegFile.init, [(key, .reg .x6)], [.valid key 8]⟩, .c 0x1004#64, .fuel, 1, 1⟩

private theorem putDigitRun (i : Fin 179) :
    symRun {} (putDigitCode i.val) 0x1000#64 1 = some (putDigitResult i.val) ∧
      allPcIndep (putDigitCode i.val) = true := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private def splitDigitResult (r : Nat) : Result :=
  let divisor : E := .c (BitVec.ofNat 64 r)
  ⟨⟨((RegFile.init.set .x5 divisor).set .x6 (.bin .remu (.reg .x11) divisor)).set .x11
       (.bin .divu (.reg .x11) divisor), [], []⟩, .c 0x100c#64, .fuel, 3, 9⟩

private def digitRadices : List Nat := [1, 3, 5, 8, 9, 15, 27, 78, 81, 94, 135, 143, 510]

private theorem splitDigitRun (r : Nat) (hr : r ∈ digitRadices) :
    symRun {} (splitDigitCode r) 0x1000#64 3 = some (splitDigitResult r) ∧
      allPcIndep (splitDigitCode r) = true := by
  simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

private def moveDigitResult : Result :=
  ⟨⟨RegFile.init.set .x6 (.reg .x11), [], []⟩, .c 0x1004#64, .fuel, 1, 1⟩

def suffixDigitAddr (i : Nat) : Nat := 0x4000 + 8 * i

private theorem put_digit (s : MachineState) (pc : Word) (i : Nat) (hi : i < 179)
    (hc : CodeAt verifyImage pc (putDigitCode i)) (hp : s.pc = pc)
    (hb : s.getReg .x9 = 0x4000#64) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = pc + 4#64 ∧ RegsPreserved [] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr i) then
        s.getReg .x6 else s.getMem a := by
  have ha : s.getReg .x9 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (suffixDigitAddr i) := by
    rw [hb]; exact bv_ofNat_add _ _
  have hobl : (putDigitResult i).obligs s := by
    change accessValid (s.getReg .x9 + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [ha]
    exact accessValid_of_align8 (by unfold suffixDigitAddr; omega) (by unfold MEMORY_BYTES suffixDigitAddr; omega)
  have hrun := putDigitRun ⟨i, hi⟩
  have hst := symRun_reloc hrun.1 hrun.2 hc s hp hobl
  change Steps verifyImage s 1 1 ((putDigitResult i).st.toState s ((0x1000#64 + 4#64) +
    (pc - 0x1000#64))) at hst
  rw [relPC pc 4] at hst
  refine ⟨_, hst, rfl, SymState.regsPreserved rfl s _, ?_⟩
  intro a
  simp only [putDigitResult, SymState.toState_getMem, memEval, Addr.eval, E.eval, ha]

private theorem split_digit (s : MachineState) (pc : Word) (r N : Nat)
    (hr : r ∈ digitRadices) (hN : N < 2 ^ 64) (hc : CodeAt verifyImage pc (splitDigitCode r))
    (hp : s.pc = pc) (hval : s.getReg .x11 = BitVec.ofNat 64 N) :
    ∃ t, Steps verifyImage s 3 9 t ∧ t.pc = pc + 12#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (N % r) ∧ t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      RegsPreserved [.x5, .x6, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hr' : 0 < r ∧ r < 2 ^ 64 := by
    simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hrun := splitDigitRun r hr
  have hst := symRun_reloc hrun.1 hrun.2 hc s hp (show (splitDigitResult r).obligs s from trivial)
  change Steps verifyImage s 3 9 ((splitDigitResult r).st.toState s ((0x1000#64 + 12#64) +
    (pc - 0x1000#64))) at hst
  rw [relPC pc 12] at hst
  refine ⟨_, hst, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [splitDigitResult, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval]
    rw [hval, rv64_remu_ofNat _ _ hN hr'.1 hr'.2]
  · simp only [splitDigitResult, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval]
    rw [hval, rv64_divu_ofNat _ _ hN hr'.1 hr'.2]

private theorem move_digit (s : MachineState) (pc : Word)
    (hc : CodeAt verifyImage pc [0x00058313#32]) (hp : s.pc = pc) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = pc + 4#64 ∧ t.getReg .x6 = s.getReg .x11 ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst := symRun_reloc (cfg := {}) (fuel := 1) (r := moveDigitResult) rfl rfl hc s hp trivial
  change Steps verifyImage s 1 1 (moveDigitResult.st.toState s ((0x1000#64 + 4#64) +
    (pc - 0x1000#64))) at hst
  rw [relPC pc 4] at hst
  exact ⟨_, hst, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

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

private theorem store_digit_frame {s t : MachineState} {i j : Nat} (hi : i < j) (hj : j ≤ 179)
    (h : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr i) then
      s.getReg .x6 else s.getMem a) :
    MemEqOutside [(suffixDigitAddr i, suffixDigitAddr j)] s t := by
  intro a ha
  rw [h, if_neg]
  intro e
  have ha' := ha _ List.mem_cons_self
  rw [e, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at ha'
  unfold suffixDigitAddr at ha'
  omega

private theorem suffix_digits (rs : List Nat) (hne : rs ≠ []) :
    ∀ (s : MachineState) (pc : Word) (i N : Nat), i + rs.length ≤ 179 →
    (∀ r ∈ rs, r ∈ digitRadices) → N < rs.prod → N < 2 ^ 64 →
    CodeAt verifyImage pc (suffixDigitCode i rs) → s.pc = pc →
    s.getReg .x9 = 0x4000#64 → s.getReg .x11 = BitVec.ofNat 64 N →
    ∃ t, Steps verifyImage s (4 * (rs.length - 1) + 2) (10 * (rs.length - 1) + 2) t ∧
      t.pc = pc + BitVec.ofNat 64 (4 * (4 * (rs.length - 1) + 2)) ∧
      RegsPreserved [.x5, .x6, .x11] s t ∧
      MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + rs.length))] s t ∧
      SuffixDigitsAt t i (decode rs N) := by
  induction rs with
  | nil => exact (hne rfl).elim
  | cons r rs ih =>
    intro s pc i N hi hrs hNr hN hc hp hb hn
    cases rs with
    | nil =>
      have hNr' : N < r := by simpa using hNr
      change CodeAt verifyImage pc ([0x00058313#32] ++ putDigitCode i) at hc
      obtain ⟨u, hstep, hpu, hval, hreg, hm⟩ := move_digit s pc (codeAt_append hc).1 hp
      obtain ⟨t, hst, hpt, hreg', hmem⟩ := put_digit u (pc + 4#64) i (by simpa using hi)
        (codeAt_append hc).2 hpu ((hreg .x9 (by decide)).trans hb)
      refine ⟨t, hstep.trans hst, ?_, hreg.trans hreg' (by decide) (by decide), ?_, ?_⟩
      · rw [hpt, BitVec.add_assoc]; rfl
      · have hf := store_digit_frame (j := i + 1) (by omega) (by simpa using hi) hmem
        simpa using (show MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + 1))] s t
          from (fun a ha => (hf a ha).trans (hm a)))
      · intro j hj
        have hj' : j = 0 := by
          exact Nat.lt_one_iff.mp (by simpa using hj)
        subst j
        simp only [Nat.add_zero, decode_cons, List.getD_cons_zero, Nat.mod_eq_of_lt hNr']
        rw [hmem, if_pos rfl, hval, hn]
    | cons q qs =>
      let tail := q :: qs
      change CodeAt verifyImage pc (splitDigitCode r ++ (putDigitCode i ++ suffixDigitCode (i + 1) tail)) at hc
      have hca := codeAt_append hc
      have hcb := codeAt_append hca.2
      have hr := hrs r List.mem_cons_self
      have hr0 : 0 < r := by
        simp only [digitRadices, List.mem_cons, List.not_mem_nil, or_false] at hr
        omega
      obtain ⟨u, hst, hpu, hv, hq, hreg, hm⟩ := split_digit s pc r N hr hN hca.1 hp hn
      obtain ⟨v, hst', hpv, hreg', hmem⟩ := put_digit u (pc + 12#64) i (by simp at hi; omega)
        hcb.1 hpu ((hreg .x9 (by decide)).trans hb)
      obtain ⟨t, hst'', hpt, hreg'', hmem', hd⟩ := ih (by simp) v (pc + 12#64 + 4#64) (i + 1) (N / r)
        (by simp at hi ⊢; omega) (fun d hd => hrs d (List.mem_cons_of_mem _ hd))
        ((Nat.div_lt_iff_lt_mul hr0).2 (by simpa [Nat.mul_comm, tail] using hNr))
        ((Nat.div_le_self _ _).trans_lt hN) hcb.2 hpv
        ((hreg' .x9 (by decide)).trans ((hreg .x9 (by decide)).trans hb))
        ((hreg' .x11 (by decide)).trans hq)
      refine ⟨t, ((hst.trans hst').trans hst'').of_eq (by simp; omega) (by simp; omega),
        ?_, (hreg.trans hreg' (by decide) (by decide)).trans hreg'' (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · rw [hpt, BitVec.add_assoc pc, BitVec.add_assoc pc,
          show (12#64 : Word) + 4#64 = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        congr 2
        simp
        omega
      · intro a ha
        have hh := ha _ List.mem_cons_self
        have hend : i + 1 + (q :: qs).length = i + (r :: q :: qs).length := by simp; omega
        have hleft : suffixDigitAddr i ≤ suffixDigitAddr (i + 1) := by unfold suffixDigitAddr; omega
        have hslot := store_digit_frame (j := i + 1) (by omega) (by simp at hi; omega) hmem
        rw [hmem' a (by
          simp only [List.mem_singleton, forall_eq, hend]
          exact hh.imp_left (fun h => h.trans_le hleft)),
          hslot a (by
            simp only [List.mem_singleton, forall_eq]
            refine hh.imp_right (fun h => ?_)
            exact le_trans (by unfold suffixDigitAddr; simp) h), hm]
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, decode_cons, List.getD_cons_zero]
          have he : (BitVec.ofNat 64 (suffixDigitAddr i)).toNat = suffixDigitAddr i :=
            bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)
          rw [hmem' _ (by
            simp only [List.mem_singleton, forall_eq, he]
            left
            unfold suffixDigitAddr
            omega), hmem, if_pos rfl, hv]
        | succ j =>
          rw [decode_cons, List.length_cons] at hj
          rw [decode_cons, List.getD_cons_succ]
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact hd j (by omega)


private theorem suffixGroupShape (i : Fin 43) :
    let rs := suffixGroups.getD i.val []
    rs ≠ [] ∧ rs.prod = suffixDivisors.getD i.val 0 ∧ 0 < rs.prod ∧ rs.prod < 2 ^ 32 ∧
      suffixDigitStart i.val + rs.length ≤ 179 ∧ rs.all (digitRadices.contains ·) = true ∧
      (suffixDigitCode (suffixDigitStart i.val) rs).length = 4 * (rs.length - 1) + 2 := by
  fin_cases i <;> decide +kernel

/-- After the grouped division, this is the code that stores the digits of its remainder. -/
theorem codeAt_suffixDigits (i : Fin 43) :
    CodeAt verifyImage (suffixPC (suffixGroupOffset i.val + 5))
      (suffixDigitCode (suffixDigitStart i.val) (suffixGroups.getD i.val [])) := by
  have hc := (codeAt_append (codeAt_suffixGroup i)).2
  rw [← suffixPC_add]
  exact hc

/-- A group's instruction count includes its call, the shared scan and the return. -/
def suffixGroupSteps (i : Nat) : Nat :=
  6 + 6 * suffixLimbCounts.getD i 0 + (4 * ((suffixGroups.getD i []).length - 1) + 2)

def suffixGroupCycles (i : Nat) : Nat :=
  6 + 12 * suffixLimbCounts.getD i 0 + (10 * ((suffixGroups.getD i []).length - 1) + 2)

/-- A full group updates the packed quotient and writes exactly its contiguous run of digits. -/
theorem suffix_group (s : MachineState) (i : Fin 43) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupOffset i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixGroupSteps i.val) (suffixGroupCycles i.val) t ∧
      t.pc = suffixPC (suffixGroupOffset (i.val + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x11, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) := by
  intro rs j
  obtain ⟨hne, hprod, hpos, h32, hlen, hrs, hcode⟩ := suffixGroupShape i
  obtain ⟨u, hst, hp, hrem, hreg, hm, hl⟩ := suffix_group_scan s i N hpc hro hbase hN hlimbs
  have hr : ∀ r ∈ rs, r ∈ digitRadices := by
    intro r hr
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hrs r hr)
  change j + rs.length ≤ 179 at hlen
  rw [← hprod] at hrem hl
  obtain ⟨t, hst', hp', hreg', hm', hd⟩ := suffix_digits rs hne u _ j (N % rs.prod)
    hlen hr (Nat.mod_lt _ hpos) ((Nat.mod_lt _ hpos).trans (h32.trans (by decide)))
    (codeAt_suffixDigits i) hp ((hreg .x9 (by decide)).trans hdigits) hrem
  have hsize : (suffixGroupCode i.val).length =
      5 + (4 * (rs.length - 1) + 2) := by
    simp only [suffixGroupCode, List.length_append, show (suffixDivisorCode i.val).length = 4 from rfl,
      List.length_cons, List.length_nil, hcode, rs]
  refine ⟨t, (hst.trans hst').of_eq rfl rfl, ?_, hreg.trans hreg' (by decide) (by decide),
    ?_, ?_, ?_⟩
  · rw [hp', suffixGroupOffset_next, hsize, BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]
    congr 2
    omega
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
    (hpc : s.pc = suffixPC (suffixGroupOffset 0)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∀ i ≤ 43, ∃ t,
      Steps verifyImage s (suffixRoundsSteps i) (suffixRoundsCycles i) t ∧
      t.pc = suffixPC (suffixGroupOffset i) ∧ RegsPreserved [.x5, .x6, .x7, .x11, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      N / (suffixPrefix i).prod ≤ suffixLimits.getD i 0 ∧
      (∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / (suffixPrefix i).prod) j)) ∧
      SuffixDigitsAt t 0 (decode (suffixPrefix i) N) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hlim : suffixLimits.getD 0 0 = 2 ^ SMALL_BITS - 1 := rfl
    refine ⟨s, Steps.refl s, hpc, fun _ _ => rfl, MemEqOutside.refl _ s, ?_, ?_, ?_⟩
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
    obtain ⟨u, hst, hp, hreg, hm, hq, hl, hd⟩ := ih (by omega)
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
    obtain ⟨t, hst', hp', hreg', hm', hl', hd'⟩ := suffix_group u index q hp hro'
      ((hreg .x19 (by decide)).trans hbase) ((hreg .x9 (by decide)).trans hdigits) hqi hl
    dsimp [index] at hst'
    have hquot : N / (suffixPrefix (i + 1)).prod = q / (suffixGroups.getD i []).prod := by
      rw [suffixPrefix_next index, List.prod_append, ← Nat.div_div_eq_div_mul]
    refine ⟨t, (hst.trans hst').of_eq (suffixRoundsSteps_next i).symm
      (suffixRoundsCycles_next i).symm, hp', hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      hm.trans (suffix_group_frame index hm'), ?_, ?_, ?_⟩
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
    (hpc : s.pc = suffixPC 282) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∃ t, Steps verifyImage s 5952 11832 t ∧ t.pc = suffixPC 1127 ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x28] s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      suffixLimb t 0 = BitVec.ofNat 32 (N / smallRad.prod) ∧
      SuffixDigitsAt t 0 (decode smallRad N) := by
  obtain ⟨t, hst, hp, hreg, hm, hq, hl, hd⟩ := suffix_groups_aux s N hpc hro hbase hdigits hN hlimbs 43 le_rfl
  have hpref : suffixPrefix 43 = smallRad := by
    unfold suffixPrefix
    rw [List.take_of_length_le (by rw [suffixGroups_length]), suffixGroups_flatten]
  have hn : suffixRoundsSteps 43 = 5952 := by decide +kernel
  have hcyc : suffixRoundsCycles 43 = 11832 := by decide +kernel
  have hlast : suffixLimits.getD 43 0 = 1 := by decide +kernel
  rw [hpref, hlast] at hq
  rw [hpref] at hl hd
  rw [hn, hcyc] at hst
  rw [suffixGroupOffset_end] at hp
  refine ⟨t, hst, hp, ?_, ?_, ?_, hd⟩
  · intro r hr
    exact hreg r hr
  · intro a ha
    exact hm a ha
  rw [hl 0 (by decide), suffixLimbDigit, show 2 ^ (32 * 0) = 1 from rfl, Nat.div_one,
    Nat.mod_eq_of_lt (show N / smallRad.prod < 2 ^ 32 by omega)]

private def suffixCheckCode : List (BitVec 32) := [0x0009e283#32, 0x00028463#32]
private def suffixRejectCode : List (BitVec 32) := [0xd39fd06f#32]

shrincs_block suffixCheckBlock := symRun {} suffixCheckCode (suffixPC 1127) 2
shrincs_block suffixRejectBlock := symRun {} suffixRejectCode (suffixPC 1129) 1

/-- After the 43 group divisions the remaining quotient fits in the low word. The final branch
accepts zero and sends a positive quotient directly to the verifier rejection code. -/
theorem suffix_check (s : MachineState) (x : Nat) (hx : x < 2 ^ 32)
    (hpc : s.pc = suffixPC 1127) (hb : s.getReg .x19 = 0x5000#64)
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
  have hbranch : t.pc = if x = 0 then VF_PC_unpack_canonical else suffixPC 1129 := by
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
    (hpc : s.pc = suffixPC 1127) (hb : s.getReg .x19 = 0x5000#64)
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
    (hbad : smallRad.prod ≤ N) (hpc : s.pc = suffixPC 1127) (hb : s.getReg .x19 = 0x5000#64)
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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P) :
    let N := (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat
    ∃ t, Steps verifyImage s 6233 12113 t ∧ t.pc = suffixPC 1127 ∧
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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s)
    (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hcanonical : (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat < smallRad.prod) :
    ∃ t, Steps verifyImage s 6235 12115 t ∧ t.pc = VF_PC_unpack_canonical ∧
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
      pure { output := none, cycles := 118402, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, hro, _⟩ := verify_start_init msg pk raw
  obtain ⟨t, hst, hpt, _, _, _, _, _, hb, _, _, hq, _⟩ := unpack_suffix_prefix u raw hpc hraw hro hsalt
  obtain ⟨_, hhalt⟩ := execute_bad_suffix t _ (CYCLE_LIMIT - 112522) (BitVec.isLt _) hbad hpt hb hq
  have he := (hstart.trans hst).execute (CYCLE_LIMIT - 112522 + 6)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 112522 + 6) + (106283 + 6233)) s = _ at he
  rw [show (CYCLE_LIMIT - 112522 + 6) + (106283 + 6233) = CYCLE_LIMIT by decide] at he
  change (do
    let execution : Execution ← Riscv.execute verifyImage CYCLE_LIMIT s
    pure (⟨if execution.exit = Exit.success then some () else none, execution.cycles,
      execution.compressions⟩ : RunResult Unit)) = _
  rw [he, hhalt]
  simp [Execution.charge]
  rfl

/-- Every input with a noncanonical salt halts in 106302 cycles with no compressions. -/
theorem verify_bad_salt (msg : Message) (pk : PublicKey) (raw : Sig)
    (hbad : SALT_P ≤ (raw.extractLsb' OFF_SALT SALT_BITS).toNat) :
    vfSub.run .verify (msg, pk, raw) =
      pure { output := none, cycles := 106302, compressions := 0 } := by
  let s := initialState vfSub .verify (msg, pk, raw)
  obtain ⟨u, hstart, hpc, _, _, _, _, hraw, _, _⟩ := verify_start_init msg pk raw
  obtain ⟨_, t, hsalt, hfail, _, _⟩ := unpack_salt_reject u raw hpc hraw hbad
  obtain ⟨v, hhalt⟩ := execute_reject t hfail (CYCLE_LIMIT - 106302)
  have he := (hstart.trans hsalt).execute (CYCLE_LIMIT - 106302 + 3)
  change Riscv.execute verifyImage ((CYCLE_LIMIT - 106302 + 3) + (106283 + 16)) s = _ at he
  rw [show (CYCLE_LIMIT - 106302 + 3) + (106283 + 16) = CYCLE_LIMIT by decide] at he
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
      pure ⟨none, (if (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P then 118402 else 106302), 0⟩ := by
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

abbrev VF_PC_unpack_chains : Word := suffixPC 1141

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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2754 = raw) (hro : RodataAt s)
    (hp : decodeSig raw = some p) :
    ∃ t ds, Steps verifyImage s 6246 12126 t ∧ t.pc = VF_PC_unpack_chains ∧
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

private theorem pathCodeAt (i n : Nat) (h : i + n ≤ 95) :
    CodeAt verifyImage (pathPC i) (pathCut i n) :=
  CodeAt.sub codeAt_pathDeep i n (code_pathDeep_length.symm ▸ h)

shrincs_block pathHeadBlock := symRun {} (pathCut 0 11) (pathPC 0) 11

/-- The path dispatcher classifies the two shallow leaves and initializes its scratch pointers. -/
theorem path_classify_frame (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x39d8#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (3 - p.flags) ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem ∧ RegsPreserved allClob s t := by
  let t := pathHeadBlock.res.toState s
  have hh := symRun_sound pathHeadBlock (pathCodeAt 0 11 (by decide)) s hpc (by
    simp [Result.obligs, pathHeadBlock.res, Oblig.all])
  refine ⟨t, hh, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
  have hf1 : p.lf1.val < 2 ^ 64 := p.lf1.isLt.trans (by decide)
  have hf3 : p.lf3.val < 2 ^ 64 := p.lf3.isLt.trans (by decide)
  change ((if (s.getMem 0x10f0#64).ult 960#64 then 1#64 else 0#64) +
      (if (s.getMem 0x1100#64).ult 312#64 then 1#64 else 0#64) <<< 1) = _
  rw [h1, h3, BitVec.ult_eq_decide, BitVec.ult_eq_decide,
    bv_ofNat_toNat_of_lt hf1, bv_ofNat_toNat_of_lt hf3]
  by_cases a : p.lf1.val < 960 <;> by_cases b : p.lf3.val < 312 <;>
    simp [HTPos.flags, shallow, htDeep, a, b, Nat.not_le_of_lt, Nat.le_of_not_gt]

theorem path_classify (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x39d8#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (3 - p.flags) ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem := by
  obtain ⟨t, hs, hp, hf, a, b, c, ra, hm, _⟩ := path_classify_frame s p hpc h1 h3
  exact ⟨t, hs, hp, hf, a, b, c, ra, hm⟩

shrincs_block pathCmpDeep := symRun {} (pathCut 11 2) (pathPC 11) 2
shrincs_block pathCmpShallow1 := symRun {} (pathCut 14 2) (pathPC 14) 2
shrincs_block pathCmpShallow3 := symRun {} (pathCut 17 2) (pathPC 17) 2
shrincs_block pathJumpDeep := symRun {} (pathCut 13 1) (pathPC 13) 1
shrincs_block pathJumpShallow1 := symRun {} (pathCut 16 1) (pathPC 16) 1
shrincs_block pathJumpShallow3 := symRun {} (pathCut 19 1) (pathPC 19) 1
shrincs_block pathJumpBoth := symRun {} (pathCut 20 1) (pathPC 20) 1

private theorem path_cmp_pc (a b yes no : Word) :
    (if a != b then no else yes) = (if a = b then yes else no) := by
  by_cases h : a = b <;> simp [h]

private theorem path_jumps (s : MachineState) (f : Fin 4) (hpc : s.pc = pathPC 11)
    (hf : s.getReg .x6 = BitVec.ofNat 64 (3 - f.val)) :
    ∃ t k, k ≤ 7 ∧ Steps verifyImage s k k t ∧ t.pc = pathRouteEntry f ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem ∧ RegsPreserved allClob s t := by
  let a := pathCmpDeep.res.toState s
  let b := pathCmpShallow1.res.toState a
  let c := pathCmpShallow3.res.toState b
  have ha := symRun_sound pathCmpDeep (pathCodeAt 11 2 (by decide)) s hpc (by
    simp [Result.obligs, pathCmpDeep.res, Oblig.all])
  have pa : a.pc = if s.getReg .x6 = 3#64 then pathPC 13 else pathPC 14 :=
    path_cmp_pc _ _ _ _
  have pb : b.pc = if s.getReg .x6 = 2#64 then pathPC 16 else pathPC 17 :=
    path_cmp_pc _ _ _ _
  have pc : c.pc = if s.getReg .x6 = 1#64 then pathPC 19 else pathPC 20 :=
    path_cmp_pc _ _ _ _
  by_cases h0 : f.val = 0
  · have hpa : a.pc = pathPC 13 := by rw [pa, hf, h0]; rfl
    have hj := symRun_sound pathJumpDeep (pathCodeAt 13 1 (by decide)) a hpa (by
      simp [Result.obligs, pathJumpDeep.res, Oblig.all])
    refine ⟨_, 3, by decide, ha.trans hj, ?_, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
    simp [pathRouteEntry, h0, Result.toState_pc, pathJumpDeep.res, E.eval]
  have hpa : a.pc = pathPC 14 := by
    rw [pa, hf, if_neg]
    intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hn
    omega
  have hb := symRun_sound pathCmpShallow1 (pathCodeAt 14 2 (by decide)) a hpa (by
    simp [Result.obligs, pathCmpShallow1.res, Oblig.all])
  by_cases h1 : f.val = 1
  · have hpb : b.pc = pathPC 16 := by rw [pb, hf, h1]; rfl
    have hj := symRun_sound pathJumpShallow1 (pathCodeAt 16 1 (by decide)) b hpb (by
      simp [Result.obligs, pathJumpShallow1.res, Oblig.all])
    refine ⟨_, 5, by decide, (ha.trans hb).trans hj, ?_, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
    simp [pathRouteEntry, h1, Result.toState_pc, pathJumpShallow1.res, E.eval]
  have hpb : b.pc = pathPC 17 := by
    rw [pb, hf, if_neg]
    intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hn
    omega
  have hc := symRun_sound pathCmpShallow3 (pathCodeAt 17 2 (by decide)) b hpb (by
    simp [Result.obligs, pathCmpShallow3.res, Oblig.all])
  by_cases h2 : f.val = 2
  · have hpc' : c.pc = pathPC 19 := by rw [pc, hf, h2]; rfl
    have hj := symRun_sound pathJumpShallow3 (pathCodeAt 19 1 (by decide)) c hpc' (by
      simp [Result.obligs, pathJumpShallow3.res, Oblig.all])
    refine ⟨_, 7, by decide, ((ha.trans hb).trans hc).trans hj, ?_, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
    simp [pathRouteEntry, h2, Result.toState_pc, pathJumpShallow3.res, E.eval]
  have h3 : f.val = 3 := by have := f.isLt; omega
  have hpc' : c.pc = pathPC 20 := by rw [pc, hf, h3]; rfl
  have hj := symRun_sound pathJumpBoth (pathCodeAt 20 1 (by decide)) c hpc' (by
    simp [Result.obligs, pathJumpBoth.res, Oblig.all])
  refine ⟨_, 7, by decide, ((ha.trans hb).trans hc).trans hj, ?_, rfl, rfl, rfl, rfl, rfl,
      by intro r h; cases r <;> first | rfl | exact False.elim (h (by decide))⟩
  simp [pathRouteEntry, h3, Result.toState_pc, pathJumpBoth.res, E.eval]

/-- Every path reaches its route-specific body within 18 instructions with the wire intact. -/
theorem path_dispatch_frame (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t k, k ≤ 18 ∧ Steps verifyImage s k k t ∧
      t.pc = pathRouteEntry ⟨p.flags, (slot_mod_spec p).1⟩ ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem ∧ RegsPreserved allClob s t := by
  obtain ⟨u, hstep, hp, hf, a, b, c, ra, hm, ru⟩ := path_classify_frame s p hpc h1 h3
  obtain ⟨t, k, hk, hs, hr, a', b', c', ra', hm', rt⟩ := path_jumps u ⟨p.flags, (slot_mod_spec p).1⟩ hp hf
  exact ⟨t, 11 + k, by omega, hstep.trans hs, hr, a'.trans a, b'.trans b, c'.trans c, ra'.trans ra, hm'.trans hm,
    ru.trans rt (fun _ h => h) (fun _ h => h)⟩

theorem path_dispatch (s : MachineState) (p : HTPos) (hpc : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t k, k ≤ 18 ∧ Steps verifyImage s k k t ∧
      t.pc = pathRouteEntry ⟨p.flags, (slot_mod_spec p).1⟩ ∧
      t.getReg .x8 = 0x850#64 ∧ t.getReg .x9 = 0x4000#64 ∧ t.getReg .x18 = 0x3000#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.mem = s.mem := by
  obtain ⟨t, k, hk, hs, hp, a, b, c, ra, hm, _⟩ := path_dispatch_frame s p hpc h1 h3
  exact ⟨t, k, hk, hs, hp, a, b, c, ra, hm⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
