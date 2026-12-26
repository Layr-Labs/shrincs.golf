-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Prove direct initialization of the shorter verifier input.
-- Modified 2026-12-17. Use the new verifier startup cost of 93554 instructions and 98684 cycles in both early rejection proofs.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier start-up is 972 steps shorter: the two query-free rejections take 124,108 and 110,808 cycles.
-- Modified by ty-perbole. Derive both shallow-leaf offsets and their sum for a single shared path route.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-17 (Yukon, pad chain): the path dispatcher also loads the chain base into x28 and branches on its two classification bits; the path budget follows the chain.
-- Modified 2026-12-17 (Yukon, path links): the path dispatcher also starts the digit pointer and the bit offset of the shared path core.
-- Modified 2026-12-16 (Yukon, digit calls): prove the base-register divisor loads and the shared digit routine of the unrolled groups; later code addresses move down and the unpacker takes 223 more cycles.
-- Modified 2026-12-16 (Yukon, scan loop): prove the long-division scan as a loop over limb pairs; later code addresses move down and the unpacker takes 1,091 more cycles.
-- Modified 2026-12-16 (Yukon, limb loop): prove the nineteen-pass loop that copies the suffix limbs; later code addresses move down and the unpacker saves 88 cycles.
-- Modified 2026-12-16 (Yukon, group loop): prove the loop over the 32 suffix groups that divide by 135^4 and move the later code addresses.
-- Modified 2026-12-16 by PiHiker. Place the shared scan after the unpack return to remove one jump, as in PR 981.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker. Prove the shared scan and its return link.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.PkMath
import ShrincsGolfCandidate.Match.Machine.VdpStart
import ShrincsGolfCandidate.Match.CodeWDig
set_option debug.skipKernelTC true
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
  ∀ (s : MachineState) (sig : Sig), s.pc = VF_PC_unpack_sig → RodataAt s → TableAt s → readBuffer s 80 2753 = sig →
    ∃ t k cyc, k ≤ 17387 ∧ cyc ≤ 17387 ∧ Steps verifyImage s k cyc t ∧
      RegsPreserved allClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10e8), (0x1a20, 0x1a48),
        (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)] s t ∧
      match decodeSig sig with
      | none => t.pc = VF_PC_vf_fail
      | some _ => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          ∃ ds, FracCodec.decodeChecked smallRad (sig.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
            RawSigAt t (rawFields sig ds)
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
private def saltRejectCode : List (BitVec 32) := [0xde1fe06f#32]

abbrev VF_PC_suffix : Word := 0x224c#64

shrincs_block unpackSaltBlock := symRun {} saltCode VF_PC_unpack_sig 15
shrincs_block unpackSaltRejectBlock := symRun {} saltRejectCode 0x230c#64 1

private theorem codeAt_salt : CodeAt verifyImage VF_PC_unpack_sig saltCode :=
  CodeAt.sub codeAt_unpack 0 15 (by rw [code_unpack_length]; decide)

private theorem codeAt_saltReject : CodeAt verifyImage 0x230c#64 saltRejectCode := by
  have hc := CodeAt.sub codeAt_suffixCheckWords 2 1 (by decide)
  simpa only [show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 61) + BitVec.ofNat 64 (4 * 2) = 0x230c#64 from by decide,
    show (suffixCheckWords.drop 2).take 1 = saltRejectCode from by decide] using hc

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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) :
    let x := (raw.extractLsb' OFF_SALT SALT_BITS).toNat
    ∃ t, Steps verifyImage s 15 15 t ∧
      t.pc = (if x < SALT_P then VF_PC_suffix else 0x230c#64) ∧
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
  have hbranch : t.pc = (if x < SALT_P then VF_PC_suffix else 0x230c#64) := by
    simp only [t, Result.toState_pc, unpackSaltBlock.res, E.eval, CmpOp.eval, BinOp.eval]
    change (if (((s.getMem 88#64 <<< 37 >>> 37) +
        ((if (s.getMem 80#64).ult 18446744073709551571#64 then 1#64 else 0#64) ^^^ 1#64)) >>> 27) != 0#64
      then 0x230c#64 else VF_PC_suffix) = if x < SALT_P then VF_PC_suffix else 0x230c#64
    rw [show ∀ a b : Word, (a != b) = (!(a == b)) from fun _ _ => rfl]
    rw [hlo, hhi, saltBranch x (BitVec.isLt _)]
    by_cases h : x < SALT_P <;> simp [h]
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

abbrev suffixPC (offset : Nat) : Word := (VF_PC_unpack_sig - 4#64) + BitVec.ofNat 64 (4 * offset)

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
    CodeAt verifyImage (suffixPC (145 + k)) (suffixScanCut k n) := by
  have hc := CodeAt.sub codeAt_suffixShared k n h
  rwa [show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 144) = suffixPC 145 from rfl, suffixPC_add] at hc

private theorem codeAt_suffixHalf (h : Nat) (hh : h < 2) :
    CodeAt verifyImage (suffixPC (157 - 6 * h)) (suffixHalfCode h) := by
  interval_cases h
  · exact codeAt_suffixScanCut 12 6 (by decide)
  · exact codeAt_suffixScanCut 6 6 (by decide)

shrincs_block suffixScanEnter := symRun {} (suffixScanCut 0 6) (suffixPC 145) 6
shrincs_block suffixScanBack := symRun {} (suffixScanCut 18 2) (suffixPC 163) 2

private def scanPos (n : Nat) : Nat := if n = 0 then 165 else 157 - 6 * ((n - 1) % 2)

private theorem scan_enter_facts : ∀ k : Fin 38,
    ((BitVec.ofNat 64 k.val >>> 1) <<< 3) + 0x5000#64 = BitVec.ofNat 64 (0x5000 + 8 * (k.val / 2)) ∧
    (if ((BitVec.ofNat 64 k.val &&& 1#64) == 0#64) = true then suffixPC 157 else suffixPC 151) =
      suffixPC (scanPos (k.val + 1)) := by decide +kernel

private theorem scan_back_facts : ∀ k : Fin 19,
    (if (!(BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64).ult 0x5000#64) = true
      then suffixPC 151 else suffixPC 165) = suffixPC (scanPos (2 * k.val)) ∧
    (k.val ≠ 0 → BitVec.ofNat 64 (0x5000 + 8 * k.val) + 18446744073709551608#64 =
      BitVec.ofNat 64 (0x5000 + 8 * (k.val - 1))) := by decide +kernel

private theorem suffix_scan_enter (s : MachineState) (m : Nat) (hm : m < 38)
    (hpc : s.pc = suffixPC 145) (hb : s.getReg .x19 = 0x5000#64)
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
  · change (if ((s.getReg .x31 &&& 1#64) == 0#64) = true then suffixPC 157 else suffixPC 151) = _
    rw [h31]
    exact e2
  · rw [h6, h31, hb]
    exact e1

private theorem suffix_scan_back (s : MachineState) (k : Nat) (hk : k < 19)
    (hpc : s.pc = suffixPC 163) (hb : s.getReg .x19 = 0x5000#64)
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
      then suffixPC 151 else suffixPC 165) = _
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
      t.pc = suffixPC 165 ∧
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
    have hpos : scanPos (n + 1) = 157 - 6 * (n % 2) := by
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
    have hpu : u.pc = suffixPC (163 - 6 * (n % 2)) := by
      rw [hpc, show (24#64 : Word) = BitVec.ofNat 64 (4 * 6) from rfl, suffixPC_add]
      congr 1
      omega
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
    (hp : s.pc = suffixPC 145) (hb : s.getReg .x19 = 0x5000#64)
    (hd : 0 < d) (hd32 : d < 2 ^ 32) (hdiv : s.getReg .x5 = BitVec.ofNat 64 d)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (n - 1)) (hN : N < 2 ^ (32 * n))
    (hlimbs : ∀ i < 38, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) :
    ∃ t, Steps verifyImage s (6 + 6 * n + 2 * ((n + 1) / 2)) (6 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 165 ∧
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
    (hp : s.pc = suffixPC 165) (hr : s.getReg .x28 = dst) (hmask : dst &&& ~~~1#64 = dst) :
    Steps verifyImage s 1 1 (s.setPC dst) := by
  have hc : CodeAt verifyImage (suffixPC 165) [0x000e0067#32] :=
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

abbrev VF_PC_unpack_canonical : Word := suffixPC 90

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
  rwa [show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 15) = suffixPC 16 from rfl, suffixPC_add] at hc

shrincs_block suffixCutSetup := symRun {} (suffixCutCut 0 3) (suffixPC 16) 3
shrincs_block suffixCutBody := symRun {} (suffixCutCut 3 9) (suffixPC 19) 9
shrincs_block suffixCutTail := symRun {} (suffixCutCut 12 4) (suffixPC 28) 4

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
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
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

def SuffixDigitsAt (s : MachineState) (start : Nat) (digits : List Nat) : Prop :=
  ∀ j < digits.length, s.getMem (BitVec.ofNat 64 (suffixDigitAddr (start + j))) =
    BitVec.ofNat 64 (digits.getD j 0)

/-! Yukon C16 (idea: RKursatV, submission 979dcf0d (change 16)): the scripted groups 0, 1 and 34..42 run through an
interpreter over the op table at 0xfc0 (`TableAt`). -/

set_option maxRecDepth 8000

private theorem suffixPC_even : ∀ k : Fin 512,
    suffixPC k.val &&& 18446744073709551614#64 = suffixPC k.val := by decide +kernel

private theorem tableAt_keep {s t : MachineState} {ranges : List (Nat × Nat)} (h : TableAt s)
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, 0x1000 ≤ r.1) : TableAt t := by
  intro i hi
  rw [hm _ (fun r hr' => .inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := hr r hr'; omega))]
  exact h i hi

private theorem tableAt_same {s t : MachineState} (h : TableAt s) (hm : ∀ a, t.getMem a = s.getMem a) :
    TableAt t := fun i hi => (hm _).trans (h i hi)

private def interpCut (k n : Nat) : List (BitVec 32) := (interpCode.drop k).take n

private theorem codeAt_interpCut (k n : Nat) (h : k + n ≤ 17) :
    CodeAt verifyImage (suffixPC (65 + k)) (interpCut k n) := by
  have hc := CodeAt.sub codeAt_interp k n h
  rwa [show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 64) = suffixPC 65 from rfl, suffixPC_add] at hc

shrincs_block interpStartB := symRun {} (interpCut 0 3) (suffixPC 65) 3
shrincs_block interpClassB := symRun {} (interpCut 4 3) (suffixPC 69) 3
shrincs_block interpEndB := symRun {} (interpCut 7 1) (suffixPC 72) 1
shrincs_block interpFixB := symRun {} (interpCut 8 2) (suffixPC 73) 2
shrincs_block interp612B := symRun {} (interpCut 10 1) (suffixPC 75) 1
shrincs_block interpDigB := symRun {} (interpCut 11 5) (suffixPC 76) 5
shrincs_block interpRetB := symRun {} (interpCut 16 1) (suffixPC 81) 1

private theorem opTable_bytes : ∀ k : Fin 64,
    (extractByte (opWords.getD (k.val / 8) 0) (k.val % 8)).zeroExtend 64 = BitVec.ofNat 64 (opTable.getD k.val 0) := by
  decide +kernel

private theorem opTable_small : ∀ k : Fin 64, opTable.getD k.val 0 < 256 := by decide +kernel

private theorem interp_lbu (s : MachineState) (k : Nat) (hk : k < 64) (hpc : s.pc = suffixPC 68)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k)) (ht : TableAt s) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = suffixPC 69 ∧
      t.getReg .x5 = BitVec.ofNat 64 (opTable.getD k 0) ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt verifyImage (suffixPC 68) [0xfc074283#32] := codeAt_interpCut 3 1 (by decide)
  have hf : fetch verifyImage s = some (.base (.LBU .x5 .x14 0xfc0#12)) :=
    CodeAt.fetch_at hc 0 0xfc074283#32 rfl s (by simpa using hpc)
  have haddr : s.getReg .x14 + signExtend12 0xfc0#12 = BitVec.ofNat 64 (0xfc0 + k) := by
    rw [h14, show signExtend12 0xfc0#12 = 18446744073709551552#64 by decide,
      show 0x1000 + k = (0xfc0 + k) + 64 by omega, ← bv_ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 64 + 18446744073709551552#64 = 0#64 by decide, BitVec.add_zero]
  have hv : accessValid (BitVec.ofNat 64 (0xfc0 + k)) (LoadKind.bu).width = true := by
    simp only [accessValid, rangeValid, LoadKind.width, bv_ofNat_toNat_of_lt (by omega : 0xfc0 + k < 2 ^ 64),
      Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES]
    omega
  have hbyte : (LoadKind.bu).read s (BitVec.ofNat 64 (0xfc0 + k)) = BitVec.ofNat 64 (opTable.getD k 0) := by
    change (s.getByte (BitVec.ofNat 64 (0xfc0 + k))).zeroExtend 64 = _
    have he := getByte_aligned_eq s 0xfc0#64 (by decide) (k / 8) (k % 8) (Nat.mod_lt _ (by decide))
      (by rw [show (0xfc0#64 : Word).toNat = 0xfc0 from rfl]; omega)
    rw [show (0xfc0#64 : Word).toNat = 0xfc0 from rfl, show 8 * (k / 8) + k % 8 = k by omega,
      show (0xfc0#64 : Word) = BitVec.ofNat 64 0xfc0 from rfl, bv_ofNat_add] at he
    rw [he, ht (k / 8) (by omega)]
    exact opTable_bytes ⟨k, hk⟩
  let t := (s.setReg .x5 (BitVec.ofNat 64 (opTable.getD k 0))).setPC (s.pc + 4)
  have hs : ordinaryStep s (.base (.LBU .x5 .x14 0xfc0#12)) = some t := by
    rw [classify_sound (m := .load .bu .x5 .x14 (signExtend12 0xfc0#12)) rfl s]
    simp only [Micro.exec, haddr, hv, if_true, hbyte, t]
  refine ⟨t, Steps.step hf hs (Steps.refl _), ?_, ?_, ?_, fun _ => rfl⟩
  · change s.pc + 4 = _
    rw [hpc, show (4 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, suffixPC_add]
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (r := .x5) (by decide)
  · intro x hx
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hx (by simp))

private theorem interp_fetch (s : MachineState) (k op : Nat) (hk : k < 64) (hop : opTable.getD k 0 = op)
    (hpc : s.pc = suffixPC 68)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k)) (ht : TableAt s) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = (if 192 ≤ op then suffixPC 65 else suffixPC 72) ∧
      t.getReg .x5 = BitVec.ofNat 64 op ∧ t.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + 1)) ∧
      (192 ≤ op → t.getReg .x31 = BitVec.ofNat 64 (op - 192)) ∧
      RegsPreserved [.x5, .x14, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, hsu, hpu, h5, hru, hmu⟩ := interp_lbu s k hk hpc h14 ht
  rw [hop] at h5
  have hob : op < 256 := hop ▸ opTable_small ⟨k, hk⟩
  let t := interpClassB.res.toState u
  have ht' : Steps verifyImage u 3 3 t :=
    symRun_sound interpClassB (codeAt_interpCut 4 3 (by decide)) u hpu trivial
  have h31 : t.getReg .x31 = u.getReg .x5 + 0xffffffffffffff40#64 := rfl
  have h14' : t.getReg .x14 = u.getReg .x14 + 1#64 := rfl
  have hcmp : ∀ v : Fin 256, (!BitVec.slt (BitVec.ofNat 64 v.val + 0xffffffffffffff40#64) 0#64) = decide (192 ≤ v.val) ∧
      (192 ≤ v.val → BitVec.ofNat 64 v.val + 0xffffffffffffff40#64 = BitVec.ofNat 64 (v.val - 192)) := by
    decide +kernel
  obtain ⟨c1, c2⟩ := hcmp ⟨op, hob⟩
  refine ⟨t, (hsu.trans ht').of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, fun a => hmu a⟩
  · simp only [t, Result.toState_pc, interpClassB.res, E.eval, BinOp.eval, CmpOp.eval, h5, c1]
    by_cases hb : 192 ≤ op
    · simp only [hb, decide_true, if_true]; rfl
    · simp only [hb, decide_false, if_false]; rfl
  · exact (show t.getReg .x5 = u.getReg .x5 from rfl).trans h5
  · rw [h14', (hru .x14 (by decide)).trans h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      Nat.add_assoc]
  · intro hb
    rw [h31, h5]
    exact c2 hb
  · exact hru.trans (c := [.x5, .x14, .x31]) (SymState.regsPreserved (clob := [.x14, .x31]) rfl u _) (by decide)
      (by decide)

private theorem opNonzero : ∀ v : Fin 192, 0 < v.val → (BitVec.ofNat 64 v.val == 0#64) = false := by decide +kernel

private theorem digitRadix_ops : ∀ r ∈ digitRadices,
    0 < suffixRadixOp r ∧ suffixRadixOp r < 192 ∧ (suffixRadixOp r = 2 ↔ r = 612) ∧
    (r ≠ 612 → suffixRadixOp r = r) ∧ 0 < r ∧ r < 2 ^ 64 := by decide +kernel

private theorem interp_tail (u4 : MachineState) (r N j : Nat) (hr0 : 0 < r) (hr64 : r < 2 ^ 64) (hN : N < 2 ^ 64)
    (hj : j < 179) (hp4 : u4.pc = suffixPC 76) (h5 : u4.getReg .x5 = BitVec.ofNat 64 r)
    (hv : u4.getReg .x11 = BitVec.ofNat 64 N) (h30 : u4.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage u4 5 11 t ∧ t.pc = suffixPC 68 ∧ t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧ RegsPreserved [.x6, .x11, .x30] u4 t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r)
        else u4.getMem a := by
  have k0 : u4.getReg .x30 + 0#64 = BitVec.ofNat 64 (suffixDigitAddr j) := by
    rw [BitVec.add_zero, h30]
  have hobl : interpDigB.res.obligs u4 := by
    simp only [Result.obligs, interpDigB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k0]
    exact accessValid_of_align8 (by unfold suffixDigitAddr; omega) (by unfold MEMORY_BYTES suffixDigitAddr; omega)
  let t := interpDigB.res.toState u4
  have hst : Steps verifyImage u4 5 11 t :=
    symRun_sound interpDigB (codeAt_interpCut 11 5 (by decide)) u4 hp4 hobl
  have hd : rv64_divu (u4.getReg .x11) (u4.getReg .x5) = BitVec.ofNat 64 (N / r) := by
    rw [hv, h5, rv64_divu_ofNat _ _ hN hr0 hr64]
  have hm : rv64_remu (u4.getReg .x11) (u4.getReg .x5) = BitVec.ofNat 64 (N % r) := by
    rw [hv, h5, rv64_remu_ofNat _ _ hN hr0 hr64]
  refine ⟨t, hst, rfl, hd, ?_, SymState.regsPreserved (clob := [.x6, .x11, .x30]) rfl u4 _, ?_⟩
  · change u4.getReg .x30 + 8#64 = _
    rw [h30, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    rfl
  · intro a
    simp only [t, Result.toState_getMem, interpDigB.res, memEval, Addr.eval, E.eval, BinOp.eval, k0, hm]

private theorem interp_digit (s : MachineState) (k r N j : Nat) (hk : k < 64) (hr : r ∈ digitRadices)
    (hop : opTable.getD k 0 = suffixRadixOp r) (hN : N < 2 ^ 64) (hj : j < 179)
    (hpc : s.pc = suffixPC 68) (ht : TableAt s) (h14 : s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k))
    (hv : s.getReg .x11 = BitVec.ofNat 64 N) (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j)) :
    ∃ t, Steps verifyImage s (12 + (if r = 612 then 1 else 0)) (18 + (if r = 612 then 1 else 0)) t ∧
      t.pc = suffixPC 68 ∧ t.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (N / r) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x14, .x30, .x31] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (N % r)
        else s.getMem a := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := digitRadix_ops r hr
  obtain ⟨u, hsu, hpu, h5, h14u, _, hru, hmu⟩ := interp_fetch s k (suffixRadixOp r) hk hop hpc h14 ht
  rw [if_neg (by omega)] at hpu
  let u2 := interpEndB.res.toState u
  have hs2 : Steps verifyImage u 1 1 u2 :=
    symRun_sound interpEndB (codeAt_interpCut 7 1 (by decide)) u hpu trivial
  have hp2 : u2.pc = suffixPC 73 := by
    simp only [u2, Result.toState_pc, interpEndB.res, E.eval, CmpOp.eval, h5, opNonzero ⟨suffixRadixOp r, o2⟩ o1]
    rfl
  let u3 := interpFixB.res.toState u2
  have hs3 : Steps verifyImage u2 2 2 u3 :=
    symRun_sound interpFixB (codeAt_interpCut 8 2 (by decide)) u2 hp2 trivial
  have h5u2 : u2.getReg .x5 = BitVec.ofNat 64 (suffixRadixOp r) := h5
  have hfix : ∀ v : Fin 192, ((BitVec.ofNat 64 v.val + 0xfffffffffffffffe#64 != 0#64) = true ↔ v.val ≠ 2) := by
    decide +kernel
  have hp3 : u3.pc = if r = 612 then suffixPC 75 else suffixPC 76 := by
    simp only [u3, Result.toState_pc, interpFixB.res, E.eval, BinOp.eval, CmpOp.eval, h5u2]
    have hf := hfix ⟨suffixRadixOp r, o2⟩
    by_cases h612 : r = 612
    · rw [if_pos h612, if_neg (by rw [hf]; simp [o3.mpr h612])]; rfl
    · rw [if_neg h612, if_pos (by rw [hf]; intro e; exact h612 (o3.mp e))]; rfl
  have hr03 : RegsPreserved [.x5, .x6, .x14, .x31] s u3 :=
    hru.trans (c := [.x5, .x6, .x14, .x31])
      ((SymState.regsPreserved (clob := []) rfl u _).trans (c := [.x6]) (SymState.regsPreserved (clob := [.x6]) rfl u2 _)
        (by decide) (by decide)) (by decide) (by decide)
  have h11 : u3.getReg .x11 = BitVec.ofNat 64 N := (hr03 .x11 (by decide)).trans hv
  have h30' : u3.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j) := (hr03 .x30 (by decide)).trans h30
  have h14' : u3.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + 1)) :=
    (show u3.getReg .x14 = u.getReg .x14 from rfl).trans h14u
  by_cases h612 : r = 612
  · have hp3' : u3.pc = suffixPC 75 := hp3.trans (if_pos h612)
    let w := interp612B.res.toState u3
    have hw : Steps verifyImage u3 1 1 w :=
      symRun_sound interp612B (codeAt_interpCut 10 1 (by decide)) u3 hp3' trivial
    have hrw : RegsPreserved [.x5] u3 w := SymState.regsPreserved rfl u3 _
    have hw5 : w.getReg .x5 = BitVec.ofNat 64 r := by subst h612; rfl
    obtain ⟨t, hst, hpt, h11t, h30t, hrt, hmt⟩ := interp_tail w r N j o5 o6 hN hj rfl hw5
      ((hrw .x11 (by decide)).trans h11) ((hrw .x30 (by decide)).trans h30')
    refine ⟨t, ((((hsu.trans hs2).trans hs3).trans hw).trans hst).of_eq (by rw [if_pos h612])
      (by rw [if_pos h612]), hpt, (hrt .x14 (by decide)).trans ((hrw .x14 (by decide)).trans h14'), h11t, h30t,
      (hr03.trans (c := [.x5, .x6, .x14, .x31]) hrw (by decide) (by decide)).trans hrt (by decide) (by decide), fun a => ?_⟩
    rw [hmt a]
    split_ifs
    · rfl
    · exact (show w.getMem a = u.getMem a from rfl).trans (hmu a)
  · have hp3' : u3.pc = suffixPC 76 := hp3.trans (if_neg h612)
    have hrf : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved rfl u2 _
    have e5 : u3.getReg .x5 = u2.getReg .x5 := hrf .x5 (by decide)
    have e6 : suffixRadixOp r = r := o4 h612
    have hw5 : u3.getReg .x5 = BitVec.ofNat 64 r := by rw [e5, h5u2, e6]
    obtain ⟨t, hst, hpt, h11t, h30t, hrt, hmt⟩ := interp_tail u3 r N j o5 o6 hN hj hp3' hw5 h11 h30'
    refine ⟨t, (((hsu.trans hs2).trans hs3).trans hst).of_eq (by rw [if_neg h612]) (by rw [if_neg h612]), hpt,
      (hrt .x14 (by decide)).trans h14', h11t, h30t, hr03.trans hrt (by decide) (by decide), fun a => ?_⟩
    rw [hmt a]
    split_ifs
    · rfl
    · exact hmu a

private theorem interp_end (s : MachineState) (k : Nat) (hk : k < 64) (hop : opTable.getD k 0 = 0)
    (hpc : s.pc = suffixPC 68) (ht : TableAt s) (h14 : s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k))
    (ret : Word) (h13 : s.getReg .x13 = ret) (hret : ret &&& 18446744073709551614#64 = ret) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = ret ∧ t.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + 1)) ∧
      RegsPreserved [.x5, .x14, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, hsu, hpu, h5, h14u, _, hru, hmu⟩ := interp_fetch s k 0 hk hop hpc h14 ht
  rw [if_neg (by omega)] at hpu
  let u2 := interpEndB.res.toState u
  have hs2 : Steps verifyImage u 1 1 u2 :=
    symRun_sound interpEndB (codeAt_interpCut 7 1 (by decide)) u hpu trivial
  have hp2 : u2.pc = suffixPC 81 := by
    simp only [u2, Result.toState_pc, interpEndB.res, E.eval, CmpOp.eval, h5]
    rfl
  let t := interpRetB.res.toState u2
  have hs3 : Steps verifyImage u2 1 1 t :=
    symRun_sound interpRetB (codeAt_interpCut 16 1 (by decide)) u2 hp2 trivial
  refine ⟨t, ((hsu.trans hs2).trans hs3).of_eq rfl rfl, ?_, ?_, ?_, fun a => hmu a⟩
  · change u2.getReg .x13 &&& 18446744073709551614#64 = ret
    rw [show u2.getReg .x13 = u.getReg .x13 from rfl, hru .x13 (by decide), h13, hret]
  · exact h14u
  · exact hru.trans (c := [.x5, .x14, .x31])
      ((SymState.regsPreserved (clob := []) rfl u _).trans (SymState.regsPreserved (clob := []) rfl u2 _)
        (fun _ h => h) (by decide)) (by decide) (by decide)

private theorem interp_digits (rs : List Nat) :
    ∀ (s : MachineState) (k i N : Nat), i + rs.length ≤ 179 → k + rs.length ≤ 64 →
    (∀ r ∈ rs, r ∈ digitRadices) → N < 2 ^ 64 →
    (∀ m < rs.length, opTable.getD (k + m) 0 = suffixRadixOp (rs.getD m 0)) →
    s.pc = suffixPC 68 → TableAt s → s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k) →
    s.getReg .x11 = BitVec.ofNat 64 N → s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr i) →
    ∃ t, Steps verifyImage s (12 * rs.length + rs.count 612) (18 * rs.length + rs.count 612) t ∧
      t.pc = suffixPC 68 ∧ TableAt t ∧ t.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + rs.length)) ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (i + rs.length)) ∧
      RegsPreserved [.x5, .x6, .x11, .x14, .x30, .x31] s t ∧
      MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + rs.length))] s t ∧
      SuffixDigitsAt t i (decode rs N) := by
  induction rs with
  | nil =>
    intro s k i N _ _ _ _ _ hp ht h14 _ h30
    refine ⟨s, Steps.refl s, hp, ht, by simpa using h14, h30, fun _ _ => rfl, MemEqOutside.refl _ s, ?_⟩
    intro j hj
    simp only [decode_nil, List.length_nil] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons r rs ih =>
    intro s k i N hi hk hrs hN hops hp ht h14 hn h30
    have hi' : i + 1 + rs.length ≤ 179 := by simp only [List.length_cons] at hi; omega
    have hk' : (k + 1) + rs.length ≤ 64 := by simp only [List.length_cons] at hk; omega
    obtain ⟨u, hst, hpu, h14u, hq, h30u, hreg, hmem⟩ := interp_digit s k r N i (by simp at hk; omega)
      (hrs r List.mem_cons_self) (by simpa using hops 0 (by simp)) hN (by omega) hp ht h14 hn h30
    have hmu : MemEqOutside [(suffixDigitAddr i, suffixDigitAddr (i + 1))] s u := by
      intro a ha
      rw [hmem, if_neg]
      intro e
      have hh := ha _ List.mem_cons_self
      rw [e, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)] at hh
      unfold suffixDigitAddr at hh
      omega
    have htu : TableAt u := tableAt_keep ht hmu (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; unfold suffixDigitAddr; omega)
    obtain ⟨t, hst', hpt, htt, h14t, h30t, hreg', hmem', hd⟩ := ih u (k + 1) (i + 1) (N / r) hi' hk'
      (fun d hd => hrs d (List.mem_cons_of_mem _ hd)) ((Nat.div_le_self _ _).trans_lt hN)
      (fun m hm => by rw [show k + 1 + m = k + (m + 1) by omega]; simpa using hops (m + 1) (by simp; omega))
      hpu htu h14u hq h30u
    have hend : i + (r :: rs).length = i + 1 + rs.length := by simp only [List.length_cons]; omega
    refine ⟨t, (hst.trans hst').of_eq ?_ ?_, hpt, htt, ?_, ?_, hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      ?_, ?_⟩
    · simp only [List.length_cons, List.count_cons]; split_ifs <;> simp_all <;> omega
    · simp only [List.length_cons, List.count_cons]; split_ifs <;> simp_all <;> omega
    · rw [h14t]; simp only [List.length_cons]; congr 2; omega
    · rw [h30t, hend]
    · intro a ha
      have hh : a.toNat < suffixDigitAddr i ∨ suffixDigitAddr (i + (r :: rs).length) ≤ a.toNat :=
        ha _ List.mem_cons_self
      rw [hend] at hh
      rw [hmem' a (by
        intro rg hrg
        simp only [List.mem_singleton] at hrg
        subst rg
        show a.toNat < suffixDigitAddr (i + 1) ∨ suffixDigitAddr (i + 1 + rs.length) ≤ a.toNat
        unfold suffixDigitAddr at hh ⊢
        omega), hmu a (by
        intro rg hrg
        simp only [List.mem_singleton] at hrg
        subst rg
        unfold suffixDigitAddr at hh ⊢
        omega)]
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

private theorem interp_start (s : MachineState) (k n N d addr : Nat) (hk : k < 64)
    (hop : opTable.getD k 0 = 192 + (n - 1)) (h1 : 1 ≤ n) (hn : n ≤ 38)
    (hpc : s.pc = suffixPC 68) (ht : TableAt s) (h14 : s.getReg .x14 = BitVec.ofNat 64 (0x1000 + k))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 addr) (ha8 : addr % 8 = 0) (ha : 16 ≤ addr ∧ addr + 8 ≤ 2 ^ 24)
    (hdiv : s.getMem (BitVec.ofNat 64 addr) = BitVec.ofNat 64 d) (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (hbase : s.getReg .x19 = 0x5000#64) (hN : N < 2 ^ (32 * n))
    (hlimbs : ∀ i < 38, suffixLimb s i = BitVec.ofNat 32 (suffixLimbDigit N i)) :
    ∃ t, Steps verifyImage s (14 + 6 * n + 2 * ((n + 1) / 2)) (14 + 12 * n + 2 * ((n + 1) / 2)) t ∧
      t.pc = suffixPC 68 ∧ t.getReg .x14 = BitVec.ofNat 64 (0x1000 + (k + 1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (addr - 16) ∧ t.getReg .x11 = BitVec.ofNat 64 (N % d) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x15, .x28, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098)] s t ∧
      ∀ i < 38, suffixLimb t i = BitVec.ofNat 32 (suffixLimbDigit (N / d) i) := by
  obtain ⟨u, hsu, hpu, _, h14u, h31u, hru, hmu⟩ := interp_fetch s k (192 + (n - 1)) hk hop hpc h14 ht
  rw [if_pos (by omega)] at hpu
  have h31 := h31u (by omega)
  rw [show 192 + (n - 1) - 192 = n - 1 by omega] at h31
  have k0 : u.getReg .x15 + 0#64 = BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, hru .x15 (by decide), h15]
  have hobl : interpStartB.res.obligs u := by
    simp only [Result.obligs, interpStartB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k0]
    exact accessValid_of_align8 ha8 (by unfold MEMORY_BYTES; omega)
  let v := interpStartB.res.toState u
  have hsv : Steps verifyImage u 3 3 v :=
    symRun_sound interpStartB (codeAt_interpCut 0 3 (by decide)) u hpu hobl
  have hpv : v.pc = suffixPC 145 := rfl
  have h5v : v.getReg .x5 = BitVec.ofNat 64 d := by
    change u.getMem (u.getReg .x15) = _
    rw [hru .x15 (by decide), h15, hmu, hdiv]
  have h28v : v.getReg .x28 = suffixPC 68 := rfl
  have h15v : v.getReg .x15 = BitVec.ofNat 64 (addr - 16) := by
    change u.getReg .x15 + 18446744073709551600#64 = _
    rw [hru .x15 (by decide), h15, show addr = (addr - 16) + 16 by omega, ← bv_ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 16 + 18446744073709551600#64 = 0#64 by decide, BitVec.add_zero, Nat.add_sub_cancel]
  have hruv : RegsPreserved [.x5, .x14, .x15, .x28, .x31] s v :=
    hru.trans (c := [.x5, .x14, .x15, .x28, .x31]) (SymState.regsPreserved (clob := [.x5, .x15, .x28]) rfl u _)
      (by decide) (by decide)
  have hmv : ∀ a, v.getMem a = s.getMem a := fun a => hmu a
  obtain ⟨w, hsw, hpw, hrem, hregs, hmw, hl⟩ := suffix_scan v n N d h1 hn hpv
    ((hruv .x19 (by decide)).trans hbase) hd hd32 h5v ((show v.getReg .x31 = u.getReg .x31 from rfl).trans h31)
    hN (fun i hi => by simpa only [suffixLimb, hmv] using hlimbs i hi)
  have hret := scan_return_to w (suffixPC 68) hpw ((hregs .x28 (by decide)).trans h28v)
    (suffixPC_even ⟨68, by decide⟩)
  have hrw : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x15, .x28, .x31] s w :=
    hruv.trans hregs (by decide) (by decide)
  refine ⟨w.setPC (suffixPC 68), (((hsu.trans hsv).trans hsw).trans hret).of_eq (by omega) (by omega), rfl,
    ?_, ?_, hrem, hrw, fun a ha => (hmw a ha).trans (hmv a), hl⟩
  · exact (hregs .x14 (by decide)).trans ((show v.getReg .x14 = u.getReg .x14 from rfl).trans h14u)
  · exact (hregs .x15 (by decide)).trans h15v

def suffixOpPos (i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 then 8 else if i ≤ 34 then 14 else
    ([20, 27, 32, 37, 43, 49, 54, 59] : List Nat).getD (i - 35) 0

def suffixDivAddr (i : Nat) : Nat :=
  RODATA_LO - 16 * (if suffixInLoop i || i = 34 then 3 else i + 1)

def suffixGroupPos (i : Nat) : Nat :=
  if i = 2 then 37 else if suffixInLoop i then 43 else if i = 34 then 60 else if i = 43 then 62 else 68

private def plainEnd (i : Nat) : Bool := i = 1 || i = 42

private def plainOk (i : Nat) : Bool :=
  let rs := suffixGroups.getD i []
  let p := suffixOpPos i
  let n := suffixLimbCounts.getD i 0
  (suffixInLoop i || i ≥ 43) ||
    (decide (opTable.getD p 0 = 192 + (n - 1)) &&
     (List.range rs.length).all (fun m => decide (opTable.getD (p + 1 + m) 0 = suffixRadixOp (rs.getD m 0))) &&
     decide (p + 1 + rs.length + (if plainEnd i then 1 else 0) ≤ 64) &&
     (if plainEnd i then decide (opTable.getD (p + 1 + rs.length) 0 = 0) &&
        decide (i = 42 ∨ suffixOpPos (i + 1) = p + 2 + rs.length)
      else decide (suffixOpPos (i + 1) = p + 1 + rs.length)) &&
     decide (1 ≤ n ∧ n ≤ 38))

private theorem plainOk_all : (List.range 43).all plainOk = true := by decide +kernel

private theorem plain_facts (i : Fin 43) (hu : suffixInLoop i.val = false) :
    let rs := suffixGroups.getD i.val []
    let p := suffixOpPos i.val
    let n := suffixLimbCounts.getD i.val 0
    opTable.getD p 0 = 192 + (n - 1) ∧
    (∀ m < rs.length, opTable.getD (p + 1 + m) 0 = suffixRadixOp (rs.getD m 0)) ∧
    p + 1 + rs.length + (if plainEnd i.val then 1 else 0) ≤ 64 ∧
    (plainEnd i.val = true → opTable.getD (p + 1 + rs.length) 0 = 0 ∧
      (i.val = 42 ∨ suffixOpPos (i.val + 1) = p + 2 + rs.length)) ∧
    (plainEnd i.val = false → suffixOpPos (i.val + 1) = p + 1 + rs.length) ∧
    1 ≤ n ∧ n ≤ 38 := by
  intro rs p n
  have h := List.all_eq_true.mp plainOk_all i.val (List.mem_range.mpr i.isLt)
  have hge : ¬ i.val ≥ 43 := by omega
  simp only [plainOk, hu, Bool.false_or, decide_eq_false hge, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, h5⟩
  · intro he
    rw [he, if_pos rfl] at h4
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h4
  · intro he
    rw [he] at h4
    simpa only [Bool.false_eq_true, if_false, decide_eq_true_eq] using h4

private theorem suffixGroupShape (i : Fin 43) :
    let rs := suffixGroups.getD i.val []
    rs ≠ [] ∧ rs.prod = suffixDivisors.getD i.val 0 ∧ 0 < rs.prod ∧ rs.prod < 2 ^ 32 ∧
      suffixDigitStart i.val + rs.length ≤ 179 ∧ rs.all (digitRadices.contains ·) = true ∧
      suffixDigitStart (i.val + 1) = suffixDigitStart i.val + rs.length := by
  fin_cases i <;> decide +kernel

def suffixPlainSteps (i : Nat) : Nat :=
  14 + 6 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    12 * (suffixGroups.getD i []).length + (suffixGroups.getD i []).count 612 + (if plainEnd i then 6 else 0)

def suffixPlainCycles (i : Nat) : Nat :=
  14 + 12 * suffixLimbCounts.getD i 0 + 2 * ((suffixLimbCounts.getD i 0 + 1) / 2) +
    18 * (suffixGroups.getD i []).length + (suffixGroups.getD i []).count 612 + (if plainEnd i then 6 else 0)

private def SuffixPlainInv (i : Nat) (t : MachineState) : Prop :=
  t.getReg .x14 = BitVec.ofNat 64 (0x1000 + suffixOpPos i) ∧
  t.getReg .x15 = BitVec.ofNat 64 (RODATA_LO - 16 * (i + 1)) ∧
  t.getReg .x13 = suffixPC (if i < 2 then 37 else 62)

shrincs_block suffixTailB := symRun {} suffixTailCode (suffixPC 60) 2

theorem suffix_group (s : MachineState) (i : Fin 43) (hu : suffixInLoop i.val = false) (N : Nat)
    (hpc : s.pc = suffixPC 68) (hro : RodataAt s) (ht : TableAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hinv : SuffixPlainInv i.val s)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i.val)))
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixPlainSteps i.val) (suffixPlainCycles i.val) t ∧
      t.pc = suffixPC (if plainEnd i.val then suffixGroupPos (i.val + 1) else 68) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x15, .x28, .x30, .x31] s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧ TableAt t ∧
      t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart (i.val + 1))) ∧
      (plainEnd i.val = false → SuffixPlainInv (i.val + 1) t) ∧
      (i.val = 1 → t.getReg .x14 = BitVec.ofNat 64 (0x1000 + suffixOpPos 2) ∧
        t.getReg .x15 = BitVec.ofNat 64 (suffixDivAddr 2)) := by
  intro rs j
  obtain ⟨hne, hprod, hpos, h32, hlen, hrs, hnext⟩ := suffixGroupShape i
  obtain ⟨f1, f2, f3, f4, f5, fn1, fn38⟩ := plain_facts i hu
  change ∀ m < rs.length, opTable.getD (suffixOpPos i.val + 1 + m) 0 = suffixRadixOp (rs.getD m 0) at f2
  change suffixOpPos i.val + 1 + rs.length + (if plainEnd i.val then 1 else 0) ≤ 64 at f3
  change plainEnd i.val = true → opTable.getD (suffixOpPos i.val + 1 + rs.length) 0 = 0 ∧
      (i.val = 42 ∨ suffixOpPos (i.val + 1) = suffixOpPos i.val + 2 + rs.length) at f4
  change plainEnd i.val = false → suffixOpPos (i.val + 1) = suffixOpPos i.val + 1 + rs.length at f5
  obtain ⟨h14, h15, h13⟩ := hinv
  have hr : ∀ r ∈ rs, r ∈ digitRadices := by
    intro r hr
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hrs r hr)
  change j + rs.length ≤ 179 at hlen
  have hi43 := i.isLt
  have hlo : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨u, hsu, hpu, h14u, h15u, h11u, hru, hmu, hlu⟩ := interp_start s (suffixOpPos i.val)
    (suffixLimbCounts.getD i.val 0) N (suffixDivisors.getD i.val 0) (RODATA_LO - 16 * (i.val + 1))
    (by omega) f1 fn1 fn38 hpc ht h14 h15 (by rw [hlo]; omega) (by rw [hlo]; omega)
    (hro.suffixDivisor i.val i.isLt) (hprod ▸ hpos) (hprod ▸ h32) hbase hN hlimbs
  rw [← hprod] at h11u hlu
  have htu : TableAt u := tableAt_keep ht hmu (by decide)
  obtain ⟨v, hsv, hpv, htv, h14v, h30v, hrv, hmv, hdv⟩ := interp_digits rs u (suffixOpPos i.val + 1) j
    (N % rs.prod) hlen (by split_ifs at f3 <;> omega) hr ((Nat.mod_lt _ hpos).trans (h32.trans (by decide)))
    f2 hpu htu h14u h11u ((hru .x30 (by decide)).trans h30)
  have hruv : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x15, .x28, .x30, .x31] s v :=
    hru.trans hrv (by decide) (by decide)
  have hmsv : MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s v := by
    intro a ha
    rw [hmv a (fun x hx => ha x (List.mem_cons_of_mem _ hx)), hmu a (fun x hx => ha x (by
      simp only [List.mem_singleton] at hx
      subst x
      exact List.mem_cons_self))]
  have hlv : ∀ k < 38, suffixLimb v k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k) := by
    intro k hk
    have e : (BitVec.ofNat 64 (0x5000 + 8 * (k / 2))).toNat = 0x5000 + 8 * (k / 2) :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [suffixLimb, hmv _ (by
      simp only [List.mem_singleton, forall_eq, e]
      right
      unfold suffixDigitAddr
      omega)]
    exact hlu k hk
  have hdv' : SuffixDigitsAt v j (decode rs N) := by simpa only [decode_mod_product] using hdv
  have h30v' : v.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart (i.val + 1))) := by
    rw [h30v, hnext]
  have hcnt : suffixPlainSteps i.val = 14 + 6 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + 12 * rs.length + rs.count 612 +
      (if plainEnd i.val then 6 else 0) := rfl
  have hcyc : suffixPlainCycles i.val = 14 + 12 * suffixLimbCounts.getD i.val 0 +
      2 * ((suffixLimbCounts.getD i.val 0 + 1) / 2) + 18 * rs.length + rs.count 612 +
      (if plainEnd i.val then 6 else 0) := rfl
  by_cases he : plainEnd i.val = true
  · obtain ⟨g1, g2⟩ := f4 he
    have hi : i.val = 1 ∨ i.val = 42 := by simpa [plainEnd] using he
    have hret : suffixPC (if i.val < 2 then 37 else 62) = suffixPC (suffixGroupPos (i.val + 1)) := by
      rcases hi with h | h <;> rw [h] <;> decide
    obtain ⟨t, hst, hpt, h14t, hrt, hmt⟩ := interp_end v (suffixOpPos i.val + 1 + rs.length)
      (by rw [if_pos he] at f3; omega) g1 hpv htv h14v (suffixPC (suffixGroupPos (i.val + 1)))
      ((hrv .x13 (by decide)).trans ((hru .x13 (by decide)).trans (h13.trans hret)))
      (suffixPC_even ⟨suffixGroupPos (i.val + 1), by unfold suffixGroupPos; split_ifs <;> omega⟩)
    refine ⟨t, ((hsu.trans hsv).trans hst).of_eq (by rw [hcnt, if_pos he]; omega) (by rw [hcyc, if_pos he]; omega),
      by rw [hpt, if_pos he], hruv.trans hrt (by decide) (by decide), fun a ha => (hmt a).trans (hmsv a ha),
      fun k hk => by simpa only [suffixLimb, hmt] using hlv k hk, fun k hk => by rw [hmt]; exact hdv' k hk,
      tableAt_same htv hmt, (hrt .x30 (by decide)).trans h30v', fun h => absurd he (by simp [h]), ?_⟩
    intro h1
    have g2' : suffixOpPos 2 = suffixOpPos 1 + 2 + rs.length := by
      rcases g2 with h | h
      · omega
      · rw [show i.val + 1 = 2 by omega, h1] at h; exact h
    refine ⟨h14t.trans ?_, (hrt .x15 (by decide)).trans ((hrv .x15 (by decide)).trans ?_)⟩
    · rw [g2', ← h1]; congr 2; omega
    · rw [h15u, h1]; rfl
  · have hf : plainEnd i.val = false := by simpa using he
    refine ⟨v, (hsu.trans hsv).of_eq (by rw [hcnt, if_neg he]; omega) (by rw [hcyc, if_neg he]; omega),
      by rw [hpv, if_neg he], hruv, hmsv, hlv, hdv', htv, h30v', fun _ => ?_, ?_⟩
    · have hne1 : i.val ≠ 1 := fun h => he (by simp [plainEnd, h])
      refine ⟨h14v.trans ?_, (hrv .x15 (by decide)).trans (h15u.trans ?_),
        (hrv .x13 (by decide)).trans ((hru .x13 (by decide)).trans (h13.trans ?_))⟩
      · rw [f5 hf]
      · exact congrArg _ (by rw [hlo]; omega)
      · by_cases h0 : i.val = 0
        · simp [h0]
        · have hge : 34 ≤ i.val := by
            by_contra hlt
            have : suffixInLoop i.val = true := by simp [suffixInLoop]; omega
            rw [hu] at this; exact absurd this (by decide)
          simp [show ¬ i.val < 2 by omega, show ¬ i.val + 1 < 2 by omega]
    · intro h1
      exact absurd (show plainEnd i.val = true by simp [plainEnd, h1]) he

def suffixLoopMask : Nat := 0x4020201

def suffixLoopAdv (i : Nat) : Nat := if suffixLoopMask / 2 ^ (i - 2) % 2 = 1 then 0 else 1

private theorem suffixLoopShape (i : Fin 43) (h : suffixInLoop i.val = true) :
    suffixGroups.getD i.val [] = [135, 135, 135, 135] ∧ suffixDivisors.getD i.val 0 = 332150625 ∧
      suffixDigitStart i.val = 4 * i.val + 3 ∧ suffixDigitStart (i.val + 1) = 4 * i.val + 7 ∧
      suffixLimbCounts.getD (i.val + 1) 0 + suffixLoopAdv i.val = suffixLimbCounts.getD i.val 0 ∧
      (1 ≤ suffixLimbCounts.getD (i.val + 1) 0 ∧ suffixLimbCounts.getD i.val 0 ≤ 38) ∧
      suffixGroupPos i.val = (if i.val = 2 then 37 else 43) ∧
      suffixGroupPos (i.val + 1) = (if i.val = 33 then 60 else 43) := by
  revert h
  fin_cases i <;> decide +kernel

private def suffixLoopCut (k n : Nat) : List (BitVec 32) := (suffixLoopCode.drop k).take n

private theorem codeAt_suffixLoopCut (k n : Nat) (h : k + n ≤ 23) :
    CodeAt verifyImage (suffixPC (37 + k)) (suffixLoopCut k n) := by
  have hc := CodeAt.sub codeAt_suffixLoop k n h
  rwa [show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 36) = suffixPC 37 from rfl, suffixPC_add] at hc

shrincs_block suffixLoopSetup := symRun {} (suffixLoopCut 0 6) (suffixPC 37) 6
shrincs_block suffixLoopCall := symRun {} (suffixLoopCut 6 1) (suffixPC 43) 1
shrincs_block suffixLoopDigits := symRun {} (suffixLoopCut 7 14) (suffixPC 44) 14
shrincs_block suffixLoopStep := symRun {} (suffixLoopCut 21 1) (suffixPC 58) 1
shrincs_block suffixLoopBack := symRun {} (suffixLoopCut 22 1) (suffixPC 59) 1

private theorem suffix_loop_setup (s : MachineState) (hpc : s.pc = suffixPC 37) (hro : RodataAt s)
    (hdigits : s.getReg .x9 = 0x4000#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (suffixDivAddr 2)) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = suffixPC 43 ∧
      t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 suffixLoopMask ∧
      t.getReg .x31 = BitVec.ofNat 64 35 ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) ∧
      RegsPreserved [.x5, .x12, .x13, .x29, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hda : suffixDivAddr 2 = RODATA_LO - 16 * (2 + 1) := by decide
  have k0 : s.getReg .x15 + 0#64 = BitVec.ofNat 64 (RODATA_LO - 16 * (2 + 1)) := by
    rw [BitVec.add_zero, h15, hda]
  have hobl : suffixLoopSetup.res.obligs s := by
    simp only [Result.obligs, suffixLoopSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k0]
    exact accessValid_of_align8 (by unfold RODATA_LO; omega) (by unfold RODATA_LO MEMORY_BYTES; omega)
  let t := suffixLoopSetup.res.toState s
  have ht : Steps verifyImage s 6 6 t :=
    symRun_sound suffixLoopSetup (codeAt_suffixLoopCut 0 6 (by decide)) s hpc hobl
  have h5 : t.getReg .x5 = s.getMem (s.getReg .x15) := rfl
  have h13 : t.getReg .x13 = s.getReg .x9 + 1112#64 := rfl
  refine ⟨t, ht, rfl, ?_, rfl, rfl, rfl, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · rw [h5, h15, hda]; exact hro.suffixDivisor 2 (by decide)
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
    (hpc : s.pc = suffixPC 44) (hv : s.getReg .x11 = BitVec.ofNat 64 r)
    (h29 : s.getReg .x29 = 135#64) (h30 : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr j))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 m) :
    ∃ t, Steps verifyImage s 14 32 t ∧
      t.pc = (if m % 2 = 1 then suffixPC 59 else suffixPC 58) ∧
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
    symRun_sound suffixLoopDigits (codeAt_suffixLoopCut 7 14 (by decide)) s hpc hobl
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (suffixDigitAddr (j + 3)) then BitVec.ofNat 64 (r / 135 / 135 / 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 2)) then BitVec.ofNat 64 (r / 135 / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr (j + 1)) then BitVec.ofNat 64 (r / 135 % 135)
      else if a = BitVec.ofNat 64 (suffixDigitAddr j) then BitVec.ofNat 64 (r % 135)
      else s.getMem a := by
    intro a
    simp only [t, Result.toState_getMem, suffixLoopDigits.res, memEval, Addr.eval, E.eval, BinOp.eval,
      k0, k1, k2, k3, d1, d2, d3, m0, m1, m2]
  have hpcv : t.pc = if m % 2 = 1 then suffixPC 59 else suffixPC 58 := by
    change (if (s.getReg .x12 &&& 1#64 != 0#64) = true then suffixPC 59 else suffixPC 58) = _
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
    (hpc : s.pc = suffixPC 43) (hbase : s.getReg .x19 = 0x5000#64)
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
      t.pc = suffixPC (if i.val = 33 then 60 else 43) ∧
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
  let u := suffixLoopCall.res.toState s
  have hu : Steps verifyImage s 1 1 u :=
    symRun_sound suffixLoopCall (codeAt_suffixLoopCut 6 1 (by decide)) s hpc trivial
  have hru : RegsPreserved [.x28] s u := SymState.regsPreserved rfl s _
  have hpu : u.pc = suffixPC 145 := rfl
  obtain ⟨w, hst, hpw, hrem, hregs, hmw, hl⟩ := suffix_scan u n N 332150625 hn0 hn hpu
    ((hru .x19 (by decide)).trans hbase) (by decide) (by decide)
    ((hru .x5 (by decide)).trans h5) ((hru .x31 (by decide)).trans h31) hN (fun k hk => hlimbs k hk)
  have hlk : w.getReg .x28 = suffixPC 44 := (hregs .x28 (by decide)).trans rfl
  have hret := scan_return_to w (suffixPC 44) hpw hlk (by decide)
  have hsw : RegsPreserved [.x6, .x7, .x11, .x28] s w := hru.trans hregs (by decide) (by decide)
  have hjlen : j + 4 ≤ 179 := by omega
  obtain ⟨y, hsy, hpy, hy30, hy12, hry, hmy, hdy⟩ :=
    suffix_loop_digits (w.setPC (suffixPC 44)) j (N % 332150625) m hjlen (Nat.mod_lt _ (by decide)) hm rfl
      hrem ((hsw .x29 (by decide)).trans h29) ((hsw .x30 (by decide)).trans h30)
      ((hsw .x12 (by decide)).trans h12)
  have hsy' : RegsPreserved [.x6, .x7, .x11, .x12, .x28, .x30] s y :=
    RegsPreserved.trans (t := w.setPC (suffixPC 44)) hsw hry (by decide) (by decide)
  have hy31 : y.getReg .x31 = BitVec.ofNat 64 (n - 1) := (hsy' .x31 (by decide)).trans h31
  obtain ⟨z, hsz, hpz, hrz, hmz, hz31⟩ : ∃ z,
      Steps verifyImage y (suffixLoopAdv i.val) (suffixLoopAdv i.val) z ∧
      z.pc = suffixPC 59 ∧ RegsPreserved [.x31] y z ∧ (∀ a, z.getMem a = y.getMem a) ∧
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
        symRun_sound suffixLoopStep (codeAt_suffixLoopCut 21 1 (by decide)) y hpy trivial
      refine ⟨z, hz, rfl, SymState.regsPreserved rfl y _, fun _ => rfl, ?_⟩
      change y.getReg .x31 + 18446744073709551615#64 = _
      rw [hy31, show n - 1 = (suffixLimbCounts.getD (i.val + 1) 0 - 1) + 1 by omega]
      exact bv_ofNat_pred _
  let t := suffixLoopBack.res.toState z
  have ht : Steps verifyImage z 1 1 t :=
    symRun_sound suffixLoopBack (codeAt_suffixLoopCut 22 1 (by decide)) z hpz trivial
  have hrt : RegsPreserved [] z t := SymState.regsPreserved rfl z _
  have hz30 : z.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (j + 4)) := (hrz .x30 (by decide)).trans hy30
  have hz13 : z.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) :=
    (hrz .x13 (by decide)).trans ((hsy' .x13 (by decide)).trans h13)
  have hpt : t.pc = suffixPC (if i.val = 33 then 60 else 43) := by
    change (if (z.getReg .x30 != z.getReg .x13) = true then suffixPC 43 else suffixPC 60) = _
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

def suffixGroupSteps (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 6 else 0) + suffixLoopSteps i
  else (if i = 34 then 2 else 0) + suffixPlainSteps i

def suffixGroupCycles (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 6 else 0) + suffixLoopCycles i
  else (if i = 34 then 2 else 0) + suffixPlainCycles i

def suffixClob : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

private def SuffixLoopInv (i : Nat) (t : MachineState) : Prop :=
  (TableAt t ∧ t.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart i)) ∧
    (i ≠ 43 → t.getReg .x14 = BitVec.ofNat 64 (0x1000 + suffixOpPos i) ∧
      t.getReg .x15 = BitVec.ofNat 64 (suffixDivAddr i)) ∧
    (suffixInLoop i = false → i ≠ 34 → i ≠ 43 → t.getReg .x13 = suffixPC (if i < 2 then 37 else 62))) ∧
  (suffixInLoop i = true → i ≠ 2 →
    t.getReg .x5 = BitVec.ofNat 64 332150625 ∧ t.getReg .x29 = 135#64 ∧
    t.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i - 2)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i 0 - 1) ∧
    t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139))

private theorem pos_loop : ∀ i : Fin 43, suffixInLoop i.val = true →
    suffixOpPos (i.val + 1) = suffixOpPos i.val ∧ suffixDivAddr (i.val + 1) = suffixDivAddr i.val := by
  decide +kernel

private theorem pos_plain1 : ∀ i : Fin 43, suffixInLoop i.val = false → i.val ≠ 34 →
    suffixDivAddr i.val = RODATA_LO - 16 * (i.val + 1) ∧ suffixGroupPos i.val = 68 := by
  decide +kernel

private theorem pos_plain2 : ∀ i : Fin 43, suffixInLoop i.val = false → plainEnd i.val = false →
    suffixGroupPos (i.val + 1) = 68 ∧ i.val + 1 ≠ 34 ∧ i.val + 1 ≠ 43 ∧
      suffixInLoop (i.val + 1) = false ∧ suffixDivAddr (i.val + 1) = RODATA_LO - 16 * (i.val + 2) := by
  decide +kernel

private theorem pos_34 : suffixGroupPos 34 = 60 ∧ suffixDivAddr 34 = RODATA_LO - 48 ∧ suffixGroupPos 35 = 68 ∧
    suffixDivAddr 35 = RODATA_LO - 16 * 36 ∧ suffixInLoop 2 = true := by
  decide +kernel

private theorem suffix_group_any (s : MachineState) (i : Fin 43) (N : Nat)
    (hpc : s.pc = suffixPC (suffixGroupPos i.val)) (hro : RodataAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hinv : SuffixLoopInv i.val s)
    (hN : N < 2 ^ (32 * suffixLimbCounts.getD i.val 0))
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    let rs := suffixGroups.getD i.val []
    let j := suffixDigitStart i.val
    ∃ t, Steps verifyImage s (suffixGroupSteps i.val) (suffixGroupCycles i.val) t ∧
      t.pc = suffixPC (suffixGroupPos (i.val + 1)) ∧ RegsPreserved (.x14 :: .x15 :: suffixClob) s t ∧
      MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t ∧
      (∀ k < 38, suffixLimb t k = BitVec.ofNat 32 (suffixLimbDigit (N / rs.prod) k)) ∧
      SuffixDigitsAt t j (decode rs N) ∧ SuffixLoopInv (i.val + 1) t := by
  intro rs j
  obtain ⟨⟨ht, h30s, h1415, h13s⟩, hinv⟩ := hinv
  have pl := pos_loop i
  have pp : suffixInLoop i.val = false → i.val ≠ 34 →
      (suffixDivAddr i.val = RODATA_LO - 16 * (i.val + 1) ∧ suffixGroupPos i.val = 68) ∧
      (plainEnd i.val = false → suffixGroupPos (i.val + 1) = 68 ∧ i.val + 1 ≠ 34 ∧ i.val + 1 ≠ 43 ∧
        suffixInLoop (i.val + 1) = false ∧ suffixDivAddr (i.val + 1) = RODATA_LO - 16 * (i.val + 2)) :=
    fun hu h34 => ⟨pos_plain1 i hu h34, pos_plain2 i hu⟩
  obtain ⟨q34a, q34b, q34c, q34d, p1⟩ := pos_34
  have hi43 := i.isLt
  have hfr : ∀ r ∈ [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))], 0x1000 ≤ r.1 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [suffixDigitAddr] <;> omega
  by_cases hin : suffixInLoop i.val = true
  · obtain ⟨_, _, _, _, _, _, hpos, hpos'⟩ := suffixLoopShape i hin
    obtain ⟨h14s, h15s⟩ := h1415 (by omega)
    obtain ⟨po, pd⟩ := pl hin
    have hsteps : suffixGroupSteps i.val = (if i.val = 2 then 6 else 0) + suffixLoopSteps i.val := by
      simp only [suffixGroupSteps, hin, if_true]
    have hcycles : suffixGroupCycles i.val = (if i.val = 2 then 6 else 0) + suffixLoopCycles i.val := by
      simp only [suffixGroupCycles, hin, if_true]
    obtain ⟨u, hsu, hpu, hru, hmu, h5, h29, h12, h31, h13⟩ :
        ∃ u, Steps verifyImage s (if i.val = 2 then 6 else 0) (if i.val = 2 then 6 else 0) u ∧
          u.pc = suffixPC 43 ∧ RegsPreserved [.x5, .x12, .x13, .x29, .x31] s u ∧
          (∀ a, u.getMem a = s.getMem a) ∧
          u.getReg .x5 = BitVec.ofNat 64 332150625 ∧ u.getReg .x29 = 135#64 ∧
          u.getReg .x12 = BitVec.ofNat 64 (suffixLoopMask / 2 ^ (i.val - 2)) ∧
          u.getReg .x31 = BitVec.ofNat 64 (suffixLimbCounts.getD i.val 0 - 1) ∧
          u.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr 139) := by
      by_cases h2 : i.val = 2
      · rw [hpos, if_pos h2] at hpc
        obtain ⟨u, hsu, hpu, a5, a29, a12, a31, a13, hru, hmu⟩ :=
          suffix_loop_setup s hpc hro hdigits (by rw [← h2]; exact h15s)
        have e2 : suffixLimbCounts.getD 2 0 = 36 := by decide +kernel
        rw [if_pos h2, h2, e2]
        exact ⟨u, hsu, hpu, hru, hmu, a5, a29, a12, a31, a13⟩
      · rw [hpos, if_neg h2] at hpc
        obtain ⟨a5, a29, a12, a31, a13⟩ := hinv hin h2
        rw [if_neg h2]
        exact ⟨s, Steps.refl s, hpc, fun _ _ => rfl, fun _ => rfl, a5, a29, a12, a31, a13⟩
    obtain ⟨t, hst, hpt, hrt, hmt, hlt, hdt, b12, b31, b30⟩ := suffix_loop_group u i hin N hpu
      ((hru .x19 (by decide)).trans hbase) h5 h29 h12 h31 ((hru .x30 (by decide)).trans h30s) h13 hN
      (fun k hk => by simpa only [suffixLimb, hmu] using hlimbs k hk)
    have hmst : MemEqOutside [(0x5000, 0x5098), (suffixDigitAddr j, suffixDigitAddr (j + rs.length))] s t := by
      intro a ha
      rw [hmt a ha, hmu]
    refine ⟨t, (hsu.trans hst).of_eq hsteps.symm hcycles.symm, ?_, hru.trans hrt (by decide) (by decide),
      hmst, hlt, hdt, ?_⟩
    · rw [hpt, hpos']
    · refine ⟨⟨tableAt_keep ht hmst hfr, b30, fun _ => ⟨?_, ?_⟩, ?_⟩, fun _ _ => ⟨(hrt .x5 (by decide)).trans h5,
        (hrt .x29 (by decide)).trans h29, b12, b31, (hrt .x13 (by decide)).trans h13⟩⟩
      · rw [po]; exact (hrt .x14 (by decide)).trans ((hru .x14 (by decide)).trans h14s)
      · rw [pd]; exact (hrt .x15 (by decide)).trans ((hru .x15 (by decide)).trans h15s)
      · intro hlp h34 _
        exfalso
        have hi2 : 2 ≤ i.val ∧ i.val < 34 := by simpa [suffixInLoop] using hin
        have : i.val + 1 < 34 := by omega
        simp [suffixInLoop] at hlp
        omega
  · have hu : suffixInLoop i.val = false := by simpa using hin
    obtain ⟨u, hsu, hpu, h14u, h15u, h13u, hru, hmu, hsteps, hcycles⟩ : ∃ u,
        Steps verifyImage s (if i.val = 34 then 2 else 0) (if i.val = 34 then 2 else 0) u ∧
        u.pc = suffixPC 68 ∧ u.getReg .x14 = BitVec.ofNat 64 (0x1000 + suffixOpPos i.val) ∧
        u.getReg .x15 = BitVec.ofNat 64 (RODATA_LO - 16 * (i.val + 1)) ∧
        u.getReg .x13 = suffixPC (if i.val < 2 then 37 else 62) ∧
        RegsPreserved [.x13, .x15] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
        suffixGroupSteps i.val = (if i.val = 34 then 2 else 0) + suffixPlainSteps i.val ∧
        suffixGroupCycles i.val = (if i.val = 34 then 2 else 0) + suffixPlainCycles i.val := by
      have hs1 : suffixGroupSteps i.val = (if i.val = 34 then 2 else 0) + suffixPlainSteps i.val := by
        simp only [suffixGroupSteps, hu, Bool.false_eq_true, if_false]
      have hc1 : suffixGroupCycles i.val = (if i.val = 34 then 2 else 0) + suffixPlainCycles i.val := by
        simp only [suffixGroupCycles, hu, Bool.false_eq_true, if_false]
      obtain ⟨h14s, h15s⟩ := h1415 (by omega)
      by_cases h34 : i.val = 34
      · rw [h34, q34a] at hpc
        let u := suffixTailB.res.toState s
        have hsu : Steps verifyImage s 2 2 u := symRun_sound suffixTailB codeAt_suffixTail s hpc trivial
        refine ⟨u, by rw [if_pos h34]; exact hsu, rfl, h14s, ?_, ?_, SymState.regsPreserved rfl s _,
          fun _ => rfl, hs1, hc1⟩
        · change s.getReg .x15 + 0xfffffffffffffe00#64 = _
          rw [h15s, h34, q34b]
          rfl
        · rw [h34]; rfl
      · obtain ⟨⟨q1, q2⟩, _⟩ := pp hu h34
        rw [q2] at hpc
        rw [q1] at h15s
        exact ⟨s, (Steps.refl s).of_eq (by rw [if_neg h34]) (by rw [if_neg h34]), hpc, h14s, h15s,
          h13s hu h34 (by omega), fun _ _ => rfl, fun _ => rfl, hs1, hc1⟩
    obtain ⟨t, hst, hpt, hrt, hmt, hlt, hdt, htt, h30t, hplain, h1t⟩ := suffix_group u i hu N hpu
      (fun k hk => (hmu _).trans (hro k hk)) (tableAt_same ht hmu)
      ((hru .x19 (by decide)).trans hbase) ⟨h14u, h15u, h13u⟩
      ((hru .x30 (by decide)).trans h30s) hN (fun k hk => by simpa only [suffixLimb, hmu] using hlimbs k hk)
    refine ⟨t, (hsu.trans hst).of_eq hsteps.symm hcycles.symm, ?_, ?_, fun a ha => (hmt a ha).trans (hmu a),
      hlt, hdt, ?_⟩
    · rw [hpt]
      by_cases he : plainEnd i.val = true
      · rw [if_pos he]
      · rw [if_neg he]
        by_cases h34 : i.val = 34
        · rw [show i.val + 1 = 35 by omega, q34c]
        · rw [((pp hu h34).2 (by simpa using he)).1]
    · exact hru.trans (c := .x14 :: .x15 :: suffixClob) hrt (by decide) (by decide)
    · refine ⟨⟨htt, h30t, ?_, ?_⟩, ?_⟩
      · intro h43
        by_cases he : plainEnd i.val = true
        · have hi1 : i.val = 1 := by
            have : i.val = 1 ∨ i.val = 42 := by simpa [plainEnd] using he
            omega
          rw [hi1]
          exact h1t hi1
        · obtain ⟨a14, a15, _⟩ := hplain (by simpa using he)
          refine ⟨a14, a15.trans ?_⟩
          by_cases h34 : i.val = 34
          · rw [show i.val + 1 = 35 by omega, q34d]
          · rw [((pp hu h34).2 (by simpa using he)).2.2.2.2]
      · intro hu' h34' h43'
        by_cases he : plainEnd i.val = true
        · have hi1 : i.val = 1 := by
            have : i.val = 1 ∨ i.val = 42 := by simpa [plainEnd] using he
            omega
          rw [hi1] at hu'
          rw [hu'] at p1; exact absurd p1 (by decide)
        · exact (hplain (by simpa using he)).2.2
      · intro hin' h2'
        have hi2 : 2 ≤ i.val + 1 ∧ i.val + 1 < 34 := by simpa [suffixInLoop] using hin'
        have : i.val = 1 := by
          by_contra hne
          have : suffixInLoop i.val = true := by simp [suffixInLoop]; omega
          exact hin this
        omega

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
    (hpc : s.pc = suffixPC 68) (hro : RodataAt s) (ht : TableAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (h14 : s.getReg .x14 = 0x1000#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (RODATA_LO - 16))
    (h13 : s.getReg .x13 = suffixPC 37) (h30 : s.getReg .x30 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∀ i ≤ 43, ∃ t,
      Steps verifyImage s (suffixRoundsSteps i) (suffixRoundsCycles i) t ∧
      t.pc = suffixPC (suffixGroupPos i) ∧ RegsPreserved (.x14 :: .x15 :: suffixClob) s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      N / (suffixPrefix i).prod ≤ suffixLimits.getD i 0 ∧
      (∀ j < 38, suffixLimb t j = BitVec.ofNat 32 (suffixLimbDigit (N / (suffixPrefix i).prod) j)) ∧
      SuffixDigitsAt t 0 (decode (suffixPrefix i) N) ∧ SuffixLoopInv i t := by
  intro i
  induction i with
  | zero =>
    intro _
    have hlim : suffixLimits.getD 0 0 = 2 ^ SMALL_BITS - 1 := rfl
    have hpos : suffixGroupPos 0 = 68 := by decide +kernel
    have h30' : s.getReg .x30 = BitVec.ofNat 64 (suffixDigitAddr (suffixDigitStart 0)) := h30
    refine ⟨s, Steps.refl s, by rw [hpos]; exact hpc, fun _ _ => rfl, MemEqOutside.refl _ s, ?_, ?_, ?_,
      ⟨ht, h30', fun _ => ⟨h14, h15⟩, fun _ _ _ => h13⟩, fun h => absurd h (by decide)⟩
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

shrincs_block suffixHeadB := symRun {} suffixHeadCode (suffixPC 32) 5

theorem suffix_groups_run (s : MachineState) (N : Nat)
    (hpc : s.pc = suffixPC 32) (hro : RodataAt s) (ht : TableAt s)
    (hbase : s.getReg .x19 = 0x5000#64) (hdigits : s.getReg .x9 = 0x4000#64)
    (hN : N < 2 ^ SMALL_BITS)
    (hlimbs : ∀ j < 38, suffixLimb s j = BitVec.ofNat 32 (suffixLimbDigit N j)) :
    ∃ t, Steps verifyImage s 7486 13432 t ∧ t.pc = suffixPC 62 ∧
      RegsPreserved (.x14 :: .x15 :: suffixClob) s t ∧
      MemEqOutside [(0x5000, 0x5098), (0x4000, 0x4598)] s t ∧
      suffixLimb t 0 = BitVec.ofNat 32 (N / smallRad.prod) ∧
      SuffixDigitsAt t 0 (decode smallRad N) := by
  let u := suffixHeadB.res.toState s
  have hsu : Steps verifyImage s 5 5 u := symRun_sound suffixHeadB codeAt_suffixHead s hpc trivial
  have hru : RegsPreserved [.x13, .x14, .x15, .x30] s u := SymState.regsPreserved rfl s _
  have hmu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u30 : u.getReg .x30 = s.getReg .x9 := rfl
  have hrou : RodataAt u := fun k hk => (hmu _).trans (hro k hk)
  obtain ⟨t, hst, hp, hreg, hm, hq, hl, hd, _⟩ := suffix_groups_aux u N rfl hrou (tableAt_same ht hmu)
    ((hru .x19 (by decide)).trans hbase) ((hru .x9 (by decide)).trans hdigits) rfl rfl rfl (u30.trans hdigits) hN
    (fun j hj => by simpa only [suffixLimb, hmu] using hlimbs j hj) 43 le_rfl
  have hpref : suffixPrefix 43 = smallRad := by
    unfold suffixPrefix
    rw [List.take_of_length_le (by rw [suffixGroups_length]), suffixGroups_flatten]
  have hn : suffixRoundsSteps 43 = 7481 := by decide +kernel
  have hcyc : suffixRoundsCycles 43 = 13427 := by decide +kernel
  have hlast : suffixLimits.getD 43 0 = 1 := by decide +kernel
  rw [hpref, hlast] at hq
  rw [hpref] at hl hd
  rw [hn, hcyc] at hst
  rw [show suffixGroupPos 43 = 62 by decide +kernel] at hp
  refine ⟨t, hsu.trans hst, hp, ?_, ?_, ?_, hd⟩
  · exact hru.trans hreg (by decide) (by decide)
  · intro a ha
    exact (hm a ha).trans (hmu a)
  rw [hl 0 (by decide), suffixLimbDigit, show 2 ^ (32 * 0) = 1 from rfl, Nat.div_one,
    Nat.mod_eq_of_lt (show N / smallRad.prod < 2 ^ 32 by omega)]

private def suffixCheckCode : List (BitVec 32) := [0x0009e283#32, 0x06028663#32]
private def suffixRejectCode : List (BitVec 32) := [0xde1fe06f#32]

private theorem codeAt_suffixCheck : CodeAt verifyImage (suffixPC 62) suffixCheckCode := by
  have hc := CodeAt.sub codeAt_suffixCheckWords 0 2 (by decide)
  simpa only [suffixPC, suffixCheckWords, suffixCheckCode, List.drop_zero, List.take_succ_cons, List.take_zero,
    show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 61) + BitVec.ofNat 64 (4 * 0) = (VF_PC_unpack_sig - 4#64) + BitVec.ofNat 64 (4 * 62) from by decide] using hc
private theorem codeAt_suffixReject : CodeAt verifyImage (suffixPC 64) suffixRejectCode := by
  have hc := CodeAt.sub codeAt_suffixCheckWords 2 1 (by decide)
  simpa only [suffixPC, suffixCheckWords, suffixRejectCode, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    show VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 61) + BitVec.ofNat 64 (4 * 2) = (VF_PC_unpack_sig - 4#64) + BitVec.ofNat 64 (4 * 64) from by decide] using hc
shrincs_block suffixCheckBlock := symRun {} suffixCheckCode (suffixPC 62) 2
shrincs_block suffixRejectBlock := symRun {} suffixRejectCode (suffixPC 64) 1

theorem suffix_check (s : MachineState) (x : Nat) (hx : x < 2 ^ 32)
    (hpc : s.pc = suffixPC 62) (hb : s.getReg .x19 = 0x5000#64)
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
  have hbranch : t.pc = if x = 0 then VF_PC_unpack_canonical else suffixPC 64 := by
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
    (hpc : s.pc = suffixPC 62) (hb : s.getReg .x19 = 0x5000#64)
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

private def failCode : List (BitVec 32) := [0x00100513#32, 0x00100293#32, 0x00000073#32]

shrincs_block verifyFailBlock := symRun {} failCode VF_PC_vf_fail 3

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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (htab : TableAt s) (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P) :
    let N := (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat
    ∃ t, Steps verifyImage s 7679 13625 t ∧ t.pc = suffixPC 62 ∧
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
  have htv : TableAt v := tableAt_keep (tableAt_keep htab hm (by decide)) hm' (by decide)
  obtain ⟨t, hst'', hp'', hreg'', hm'', hq, hd⟩ :=
    suffix_groups_run v N hp' hrov htv hbase hdigs (BitVec.isLt _) hl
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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (htab : TableAt s) (hsalt : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P)
    (hcanonical : (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat < smallRad.prod) :
    ∃ t, Steps verifyImage s 7681 13627 t ∧ t.pc = VF_PC_unpack_canonical ∧
      RegsPreserved allClob s t ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x8 = 0x450#64 ∧ t.getReg .x9 = 0x4000#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x19 = 0x5000#64 ∧ MemEqOutside suffixFrame s t ∧
      W2At t 0x1060#64 (raw.extractLsb' OFF_SALT SALT_BITS).toNat ∧
      SuffixDigitsAt t 0 (decode smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat) := by
  obtain ⟨u, hst, hp, hreg, hra, h8, hdigs, h18, hb, hm, hs, hq, hd⟩ := unpack_suffix_prefix s raw hpc hraw hro htab hsalt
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

private def nonceCopyCode : List (BitVec 32) :=
  [0x00002a37#32, 0x0004b283#32, 0xa25a3023#32, 0x0084b283#32, 0xa25a3423#32,
    0x0104b283#32, 0xa25a3823#32, 0x0184b283#32, 0xa25a3c23#32, 0x0204b283#32, 0xa45a3023#32]

shrincs_block nonceCopyBlock := symRun { noAlias := true } nonceCopyCode VF_PC_unpack_canonical 11

abbrev VF_PC_unpack_chains : Word := suffixPC 101

theorem unpack_nonces (s : MachineState) (digits : List Nat)
    (hpc : s.pc = VF_PC_unpack_canonical) (hbase : s.getReg .x9 = 0x4000#64)
    (hlen : 5 ≤ digits.length) (hdigits : SuffixDigitsAt s 0 digits) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = VF_PC_unpack_chains ∧
      RegsPreserved [.x5, .x20] s t ∧ t.getReg .x20 = 0x2000#64 ∧
      MemEqOutside [(0x1a20, 0x1a48)] s t ∧
      ∀ i < 5, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * i)) = BitVec.ofNat 64 (digits.getD i 0) := by
  have hc : CodeAt verifyImage VF_PC_unpack_canonical nonceCopyCode :=
    CodeAt.sub codeAt_unpackFields 0 11 (by decide +kernel)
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
    (hpc : s.pc = VF_PC_unpack_sig) (hraw : readBuffer s 80 2753 = raw) (hro : RodataAt s)
    (htab : TableAt s) (hp : decodeSig raw = some p) :
    ∃ t ds, Steps verifyImage s 7692 13638 t ∧ t.pc = VF_PC_unpack_chains ∧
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
    unpack_suffix_checked s raw hpc hraw hro htab hs he.1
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
