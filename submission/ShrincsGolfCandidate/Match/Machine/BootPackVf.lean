import ShrincsGolfCandidate.Match.Machine.BootPack
import ShrincsGolfCandidate.Match.Machine.FoldGenVf
import ShrincsGolfCandidate.Match.Machine.RankVf
namespace ShrincsGolfCandidate.S2769.Machine.BootPackVf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open NttBoot Survive WDp BootPack
open DpBoot (read_away split_data keep_data data_words)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def vfFoldGlueCode2 : List (BitVec 32) := [
  0x02010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0x4b4000ef#32,
  0x00450513#32, 0x03500613#32, 0x00600693#32, 0x4a4000ef#32, 0x53c0006f#32]
def vfMainCode2 : List (BitVec 32) := [
  0x01000537#32, 0xc0050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0xcacff0ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0xc9cff0ef#32, 0x02450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0xa91ff0ef#32, 0x5ec000ef#32,
  0x01000137#32, 0xd2410113#32, 0x00ffd4b7#32, 0xf7048493#32, 0x0700006f#32]
def vfExitCode2 : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x919ff06f#32]
def dpChainCode2 : List (BitVec 32) := [
  0x00008993#32, 0xfff60293#32, 0x0012d293#32, 0x00228293#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0xfff28293#32,
  0xfe029ae3#32, 0x00058513#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0x00130313#32, 0xfe667ae3#32, 0x00060693#32,
  0xfff60713#32, 0x00171713#32, 0x00c707b3#32, 0xfff78793#32, 0x0017d793#32, 0x00178793#32, 0x438000ef#32, 0xfff90913#32,
  0xfe0914e3#32, 0x00098067#32]
def buildAllDpCode2 : List (BitVec 32) := [
  0x00008a13#32, 0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0xa1dff0ef#32, 0x18f00793#32, 0xea5ff0ef#32,
  0x00ff6537#32, 0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0xe89ff0ef#32, 0x18f00793#32,
  0xe81ff0ef#32, 0x03600613#32, 0x00700913#32, 0x9e5ff0ef#32, 0x1bc00793#32, 0xe6dff0ef#32, 0x03500613#32, 0xe65ff0ef#32,
  0x00fea5b7#32, 0x4e058593#32, 0x03500613#32, 0x00700913#32, 0x9c1ff0ef#32, 0x1b700793#32, 0xe49ff0ef#32, 0x1c100793#32,
  0xe41ff0ef#32, 0x00ff9537#32, 0xe3050513#32, 0x3c100613#32, 0xe09fe0ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32,
  0x1a800713#32, 0x18c00793#32, 0xe19ff0ef#32, 0x00050a93#32, 0x0ef00613#32, 0xde5fe0ef#32, 0x000a8513#32, 0x03500613#32,
  0x18c00693#32, 0x1dc00713#32, 0x1c100793#32, 0xdf5ff0ef#32, 0x000a0067#32]

def descAndRleBytes2 : List Byte := foldDescBytes ++ (poolRleBytes ++ [0#8, 0#8])
theorem descAndRleBytes2_len : descAndRleBytes2.length = 216 := by
  rw [descAndRleBytes2, List.length_append, List.length_append, poolRleBytes_len]
  decide +kernel

def vfDiskPacked2 : List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++
  descAndRleBytes2 ++ RankVf.vsgCompact

theorem vfDiskPacked2_len : vfDiskPacked2.length = 1021 := by
  simp only [vfDiskPacked2, List.length_append, descAndRleBytes2_len, RankVf.vsgCompact_len]
  decide +kernel

theorem vfDisk_match2 : Lz.bytesMatch vfDiskPacked2 Survive.vfDiskNat 0 = true := by decide +kernel

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl
private theorem W_add (a b : Nat) : W a + W b = W (a + b) := (BitVec.ofNat_add a b).symm
private theorem W_sub {a b : Nat} (h : b ≤ a) : W a - W b = W (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, W, W, W]
  have e : a = (a - b) + b := by omega
  conv_lhs => rw [e]
  simp only [BitVec.toNat_ofNat]
  omega
private theorem W_add_neg {a k : Nat} (hk : k ≤ a) (ha : a < 2 ^ 64) (hk1 : 1 ≤ k) :
    W a + W (2 ^ 64 - k) = W (a - k) :=
  Lz.W_add_neg hk ha hk1
private theorem W_sub1 {a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    W a + 18446744073709551615#64 = W (a - 1) := by
  rw [show (18446744073709551615#64 : Word) = W (2 ^ 64 - 1) from by decide]
  exact W_add_neg ha1 ha (by decide)
private theorem W_sub8 {a : Nat} (ha8 : 8 ≤ a) (ha : a < 2 ^ 64) :
    W a + 18446744073709551608#64 = W (a - 8) := by
  rw [show (18446744073709551608#64 : Word) = W (2 ^ 64 - 8) from by decide]
  exact W_add_neg ha8 ha (by decide)
private theorem W_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : W a = W b ↔ a = b := by
  constructor
  · exact Lz.W_inj ha hb
  · intro h; rw [h]
private theorem W_beq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a == W b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact W_eq_iff ha hb
private theorem W_bne_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a != W b) = decide (a ≠ b) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  exact not_congr (W_eq_iff ha hb)
private theorem W_shl3 {n : Nat} (hn : 8 * n < 2 ^ 64) :
    W n <<< ((3#64 : Word).toNat % 64) = W (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n <<< 3).toNat = (BitVec.ofNat 64 (8 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring
private theorem W_shl1 {n : Nat} (hn : 2 * n < 2 ^ 64) :
    W n <<< ((1#64 : Word).toNat % 64) = W (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n <<< 1).toNat = (BitVec.ofNat 64 (2 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring
private theorem W_shr1 {n : Nat} (hn : n < 2 ^ 64) :
    W n >>> ((1#64 : Word).toNat % 64) = W (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n >>> 1).toNat = (BitVec.ofNat 64 (n / 2)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
private theorem W_slt_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    if_pos (by omega), if_pos (by omega)]
  simp only [Int.ofNat_lt]
private theorem W_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a).ult (W b) = decide (a < b) :=
  WDp.ofNat_ult ha hb
private theorem W_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a).ule (W b) = decide (a ≤ b) := by
  rw [BitVec.ule, W, W, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
private theorem rel_pc (base : Word) (off1 off2 : Nat) :
    W (0x1000 + 4 * off2) + ((base + W (4 * off1)) - 0x1000#64) =
      base + W (4 * (off1 + off2)) := by
  have h1 : W (0x1000 + 4 * off2) = 0x1000#64 + W (4 * off2) := by rw [W_add]
  rw [h1]; simp only [W, BitVec.ofNat_add, Nat.mul_add]; bv_omega
private theorem rel_pc_back (base : Word) (off1 k : Nat) (hk : k ≤ off1) (hk4 : 4 * k ≤ 0x1000) :
    W (0x1000 - 4 * k) + ((base + W (4 * off1)) - 0x1000#64) =
      base + W (4 * (off1 - k)) := by
  have h1 : 4 * (off1 - k) + 4 * k = 4 * off1 := by omega
  have h2 : (0x1000 - 4 * k) + 4 * k = 0x1000 := by omega
  have h3 : W (4 * (off1 - k)) + W (4 * k) = W (4 * off1) := by rw [W_add, h1]
  have h4 : W (0x1000 - 4 * k) + W (4 * k) = 0x1000#64 := by rw [W_add, h2]
  bv_omega
private theorem jal_rel (base : Word) (off1 off2 : Nat) (imm : BitVec 21) (tgt : Word)
    (h : W off1 + W off2 + signExtend21 imm = tgt) :
    (base + W off1) + W off2 + signExtend21 imm = base + tgt := by
  rw [BitVec.add_assoc base, BitVec.add_assoc base, h]
private theorem jal_rel0 (base : Word) (off1 off2 : Nat) (imm : BitVec 21)
    (h : W off1 + W off2 + signExtend21 imm = 0#64) :
    (base + W off1) + W off2 + signExtend21 imm = base := by
  rw [jal_rel base off1 off2 imm 0#64 h, BitVec.add_zero]
private theorem step_jal {im : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch im s = some (.base (.JAL rd off))) :
    Steps im s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  FoldGen.BootNtt.Steps.of_jal_reg hf
private theorem step_jalr0 {im : Image} {s : MachineState} {rs : Reg}
    (hf : fetch im s = some (.base (.JALR .x0 rs 0#12))) :
    Steps im s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) :=
  FoldGen.BootNtt.Steps.of_jalr_reg hf
private theorem mem_trans_single {s u t : MachineState} {a b c : Nat}
    (h1 : MemEqOutside [(a, b)] s u) (h2 : MemEqOutside [(b, c)] u t)
    (hab : a ≤ b) (hbc : b ≤ c) : MemEqOutside [(a, c)] s t :=
  RankBoot.Tail.merge h1 h2 hab hbc
private theorem mem_mono_single {s t : MachineState} {a b a' b' : Nat}
    (h : MemEqOutside [(a, b)] s t) (ha : a' ≤ a) (hb : b ≤ b') :
    MemEqOutside [(a', b')] s t := by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact h q (by simp; omega)
private theorem code_sub_w {im : Image} {pc : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im pc ws) (i n : Nat) (h : i + n ≤ ws.length) :
    CodeAt im (pc + W (4 * i)) ((ws.drop i).take n) :=
  CodeAt.sub hc i n h
private theorem code_slice {im : Image} {pc pc' : Word} {ws sub : List (BitVec 32)}
    (hc : CodeAt im pc ws) (i n : Nat) (h : i + n ≤ ws.length)
    (hpc : pc + W (4 * i) = pc') (heq : (ws.drop i).take n = sub) :
    CodeAt im pc' sub :=
  hpc ▸ heq ▸ CodeAt.sub hc i n h
private theorem jal_getReg_ne {s : MachineState} {rd r : Reg} {a b : Word} (h : r ≠ rd) :
    ((s.setReg rd a).setPC b).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h.symm]
private theorem jal_getReg_eq {s : MachineState} {rd : Reg} {a b : Word} (h : rd ≠ .x0) :
    ((s.setReg rd a).setPC b).getReg rd = a := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]
private theorem jal_getMem {s : MachineState} {rd : Reg} {a b q : Word} :
    ((s.setReg rd a).setPC b).getMem q = s.getMem q := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
private theorem jal_pc_eq {s : MachineState} {rd : Reg} {a off tgt : Word}
    (pc0 : Word) (hp : s.pc = pc0) (h : pc0 + off = tgt) :
    ((s.setReg rd a).setPC (s.pc + off)).pc = tgt := by
  change s.pc + off = tgt; rw [hp, h]
private theorem jal_ret_eq {s t : MachineState} {rd : Reg} {off tgt : Word}
    (hret : t.pc = ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + off)).getReg rd &&& ~~~1#64)
    (hrd : rd ≠ .x0) (pc0 : Word) (hp : s.pc = pc0) (h : (pc0 + 4#64) &&& ~~~1#64 = tgt) :
    t.pc = tgt := by
  rw [hret, jal_getReg_eq hrd, hp, h]
private theorem RegsPreserved.mono {xs ys : List Reg} {s t : MachineState}
    (h : RegsPreserved xs s t) (hsub : xs.all (fun r => decide (r ∈ ys)) = true) :
    RegsPreserved ys s t := fun r hr =>
  h r (fun hx => hr (of_decide_eq_true (List.all_eq_true.mp hsub r hx)))
private theorem bv_and_not1_of_mod4 {a : Word} (h4 : a.toNat % 4 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hn : (~~~(1#64 : Word)).toNat = 2 ^ 64 - 2 := by decide
  rw [hn]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    have h0 : a.toNat.testBit 0 = false := by rw [Nat.testBit_zero]; simp; omega
    rw [h0, Bool.false_and]
  | succ k =>
    by_cases hk : k + 1 < 64
    · have h1 : ∀ k < 63, (2 ^ 64 - 2 : Nat).testBit (k + 1) = true := by decide
      rw [h1 k (by omega), Bool.and_true]
    · have ha : a.toNat < 2 ^ (k + 1) :=
        lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow ha, Bool.false_and]
private theorem pc_add_mod4 {pc : Word} (hpc : pc.toNat % 4 = 0) (k : Nat) (hk : k % 4 = 0) :
    (pc + W k).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, W, BitVec.toNat_ofNat]
  omega

private theorem count_r0 (w p : Nat) : WDp.count w p 0 0 = 1 := by
  simp [WDp.count, cntCut, S2795.cntW]
private theorem count_r1 {w p x : Nat} (hw : 1 < w) (hx : x < widthAt w p 0) :
    WDp.count w p 1 x = 1 := by
  induction x with
  | zero => rw [WDp.count_zero w p 0 hw, count_r0]
  | succ x ih =>
    have h := WDp.count_step w p 0 x
    rw [dc, if_neg (by omega), Nat.add_zero,
      WDp.count_outside hw p 0 (x + 1) (by simp [dpDegree]), Nat.add_zero] at h
    rw [h, ih (by omega)]
private theorem count_r2 {w p x : Nat} (hw : 1 < w) (h01 : widthAt w p 0 = widthAt w p 1)
    (hx : x < widthAt w p 1) :
    WDp.count w p 2 x = x + 1 := by
  induction x with
  | zero => rw [WDp.count_zero w p 1 hw, count_r1 hw (by omega)]
  | succ x ih =>
    have h := WDp.count_step w p 1 x
    rw [dc, if_neg (by omega), Nat.add_zero, count_r1 hw (by omega)] at h
    rw [h, ih (by omega)]
private abbrev dpInitCode : List (BitVec 32) := dpRowCode.take 6
private abbrev dpP1Code   : List (BitVec 32) := (dpRowCode.drop 6).take 6
private abbrev dpM2ACode  : List (BitVec 32) := (dpRowCode.drop 12).take 2
private abbrev dpM2BCode  : List (BitVec 32) := (dpRowCode.drop 14).take 1
private abbrev dpM2CCode  : List (BitVec 32) := (dpRowCode.drop 15).take 4
private abbrev dpP2xCode  : List (BitVec 32) := (dpRowCode.drop 19).take 14
private abbrev dpP2RChk   : List (BitVec 32) := (dpRowCode.drop 33).take 1
private abbrev dpP2Rem    : List (BitVec 32) := (dpRowCode.drop 34).take 8
private abbrev dpEndChk   : List (BitVec 32) := (dpRowCode.drop 42).take 3
private abbrev dpM3ACode  : List (BitVec 32) := (dpRowCode.drop 45).take 5
private abbrev dpM3BCode  : List (BitVec 32) := (dpRowCode.drop 50).take 1
private abbrev dpM3CCode  : List (BitVec 32) := (dpRowCode.drop 51).take 2
private abbrev dpP3Code   : List (BitVec 32) := (dpRowCode.drop 53).take 9
private abbrev dpP3Done   : List (BitVec 32) := (dpRowCode.drop 62).take 1
private abbrev dpP4Init   : List (BitVec 32) := (dpRowCode.drop 63).take 3
private abbrev dpP4Code   : List (BitVec 32) := (dpRowCode.drop 66).take 9
private abbrev dpRetCode  : List (BitVec 32) := (dpRowCode.drop 75).take 4
shrincs_block dpInitBlk  := symRun {} dpInitCode 0x1000#64 6
shrincs_block dpP1Blk    := symRun {} dpP1Code   0x1000#64 6
shrincs_block dpM2ABlk   := symRun {} dpM2ACode  0x1000#64 2
shrincs_block dpM2BBlk   := symRun {} dpM2BCode  0x1000#64 1
shrincs_block dpM2CBlk   := symRun {} dpM2CCode  0x1000#64 4
shrincs_block dpP2xBlk   := symRun {} dpP2xCode  0x1000#64 14
shrincs_block dpP2RChkB  := symRun {} dpP2RChk   0x1000#64 1
shrincs_block dpP2RemBlk := symRun {} dpP2Rem    0x1000#64 8
shrincs_block dpEndChkB  := symRun {} dpEndChk   0x1000#64 3
shrincs_block dpM3ABlk   := symRun {} dpM3ACode  0x1000#64 5
shrincs_block dpM3BBlk   := symRun {} dpM3BCode  0x1000#64 1
shrincs_block dpM3CBlk   := symRun {} dpM3CCode  0x1000#64 2
shrincs_block dpP3Blk    := symRun {} dpP3Code   0x1000#64 9
shrincs_block dpP3DoneB  := symRun {} dpP3Done   0x1000#64 1
shrincs_block dpP4InitB  := symRun {} dpP4Init   0x1000#64 3
shrincs_block dpP4Blk    := symRun {} dpP4Code   0x1000#64 9
shrincs_block dpRetBlk   := symRun {} dpRetCode  0x1000#64 4

private theorem chainSpan_ge2 (W n : Nat) (hn : 2 ≤ n) :
    chainSpan W n = (n * (W - 1)) / 2 + 1 := by
  match n with
  | 0 | 1 => omega
  | k + 2 => rfl
private theorem chainStart_add_succ (W a b : Nat) :
    chainStart W ((a + 1) + b) = chainStart W (a + b) + chainSpan W (a + b) := by
  rw [show (a + 1) + b = (a + b) + 1 by omega]; rfl
def dpChainCost (W : Nat) : Nat → Nat
  | 0 => 5 + 4 * ((W - 1) / 2 + 2) + 2 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dpChainCost W cnt + 4 + 1 + dpRowCost W (chainSpan W k) (chainSpan W (k + 1)) + 2
private abbrev chHeadCode  : List (BitVec 32) := dpChainCode2.take 5
private abbrev chFill1Code : List (BitVec 32) := (dpChainCode2.drop 5).take 4
private abbrev chMidCode   : List (BitVec 32) := (dpChainCode2.drop 9).take 2
private abbrev chRampCode  : List (BitVec 32) := (dpChainCode2.drop 11).take 4
private abbrev chSetupCode : List (BitVec 32) := (dpChainCode2.drop 15).take 3
private abbrev chIterPre   : List (BitVec 32) := (dpChainCode2.drop 18).take 4
private abbrev chIterPost  : List (BitVec 32) := (dpChainCode2.drop 23).take 2
shrincs_block chHeadBlk  := symRun {} chHeadCode  0x1000#64 5
shrincs_block chFill1Blk := symRun {} chFill1Code 0x1000#64 4
shrincs_block chMidBlk   := symRun {} chMidCode   0x1000#64 2
shrincs_block chRampBlk  := symRun {} chRampCode  0x1000#64 4
shrincs_block chSetupBlk := symRun {} chSetupCode 0x1000#64 3
shrincs_block chPreBlk   := symRun {} chIterPre   0x1000#64 4
shrincs_block chPostBlk  := symRun {} chIterPost  0x1000#64 2
private def chLoopClob : List Reg := .x1 :: .x15 :: .x18 :: dpRowClob
private def chClob : List Reg := .x1 :: .x15 :: .x18 :: .x19 :: dpRowClob
private theorem ch_fill1_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 20) chFill1Code) :
    ∀ (rem dst : Nat) (s : MachineState), 1 ≤ rem →
      s.pc = pc + W 20 → s.getReg .x11 = W dst → s.getReg .x5 = W rem → s.getReg .x6 = 1#64 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 36 ∧
        RegsPreserved [.x5, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = 1#64) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro dst s _ hpc h11 h5 h6 hd8 hdz
    let p1 := chFill1Blk.res.pc.eval s + ((pc + W 20) - 0x1000#64)
    let u := chFill1Blk.res.st.toState s p1
    have hrun : Steps im s 4 4 u := symRun_reloc chFill1Blk rfl hc s hpc (by
      simp only [Result.obligs, chFill1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, chFill1Blk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu5 : u.getReg .x5 = W r := by
      simp only [u, SymState.toState_getReg, chFill1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
    have hu_pres : RegsPreserved [.x5, .x11] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W dst) = 1#64 := by
      simp only [u, SymState.toState_getMem, chFill1Blk.res, memEval, Addr.eval, E.eval, h11, h6,
        BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [chFill1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 36 else pc + W 20 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chFill1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h5]
      rw [W_sub1 (by omega) (by omega), show r + 1 - 1 = r by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]; simpa only [show 4 * (5 + 4) = 36 from rfl] using rel_pc pc 5 4
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]; simpa only [show 4 * (5 + 0) = 20 from rfl] using rel_pc pc 5 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, ?_, humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (dst + 8) u (by omega) hupc hu11 hu5 ((hu_pres .x6 (by decide)).trans h6) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] using htw j (by omega)
private theorem ch_ramp_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 44) chRampCode)
    {W0 : Nat} (hW0 : W0 < 2 ^ 20) :
    ∀ (rem v dst : Nat) (s : MachineState), 1 ≤ rem → v + rem = W0 + 1 →
      s.pc = pc + W 44 → s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x12 = W W0 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 60 ∧
        RegsPreserved [.x6, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = W (v + i)) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro v dst s _ hvW hpc h11 h6 h12 hd8 hdz
    let p1 := chRampBlk.res.pc.eval s + ((pc + W 44) - 0x1000#64)
    let u := chRampBlk.res.st.toState s p1
    have hrun : Steps im s 4 4 u := symRun_reloc chRampBlk rfl hc s hpc (by
      simp only [Result.obligs, chRampBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu6 : u.getReg .x6 = W (v + 1) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h6, W_add]
    have hu_pres : RegsPreserved [.x6, .x11] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W dst) = W v := by
      simp only [u, SymState.toState_getMem, chRampBlk.res, memEval, Addr.eval, E.eval, h11, h6,
        BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [chRampBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 60 else pc + W 44 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chRampBlk.res, E.eval, BinOp.eval, CmpOp.eval, h12, h6, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (11 + 4) = 60 from rfl] using rel_pc pc 11 4
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (11 + 0) = 44 from rfl] using rel_pc pc 11 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, ?_, humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (v + 1) (dst + 8) u (by omega) (by omega) hupc hu11 hu6 ((hu_pres .x12 (by decide)).trans h12)
          (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega, show v + 1 + j = v + (j + 1) by omega] using htw j (by omega)

theorem dpChain2_run {im : Image}
    (hcR : CodeAt im 0x2fc8#64 dpRowCode) (hcC : CodeAt im 0x2b38#64 dpChainCode2)
    {w p W0 cnt dst : Nat} {s : MachineState}
    (hw : 1 < w) (hW0 : 4 ≤ W0) (hW_le : W0 ≤ 54) (hcnt : 1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc : s.pc = 0x2b38#64)
    (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W W0) (h18 : s.getReg .x18 = W cnt)
    (hd8 : dst % 8 = 0) (hdz : dst + 8 * chainStart W0 (3 + cnt) ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (dpChainCost W0 cnt) (dpChainCost W0 cnt) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved chClob s t ∧
      t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
      t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
      t.getReg .x12 = W W0 ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt)) ∧
      t.getReg .x14 = W (dpDegree w p (2 + cnt)) ∧
      (∀ r ≤ 2 + cnt, HalfRow t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
      MemEqOutside [(dst, dst + 8 * chainStart W0 (3 + cnt))] s t := by
  have hm := mem24
  set pcC : Word := 0x2b38#64
  have hdeg : ∀ r ≤ 2 + cnt, dpDegree w p r = r * (W0 - 1) := by
    intro r hr
    induction r with
    | zero => simp [dpDegree]
    | succ j ih =>
      rw [WDp.degree_succ hw p j, ih (by omega), hconst j (by omega)]
      ring
  have hspan1 : chainSpan W0 1 = (W0 - 1) / 2 + 1 := rfl
  have hspan2 : chainSpan W0 2 = W0 := by
    change (2 * (W0 - 1)) / 2 + 1 = W0; omega
  have hst0 : chainStart W0 0 = 0 := rfl
  have hst1 : chainStart W0 1 = 1 := rfl
  have hst2 : chainStart W0 2 = (W0 - 1) / 2 + 2 := by
    simp only [chainStart, chainSpan]; omega
  have hst3 : chainStart W0 3 = (W0 - 1) / 2 + 2 + W0 := by
    rw [chainStart, hst2, hspan2]
  have hmono : ∀ a b, a ≤ b → chainStart W0 a ≤ chainStart W0 b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => simp only [chainStart]; omega
  have hcnt_lt : cnt < 2 ^ 24 := by
    have hge : ∀ n, n ≤ chainStart W0 n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [chainStart]
        have hsp : 1 ≤ chainSpan W0 k := by
          cases k with
          | zero => simp [chainSpan]
          | succ k' => cases k' with
            | zero => simp [chainSpan]
            | succ k'' => simp [chainSpan]
        omega
    have := hge (3 + cnt); omega
  let pH := chHeadBlk.res.pc.eval s + (pcC - 0x1000#64)
  let u1 := chHeadBlk.res.st.toState s pH
  have hrH : Steps im s 5 5 u1 := symRun_reloc chHeadBlk rfl (by simpa [chHeadCode] using CodeAt.sub hcC 0 5 (by decide)) s hpc trivial
  have hu1_pc : u1.pc = pcC + W 20 := bv_reloc_pc0 pcC 20
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pH
  have hu1_pres : RegsPreserved [.x5, .x6, .x19] s u1 := SymState.regsPreserved rfl s pH
  have hu1_19 : u1.getReg .x19 = s.getReg .x1 := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval]
  have hu1_5 : u1.getReg .x5 = W ((W0 - 1) / 2 + 2) := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_sub1 (by omega) (by omega), W_shr1 (by omega), W_add]
  have hu1_6 : u1.getReg .x6 = 1#64 := rfl
  obtain ⟨u2, hrF1, hu2_pc, hu2_pres, hu2_11, hu2_w, hu2_m⟩ :=
    ch_fill1_loop (CodeAt.sub hcC 5 4 (by decide)) ((W0 - 1) / 2 + 2) dst u1 (by omega) hu1_pc
      ((hu1_pres .x11 (by decide)).trans h11) hu1_5 hu1_6 hd8 (by have := hmono 2 (3 + cnt) (by omega); rw [hst2] at this; omega)
  let pM := chMidBlk.res.pc.eval u2 + ((pcC + W 36) - 0x1000#64)
  let u3 := chMidBlk.res.st.toState u2 pM
  have hrM : Steps im u2 2 2 u3 := symRun_reloc chMidBlk rfl (CodeAt.sub hcC 9 2 (by decide)) u2 hu2_pc trivial
  have hu3_pc : u3.pc = pcC + W 44 := by
    exact rel_pc pcC 9 2
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pM
  have hu3_pres : RegsPreserved [.x6, .x10] u2 u3 := SymState.regsPreserved rfl u2 pM
  have hu3_10 : u3.getReg .x10 = W (dst + 8 * chainStart W0 2) := by
    simp only [u3, SymState.toState_getReg, chMidBlk.res, RegFile.get, E.eval, hu2_11, hst2]
  obtain ⟨u4, hrRm, hu4_pc, hu4_pres, hu4_11, hu4_w, hu4_m⟩ :=
    ch_ramp_loop (CodeAt.sub hcC 11 4 (by decide)) (by omega) W0 1 (dst + 8 * chainStart W0 2) u3
      (by omega) (by omega) hu3_pc (by rw [hu3_pres .x11 (by decide), hu2_11, hst2]) rfl
      ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12)))
      (by omega) (by have := hmono 3 (3 + cnt) (by omega); rw [hst3] at this; rw [hst2]; omega)
  let pS := chSetupBlk.res.pc.eval u4 + ((pcC + W 60) - 0x1000#64)
  let u5 := chSetupBlk.res.st.toState u4 pS
  have hrS : Steps im u4 3 3 u5 := symRun_reloc chSetupBlk rfl (CodeAt.sub hcC 15 3 (by decide)) u4 hu4_pc trivial
  have hu5_pc : u5.pc = pcC + W 72 := by
    exact rel_pc pcC 15 3
  have hu5_mem : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 pS
  have hu5_pres : RegsPreserved [.x13, .x14] u4 u5 := SymState.regsPreserved rfl u4 pS
  have hu5_pres_s : RegsPreserved chClob s u5 :=
    (hu1_pres.mono (by decide)).trans
      ((hu2_pres.mono (by decide)).trans
        ((hu3_pres.mono (by decide)).trans
          ((hu4_pres.mono (by decide)).trans (hu5_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu5_19 : u5.getReg .x19 = s.getReg .x1 :=
    (hu5_pres .x19 (by decide)).trans ((hu4_pres .x19 (by decide)).trans ((hu3_pres .x19 (by decide)).trans
      ((hu2_pres .x19 (by decide)).trans hu1_19)))
  have hu5_18 : u5.getReg .x18 = W cnt :=
    (hu5_pres .x18 (by decide)).trans ((hu4_pres .x18 (by decide)).trans ((hu3_pres .x18 (by decide)).trans
      ((hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18))))
  have hu5_12 : u5.getReg .x12 = W W0 := (hu5_pres_s .x12 (by decide)).trans h12
  have hu5_10 : u5.getReg .x10 = W (dst + 8 * chainStart W0 2) :=
    (hu5_pres .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10)
  have hu5_11 : u5.getReg .x11 = W (dst + 8 * chainStart W0 3) := by
    rw [hu5_pres .x11 (by decide), hu4_11, hst3, hst2]; exact congrArg W (by omega)
  have hu5_13 : u5.getReg .x13 = W (chainSpan W0 2) := by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval,
      (hu4_pres .x12 (by decide)).trans ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12))),
      hspan2]
  have hu5_14 : u5.getReg .x14 = W (dpDegree w p 2) := by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval, BinOp.eval,
      (hu4_pres .x12 (by decide)).trans ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12))),
      hdeg 2 (by omega)]
    rw [W_sub1 (by omega) (by omega), W_shl1 (by omega)]
  have hst3_le : chainStart W0 3 ≤ chainStart W0 (3 + cnt) := hmono 3 (3 + cnt) (by omega)
  have hu5_m : MemEqOutside [(dst, dst + 8 * chainStart W0 3)] s u5 := by
    have m1 : MemEqOutside [(dst, dst + 8 * chainStart W0 2)] s u3 := fun q hq =>
      (hu3_mem q).trans ((hu2_m q (by rwa [hst2] at hq)).trans (hu1_mem q))
    have m2 : MemEqOutside [(dst + 8 * chainStart W0 2, dst + 8 * chainStart W0 3)] u3 u5 := fun q hq =>
      (hu5_mem q).trans (hu4_m q (by simpa only [show dst + 8 * chainStart W0 2 + 8 * W0 = dst + 8 * chainStart W0 3 by rw [hst3, hst2]; omega] using hq))
    exact mem_trans_single m1 m2 (by omega) (by rw [hst3, hst2]; omega)
  have hu5_rows : ∀ r ≤ 2, HalfRow u5 w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r) := by
    intro r hr i hi
    rw [hu5_mem]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · obtain rfl : i = 0 := by simpa [chainSpan] using hi
      simp only [hst0, Nat.mul_zero, Nat.add_zero, count_r0]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega) (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (by simpa using hu2_w 0 (by omega)))
    · rw [hspan1] at hi
      rw [hst1, count_r1 hw (by rw [hconst 0 (by omega)]; omega)]
      have hidx : dst + 8 * 1 + 8 * i = dst + 8 * (1 + i) := by omega
      rw [hidx]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega)
        (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (hu2_w (1 + i) (by omega)))
    · rw [hspan2] at hi
      rw [count_r2 hw (by rw [hconst 0 (by omega), hconst 1 (by omega)]) (by rw [hconst 1 (by omega)]; exact hi)]
      simpa only [show 1 + i = i + 1 by omega] using hu4_w i hi
  have hloop : ∀ (rem j : Nat) (v : MachineState), 1 ≤ rem → j + rem = cnt →
      v.pc = pcC + W 72 →
      v.getReg .x10 = W (dst + 8 * chainStart W0 (2 + j)) →
      v.getReg .x11 = W (dst + 8 * chainStart W0 (3 + j)) →
      v.getReg .x12 = W W0 →
      v.getReg .x13 = W (chainSpan W0 (2 + j)) →
      v.getReg .x14 = W (dpDegree w p (2 + j)) →
      v.getReg .x18 = W rem →
      (∀ r ≤ 2 + j, HalfRow v w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) →
      ∃ t, Steps im v (dpChainCost W0 cnt - dpChainCost W0 j)
          (dpChainCost W0 cnt - dpChainCost W0 j) t ∧
        t.pc = pcC + W 100 ∧
        RegsPreserved chLoopClob v t ∧
        t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
        t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
        t.getReg .x12 = W W0 ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt)) ∧
        t.getReg .x14 = W (dpDegree w p (2 + cnt)) ∧
        (∀ r ≤ 2 + cnt, HalfRow t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
        MemEqOutside [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (3 + cnt))] v t := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j v _ hjr vpc v10 v11 v12 v13 v14 v18 vrows
      let pP := chPreBlk.res.pc.eval v + ((pcC + W 72) - 0x1000#64)
      let w1 := chPreBlk.res.st.toState v pP
      have hrP : Steps im v 4 4 w1 := symRun_reloc chPreBlk rfl (CodeAt.sub hcC 18 4 (by decide)) v vpc trivial
      have hw1_pc : w1.pc = pcC + W 88 := by
        exact rel_pc pcC 18 4
      have hw1_mem : ∀ q, w1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v pP
      have hw1_pres : RegsPreserved [.x15] v w1 := SymState.regsPreserved rfl v pP
      have hsp_le : chainSpan W0 (3 + j) ≤ chainStart W0 (3 + cnt) := by
        have hm4 := hmono (4 + j) (3 + cnt) (by omega)
        have hst4 : chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) :=
          chainStart_add_succ W0 3 j
        omega
      have hdeg_lt : (2 + j) * (W0 - 1) + W0 < 2 ^ 64 := by
        have hsp_def := chainSpan_ge2 W0 (3 + j) (by omega)
        have heq : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        omega
      have hw1_15 : w1.getReg .x15 = W (chainSpan W0 (3 + j)) := by
        simp only [w1, SymState.toState_getReg, chPreBlk.res, RegFile.get, E.eval, BinOp.eval,
          v14, v12, hdeg (2 + j) (by omega)]
        rw [W_add, W_sub1 (by omega) hdeg_lt, W_shr1 (by omega), W_add, chainSpan_ge2 W0 (3 + j) (by omega)]
        apply congrArg W
        have : (2 + j) * (W0 - 1) + W0 - 1 = (3 + j) * (W0 - 1) := by
          have : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
          omega
        rw [this]
      have hfCall : fetch im w1 = some (.base (.JAL .x1 1080#21)) := by
        rw [CodeAt.fetch_at hcC 22 0x438000ef#32 rfl w1 hw1_pc]; rfl
      have hrCall := step_jal hfCall
      let w2 := (w1.setReg .x1 (w1.pc + 4#64)).setPC (w1.pc + signExtend21 1080#21)
      have hw2_pc : w2.pc = 0x2fc8#64 := by
        change w1.pc + signExtend21 1080#21 = 0x2fc8#64
        rw [hw1_pc]; decide
      have hw2_ra : w2.getReg .x1 = pcC + W 92 := by
        rw [jal_getReg_eq (by decide), hw1_pc, BitVec.add_assoc]; rfl
      have hw2_reg : ∀ x, x ≠ .x1 → w2.getReg x = w1.getReg x := fun x hx => jal_getReg_ne hx
      have hspan_ge : W0 ≤ chainSpan W0 (2 + j) := by
        rw [chainSpan_ge2 W0 (2 + j) (by omega)]
        have : 2 * (W0 - 1) ≤ (2 + j) * (W0 - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hspan_lt : W0 < chainSpan W0 (3 + j) := by
        rw [chainSpan_ge2 W0 (3 + j) (by omega)]
        have : 3 * (W0 - 1) ≤ (3 + j) * (W0 - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hspan_D : chainSpan W0 (3 + j) ≤ dpDegree w p (2 + j) := by
        rw [hdeg (2 + j) (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]
        have h1 : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        have h2 : (W0 - 1) + 2 ≤ (2 + j) * (W0 - 1) := by
          have ha : 2 * (W0 - 1) ≤ (2 + j) * (W0 - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have hhl : dpDegree w p (2 + j) < 2 * chainSpan W0 (2 + j) := by
        rw [hdeg (2 + j) (by omega), chainSpan_ge2 W0 (2 + j) (by omega)]
        omega
      have hW_eq : widthAt w p (2 + j) = W0 := hconst (2 + j) (by omega)
      have hst_next : chainStart W0 (3 + j) + chainSpan W0 (3 + j) = chainStart W0 (4 + j) :=
        (chainStart_add_succ W0 3 j).symm
      have hst_prev : chainStart W0 (2 + j) + chainSpan W0 (2 + j) = chainStart W0 (3 + j) :=
        (chainStart_add_succ W0 2 j).symm
      obtain ⟨w3, hrRow, hw3_pc, hw3_pres, hw3_10, hw3_11, hw3_12, hw3_13, hw3_14, _, hw3_hr, hw3_m⟩ :=
        dpRow_run hcR (w := w) (p := p) (k := 2 + j) (src := dst + 8 * chainStart W0 (2 + j))
          (dst := dst + 8 * chainStart W0 (3 + j)) (L := chainSpan W0 (2 + j))
          (S := chainSpan W0 (3 + j)) hw hhl (by rw [hW_eq]; exact hspan_ge)
          (by rw [hW_eq]; exact hspan_lt) hspan_D hw2_pc
          ((hw2_reg .x10 (by decide)).trans ((hw1_pres .x10 (by decide)).trans v10))
          ((hw2_reg .x11 (by decide)).trans ((hw1_pres .x11 (by decide)).trans v11))
          (by rw [hW_eq]; exact (hw2_reg .x12 (by decide)).trans ((hw1_pres .x12 (by decide)).trans v12))
          ((hw2_reg .x13 (by decide)).trans ((hw1_pres .x13 (by decide)).trans v13))
          ((hw2_reg .x14 (by decide)).trans ((hw1_pres .x14 (by decide)).trans v14))
          ((hw2_reg .x15 (by decide)).trans hw1_15)
          (fun i hi => (hw1_mem _).trans (vrows (2 + j) le_rfl i hi))
          (by omega) (by omega) (by have := hmono (3 + j) (3 + cnt) (by omega); omega)
          (by have := hmono (4 + j) (3 + cnt) (by omega); omega)
          (Or.inl (by omega))
      have hw3_pc' : w3.pc = pcC + W 92 := by
        rw [hw3_pc, hw2_ra]
        exact bv_and_not1_of_mod4 (pc_add_mod4 (by decide) 92 (by decide))
      let pPo := chPostBlk.res.pc.eval w3 + ((pcC + W 92) - 0x1000#64)
      let w4 := chPostBlk.res.st.toState w3 pPo
      have hrPo : Steps im w3 2 2 w4 := symRun_reloc chPostBlk rfl (CodeAt.sub hcC 23 2 (by decide)) w3 hw3_pc' trivial
      have hw4_mem : ∀ q, w4.getMem q = w3.getMem q := SymState.memEq_of_nil rfl w3 pPo
      have hw4_pres : RegsPreserved [.x18] w3 w4 := SymState.regsPreserved rfl w3 pPo
      have hw3_18 : w3.getReg .x18 = W (r + 1) :=
        (hw3_pres .x18 (by decide)).trans ((hw2_reg .x18 (by decide)).trans ((hw1_pres .x18 (by decide)).trans v18))
      have hw4_18 : w4.getReg .x18 = W r := by
        simp only [w4, SymState.toState_getReg, chPostBlk.res, RegFile.get, E.eval, BinOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
      have hw4_pc : w4.pc = if r = 0 then pcC + W 100 else pcC + W 72 := by
        dsimp only [w4, SymState.toState_pc, pPo]
        simp only [chPostBlk.res, E.eval, BinOp.eval, CmpOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega), show r + 1 - 1 = r by omega,
          show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
        by_cases hr0 : r = 0
        · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]; simpa only [show 4 * (23 + 2) = 100 from rfl] using rel_pc pcC 23 2
        · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]; simpa only [show 4 * (23 - 5) = 72 from rfl] using rel_pc_back pcC 23 5 (by decide) (by decide)
      have hw4_m : MemEqOutside [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (4 + j))] v w4 := fun q hq =>
        (hw4_mem q).trans ((hw3_m q (by simpa only [show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (4 + j) by omega] using hq)).trans (hw1_mem q))
      have hw4_rows : ∀ q ≤ 3 + j, HalfRow w4 w p q (dst + 8 * chainStart W0 q) (chainSpan W0 q) := by
        intro q hq
        by_cases hqe : q = 3 + j
        · subst hqe; exact fun i hi => (hw4_mem _).trans (by simpa only [show 2 + j + 1 = 3 + j by omega] using hw3_hr i hi)
        · exact (vrows q (by omega)).keep hw4_m (by have := hmono (q + 1) (3 + cnt) (by omega); simp only [chainStart] at this; omega)
            (Or.inl (by have := hmono (q + 1) (3 + j) (by omega); simp only [chainStart] at this; omega))
      have hw4_pres_v : RegsPreserved chLoopClob v w4 :=
        (hw1_pres.mono (by decide)).trans
          ((RegsPreserved.mono (xs := [.x1]) (ys := chLoopClob)
              (fun x hx => hw2_reg x (fun h => hx (by simp [h]))) (by decide)).trans
            ((hw3_pres.mono (by decide)).trans (hw4_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      have hstep_cost : dpChainCost W0 (j + 1) = dpChainCost W0 j + 4 + 1 + dpRowCost W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2 := by
        change dpChainCost W0 j + 4 + 1 + dpRowCost W0 (chainSpan W0 (j + 2)) (chainSpan W0 (j + 2 + 1)) + 2 = _
        rw [show j + 2 = 2 + j by omega, show (2 + j) + 1 = 3 + j by omega]
      have hcost_mono : ∀ a b, a ≤ b → dpChainCost W0 a ≤ dpChainCost W0 b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => change dpChainCost W0 a ≤ dpChainCost W0 _ + 4 + 1 + _ + 2; omega
      cases r with
      | zero =>
        rw [if_pos rfl] at hw4_pc
        have hjc : j + 1 = cnt := by omega
        refine ⟨w4, Steps.of_eq (((hrP.trans hrCall).trans hrRow).trans hrPo)
          (by rw [← hjc, hstep_cost, hW_eq]; omega) (by rw [← hjc, hstep_cost, hW_eq]; omega),
          hw4_pc, hw4_pres_v,
          by rw [hw4_pres .x10 (by decide), hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) (by omega),
          by rw [hw4_pres .x11 (by decide), hw3_11, show 3 + cnt = 4 + j by omega, ← hst_next]; exact congrArg W (by omega),
          by rw [hw4_pres .x12 (by decide), hw3_12, hW_eq],
          by rw [hw4_pres .x13 (by decide), hw3_13]; exact congrArg (fun n => W (chainSpan W0 n)) (by omega),
          by rw [hw4_pres .x14 (by decide), hw3_14]; exact congrArg (fun n => W (dpDegree w p n)) (by omega),
          by simpa only [show 2 + cnt = 3 + j by omega] using hw4_rows,
          by simpa only [show 3 + cnt = 4 + j by omega] using hw4_m⟩
      | succ r' =>
        rw [if_neg (Nat.succ_ne_zero r')] at hw4_pc
        obtain ⟨t, hrt, htpc, htpres, ht10, ht11, ht12, ht13, ht14, htrows, htm⟩ :=
          ih (j + 1) w4 (by omega) (by omega) hw4_pc
            (by rw [hw4_pres .x10 (by decide), hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) (by omega))
            (by rw [hw4_pres .x11 (by decide), hw3_11, show 3 + (j + 1) = 4 + j by omega, ← hst_next]; exact congrArg W (by omega))
            (by rw [hw4_pres .x12 (by decide), hw3_12, hW_eq])
            (by rw [hw4_pres .x13 (by decide), hw3_13]; exact congrArg (fun n => W (chainSpan W0 n)) (by omega))
            (by rw [hw4_pres .x14 (by decide), hw3_14]; exact congrArg (fun n => W (dpDegree w p n)) (by omega))
            hw4_18 (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw4_rows)
        refine ⟨t, Steps.of_eq ((((hrP.trans hrCall).trans hrRow).trans hrPo).trans hrt)
          (by have := hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega)
          (by have := hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega),
          htpc, hw4_pres_v.trans htpres (fun _ h => h) (fun _ h => h),
          ht10, ht11, ht12, ht13, ht14, htrows,
          mem_trans_single hw4_m (by simpa only [show 3 + (j + 1) = 4 + j by omega] using htm)
            (by have := hmono (3 + j) (4 + j) (by omega); omega)
            (by have := hmono (4 + j) (3 + cnt) (by omega); omega)⟩
  obtain ⟨u6, hrL, hu6_pc, hu6_pres, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows, hu6_m⟩ :=
    hloop cnt 0 u5 hcnt (Nat.zero_add cnt) hu5_pc hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_18 hu5_rows
  have hfRet : fetch im u6 = some (.base (.JALR .x0 .x19 0#12)) := by
    rw [CodeAt.fetch_at hcC 25 0x00098067#32 rfl u6 hu6_pc]; rfl
  have hrRet := step_jalr0 hfRet
  have hu6_19 : u6.getReg .x19 = s.getReg .x1 :=
    (hu6_pres .x19 (by decide)).trans hu5_19
  have hbase_cost : 5 + 4 * ((W0 - 1) / 2 + 2) + 2 + 4 * W0 + 3 + (dpChainCost W0 cnt - dpChainCost W0 0) + 1 = dpChainCost W0 cnt := by
    have h0 : ∀ n, dpChainCost W0 0 ≤ dpChainCost W0 n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ c ih => change dpChainCost W0 0 ≤ dpChainCost W0 c + 4 + 1 + _ + 2; omega
    have h0c := h0 cnt
    have hdef0 : dpChainCost W0 0 = 5 + 4 * ((W0 - 1) / 2 + 2) + 2 + 4 * W0 + 3 + 1 := rfl
    omega
  refine ⟨u6.setPC (u6.getReg .x19 &&& ~~~1#64),
    Steps.of_eq ((((((hrH.trans hrF1).trans hrM).trans hrRm).trans hrS).trans hrL).trans hrRet)
      (by omega) (by omega), by rw [hu6_19]; rfl,
    hu5_pres_s.trans (hu6_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows,
    mem_trans_single hu5_m hu6_m (by omega) (by have := hmono 3 (3 + cnt) (by omega); omega)⟩

private theorem mem_trans_two {s u t : MachineState} {a1 b1 a2 b2 : Nat}
    (h1 : MemEqOutside [(a1, b1)] s u) (h2 : MemEqOutside [(a2, b2)] u t) :
    MemEqOutside [(a1, b1), (a2, b2)] s t := by
  intro q hq
  have hq1 : q.toNat < a1 ∨ b1 ≤ q.toNat := hq (a1, b1) (by simp)
  have hq2 : q.toNat < a2 ∨ b2 ≤ q.toNat := hq (a2, b2) (by simp)
  exact (h2 q (by simp [hq2])).trans (h1 q (by simp [hq1]))
private theorem dpRows_last_cons (a : Nat) (ws : List Nat) :
    (dpRows (a :: ws)).getLastD [] = dpRow a ((dpRows ws).getLastD []) := by
  rw [dpRows, List.getLastD_concat]
private theorem dataAt_dpPack {t : MachineState} {w p N base : Nat} (hw : 1 < w)
    (h : ∀ r ≤ N, HalfRow t w p r (base + 8 * dpStart w p r) (dpSpan w p r)) :
    DataAt (dpPack w p (WDp.widths w p N)) base t := by
  induction N with
  | zero =>
    have hw0 : WDp.widths w p 0 = [] := by simp [WDp.widths]
    rw [hw0]
    have h0 := DpBoot.emit_segment (s := t) (w := w) (p := p) (k := 0) (a := base) hw
      (fun i hi => by simpa [dpStart] using h 0 le_rfl i hi)
    simpa [DpBoot.segment, DpBoot.last, hw0, dpPack, dpRows] using h0
  | succ k ih =>
    rw [WDp.widths_succ, dpPack]
    have hprev := ih (fun r hr => h r (by omega))
    have hseg : DataAt (DpBoot.segment w p (k + 1)) (base + 8 * dpStart w p (k + 1)) t :=
      DpBoot.emit_segment hw (h (k + 1) le_rfl)
    have hseg_eq : DpBoot.segment w p (k + 1) =
        wordsLE ((dpRow (widthAt w p k) ((dpRows (WDp.widths w p k)).getLastD [])).take
          (dpSpan w p ((WDp.widths w p k).length + 1))) := by
      simp only [DpBoot.segment, DpBoot.last, WDp.widths_succ, dpRows_last_cons, WDp.widths_length]
    rw [← hseg_eq]
    refine joinData hprev hseg ?_ ?_
    · rw [dpPack_length, WDp.widths_length]
    · rw [dpPack_length]; omega
private theorem dataAt_pd_chunk {t : MachineState} {p k n addr : Nat}
    (hhr : HalfRow t 54 p k addr n)
    (h444 : ∀ x < n, 444 ≤ x → dpDegree 54 p k - x < 444)
    (hdeg : ∀ x < n, x ≤ dpDegree 54 p k) :
    DataAt (PairedDisk.chunk (p, k, n)) addr t := by
  unfold PairedDisk.chunk
  apply data_words
  intro i hi
  rw [PairedDisk.cells_length] at hi
  have hw54 : 1 < 54 := by decide
  have hlast := WDp.last_row hw54 p k
  have hwd : PairedDisk.widths 54 p k = WDp.widths 54 p k := rfl
  simp only [PairedDisk.cells, List.getElem_map, List.getElem_range, hwd]
  by_cases hlt : i < 444
  · rw [if_pos hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact hlt), hlast.2 i (by rw [hlast.1]; exact hlt)]
    exact hhr i hi
  · have hge : 444 ≤ i := Nat.le_of_not_lt hlt
    have href_lt : dpDegree 54 p k - i < 444 := h444 i hi hge
    rw [if_neg hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact href_lt),
      hlast.2 _ (by rw [hlast.1]; exact href_lt), ← WDp.count_reflect hw54 p k i (hdeg i hi)]
    exact hhr i hi
private theorem halfRow_keep_mem {s t : MachineState} {w p k addr n : Nat}
    (h : HalfRow s w p k addr n) (hm : ∀ i < n, t.getMem (W (addr + 8 * i)) = s.getMem (W (addr + 8 * i))) :
    HalfRow t w p k addr n := fun i hi => (hm i hi).trans (h i hi)
private theorem count_54_eq {r : Nat} (hr : r ≤ 8) (x : Nat) :
    WDp.count 54 10 r x = WDp.count 54 8 r x := by
  unfold WDp.count; rw [show r - 10 = 0 by omega, show r - 8 = 0 by omega]
private abbrev ba0Code  : List (BitVec 32) := buildAllDpCode2.take 5
private abbrev ba1Code  : List (BitVec 32) := (buildAllDpCode2.drop 6).take 1
private abbrev ba2Code  : List (BitVec 32) := (buildAllDpCode2.drop 8).take 6
private abbrev ba3Code  : List (BitVec 32) := (buildAllDpCode2.drop 15).take 1
private abbrev ba4Code  : List (BitVec 32) := (buildAllDpCode2.drop 17).take 2
private abbrev ba5Code  : List (BitVec 32) := (buildAllDpCode2.drop 20).take 1
private abbrev ba6Code  : List (BitVec 32) := (buildAllDpCode2.drop 22).take 1
private abbrev ba7Code  : List (BitVec 32) := (buildAllDpCode2.drop 24).take 4
private abbrev ba8Code  : List (BitVec 32) := (buildAllDpCode2.drop 29).take 1
private abbrev ba9Code  : List (BitVec 32) := (buildAllDpCode2.drop 31).take 1
private abbrev ba10Code : List (BitVec 32) := (buildAllDpCode2.drop 33).take 3
private abbrev ba11Code : List (BitVec 32) := (buildAllDpCode2.drop 37).take 5
private abbrev ba12Code : List (BitVec 32) := (buildAllDpCode2.drop 43).take 2
private abbrev ba13Code : List (BitVec 32) := (buildAllDpCode2.drop 46).take 5
shrincs_block ba0Blk  := symRun {} ba0Code  0x1000#64 5
shrincs_block ba1Blk  := symRun {} ba1Code  0x1000#64 1
shrincs_block ba2Blk  := symRun {} ba2Code  0x1000#64 6
shrincs_block ba3Blk  := symRun {} ba3Code  0x1000#64 1
shrincs_block ba4Blk  := symRun {} ba4Code  0x1000#64 2
shrincs_block ba5Blk  := symRun {} ba5Code  0x1000#64 1
shrincs_block ba6Blk  := symRun {} ba6Code  0x1000#64 1
shrincs_block ba7Blk  := symRun {} ba7Code  0x1000#64 4
shrincs_block ba8Blk  := symRun {} ba8Code  0x1000#64 1
shrincs_block ba9Blk  := symRun {} ba9Code  0x1000#64 1
shrincs_block ba10Blk := symRun {} ba10Code 0x1000#64 3
shrincs_block ba11Blk := symRun {} ba11Code 0x1000#64 5
private abbrev ba11aCode : List (BitVec 32) := ba11Code.take 4
private abbrev ba11bCode : List (BitVec 32) := ba11Code.drop 4
shrincs_block ba11aBlk := symRun {} ba11aCode 0x1000#64 4
shrincs_block ba11bBlk := symRun {} ba11bCode 0x1000#64 1
shrincs_block ba12Blk := symRun {} ba12Code 0x1000#64 2
shrincs_block ba13Blk := symRun {} ba13Code 0x1000#64 5
private theorem pd_spec_split :
    PairedDisk.block =
      (PairedDisk.spec.take 12).flatMap PairedDisk.chunk ++
      ((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk ++
      PairedDisk.chunk (8, 9, 396) ++
      PairedDisk.chunk (8, 9, 239) ++
      PairedDisk.chunk (8, 10, 449) := by
  unfold PairedDisk.block PairedDisk.spec
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
private theorem dataAt_pd_spec0 {t : MachineState}
    (hch : ∀ r ≤ 9, HalfRow t 54 0 r (0xfea4e0 + 8 * chainStart 53 r) (chainSpan 53 r))
    (h10 : HalfRow t 54 0 10 (0xfea4e0 + 8 * 1180) 439)
    (h11 : HalfRow t 54 0 11 (0xfea4e0 + 8 * 1619) 449) :
    DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t := by
  have hc : ∀ (r : Nat) (hr : r ≤ 9),
      DataAt (PairedDisk.chunk (0, r, chainSpan 53 r)) (0xfea4e0 + 8 * chainStart 53 r) t := by
    intro r hr
    exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt : chainSpan 53 r ≤ 235 := by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hc10 : DataAt (PairedDisk.chunk (0, 10, 439)) (0xfea4e0 + 8 * 1180) t :=
    dataAt_pd_chunk h10 (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
  have hc11 : DataAt (PairedDisk.chunk (0, 11, 449)) (0xfea4e0 + 8 * 1619) t :=
    dataAt_pd_chunk h11 (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n := fun p k n => by
    rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; exact Nat.mul_comm n 8
  unfold PairedDisk.spec
  simp only [List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine joinData (hc 0 (by decide)) (joinData (hc 1 (by decide)) (joinData (hc 2 (by decide))
    (joinData (hc 3 (by decide)) (joinData (hc 4 (by decide)) (joinData (hc 5 (by decide))
    (joinData (hc 6 (by decide)) (joinData (hc 7 (by decide)) (joinData (hc 8 (by decide))
    (joinData (hc 9 (by decide)) (joinData hc10 hc11
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide)
private theorem dataAt_pd_spec1a {t : MachineState}
    (hch : ∀ r ≤ 8, HalfRow t 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r)) :
    DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t := by
  have hc : ∀ (r : Nat) (hr : r ≤ 8),
      DataAt (PairedDisk.chunk (8, r, chainSpan 54 r)) (0xfee580 + 8 * chainStart 54 r) t := by
    intro r hr
    exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt : chainSpan 54 r ≤ 213 := by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n := fun p k n => by
    rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; exact Nat.mul_comm n 8
  unfold PairedDisk.spec
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine joinData (hc 0 (by decide)) (joinData (hc 1 (by decide)) (joinData (hc 2 (by decide))
    (joinData (hc 3 (by decide)) (joinData (hc 4 (by decide)) (joinData (hc 5 (by decide))
    (joinData (hc 6 (by decide)) (joinData (hc 7 (by decide)) (hc 8 (by decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide))
      (by rw [hlen]; try decide) (by rw [hlen]; try decide)
private theorem dpPack_43_data {t : MachineState}
    (hch : ∀ r ≤ 10, HalfRow t 43 11 r (0xff4a40 + 8 * chainStart 43 r) (chainSpan 43 r))
    (h11 : HalfRow t 43 11 11 (0xff4a40 + 8 * 1166) 399) :
    DataAt (dpBytes 43 0 11) 0xff4a40 t := by
  have heq : dpBytes 43 0 11 = dpPack 43 11 (WDp.widths 43 11 11) := rfl
  rw [heq]
  apply dataAt_dpPack (by decide)
  intro r hr
  by_cases h10 : r ≤ 10
  · have hs : dpStart 43 11 r = chainStart 43 r := by interval_cases r <;> decide
    have hp : dpSpan 43 11 r = chainSpan 43 r := by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h10
  · obtain rfl : r = 11 := by omega
    exact h11
private theorem middle_data {t : MachineState}
    (h10 : HalfRow t 43 9 10 0xff7b28 210) (h11 : HalfRow t 43 9 11 0xff81b8 399) :
    DataAt DpBoot.middle 0xff7b28 t := by
  rw [DpBoot.tail_start]
  have hchk : DpBoot.chunks 43 9 9 2 = DpBoot.segment 43 9 10 ++ DpBoot.segment 43 9 11 := by
    simp [DpBoot.chunks]
  rw [hchk]
  refine joinData (DpBoot.emit_segment (by decide) h10) (DpBoot.emit_segment (by decide) h11) ?_ ?_
  · rw [DpBoot.segment_length (by decide)]; decide
  · rw [DpBoot.segment_length (by decide)]; decide
private theorem dpPack_54_data {t : MachineState}
    (hch : ∀ r ≤ 9, HalfRow t 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r))
    (h10 : HalfRow t 54 10 10 (0xff8e30 + 8 * 1200) 444)
    (h11 : HalfRow t 54 10 11 (0xff8e30 + 8 * 1644) 444) :
    DataAt (dpBytes 54 1 11) 0xff8e30 t := by
  have heq : dpBytes 54 1 11 = dpPack 54 10 (WDp.widths 54 10 11) := rfl
  rw [heq]
  apply dataAt_dpPack (by decide)
  intro r hr
  by_cases h9 : r ≤ 9
  · have hs : dpStart 54 10 r = chainStart 54 r := by interval_cases r <;> decide
    have hp : dpSpan 54 10 r = chainSpan 54 r := by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h9
  · rcases (show r = 10 ∨ r = 11 by omega) with rfl | rfl
    · exact h10
    · exact h11

theorem buildAllDp2_run {im : Image}
    (hcCopy : CodeAt im 0x1fa0#64 copyWordsCode)
    (hcRow : CodeAt im 0x2fc8#64 dpRowCode)
    (hcChain : CodeAt im 0x2b38#64 dpChainCode2)
    (hcB : CodeAt im 0x3108#64 buildAllDpCode2)
    {s : MachineState} (hpc : s.pc = 0x3108#64) :
    ∃ t, Steps im s 58361 58361 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  set pcB : Word := 0x3108#64
  have hpcB4 : pcB.toNat % 4 = 0 := by decide
  -- Helper for jal calls inside buildAllDp
  have hret_eq : ∀ k, k % 4 = 0 → (pcB + W k) &&& ~~~1#64 = pcB + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcB4 k hk)
  -- Step 0: ba0 (5w) + jal dpChain (DP43 rows 0..10)
  have hr0 := symRun_reloc ba0Blk rfl (by simpa [ba0Code] using CodeAt.sub hcB 0 5 (by decide)) s hpc trivial
  let u0 := ba0Blk.res.st.toState s (ba0Blk.res.pc.eval s + (pcB - 0x1000#64))
  have hu0_pc : u0.pc = pcB + W 20 := bv_reloc_pc0 pcB 20
  have hu0_20 : u0.getReg .x20 = s.getReg .x1 := by
    simp only [u0, SymState.toState_getReg, ba0Blk.res, RegFile.get, E.eval]
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hf0 : fetch im u0 = some (.base (.JAL .x1 2095644#21)) := by
    rw [CodeAt.fetch_at hcB 5 0xa1dff0ef#32 rfl u0 hu0_pc]; rfl
  have hj0 := step_jal hf0
  let v0 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 2095644#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain2_run hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 2095644#21 = 0x2b38#64
          rw [hu0_pc]; decide)
      rfl rfl rfl (by decide) (by decide)
  have hs1_pc' : s1.pc = pcB + W 24 := by
    rw [hs1_pc]; change (u0.pc + 4#64) &&& ~~~1#64 = pcB + W 24
    rw [hu0_pc, BitVec.add_assoc]; exact hret_eq 24 (by decide)
  have hs1_20 : s1.getReg .x20 = s.getReg .x1 := (hs1_pres .x20 (by decide)).trans hu0_20
  -- Step 1: ba1 (1w) + jal dpRow (DP43 row 11, S = 399)
  have hr1a := symRun_reloc ba1Blk rfl (CodeAt.sub hcB 6 1 (by decide)) s1 hs1_pc' trivial
  let u1 := ba1Blk.res.st.toState s1 (ba1Blk.res.pc.eval s1 + ((pcB + W 24) - 0x1000#64))
  have hu1_pc : u1.pc = pcB + W 28 := by
    exact rel_pc pcB 6 1
  have hu1_m : ∀ q, u1.getMem q = s1.getMem q := SymState.memEq_of_nil rfl s1 _
  have hu1_pres : RegsPreserved [.x15] s1 u1 := SymState.regsPreserved rfl s1 _
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2096804#21)) := by
    rw [CodeAt.fetch_at hcB 7 0xea5ff0ef#32 rfl u1 hu1_pc]; rfl
  have hj1 := step_jal hf1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2096804#21)
  obtain ⟨s2, hr2, hs2_pc, hs2_pres, _, hs2_11, _, _, _, _, hs2_row, hs2_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 2096804#21 = 0x2fc8#64
          rw [hu1_pc]; decide)
      ((hu1_pres .x10 (by decide)).trans hs1_10)
      ((hu1_pres .x11 (by decide)).trans hs1_11)
      ((hu1_pres .x12 (by decide)).trans hs1_12)
      ((hu1_pres .x13 (by decide)).trans hs1_13)
      ((hu1_pres .x14 (by decide)).trans hs1_14) rfl
      (fun i hi => (hu1_m _).trans (hs1_rows 10 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs2_pc' : s2.pc = pcB + W 32 := by
    rw [hs2_pc]; change (u1.pc + 4#64) &&& ~~~1#64 = pcB + W 32
    rw [hu1_pc, BitVec.add_assoc]; exact hret_eq 32 (by decide)
  have hs2_20 : s2.getReg .x20 = s.getReg .x1 :=
    (hs2_pres .x20 (by decide)).trans ((hu1_pres .x20 (by decide)).trans hs1_20)
  have hs2_m_s : MemEqOutside [(0xff4a40, 0xff7b28)] s s2 :=
    mem_trans_single (fun q hq => (hu1_m q).trans ((hs1_m q hq).trans (hu0_m q))) hs2_m (by decide) (by decide)
  have hs2_dp43 : DataAt (dpBytes 43 0 11) 0xff4a40 s2 :=
    dpPack_43_data (fun r hr => (hs1_rows r hr).keep (fun q hq => (hs2_m q hq).trans (hu1_m q))
      (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide))) hs2_row
  have hs2_row9 : HalfRow s2 43 9 9 0xff6228 190 :=
    (hs1_rows 9 (by decide)).keep (fun q hq => (hs2_m q hq).trans (hu1_m q)) (by decide) (.inl (by decide))
  -- Step 2: ba2 (6w) + jal dpRow (DP43_TAIL row 10: w=43, p=9, k=9, W=42, L=190, D=378, S=210)
  have hr2a := symRun_reloc ba2Blk rfl (CodeAt.sub hcB 8 6 (by decide)) s2 hs2_pc' trivial
  let u2 := ba2Blk.res.st.toState s2 (ba2Blk.res.pc.eval s2 + ((pcB + W 32) - 0x1000#64))
  have hu2_pc : u2.pc = pcB + W 56 := by
    exact rel_pc pcB 8 6
  have hu2_m : ∀ q, u2.getMem q = s2.getMem q := SymState.memEq_of_nil rfl s2 _
  have hu2_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s2 u2 := SymState.regsPreserved rfl s2 _
  have hf2 : fetch im u2 = some (.base (.JAL .x1 2096776#21)) := by
    rw [CodeAt.fetch_at hcB 14 0xe89ff0ef#32 rfl u2 hu2_pc]; rfl
  have hj2 := step_jal hf2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 2096776#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 2096776#21 = 0x2fc8#64
          rw [hu2_pc]; decide)
      rfl ((hu2_pres .x11 (by decide)).trans hs2_11) rfl rfl rfl rfl
      (fun i hi => (hu2_m _).trans (hs2_row9 i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs3_pc' : s3.pc = pcB + W 60 := by
    rw [hs3_pc]; change (u2.pc + 4#64) &&& ~~~1#64 = pcB + W 60
    rw [hu2_pc, BitVec.add_assoc]; exact hret_eq 60 (by decide)
  have hs3_20 : s3.getReg .x20 = s.getReg .x1 :=
    (hs3_pres .x20 (by decide)).trans ((hu2_pres .x20 (by decide)).trans hs2_20)
  -- Step 3: ba3 (1w) + jal dpRow (DP43_TAIL row 11: w=43, p=9, k=10, W=42, L=210, D=419, S=399)
  have hr3a := symRun_reloc ba3Blk rfl (CodeAt.sub hcB 15 1 (by decide)) s3 hs3_pc' trivial
  let u3 := ba3Blk.res.st.toState s3 (ba3Blk.res.pc.eval s3 + ((pcB + W 60) - 0x1000#64))
  have hu3_pc : u3.pc = pcB + W 64 := by
    exact rel_pc pcB 15 1
  have hu3_m : ∀ q, u3.getMem q = s3.getMem q := SymState.memEq_of_nil rfl s3 _
  have hu3_pres : RegsPreserved [.x15] s3 u3 := SymState.regsPreserved rfl s3 _
  have hf3 : fetch im u3 = some (.base (.JAL .x1 2096768#21)) := by
    rw [CodeAt.fetch_at hcB 16 0xe81ff0ef#32 rfl u3 hu3_pc]; rfl
  have hj3 := step_jal hf3
  let v3 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 2096768#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 2096768#21 = 0x2fc8#64
          rw [hu3_pc]; decide)
      ((hu3_pres .x10 (by decide)).trans hs3_10)
      ((hu3_pres .x11 (by decide)).trans hs3_11)
      ((hu3_pres .x12 (by decide)).trans hs3_12)
      ((hu3_pres .x13 (by decide)).trans hs3_13)
      ((hu3_pres .x14 (by decide)).trans hs3_14) rfl
      (fun i hi => (hu3_m _).trans (hs3_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs4_pc' : s4.pc = pcB + W 68 := by
    rw [hs4_pc]; change (u3.pc + 4#64) &&& ~~~1#64 = pcB + W 68
    rw [hu3_pc, BitVec.add_assoc]; exact hret_eq 68 (by decide)
  have hs4_20 : s4.getReg .x20 = s.getReg .x1 :=
    (hs4_pres .x20 (by decide)).trans ((hu3_pres .x20 (by decide)).trans hs3_20)
  have hs4_m_s2 : MemEqOutside [(0xff7b28, 0xff8e30)] s2 s4 :=
    mem_trans_single (fun q hq => (hu3_m q).trans ((hs3_m q hq).trans (hu2_m q))) hs4_m (by decide) (by decide)
  have hs4_mid : DataAt DpBoot.middle 0xff7b28 s4 :=
    middle_data (hs3_row.keep (fun q hq => (hs4_m q hq).trans (hu3_m q)) (by decide) (.inl (by decide))) hs4_row
  -- Step 4: ba4 (2w) + jal dpChain (DP54_CUT1 rows 0..9: w=54, p=10, W0=54, cnt=7)
  have hr4a := symRun_reloc ba4Blk rfl (CodeAt.sub hcB 17 2 (by decide)) s4 hs4_pc' trivial
  let u4 := ba4Blk.res.st.toState s4 (ba4Blk.res.pc.eval s4 + ((pcB + W 68) - 0x1000#64))
  have hu4_pc : u4.pc = pcB + W 76 := by
    exact rel_pc pcB 17 2
  have hu4_m : ∀ q, u4.getMem q = s4.getMem q := SymState.memEq_of_nil rfl s4 _
  have hu4_pres : RegsPreserved [.x12, .x18] s4 u4 := SymState.regsPreserved rfl s4 _
  have hf4 : fetch im u4 = some (.base (.JAL .x1 2095588#21)) := by
    rw [CodeAt.fetch_at hcB 19 0x9e5ff0ef#32 rfl u4 hu4_pc]; rfl
  have hj4 := step_jal hf4
  let v4 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2095588#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain2_run hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2095588#21 = 0x2b38#64
          rw [hu4_pc]; decide)
      ((hu4_pres .x11 (by decide)).trans hs4_11) rfl rfl (by decide) (by decide)
  have hs5_pc' : s5.pc = pcB + W 80 := by
    rw [hs5_pc]; change (u4.pc + 4#64) &&& ~~~1#64 = pcB + W 80
    rw [hu4_pc, BitVec.add_assoc]; exact hret_eq 80 (by decide)
  have hs5_20 : s5.getReg .x20 = s.getReg .x1 :=
    (hs5_pres .x20 (by decide)).trans ((hu4_pres .x20 (by decide)).trans hs4_20)
  -- Step 5: ba5 (1w) + jal dpRow (DP54_CUT1 row 10: w=54, p=10, k=9, W=54, L=239, D=477, S=444)
  have hr5a := symRun_reloc ba5Blk rfl (CodeAt.sub hcB 20 1 (by decide)) s5 hs5_pc' trivial
  let u5 := ba5Blk.res.st.toState s5 (ba5Blk.res.pc.eval s5 + ((pcB + W 80) - 0x1000#64))
  have hu5_pc : u5.pc = pcB + W 84 := by
    exact rel_pc pcB 20 1
  have hu5_m : ∀ q, u5.getMem q = s5.getMem q := SymState.memEq_of_nil rfl s5 _
  have hu5_pres : RegsPreserved [.x15] s5 u5 := SymState.regsPreserved rfl s5 _
  have hf5 : fetch im u5 = some (.base (.JAL .x1 2096748#21)) := by
    rw [CodeAt.fetch_at hcB 21 0xe6dff0ef#32 rfl u5 hu5_pc]; rfl
  have hj5 := step_jal hf5
  let v5 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 2096748#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 2096748#21 = 0x2fc8#64
          rw [hu5_pc]; decide)
      ((hu5_pres .x10 (by decide)).trans hs5_10)
      ((hu5_pres .x11 (by decide)).trans hs5_11)
      ((hu5_pres .x12 (by decide)).trans hs5_12)
      ((hu5_pres .x13 (by decide)).trans hs5_13)
      ((hu5_pres .x14 (by decide)).trans hs5_14) rfl
      (fun i hi => (hu5_m _).trans (hs5_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs6_pc' : s6.pc = pcB + W 88 := by
    rw [hs6_pc]; change (u5.pc + 4#64) &&& ~~~1#64 = pcB + W 88
    rw [hu5_pc, BitVec.add_assoc]; exact hret_eq 88 (by decide)
  have hs6_20 : s6.getReg .x20 = s.getReg .x1 :=
    (hs6_pres .x20 (by decide)).trans ((hu5_pres .x20 (by decide)).trans hs5_20)
  -- Step 6: ba6 (1w) + jal dpRow (DP54_CUT1 row 11: w=54, p=10, k=10, W=53, L=444, D=530, S=444)
  have hr6a := symRun_reloc ba6Blk rfl (CodeAt.sub hcB 22 1 (by decide)) s6 hs6_pc' trivial
  let u6 := ba6Blk.res.st.toState s6 (ba6Blk.res.pc.eval s6 + ((pcB + W 88) - 0x1000#64))
  have hu6_pc : u6.pc = pcB + W 92 := by
    exact rel_pc pcB 22 1
  have hu6_m : ∀ q, u6.getMem q = s6.getMem q := SymState.memEq_of_nil rfl s6 _
  have hu6_pres : RegsPreserved [.x12] s6 u6 := SymState.regsPreserved rfl s6 _
  have hf6 : fetch im u6 = some (.base (.JAL .x1 2096740#21)) := by
    rw [CodeAt.fetch_at hcB 23 0xe65ff0ef#32 rfl u6 hu6_pc]; rfl
  have hj6 := step_jal hf6
  let v6 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 2096740#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, _, _, _, _, hs7_row, hs7_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 2096740#21 = 0x2fc8#64
          rw [hu6_pc]; decide)
      ((hu6_pres .x10 (by decide)).trans hs6_10)
      ((hu6_pres .x11 (by decide)).trans hs6_11)
      rfl ((hu6_pres .x13 (by decide)).trans hs6_13)
      ((hu6_pres .x14 (by decide)).trans hs6_14)
      ((hu6_pres .x15 (by decide)).trans hs6_15)
      (fun i hi => (hu6_m _).trans (hs6_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs7_pc' : s7.pc = pcB + W 96 := by
    rw [hs7_pc]; change (u6.pc + 4#64) &&& ~~~1#64 = pcB + W 96
    rw [hu6_pc, BitVec.add_assoc]; exact hret_eq 96 (by decide)
  have hs7_20 : s7.getReg .x20 = s.getReg .x1 :=
    (hs7_pres .x20 (by decide)).trans ((hu6_pres .x20 (by decide)).trans hs6_20)
  have hs7_m_s4 : MemEqOutside [(0xff8e30, 0xffcf70)] s4 s7 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu5_m q).trans ((hs5_m q hq).trans (hu4_m q)))
      (fun q hq => (hu6_m q).trans (hs6_m q hq)) (by decide) (by decide)) hs7_m (by decide) (by decide)
  have hs7_m_s : MemEqOutside [(0xff4a40, 0xffcf70)] s s7 :=
    mem_trans_single (mem_trans_single hs2_m_s hs4_m_s2 (by decide) (by decide)) hs7_m_s4 (by decide) (by decide)
  have hs7_m_s5 : MemEqOutside [(0xffb3b0, 0xffcf70)] s5 s7 :=
    mem_trans_single (fun q hq => (hu6_m q).trans ((hs6_m q hq).trans (hu5_m q))) hs7_m (by decide) (by decide)
  have hs7_dp54 : DataAt (dpBytes 54 1 11) 0xff8e30 s7 :=
    dpPack_54_data
      (fun r hr => (hs5_rows r hr).keep hs7_m_s5 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs6_row.keep (fun q hq => (hs7_m q hq).trans (hu6_m q)) (by decide) (.inl (by decide))) hs7_row
  have hs7_tables : DataAt DpBoot.tables 0xff4a40 s7 := by
    unfold DpBoot.tables
    have h43 : DataAt (dpBytes 43 0 11) 0xff4a40 s7 :=
      keep_data hs2_dp43 (fun a _ hi => (hs7_m_s4 a (by simp; rw [DpBoot.plain_bytes] at hi; omega)).trans
        (hs4_m_s2 a (by simp; rw [DpBoot.plain_bytes] at hi; omega))) (by rw [DpBoot.plain_bytes]; decide)
    have hmid : DataAt DpBoot.middle 0xff7b28 s7 :=
      keep_data hs4_mid (fun a _ hi => hs7_m_s4 a (by simp; rw [DpBoot.middle_bytes] at hi; omega))
        (by rw [DpBoot.middle_bytes]; decide)
    exact joinData (joinData h43 hmid (by rw [DpBoot.plain_bytes]) (by rw [DpBoot.plain_bytes]))
      hs7_dp54 (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
      (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
  have hs7_dp54_r8 : ∀ r ≤ 8, HalfRow s7 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r) :=
    fun r hr => (hs5_rows r (by omega)).keep hs7_m_s5 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide))
  -- Step 7: ba7 (4w) + jal dpChain (PD p=0 rows 0..9: w=54, p=0, W0=53, cnt=7, dst=0xfea4e0)
  have hr7a := symRun_reloc ba7Blk rfl (CodeAt.sub hcB 24 4 (by decide)) s7 hs7_pc' trivial
  let u7 := ba7Blk.res.st.toState s7 (ba7Blk.res.pc.eval s7 + ((pcB + W 96) - 0x1000#64))
  have hu7_pc : u7.pc = pcB + W 112 := by
    exact rel_pc pcB 24 4
  have hu7_m : ∀ q, u7.getMem q = s7.getMem q := SymState.memEq_of_nil rfl s7 _
  have hu7_pres : RegsPreserved [.x11, .x12, .x18] s7 u7 := SymState.regsPreserved rfl s7 _
  have hf7 : fetch im u7 = some (.base (.JAL .x1 2095552#21)) := by
    rw [CodeAt.fetch_at hcB 28 0x9c1ff0ef#32 rfl u7 hu7_pc]; rfl
  have hj7 := step_jal hf7
  let v7 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 2095552#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain2_run hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      (by decide) (by decide) (by decide) (by decide) (fun j _ => by unfold widthAt; rfl)
      (by change u7.pc + signExtend21 2095552#21 = 0x2b38#64
          rw [hu7_pc]; decide)
      rfl rfl rfl (by decide) (by decide)
  have hs8_pc' : s8.pc = pcB + W 116 := by
    rw [hs8_pc]; change (u7.pc + 4#64) &&& ~~~1#64 = pcB + W 116
    rw [hu7_pc, BitVec.add_assoc]; exact hret_eq 116 (by decide)
  have hs8_20 : s8.getReg .x20 = s.getReg .x1 :=
    (hs8_pres .x20 (by decide)).trans ((hu7_pres .x20 (by decide)).trans hs7_20)
  -- Step 8: ba8 (1w) + jal dpRow (PD p=0 row 10: S = 439)
  have hr8a := symRun_reloc ba8Blk rfl (CodeAt.sub hcB 29 1 (by decide)) s8 hs8_pc' trivial
  let u8 := ba8Blk.res.st.toState s8 (ba8Blk.res.pc.eval s8 + ((pcB + W 116) - 0x1000#64))
  have hu8_pc : u8.pc = pcB + W 120 := by
    exact rel_pc pcB 29 1
  have hu8_m : ∀ q, u8.getMem q = s8.getMem q := SymState.memEq_of_nil rfl s8 _
  have hu8_pres : RegsPreserved [.x15] s8 u8 := SymState.regsPreserved rfl s8 _
  have hf8 : fetch im u8 = some (.base (.JAL .x1 2096712#21)) := by
    rw [CodeAt.fetch_at hcB 30 0xe49ff0ef#32 rfl u8 hu8_pc]; rfl
  have hj8 := step_jal hf8
  let v8 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 2096712#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 2096712#21 = 0x2fc8#64
          rw [hu8_pc]; decide)
      ((hu8_pres .x10 (by decide)).trans hs8_10)
      ((hu8_pres .x11 (by decide)).trans hs8_11)
      ((hu8_pres .x12 (by decide)).trans hs8_12)
      ((hu8_pres .x13 (by decide)).trans hs8_13)
      ((hu8_pres .x14 (by decide)).trans hs8_14) rfl
      (fun i hi => (hu8_m _).trans (hs8_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs9_pc' : s9.pc = pcB + W 124 := by
    rw [hs9_pc]; change (u8.pc + 4#64) &&& ~~~1#64 = pcB + W 124
    rw [hu8_pc, BitVec.add_assoc]; exact hret_eq 124 (by decide)
  have hs9_20 : s9.getReg .x20 = s.getReg .x1 :=
    (hs9_pres .x20 (by decide)).trans ((hu8_pres .x20 (by decide)).trans hs8_20)
  -- Step 9: ba9 (1w) + jal dpRow (PD p=0 row 11: S = 449)
  have hr9a := symRun_reloc ba9Blk rfl (CodeAt.sub hcB 31 1 (by decide)) s9 hs9_pc' trivial
  let u9 := ba9Blk.res.st.toState s9 (ba9Blk.res.pc.eval s9 + ((pcB + W 124) - 0x1000#64))
  have hu9_pc : u9.pc = pcB + W 128 := by
    exact rel_pc pcB 31 1
  have hu9_m : ∀ q, u9.getMem q = s9.getMem q := SymState.memEq_of_nil rfl s9 _
  have hu9_pres : RegsPreserved [.x15] s9 u9 := SymState.regsPreserved rfl s9 _
  have hf9 : fetch im u9 = some (.base (.JAL .x1 2096704#21)) := by
    rw [CodeAt.fetch_at hcB 32 0xe41ff0ef#32 rfl u9 hu9_pc]; rfl
  have hj9 := step_jal hf9
  let v9 := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 2096704#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, hs10_11, _, _, _, _, hs10_row, hs10_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 2096704#21 = 0x2fc8#64
          rw [hu9_pc]; decide)
      ((hu9_pres .x10 (by decide)).trans hs9_10)
      ((hu9_pres .x11 (by decide)).trans hs9_11)
      ((hu9_pres .x12 (by decide)).trans hs9_12)
      ((hu9_pres .x13 (by decide)).trans hs9_13)
      ((hu9_pres .x14 (by decide)).trans hs9_14) rfl
      (fun i hi => (hu9_m _).trans (hs9_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs10_pc' : s10.pc = pcB + W 132 := by
    rw [hs10_pc]; change (u9.pc + 4#64) &&& ~~~1#64 = pcB + W 132
    rw [hu9_pc, BitVec.add_assoc]; exact hret_eq 132 (by decide)
  have hs10_20 : s10.getReg .x20 = s.getReg .x1 :=
    (hs10_pres .x20 (by decide)).trans ((hu9_pres .x20 (by decide)).trans hs9_20)
  have hs10_m_s7 : MemEqOutside [(0xfea4e0, 0xfee580)] s7 s10 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu8_m q).trans ((hs8_m q hq).trans (hu7_m q)))
      (fun q hq => (hu9_m q).trans (hs9_m q hq)) (by decide) (by decide)) hs10_m (by decide) (by decide)
  have hs10_m_s8 : MemEqOutside [(0xfec9c0, 0xfee580)] s8 s10 :=
    mem_trans_single (fun q hq => (hu9_m q).trans ((hs9_m q hq).trans (hu8_m q))) hs10_m (by decide) (by decide)
  have hs10_spec0 : DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 s10 :=
    dataAt_pd_spec0
      (fun r hr => (hs8_rows r hr).keep hs10_m_s8 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs9_row.keep (fun q hq => (hs10_m q hq).trans (hu9_m q)) (by decide) (.inl (by decide))) hs10_row
  -- Step 10: ba10 (3w) + jal copyWords (copy 961 words from 0xff8e30 to 0xfee580 = PD p=8 rows 0..8)
  have hr10a := symRun_reloc ba10Blk rfl (CodeAt.sub hcB 33 3 (by decide)) s10 hs10_pc' trivial
  let u10 := ba10Blk.res.st.toState s10 (ba10Blk.res.pc.eval s10 + ((pcB + W 132) - 0x1000#64))
  have hu10_pc : u10.pc = pcB + W 144 := by
    exact rel_pc pcB 33 3
  have hu10_m : ∀ q, u10.getMem q = s10.getMem q := SymState.memEq_of_nil rfl s10 _
  have hu10_pres : RegsPreserved [.x10, .x12] s10 u10 := SymState.regsPreserved rfl s10 _
  have hf10 : fetch im u10 = some (.base (.JAL .x1 2092552#21)) := by
    rw [CodeAt.fetch_at hcB 36 0xe09fe0ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2092552#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, _, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 2092552#21 = 0x1fa0#64
          rw [hu10_pc]; decide)
      rfl ((hu10_pres .x11 (by decide)).trans hs10_11) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hs11_pc' : s11.pc = pcB + W 148 := by
    rw [hs11_pc]; change (u10.pc + 4#64) &&& ~~~1#64 = pcB + W 148
    rw [hu10_pc, BitVec.add_assoc]; exact hret_eq 148 (by decide)
  have hs11_20 : s11.getReg .x20 = s.getReg .x1 :=
    (hs11_pres .x20 (by decide)).trans ((hu10_pres .x20 (by decide)).trans hs10_20)
  have hs11_p8_rows : ∀ r ≤ 8, HalfRow s11 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r) := by
    intro r hr i hi
    have hidx : chainStart 54 r + i < 961 := by
      have : chainStart 54 r + chainSpan 54 r ≤ 961 := by interval_cases r <;> decide
      omega
    have hread := hs11_cp (chainStart 54 r + i) hidx
    rw [show 0xfee580 + 8 * (chainStart 54 r + i) = 0xfee580 + 8 * chainStart 54 r + 8 * i by omega,
      show 0xff8e30 + 8 * (chainStart 54 r + i) = 0xff8e30 + 8 * chainStart 54 r + 8 * i by omega] at hread
    rw [hread, jal_getMem, hu10_m, read_away hs10_m_s7 (by omega) (.inr (by omega)), ← count_54_eq hr]
    exact hs7_dp54_r8 r hr i hi
  have hs11_spec1a : DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 s11 :=
    dataAt_pd_spec1a hs11_p8_rows
  -- Step 11: ba11 (5w) + jal dpRow (PD p=8 row 9, S=396: src = 0xff0388 - 1704 = 0xfefce0, dst = 0xff0388)
  have hr11a := symRun_reloc ba11Blk rfl (CodeAt.sub hcB 37 5 (by decide)) s11 hs11_pc' trivial
  let u11 := ba11Blk.res.st.toState s11 (ba11Blk.res.pc.eval s11 + ((pcB + W 148) - 0x1000#64))
  have hu11_pc : u11.pc = pcB + W 168 := by
    exact rel_pc pcB 37 5
  have hu11_m : ∀ q, u11.getMem q = s11.getMem q := SymState.memEq_of_nil rfl s11 _
  have hu11_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s11 u11 := SymState.regsPreserved rfl s11 _
  have hu11_10 : u11.getReg .x10 = W 0xfefce0 := by
    simp only [u11, SymState.toState_getReg, ba11Blk.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hf11 : fetch im u11 = some (.base (.JAL .x1 2096664#21)) := by
    rw [CodeAt.fetch_at hcB 42 0xe19ff0ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 2096664#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, _, _, _, _, hs12_row, hs12_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 2096664#21 = 0x2fc8#64
          rw [hu11_pc]; decide)
      hu11_10 ((hu11_pres .x11 (by decide)).trans hs11_11) rfl rfl rfl rfl
      (fun i hi => (hu11_m _).trans (hs11_p8_rows 8 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs12_pc' : s12.pc = pcB + W 172 := by
    rw [hs12_pc]; change (u11.pc + 4#64) &&& ~~~1#64 = pcB + W 172
    rw [hu11_pc, BitVec.add_assoc]; exact hret_eq 172 (by decide)
  have hs12_20 : s12.getReg .x20 = s.getReg .x1 :=
    (hs12_pres .x20 (by decide)).trans ((hu11_pres .x20 (by decide)).trans hs11_20)
  -- Step 12: ba12 (2w) + jal copyWords (copy 239 words from 0xff0388 to 0xff0fe8, saving 0xff0388 in s5=.x21)
  have hr12a := symRun_reloc ba12Blk rfl (CodeAt.sub hcB 43 2 (by decide)) s12 hs12_pc' trivial
  let u12 := ba12Blk.res.st.toState s12 (ba12Blk.res.pc.eval s12 + ((pcB + W 172) - 0x1000#64))
  have hu12_pc : u12.pc = pcB + W 180 := by
    exact rel_pc pcB 43 2
  have hu12_m : ∀ q, u12.getMem q = s12.getMem q := SymState.memEq_of_nil rfl s12 _
  have hu12_pres : RegsPreserved [.x12, .x21] s12 u12 := SymState.regsPreserved rfl s12 _
  have hu12_21 : u12.getReg .x21 = W 0xff0388 := by
    simp only [u12, SymState.toState_getReg, ba12Blk.res, RegFile.get, E.eval, hs12_10]
  have hf12 : fetch im u12 = some (.base (.JAL .x1 2092516#21)) := by
    rw [CodeAt.fetch_at hcB 45 0xde5fe0ef#32 rfl u12 hu12_pc]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2092516#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, _, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 2092516#21 = 0x1fa0#64
          rw [hu12_pc]; decide)
      ((hu12_pres .x10 (by decide)).trans hs12_10)
      ((hu12_pres .x11 (by decide)).trans hs12_11) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs13_pc' : s13.pc = pcB + W 184 := by
    rw [hs13_pc]; change (u12.pc + 4#64) &&& ~~~1#64 = pcB + W 184
    rw [hu12_pc, BitVec.add_assoc]; exact hret_eq 184 (by decide)
  have hs13_20 : s13.getReg .x20 = s.getReg .x1 :=
    (hs13_pres .x20 (by decide)).trans ((hu12_pres .x20 (by decide)).trans hs12_20)
  have hs13_21 : s13.getReg .x21 = W 0xff0388 := (hs13_pres .x21 (by decide)).trans hu12_21
  have hs13_row9b : HalfRow s13 54 8 9 0xff0fe8 239 := fun i hi =>
    (hs13_cp i hi).trans ((hu12_m _).trans (hs12_row i (by omega)))
  -- Step 13: ba13 (5w) + jal dpRow (PD p=8 row 10, S=449: src = 0xff0388, dst = 0xff1760)
  have hr13a := symRun_reloc ba13Blk rfl (CodeAt.sub hcB 46 5 (by decide)) s13 hs13_pc' trivial
  let u13 := ba13Blk.res.st.toState s13 (ba13Blk.res.pc.eval s13 + ((pcB + W 184) - 0x1000#64))
  have hu13_pc : u13.pc = pcB + W 204 := by
    exact rel_pc pcB 46 5
  have hu13_m : ∀ q, u13.getMem q = s13.getMem q := SymState.memEq_of_nil rfl s13 _
  have hu13_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s13 u13 := SymState.regsPreserved rfl s13 _
  have hu13_10 : u13.getReg .x10 = W 0xff0388 := by
    simp only [u13, SymState.toState_getReg, ba13Blk.res, RegFile.get, E.eval, hs13_21]
  have hf13 : fetch im u13 = some (.base (.JAL .x1 2096628#21)) := by
    rw [CodeAt.fetch_at hcB 51 0xdf5ff0ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 2096628#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, _, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 2096628#21 = 0x2fc8#64
          rw [hu13_pc]; decide)
      hu13_10 ((hu13_pres .x11 (by decide)).trans hs13_11) rfl rfl rfl rfl
      (fun i hi => (hu13_m _).trans ((read_away hs13_m (by omega) (.inl (by omega))).trans ((hu12_m _).trans (hs12_row i hi))))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs14_pc' : s14.pc = pcB + W 208 := by
    rw [hs14_pc]; change (u13.pc + 4#64) &&& ~~~1#64 = pcB + W 208
    rw [hu13_pc, BitVec.add_assoc]; exact hret_eq 208 (by decide)
  have hs14_20 : s14.getReg .x20 = s.getReg .x1 :=
    (hs14_pres .x20 (by decide)).trans ((hu13_pres .x20 (by decide)).trans hs13_20)
  -- Final return: jalr x0, x20, 0 (word 52)
  have hfRet : fetch im s14 = some (.base (.JALR .x0 .x20 0#12)) := by
    rw [CodeAt.fetch_at hcB 52 0x000a0067#32 rfl s14 hs14_pc']; rfl
  have hrRet := step_jalr0 hfRet
  let t := s14.setPC (s14.getReg .x20 &&& ~~~1#64)
  have hm_pd : MemEqOutside [(0xfea4e0, 0xff2568)] s7 t := by
    have m1 : MemEqOutside [(0xfea4e0, 0xff0388)] s7 s11 :=
      mem_trans_single hs10_m_s7 (fun q hq => (hs11_m q hq).trans (hu10_m q)) (by decide) (by decide)
    have m2 : MemEqOutside [(0xff0388, 0xff1760)] s11 s13 :=
      mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
        (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide)
    have m3 : MemEqOutside [(0xff1760, 0xff2568)] s13 t :=
      fun q hq => (hs14_m q hq).trans (hu13_m q)
    exact mem_trans_single (mem_trans_single m1 m2 (by decide) (by decide)) m3 (by decide) (by decide)
  have hm_s10_t : MemEqOutside [(0xfee580, 0xff2568)] s10 t :=
    mem_trans_single (fun q hq => (hs11_m q hq).trans (hu10_m q))
      (mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
        (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide))
        (fun q hq => (hs14_m q hq).trans (hu13_m q)) (by decide) (by decide)) (by decide) (by decide)
  have hm_s11_t : MemEqOutside [(0xff0388, 0xff2568)] s11 t :=
    mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
      (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide))
      (fun q hq => (hs14_m q hq).trans (hu13_m q)) (by decide) (by decide)
  have hm_s12_t : MemEqOutside [(0xff0fe8, 0xff2568)] s12 t :=
    mem_trans_single (fun q hq => (hs13_m q hq).trans (hu12_m q))
      (fun q hq => (hs14_m q hq).trans (hu13_m q)) (by decide) (by decide)
  have ht_tables : DataAt DpBoot.tables 0xff4a40 t :=
    keep_data hs7_tables (fun a lo _ => hm_pd a (by simp; omega)) (by rw [DpBoot.table_bytes]; decide)
  have ht_block : DataAt PairedDisk.block 0xfea4e0 t := by
    rw [pd_spec_split]
    have hsp0 : DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t :=
      keep_data hs10_spec0 (fun a _ hi => hm_s10_t a (by simp; rw [PairedDisk.chunk_len] at hi; simp [PairedDisk.size, PairedDisk.spec] at hi; omega))
        (by rw [PairedDisk.chunk_len]; decide)
    have hsp1a : DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t :=
      keep_data hs11_spec1a (fun a _ hi => hm_s11_t a (by simp; rw [PairedDisk.chunk_len] at hi; simp [PairedDisk.size, PairedDisk.spec] at hi; omega))
        (by rw [PairedDisk.chunk_len]; decide)
    have h9a : DataAt (PairedDisk.chunk (8, 9, 396)) 0xff0388 t :=
      dataAt_pd_chunk (hs12_row.keep hm_s12_t (by decide) (.inl (by decide)))
        (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
    have h9b : DataAt (PairedDisk.chunk (8, 9, 239)) 0xff0fe8 t :=
      dataAt_pd_chunk (hs13_row9b.keep (fun q hq => (hs14_m q hq).trans (hu13_m q)) (by decide) (.inl (by decide)))
        (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
    have h10b : DataAt (PairedDisk.chunk (8, 10, 449)) 0xff1760 t :=
      dataAt_pd_chunk hs14_row (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
    have l0 : ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk).length = 16544 := by rw [PairedDisk.chunk_len]; decide
    have l1a : (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk).length = 7688 := by rw [PairedDisk.chunk_len]; decide
    have l9a : (PairedDisk.chunk (8, 9, 396)).length = 3168 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have l9b : (PairedDisk.chunk (8, 9, 239)).length = 1912 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    exact joinData (joinData (joinData (joinData hsp0 hsp1a (by rw [l0]) (by rw [l0]))
      h9a (by rw [List.length_append, l0, l1a]) (by rw [List.length_append, l0, l1a]))
      h9b (by rw [List.length_append, List.length_append, l0, l1a, l9a]) (by rw [List.length_append, List.length_append, l0, l1a, l9a]))
      h10b (by rw [List.length_append, List.length_append, List.length_append, l0, l1a, l9a, l9b])
      (by rw [List.length_append, List.length_append, List.length_append, l0, l1a, l9a, l9b])
  have hsteps : Steps im s 58361 58361 t := by
    have hchain := hr0 |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2
      |>.trans hr2a |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
      |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hr5a |>.trans hj5 |>.trans hr6
      |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hr7a |>.trans hj7 |>.trans hr8
      |>.trans hr8a |>.trans hj8 |>.trans hr9 |>.trans hr9a |>.trans hj9 |>.trans hr10
      |>.trans hr10a |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12
      |>.trans hr12a |>.trans hj12 |>.trans hr13 |>.trans hr13a |>.trans hj13 |>.trans hr14
      |>.trans hrRet
    exact Steps.of_eq hchain (by decide) (by decide)
  exact ⟨t, hsteps, by change s14.getReg .x20 &&& ~~~1#64 = _; rw [hs14_20], ht_tables, ht_block, mem_trans_two hs7_m_s hm_pd⟩

/-! ### 7. Shared `foldGlue` + `vfMain` + `verifyBoot_core` -/


private theorem fold_bytes_eq :
    DpBoot.folds = paddedFoldTable (Survive.Fold91.row91 1) ++ paddedFoldTable (Survive.Fold91.row91 0) := by
  have h0 : dataSections.getD 0 (0, []) = (RO_FOLD_ODD, paddedFoldTable (Survive.Fold91.row91 1)) :=
    Survive.foldTable_link 1
  have h1 : dataSections.getD 1 (0, []) = (RO_FOLD_EVEN, paddedFoldTable (Survive.Fold91.row91 0)) :=
    Survive.foldTable_link 0
  unfold DpBoot.folds
  have ht : dataSections.take 2 = [dataSections.getD 0 (0, []), dataSections.getD 1 (0, [])] := rfl
  rw [ht, h0, h1]
  simp

private theorem descOdd_halves2 : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndRleBytes2.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel
private theorem descEven_halves2 : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndRleBytes2.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel
private theorem poolRle_halves2 : ∀ i < 89,
    (extractHalfword (bytesToWordLE ((descAndRleBytes2.drop (8 * ((18 + i) / 4))).take 8)) ((18 + i) % 4)).toNat =
      poolRleHws.getD i 0 := by decide +kernel

private theorem vfDisk_slices2 {s : MachineState} (h : DataAt vfDiskPacked2 0xfffc00 s) :
    DataAt PairedDisk.metadata 0xfffc00 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffc20 s ∧
    DataAt descAndRleBytes2 0xfffc50 s ∧
    DataAt RankVf.vsgCompact 0xfffd28 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPacked2 = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      (descAndRleBytes2 ++ RankVf.vsgCompact)) := by
    simp only [vfDiskPacked2, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := DpBoot.split_data (b := 0xfffc20) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, r2⟩ := DpBoot.split_data (b := 0xfffc50) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  obtain ⟨hdr, hsg⟩ := DpBoot.split_data (b := 0xfffd28) r2 (by rw [descAndRleBytes2_len]) (by rw [descAndRleBytes2_len])
  exact ⟨hmeta, hlc, hdr, hsg⟩

private theorem dataAt_zeros {s : MachineState} {base n : Nat}
    (h8 : n % 8 = 0) (hz : ∀ i, 8 * i < n → s.getMem (W (base + 8 * i)) = 0#64) :
    DataAt (List.replicate n (0#8)) base s := by
  intro i hi
  rw [List.length_replicate] at hi
  have htake : ((List.replicate n (0#8)).drop (8 * i)).take 8 = List.replicate 8 (0#8) := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  rw [htake, show bytesToWordLE (List.replicate 8 (0#8)) = 0#64 from rfl]
  exact hz i hi

private theorem dataAt_copy_eq {s t : MachineState} {xs : List Byte} {src dst : Nat}
    (hsrc : DataAt xs src s) (h8 : xs.length % 8 = 0)
    (hcp : ∀ i < xs.length / 8, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) :
    DataAt xs dst t := by
  intro i hi
  exact (hcp i (by omega)).trans (hsrc i hi)

private theorem wrote_mem_outside {s t : MachineState} {base : Nat} {cs : List Nat}
    (hw : FoldGen.Wrote s t base cs) (hb8 : base % 8 = 0) :
    MemEqOutside [(base, base + 8 * ((4 * cs.length + 7) / 8))] s t := by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact hw.keys q (by rcases hq with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])

private theorem fold_odd_len : (paddedFoldTable (Survive.Fold91.row91 1)).length = 1552 := by
  rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length,
    FoldGen.tabCells_length _ _ _ (by decide)]; rfl
private theorem pd_meta_len : PairedDisk.metadata.length = 32 := rfl
private theorem pd_lc_len : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := rfl

private theorem fold_odd_dataV {s t : MachineState}
    (hw : FoldGen.Wrote s t 0xff3c90 (FoldGen.descOdd.flatMap (FoldGen.rowCells 7 43)))
    (hz : s.getMem (W 0xff4298) = 0#64) :
    DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 t := by
  rw [← FoldGen.tabWords_odd1]
  apply FoldGen.dataAt_of_cells (hb := by decide)
    (hz := by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  intro g hg
  have hlen : (FoldGen.descOdd.flatMap (FoldGen.rowCells 7 43)).length = 387 := by
    rw [FoldGenVf.rows_length 7 43 _ (by decide)]; rfl
  rw [FoldGen.tabCells, List.length_append, hlen, List.length_singleton] at hg
  by_cases hg387 : g < 387
  · rw [FoldGen.tabCells, List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
      List.getElem_append_left (by rw [hlen]; exact hg387)]
    simpa only [List.getD_eq_getElem _ _ (by rw [hlen]; exact hg387)] using hw.cells g (by rw [hlen]; exact hg387)
  · obtain rfl : g = 387 := by omega
    have hrhs : (FoldGen.tabCells 7 43 FoldGen.descOdd).getD 387 0 = 0 := by
      rw [FoldGen.tabCells, List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; decide),
        List.getElem_append_right (by rw [hlen]; try decide)]
      simp [hlen]
    rw [hrhs]
    change FoldGen.w32 t 0xff429c = 0
    have hout := hw.out 0xff429c (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))
    rw [hout]
    unfold FoldGen.w32 MachineState.getWord32
    have ha : alignToDword (W 0xff429c) = W 0xff4298 := by decide
    change (extractWord32 (s.getMem (alignToDword (W 0xff429c))) _).toNat = 0
    rw [ha, hz]; rfl

private theorem fold_even_dataV {s t : MachineState}
    (hw : FoldGen.Wrote s t 0xff42a0 (FoldGen.descEven.flatMap (FoldGen.rowCells 6 54)))
    (hz : s.getMem (W 0xff4a38) = 0#64) :
    DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 t := by
  rw [← FoldGen.tabWords_even]
  apply FoldGen.dataAt_of_cells (hb := by decide)
    (hz := by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  intro g hg
  have hlen : (FoldGen.descEven.flatMap (FoldGen.rowCells 6 54)).length = 486 := by
    rw [FoldGenVf.rows_length 6 54 _ (by decide)]; rfl
  have htc : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  rw [List.length_append, htc, List.length_singleton] at hg
  by_cases hg486 : g < 486
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; omega),
      List.getElem_append_left (by rw [htc]; omega)]
    simp only [FoldGen.tabCells]
    rw [List.getElem_append_left (by rw [hlen]; exact hg486)]
    simpa only [List.getD_eq_getElem _ _ (by rw [hlen]; exact hg486)] using hw.cells g (by rw [hlen]; exact hg486)
  · rcases (show g = 486 ∨ g = 487 by omega) with rfl | rfl
    · have hrhs : (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD 486 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; decide),
          List.getElem_append_left (by rw [htc]; decide)]
        simp only [FoldGen.tabCells]
        rw [List.getElem_append_right (by rw [hlen]; try decide)]
        simp [hlen]
      rw [hrhs]
      change FoldGen.w32 t 0xff4a38 = 0
      have hout := hw.out 0xff4a38 (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))
      rw [hout]
      unfold FoldGen.w32 MachineState.getWord32
      have ha : alignToDword (W 0xff4a38) = W 0xff4a38 := by decide
      change (extractWord32 (s.getMem (alignToDword (W 0xff4a38))) _).toNat = 0
      rw [ha, hz]; rfl
    · have hrhs : (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD 487 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; decide),
          List.getElem_append_right (by rw [htc]; try decide)]
        simp [htc]
      rw [hrhs]
      change FoldGen.w32 t 0xff4a3c = 0
      have hout := hw.out 0xff4a3c (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))
      rw [hout]
      unfold FoldGen.w32 MachineState.getWord32
      have ha : alignToDword (W 0xff4a3c) = W 0xff4a38 := by decide
      change (extractWord32 (s.getMem (alignToDword (W 0xff4a3c))) _).toNat = 0
      rw [ha, hz]; rfl

private abbrev fg0Code2 : List (BitVec 32) := vfFoldGlueCode2.take 7
private abbrev fg1Code2 : List (BitVec 32) := (vfFoldGlueCode2.drop 8).take 3
private abbrev vm0Code2 : List (BitVec 32) := vfMainCode2.take 5
private abbrev vm1Code2 : List (BitVec 32) := (vfMainCode2.drop 6).take 3
private abbrev vm2Code2 : List (BitVec 32) := (vfMainCode2.drop 10).take 4
private abbrev vm3Code2 : List (BitVec 32) := (vfMainCode2.drop 16).take 4
shrincs_block fg0Blk2    := symRun {} fg0Code2    0x2574#64 7
shrincs_block fg1Blk2    := symRun {} fg1Code2    0x2594#64 3
shrincs_block vm0Blk2    := symRun {} vm0Code2    0x2ae0#64 5
shrincs_block vm1Blk2    := symRun {} vm1Code2    0x2af8#64 3
shrincs_block vm2Blk2    := symRun {} vm2Code2    0x2b08#64 4
shrincs_block vm3Blk2    := symRun {} vm3Code2    0x2b20#64 4
shrincs_block vfExitBlk2 := symRun {} vfExitCode2 0x27a4#64 4

theorem verifyBoot_core2 {im : Image}
    (hcFG : CodeAt im 0x2574#64 vfFoldGlueCode2)
    (hcFT : CodeAt im 0x2a44#64 FoldGenVf.tabCodeV)
    (hcPR : CodeAt im 0x25a8#64 poolRleCode)
    (hcVM : CodeAt im 0x2ae0#64 vfMainCode2)
    (hcCopy : CodeAt im 0x1fa0#64 copyWordsCode)
    (hcRow : CodeAt im 0x2fc8#64 dpRowCode)
    (hcChain : CodeAt im 0x2b38#64 dpChainCode2)
    (hcB : CodeAt im 0x3108#64 buildAllDpCode2)
    (hcVsg : CodeAt im 0x2ba0#64 RankVf.vsgCode)
    (hcM : CodeAt im 0x1e94#64 RankVf.Tail.vmidCode)
    (hcE : CodeAt im 0x20a8#64 RankVf.Tail.vendCode)
    (hcEa : CodeAt im 0x2838#64 RankVf.Tail.vearlyCode)
    (hcLa : CodeAt im 0x2aa8#64 RankVf.Tail.vlateCode)
    (hcH : CodeAt im 0x1078#64 RankVf.Tail.headH)
    (hcA : CodeAt im 0x1b98#64 RankVf.Tail.patchA)
    (hcB' : CodeAt im 0x1410#64 RankVf.Tail.patchB)
    (hcRJ : CodeAt im 0x20c4#64 [0x6e00006f#32])
    (hcEX : CodeAt im 0x27a4#64 vfExitCode2)
    {s : MachineState} (hpc : s.pc = 0x2574#64) (hsp : s.getReg .x2 = W 0xfffc00)
    (hdisk : DataAt vfDiskPacked2 0xfffc00 s)
    (hzero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffbc0 → s.getMem a = 0#64) :
    ∃ t, Steps im s 99019 104149 t ∧ t.pc = Survive.VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = W STACK_TOP ∧
      DataAt verifyData 0xff3c90 t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDisk_slices2 hdisk
  let u0 := s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := fun _ => rfl
  have hu0_2 : u0.getReg .x2 = W 0xfffc00 := hsp
  have hrFG0 := symRun_sound fg0Blk2 (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 hpc trivial
  let u1 := fg0Blk2.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2 : u1.getReg .x2 + 48#64 = W 0xfffc50 := by
    change (u0.getReg .x2 + 0x20#64) + 48#64 = _; rw [hu0_2]; decide
  have hfF1 : fetch im u1 = some (.base (.JAL .x1 1204#21)) := by
    rw [CodeAt.fetch_at hcFG 7 0x4b4000ef#32 rfl u1 rfl]; rfl
  have hjF1 := step_jal hfF1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1204#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xfffc50 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have hm1 : v1.getHalfword (W (0xfffc50 + 2 * i)) = s.getHalfword (W (0xfffc50 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, FoldGen.half_of_dataAt hdr (by decide) (by rw [descAndRleBytes2_len]; decide) i (by rw [descAndRleBytes2_len]; omega),
      descOdd_halves2 i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGenVf.tab_runV hcFT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffc50) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v1 (jal_pc_eq 0x2590#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hu1_2)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x2594#64 := jal_ret_eq hsF1_pc (by decide) 0x2590#64 rfl (by decide)
  have hsF1_m : MemEqOutside [(0xff3c90, 0xff42a0)] s sF1 := by
    have h := wrote_mem_outside hsF1_w (by decide)
    rw [FoldGenVf.rows_length 7 43 _ (by decide)] at h
    exact fun q hq => (h q hq).trans ((jal_getMem).trans (hu1_m q))
  have hsF1_odd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1 :=
    fold_odd_dataV hsF1_w ((jal_getMem).trans ((hu1_m _).trans (hzero _ (by decide) (by decide))))
  have hrFG1 := symRun_sound fg1Blk2 (code_slice hcFG 8 3 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  let u2 := fg1Blk2.res.toState sF1
  have hu2_m : ∀ q, u2.getMem q = sF1.getMem q := SymState.memEq_of_nil rfl sF1 _
  have hu2_10 : u2.getReg .x10 = W 0xff42a0 := by
    change sF1.getReg .x10 + 4#64 = _; rw [hsF1_10]; decide
  have hfF2 : fetch im u2 = some (.base (.JAL .x1 1188#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0x4a4000ef#32 rfl u2 rfl]; rfl
  have hjF2 := step_jal hfF2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 1188#21)
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xfffc62 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have hm2 : v2.getHalfword (W (0xfffc62 + 2 * i)) = s.getHalfword (W (0xfffc62 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [FoldGen.align_toNat (by omega)]; omega)]
    rw [hm2, show 0xfffc62 + 2 * i = 0xfffc50 + 2 * (9 + i) by omega,
      FoldGen.half_of_dataAt hdr (by decide) (by rw [descAndRleBytes2_len]; decide) (9 + i) (by rw [descAndRleBytes2_len]; omega),
      descEven_halves2 i hi]
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, _, _, _⟩ :=
    FoldGenVf.tab_runV hcFT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffc62) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x25a0#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hu2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc' : sF2.pc = 0x25a4#64 := jal_ret_eq hsF2_pc (by decide) 0x25a0#64 rfl (by decide)
  have hfFJ : fetch im sF2 = some (.base (.JAL .x0 1340#21)) := by
    rw [CodeAt.fetch_at hcFG 12 0x53c0006f#32 rfl sF2 hsF2_pc']; rfl
  have hjFJ := step_jal hfFJ
  let sF := (sF2.setReg .x0 (sF2.pc + 4#64)).setPC (sF2.pc + signExtend21 1340#21)
  have hsF_pc : sF.pc = 0x2ae0#64 := jal_pc_eq 0x25a4#64 hsF2_pc' (by decide)
  have hsF_m2 : MemEqOutside [(0xff42a0, 0xff4a40)] sF1 sF := by
    have h := wrote_mem_outside hsF2_w (by decide)
    rw [FoldGenVf.rows_length 6 54 _ (by decide), show FoldGen.descEven.length = 9 from rfl] at h
    exact fun q hq => (jal_getMem).trans ((h q (by simp at hq ⊢; omega)).trans ((jal_getMem).trans (hu2_m q)))
  have hsF_m : MemEqOutside [(0xff3c90, 0xff4a40)] s sF := mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds : DataAt DpBoot.folds 0xff3c90 sF := by
    rw [fold_bytes_eq]
    have hodd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega))
        (by rw [fold_odd_len]; decide)
    have hsF2_even : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF2 :=
      fold_even_dataV hsF2_w ((jal_getMem).trans ((hu2_m _).trans ((hsF1_m _ (by decide)).trans (hzero _ (by decide) (by decide)))))
    have heven : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF :=
      fun i hi => (jal_getMem).trans (hsF2_even i hi)
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  have hrM0 := symRun_sound vm0Blk2 (code_slice hcVM 0 5 (by decide) (by decide) (by decide)) sF hsF_pc trivial
  let m0 := vm0Blk2.res.toState sF
  have hm0_m : ∀ q, m0.getMem q = sF.getMem q := SymState.memEq_of_nil rfl sF _
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 2094252#21)) := by
    rw [CodeAt.fetch_at hcVM 5 0xcacff0ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 2094252#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc00) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x2af4#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x2af8#64 := jal_ret_eq hsM1_pc (by decide) 0x2af4#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := s) hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  have hrM1a := symRun_sound vm1Blk2 (code_slice hcVM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1 := vm1Blk2.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 2094236#21)) := by
    rw [CodeAt.fetch_at hcVM 9 0xc9cff0ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 2094236#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc20) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x2b04#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x2b08#64 := jal_ret_eq hsM2_pc (by decide) 0x2b04#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := s) hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  have hrM2a := symRun_sound vm2Blk2 (code_slice hcVM 10 4 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  let m2 := vm2Blk2.res.toState sM2
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 2095760#21)) := by
    rw [CodeAt.fetch_at hcVM 14 0xa91ff0ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 2095760#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffc74 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffc74 + 2 * i)) = s.getHalfword (W (0xfffc74 + 2 * i)) := by
      unfold MachineState.getHalfword
      have hi' : i < 89 := hi
      have ha_lo : 0xfffc70 ≤ (alignToDword (W (0xfffc74 + 2 * i))).toNat := by
        rw [FoldGen.align_toNat (by omega)]; omega
      rw [jal_getMem, hm2_m, hsM2_m _ (by simp; omega), jal_getMem, hm1_m, hsM1_m _ (by simp; omega),
        jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffc74 + 2 * i = 0xfffc50 + 2 * (18 + i) by omega,
      FoldGen.half_of_dataAt hdr (by decide) (by rw [descAndRleBytes2_len]; decide) (18 + i) (by rw [descAndRleBytes2_len]; have : i < 89 := hi; omega),
      poolRle_halves2 i hi]
  have hm2_10 : m2.getReg .x10 = W 0xfffc74 := by
    change sM2.getReg .x10 + 36#64 = W 0xfffc74
    rw [hsM2_10]; decide
  have hm2_12 : m2.getReg .x12 = W (0xfffc74 + 178) := by
    change sM2.getReg .x10 + 214#64 = W (0xfffc74 + 178)
    rw [hsM2_10]; decide
  obtain ⟨sM3, hrM3, hsM3_pc, _, hsM3_data, hsM3_m⟩ :=
    poolRle_run hcPR (src := 0xfffc74) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x2b18#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact hm2_12)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x2b1c#64 := jal_ret_eq hsM3_pc (by decide) 0x2b18#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 1516#21)) := by
    rw [CodeAt.fetch_at hcVM 15 0x5ec000ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 1516#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    buildAllDp2_run hcCopy hcRow hcChain hcB (s := vM3) (jal_pc_eq 0x2b1c#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x2b20#64 := jal_ret_eq hsM4_pc (by decide) 0x2b1c#64 hsM3_pc' (by decide)
  have hrM3a := symRun_sound vm3Blk2 (code_slice hcVM 16 4 (by decide) (by decide) (by decide)) sM4 hsM4_pc' trivial
  let m3 := vm3Blk2.res.toState sM4
  have hm3_m : ∀ q, m3.getMem q = sM4.getMem q := SymState.memEq_of_nil rfl sM4 _
  have hfM4 : fetch im m3 = some (.base (.JAL .x0 112#21)) := by
    rw [CodeAt.fetch_at hcVM 20 0x0700006f#32 rfl m3 rfl]; rfl
  have hjM4 := step_jal hfM4
  let sM5 := (m3.setReg .x0 (m3.pc + 4#64)).setPC (m3.pc + signExtend21 112#21)
  have hsM5_pc : sM5.pc = 0x2ba0#64 := jal_pc_eq 0x2b30#64 rfl (by decide)
  have hsM4_m_s : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] s sM4 := by
    intro q hq
    have hq1 : q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat := hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2 : q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat := hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM4_m q (by simp; omega)).trans ((jal_getMem).trans ((hsM3_m q (by simp; omega)).trans
      ((jal_getMem).trans ((hm2_m q).trans ((hsM2_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans ((hm0_m q).trans
          (hsF_m q (by simp; omega))))))))))))
  have hsM4_pool : DataAt PairedDisk.pool 0xfe9cc0 sM4 := by
    have hdata : DataAt PairedDisk.dataBytes 0xfe9cc0 sM4 :=
      keep_data hsM3_data (fun a _ hi => (hsM4_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans jal_getMem)
        (by rw [PairedDisk.dataBytes_length]; decide)
    have hmeta' : DataAt PairedDisk.metadata 0xfea4c0 sM4 :=
      keep_data hsM1_meta (fun a _ hi =>
        (hsM4_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans
            ((hm2_m a).trans ((hsM2_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm1_m a))))))))
        (by rw [pd_meta_len]; decide)
    have hlc' : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM4 :=
      keep_data hsM2_lc (fun a _ hi =>
        (hsM4_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm2_m a)))))
        (by rw [pd_lc_len]; decide)
    have hpad : DataAt (List.replicate 984 (0#8)) 0xff2598 sM4 := by
      apply dataAt_zeros (by decide)
      intro i hi
      exact (hsM4_m_s (W (0xff2598 + 8 * i)) (by simp [W]; omega)).trans
        (hzero (W (0xff2598 + 8 * i)) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmt : DataAt (PairedDisk.metadata ++ PairedDisk.block) 0xfea4c0 sM4 :=
      joinData hmeta' hsM4_blk (by rw [pd_meta_len]) (by rw [pd_meta_len])
    have hlc_pad : DataAt ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)) 0xff2568 sM4 :=
      joinData hlc' hpad (by rw [pd_lc_len]) (by rw [pd_lc_len])
    have h12 : DataAt (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) 0xfe9cc0 sM4 :=
      joinData hdata hmt (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hlen12 : (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)).length = 34984 := by
      rw [List.length_append, List.length_append, PairedDisk.dataBytes_length, pd_meta_len, PairedDisk.block_len]
    have hall := joinData h12 hlc_pad (by rw [hlen12]) (by rw [hlen12])
    have hpeq : PairedDisk.pool = (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) ++
        ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)) := by
      simp only [PairedDisk.pool, PairedDisk.tables, List.append_assoc]
    rwa [hpeq]
  have hsM4_folds : DataAt DpBoot.folds 0xff3c90 sM4 :=
    keep_data hsF_folds (fun a lo hi =>
      (hsM4_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
        ((hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
          ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm1_m a).trans
            ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm0_m a)))))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM5_sg : DataAt RankVf.vsgCompact 0xfffd28 sM5 :=
    fun i hi => (jal_getMem).trans ((hm3_m _).trans (hsM4_m_s _ (by
      rw [RankVf.vsgCompact_len] at hi; simp; omega) |>.trans (hsg i hi)))
  have hclean : RankVf.CwGen.Clean sM5 0xffcf80 := by
    intro i _ lo hi
    unfold RankBoot.read MachineState.getWord32
    have hma : (alignToDword (W i)).toNat ≥ 0xffcf80 ∧ (alignToDword (W i)).toNat < 0xfffbc0 := by
      rw [FoldGen.align_toNat (by omega)]; omega
    rw [jal_getMem, hm3_m, hsM4_m_s _ (by simp; omega), hzero _ (by omega) hma.2]
    simp [extractWord32]
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ :=
    RankVf.vsg_install hcVsg hcM hcE hcEa hcLa hcH hcA hcB' rfl hsM5_pc
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      hclean hsM5_sg
  have hfRJ : fetch im sR = some (.base (.JAL .x0 1760#21)) := by
    rw [CodeAt.fetch_at hcRJ 0 0x6e00006f#32 rfl sR hsR_pc]; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 1760#21)
  have hsR'_pc : sR'.pc = 0x27a4#64 := jal_pc_eq 0x20c4#64 hsR_pc (by decide)
  have hrEX := symRun_sound vfExitBlk2 hcEX sR' hsR'_pc trivial
  let t := vfExitBlk2.res.toState sR'
  have ht_m : ∀ q, t.getMem q = sR.getMem q := fun q => (SymState.memEq_of_nil rfl sR' _ q).trans jal_getMem
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq =>
    (ht_m q).trans ((hsR_m q hq).trans ((jal_getMem).trans (hm3_m q)))
  have ht_m_s : MemEqOutside [(0xfe9cc0, 0x1000000)] s t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m_sM4 q (by simp; omega)).trans (hsM4_m_s q (by simp; omega))
  have ht_pool : DataAt PairedDisk.pool 0xfe9cc0 t :=
    keep_data hsM4_pool (fun a _ hi => ht_m_sM4 a (by rw [PairedDisk.pool_len] at hi; simp; omega))
      (by rw [PairedDisk.pool_len]; decide)
  have ht_ro : DataAt verifyData 0xff3c90 t := by
    rw [DpBoot.original]
    have hf : DataAt DpBoot.folds 0xff3c90 t :=
      keep_data hsM4_folds (fun a _ hi => ht_m_sM4 a (by rw [DpBoot.folds_len] at hi; simp; omega))
        (by rw [DpBoot.folds_len]; decide)
    have htb : DataAt DpBoot.tables 0xff4a40 t :=
      keep_data hsM4_tabs (fun a _ hi => ht_m_sM4 a (by rw [DpBoot.table_bytes] at hi; simp; omega))
        (by rw [DpBoot.table_bytes]; decide)
    have hft : DataAt DpBoot.fixedTail 0xffcf70 t := fun i hi => (ht_m _).trans (hsR_tail i hi)
    exact joinData (joinData hf htb (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len]))
      hft (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
  have hsteps : Steps im s 99019 104149 t := by
    have hchain := hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2
      |>.trans hjFJ |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a |>.trans hjM1 |>.trans hrM2
      |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4 |>.trans hrM3a |>.trans hjM4
      |>.trans hrR |>.trans hjRJ |>.trans hrEX
    exact Steps.of_eq hchain
      (by unfold FoldGenVf.tabStepsV; decide)
      (by unfold FoldGenVf.tabCyclesV; decide)
  exact ⟨t, hsteps, rfl, rfl, rfl, ht_ro, ht_pool, ht_m_s⟩

end ShrincsGolfCandidate.S2769.Machine.BootPackVf
