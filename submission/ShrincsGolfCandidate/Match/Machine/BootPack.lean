import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.DpJoin
import ShrincsGolfCandidate.Match.Machine.LzSg
import ShrincsGolfCandidate.Match.Machine.FoldImg
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.BootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open NttBoot Survive WDp
open DpBoot (read_away split_data keep_data data_words)
open FoldGen (Wrote w32 step_lhu step_sw half_of_dataAt dataAt_of_cells pairWords align_toNat)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def vfFoldGlueCode : List (BitVec 32) := [
  0x05010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0x014000ef#32,
  0x03500613#32, 0x00600693#32, 0x008000ef#32, 0xba1ff06f#32]
def poolRleCode : List (BitVec 32) := [
  0x00055283#32, 0x00250513#32, 0x00f2f313#32, 0x0f02f393#32, 0x00439393#32, 0x00736333#32, 0x0082d393#32, 0x00f3fe13#32,
  0x010e1e13#32, 0x01c36333#32, 0x00c2d393#32, 0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfcc512e3#32,
  0x00008067#32]
def vfMainCode : List (BitVec 32) := [
  0x01000537#32, 0xbf050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x698000ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0x688000ef#32, 0x02450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x49c000ef#32, 0x1b0000ef#32,
  0x3e50006f#32]
def vfExitCode : List (BitVec 32) := [
  0x000010b7#32, 0x00808093#32, 0x00fa0137#32, 0xe94ff06f#32]
def copyWordsCode : List (BitVec 32) := [
  0x00361293#32, 0x005582b3#32, 0x00053303#32, 0x0065b023#32, 0x00850513#32, 0x00858593#32, 0xfe5598e3#32, 0x00008067#32]
def dpRowCode : List (BitVec 32) := [
  0x00058813#32, 0x00050293#32, 0x00050313#32, 0x00000393#32, 0x00361e13#32, 0x01c58e33#32, 0x0002be83#32, 0x01d383b3#32,
  0x0075b023#32, 0x00828293#32, 0x00858593#32, 0xffc596e3#32, 0x00068e13#32, 0x00fe4463#32, 0x00078e13#32, 0x003e1e13#32,
  0x01c80e33#32, 0xff8e0f93#32, 0x03f5fe63#32, 0x0002be83#32, 0x00033f03#32, 0x01d38eb3#32, 0x41ee88b3#32, 0x0082be83#32,
  0x00833f03#32, 0x01d883b3#32, 0x41e383b3#32, 0x0115b023#32, 0x0075b423#32, 0x01028293#32, 0x01030313#32, 0x01058593#32,
  0xfdf5e6e3#32, 0x03c58263#32, 0x0002be83#32, 0x00033f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0x00828293#32,
  0x00830313#32, 0x00858593#32, 0x00379893#32, 0x011808b3#32, 0x07158e63#32, 0x40d702b3#32, 0x00329293#32, 0x005502b3#32,
  0x00d60e33#32, 0x00fe4463#32, 0x00078e13#32, 0x003e1e13#32, 0x01c80e33#32, 0x0002be83#32, 0x00033f03#32, 0x01d383b3#32,
  0x41e383b3#32, 0x0075b023#32, 0xff828293#32, 0x00830313#32, 0x00858593#32, 0xffc590e3#32, 0x03158a63#32, 0x40d70333#32,
  0x00331313#32, 0x00650333#32, 0x0002be83#32, 0x00033f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0xff828293#32,
  0xff830313#32, 0x00858593#32, 0xff1590e3#32, 0x00080513#32, 0x00078693#32, 0x00c70733#32, 0xfff70713#32, 0x00008067#32]
def dpChainCode : List (BitVec 32) := [
  0x00008993#32, 0xfff60293#32, 0x0012d293#32, 0x00228293#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0xfff28293#32,
  0xfe029ae3#32, 0x00058513#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0x00130313#32, 0xfe667ae3#32, 0x00060693#32,
  0xfff60713#32, 0x00171713#32, 0x00c707b3#32, 0xfff78793#32, 0x0017d793#32, 0x00178793#32, 0xe69ff0ef#32, 0xfff90913#32,
  0xfe0914e3#32, 0x00098067#32]
def buildAllDpCode : List (BitVec 32) := [
  0x00008a13#32, 0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0xf85ff0ef#32, 0x18f00793#32, 0xe3dff0ef#32,
  0x00ff6537#32, 0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0xe21ff0ef#32, 0x18f00793#32,
  0xe19ff0ef#32, 0x03600613#32, 0x00700913#32, 0xf4dff0ef#32, 0x1bc00793#32, 0xe05ff0ef#32, 0x03500613#32, 0xdfdff0ef#32,
  0x00fea5b7#32, 0x4e058593#32, 0x03500613#32, 0x00700913#32, 0xf29ff0ef#32, 0x1b700793#32, 0xde1ff0ef#32, 0x1c100793#32,
  0xdd9ff0ef#32, 0x00ff9537#32, 0xe3050513#32, 0x3c100613#32, 0xda9ff0ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32,
  0x1a800713#32, 0x18c00793#32, 0xdb1ff0ef#32, 0x00050a93#32, 0x0ef00613#32, 0xd85ff0ef#32, 0x000a8513#32, 0x03500613#32,
  0x18c00693#32, 0x1dc00713#32, 0x1c100793#32, 0xd8dff0ef#32, 0x000a0067#32]
def vfBuildAllDpCode : List (BitVec 32) := [
  0x00008a13#32, 0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0xf85ff0ef#32, 0x18f00793#32, 0xe3dff0ef#32,
  0x00ff6537#32, 0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0xe21ff0ef#32, 0x18f00793#32,
  0xe19ff0ef#32, 0x03600613#32, 0x00700913#32, 0xf4dff0ef#32, 0x1bc00793#32, 0xe05ff0ef#32, 0x03500613#32, 0xdfdff0ef#32,
  0x00fea5b7#32, 0x4e058593#32, 0x03500613#32, 0x00700913#32, 0xf29ff0ef#32, 0x1b700793#32, 0xde1ff0ef#32, 0x1c100793#32,
  0xdd9ff0ef#32, 0x00ff9537#32, 0xe3050513#32, 0x3c100613#32, 0xc00ff0ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32,
  0x1a800713#32, 0x18c00793#32, 0xdb1ff0ef#32, 0x00050a93#32, 0x0ef00613#32, 0xbdcff0ef#32, 0x000a8513#32, 0x03500613#32,
  0x18c00693#32, 0x1dc00713#32, 0x1c100793#32, 0xd8dff0ef#32, 0x000a0067#32]
def bootDpSub : List (BitVec 32) := copyWordsCode ++ dpRowCode ++ dpChainCode ++ buildAllDpCode
def vfHandoffCode : List (BitVec 32) := vfFoldGlueCode ++ FoldGen.tabCode ++ poolRleCode
def vfBuildAllDpLo : List (BitVec 32) := vfBuildAllDpCode.take 24
def vfBuildAllDpHi1 : List (BitVec 32) := [
  0x00fea5b7#32, 0x4e058593#32, 0x03500613#32, 0x00700913#32, 0x944ff0ef#32, 0x1b700793#32, 0xffdfe0ef#32, 0x1c100793#32, 0xff5fe0ef#32, 0x00ff9537#32,
  0xe3050513#32, 0x3c100613#32, 0xe4cff0ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32, 0x1a800713#32, 0x18c00793#32, 0xfcdfe0ef#32, 0xd49ff06f#32]
def vfBuildAllDpHi2 : List (BitVec 32) := [
  0x00050a93#32, 0x0ef00613#32, 0x8e1ff0ef#32, 0x000a8513#32, 0x03500613#32, 0x18c00693#32, 0x1dc00713#32, 0x1c100793#32, 0xa60ff0ef#32, 0x000a0067#32]
def vfHoleCode : List (BitVec 32) :=
  vfMainCode ++ dpRowCode ++ dpChainCode ++ vfBuildAllDpLo ++ [0x5e50006f#32, 0x00000013#32]
def vfBootExtCode : List (BitVec 32) := vfBuildAllDpHi1 ++ RankBoot.vsgTail ++ [0xdf8ff06f#32]
theorem bootDpSub_len : bootDpSub.length = 167 := rfl
theorem vfHandoffCode_len : vfHandoffCode.length = 57 := rfl
theorem vfBootExtCode_len : vfBootExtCode.length = 42 := by
  simp only [vfBootExtCode, List.length_append, RankBoot.vsgTail_len]; rfl
def poolRleHws : List Nat := [
  0x7620, 0x5530, 0x4440, 0x4350, 0x5260, 0x5170, 0x8080, 0x9611, 0x6521, 0x6431, 0x6341, 0x6251,
  0x6161, 0x6071, 0x8602, 0x7512, 0x6422, 0x6332, 0x6242, 0x6152, 0x6062, 0x6503, 0x6413, 0x6323,
  0x6233, 0x6143, 0x6053, 0x6404, 0x6314, 0x6224, 0x6134, 0x6044, 0x6305, 0x6215, 0x6125, 0x6035,
  0x6206, 0x6116, 0x6026, 0x6107, 0x6017, 0x8008, 0x6630, 0x6540, 0x6450, 0x7360, 0x8270, 0xa180,
  0x6621, 0x5531, 0x5441, 0x5351, 0x5261, 0x7171, 0xa081, 0x6612, 0x4522, 0x4432, 0x4342, 0x4252,
  0x5162, 0x7072, 0x7603, 0x5513, 0x4423, 0x4333, 0x4243, 0x4153, 0x6063, 0x6504, 0x4414, 0x4324,
  0x4234, 0x4144, 0x5054, 0x6405, 0x4315, 0x4225, 0x4135, 0x5045, 0x6306, 0x4216, 0x4126, 0x6036,
  0x7207, 0x5117, 0x6027, 0x7108, 0x7018]
def poolRleBytes : List Byte := FoldGen.descBytes poolRleHws
def foldDescBytes : List Byte := FoldGen.descBytes (FoldGen.descOdd ++ FoldGen.descEven)
def vfDiskPacked : List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++
  foldDescBytes ++ poolRleBytes ++ List.replicate 10 (0#8) ++ RankBoot.vsgCompactPad
abbrev vfDiskBase : Nat := 0xfffbf0
theorem poolRleBytes_len : poolRleBytes.length = 178 := by decide +kernel
theorem foldDescBytes_len : foldDescBytes.length = 36 := by decide +kernel
theorem vfDiskPacked_len : vfDiskPacked.length = 1032 := by
  simp only [vfDiskPacked, List.length_append, List.length_replicate,
    PairedDisk.metadata, PairedDisk.literals, PairedDisk.constants, wordsLE_length,
    foldDescBytes_len, poolRleBytes_len, RankBoot.vsgCompactPad_len]; rfl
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
private abbrev copyHeadCode : List (BitVec 32) := copyWordsCode.take 2
private abbrev copyLoopCode : List (BitVec 32) := (copyWordsCode.drop 2).take 5
shrincs_block copyHeadBlock := symRun {} copyHeadCode 0x1000#64 2
shrincs_block copyLoopBlock := symRun {} copyLoopCode 0x1000#64 5
private def copyClob : List Reg := [.x5, .x6, .x10, .x11]
private theorem copy_loop_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W 8) copyLoopCode) :
    ∀ (n src dst : Nat) (s : MachineState), 1 ≤ n →
      s.pc = pc + W 8 →
      s.getReg .x10 = W src → s.getReg .x11 = W dst → s.getReg .x5 = W (dst + 8 * n) →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * n ≤ MEMORY_BYTES → dst + 8 * n ≤ MEMORY_BYTES →
      (src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) →
      ∃ t, Steps im s (5 * n) (5 * n) t ∧ t.pc = pc + W 28 ∧
        RegsPreserved copyClob s t ∧
        t.getReg .x10 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
        (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
        MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro src dst s _ hpc h10 h11 h5 hs8 hd8 hsz hdz hsep
    let p := copyLoopBlock.res.pc.eval s + ((pc + W 8) - 0x1000#64)
    let u := copyLoopBlock.res.st.toState s p
    have hrun : Steps im s 5 5 u := symRun_reloc copyLoopBlock rfl hc s hpc (by
      simp only [Result.obligs, copyLoopBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        h10, h11, W]
      refine ⟨safeWord hd8 (by decide) (by omega), safeWord hs8 (by decide) (by omega)⟩)
    have hu10 : u.getReg .x10 = W (src + 8) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, BinOp.eval, h10]
      exact W_add src 8
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, BinOp.eval, h11]
      exact W_add dst 8
    have hu_pres : RegsPreserved copyClob s u := SymState.regsPreserved rfl s p
    have hu5' : u.getReg .x5 = W (dst + 8 * (k + 1)) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, h5]
    have huw : u.getMem (W dst) = s.getMem (W src) := by
      simp only [u, SymState.toState_getMem, copyLoopBlock.res, memEval, Addr.eval, E.eval,
        h10, h11, BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [copyLoopBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if k = 0 then pc + W 28 else pc + W 8 := by
      dsimp only [u, SymState.toState_pc, p]
      simp only [copyLoopBlock.res, E.eval, BinOp.eval, CmpOp.eval, h11, h5, W_add dst 8]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hk0 : k = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hk0]
        simpa only [show 4 * (2 + 5) = 28 from rfl] using rel_pc pc 2 5
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hk0]
        simpa only [show 4 * (2 + 0) = 8 from rfl] using rel_pc pc 2 0
    cases k with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu10, hu11, ?_, humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hupc
      have hu5'' : u.getReg .x5 = W (dst + 8 + 8 * (k' + 1)) := by
        rw [hu5']; congr 1; omega
      obtain ⟨t, ht, htpc, htpres, ht10, ht11, htw, htmem⟩ :=
        ih (src + 8) (dst + 8) u (by omega) hupc hu10 hu11 hu5''
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans ht) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht10]; congr 1; omega, by rw [ht11]; congr 1; omega, ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (k' + 1) = dst + 8 * (k' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]
        exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j =>
        have h1 := htw j (by omega)
        rw [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega,
            show src + 8 + 8 * j = src + 8 * (j + 1) by omega] at h1
        exact h1.trans (read_away humem (by omega) (by rcases hsep with h | h <;> [left; right] <;> omega))
theorem copyWords_run {im : Image} {pc : Word} (hc : CodeAt im pc copyWordsCode)
    {s : MachineState} {src dst n : Nat}
    (hp : s.pc = pc) (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W n) (hn : 1 ≤ n)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * n ≤ MEMORY_BYTES) (hdz : dst + 8 * n ≤ MEMORY_BYTES)
    (hsep : src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) :
    ∃ t, Steps im s (3 + 5 * n) (3 + 5 * n) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved copyClob s t ∧
      t.getReg .x10 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
      MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  have hcH : CodeAt im pc copyHeadCode := by
    simpa [copyHeadCode] using CodeAt.sub hc 0 2 (by decide)
  have hcL : CodeAt im (pc + W 8) copyLoopCode := CodeAt.sub hc 2 5 (by decide)
  let p1 := copyHeadBlock.res.pc.eval s + (pc - 0x1000#64)
  let u := copyHeadBlock.res.st.toState s p1
  have hrH : Steps im s 2 2 u := symRun_reloc copyHeadBlock rfl hcH s hp trivial
  have hupc : u.pc = pc + W 8 := bv_reloc_pc0 pc 8
  have hu_pres : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s p1
  have hu_mem : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s p1
  have hu5 : u.getReg .x5 = W (dst + 8 * n) := by
    simp only [u, SymState.toState_getReg, copyHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h11, h12]
    rw [W_shl3 (by omega), W_add]
  obtain ⟨v, hrL, hvpc, hv_pres, hv10, hv11, hvw, hvmem⟩ :=
    copy_loop_run hcL n src dst u hn hupc
      ((hu_pres .x10 (by decide)).trans h10) ((hu_pres .x11 (by decide)).trans h11)
      hu5 hs8 hd8 hsz hdz hsep
  have hfJ : fetch im v = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 7 0x00008067#32 rfl v hvpc]; rfl
  have hrJ := step_jalr0 hfJ
  have hv1 : v.getReg .x1 = s.getReg .x1 :=
    (hv_pres .x1 (by decide)).trans (hu_pres .x1 (by decide))
  refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hrH.trans hrL).trans hrJ) (by omega) (by omega), by rw [hv1]; rfl,
    ?_, hv10, hv11, fun i hi => (hvw i hi).trans (hu_mem _), fun q hq => (hvmem q hq).trans (hu_mem q)⟩
  intro r hr
  exact (hv_pres r hr).trans (hu_pres r (fun h => hr (by simp [copyClob] at h ⊢; exact Or.inl h)))
def rleWord (h : Nat) : Nat :=
  (h % 16) + 256 * ((h / 16) % 16) + 65536 * ((h / 256) % 16)
def rleCnt (h : Nat) : Nat := (h / 4096) % 16
def rleExpand (hs : List Nat) : List Nat :=
  hs.flatMap fun h => List.replicate (rleCnt h) (rleWord h)
theorem rleExpand_bytes : wordsLE (pairWords (rleExpand poolRleHws)) = PairedDisk.dataBytes := by
  decide +kernel
theorem rleExpand_len : (rleExpand poolRleHws).length = 512 := by decide +kernel
theorem rleHws_pos : ∀ h ∈ poolRleHws, 1 ≤ rleCnt h ∧ h < 2 ^ 16 := by decide +kernel
private abbrev rleDecCode : List (BitVec 32) := (poolRleCode.drop 1).take 10
private abbrev rleStepCode : List (BitVec 32) := (poolRleCode.drop 12).take 3
private abbrev rleOuterBr : List (BitVec 32) := (poolRleCode.drop 15).take 1
shrincs_block rleDecBlock := symRun {} rleDecCode 0x1000#64 10
shrincs_block rleStepBlock := symRun {} rleStepCode 0x1000#64 3
shrincs_block rleOuterBlock := symRun {} rleOuterBr 0x1000#64 1
private theorem rle_word_arith (h : Nat) (hh : h < 2 ^ 16) :
    (((W h &&& 15#64) ||| ((W h &&& 240#64) <<< ((4#64 : Word).toNat % 64))) |||
      (((W h >>> ((8#64 : Word).toNat % 64)) &&& 15#64) <<< ((16#64 : Word).toNat % 64))) =
      W (rleWord h) := by
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 64 h &&& 15#64) ||| ((BitVec.ofNat 64 h &&& 240#64) <<< 4)) |||
    (((BitVec.ofNat 64 h >>> 8) &&& 15#64) <<< 16)).toNat = (BitVec.ofNat 64 (rleWord h)).toNat
  have hd0 : (BitVec.ofNat 64 h &&& 15#64).toNat = h % 16 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hd1 : ((BitVec.ofNat 64 h &&& 240#64) <<< 4).toNat = 256 * ((h / 16) % 16) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega),
      show (240#64 : Word).toNat = 240 by rfl, Nat.shiftLeft_eq]
    have hand : h &&& 240 = 16 * ((h / 16) % 16) := by
      have hdiv : (h &&& 240) / 16 = (h / 16) % 16 := by
        rw [← Nat.shiftRight_eq_div_pow _ 4, Nat.shiftRight_and_distrib]
        change (h >>> 4) &&& (2 ^ 4 - 1) = (h / 16) % 16
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      have hmod : (h &&& 240) % 16 = 0 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_assoc]
        change h &&& 0 = 0; simp
      omega
    rw [hand, Nat.mod_eq_of_lt (by omega)]; ring
  have hd2 : (((BitVec.ofNat 64 h >>> 8) &&& 15#64) <<< 16).toNat = 65536 * ((h / 256) % 16) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      bv_ofNat_toNat_of_lt (by omega), show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    ring
  rw [BitVec.toNat_or, BitVec.toNat_or, hd0, hd1, hd2, bv_ofNat_toNat_of_lt (by unfold rleWord; omega)]
  unfold rleWord
  have e1 : (h % 16) ||| (256 * ((h / 16) % 16)) = h % 16 + 256 * ((h / 16) % 16) := by
    rw [show 256 * ((h / 16) % 16) = ((h / 16) % 16) <<< 8 by rw [Nat.shiftLeft_eq]; ring]
    rw [nat_lor_eq_add_of_shift (by omega), Nat.shiftLeft_eq, Nat.mul_comm]
  rw [e1, show 65536 * ((h / 256) % 16) = ((h / 256) % 16) <<< 16 by rw [Nat.shiftLeft_eq]; ring,
    nat_lor_eq_add_of_shift (by omega), Nat.shiftLeft_eq, Nat.mul_comm]
private theorem rle_inner_run {im : Image} {pc : Word} (hc : CodeAt im pc poolRleCode) :
    ∀ (cnt dst v : Nat) (s : MachineState), 1 ≤ cnt → cnt < 16 → v < 2 ^ 32 →
      s.pc = pc + W 44 →
      s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x7 = W cnt →
      dst % 4 = 0 → dst + 4 * cnt ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * cnt) (4 * cnt) t ∧ t.pc = pc + W 60 ∧
        RegsPreserved [.x7, .x11] s t ∧ t.getReg .x11 = W (dst + 4 * cnt) ∧
        Wrote s t dst (List.replicate cnt v) := by
  have hm := mem24
  intro cnt
  induction cnt with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro dst v s _ hlt hv hpc h11 h6 h7 hd4 hdz
    have hfW : fetch im s = some (.base (.SW .x11 .x6 0#12)) := by
      rw [CodeAt.fetch_at hc 11 0x0065a023#32 rfl s hpc]; rfl
    have hrW := step_sw hfW (p := dst) (v := v) (by rw [h11]; exact BitVec.add_zero _) h6 hd4 (by omega)
    let u := (s.setWord32 (W dst) (BitVec.ofNat 32 v)).setPC (s.pc + 4)
    have hupc : u.pc = pc + W 48 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
    have huw : Wrote s u dst [v] :=
      (Wrote.one s hd4 (by omega) hv).congr (fun _ => MachineState.getMem_setPC)
    have hcS : CodeAt im (pc + W 48) rleStepCode := CodeAt.sub hc 12 3 (by decide)
    let p2 := rleStepBlock.res.pc.eval u + ((pc + W 48) - 0x1000#64)
    let v1 := rleStepBlock.res.st.toState u p2
    have hrS : Steps im u 3 3 v1 := symRun_reloc rleStepBlock rfl hcS u hupc trivial
    have hv1_mem : ∀ q, v1.getMem q = u.getMem q := SymState.memEq_of_nil rfl u p2
    have hv1_pres : RegsPreserved [.x7, .x11] s v1 := SymState.regsPreserved rfl u p2
    have hv1_11 : v1.getReg .x11 = W (dst + 4) := by
      simp only [v1, SymState.toState_getReg, rleStepBlock.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h11]; exact W_add dst 4
    have hv1_7 : v1.getReg .x7 = W k := by
      simp only [v1, SymState.toState_getReg, rleStepBlock.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h7]
      exact W_sub1 (by omega) (by omega)
    have hv1_pc : v1.pc = if k = 0 then pc + W 60 else pc + W 44 := by
      dsimp only [v1, SymState.toState_pc, p2]
      simp only [rleStepBlock.res, E.eval, BinOp.eval, CmpOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h7]
      rw [W_sub1 (by omega) (by omega), show k + 1 - 1 = k by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
      by_cases hk0 : k = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hk0]
        simpa only [show 4 * (12 + 3) = 60 from rfl] using rel_pc pc 12 3
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hk0]
        simpa only [show 4 * (12 - 1) = 44 from rfl] using rel_pc_back pc 12 1 (by decide) (by decide)
    cases k with
    | zero =>
      rw [if_pos rfl] at hv1_pc
      exact ⟨v1, Steps.of_eq (hrW.trans hrS) (by omega) (by omega), hv1_pc, hv1_pres, hv1_11,
        huw.congr hv1_mem⟩
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hv1_pc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw⟩ :=
        ih (dst + 4) v v1 (by omega) (by omega) hv hv1_pc hv1_11
          ((hv1_pres .x6 (by decide)).trans h6) hv1_7 (by omega) (by omega)
      refine ⟨t, Steps.of_eq ((hrW.trans hrS).trans hrt) (by omega) (by omega), htpc,
        hv1_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; congr 1; omega, ?_⟩
      have ha := (huw.congr hv1_mem).append (by simpa only [List.length_singleton, Nat.mul_one] using htw)
        hd4 (by simp only [List.length_singleton, List.length_replicate]; omega)
      simpa [List.replicate_succ] using ha
private theorem rle_outer_run {im : Image} {pc : Word} (hc : CodeAt im pc poolRleCode) :
    ∀ (hs : List Nat) (src dst : Nat) (s : MachineState), 1 ≤ hs.length →
      (∀ h ∈ hs, 1 ≤ rleCnt h ∧ h < 2 ^ 16) →
      s.pc = pc → s.getReg .x10 = W src → s.getReg .x11 = W dst →
      s.getReg .x12 = W (src + 2 * hs.length) →
      src % 2 = 0 → src + 2 * hs.length ≤ MEMORY_BYTES →
      dst % 4 = 0 → dst + 4 * (rleExpand hs).length ≤ MEMORY_BYTES →
      dst + 4 * (rleExpand hs).length ≤ src - src % 4 →
      (∀ i < hs.length, (s.getHalfword (W (src + 2 * i))).toNat = hs.getD i 0) →
      ∃ t, Steps im s (12 * hs.length + 4 * (rleExpand hs).length)
          (12 * hs.length + 4 * (rleExpand hs).length) t ∧
        t.pc = pc + W 64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t ∧
        Wrote s t dst (rleExpand hs) := by
  have hm := mem24
  intro hs
  induction hs with
  | nil => intro _ _ _ h; simp at h
  | cons h rest ih =>
    intro src dst s _ hall hpc h10 h11 h12 hs2 hsz hd4 hdz hsep hread
    have ⟨hcnt1, hlt16⟩ := hall h (List.mem_cons_self ..)
    have hcnt_lt : rleCnt h < 16 := Nat.mod_lt _ (by decide)
    have hw_lt : rleWord h < 2 ^ 32 := by
      unfold rleWord; omega
    have hfL : fetch im s = some (.base (.LHU .x5 .x10 0#12)) := by
      rw [CodeAt.fetch_at hc 0 0x00055283#32 rfl s (by simpa using hpc)]; rfl
    have hrL := step_lhu hfL (a := src) (by rw [h10]; exact BitVec.add_zero _) hs2 (by omega)
    let u1 := (s.setReg .x5 ((s.getHalfword (W src)).zeroExtend 64)).setPC (s.pc + 4)
    have hu1_pc : u1.pc = pc + W 4 := by show s.pc + 4 = _; rw [hpc]; rfl
    have hu1_x5 : u1.getReg .x5 = W h := by
      have hr0 := hread 0 (by simp)
      rw [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at hr0
      show (s.getHalfword (W src)).zeroExtend 64 = W h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hr0, W, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hu1_pres : RegsPreserved [.x5] s u1 := fun r hr => by
      show (s.setReg .x5 _).getReg r = s.getReg r
      exact MachineState.getReg_setReg_ne _ _ _ _ (by intro e; exact hr (by simp [e]))
    have hu1_mem : ∀ q, u1.getMem q = s.getMem q := fun _ => rfl
    have hcD : CodeAt im (pc + W 4) rleDecCode := CodeAt.sub hc 1 10 (by decide)
    let pD := rleDecBlock.res.pc.eval u1 + ((pc + W 4) - 0x1000#64)
    let u2 := rleDecBlock.res.st.toState u1 pD
    have hrD : Steps im u1 10 10 u2 := symRun_reloc rleDecBlock rfl hcD u1 hu1_pc trivial
    have hu2_pc : u2.pc = pc + W 44 := by
      dsimp only [u2, SymState.toState_pc, pD, rleDecBlock.res, E.eval]
      simpa only [show 4 * (1 + 10) = 44 from rfl] using rel_pc pc 1 10
    have hu2_mem : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 pD q).trans (hu1_mem q)
    have hu2_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u2 :=
      hu1_pres.trans (SymState.regsPreserved rfl u1 pD) (fun _ h => by simp at h ⊢; exact Or.inl h) (fun _ h => h)
    have hu2_10 : u2.getReg .x10 = W (src + 2) := by
      simp only [u2, SymState.toState_getReg, rleDecBlock.res, RegFile.get, E.eval, BinOp.eval,
        hu1_pres .x10 (by decide), h10]; exact W_add src 2
    have hu2_6 : u2.getReg .x6 = W (rleWord h) := by
      simp only [u2, SymState.toState_getReg, rleDecBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_x5]
      exact rle_word_arith h hlt16
    have hu2_7 : u2.getReg .x7 = W (rleCnt h) := by
      simp only [u2, SymState.toState_getReg, rleDecBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_x5]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 h >>> 12).toNat = (BitVec.ofNat 64 (rleCnt h)).toNat
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by unfold rleCnt; omega), Nat.shiftRight_eq_div_pow]
      unfold rleCnt
      rw [show (2 : Nat) ^ 12 = 4096 by decide, Nat.mod_eq_of_lt (by omega)]
    have hexp_cons : rleExpand (h :: rest) = List.replicate (rleCnt h) (rleWord h) ++ rleExpand rest := by
      simp [rleExpand]
    have hlen_cons : (rleExpand (h :: rest)).length = rleCnt h + (rleExpand rest).length := by
      rw [hexp_cons, List.length_append, List.length_replicate]
    obtain ⟨u3, hrI, hu3_pc, hu3_pres, hu3_11, hu3_w⟩ :=
      rle_inner_run hc (rleCnt h) dst (rleWord h) u2 hcnt1 hcnt_lt hw_lt hu2_pc
        ((hu2_pres .x11 (by decide)).trans h11) hu2_6 hu2_7 hd4 (by omega)
    have hcB : CodeAt im (pc + W 60) rleOuterBr := CodeAt.sub hc 15 1 (by decide)
    let pB := rleOuterBlock.res.pc.eval u3 + ((pc + W 60) - 0x1000#64)
    let u4 := rleOuterBlock.res.st.toState u3 pB
    have hrB : Steps im u3 1 1 u4 := symRun_reloc rleOuterBlock rfl hcB u3 hu3_pc trivial
    have hu4_mem : ∀ q, u4.getMem q = u3.getMem q := SymState.memEq_of_nil rfl u3 pB
    have hu4_reg : ∀ r, u4.getReg r = u3.getReg r := fun r =>
      SymState.regsPreserved (clob := []) rfl u3 pB r (by simp)
    have hu3_10 : u3.getReg .x10 = W (src + 2) := (hu3_pres .x10 (by decide)).trans hu2_10
    have hu3_12 : u3.getReg .x12 = W (src + 2 * (rest.length + 1)) :=
      (hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans h12)
    have hu4_w : Wrote s u4 dst (List.replicate (rleCnt h) (rleWord h)) :=
      ⟨fun g hg => (FoldGen.w32_congr hu4_mem _).trans (hu3_w.cells g hg),
       fun a ha haz ho => ((FoldGen.w32_congr hu4_mem _).trans (hu3_w.out a ha haz ho)).trans (FoldGen.w32_congr hu2_mem a),
       fun k hk => ((hu4_mem k).trans (hu3_w.keys k hk)).trans (hu2_mem k)⟩
    have hu4_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s u4 :=
      ((hu2_pres.mono (by decide)).trans (hu3_pres.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (fun r _ => hu4_reg r) (fun _ h => h) (fun _ h => h)
    have hu4_pc : u4.pc = if rest = [] then pc + W 64 else pc := by
      dsimp only [u4, SymState.toState_pc, pB]
      simp only [rleOuterBlock.res, E.eval, BinOp.eval, CmpOp.eval, hu3_10, hu3_12]
      rw [W_bne_iff (by omega) (by simp only [List.length_cons] at hsz; omega)]
      by_cases hnil : rest = []
      · rw [decide_eq_false (by subst hnil; simp), if_neg (by decide), if_pos hnil]
        simpa only [show 4 * (15 + 1) = 64 from rfl] using rel_pc pc 15 1
      · have hpos : 0 < rest.length := List.length_pos_iff.mpr hnil
        rw [decide_eq_true (by omega), if_pos rfl, if_neg hnil]
        simpa only [show 4 * (15 - 15) = 0 from rfl, BitVec.add_zero] using rel_pc_back pc 15 15 (by decide) (by decide)
    cases rest with
    | nil =>
      rw [if_pos rfl] at hu4_pc
      refine ⟨u4, Steps.of_eq (((hrL.trans hrD).trans hrI).trans hrB)
        (by simp [rleExpand]; omega) (by simp [rleExpand]; omega),
        hu4_pc, hu4_pres, by simpa [rleExpand] using hu4_w⟩
    | cons h2 rest2 =>
      rw [if_neg (by simp)] at hu4_pc
      have hread' : ∀ i < (h2 :: rest2).length, (u4.getHalfword (W (src + 2 + 2 * i))).toNat = (h2 :: rest2).getD i 0 := by
        intro i hi
        have h0 := hread (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        have hbound : src + 2 + 2 * i + 2 ≤ MEMORY_BYTES := by simp only [List.length_cons] at hsz hi; omega
        rw [show src + 2 * (i + 1) = src + 2 + 2 * i by omega, List.getD_cons_succ] at h0
        rw [← h0, FoldGen.half_w32 u4 (by omega) (by omega), FoldGen.half_w32 s (by omega) (by omega)]
        rw [hu4_w.out _ (by omega) (by omega) (.inr (by
          rw [List.length_replicate]
          have : src - src % 4 ≤ src + 2 + 2 * i - (src + 2 + 2 * i) % 4 := by omega
          omega))]
      obtain ⟨t, hrt, htpc, htpres, htw⟩ :=
        ih (src + 2) (dst + 4 * rleCnt h) u4 (by simp)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hu4_pc
          (by rw [hu4_reg, hu3_10]) (by rw [hu4_reg, hu3_11])
          (by rw [hu4_reg, hu3_12]; congr 1; simp; omega)
          (by omega) (by simp at hsz ⊢; omega) (by omega)
          (by rw [hlen_cons] at hdz; omega)
          (by rw [hlen_cons] at hsep; have h4 : src - src % 4 ≤ src + 2 - (src + 2) % 4 := (by omega); omega)
          hread'
      refine ⟨t, Steps.of_eq ((((hrL.trans hrD).trans hrI).trans hrB).trans hrt)
        (by simp only [List.length_cons, hlen_cons]; omega)
        (by simp only [List.length_cons, hlen_cons]; omega),
        htpc, hu4_pres.trans htpres (fun _ h => h) (fun _ h => h), ?_⟩
      rw [hexp_cons]
      exact hu4_w.append (by simpa only [List.length_replicate] using htw) hd4
        (by rw [List.length_replicate]; omega)
abbrev poolRleSteps : Nat := 12 * 89 + 4 * 512 + 1
theorem poolRle_run {im : Image} {pc : Word} (hc : CodeAt im pc poolRleCode)
    {src dst : Nat} {s : MachineState} (hp : s.pc = pc)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W (src + 178))
    (hs2 : src % 2 = 0) (hd8 : dst % 8 = 0)
    (hsep : dst + 2048 ≤ src - src % 4 ∧ src + 178 ≤ MEMORY_BYTES)
    (hread : ∀ i < poolRleHws.length, (s.getHalfword (W (src + 2 * i))).toNat = poolRleHws.getD i 0) :
    ∃ t, Steps im s poolRleSteps poolRleSteps t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t ∧
      DataAt PairedDisk.dataBytes dst t ∧ MemEqOutside [(dst, dst + 2048)] s t := by
  have hlen : poolRleHws.length = 89 := rfl
  obtain ⟨u, hru, hupc, hupres, huw⟩ :=
    rle_outer_run hc poolRleHws src dst s (by rw [hlen]; decide) rleHws_pos hp h10 h11
      (by rw [hlen]; exact h12) hs2 (by rw [hlen]; exact hsep.2) (by omega)
      (by rw [rleExpand_len]; omega) (by rw [rleExpand_len]; exact hsep.1) hread
  have hfJ : fetch im u = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 16 0x00008067#32 rfl u hupc]; rfl
  have hrJ := step_jalr0 hfJ
  have hu1 : u.getReg .x1 = s.getReg .x1 := hupres .x1 (by decide)
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hru.trans hrJ) (by rw [hlen, rleExpand_len]) (by rw [hlen, rleExpand_len]),
    by rw [hu1]; rfl, hupres, ?_, ?_⟩
  · rw [← rleExpand_bytes]
    exact dataAt_of_cells (t := u.setPC _) (fun g hg => huw.cells g hg) hd8
      (by rw [rleExpand_len]; omega)
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact huw.keys q (by rw [rleExpand_len]; omega)
def HalfRow (s : MachineState) (w p k src L : Nat) : Prop :=
  ∀ i < L, s.getMem (W (src + 8 * i)) = W (WDp.count w p k i)
theorem HalfRow.keep {s t : MachineState} {w p k src L a b : Nat}
    (h : HalfRow s w p k src L) (fr : MemEqOutside [(a, b)] s t)
    (hz : src + 8 * L ≤ MEMORY_BYTES) (hsep : src + 8 * L ≤ a ∨ b ≤ src) :
    HalfRow t w p k src L := fun i hi =>
  (read_away fr (by omega) (by omega)).trans (h i hi)
theorem HalfRow.read_reflect {s : MachineState} {w p k src L : Nat}
    (h : HalfRow s w p k src L) (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    {i : Nat} (hlo : L ≤ i) (hhi : i ≤ dpDegree w p k) :
    s.getMem (W (src + 8 * (dpDegree w p k - i))) = W (WDp.count w p k i) := by
  rw [h (dpDegree w p k - i) (by omega), ← WDp.count_reflect hw p k i hhi]
private theorem dp_step_add {w p k x : Nat} (hx : x + 1 < widthAt w p k) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) =
      W (WDp.count w p (k + 1) (x + 1)) := by
  have h := WDp.count_step w p k x
  rw [dc, if_neg (by omega), Nat.add_zero] at h
  rw [W_add, ← h]
private theorem dp_step_sub {w p k x : Nat} (hx : widthAt w p k ≤ x + 1) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) -
      W (WDp.count w p k (x + 1 - widthAt w p k)) =
      W (WDp.count w p (k + 1) (x + 1)) := by
  have h := WDp.count_step w p k x
  rw [dc, if_pos hx] at h
  rw [W_add, ← h, W, W, BitVec.ofNat_add, BitVec.add_sub_cancel]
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
def dpRowClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
def dpRowCost (W L S : Nat) : Nat :=
  let m2 := min S L
  let n2 := m2 - W
  let c2 := (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3
  let c34 :=
    if S ≤ L then 0
    else
      let m3 := min S (W + L)
      let n3 := m3 - L
      (if W + L < S then 5 else 6) + 2 + 9 * n3 + 1 +
        if S ≤ W + L then 0 else 3 + 9 * (S - (W + L))
  6 + 6 * W + c2 + c34 + 5
private theorem dp_p1_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 24) dpP1Code)
    {w p k src dst L : Nat} (hw : 1 < w) (hW : widthAt w p k ≤ L) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → x + rem = widthAt w p k →
      s.pc = pc + W 24 →
      s.getReg .x5 = W (src + 8 * x) → s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) →
      s.getReg .x28 = W (dst + 8 * widthAt w p k) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * widthAt w p k ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * widthAt w p k ≤ src) →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧ t.pc = pc + W 48 ∧
        RegsPreserved [.x5, .x7, .x11, .x29] s t ∧
        t.getReg .x5 = W (src + 8 * widthAt w p k) ∧
        t.getReg .x11 = W (dst + 8 * widthAt w p k) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (widthAt w p k - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * widthAt w p k)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxr hpc h5 h11 h7 h28 hhr hs8 hd8 hsz hdz hsep
    let p1 := dpP1Blk.res.pc.eval s + ((pc + W 24) - 0x1000#64)
    let u := dpP1Blk.res.st.toState s p1
    have hrun : Steps im s 6 6 u := symRun_reloc dpP1Blk rfl hc s hpc (by
      simp only [Result.obligs, dpP1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : s.getReg .x7 + s.getMem (W (src + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr x (by omega)]
      cases x with
      | zero => simp only [if_true, BitVec.zero_add, WDp.count_zero w p k hw]
      | succ x' =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        exact dp_step_add (by omega)
    have hu5 : u.getReg .x5 = W (src + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_add]; exact congrArg W (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpP1Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      exact hacc
    have hu_pres : RegsPreserved [.x5, .x7, .x11, .x29] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpP1Blk.res, memEval, Addr.eval, E.eval,
        h5, h11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u := by
        apply region s p1 .x11 h11 (len := 8) (by omega)
        intro kv hk
        simp only [dpP1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact h1
    have hupc : u.pc = if r = 0 then pc + W 48 else pc + W 24 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpP1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (6 + 6) = 48 from rfl] using rel_pc pc 6 6
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (6 + 0) = 24 from rfl] using rel_pc pc 6 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      have hxe : x + 1 = widthAt w p k := by omega
      refine ⟨u, hrun, hupc, hu_pres, by rw [hu5, hxe], by rw [hu11, hxe],
        by rw [hu7, show widthAt w p k - 1 = x by omega], ?_, by rw [← hxe]; exact humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) hupc hu5 hu11
          (by rw [if_neg (Nat.succ_ne_zero x), Nat.add_sub_cancel]; exact hu7)
          ((hu_pres .x28 (by decide)).trans h28)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht5, ht11, ht7, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero]
        exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j =>
        simpa only [show x + (j + 1) = x + 1 + j by omega] using htw j (by omega)
private theorem dp_p2x_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 76) dpP2xCode)
    {w p k src dst L m2 : Nat} (hw : 1 < w) (hm2L : m2 ≤ L) :
    ∀ (pairs x : Nat) (s : MachineState), 1 ≤ pairs →
      widthAt w p k ≤ x → x + 2 * pairs ≤ m2 → m2 - (x + 2 * pairs) ≤ 1 →
      s.pc = pc + W 76 →
      s.getReg .x5 = W (src + 8 * x) → s.getReg .x6 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) → s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x31 = W (dst + 8 * m2 - 8) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * m2 ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * m2 ≤ src) →
      ∃ t, Steps im s (14 * pairs) (14 * pairs) t ∧ t.pc = pc + W 132 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x17, .x29, .x30] s t ∧
        t.getReg .x5 = W (src + 8 * (x + 2 * pairs)) ∧
        t.getReg .x6 = W (src + 8 * (x + 2 * pairs - widthAt w p k)) ∧
        t.getReg .x11 = W (dst + 8 * (x + 2 * pairs)) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (x + 2 * pairs - 1)) ∧
        (∀ i < 2 * pairs, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * (x + 2 * pairs))] s t := by
  have hm := mem24
  have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
  intro pairs
  induction pairs with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxW hxm hrem hpc h5 h6 h11 h7 h31 hhr hs8 hd8 hsz hdz hsep
    let p1 := dpP2xBlk.res.pc.eval s + ((pc + W 76) - 0x1000#64)
    let u := dpP2xBlk.res.st.toState s p1
    have hrun : Steps im s 14 14 u := symRun_reloc dpP2xBlk rfl hc s hpc (by
      simp only [Result.obligs, dpP2xBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        h5, h6, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc1 : s.getReg .x7 + s.getMem (W (src + 8 * x)) - s.getMem (W (src + 8 * (x - widthAt w p k))) =
        W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr x (by omega), hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hacc2 : W (WDp.count w p (k + 1) x) + s.getMem (W (src + 8 * (x + 1))) -
        s.getMem (W (src + 8 * (x + 1 - widthAt w p k))) = W (WDp.count w p (k + 1) (x + 1)) := by
      rw [hhr (x + 1) (by omega), hhr (x + 1 - widthAt w p k) (by omega)]
      exact dp_step_sub (by omega)
    have h5p8 : W (src + 8 * x) + 8#64 = W (src + 8 * (x + 1)) := by rw [W_add]; exact congrArg W (by omega)
    have h6p8 : W (src + 8 * (x - widthAt w p k)) + 8#64 = W (src + 8 * (x + 1 - widthAt w p k)) := by
      rw [W_add]; exact congrArg W (by omega)
    have hu5 : u.getReg .x5 = W (src + 8 * (x + 2)) := by
      simp only [u, SymState.toState_getReg, dpP2xBlk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_add]; exact congrArg W (by omega)
    have hu6 : u.getReg .x6 = W (src + 8 * (x + 2 - widthAt w p k)) := by
      simp only [u, SymState.toState_getReg, dpP2xBlk.res, RegFile.get, E.eval, BinOp.eval, h6]
      rw [W_add]; exact congrArg W (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 2)) := by
      simp only [u, SymState.toState_getReg, dpP2xBlk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpP2xBlk.res, RegFile.get, E.eval, BinOp.eval,
        h5, h6, h5p8, h6p8]
      rw [hacc1]; exact hacc2
    have hu_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x17, .x29, .x30] s u :=
      SymState.regsPreserved rfl s p1
    have hne08 : W (dst + 8 * x) + 8#64 ≠ W (dst + 8 * x) := by
      rw [W_add]; exact WDp.ofNat_ne (by omega) (by omega) (by omega)
    have huw0 : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpP2xBlk.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h6, h11, BitVec.add_zero, hne08.symm, if_false, if_true]
      exact hacc1
    have huw1 : u.getMem (W (dst + 8 * (x + 1))) = W (WDp.count w p (k + 1) (x + 1)) := by
      have h11p8 : W (dst + 8 * x) + 8#64 = W (dst + 8 * (x + 1)) := by rw [W_add]; exact congrArg W (by omega)
      simp only [u, SymState.toState_getMem, dpP2xBlk.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h6, h11, BitVec.add_zero, h5p8, h6p8, h11p8, if_true]
      rw [hacc1]; exact hacc2
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 2))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 16)] s u := by
        apply region s p1 .x11 h11 (len := 16) (by omega)
        intro kv hk
        simp only [dpP2xBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact ⟨8, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      rw [show dst + 8 * x + 16 = dst + 8 * (x + 2) by omega] at h1
      exact h1
    have hupc : u.pc = if r = 0 then pc + W 132 else pc + W 76 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpP2xBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h31, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (19 + 14) = 132 from rfl] using rel_pc pc 19 14
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (19 + 0) = 76 from rfl] using rel_pc pc 19 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu5, hu6, hu11, by simpa using hu7, ?_, humem⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using huw0
      · exact huw1
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht6, ht11, ht7, htw, htmem⟩ :=
        ih (x + 2) u (by omega) (by omega) (by omega) (by omega) hupc hu5 hu6 hu11
          (by simpa using hu7) ((hu_pres .x31 (by decide)).trans h31)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht5]; exact congrArg W (by omega), by rw [ht6]; exact congrArg W (by omega),
        by rw [ht11]; exact congrArg W (by omega),
        by rw [ht7]; exact congrArg (fun n => W (WDp.count w p (k + 1) n)) (by omega), ?_,
        mem_trans_single humem (by simpa only [show x + 2 + 2 * (r' + 1) = x + 2 * (r' + 1 + 1) by omega] using htmem)
          (by omega) (by omega)⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
      · rw [Nat.add_zero]
        exact (read_away htmem (by omega) (.inl (by omega))).trans huw0
      · exact (read_away htmem (by omega) (.inl (by omega))).trans huw1
      · simpa only [show x + 2 + (i - 2) = x + i by omega] using htw (i - 2) (by omega)
private theorem dp_p3_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 212) dpP3Code)
    {w p k src dst L m3 : Nat} (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hm3D : m3 ≤ dpDegree w p k) (hm3W : m3 ≤ widthAt w p k + L) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → L ≤ x → x + rem = m3 → widthAt w p k ≤ x →
      s.pc = pc + W 212 →
      s.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) → s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x28 = W (dst + 8 * m3) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * m3 ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * m3 ≤ src) →
      ∃ t, Steps im s (9 * rem) (9 * rem) t ∧ t.pc = pc + W 248 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x5 = W (src + 8 * (dpDegree w p k - m3)) ∧
        t.getReg .x11 = W (dst + 8 * m3) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (m3 - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * m3)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxL hxm hxW hpc h5 h6 h11 h7 h28 hhr hs8 hd8 hsz hdz hsep
    let p1 := dpP3Blk.res.pc.eval s + ((pc + W 212) - 0x1000#64)
    let u := dpP3Blk.res.st.toState s p1
    have hrun : Steps im s 9 9 u := symRun_reloc dpP3Blk rfl hc s hpc (by
      simp only [Result.obligs, dpP3Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : s.getReg .x7 + s.getMem (W (src + 8 * (dpDegree w p k - x))) -
        s.getMem (W (src + 8 * (x - widthAt w p k))) = W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr.read_reflect hw hl hxL (by omega), hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hu5_step : ∀ (hnext : x + 1 ≤ dpDegree w p k), u.getReg .x5 = W (src + 8 * (dpDegree w p k - (x + 1))) := by
      intro hnext
      simp only [u, SymState.toState_getReg, dpP3Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
    have hu6 : u.getReg .x6 = W (src + 8 * (x + 1 - widthAt w p k)) := by
      simp only [u, SymState.toState_getReg, dpP3Blk.res, RegFile.get, E.eval, BinOp.eval, h6]
      rw [W_add]; exact congrArg W (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpP3Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpP3Blk.res, RegFile.get, E.eval, BinOp.eval, h5, h6]
      exact hacc
    have hu_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpP3Blk.res, memEval, Addr.eval, E.eval,
        h5, h6, h11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u := by
        apply region s p1 .x11 h11 (len := 8) (by omega)
        intro kv hk
        simp only [dpP3Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact h1
    have hupc : u.pc = if r = 0 then pc + W 248 else pc + W 212 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpP3Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (53 + 9) = 248 from rfl] using rel_pc pc 53 9
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (53 + 0) = 212 from rfl] using rel_pc pc 53 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      have hxe : x + 1 = m3 := by omega
      refine ⟨u, hrun, hupc, hu_pres, by rw [← hxe]; exact hu5_step (by omega),
        by rw [hu11, hxe], by rw [hu7, show m3 - 1 = x by omega], ?_, by rw [← hxe]; exact humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) (by omega) hupc (hu5_step (by omega))
          hu6 hu11 (by simpa using hu7) ((hu_pres .x28 (by decide)).trans h28)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht5, ht11, ht7, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero]
        exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j =>
        simpa only [show x + (j + 1) = x + 1 + j by omega] using htw j (by omega)
private theorem dp_p4_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 264) dpP4Code)
    {w p k src dst L S : Nat} (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hSD : S ≤ dpDegree w p k) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → widthAt w p k + L ≤ x → x + rem = S →
      s.pc = pc + W 264 →
      s.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 = W (src + 8 * (dpDegree w p k - (x - widthAt w p k))) →
      s.getReg .x11 = W (dst + 8 * x) → s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x17 = W (dst + 8 * S) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * S ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) →
      ∃ t, Steps im s (9 * rem) (9 * rem) t ∧ t.pc = pc + W 300 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x11 = W (dst + 8 * S) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * S)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxWL hxS hpc h5 h6 h11 h7 h17 hhr hs8 hd8 hsz hdz hsep
    let p1 := dpP4Blk.res.pc.eval s + ((pc + W 264) - 0x1000#64)
    let u := dpP4Blk.res.st.toState s p1
    have hrun : Steps im s 9 9 u := symRun_reloc dpP4Blk rfl hc s hpc (by
      simp only [Result.obligs, dpP4Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : s.getReg .x7 + s.getMem (W (src + 8 * (dpDegree w p k - x))) -
        s.getMem (W (src + 8 * (dpDegree w p k - (x - widthAt w p k)))) =
        W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr.read_reflect hw hl (by omega) (by omega),
        hhr.read_reflect hw hl (by omega) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpP4Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpP4Blk.res, RegFile.get, E.eval, BinOp.eval, h5, h6]
      exact hacc
    have hu_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpP4Blk.res, memEval, Addr.eval, E.eval,
        h5, h6, h11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u := by
        apply region s p1 .x11 h11 (len := 8) (by omega)
        intro kv hk
        simp only [dpP4Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact h1
    have hupc : u.pc = if r = 0 then pc + W 300 else pc + W 264 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpP4Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h17, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (66 + 9) = 300 from rfl] using rel_pc pc 66 9
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (66 + 0) = 264 from rfl] using rel_pc pc 66 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      have hxe : x + 1 = S := by omega
      refine ⟨u, hrun, hupc, hu_pres, by rw [hu11, hxe], ?_, by rw [← hxe]; exact humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      have hu5 : u.getReg .x5 = W (src + 8 * (dpDegree w p k - (x + 1))) := by
        simp only [u, SymState.toState_getReg, dpP4Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
        rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
      have hu6 : u.getReg .x6 = W (src + 8 * (dpDegree w p k - (x + 1 - widthAt w p k))) := by
        simp only [u, SymState.toState_getReg, dpP4Blk.res, RegFile.get, E.eval, BinOp.eval, h6]
        rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu5 hu6 hu11
          (by simpa using hu7) ((hu_pres .x17 (by decide)).trans h17)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht11, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero]
        exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j =>
        simpa only [show x + (j + 1) = x + 1 + j by omega] using htw j (by omega)
private def dpBodyClob : List Reg := [.x5, .x6, .x7, .x11, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem dpRow_finish {im : Image} {pc : Word} (hc : CodeAt im pc dpRowCode)
    {w p k dst S : Nat} {s v : MachineState} {st_c : Nat}
    (hw : 1 < w) (hD_lt : dpDegree w p k + widthAt w p k < 2 ^ 64)
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h14 : s.getReg .x14 = W (dpDegree w p k))
    (h15 : s.getReg .x15 = W S)
    (hsv : Steps im s st_c st_c v) (hvpc : v.pc = pc + W 300)
    (hvpres : RegsPreserved dpBodyClob s v)
    (hv16 : v.getReg .x16 = W dst) (hv11 : v.getReg .x11 = W (dst + 8 * S))
    (hvhr : HalfRow v w p (k + 1) dst S) (hvmem : MemEqOutside [(dst, dst + 8 * S)] s v) :
    ∃ t, Steps im s (st_c + 5) (st_c + 5) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowClob s t ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k) ∧ t.getReg .x13 = W S ∧
      t.getReg .x14 = W (dpDegree w p (k + 1)) ∧ t.getReg .x15 = W S ∧
      HalfRow t w p (k + 1) dst S ∧ MemEqOutside [(dst, dst + 8 * S)] s t := by
  have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
  have hcRet : CodeAt im (pc + W 300) dpRetCode := CodeAt.sub hc 75 4 (by decide)
  let pR := dpRetBlk.res.pc.eval v + ((pc + W 300) - 0x1000#64)
  let w1 := dpRetBlk.res.st.toState v pR
  have hrRet : Steps im v 4 4 w1 := symRun_reloc dpRetBlk rfl hcRet v hvpc trivial
  have hw1_pc : w1.pc = pc + W 316 := by
    exact rel_pc pc 75 4
  have hw1_mem : ∀ q, w1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v pR
  have hw1_pres : RegsPreserved [.x10, .x13, .x14] v w1 := SymState.regsPreserved rfl v pR
  have hfJ : fetch im w1 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 79 0x00008067#32 rfl w1 hw1_pc]; rfl
  have hrJ := step_jalr0 hfJ
  have hv12 : v.getReg .x12 = W (widthAt w p k) := (hvpres .x12 (by decide)).trans h12
  have hv14 : v.getReg .x14 = W (dpDegree w p k) := (hvpres .x14 (by decide)).trans h14
  have hv15 : v.getReg .x15 = W S := (hvpres .x15 (by decide)).trans h15
  have hw1_1 : w1.getReg .x1 = s.getReg .x1 :=
    (hw1_pres .x1 (by decide)).trans (hvpres .x1 (by decide))
  have hw1_10 : w1.getReg .x10 = W dst := by
    simp only [w1, SymState.toState_getReg, dpRetBlk.res, RegFile.get, E.eval, hv16]
  have hw1_13 : w1.getReg .x13 = W S := by
    simp only [w1, SymState.toState_getReg, dpRetBlk.res, RegFile.get, E.eval, hv15]
  have hw1_14 : w1.getReg .x14 = W (dpDegree w p (k + 1)) := by
    simp only [w1, SymState.toState_getReg, dpRetBlk.res, RegFile.get, E.eval, BinOp.eval, hv14, hv12,
      WDp.degree_succ hw p k]
    rw [W_add, W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
  refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hsv.trans hrRet).trans hrJ) (by omega) (by omega), by rw [hw1_1]; rfl,
    (hvpres.mono (by decide)).trans (hw1_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hw1_10, (hw1_pres .x11 (by decide)).trans hv11, (hw1_pres .x12 (by decide)).trans hv12,
    hw1_13, hw1_14, (hw1_pres .x15 (by decide)).trans hv15,
    fun i hi => (hw1_mem _).trans (hvhr i hi), fun q hq => (hw1_mem q).trans (hvmem q hq)⟩
theorem dpRow_run {im : Image} {pc : Word} (hc : CodeAt im pc dpRowCode)
    {w p k src dst L S : Nat} {s : MachineState}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hWS : widthAt w p k < S) (hSD : S ≤ dpDegree w p k)
    (hpc : s.pc = pc)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h13 : s.getReg .x13 = W L)
    (h14 : s.getReg .x14 = W (dpDegree w p k)) (h15 : s.getReg .x15 = W S)
    (hhr : HalfRow s w p k src L)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∃ t, Steps im s (dpRowCost (widthAt w p k) L S) (dpRowCost (widthAt w p k) L S) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowClob s t ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k) ∧ t.getReg .x13 = W S ∧
      t.getReg .x14 = W (dpDegree w p (k + 1)) ∧ t.getReg .x15 = W S ∧
      HalfRow t w p (k + 1) dst S ∧
      MemEqOutside [(dst, dst + 8 * S)] s t := by
  have hm := mem24
  set Ww := widthAt w p k
  set D := dpDegree w p k
  have hWw1 : 1 ≤ Ww := by unfold Ww widthAt; split <;> omega
  have hL_lt : L < 2 ^ 21 := by omega
  have hS_lt : S < 2 ^ 21 := by omega
  have hD_lt : D < 2 ^ 22 := by omega
  have hcI : CodeAt im pc dpInitCode := by simpa [dpInitCode] using CodeAt.sub hc 0 6 (by decide)
  let pI := dpInitBlk.res.pc.eval s + (pc - 0x1000#64)
  let u1 := dpInitBlk.res.st.toState s pI
  have hrI : Steps im s 6 6 u1 := symRun_reloc dpInitBlk rfl hcI s hpc trivial
  have hu1_pc : u1.pc = pc + W 24 := bv_reloc_pc0 pc 24
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pI
  have hu1_p0 : RegsPreserved [.x5, .x6, .x7, .x16, .x28] s u1 := SymState.regsPreserved rfl s pI
  have hu1_pres : RegsPreserved dpBodyClob s u1 := hu1_p0.mono (by decide)
  have hu1_16 : u1.getReg .x16 = W dst := by
    simp only [u1, SymState.toState_getReg, dpInitBlk.res, RegFile.get, E.eval, h11]
  have hu1_5 : u1.getReg .x5 = W (src + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, dpInitBlk.res, RegFile.get, E.eval, h10, Nat.mul_zero, Nat.add_zero]
  have hu1_6 : u1.getReg .x6 = W src := by
    simp only [u1, SymState.toState_getReg, dpInitBlk.res, RegFile.get, E.eval, h10]
  have hu1_7 : u1.getReg .x7 = 0#64 := rfl
  have hu1_28 : u1.getReg .x28 = W (dst + 8 * Ww) := by
    simp only [u1, SymState.toState_getReg, dpInitBlk.res, RegFile.get, E.eval, BinOp.eval, h11, h12]
    rw [W_shl3 (by omega), W_add]
  obtain ⟨u2, hrP1, hu2_pc, hu2_p1, hu2_5, hu2_11, hu2_7, hu2_w1, hu2_m1⟩ :=
    dp_p1_loop (CodeAt.sub hc 6 6 (by decide)) hw hWL Ww 0 u1 hWw1 (Nat.zero_add Ww) hu1_pc
      hu1_5 (by simpa using (hu1_p0 .x11 (by decide)).trans h11) (by rw [if_pos rfl]; exact hu1_7)
      hu1_28 (fun i hi => (hu1_mem _).trans (hhr i hi)) hs8 hd8 hsz (by omega) (by omega)
  have hu2_pres : RegsPreserved dpBodyClob s u2 :=
    hu1_pres.trans (hu2_p1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu2_m : MemEqOutside [(dst, dst + 8 * Ww)] s u2 := fun q hq =>
    (hu2_m1 q (by simpa using hq)).trans (hu1_mem q)
  have hu2_6 : u2.getReg .x6 = W src := (hu2_p1 .x6 (by decide)).trans hu1_6
  have hu2_16 : u2.getReg .x16 = W dst := (hu2_p1 .x16 (by decide)).trans hu1_16
  have hu2_hr : HalfRow u2 w p k src L := hhr.keep hu2_m hsz (by omega)
  set m2 := min S L
  have hm2_ge : Ww ≤ m2 := by unfold m2; omega
  have hm2_leL : m2 ≤ L := Nat.min_le_right S L
  have hm2_leS : m2 ≤ S := Nat.min_le_left S L
  have ⟨u3, hrM2, hu3_pc, hu3_pres, hu3_28, hu3_mem⟩ :
      ∃ u3, Steps im u2 (if L < S then 2 else 3) (if L < S then 2 else 3) u3 ∧
        u3.pc = pc + W 60 ∧ RegsPreserved [.x28] u2 u3 ∧ u3.getReg .x28 = W m2 ∧
        ∀ q, u3.getMem q = u2.getMem q := by
    have hcMA : CodeAt im (pc + W 48) dpM2ACode := CodeAt.sub hc 12 2 (by decide)
    let pA := dpM2ABlk.res.pc.eval u2 + ((pc + W 48) - 0x1000#64)
    let vA := dpM2ABlk.res.st.toState u2 pA
    have hrMA : Steps im u2 2 2 vA := symRun_reloc dpM2ABlk rfl hcMA u2 hu2_pc trivial
    have hvA_mem : ∀ q, vA.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pA
    have hvA_pres : RegsPreserved [.x28] u2 vA := SymState.regsPreserved rfl u2 pA
    have hvA_13 : u2.getReg .x13 = W L := (hu2_pres .x13 (by decide)).trans h13
    have hvA_15 : u2.getReg .x15 = W S := (hu2_pres .x15 (by decide)).trans h15
    have hvA_28 : vA.getReg .x28 = W L := by
      simp only [vA, SymState.toState_getReg, dpM2ABlk.res, RegFile.get, E.eval, hvA_13]
    have hvA_pc : vA.pc = if L < S then pc + W 60 else pc + W 56 := by
      dsimp only [vA, SymState.toState_pc, pA]
      simp only [dpM2ABlk.res, E.eval, BinOp.eval, CmpOp.eval, hvA_13, hvA_15]
      rw [W_slt_iff (by omega) (by omega)]
      by_cases hlt : L < S
      · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]
        simpa only [show 4 * (12 + 3) = 60 from rfl] using rel_pc pc 12 3
      · rw [decide_eq_false hlt, if_neg (by decide), if_neg hlt]
        simpa only [show 4 * (12 + 2) = 56 from rfl] using rel_pc pc 12 2
    by_cases hlt : L < S
    · rw [if_pos hlt] at hvA_pc ⊢
      exact ⟨vA, hrMA, hvA_pc, hvA_pres, by rw [hvA_28]; unfold m2; rw [Nat.min_eq_right (by omega)], hvA_mem⟩
    · rw [if_neg hlt] at hvA_pc ⊢
      have hcMB : CodeAt im (pc + W 56) dpM2BCode := CodeAt.sub hc 14 1 (by decide)
      let pB := dpM2BBlk.res.pc.eval vA + ((pc + W 56) - 0x1000#64)
      let vB := dpM2BBlk.res.st.toState vA pB
      have hrMB : Steps im vA 1 1 vB := symRun_reloc dpM2BBlk rfl hcMB vA hvA_pc trivial
      have hvB_pc : vB.pc = pc + W 60 := by
        exact rel_pc pc 14 1
      have hvB_28 : vB.getReg .x28 = W S := by
        simp only [vB, SymState.toState_getReg, dpM2BBlk.res, RegFile.get, E.eval,
          hvA_pres .x15 (by decide), hvA_15]
      exact ⟨vB, hrMA.trans hrMB, hvB_pc,
        hvA_pres.trans (SymState.regsPreserved rfl vA pB) (fun _ h => h) (fun _ h => h),
        by rw [hvB_28]; unfold m2; rw [Nat.min_eq_left (by omega)],
        fun q => (SymState.memEq_of_nil rfl vA pB q).trans (hvA_mem q)⟩
  have hcMC : CodeAt im (pc + W 60) dpM2CCode := CodeAt.sub hc 15 4 (by decide)
  let pC := dpM2CBlk.res.pc.eval u3 + ((pc + W 60) - 0x1000#64)
  let u4 := dpM2CBlk.res.st.toState u3 pC
  have hrMC : Steps im u3 4 4 u4 := symRun_reloc dpM2CBlk rfl hcMC u3 hu3_pc trivial
  have hu4_mem : ∀ q, u4.getMem q = u2.getMem q := fun q => (SymState.memEq_of_nil rfl u3 pC q).trans (hu3_mem q)
  have hu4_pres_u2 : RegsPreserved [.x28, .x31] u2 u4 :=
    (hu3_pres.mono (by decide)).trans (SymState.regsPreserved rfl u3 pC) (fun _ h => h) (fun _ h => h)
  have hu4_28 : u4.getReg .x28 = W (dst + 8 * m2) := by
    simp only [u4, SymState.toState_getReg, dpM2CBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu3_pres .x16 (by decide), hu2_16, hu3_28]
    rw [W_shl3 (by omega), W_add]
  have hu4_31 : u4.getReg .x31 = W (dst + 8 * m2 - 8) := by
    simp only [u4, SymState.toState_getReg, dpM2CBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu3_pres .x16 (by decide), hu2_16, hu3_28]
    rw [W_shl3 (by omega), W_add, W_sub8 (by omega) (by omega)]
  set n2 := m2 - Ww
  have hu4_pc : u4.pc = if 2 ≤ n2 then pc + W 76 else pc + W 132 := by
    dsimp only [u4, SymState.toState_pc, pC]
    simp only [dpM2CBlk.res, E.eval, BinOp.eval, CmpOp.eval,
      hu3_pres .x11 (by decide), hu2_11, hu3_pres .x16 (by decide), hu2_16, hu3_28]
    rw [W_shl3 (by omega), W_add, W_sub8 (by omega) (by omega), W_ult_iff (by omega) (by omega)]
    by_cases h2 : 2 ≤ n2
    · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos h2]
      simpa only [show 4 * (15 + 4) = 76 from rfl] using rel_pc pc 15 4
    · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg h2]
      simpa only [show 4 * (15 + 18) = 132 from rfl] using rel_pc pc 15 18
  have ⟨u5, hrP2x, hu5_pc, hu5_pres, hu5_5, hu5_6, hu5_11, hu5_7, hu5_w, hu5_m⟩ :
      ∃ u5, Steps im u4 (14 * (n2 / 2)) (14 * (n2 / 2)) u5 ∧ u5.pc = pc + W 132 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x17, .x29, .x30] u4 u5 ∧
        u5.getReg .x5 = W (src + 8 * (Ww + 2 * (n2 / 2))) ∧
        u5.getReg .x6 = W (src + 8 * (2 * (n2 / 2))) ∧
        u5.getReg .x11 = W (dst + 8 * (Ww + 2 * (n2 / 2))) ∧
        u5.getReg .x7 = W (WDp.count w p (k + 1) (Ww + 2 * (n2 / 2) - 1)) ∧
        (∀ i < 2 * (n2 / 2), u5.getMem (W (dst + 8 * (Ww + i))) = W (WDp.count w p (k + 1) (Ww + i))) ∧
        MemEqOutside [(dst + 8 * Ww, dst + 8 * (Ww + 2 * (n2 / 2)))] u4 u5 := by
    by_cases h2 : 2 ≤ n2
    · rw [if_pos h2] at hu4_pc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht6, ht11, ht7, htw, htm⟩ :=
        dp_p2x_loop (CodeAt.sub hc 19 14 (by decide)) hw hm2_leL (n2 / 2) Ww u4 (by omega) le_rfl
          (by omega) (by omega) hu4_pc ((hu4_pres_u2 .x5 (by decide)).trans hu2_5)
          (by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact (hu4_pres_u2 .x6 (by decide)).trans hu2_6)
          ((hu4_pres_u2 .x11 (by decide)).trans hu2_11)
          ((hu4_pres_u2 .x7 (by decide)).trans hu2_7) hu4_31
          (fun i hi => (hu4_mem _).trans (hu2_hr i hi)) hs8 hd8 hsz (by omega) (by omega)
      exact ⟨t, hrt, htpc, htpres, ht5, by rw [ht6]; exact congrArg W (by omega),
        ht11, ht7, htw, htm⟩
    · rw [if_neg h2] at hu4_pc
      have hz : n2 / 2 = 0 := by omega
      rw [hz, Nat.mul_zero, Nat.add_zero]
      exact ⟨u4, Steps.refl _, hu4_pc, fun _ _ => rfl,
        (hu4_pres_u2 .x5 (by decide)).trans hu2_5,
        by simpa using (hu4_pres_u2 .x6 (by decide)).trans hu2_6,
        (hu4_pres_u2 .x11 (by decide)).trans hu2_11,
        (hu4_pres_u2 .x7 (by decide)).trans hu2_7,
        fun _ hi => by omega, fun _ _ => rfl⟩
  have hcRC : CodeAt im (pc + W 132) dpP2RChk := CodeAt.sub hc 33 1 (by decide)
  let pRC := dpP2RChkB.res.pc.eval u5 + ((pc + W 132) - 0x1000#64)
  let u6 := dpP2RChkB.res.st.toState u5 pRC
  have hrRC : Steps im u5 1 1 u6 := symRun_reloc dpP2RChkB rfl hcRC u5 hu5_pc trivial
  have hu6_mem : ∀ q, u6.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 pRC
  have hu6_reg : ∀ r, u6.getReg r = u5.getReg r := fun r =>
    SymState.regsPreserved (clob := []) rfl u5 pRC r (by simp)
  have hu5_28 : u5.getReg .x28 = W (dst + 8 * m2) := (hu5_pres .x28 (by decide)).trans hu4_28
  have hu6_pc : u6.pc = if n2 % 2 = 0 then pc + W 168 else pc + W 136 := by
    dsimp only [u6, SymState.toState_pc, pRC]
    simp only [dpP2RChkB.res, E.eval, BinOp.eval, CmpOp.eval, hu5_11, hu5_28]
    rw [W_beq_iff (by omega) (by omega)]
    by_cases hmod : n2 % 2 = 0
    · rw [decide_eq_true (by omega), if_pos rfl, if_pos hmod]
      simpa only [show 4 * (33 + 9) = 168 from rfl] using rel_pc pc 33 9
    · rw [decide_eq_false (by omega), if_neg (by decide), if_neg hmod]
      simpa only [show 4 * (33 + 1) = 136 from rfl] using rel_pc pc 33 1
  have ⟨u7, hrP2r, hu7_pc, hu7_pres, hu7_6, hu7_11, hu7_7, hu7_w2, hu7_m2⟩ :
      ∃ u7, Steps im u6 (8 * (n2 % 2)) (8 * (n2 % 2)) u7 ∧ u7.pc = pc + W 168 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u6 u7 ∧
        u7.getReg .x6 = W (src + 8 * (m2 - Ww)) ∧
        u7.getReg .x11 = W (dst + 8 * m2) ∧
        u7.getReg .x7 = W (WDp.count w p (k + 1) (m2 - 1)) ∧
        (∀ i < n2, u7.getMem (W (dst + 8 * (Ww + i))) = W (WDp.count w p (k + 1) (Ww + i))) ∧
        MemEqOutside [(dst + 8 * Ww, dst + 8 * m2)] u4 u7 := by
    by_cases hmod : n2 % 2 = 0
    · rw [if_pos hmod] at hu6_pc
      rw [hmod, Nat.mul_zero]
      have he : Ww + 2 * (n2 / 2) = m2 := by omega
      refine ⟨u6, Steps.refl _, hu6_pc, fun _ _ => rfl,
        by rw [hu6_reg, hu5_6]; exact congrArg W (by omega),
        by rw [hu6_reg, hu5_11, he],
        by rw [hu6_reg, hu5_7, he],
        fun i hi => (hu6_mem _).trans (hu5_w i (by omega)),
        fun q hq => (hu6_mem q).trans (hu5_m q (by rwa [he]))⟩
    · rw [if_neg hmod] at hu6_pc
      have hm1 : n2 % 2 = 1 := by omega
      have hx : Ww + 2 * (n2 / 2) = m2 - 1 := by omega
      have hcRm : CodeAt im (pc + W 136) dpP2Rem := CodeAt.sub hc 34 8 (by decide)
      have hu6_5 : u6.getReg .x5 = W (src + 8 * (m2 - 1)) := by rw [hu6_reg, hu5_5, hx]
      have hu6_6 : u6.getReg .x6 = W (src + 8 * (m2 - 1 - Ww)) := by
        rw [hu6_reg, hu5_6]; exact congrArg W (by omega)
      have hu6_11 : u6.getReg .x11 = W (dst + 8 * (m2 - 1)) := by rw [hu6_reg, hu5_11, hx]
      have hu6_7 : u6.getReg .x7 = W (WDp.count w p (k + 1) (m2 - 2)) := by
        rw [hu6_reg, hu5_7]; exact congrArg (fun n => W (WDp.count w p (k + 1) n)) (by omega)
      have hu6_hr : HalfRow u6 w p k src L := fun i hi =>
        (hu6_mem _).trans ((read_away hu5_m (by omega) (by omega)).trans ((hu4_mem _).trans (hu2_hr i hi)))
      let pRm := dpP2RemBlk.res.pc.eval u6 + ((pc + W 136) - 0x1000#64)
      let v7 := dpP2RemBlk.res.st.toState u6 pRm
      have hrRm : Steps im u6 8 8 v7 := symRun_reloc dpP2RemBlk rfl hcRm u6 hu6_pc (by
        simp only [Result.obligs, dpP2RemBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hu6_5, hu6_6, hu6_11, W]
        refine ⟨safeWord (by omega) (by decide) (by omega),
                safeWord (by omega) (by decide) (by omega),
                safeWord (by omega) (by decide) (by omega)⟩)
      have hacc : u6.getReg .x7 + u6.getMem (W (src + 8 * (m2 - 1))) -
          u6.getMem (W (src + 8 * (m2 - 1 - Ww))) = W (WDp.count w p (k + 1) (m2 - 1)) := by
        rw [hu6_7, hu6_hr (m2 - 1) (by omega), hu6_hr (m2 - 1 - Ww) (by omega)]
        simpa only [show m2 - 2 + 1 = m2 - 1 by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := m2 - 2) (by omega)
      have hv7_pc : v7.pc = pc + W 168 := by
        exact rel_pc pc 34 8
      have hv7_w : v7.getMem (W (dst + 8 * (m2 - 1))) = W (WDp.count w p (k + 1) (m2 - 1)) := by
        simp only [v7, SymState.toState_getMem, dpP2RemBlk.res, memEval, Addr.eval, E.eval,
          hu6_5, hu6_6, hu6_11, BitVec.add_zero, if_true]; exact hacc
      have hv7_m : MemEqOutside [(dst + 8 * (m2 - 1), dst + 8 * m2)] u6 v7 := by
        have h1 : MemEqOutside [(dst + 8 * (m2 - 1), dst + 8 * (m2 - 1) + 8)] u6 v7 := by
          apply region u6 pRm .x11 hu6_11 (len := 8) (by omega)
          intro kv hk
          simp only [dpP2RemBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
          exact ⟨0, by decide, hk ▸ rfl⟩
        rw [show dst + 8 * (m2 - 1) + 8 = dst + 8 * m2 by omega] at h1
        exact h1
      have hm_all : MemEqOutside [(dst + 8 * Ww, dst + 8 * m2)] u4 v7 :=
        mem_trans_single (by rw [hx] at hu5_m; exact fun q hq => (hu6_mem q).trans (hu5_m q hq))
          hv7_m (by omega) (by omega)
      refine ⟨v7, by rw [hm1]; exact hrRm, hv7_pc, SymState.regsPreserved rfl u6 pRm,
        by simp only [v7, SymState.toState_getReg, dpP2RemBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_6]; rw [W_add]; exact congrArg W (by omega),
        by simp only [v7, SymState.toState_getReg, dpP2RemBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_11]; rw [W_add]; exact congrArg W (by omega),
        by simp only [v7, SymState.toState_getReg, dpP2RemBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_5, hu6_6]; exact hacc,
        ?_, hm_all⟩
      intro i hi
      by_cases hil : i < 2 * (n2 / 2)
      · exact (read_away hv7_m (by omega) (.inl (by omega))).trans ((hu6_mem _).trans (hu5_w i hil))
      · have hie : Ww + i = m2 - 1 := by omega
        rw [hie]; exact hv7_w
  have hu7_pres_s : RegsPreserved dpBodyClob s u7 :=
    hu2_pres.trans ((hu4_pres_u2.mono (by decide)).trans
      ((hu5_pres.mono (by decide)).trans
        (RegsPreserved.trans (fun r _ => hu6_reg r) (hu7_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu7_mem_s : MemEqOutside [(dst, dst + 8 * m2)] s u7 :=
    mem_trans_single hu2_m (fun q hq => (hu7_m2 q hq).trans (hu4_mem q)) (by omega) (by omega)
  have hu7_hr_out : HalfRow u7 w p (k + 1) dst m2 := by
    intro i hi
    by_cases hiw : i < Ww
    · exact (read_away hu7_m2 (by omega) (.inl (by omega))).trans ((hu4_mem _).trans (by simpa using hu2_w1 i hiw))
    · simpa only [show Ww + (i - Ww) = i by omega] using hu7_w2 (i - Ww) (by omega)
  have hu7_hr_in : HalfRow u7 w p k src L := hhr.keep hu7_mem_s hsz (by omega)
  have hu7_16 : u7.getReg .x16 = W dst :=
    (hu7_pres .x16 (by decide)).trans ((hu6_reg .x16).trans ((hu5_pres .x16 (by decide)).trans
      ((hu4_pres_u2 .x16 (by decide)).trans hu2_16)))
  have hst7 : Steps im s (6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2))
      (6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2)) u7 :=
    Steps.of_eq ((((((hrI.trans hrP1).trans hrM2).trans hrMC).trans hrP2x).trans hrRC).trans hrP2r)
      (by omega) (by omega)
  have hcEC : CodeAt im (pc + W 168) dpEndChk := CodeAt.sub hc 42 3 (by decide)
  let pEC := dpEndChkB.res.pc.eval u7 + ((pc + W 168) - 0x1000#64)
  let u8 := dpEndChkB.res.st.toState u7 pEC
  have hrEC : Steps im u7 3 3 u8 := symRun_reloc dpEndChkB rfl hcEC u7 hu7_pc trivial
  have hu8_mem : ∀ q, u8.getMem q = u7.getMem q := SymState.memEq_of_nil rfl u7 pEC
  have hu8_pres_u7 : RegsPreserved [.x17] u7 u8 := SymState.regsPreserved rfl u7 pEC
  have hu8_pres_s : RegsPreserved dpBodyClob s u8 :=
    hu7_pres_s.trans (hu8_pres_u7.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu8_17 : u8.getReg .x17 = W (dst + 8 * S) := by
    simp only [u8, SymState.toState_getReg, dpEndChkB.res, RegFile.get, E.eval, BinOp.eval,
      hu7_16, (hu7_pres_s .x15 (by decide)).trans h15]
    rw [W_shl3 (by omega), W_add]
  have hu8_pc : u8.pc = if S ≤ L then pc + W 300 else pc + W 180 := by
    dsimp only [u8, SymState.toState_pc, pEC]
    simp only [dpEndChkB.res, E.eval, BinOp.eval, CmpOp.eval, hu7_11, hu7_16,
      (hu7_pres_s .x15 (by decide)).trans h15]
    rw [W_shl3 (by omega), W_add, W_beq_iff (by omega) (by omega)]
    by_cases hSL : S ≤ L
    · have hmS : m2 = S := Nat.min_eq_left hSL
      rw [decide_eq_true (by omega), if_pos rfl, if_pos hSL]
      simpa only [show 4 * (42 + 33) = 300 from rfl] using rel_pc pc 42 33
    · have hmL : m2 = L := Nat.min_eq_right (by omega)
      rw [decide_eq_false (by omega), if_neg (by decide), if_neg hSL]
      simpa only [show 4 * (42 + 3) = 180 from rfl] using rel_pc pc 42 3
  by_cases hSL : S ≤ L
  · -- Done after Phase 2!
    rw [if_pos hSL] at hu8_pc
    have hmS : m2 = S := Nat.min_eq_left hSL
    have hcost : dpRowCost Ww L S =
        (6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3) + 5 := by
      unfold dpRowCost; simp only [hSL, if_true]; omega
    rw [hcost]
    exact dpRow_finish hc hw (by omega) h12 h14 h15 (hst7.trans hrEC) hu8_pc hu8_pres_s
      ((hu8_pres_u7 .x16 (by decide)).trans hu7_16)
      (by rw [hu8_pres_u7 .x11 (by decide), hu7_11, hmS])
      (by rw [hmS] at hu7_hr_out; exact fun i hi => (hu8_mem _).trans (hu7_hr_out i hi))
      (by rw [hmS] at hu7_mem_s; exact fun q hq => (hu8_mem q).trans (hu7_mem_s q hq))
  · -- Phase 3 (L < S)
    rw [if_neg hSL] at hu8_pc
    have hmL : m2 = L := Nat.min_eq_right (by omega)
    set m3 := min S (Ww + L)
    have ⟨u9, hrM3, hu9_pc, hu9_pres, hu9_5, hu9_28, hu9_mem⟩ :
        ∃ u9, Steps im u8 ((if Ww + L < S then 5 else 6) + 2) ((if Ww + L < S then 5 else 6) + 2) u9 ∧
          u9.pc = pc + W 212 ∧ RegsPreserved [.x5, .x28] u8 u9 ∧
          u9.getReg .x5 = W (src + 8 * (D - L)) ∧ u9.getReg .x28 = W (dst + 8 * m3) ∧
          ∀ q, u9.getMem q = u8.getMem q := by
      have hc3A : CodeAt im (pc + W 180) dpM3ACode := CodeAt.sub hc 45 5 (by decide)
      let p3A := dpM3ABlk.res.pc.eval u8 + ((pc + W 180) - 0x1000#64)
      let vA := dpM3ABlk.res.st.toState u8 p3A
      have hr3A : Steps im u8 5 5 vA := symRun_reloc dpM3ABlk rfl hc3A u8 hu8_pc trivial
      have hvA_mem : ∀ q, vA.getMem q = u8.getMem q := SymState.memEq_of_nil rfl u8 p3A
      have hvA_pres : RegsPreserved [.x5, .x28] u8 vA := SymState.regsPreserved rfl u8 p3A
      have hu8_10 : u8.getReg .x10 = W src := (hu8_pres_s .x10 (by decide)).trans h10
      have hu8_12 : u8.getReg .x12 = W Ww := (hu8_pres_s .x12 (by decide)).trans h12
      have hu8_13 : u8.getReg .x13 = W L := (hu8_pres_s .x13 (by decide)).trans h13
      have hu8_14 : u8.getReg .x14 = W D := (hu8_pres_s .x14 (by decide)).trans h14
      have hu8_15 : u8.getReg .x15 = W S := (hu8_pres_s .x15 (by decide)).trans h15
      have hvA_5 : vA.getReg .x5 = W (src + 8 * (D - L)) := by
        simp only [vA, SymState.toState_getReg, dpM3ABlk.res, RegFile.get, E.eval, BinOp.eval,
          hu8_10, hu8_13, hu8_14]
        rw [W_sub (by omega : L ≤ D), W_shl3 (by omega), W_add]
      have hvA_28 : vA.getReg .x28 = W (Ww + L) := by
        simp only [vA, SymState.toState_getReg, dpM3ABlk.res, RegFile.get, E.eval, BinOp.eval,
          hu8_12, hu8_13, W_add]
      have hvA_pc : vA.pc = if Ww + L < S then pc + W 204 else pc + W 200 := by
        dsimp only [vA, SymState.toState_pc, p3A]
        simp only [dpM3ABlk.res, E.eval, BinOp.eval, CmpOp.eval, hu8_12, hu8_13, hu8_15, W_add]
        rw [W_slt_iff (by omega) (by omega)]
        by_cases hlt : Ww + L < S
        · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]
          simpa only [show 4 * (45 + 6) = 204 from rfl] using rel_pc pc 45 6
        · rw [decide_eq_false hlt, if_neg (by decide), if_neg hlt]
          simpa only [show 4 * (45 + 5) = 200 from rfl] using rel_pc pc 45 5
      have ⟨vB, hr3B, hvB_pc, hvB_pres, hvB_5, hvB_28, hvB_mem⟩ :
          ∃ vB, Steps im u8 (if Ww + L < S then 5 else 6) (if Ww + L < S then 5 else 6) vB ∧
            vB.pc = pc + W 204 ∧ RegsPreserved [.x5, .x28] u8 vB ∧
            vB.getReg .x5 = W (src + 8 * (D - L)) ∧ vB.getReg .x28 = W m3 ∧
            ∀ q, vB.getMem q = u8.getMem q := by
        by_cases hlt : Ww + L < S
        · rw [if_pos hlt] at hvA_pc ⊢
          exact ⟨vA, hr3A, hvA_pc, hvA_pres, hvA_5, by rw [hvA_28]; unfold m3; rw [Nat.min_eq_right (by omega)], hvA_mem⟩
        · rw [if_neg hlt] at hvA_pc ⊢
          have hc3B : CodeAt im (pc + W 200) dpM3BCode := CodeAt.sub hc 50 1 (by decide)
          let p3B := dpM3BBlk.res.pc.eval vA + ((pc + W 200) - 0x1000#64)
          let vB := dpM3BBlk.res.st.toState vA p3B
          have hr3B : Steps im vA 1 1 vB := symRun_reloc dpM3BBlk rfl hc3B vA hvA_pc trivial
          have hvB_pres : RegsPreserved [.x28] vA vB := SymState.regsPreserved (clob := [.x28]) rfl vA p3B
          exact ⟨vB, hr3A.trans hr3B,
            rel_pc pc 50 1,
            hvA_pres.trans (hvB_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
            (hvB_pres .x5 (by decide)).trans hvA_5,
            by simp only [vB, SymState.toState_getReg, dpM3BBlk.res, RegFile.get, E.eval,
                 hvA_pres .x15 (by decide), hu8_15]; unfold m3; rw [Nat.min_eq_left (by omega)],
            fun q => (SymState.memEq_of_nil rfl vA p3B q).trans (hvA_mem q)⟩
      have hc3C : CodeAt im (pc + W 204) dpM3CCode := CodeAt.sub hc 51 2 (by decide)
      let p3C := dpM3CBlk.res.pc.eval vB + ((pc + W 204) - 0x1000#64)
      let vC := dpM3CBlk.res.st.toState vB p3C
      have hr3C : Steps im vB 2 2 vC := symRun_reloc dpM3CBlk rfl hc3C vB hvB_pc trivial
      have hvC_pres : RegsPreserved [.x28] vB vC := SymState.regsPreserved rfl vB p3C
      have hvB_16 : vB.getReg .x16 = W dst := (hvB_pres .x16 (by decide)).trans ((hu8_pres_u7 .x16 (by decide)).trans hu7_16)
      exact ⟨vC, hr3B.trans hr3C,
        rel_pc pc 51 2,
        hvB_pres.trans (hvC_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
        (hvC_pres .x5 (by decide)).trans hvB_5,
        by simp only [vC, SymState.toState_getReg, dpM3CBlk.res, RegFile.get, E.eval, BinOp.eval,
             hvB_16, hvB_28]; rw [W_shl3 (by omega), W_add],
        fun q => (SymState.memEq_of_nil rfl vB p3C q).trans (hvB_mem q)⟩
    obtain ⟨u10, hrP3, hu10_pc, hu10_pres, hu10_5, hu10_11, hu10_7, hu10_w3, hu10_m3⟩ :=
      dp_p3_loop (m3 := m3) (CodeAt.sub hc 53 9 (by decide)) hw hl (by unfold m3; omega) (Nat.min_le_right ..)
        (m3 - L) L u9 (by unfold m3; omega) le_rfl (by unfold m3; omega) hWL hu9_pc hu9_5
        (by rw [hu9_pres .x6 (by decide), hu8_pres_u7 .x6 (by decide), hu7_6, hmL])
        (by rw [hu9_pres .x11 (by decide), hu8_pres_u7 .x11 (by decide), hu7_11, hmL])
        (by rw [hu9_pres .x7 (by decide), hu8_pres_u7 .x7 (by decide), hu7_7, hmL])
        hu9_28 (fun i hi => (hu9_mem _).trans ((hu8_mem _).trans (hu7_hr_in i hi)))
        hs8 hd8 hsz (by unfold m3; omega) (by unfold m3; omega)
    have hu10_pres_s : RegsPreserved dpBodyClob s u10 :=
      hu8_pres_s.trans ((hu9_pres.mono (by decide)).trans (hu10_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have hu10_mem_s : MemEqOutside [(dst, dst + 8 * m3)] s u10 :=
      mem_trans_single (by rw [hmL] at hu7_mem_s; exact fun q hq => (hu9_mem q).trans ((hu8_mem q).trans (hu7_mem_s q hq)))
        hu10_m3 (by omega) (by unfold m3; omega)
    have hu10_hr_out : HalfRow u10 w p (k + 1) dst m3 := by
      intro i hi
      by_cases hiL : i < L
      · exact (read_away hu10_m3 (by omega) (.inl (by omega))).trans
          ((hu9_mem _).trans ((hu8_mem _).trans (by rw [hmL] at hu7_hr_out; exact hu7_hr_out i hiL)))
      · simpa only [show L + (i - L) = i by omega] using hu10_w3 (i - L) (by omega)
    have hu10_16 : u10.getReg .x16 = W dst :=
      (hu10_pres .x16 (by decide)).trans ((hu9_pres .x16 (by decide)).trans
        ((hu8_pres_u7 .x16 (by decide)).trans hu7_16))
    have hu10_17 : u10.getReg .x17 = W (dst + 8 * S) :=
      (hu10_pres .x17 (by decide)).trans ((hu9_pres .x17 (by decide)).trans hu8_17)
    have hc3D : CodeAt im (pc + W 248) dpP3Done := CodeAt.sub hc 62 1 (by decide)
    let p3D := dpP3DoneB.res.pc.eval u10 + ((pc + W 248) - 0x1000#64)
    let u11 := dpP3DoneB.res.st.toState u10 p3D
    have hr3D : Steps im u10 1 1 u11 := symRun_reloc dpP3DoneB rfl hc3D u10 hu10_pc trivial
    have hu11_mem : ∀ q, u11.getMem q = u10.getMem q := SymState.memEq_of_nil rfl u10 p3D
    have hu11_reg : ∀ r, u11.getReg r = u10.getReg r := fun r =>
      SymState.regsPreserved (clob := []) rfl u10 p3D r (by simp)
    have hu11_pc : u11.pc = if S ≤ Ww + L then pc + W 300 else pc + W 252 := by
      dsimp only [u11, SymState.toState_pc, p3D]
      simp only [dpP3DoneB.res, E.eval, BinOp.eval, CmpOp.eval, hu10_11, hu10_17]
      rw [W_beq_iff (by omega) (by omega)]
      by_cases hSWL : S ≤ Ww + L
      · have hm3S : m3 = S := Nat.min_eq_left hSWL
        rw [decide_eq_true (by omega), if_pos rfl, if_pos hSWL]
        simpa only [show 4 * (62 + 13) = 300 from rfl] using rel_pc pc 62 13
      · have hm3W : m3 = Ww + L := Nat.min_eq_right (by omega)
        rw [decide_eq_false (by omega), if_neg (by decide), if_neg hSWL]
        simpa only [show 4 * (62 + 1) = 252 from rfl] using rel_pc pc 62 1
    have hst11 : Steps im s
        ((6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3) +
          ((if Ww + L < S then 5 else 6) + 2 + 9 * (m3 - L) + 1))
        ((6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3) +
          ((if Ww + L < S then 5 else 6) + 2 + 9 * (m3 - L) + 1)) u11 :=
      Steps.of_eq ((((hst7.trans hrEC).trans hrM3).trans hrP3).trans hr3D) (by omega) (by omega)
    by_cases hSWL : S ≤ Ww + L
    · rw [if_pos hSWL] at hu11_pc
      have hm3S : m3 = S := Nat.min_eq_left hSWL
      have hcost : dpRowCost Ww L S =
          ((6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3) +
            ((if Ww + L < S then 5 else 6) + 2 + 9 * (m3 - L) + 1)) + 5 := by
        unfold dpRowCost; simp only [hSL, hSWL, if_false, if_true]; omega
      rw [hcost]
      exact dpRow_finish hc hw (by omega) h12 h14 h15 hst11 hu11_pc
        (fun r hr => (hu11_reg r).trans (hu10_pres_s r hr))
        ((hu11_reg .x16).trans hu10_16) (by rw [hu11_reg .x11, hu10_11, hm3S])
        (by rw [hm3S] at hu10_hr_out; exact fun i hi => (hu11_mem _).trans (hu10_hr_out i hi))
        (by rw [hm3S] at hu10_mem_s; exact fun q hq => (hu11_mem q).trans (hu10_mem_s q hq))
    · -- Phase 4 (Ww + L < S)
      rw [if_neg hSWL] at hu11_pc
      have hm3W : m3 = Ww + L := Nat.min_eq_right (by omega)
      have hc4I : CodeAt im (pc + W 252) dpP4Init := CodeAt.sub hc 63 3 (by decide)
      let p4I := dpP4InitB.res.pc.eval u11 + ((pc + W 252) - 0x1000#64)
      let u12 := dpP4InitB.res.st.toState u11 p4I
      have hr4I : Steps im u11 3 3 u12 := symRun_reloc dpP4InitB rfl hc4I u11 hu11_pc trivial
      have hu12_pc : u12.pc = pc + W 264 := by
        exact rel_pc pc 63 3
      have hu12_mem : ∀ q, u12.getMem q = u10.getMem q := fun q => (SymState.memEq_of_nil rfl u11 p4I q).trans (hu11_mem q)
      have hu12_pres : RegsPreserved [.x6] u11 u12 := SymState.regsPreserved rfl u11 p4I
      have hu12_6 : u12.getReg .x6 = W (src + 8 * (D - L)) := by
        simp only [u12, SymState.toState_getReg, dpP4InitB.res, RegFile.get, E.eval, BinOp.eval,
          hu11_reg, (hu10_pres_s .x10 (by decide)).trans h10, (hu10_pres_s .x13 (by decide)).trans h13,
          (hu10_pres_s .x14 (by decide)).trans h14]
        rw [W_sub (by omega : L ≤ D), W_shl3 (by omega), W_add]
      obtain ⟨u13, hrP4, hu13_pc, hu13_pres, hu13_11, hu13_w4, hu13_m4⟩ :=
        dp_p4_loop (CodeAt.sub hc 66 9 (by decide)) hw hl hSD (S - (Ww + L)) (Ww + L) u12
          (by omega) le_rfl (by omega) hu12_pc
          (by rw [hu12_pres .x5 (by decide), hu11_reg, hu10_5, hm3W])
          (by rw [hu12_6]; exact congrArg W (by omega))
          (by rw [hu12_pres .x11 (by decide), hu11_reg, hu10_11, hm3W])
          (by rw [hu12_pres .x7 (by decide), hu11_reg, hu10_7, hm3W])
          ((hu12_pres .x17 (by decide)).trans ((hu11_reg .x17).trans hu10_17))
          (hhr.keep (fun q hq => (hu12_mem q).trans (hu10_mem_s q hq)) hsz (by unfold m3; omega))
          hs8 hd8 hsz hdz hsep
      have hcost : dpRowCost Ww L S =
          ((6 + 6 * Ww + (if L < S then 2 else 3) + 4 + 14 * (n2 / 2) + 1 + 8 * (n2 % 2) + 3) +
            ((if Ww + L < S then 5 else 6) + 2 + 9 * (m3 - L) + 1) + 3 + 9 * (S - (Ww + L))) + 5 := by
        unfold dpRowCost; simp only [hSL, hSWL, if_false]; omega
      rw [hcost]
      refine dpRow_finish hc hw (by omega) h12 h14 h15
        (Steps.of_eq ((hst11.trans hr4I).trans hrP4) (by omega) (by omega)) hu13_pc ?_
        ((hu13_pres .x16 (by decide)).trans ((hu12_pres .x16 (by decide)).trans ((hu11_reg .x16).trans hu10_16)))
        hu13_11 ?_ ?_
      · exact (hu10_pres_s.trans
          (RegsPreserved.trans (fun r _ => hu11_reg r)
            ((hu12_pres.mono (by decide)).trans (hu13_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      · intro i hi
        by_cases hiW : i < Ww + L
        · exact (read_away hu13_m4 (by omega) (.inl (by omega))).trans
            ((hu12_mem _).trans (by rw [hm3W] at hu10_hr_out; exact hu10_hr_out i hiW))
        · simpa only [show Ww + L + (i - (Ww + L)) = i by omega] using hu13_w4 (i - (Ww + L)) (by omega)
      · exact mem_trans_single (by rw [hm3W] at hu10_mem_s; exact fun q hq => (hu12_mem q).trans (hu10_mem_s q hq))
          hu13_m4 (by omega) (by omega)
def chainSpan (W : Nat) : Nat → Nat
  | 0 => 1
  | 1 => (W - 1) / 2 + 1
  | k + 2 => ((k + 2) * (W - 1)) / 2 + 1
def chainStart (W : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => chainStart W k + chainSpan W k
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
private abbrev chHeadCode  : List (BitVec 32) := dpChainCode.take 5
private abbrev chFill1Code : List (BitVec 32) := (dpChainCode.drop 5).take 4
private abbrev chMidCode   : List (BitVec 32) := (dpChainCode.drop 9).take 2
private abbrev chRampCode  : List (BitVec 32) := (dpChainCode.drop 11).take 4
private abbrev chSetupCode : List (BitVec 32) := (dpChainCode.drop 15).take 3
private abbrev chIterPre   : List (BitVec 32) := (dpChainCode.drop 18).take 4
private abbrev chIterPost  : List (BitVec 32) := (dpChainCode.drop 23).take 2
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
theorem dpChain_run {im : Image} {pcR : Word}
    (hcR : CodeAt im pcR dpRowCode) (hcC : CodeAt im (pcR + W 320) dpChainCode)
    {w p W0 cnt dst : Nat} {s : MachineState}
    (hw : 1 < w) (hW0 : 4 ≤ W0) (hW_le : W0 ≤ 54) (hcnt : 1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc : s.pc = pcR + W 320)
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
  set pcC := pcR + W 320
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
      have hfCall : fetch im w1 = some (.base (.JAL .x1 2096744#21)) := by
        rw [CodeAt.fetch_at hcC 22 0xe69ff0ef#32 rfl w1 hw1_pc]; rfl
      have hrCall := step_jal hfCall
      let w2 := (w1.setReg .x1 (w1.pc + 4#64)).setPC (w1.pc + signExtend21 2096744#21)
      have hw2_pc : w2.pc = pcR := by
        change w1.pc + signExtend21 2096744#21 = pcR
        rw [hw1_pc]
        exact jal_rel0 pcR 320 88 2096744#21 (by decide)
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
        exact bv_and_not1_of_mod4 (pc_add_mod4 hcC.2.1 92 (by decide))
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
private abbrev ba0Code  : List (BitVec 32) := buildAllDpCode.take 5
private abbrev ba1Code  : List (BitVec 32) := (buildAllDpCode.drop 6).take 1
private abbrev ba2Code  : List (BitVec 32) := (buildAllDpCode.drop 8).take 6
private abbrev ba3Code  : List (BitVec 32) := (buildAllDpCode.drop 15).take 1
private abbrev ba4Code  : List (BitVec 32) := (buildAllDpCode.drop 17).take 2
private abbrev ba5Code  : List (BitVec 32) := (buildAllDpCode.drop 20).take 1
private abbrev ba6Code  : List (BitVec 32) := (buildAllDpCode.drop 22).take 1
private abbrev ba7Code  : List (BitVec 32) := (buildAllDpCode.drop 24).take 4
private abbrev ba8Code  : List (BitVec 32) := (buildAllDpCode.drop 29).take 1
private abbrev ba9Code  : List (BitVec 32) := (buildAllDpCode.drop 31).take 1
private abbrev ba10Code : List (BitVec 32) := (buildAllDpCode.drop 33).take 3
private abbrev ba11Code : List (BitVec 32) := (buildAllDpCode.drop 37).take 5
private abbrev ba12Code : List (BitVec 32) := (buildAllDpCode.drop 43).take 2
private abbrev ba13Code : List (BitVec 32) := (buildAllDpCode.drop 46).take 5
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
theorem buildAllDp_run {im : Image} {pcSub : Word} (hc : CodeAt im pcSub bootDpSub)
    {s : MachineState} (hpc : s.pc = pcSub + W 456) :
    ∃ t, Steps im s 58361 58361 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  have hpc4 : pcSub.toNat % 4 = 0 := hc.2.1
  have hcCopy : CodeAt im pcSub copyWordsCode :=
    code_slice hc 0 8 (by decide) (by rw [show W (4 * 0) = 0#64 from rfl, BitVec.add_zero]) (by decide)
  have hcRow : CodeAt im (pcSub + W 32) dpRowCode :=
    code_slice hc 8 80 (by decide) rfl (by decide)
  have hcChain : CodeAt im ((pcSub + W 32) + W 320) dpChainCode :=
    code_slice hc 88 26 (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have hcB : CodeAt im (pcSub + W 456) buildAllDpCode :=
    code_slice hc 114 53 (by decide) rfl (by decide)
  set pcB := pcSub + W 456
  have hpcB4 : pcB.toNat % 4 = 0 := pc_add_mod4 hpc4 456 (by decide)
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
  have hf0 : fetch im u0 = some (.base (.JAL .x1 2097028#21)) := by
    rw [CodeAt.fetch_at hcB 5 0xf85ff0ef#32 rfl u0 hu0_pc]; rfl
  have hj0 := step_jal hf0
  let v0 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 2097028#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain_run hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 2097028#21 = (pcSub + W 32) + W 320
          rw [hu0_pc, BitVec.add_assoc pcSub (W 32) (W 320)]; exact jal_rel pcSub 456 20 2097028#21 (W 32 + W 320) (by decide))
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
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2096700#21)) := by
    rw [CodeAt.fetch_at hcB 7 0xe3dff0ef#32 rfl u1 hu1_pc]; rfl
  have hj1 := step_jal hf1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2096700#21)
  obtain ⟨s2, hr2, hs2_pc, hs2_pres, _, hs2_11, _, _, _, _, hs2_row, hs2_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 2096700#21 = pcSub + W 32
          rw [hu1_pc]; exact jal_rel pcSub 456 28 2096700#21 (W 32) (by decide))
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
  have hf2 : fetch im u2 = some (.base (.JAL .x1 2096672#21)) := by
    rw [CodeAt.fetch_at hcB 14 0xe21ff0ef#32 rfl u2 hu2_pc]; rfl
  have hj2 := step_jal hf2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 2096672#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 2096672#21 = pcSub + W 32
          rw [hu2_pc]; exact jal_rel pcSub 456 56 2096672#21 (W 32) (by decide))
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
  have hf3 : fetch im u3 = some (.base (.JAL .x1 2096664#21)) := by
    rw [CodeAt.fetch_at hcB 16 0xe19ff0ef#32 rfl u3 hu3_pc]; rfl
  have hj3 := step_jal hf3
  let v3 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 2096664#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 2096664#21 = pcSub + W 32
          rw [hu3_pc]; exact jal_rel pcSub 456 64 2096664#21 (W 32) (by decide))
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
  have hf4 : fetch im u4 = some (.base (.JAL .x1 2096972#21)) := by
    rw [CodeAt.fetch_at hcB 19 0xf4dff0ef#32 rfl u4 hu4_pc]; rfl
  have hj4 := step_jal hf4
  let v4 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2096972#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2096972#21 = (pcSub + W 32) + W 320
          rw [hu4_pc, BitVec.add_assoc pcSub (W 32) (W 320)]; exact jal_rel pcSub 456 76 2096972#21 (W 32 + W 320) (by decide))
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
  have hf5 : fetch im u5 = some (.base (.JAL .x1 2096644#21)) := by
    rw [CodeAt.fetch_at hcB 21 0xe05ff0ef#32 rfl u5 hu5_pc]; rfl
  have hj5 := step_jal hf5
  let v5 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 2096644#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 2096644#21 = pcSub + W 32
          rw [hu5_pc]; exact jal_rel pcSub 456 84 2096644#21 (W 32) (by decide))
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
  have hf6 : fetch im u6 = some (.base (.JAL .x1 2096636#21)) := by
    rw [CodeAt.fetch_at hcB 23 0xdfdff0ef#32 rfl u6 hu6_pc]; rfl
  have hj6 := step_jal hf6
  let v6 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 2096636#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, _, _, _, _, hs7_row, hs7_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 2096636#21 = pcSub + W 32
          rw [hu6_pc]; exact jal_rel pcSub 456 92 2096636#21 (W 32) (by decide))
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
  have hf7 : fetch im u7 = some (.base (.JAL .x1 2096936#21)) := by
    rw [CodeAt.fetch_at hcB 28 0xf29ff0ef#32 rfl u7 hu7_pc]; rfl
  have hj7 := step_jal hf7
  let v7 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 2096936#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      (by decide) (by decide) (by decide) (by decide) (fun j _ => by unfold widthAt; rfl)
      (by change u7.pc + signExtend21 2096936#21 = (pcSub + W 32) + W 320
          rw [hu7_pc, BitVec.add_assoc pcSub (W 32) (W 320)]; exact jal_rel pcSub 456 112 2096936#21 (W 32 + W 320) (by decide))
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
  have hf8 : fetch im u8 = some (.base (.JAL .x1 2096608#21)) := by
    rw [CodeAt.fetch_at hcB 30 0xde1ff0ef#32 rfl u8 hu8_pc]; rfl
  have hj8 := step_jal hf8
  let v8 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 2096608#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 2096608#21 = pcSub + W 32
          rw [hu8_pc]; exact jal_rel pcSub 456 120 2096608#21 (W 32) (by decide))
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
  have hf9 : fetch im u9 = some (.base (.JAL .x1 2096600#21)) := by
    rw [CodeAt.fetch_at hcB 32 0xdd9ff0ef#32 rfl u9 hu9_pc]; rfl
  have hj9 := step_jal hf9
  let v9 := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 2096600#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, hs10_11, _, _, _, _, hs10_row, hs10_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 2096600#21 = pcSub + W 32
          rw [hu9_pc]; exact jal_rel pcSub 456 128 2096600#21 (W 32) (by decide))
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
  have hf10 : fetch im u10 = some (.base (.JAL .x1 2096552#21)) := by
    rw [CodeAt.fetch_at hcB 36 0xda9ff0ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2096552#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, _, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 2096552#21 = pcSub
          rw [hu10_pc]; exact jal_rel0 pcSub 456 144 2096552#21 (by decide))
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
  have hf11 : fetch im u11 = some (.base (.JAL .x1 2096560#21)) := by
    rw [CodeAt.fetch_at hcB 42 0xdb1ff0ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 2096560#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, _, _, _, _, hs12_row, hs12_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 2096560#21 = pcSub + W 32
          rw [hu11_pc]; exact jal_rel pcSub 456 168 2096560#21 (W 32) (by decide))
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
  have hf12 : fetch im u12 = some (.base (.JAL .x1 2096516#21)) := by
    rw [CodeAt.fetch_at hcB 45 0xd85ff0ef#32 rfl u12 hu12_pc]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2096516#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, _, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 2096516#21 = pcSub
          rw [hu12_pc]; exact jal_rel0 pcSub 456 180 2096516#21 (by decide))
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
  have hf13 : fetch im u13 = some (.base (.JAL .x1 2096524#21)) := by
    rw [CodeAt.fetch_at hcB 51 0xd8dff0ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 2096524#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, _, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 2096524#21 = pcSub + W 32
          rw [hu13_pc]; exact jal_rel pcSub 456 204 2096524#21 (W 32) (by decide))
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


theorem vfBuildAllDp_run {im : Image}
    (hcCopy : CodeAt im 0x2b50#64 copyWordsCode)
    (hcRow : CodeAt im 0x24e8#64 dpRowCode)
    (hcChain : CodeAt im 0x2628#64 dpChainCode)
    (hcBLo : CodeAt im 0x2690#64 (vfBuildAllDpLo ++ [0x5e50006f#32]))
    (hcBHi1 : CodeAt im 0x34d4#64 vfBuildAllDpHi1)
    (hcBHi2 : CodeAt im 0x3268#64 vfBuildAllDpHi2)
    {s : MachineState} (hpc : s.pc = 0x2690#64) :
    ∃ t, Steps im s 58363 58363 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  have hpc4 : (0x24c8#64).toNat % 4 = 0 := by decide
  set pcB := 0x24c8#64 + W 456
  have hpcB4 : pcB.toNat % 4 = 0 := pc_add_mod4 hpc4 456 (by decide)
  -- Helper for jal calls inside buildAllDp
  have hret_eq : ∀ k, k % 4 = 0 → (pcB + W k) &&& ~~~1#64 = pcB + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcB4 k hk)
  -- Step 0: ba0 (5w) + jal dpChain (DP43 rows 0..10)
  have hr0 := symRun_reloc ba0Blk rfl (by have := CodeAt.sub hcBLo 0 5 (by decide); simpa [List.drop_zero, ba0Code, vfBuildAllDpLo, vfBuildAllDpCode, buildAllDpCode] using this) s hpc trivial
  let u0 := ba0Blk.res.st.toState s (ba0Blk.res.pc.eval s + (pcB - 0x1000#64))
  have hu0_pc : u0.pc = pcB + W 20 := bv_reloc_pc0 pcB 20
  have hu0_20 : u0.getReg .x20 = s.getReg .x1 := by
    simp only [u0, SymState.toState_getReg, ba0Blk.res, RegFile.get, E.eval]
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hf0 : fetch im u0 = some (.base (.JAL .x1 2097028#21)) := by
    rw [CodeAt.fetch_at hcBLo 5 0xf85ff0ef#32 rfl u0 hu0_pc]; rfl
  have hj0 := step_jal hf0
  let v0 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 2097028#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain_run hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 2097028#21 = (0x24c8#64 + W 32) + W 320
          rw [hu0_pc, BitVec.add_assoc 0x24c8#64 (W 32) (W 320)]; exact jal_rel 0x24c8#64 456 20 2097028#21 (W 32 + W 320) (by decide))
      rfl rfl rfl (by decide) (by decide)
  have hs1_pc' : s1.pc = pcB + W 24 := by
    rw [hs1_pc]; change (u0.pc + 4#64) &&& ~~~1#64 = pcB + W 24
    rw [hu0_pc, BitVec.add_assoc]; exact hret_eq 24 (by decide)
  have hs1_20 : s1.getReg .x20 = s.getReg .x1 := (hs1_pres .x20 (by decide)).trans hu0_20
  -- Step 1: ba1 (1w) + jal dpRow (DP43 row 11, S = 399)
  have hr1a := symRun_reloc ba1Blk rfl (CodeAt.sub hcBLo 6 1 (by decide)) s1 hs1_pc' trivial
  let u1 := ba1Blk.res.st.toState s1 (ba1Blk.res.pc.eval s1 + ((pcB + W 24) - 0x1000#64))
  have hu1_pc : u1.pc = pcB + W 28 := by
    exact rel_pc pcB 6 1
  have hu1_m : ∀ q, u1.getMem q = s1.getMem q := SymState.memEq_of_nil rfl s1 _
  have hu1_pres : RegsPreserved [.x15] s1 u1 := SymState.regsPreserved rfl s1 _
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2096700#21)) := by
    rw [CodeAt.fetch_at hcBLo 7 0xe3dff0ef#32 rfl u1 hu1_pc]; rfl
  have hj1 := step_jal hf1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2096700#21)
  obtain ⟨s2, hr2, hs2_pc, hs2_pres, _, hs2_11, _, _, _, _, hs2_row, hs2_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 2096700#21 = 0x24c8#64 + W 32
          rw [hu1_pc]; exact jal_rel 0x24c8#64 456 28 2096700#21 (W 32) (by decide))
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
  have hr2a := symRun_reloc ba2Blk rfl (CodeAt.sub hcBLo 8 6 (by decide)) s2 hs2_pc' trivial
  let u2 := ba2Blk.res.st.toState s2 (ba2Blk.res.pc.eval s2 + ((pcB + W 32) - 0x1000#64))
  have hu2_pc : u2.pc = pcB + W 56 := by
    exact rel_pc pcB 8 6
  have hu2_m : ∀ q, u2.getMem q = s2.getMem q := SymState.memEq_of_nil rfl s2 _
  have hu2_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s2 u2 := SymState.regsPreserved rfl s2 _
  have hf2 : fetch im u2 = some (.base (.JAL .x1 2096672#21)) := by
    rw [CodeAt.fetch_at hcBLo 14 0xe21ff0ef#32 rfl u2 hu2_pc]; rfl
  have hj2 := step_jal hf2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 2096672#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 2096672#21 = 0x24c8#64 + W 32
          rw [hu2_pc]; exact jal_rel 0x24c8#64 456 56 2096672#21 (W 32) (by decide))
      rfl ((hu2_pres .x11 (by decide)).trans hs2_11) rfl rfl rfl rfl
      (fun i hi => (hu2_m _).trans (hs2_row9 i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs3_pc' : s3.pc = pcB + W 60 := by
    rw [hs3_pc]; change (u2.pc + 4#64) &&& ~~~1#64 = pcB + W 60
    rw [hu2_pc, BitVec.add_assoc]; exact hret_eq 60 (by decide)
  have hs3_20 : s3.getReg .x20 = s.getReg .x1 :=
    (hs3_pres .x20 (by decide)).trans ((hu2_pres .x20 (by decide)).trans hs2_20)
  -- Step 3: ba3 (1w) + jal dpRow (DP43_TAIL row 11: w=43, p=9, k=10, W=42, L=210, D=419, S=399)
  have hr3a := symRun_reloc ba3Blk rfl (CodeAt.sub hcBLo 15 1 (by decide)) s3 hs3_pc' trivial
  let u3 := ba3Blk.res.st.toState s3 (ba3Blk.res.pc.eval s3 + ((pcB + W 60) - 0x1000#64))
  have hu3_pc : u3.pc = pcB + W 64 := by
    exact rel_pc pcB 15 1
  have hu3_m : ∀ q, u3.getMem q = s3.getMem q := SymState.memEq_of_nil rfl s3 _
  have hu3_pres : RegsPreserved [.x15] s3 u3 := SymState.regsPreserved rfl s3 _
  have hf3 : fetch im u3 = some (.base (.JAL .x1 2096664#21)) := by
    rw [CodeAt.fetch_at hcBLo 16 0xe19ff0ef#32 rfl u3 hu3_pc]; rfl
  have hj3 := step_jal hf3
  let v3 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 2096664#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRow_run hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 2096664#21 = 0x24c8#64 + W 32
          rw [hu3_pc]; exact jal_rel 0x24c8#64 456 64 2096664#21 (W 32) (by decide))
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
  have hr4a := symRun_reloc ba4Blk rfl (CodeAt.sub hcBLo 17 2 (by decide)) s4 hs4_pc' trivial
  let u4 := ba4Blk.res.st.toState s4 (ba4Blk.res.pc.eval s4 + ((pcB + W 68) - 0x1000#64))
  have hu4_pc : u4.pc = pcB + W 76 := by
    exact rel_pc pcB 17 2
  have hu4_m : ∀ q, u4.getMem q = s4.getMem q := SymState.memEq_of_nil rfl s4 _
  have hu4_pres : RegsPreserved [.x12, .x18] s4 u4 := SymState.regsPreserved rfl s4 _
  have hf4 : fetch im u4 = some (.base (.JAL .x1 2096972#21)) := by
    rw [CodeAt.fetch_at hcBLo 19 0xf4dff0ef#32 rfl u4 hu4_pc]; rfl
  have hj4 := step_jal hf4
  let v4 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2096972#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2096972#21 = (0x24c8#64 + W 32) + W 320
          rw [hu4_pc, BitVec.add_assoc 0x24c8#64 (W 32) (W 320)]; exact jal_rel 0x24c8#64 456 76 2096972#21 (W 32 + W 320) (by decide))
      ((hu4_pres .x11 (by decide)).trans hs4_11) rfl rfl (by decide) (by decide)
  have hs5_pc' : s5.pc = pcB + W 80 := by
    rw [hs5_pc]; change (u4.pc + 4#64) &&& ~~~1#64 = pcB + W 80
    rw [hu4_pc, BitVec.add_assoc]; exact hret_eq 80 (by decide)
  have hs5_20 : s5.getReg .x20 = s.getReg .x1 :=
    (hs5_pres .x20 (by decide)).trans ((hu4_pres .x20 (by decide)).trans hs4_20)
  -- Step 5: ba5 (1w) + jal dpRow (DP54_CUT1 row 10: w=54, p=10, k=9, W=54, L=239, D=477, S=444)
  have hr5a := symRun_reloc ba5Blk rfl (CodeAt.sub hcBLo 20 1 (by decide)) s5 hs5_pc' trivial
  let u5 := ba5Blk.res.st.toState s5 (ba5Blk.res.pc.eval s5 + ((pcB + W 80) - 0x1000#64))
  have hu5_pc : u5.pc = pcB + W 84 := by
    exact rel_pc pcB 20 1
  have hu5_m : ∀ q, u5.getMem q = s5.getMem q := SymState.memEq_of_nil rfl s5 _
  have hu5_pres : RegsPreserved [.x15] s5 u5 := SymState.regsPreserved rfl s5 _
  have hf5 : fetch im u5 = some (.base (.JAL .x1 2096644#21)) := by
    rw [CodeAt.fetch_at hcBLo 21 0xe05ff0ef#32 rfl u5 hu5_pc]; rfl
  have hj5 := step_jal hf5
  let v5 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 2096644#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 2096644#21 = 0x24c8#64 + W 32
          rw [hu5_pc]; exact jal_rel 0x24c8#64 456 84 2096644#21 (W 32) (by decide))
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
  have hr6a := symRun_reloc ba6Blk rfl (CodeAt.sub hcBLo 22 1 (by decide)) s6 hs6_pc' trivial
  let u6 := ba6Blk.res.st.toState s6 (ba6Blk.res.pc.eval s6 + ((pcB + W 88) - 0x1000#64))
  have hu6_pc : u6.pc = pcB + W 92 := by
    exact rel_pc pcB 22 1
  have hu6_m : ∀ q, u6.getMem q = s6.getMem q := SymState.memEq_of_nil rfl s6 _
  have hu6_pres : RegsPreserved [.x12] s6 u6 := SymState.regsPreserved rfl s6 _
  have hf6 : fetch im u6 = some (.base (.JAL .x1 2096636#21)) := by
    rw [CodeAt.fetch_at hcBLo 23 0xdfdff0ef#32 rfl u6 hu6_pc]; rfl
  have hj6 := step_jal hf6
  let v6 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 2096636#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, _, _, _, _, hs7_row, hs7_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 2096636#21 = 0x24c8#64 + W 32
          rw [hu6_pc]; exact jal_rel 0x24c8#64 456 92 2096636#21 (W 32) (by decide))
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
  -- Bridge jal: 0x26f0 -> 0x34d4 (vfBuildAllDpHi)
  have hfJump : fetch im s7 = some (.base (.JAL .x0 3556#21)) := by
    rw [CodeAt.fetch_at hcBLo 24 0x5e50006f#32 rfl s7 hs7_pc']; rfl
  have hjJump := step_jal hfJump
  let s7j := (s7.setReg .x0 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 3556#21)
  have hs7j_pc : s7j.pc = 0x34d4#64 := jal_pc_eq 0x26f0#64 (by rw [hs7_pc']; decide) (by decide)
  have hs7j_20 : s7j.getReg .x20 = s.getReg .x1 := (jal_getReg_ne (by decide)).trans hs7_20
  have hs7j_m : ∀ q, s7j.getMem q = s7.getMem q := fun _ => jal_getMem
  set pcH := (0x34d4#64 : Word)
  have hpcH4 : pcH.toNat % 4 = 0 := by decide
  have hretH_eq : ∀ k, k % 4 = 0 → (pcH + W k) &&& ~~~1#64 = pcH + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcH4 k hk)
  -- Step 7: ba7 (4w) + jal dpChain (PD p=0 rows 0..9: w=54, p=0, W0=53, cnt=7, dst=0xfea4e0)
  have hr7a := symRun_reloc ba7Blk rfl (by have := CodeAt.sub hcBHi1 0 4 (by decide); simpa [List.drop_zero, ba7Code, vfBuildAllDpHi1, buildAllDpCode] using this) s7j hs7j_pc trivial
  let u7 := ba7Blk.res.st.toState s7j (ba7Blk.res.pc.eval s7j + (pcH - 0x1000#64))
  have hu7_pc : u7.pc = pcH + W 16 := bv_reloc_pc0 pcH 16
  have hu7_m : ∀ q, u7.getMem q = s7.getMem q := fun q => (SymState.memEq_of_nil rfl s7j _ q).trans (hs7j_m q)
  have hu7_pres : RegsPreserved [.x11, .x12, .x18] s7j u7 := SymState.regsPreserved rfl s7j _
  have hf7 : fetch im u7 = some (.base (.JAL .x1 2093380#21)) := by
    rw [CodeAt.fetch_at hcBHi1 4 0x944ff0ef#32 rfl u7 hu7_pc]; rfl
  have hj7 := step_jal hf7
  let v7 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 2093380#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      (by decide) (by decide) (by decide) (by decide) (fun j _ => by unfold widthAt; rfl)
      (by change u7.pc + signExtend21 2093380#21 = 0x2628#64; rw [hu7_pc]; decide)
      rfl rfl rfl (by decide) (by decide)
  have hs8_pc' : s8.pc = pcH + W 20 := by
    rw [hs8_pc]; change (u7.pc + 4#64) &&& ~~~1#64 = pcH + W 20
    rw [hu7_pc, BitVec.add_assoc]; exact hretH_eq 20 (by decide)
  have hs8_20 : s8.getReg .x20 = s.getReg .x1 :=
    (hs8_pres .x20 (by decide)).trans ((hu7_pres .x20 (by decide)).trans hs7j_20)
  -- Step 8: ba8 (1w) + jal dpRow (PD p=0 row 10: S = 439)
  have hr8a := symRun_reloc ba8Blk rfl (CodeAt.sub hcBHi1 5 1 (by decide)) s8 hs8_pc' trivial
  let u8 := ba8Blk.res.st.toState s8 (ba8Blk.res.pc.eval s8 + ((pcH + W 20) - 0x1000#64))
  have hu8_pc : u8.pc = pcH + W 24 := by
    exact rel_pc pcH 5 1
  have hu8_m : ∀ q, u8.getMem q = s8.getMem q := SymState.memEq_of_nil rfl s8 _
  have hu8_pres : RegsPreserved [.x15] s8 u8 := SymState.regsPreserved rfl s8 _
  have hf8 : fetch im u8 = some (.base (.JAL .x1 2093052#21)) := by
    rw [CodeAt.fetch_at hcBHi1 6 0xffdfe0ef#32 rfl u8 hu8_pc]; rfl
  have hj8 := step_jal hf8
  let v8 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 2093052#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 2093052#21 = 0x24e8#64; rw [hu8_pc]; decide)
      ((hu8_pres .x10 (by decide)).trans hs8_10)
      ((hu8_pres .x11 (by decide)).trans hs8_11)
      ((hu8_pres .x12 (by decide)).trans hs8_12)
      ((hu8_pres .x13 (by decide)).trans hs8_13)
      ((hu8_pres .x14 (by decide)).trans hs8_14) rfl
      (fun i hi => (hu8_m _).trans (hs8_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs9_pc' : s9.pc = pcH + W 28 := by
    rw [hs9_pc]; change (u8.pc + 4#64) &&& ~~~1#64 = pcH + W 28
    rw [hu8_pc, BitVec.add_assoc]; exact hretH_eq 28 (by decide)
  have hs9_20 : s9.getReg .x20 = s.getReg .x1 :=
    (hs9_pres .x20 (by decide)).trans ((hu8_pres .x20 (by decide)).trans hs8_20)
  -- Step 9: ba9 (1w) + jal dpRow (PD p=0 row 11: S = 449)
  have hr9a := symRun_reloc ba9Blk rfl (CodeAt.sub hcBHi1 7 1 (by decide)) s9 hs9_pc' trivial
  let u9 := ba9Blk.res.st.toState s9 (ba9Blk.res.pc.eval s9 + ((pcH + W 28) - 0x1000#64))
  have hu9_pc : u9.pc = pcH + W 32 := by
    exact rel_pc pcH 7 1
  have hu9_m : ∀ q, u9.getMem q = s9.getMem q := SymState.memEq_of_nil rfl s9 _
  have hu9_pres : RegsPreserved [.x15] s9 u9 := SymState.regsPreserved rfl s9 _
  have hf9 : fetch im u9 = some (.base (.JAL .x1 2093044#21)) := by
    rw [CodeAt.fetch_at hcBHi1 8 0xff5fe0ef#32 rfl u9 hu9_pc]; rfl
  have hj9 := step_jal hf9
  let v9 := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 2093044#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, hs10_11, _, _, _, _, hs10_row, hs10_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 2093044#21 = 0x24e8#64; rw [hu9_pc]; decide)
      ((hu9_pres .x10 (by decide)).trans hs9_10)
      ((hu9_pres .x11 (by decide)).trans hs9_11)
      ((hu9_pres .x12 (by decide)).trans hs9_12)
      ((hu9_pres .x13 (by decide)).trans hs9_13)
      ((hu9_pres .x14 (by decide)).trans hs9_14) rfl
      (fun i hi => (hu9_m _).trans (hs9_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs10_pc' : s10.pc = pcH + W 36 := by
    rw [hs10_pc]; change (u9.pc + 4#64) &&& ~~~1#64 = pcH + W 36
    rw [hu9_pc, BitVec.add_assoc]; exact hretH_eq 36 (by decide)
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
  have hr10a := symRun_reloc ba10Blk rfl (CodeAt.sub hcBHi1 9 3 (by decide)) s10 hs10_pc' trivial
  let u10 := ba10Blk.res.st.toState s10 (ba10Blk.res.pc.eval s10 + ((pcH + W 36) - 0x1000#64))
  have hu10_pc : u10.pc = pcH + W 48 := by
    exact rel_pc pcH 9 3
  have hu10_m : ∀ q, u10.getMem q = s10.getMem q := SymState.memEq_of_nil rfl s10 _
  have hu10_pres : RegsPreserved [.x10, .x12] s10 u10 := SymState.regsPreserved rfl s10 _
  have hf10 : fetch im u10 = some (.base (.JAL .x1 2094668#21)) := by
    rw [CodeAt.fetch_at hcBHi1 12 0xe4cff0ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2094668#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, _, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 2094668#21 = 0x2b50#64
          rw [hu10_pc]; decide)
      rfl ((hu10_pres .x11 (by decide)).trans hs10_11) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hs11_pc' : s11.pc = pcH + W 52 := by
    rw [hs11_pc]; change (u10.pc + 4#64) &&& ~~~1#64 = pcH + W 52
    rw [hu10_pc, BitVec.add_assoc]; exact hretH_eq 52 (by decide)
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
  have hr11a := symRun_reloc ba11Blk rfl (CodeAt.sub hcBHi1 13 5 (by decide)) s11 hs11_pc' trivial
  let u11 := ba11Blk.res.st.toState s11 (ba11Blk.res.pc.eval s11 + ((pcH + W 52) - 0x1000#64))
  have hu11_pc : u11.pc = pcH + W 72 := by
    exact rel_pc pcH 13 5
  have hu11_m : ∀ q, u11.getMem q = s11.getMem q := SymState.memEq_of_nil rfl s11 _
  have hu11_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s11 u11 := SymState.regsPreserved rfl s11 _
  have hu11_10 : u11.getReg .x10 = W 0xfefce0 := by
    simp only [u11, SymState.toState_getReg, ba11Blk.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hf11 : fetch im u11 = some (.base (.JAL .x1 2093004#21)) := by
    rw [CodeAt.fetch_at hcBHi1 18 0xfcdfe0ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 2093004#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, _, _, _, _, hs12_row, hs12_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 2093004#21 = 0x24e8#64; rw [hu11_pc]; decide)
      hu11_10 ((hu11_pres .x11 (by decide)).trans hs11_11) rfl rfl rfl rfl
      (fun i hi => (hu11_m _).trans (hs11_p8_rows 8 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs12_pc' : s12.pc = pcH + W 76 := by
    rw [hs12_pc]; change (u11.pc + 4#64) &&& ~~~1#64 = pcH + W 76
    rw [hu11_pc, BitVec.add_assoc]; exact hretH_eq 76 (by decide)
  have hs12_20 : s12.getReg .x20 = s.getReg .x1 :=
    (hs12_pres .x20 (by decide)).trans ((hu11_pres .x20 (by decide)).trans hs11_20)
  -- Bridge jump from vfBuildAllDpHi1[19] (0x3520) -> vfBuildAllDpHi2[0] (0x3268)
  have hfJump2 : fetch im s12 = some (.base (.JAL .x0 2096456#21)) := by
    rw [CodeAt.fetch_at hcBHi1 19 0xd49ff06f#32 rfl s12 hs12_pc']; rfl
  have hjJump2 := step_jal hfJump2
  let s12' := (s12.setReg .x0 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 2096456#21)
  set pcH2 : Word := 0x3268#64
  have hpcH24 : pcH2.toNat % 4 = 0 := by decide
  have hretH2_eq : ∀ k, k % 4 = 0 → (pcH2 + W k) &&& ~~~1#64 = pcH2 + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcH24 k hk)
  have hs12'_pc : s12'.pc = pcH2 := by
    change s12.pc + signExtend21 2096456#21 = 0x3268#64; rw [hs12_pc']; decide
  have hs12'_m : ∀ q, s12'.getMem q = s12.getMem q := fun _ => jal_getMem
  have hs12'_10 : s12'.getReg .x10 = W 0xff0388 := (jal_getReg_ne (by decide)).trans hs12_10
  have hs12'_11 : s12'.getReg .x11 = W 0xff0fe8 := (jal_getReg_ne (by decide)).trans hs12_11
  have hs12'_20 : s12'.getReg .x20 = s.getReg .x1 := (jal_getReg_ne (by decide)).trans hs12_20
  -- Step 12: ba12 (2w) + jal copyWords (copy 239 words from 0xff0388 to 0xff0fe8, saving 0xff0388 in s5=.x21)
  have hr12a := symRun_reloc ba12Blk rfl (by have := CodeAt.sub hcBHi2 0 2 (by decide); rwa [show pcH2 + W (4 * 0) = pcH2 from BitVec.add_zero pcH2] at this) s12' hs12'_pc trivial
  let u12 := ba12Blk.res.st.toState s12' (ba12Blk.res.pc.eval s12' + (pcH2 - 0x1000#64))
  have hu12_pc : u12.pc = pcH2 + W 8 := bv_reloc_pc0 pcH2 8
  have hu12_m : ∀ q, u12.getMem q = s12.getMem q := fun q => (SymState.memEq_of_nil rfl s12' _ q).trans (hs12'_m q)
  have hu12_pres : RegsPreserved [.x12, .x21] s12' u12 := SymState.regsPreserved rfl s12' _
  have hu12_21 : u12.getReg .x21 = W 0xff0388 := by
    simp only [u12, SymState.toState_getReg, ba12Blk.res, RegFile.get, E.eval, hs12'_10]
  have hf12 : fetch im u12 = some (.base (.JAL .x1 2095328#21)) := by
    rw [CodeAt.fetch_at hcBHi2 2 0x8e1ff0ef#32 rfl u12 hu12_pc]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2095328#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, _, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 2095328#21 = 0x2b50#64
          rw [hu12_pc]; decide)
      ((hu12_pres .x10 (by decide)).trans hs12'_10)
      ((hu12_pres .x11 (by decide)).trans hs12'_11) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs13_pc' : s13.pc = pcH2 + W 12 := by
    rw [hs13_pc]; change (u12.pc + 4#64) &&& ~~~1#64 = pcH2 + W 12
    rw [hu12_pc, BitVec.add_assoc]; exact hretH2_eq 12 (by decide)
  have hs13_20 : s13.getReg .x20 = s.getReg .x1 :=
    (hs13_pres .x20 (by decide)).trans ((hu12_pres .x20 (by decide)).trans hs12'_20)
  have hs13_21 : s13.getReg .x21 = W 0xff0388 := (hs13_pres .x21 (by decide)).trans hu12_21
  have hs13_row9b : HalfRow s13 54 8 9 0xff0fe8 239 := fun i hi =>
    (hs13_cp i hi).trans ((hu12_m _).trans (hs12_row i (by omega)))
  -- Step 13: ba13 (5w) + jal dpRow (PD p=8 row 10, S=449: src = 0xff0388, dst = 0xff1760)
  have hr13a := symRun_reloc ba13Blk rfl (CodeAt.sub hcBHi2 3 5 (by decide)) s13 hs13_pc' trivial
  let u13 := ba13Blk.res.st.toState s13 (ba13Blk.res.pc.eval s13 + ((pcH2 + W 12) - 0x1000#64))
  have hu13_pc : u13.pc = pcH2 + W 32 := by
    exact rel_pc pcH2 3 5
  have hu13_m : ∀ q, u13.getMem q = s13.getMem q := SymState.memEq_of_nil rfl s13 _
  have hu13_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s13 u13 := SymState.regsPreserved rfl s13 _
  have hu13_10 : u13.getReg .x10 = W 0xff0388 := by
    simp only [u13, SymState.toState_getReg, ba13Blk.res, RegFile.get, E.eval, hs13_21]
  have hf13 : fetch im u13 = some (.base (.JAL .x1 2093664#21)) := by
    rw [CodeAt.fetch_at hcBHi2 8 0xa60ff0ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 2093664#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, _, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 2093664#21 = 0x24e8#64; rw [hu13_pc]; decide)
      hu13_10 ((hu13_pres .x11 (by decide)).trans hs13_11) rfl rfl rfl rfl
      (fun i hi => (hu13_m _).trans ((read_away hs13_m (by omega) (.inl (by omega))).trans ((hu12_m _).trans (hs12_row i hi))))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs14_pc' : s14.pc = pcH2 + W 36 := by
    rw [hs14_pc]; change (u13.pc + 4#64) &&& ~~~1#64 = pcH2 + W 36
    rw [hu13_pc, BitVec.add_assoc]; exact hretH2_eq 36 (by decide)
  have hs14_20 : s14.getReg .x20 = s.getReg .x1 :=
    (hs14_pres .x20 (by decide)).trans ((hu13_pres .x20 (by decide)).trans hs13_20)
  -- Final return: jalr x0, x20, 0 (word 9 of vfBuildAllDpHi2)
  have hfRet : fetch im s14 = some (.base (.JALR .x0 .x20 0#12)) := by
    rw [CodeAt.fetch_at hcBHi2 9 0x000a0067#32 rfl s14 hs14_pc']; rfl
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
  have hsteps : Steps im s 58363 58363 t := by
    have hchain := hr0 |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2
      |>.trans hr2a |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
      |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hr5a |>.trans hj5 |>.trans hr6
      |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hjJump |>.trans hr7a |>.trans hj7 |>.trans hr8
      |>.trans hr8a |>.trans hj8 |>.trans hr9 |>.trans hr9a |>.trans hj9 |>.trans hr10
      |>.trans hr10a |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12 |>.trans hjJump2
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
def descAndRleBytes : List Byte := foldDescBytes ++ (poolRleBytes ++ List.replicate 10 (0#8))
theorem descAndRleBytes_len : descAndRleBytes.length = 224 := by
  rw [descAndRleBytes, List.length_append, List.length_append, foldDescBytes_len, poolRleBytes_len, List.length_replicate]
private theorem descOdd_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndRleBytes.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel
private theorem descEven_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndRleBytes.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel
private theorem poolRle_halves : ∀ i < 89,
    (extractHalfword (bytesToWordLE ((descAndRleBytes.drop (8 * ((18 + i) / 4))).take 8)) ((18 + i) % 4)).toNat =
      poolRleHws.getD i 0 := by decide +kernel
private theorem vfDisk_slices {s : MachineState} (h : DataAt vfDiskPacked 0xfffbf0 s) :
    DataAt PairedDisk.metadata 0xfffbf0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffc10 s ∧
    DataAt descAndRleBytes 0xfffc40 s ∧
    DataAt RankBoot.vsgCompactPad 0xfffd20 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPacked = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      (descAndRleBytes ++ RankBoot.vsgCompactPad)) := by
    simp only [vfDiskPacked, descAndRleBytes, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := split_data (b := 0xfffc10) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, r2⟩ := split_data (b := 0xfffc40) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  obtain ⟨hdr, hsg⟩ := split_data (b := 0xfffd20) r2 (by rw [descAndRleBytes_len]) (by rw [descAndRleBytes_len])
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
    (hw : Wrote s t base cs) (hb8 : base % 8 = 0) :
    MemEqOutside [(base, base + 8 * ((4 * cs.length + 7) / 8))] s t := by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact hw.keys q (by rcases hq with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
private theorem fold_odd_len : (paddedFoldTable (Survive.Fold91.row91 1)).length = 1552 := by
  rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length,
    FoldGen.tabCells_length _ _ _ (by decide)]; rfl
private theorem pd_meta_len : PairedDisk.metadata.length = 32 := rfl
private theorem pd_lc_len : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := rfl
private theorem fold_even_data {s t : MachineState}
    (hw : Wrote s t 0xff42a0 (FoldGen.tabCells 6 54 FoldGen.descEven))
    (hz : s.getMem (W 0xff4a38) = 0#64) :
    DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 t := by
  rw [← FoldGen.tabWords_even]
  apply dataAt_of_cells (hb := by decide)
    (hz := by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  intro g hg
  have hlen : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  rw [List.length_append, hlen, List.length_singleton] at hg
  by_cases hg487 : g < 487
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
      List.getElem_append_left (by rw [hlen]; exact hg487)]
    simpa only [List.getD_eq_getElem _ _ (by rw [hlen]; exact hg487)] using hw.cells g (by rw [hlen]; exact hg487)
  · obtain rfl : g = 487 := by omega
    have hrhs : (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD 487 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; decide),
        List.getElem_append_right (by rw [hlen]; try decide)]
      simp [hlen]
    rw [hrhs]
    change w32 t 0xff4a3c = 0
    have hout := hw.out 0xff4a3c (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))
    rw [hout]
    unfold w32 MachineState.getWord32
    have ha : alignToDword (W 0xff4a3c) = W 0xff4a38 := by decide
    change (extractWord32 (s.getMem (alignToDword (W 0xff4a3c))) _).toNat = 0
    rw [ha, hz]; rfl
private abbrev vfEntryCode : List (BitVec 32) := [0x0d9010ef#32]
private abbrev fg0Code : List (BitVec 32) := vfFoldGlueCode.take 7
private abbrev fg1Code : List (BitVec 32) := (vfFoldGlueCode.drop 8).take 2
private abbrev vm0Code : List (BitVec 32) := vfMainCode.take 5
private abbrev vm1Code : List (BitVec 32) := (vfMainCode.drop 6).take 3
private abbrev vm2Code : List (BitVec 32) := (vfMainCode.drop 10).take 4
shrincs_block vfEntryBlk := symRun {} vfEntryCode 0x1000#64 1
shrincs_block fg0Blk     := symRun {} fg0Code     0x28d8#64 7
shrincs_block fg1Blk     := symRun {} fg1Code     0x28f8#64 2
shrincs_block vm0Blk     := symRun {} vm0Code     0x24a4#64 5
shrincs_block vm1Blk     := symRun {} vm1Code     0x24bc#64 3
shrincs_block vm2Blk     := symRun {} vm2Code     0x24cc#64 4
shrincs_block vfExitBlk  := symRun {} vfExitCode  0x2b70#64 4
theorem verifyBoot_core {im : Image}
    (hcH : CodeAt im 0x28d8#64 vfHandoffCode)
    (hcHole : CodeAt im 0x24a4#64 vfHoleCode)
    (hcX : CodeAt im 0x34d4#64 vfBootExtCode)
    (hcV1 : CodeAt im 0x30c8#64 (RankBoot.vsgHead ++ [0x2c00006f#32] ++ vfBuildAllDpHi2))
    (hcV2 : CodeAt im 0x2b50#64 (copyWordsCode ++ vfExitCode))
    {s : MachineState} (hpc : s.pc = 0x28d8#64) (hsp : s.getReg .x2 = W 0xfffbf0)
    (hdisk : DataAt vfDiskPacked 0xfffbf0 s)
    (hzero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffbb0 → s.getMem a = 0#64) :
    ∃ t, Steps im s 99863 104993 t ∧ t.pc = Survive.VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1008#64 ∧ t.getReg .x2 = W STACK_TOP ∧
      DataAt verifyData 0xff3c90 t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDisk_slices hdisk
  have hcFG : CodeAt im 0x28d8#64 vfFoldGlueCode := code_slice hcH 0 12 (by decide) (by decide) (by decide)
  have hcFT : CodeAt im 0x2908#64 FoldGen.tabCode := code_slice hcH 12 28 (by decide) (by decide) (by decide)
  have hcPR : CodeAt im 0x2978#64 poolRleCode := code_slice hcH 40 17 (by decide) (by decide) (by decide)
  have hcVM : CodeAt im 0x24a4#64 vfMainCode := code_slice hcHole 0 17 (by decide) (by decide) (by decide)
  have hcRow : CodeAt im 0x24e8#64 dpRowCode := code_slice hcHole 17 80 (by decide) (by decide) (by decide)
  have hcChain : CodeAt im 0x2628#64 dpChainCode := code_slice hcHole 97 26 (by decide) (by decide) (by decide)
  have hcBLo : CodeAt im 0x2690#64 (vfBuildAllDpLo ++ [0x5e50006f#32]) := code_slice hcHole 123 25 (by decide) (by decide) (by decide)
  have hcBHi1 : CodeAt im 0x34d4#64 vfBuildAllDpHi1 := code_slice hcX 0 20 (by decide) (by decide) (by decide)
  have hcRKT : CodeAt im 0x3524#64 RankBoot.vsgTail := code_slice hcX 20 21 (by decide) (by decide) (by decide)
  have hcRKJ : CodeAt im 0x3578#64 [0xdf8ff06f#32] := code_slice hcX 41 1 (by decide) (by decide) (by decide)
  have hcRKH : CodeAt im 0x30c8#64 RankBoot.vsgHead := code_slice hcV1 0 103 (by decide) (by decide) (by decide)
  have hcRKB : CodeAt im 0x3264#64 [0x2c00006f#32] := code_slice hcV1 103 1 (by decide) (by decide) (by decide)
  have hcBHi2 : CodeAt im 0x3268#64 vfBuildAllDpHi2 := code_slice hcV1 104 10 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x2b50#64 copyWordsCode := code_slice hcV2 0 8 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x2b70#64 vfExitCode := code_slice hcV2 8 4 (by decide) (by decide) (by decide)
  let u0 := s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := fun _ => rfl
  have hu0_2 : u0.getReg .x2 = W 0xfffbf0 := hsp
  have hrFG0 := symRun_sound fg0Blk (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 hpc trivial
  let u1 := fg0Blk.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2 : u1.getReg .x2 = W 0xfffc40 := by
    change u0.getReg .x2 + 0x50#64 = _; rw [hu0_2]; decide
  have hfF1 : fetch im u1 = some (.base (.JAL .x1 20#21)) := by
    rw [CodeAt.fetch_at hcFG 7 0x014000ef#32 rfl u1 rfl]; rfl
  have hjF1 := step_jal hfF1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 20#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xfffc40 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have hm1 : v1.getHalfword (W (0xfffc40 + 2 * i)) = s.getHalfword (W (0xfffc40 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) i (by rw [descAndRleBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffc40) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v1 (jal_pc_eq 0x28f4#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hu1_2)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x28f8#64 := jal_ret_eq hsF1_pc (by decide) 0x28f4#64 rfl (by decide)
  have hsF1_m : MemEqOutside [(0xff3c90, 0xff42a0)] s sF1 := by
    have h := wrote_mem_outside hsF1_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (h q hq).trans ((jal_getMem).trans (hu1_m q))
  have hsF1_odd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1 := by
    rw [← FoldGen.tabWords_odd1]
    exact dataAt_of_cells hsF1_w.cells (by decide) (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  have hrFG1 := symRun_sound fg1Blk (code_slice hcFG 8 2 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  let u2 := fg1Blk.res.toState sF1
  have hu2_m : ∀ q, u2.getMem q = sF1.getMem q := SymState.memEq_of_nil rfl sF1 _
  have hfF2 : fetch im u2 = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hcFG 10 0x008000ef#32 rfl u2 rfl]; rfl
  have hjF2 := step_jal hfF2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 8#21)
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xfffc52 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have hm2 : v2.getHalfword (W (0xfffc52 + 2 * i)) = s.getHalfword (W (0xfffc52 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [hm2, show 0xfffc52 + 2 * i = 0xfffc40 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (9 + i) (by rw [descAndRleBytes_len]; omega),
      descEven_halves i hi]
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffc52) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x2900#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc' : sF2.pc = 0x2904#64 := jal_ret_eq hsF2_pc (by decide) 0x2900#64 rfl (by decide)
  have hfFJ : fetch im sF2 = some (.base (.JAL .x0 2096032#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0xba1ff06f#32 rfl sF2 hsF2_pc']; rfl
  have hjFJ := step_jal hfFJ
  let sF := (sF2.setReg .x0 (sF2.pc + 4#64)).setPC (sF2.pc + signExtend21 2096032#21)
  have hsF_pc : sF.pc = 0x24a4#64 := jal_pc_eq 0x2904#64 hsF2_pc' (by decide)
  have hsF_m2 : MemEqOutside [(0xff42a0, 0xff4a40)] sF1 sF := by
    have h := wrote_mem_outside hsF2_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (jal_getMem).trans ((h q hq).trans ((jal_getMem).trans (hu2_m q)))
  have hsF_m : MemEqOutside [(0xff3c90, 0xff4a40)] s sF := mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds : DataAt DpBoot.folds 0xff3c90 sF := by
    rw [fold_bytes_eq]
    have hodd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega))
        (by rw [fold_odd_len]; decide)
    have hsF2_even : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF2 :=
      fold_even_data hsF2_w ((jal_getMem).trans ((hu2_m _).trans ((hsF1_m _ (by decide)).trans (hzero _ (by decide) (by decide)))))
    have heven : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF :=
      fun i hi => (jal_getMem).trans (hsF2_even i hi)
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  have hrM0 := symRun_sound vm0Blk (code_slice hcVM 0 5 (by decide) (by decide) (by decide)) sF hsF_pc trivial
  let m0 := vm0Blk.res.toState sF
  have hm0_m : ∀ q, m0.getMem q = sF.getMem q := SymState.memEq_of_nil rfl sF _
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 1688#21)) := by
    rw [CodeAt.fetch_at hcVM 5 0x698000ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 1688#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfffbf0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x24b8#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x24bc#64 := jal_ret_eq hsM1_pc (by decide) 0x24b8#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := s) hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  have hrM1a := symRun_sound vm1Blk (code_slice hcVM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1 := vm1Blk.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 1672#21)) := by
    rw [CodeAt.fetch_at hcVM 9 0x688000ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 1672#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc10) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x24c8#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x24cc#64 := jal_ret_eq hsM2_pc (by decide) 0x24c8#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := s) hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  have hrM2a := symRun_sound vm2Blk (code_slice hcVM 10 4 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  let m2 := vm2Blk.res.toState sM2
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 1180#21)) := by
    rw [CodeAt.fetch_at hcVM 14 0x49c000ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 1180#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffc64 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffc64 + 2 * i)) = s.getHalfword (W (0xfffc64 + 2 * i)) := by
      unfold MachineState.getHalfword
      have hi' : i < 89 := hi
      have ha_lo : 0xfffc60 ≤ (alignToDword (W (0xfffc64 + 2 * i))).toNat := by
        rw [align_toNat (by omega)]; omega
      rw [jal_getMem, hm2_m, hsM2_m _ (by simp; omega), jal_getMem, hm1_m, hsM1_m _ (by simp; omega),
        jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffc64 + 2 * i = 0xfffc40 + 2 * (18 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (18 + i) (by rw [descAndRleBytes_len]; have : i < 89 := hi; omega),
      poolRle_halves i hi]
  have hm2_10 : m2.getReg .x10 = W 16776292 := by
    change sM2.getReg .x10 + 36#64 = W 16776292
    rw [hsM2_10]; decide
  have hm2_12 : m2.getReg .x12 = W (16776292 + 178) := by
    change sM2.getReg .x10 + 214#64 = W (16776292 + 178)
    rw [hsM2_10]; decide
  obtain ⟨sM3, hrM3, hsM3_pc, _, hsM3_data, hsM3_m⟩ :=
    poolRle_run hcPR (src := 0xfffc64) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x24dc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact hm2_12)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x24e0#64 := jal_ret_eq hsM3_pc (by decide) 0x24dc#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 432#21)) := by
    rw [CodeAt.fetch_at hcVM 15 0x1b0000ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 432#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    vfBuildAllDp_run hcCopy hcRow hcChain hcBLo hcBHi1 hcBHi2 (s := vM3) (jal_pc_eq 0x24e0#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x24e4#64 := jal_ret_eq hsM4_pc (by decide) 0x24e0#64 hsM3_pc' (by decide)
  have hfM4 : fetch im sM4 = some (.base (.JAL .x0 3044#21)) := by
    rw [CodeAt.fetch_at hcVM 16 0x3e50006f#32 rfl sM4 hsM4_pc']; rfl
  have hjM4 := step_jal hfM4
  let sM5 := (sM4.setReg .x0 (sM4.pc + 4#64)).setPC (sM4.pc + signExtend21 3044#21)
  have hsM5_pc : sM5.pc = 0x30c8#64 := jal_pc_eq 0x24e4#64 hsM4_pc' (by decide)
  have hsM4_m_s : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] s sM4 := by
    intro q hq
    have hq1 : q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat := hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2 : q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat := hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM4_m q (by simp; omega)).trans ((jal_getMem).trans ((hsM3_m q (by simp; omega)).trans
      ((jal_getMem).trans ((hm2_m q).trans ((hsM2_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans
          ((hm0_m q).trans (hsF_m q (by simp; omega))))))))))))
  have hsM4_pool : DataAt PairedDisk.pool 0xfe9cc0 sM4 := by
    have hdB : DataAt PairedDisk.dataBytes 0xfe9cc0 sM4 :=
      keep_data hsM3_data (fun a _ hi => (hsM4_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans jal_getMem)
        (by rw [PairedDisk.dataBytes_length]; decide)
    have hmt : DataAt PairedDisk.metadata 0xfea4c0 sM4 :=
      keep_data hsM1_meta (fun a lo hi =>
        (hsM4_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
            ((hsM2_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm1_m a)))))))) (by decide)
    have htabs : DataAt PairedDisk.tables 0xfea4c0 sM4 :=
      joinData hmt hsM4_blk (by decide) (by decide)
    have hlc4 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM4 :=
      keep_data hsM2_lc (fun a lo hi =>
        (hsM4_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm2_m a))))) (by decide)
    have hz984 : DataAt (List.replicate 984 (0#8)) 0xff2598 sM4 :=
      dataAt_zeros (by decide) (fun i hi =>
        (hsM4_m_s _ (by simp; omega)).trans
          (hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)))
    have hlit_con_z : DataAt (PairedDisk.literals ++ (PairedDisk.constants ++ List.replicate 984 (0#8))) 0xff2568 sM4 := by
      rw [← List.append_assoc]
      exact joinData hlc4 hz984 (by decide) (by decide)
    have hpool_eq : PairedDisk.pool = (PairedDisk.dataBytes ++ PairedDisk.tables) ++
        (PairedDisk.literals ++ (PairedDisk.constants ++ List.replicate 984 (0#8))) := by
      simp only [PairedDisk.pool, List.append_assoc]
    rw [hpool_eq]
    have hdt : DataAt (PairedDisk.dataBytes ++ PairedDisk.tables) 0xfe9cc0 sM4 :=
      joinData hdB htabs (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hlen_dt : (PairedDisk.dataBytes ++ PairedDisk.tables).length = 34984 := by
      rw [List.length_append, PairedDisk.dataBytes_length, PairedDisk.tables, List.length_append, PairedDisk.block_len]; decide
    exact joinData hdt hlit_con_z (by rw [hlen_dt]) (by rw [hlen_dt])
  have hsM4_folds : DataAt DpBoot.folds 0xff3c90 sM4 :=
    keep_data hsF_folds (fun a lo hi =>
      (hsM4_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
        ((hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
          ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm1_m a).trans
            ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm0_m a)))))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM4_sg : DataAt RankBoot.vsgCompactPad 0xfffd20 sM4 :=
    keep_data hsg (fun a lo _ => hsM4_m_s a (by simp; omega)) (by rw [RankBoot.vsgCompactPad_len]; decide)
  have hsM5_sg : DataAt RankBoot.vsgCompactPad 0xfffd20 sM5 :=
    fun i hi => (jal_getMem).trans (hsM4_sg i hi)
  have hJ_vf : ∀ u : MachineState, u.pc = 0x30c8#64 + 412#64 → Steps im u 1 1 (u.setPC 0x3524#64) := by
    intro u hu
    have hu' : u.pc = 0x3264#64 := hu.trans (by decide)
    have hf : fetch im u = some (.base (.JAL .x0 704#21)) := by
      rw [CodeAt.fetch_at hcRKB 0 0x2c00006f#32 rfl u hu']; rfl
    have hst := step_jal hf
    rwa [show u.setReg .x0 (u.pc + 4#64) = u from rfl, hu',
      show (0x3264#64 : Word) + signExtend21 704#21 = 0x3524#64 by decide] at hst
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ := RankBoot.vsg_install_split hcRKH hJ_vf hcRKT hsM5_pc hsM5_sg
  have hsR_pc' : sR.pc = 0x3578#64 := by rw [hsR_pc]; decide
  have hfRJ : fetch im sR = some (.base (.JAL .x0 2094584#21)) := by
    rw [CodeAt.fetch_at hcRKJ 0 0xdf8ff06f#32 rfl sR hsR_pc']; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 2094584#21)
  have hsR'_pc : sR'.pc = 0x2b70#64 := jal_pc_eq 0x3578#64 hsR_pc' (by decide)
  have hrEX := symRun_sound vfExitBlk hcEX sR' hsR'_pc trivial
  let t := vfExitBlk.res.toState sR'
  have ht_m : ∀ q, t.getMem q = sR.getMem q := fun q => (SymState.memEq_of_nil rfl sR' _ q).trans jal_getMem
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq => (ht_m q).trans ((hsR_m q hq).trans jal_getMem)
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
  have hsteps : Steps im s 99863 104993 t := by
    have hchain := hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2
      |>.trans hjFJ |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a |>.trans hjM1 |>.trans hrM2
      |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4 |>.trans hjM4 |>.trans hrR |>.trans hjRJ |>.trans hrEX
    exact Steps.of_eq hchain
      (by unfold FoldGen.tabSteps; decide)
      (by unfold FoldGen.tabCycles; decide)
  exact ⟨t, hsteps, rfl, rfl, rfl, ht_ro, ht_pool, ht_m_s⟩

/-! ### W2-Boot: Contiguous `R-f` (30w @ `0x7744`) + `R-b1` (74w @ `0x77bc`) generators -/

def rfCode : List (BitVec 32) := [
  0x00ff4fb7#32, 0x940f8293#32, 0x00700337#32, 0x009e03b7#32, 0x00100e13#32, 0x00000e93#32, 0xc702b603#32, 0xc782b683#32,
  0xc862b023#32, 0xc872b423#32, 0x0016b713#32, 0x00471713#32, 0x40ee8733#32, 0x02c70733#32, 0xc8e2b823#32, 0x00469793#32,
  0xc8f2bc23#32, 0x40d00833#32, 0x02d87833#32, 0xcb02b023#32, 0xcbc2b423#32, 0x03c70733#32, 0x00e30333#32, 0x03c787b3#32,
  0x00f383b3#32, 0x001e1e13#32, 0x02800e93#32, 0x04028293#32, 0xfa0694e3#32, 0xf9f29ae3#32
]
theorem rfCode_len : rfCode.length = 30 := rfl

def rbCode : List (BitVec 32) := [
  0x00ff32b7#32, 0x97028293#32, 0x0002b383#32, 0x0182be03#32, 0x00700337#32, 0x00100613#32, 0x0082bf83#32, 0x00100f13#32,
  0x00028493#32, 0x02028293#32, 0x0282be83#32, 0x0002b683#32, 0x02069693#32, 0x0206d693#32, 0xfed2b823#32, 0x0002b683#32,
  0x0206d713#32, 0x02069693#32, 0x0206d693#32, 0x02039813#32, 0x00680833#32, 0x0102b423#32, 0x40e00833#32, 0x02e87833#32,
  0x0302b023#32, 0x0302b783#32, 0x00f037b3#32, 0x003e9813#32, 0x01080893#32, 0x02880813#32, 0x02f888b3#32, 0x41180833#32,
  0x00263793#32, 0xfff78893#32, 0x01187833#32, 0x030686b3#32, 0x01d7f7b3#32, 0x00179793#32, 0x004e8813#32, 0x40f80833#32,
  0x01071733#32, 0x02071813#32, 0x00d80833#32, 0x0302b423#32, 0x0382b783#32, 0x02f68833#32, 0x01030333#32, 0x02f70833#32,
  0x010383b3#32, 0x001f1693#32, 0x00d636b3#32, 0x0016c693#32, 0x00df1f33#32, 0x01c69693#32, 0x40df8fb3#32, 0x41e606b3#32,
  0x01069693#32, 0x01f686b3#32, 0x0102b803#32, 0x00183413#32, 0x028686b3#32, 0x010686b3#32, 0x00d2b823#32, 0x00f60633#32,
  0x04028293#32, 0xfffe0e13#32, 0xf20e1ae3#32, 0xff838813#32, 0x004e9893#32, 0x41180833#32, 0x0104b423#32, 0x00ff3837#32,
  0x5b080813#32, 0xef0292e3#32
]
theorem rbCode_len : rbCode.length = 74 := rfl

def booksSparseNat : Nat := 0x13800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000490000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000007c000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000fa00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000248000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003ef00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d3a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000028140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000051000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000470000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004700000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000075000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000d900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000242000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003de00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000ccd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000257f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004900000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000ec00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000246000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003e800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d09000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000026df0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320
def booksFullNat : Nat := 0x13800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
def fSparseNat : Nat := 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f
def fFullNat : Nat := 0x2000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f

private theorem byteOf_mod_lt {M k i : Nat} (hi : i < k) :
    Lz.byteOf (M % 2 ^ (8 * k)) i = Lz.byteOf M i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Lz.testBit_byteOf, Lz.testBit_byteOf]
  by_cases hb : b < 8
  · simp only [decide_eq_true hb, Bool.true_and, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : 8 * i + b < 8 * k)]
  · simp only [decide_eq_false hb, Bool.false_and]

section RfRbGen
open ShrincsGolfCandidate.S2769.Machine.Lz (BytesAt byteOf testBit_byteOf byteOf_shiftRight getByte_of_word)

private theorem word_ext {x y : Word} (h : ∀ j < 8, extractByte x j = extractByte y j) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) (h (k / 8) (by omega))
  simpa only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show k % 8 < 8 by omega, decide_true, Bool.true_and, show k / 8 * 8 + k % 8 = k by omega] using h1

private theorem extractByte_W (M o j : Nat) (hj : j < 8) :
    extractByte (W ((M >>> (8 * o)) % 2 ^ 64)) j = BitVec.ofNat 8 (byteOf M (o + j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [extractByte, W, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, show j * 8 + b < 64 by omega, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, testBit_byteOf]
  congr 1; omega

private theorem bword_of_bytes {s : MachineState} {B n M : Nat} (hb : BytesAt s B n M) (hB : B % 8 = 0)
    (o : Nat) (ho : o % 8 = 0) (hon : o + 8 ≤ n) (hBn : B + n < 2 ^ 64) :
    s.getMem (W (B + o)) = W ((M >>> (8 * o)) % 2 ^ 64) := by
  apply word_ext; intro j hj
  have h1 := getByte_of_word s hB (o + j) (by omega)
  rw [show 8 * ((o + j) / 8) = o by omega, show (o + j) % 8 = j by omega] at h1
  rw [← h1, hb (o + j) (by omega), extractByte_W M o j hj]

private theorem bshift_mod (M K o : Nat) (h : o + 8 ≤ K) :
    (M >>> (8 * o)) % 2 ^ 64 = ((M % 2 ^ (8 * K)) >>> (8 * o)) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases hb : b < 64
  · simp [hb, show 8 * o + b < 8 * K by omega]
  · simp [hb]

private theorem W_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) : W x ≠ W y :=
  fun e => h (Lz.W_inj hx hy e)

-- === PART 1: R-f (30w @ 0x7744..0x77bc) ===
private abbrev rfInitCode  : List (BitVec 32) := rfCode.take 2
private abbrev rfResetCode : List (BitVec 32) := (rfCode.drop 2).take 4
private abbrev rfRowCode   : List (BitVec 32) := (rfCode.drop 6).take 23
private abbrev rfChkCode   : List (BitVec 32) := (rfCode.drop 29).take 1

shrincs_block rfInitBlk  := symRun {} rfInitCode  0x7744#64 2
shrincs_block rfResetBlk := symRun {} rfResetCode 0x774c#64 4
shrincs_block rfRowBlk   := symRun {} rfRowCode   0x775c#64 23
shrincs_block rfChkBlk   := symRun {} rfChkCode   0x77b8#64 1

structure FGS where
  e : Word
  b : Word
  p : Word
  j : Word

private def regsFGS (s : MachineState) : FGS := ⟨s.getReg .x6, s.getReg .x7, s.getReg .x28, s.getReg .x29⟩
private def fEs (g : FGS) (L M : Word) : Word :=
  BinOp.eval .mul (BinOp.eval .sub g.j (BinOp.eval .sll (BinOp.eval .sltu M 1#64) 4#64)) L
private def fBs (M : Word) : Word := BinOp.eval .sll M 4#64
private def fR (M : Word) : Word := BinOp.eval .remu (BinOp.eval .sub 0#64 M) M
private def fStep (g : FGS) (L M : Word) : FGS :=
  ⟨BinOp.eval .add g.e (BinOp.eval .mul (fEs g L M) g.p),
   BinOp.eval .add g.b (BinOp.eval .mul (fBs M) g.p),
   BinOp.eval .sll g.p 1#64, 40#64⟩
private def fOuts (g : FGS) (L M : Word) : List Word := [g.e, g.b, fEs g L M, fBs M, fR M, g.p]
private def fg0 : FGS := ⟨0x700000#64, 0x9e0000#64, 1#64, 0#64⟩
private def fgLM : List (Word × Word) := [
  (0x113d1f#64, 0x50#64), (0x2557#64, 0x438#64), (0xd1d#64, 0x140#64), (0x45e#64, 0x1b0#64),
  (0x314#64, 0x1#64), (0x1d#64, 0x1#64), (0x6#64, 0x1#64), (0x3#64, 0x0#64),
  (0x113d1f#64, 0x50#64), (0x2557#64, 0x438#64), (0xd1d#64, 0x140#64), (0x45e#64, 0x20#64),
  (0xde#64, 0x1b0#64), (0x193#64, 0x1#64), (0x15#64, 0x1#64), (0x5#64, 0x1#64),
  (0x3#64, 0x0#64), (0x113d1f#64, 0x50#64), (0x2557#64, 0x438#64), (0xd1d#64, 0x140#64),
  (0x45e#64, 0x20#64), (0xde#64, 0x20#64), (0x75#64, 0x1b0#64), (0x13f#64, 0x1#64),
  (0x12#64, 0x1#64), (0x5#64, 0x1#64), (0x3#64, 0x0#64)
]
private def fgL (i : Nat) : Word := (fgLM.getD i (0#64, 0#64)).1
private def fgM (i : Nat) : Word := (fgLM.getD i (0#64, 0#64)).2
private def fgA (i : Nat) : Nat := 0xff3940 + 64 * i
private def fgSt : Nat → FGS
  | 0 => fg0
  | i + 1 => if fgM i = 0#64 then fg0 else fStep (fgSt i) (fgL i) (fgM i)

private theorem fgM_last : fgM 26 = 0#64 := by decide
private theorem fgL_ok : ∀ i < 27, W ((fSparseNat >>> (8 * (64 * i))) % 2 ^ 64) = fgL i := by decide +kernel
private theorem fgM_ok : ∀ i < 27, W ((fSparseNat >>> (8 * (64 * i + 8))) % 2 ^ 64) = fgM i := by decide +kernel
private theorem fFull_cells : ∀ i < 27, ∀ c < 6,
    (fOuts (fgSt i) (fgL i) (fgM i)).getD c 0 = W ((fFullNat >>> (8 * (64 * i + 16 + 8 * c))) % 2 ^ 64) := by
  decide +kernel
private theorem fSparse_lm : ∀ i < 27, ∀ r < 16,
    byteOf fSparseNat (64 * i + r) = byteOf fFullNat (64 * i + r) := by decide +kernel

private theorem fx5_off {s : MachineState} {a : Nat} (h5 : s.getReg .x5 = W a) (ha : a < 2 ^ 64)
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ a) :
    s.getReg .x5 + BitVec.ofNat 64 (2 ^ 64 - k) = W (a - k) := by
  rw [h5]; exact Lz.W_add_neg hk2 ha hk1

private theorem fne_off {s : MachineState} {a : Nat} {q : Word} (h5 : s.getReg .x5 = W a)
    (ha1 : 912 ≤ a) (ha2 : a < 2 ^ 24) (hq : q.toNat < a - 896 ∨ a - 848 ≤ q.toNat)
    (k : Nat) (hk1 : 856 ≤ k) (hk2 : k ≤ 896) :
    q ≠ s.getReg .x5 + BitVec.ofNat 64 (2 ^ 64 - k) := by
  rw [fx5_off h5 (by omega) k (by omega) (by omega)]
  intro e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at hq; omega

private theorem frd_row (s : MachineState) (off : Word) (v : E)
    (hm : memEval s rfRowBlk.res.st.mem (s.getReg .x5 + off) = v.eval s) :
    (rfRowBlk.res.toState s).getMem (s.getReg .x5 + off) = v.eval s := by
  rw [Result.toState_getMem]; exact hm

private theorem rfRow_run {im : Image} (hc : CodeAt im 0x775c#64 rfRowCode) (s : MachineState)
    (hpc : s.pc = 0x775c#64) {a : Nat} (ha1 : 912 ≤ a) (ha2 : a + 64 < 2 ^ 24) (ha8 : a % 8 = 0)
    (h5 : s.getReg .x5 = W a) :
    ∃ t cy, Steps im s 23 cy t ∧ cy ≤ 40 ∧
      t.pc = (if s.getMem (W (a - 904)) = 0#64 then 0x77b8#64 else 0x775c#64) ∧
      t.getReg .x5 = W (a + 64) ∧
      regsFGS t = fStep (regsFGS s) (s.getMem (W (a - 912))) (s.getMem (W (a - 904))) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28, .x29] s t ∧
      (∀ c < 6, t.getMem (W (a - 896 + 8 * c)) =
        (fOuts (regsFGS s) (s.getMem (W (a - 912))) (s.getMem (W (a - 904)))).getD c 0) ∧
      (∀ q : Word, (q.toNat < a - 896 ∨ a - 848 ≤ q.toNat) → t.getMem q = s.getMem q) := by
  have hm := mem24
  have e := fx5_off h5 (by omega)
  have v (k : Nat) (hk1 : 856 ≤ k) (hk2 : k ≤ 912) (hk8 : k % 8 = 0) :
      accessValid (s.getReg .x5 + BitVec.ofNat 64 (2 ^ 64 - k)) 8 = true := by
    rw [e k (by omega) (by omega)]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hLm : s.getMem (s.getReg .x5 + 18446744073709550704#64) = s.getMem (W (a - 912)) := by
    rw [show (18446744073709550704#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 912) from rfl, e 912 (by omega) (by omega)]
  have hMm : s.getMem (s.getReg .x5 + 18446744073709550712#64) = s.getMem (W (a - 904)) := by
    rw [show (18446744073709550712#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 904) from rfl, e 904 (by omega) (by omega)]
  have hobl : rfRowBlk.res.obligs s := by
    simp only [rfRowBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 856 (by omega) (by omega) rfl, v 864 (by omega) (by omega) rfl, v 872 (by omega) (by omega) rfl,
      v 880 (by omega) (by omega) rfl, v 888 (by omega) (by omega) rfl, v 896 (by omega) (by omega) rfl,
      v 904 (by omega) (by omega) rfl, v 912 (by omega) (by omega) rfl⟩
  have st := symRun_sound rfRowBlk hc s hpc hobl
  refine ⟨_, _, st, by decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · simp only [Result.toState_pc, rfRowBlk.res, E.eval, CmpOp.eval, BinOp.eval, hMm]
    by_cases h : s.getMem (W (a - 904)) = 0#64 <;> simp [h]
  · simp only [Result.toState_getReg, rfRowBlk.res, RegFile.get, E.eval, BinOp.eval, h5]
    exact bv_ofNat_add a 64
  · simp only [regsFGS, Result.toState_getReg, rfRowBlk.res, RegFile.get, E.eval, BinOp.eval, hLm, hMm, fStep, fEs, fBs]
  · intro c hc
    have e896 : s.getReg .x5 + 18446744073709550720#64 = W (a - 896) := by
      rw [show (18446744073709550720#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 896) from rfl]; exact e 896 (by omega) (by omega)
    have e888 : s.getReg .x5 + 18446744073709550728#64 = W (a - 888) := by
      rw [show (18446744073709550728#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 888) from rfl]; exact e 888 (by omega) (by omega)
    have e880 : s.getReg .x5 + 18446744073709550736#64 = W (a - 880) := by
      rw [show (18446744073709550736#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 880) from rfl]; exact e 880 (by omega) (by omega)
    have e872 : s.getReg .x5 + 18446744073709550744#64 = W (a - 872) := by
      rw [show (18446744073709550744#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 872) from rfl]; exact e 872 (by omega) (by omega)
    have e864 : s.getReg .x5 + 18446744073709550752#64 = W (a - 864) := by
      rw [show (18446744073709550752#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 864) from rfl]; exact e 864 (by omega) (by omega)
    have e856 : s.getReg .x5 + 18446744073709550760#64 = W (a - 856) := by
      rw [show (18446744073709550760#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 856) from rfl]; exact e 856 (by omega) (by omega)
    have fne (k1 k2 : Nat) (h1 : k1 ≤ a) (h2 : k2 ≤ a) (hne : k1 ≠ k2) : W (a - k1) ≠ W (a - k2) :=
      W_ne (by omega) (by omega) (by omega)
    match c, hc with
    | 0, _ =>
      rw [show a - 896 + 8 * 0 = a - 896 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        fne 896 856 (by omega) (by omega) (by decide), fne 896 864 (by omega) (by omega) (by decide),
        fne 896 872 (by omega) (by omega) (by decide), fne 896 880 (by omega) (by omega) (by decide),
        fne 896 888 (by omega) (by omega) (by decide), if_true, if_false, fOuts, regsFGS, List.getD_cons_zero]
    | 1, _ =>
      rw [show a - 896 + 8 * 1 = a - 888 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        fne 888 856 (by omega) (by omega) (by decide), fne 888 864 (by omega) (by omega) (by decide),
        fne 888 872 (by omega) (by omega) (by decide), fne 888 880 (by omega) (by omega) (by decide),
        if_true, if_false, fOuts, regsFGS, List.getD_cons_succ, List.getD_cons_zero]
    | 2, _ =>
      rw [show a - 896 + 8 * 2 = a - 880 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        fne 880 856 (by omega) (by omega) (by decide), fne 880 864 (by omega) (by omega) (by decide),
        fne 880 872 (by omega) (by omega) (by decide), if_true, if_false, hLm, hMm, fOuts, fEs, fBs, fR, regsFGS,
        List.getD_cons_succ, List.getD_cons_zero]
    | 3, _ =>
      rw [show a - 896 + 8 * 3 = a - 872 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        fne 872 856 (by omega) (by omega) (by decide), fne 872 864 (by omega) (by omega) (by decide),
        if_true, if_false, hLm, hMm, fOuts, fEs, fBs, fR, regsFGS, List.getD_cons_succ, List.getD_cons_zero]
    | 4, _ =>
      rw [show a - 896 + 8 * 4 = a - 864 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        fne 864 856 (by omega) (by omega) (by decide), if_true, if_false, hLm, hMm, fOuts, fEs, fBs, fR, regsFGS,
        List.getD_cons_succ, List.getD_cons_zero]
    | 5, _ =>
      rw [show a - 896 + 8 * 5 = a - 856 by omega, Result.toState_getMem]
      simp only [rfRowBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, e896, e888, e880, e872, e864, e856,
        if_true, if_false, fOuts, regsFGS, List.getD_cons_succ, List.getD_cons_zero]
  · intro q hq
    apply Result.toState_getMem_frame
    have n := fne_off h5 ha1 (by omega) hq
    simp only [rfRowBlk.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact n 856 (by omega) (by omega)
    · exact n 864 (by omega) (by omega)
    · exact n 872 (by omega) (by omega)
    · exact n 880 (by omega) (by omega)
    · exact n 888 (by omega) (by omega)
    · exact n 896 (by omega) (by omega)

set_option maxHeartbeats 1600000 in
private theorem rf_loop {im : Image} (hc : CodeAt im 0x7744#64 rfCode) :
    ∀ n i (s : MachineState), i + n = 27 → 0 < n → s.pc = 0x775c#64 →
      s.getReg .x5 = W (fgA i) → s.getReg .x31 = W 0xff4000 → regsFGS s = fgSt i →
      (∀ j, i ≤ j → j < 27 → s.getMem (W (0xff35b0 + 64 * j)) = fgL j ∧
        s.getMem (W (0xff35b0 + 64 * j + 8)) = fgM j) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 28 * n ∧ c ≤ 45 * n ∧ t.pc = 0x77bc#64 ∧
        (∀ q : Word, (q.toNat < 0xff35b0 + 64 * i ∨ 0xff3c70 ≤ q.toNat ∨ (q.toNat - 0xff35b0) % 64 < 16) →
          t.getMem q = s.getMem q) ∧
        (∀ j c, i ≤ j → j < 27 → c < 6 →
          t.getMem (W (0xff35b0 + 64 * j + 16 + 8 * c)) = (fOuts (fgSt j) (fgL j) (fgM j)).getD c 0) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i s hin _ hpc h5 h31 hg hrows
    have hi : i < 27 := by omega
    have hcR : CodeAt im 0x775c#64 rfRowCode := code_slice hc 6 23 (by decide) (by decide) (by decide)
    obtain ⟨u, cu, su, hcu, upc, u5, ug, upres, ucell, uframe⟩ :=
      rfRow_run hcR s hpc (a := fgA i) (by unfold fgA; omega) (by unfold fgA; omega) (by unfold fgA; omega) h5
    have eL : s.getMem (W (fgA i - 912)) = fgL i := by
      rw [show fgA i - 912 = 0xff35b0 + 64 * i by unfold fgA; omega]; exact (hrows i (le_refl _) hi).1
    have eM : s.getMem (W (fgA i - 904)) = fgM i := by
      rw [show fgA i - 904 = 0xff35b0 + 64 * i + 8 by unfold fgA; omega]; exact (hrows i (le_refl _) hi).2
    rw [eM] at upc
    rw [eL, eM, hg] at ug ucell
    have u31 : u.getReg .x31 = W 0xff4000 := (upres .x31 (by decide)).trans h31
    have ukeep : ∀ q : Word, (q.toNat < 0xff35b0 + 64 * i + 16 ∨ 0xff35b0 + 64 * (i + 1) ≤ q.toNat) →
        u.getMem q = s.getMem q := fun q hq => uframe q (by unfold fgA; omega)
    cases n with
    | zero =>
      obtain rfl : i = 26 := by omega
      rw [fgM_last, if_pos rfl] at upc
      have hcC : CodeAt im 0x77b8#64 rfChkCode := code_slice hc 29 1 (by decide) (by decide) (by decide)
      have sc := symRun_sound rfChkBlk hcC u upc trivial
      let t := rfChkBlk.res.toState u
      have tpc : t.pc = 0x77bc#64 := by
        simp only [t, Result.toState_pc, rfChkBlk.res, E.eval, CmpOp.eval, u5, u31]; decide
      have tm : ∀ q, t.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
      refine ⟨t, 23 + 1, cu + 1, su.trans sc, by omega, by omega, tpc, ?_, ?_⟩
      · intro q hq
        rw [tm, ukeep q (by omega)]
      · intro j c hj1 hj2 hc'
        obtain rfl : j = 26 := by omega
        rw [tm]; simpa [fgA] using ucell c hc'
    | succ n =>
      have hi1 : i + 1 < 27 := by omega
      have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 28 → cv ≤ 45 →
          v.pc = 0x775c#64 → v.getReg .x5 = W (fgA (i + 1)) → v.getReg .x31 = W 0xff4000 →
          regsFGS v = fgSt (i + 1) → (∀ q, v.getMem q = u.getMem q) →
          ∃ t k c, Steps im s k c t ∧ k ≤ 28 * (n + 2) ∧ c ≤ 45 * (n + 2) ∧ t.pc = 0x77bc#64 ∧
            (∀ q : Word, (q.toNat < 0xff35b0 + 64 * i ∨ 0xff3c70 ≤ q.toNat ∨ (q.toNat - 0xff35b0) % 64 < 16) →
              t.getMem q = s.getMem q) ∧
            (∀ j c, i ≤ j → j < 27 → c < 6 →
              t.getMem (W (0xff35b0 + 64 * j + 16 + 8 * c)) = (fOuts (fgSt j) (fgL j) (fgM j)).getD c 0) := by
        intro v kv cv sv hkv hcv vpc v5 v31 vg vmem
        have vrows : ∀ j, i + 1 ≤ j → j < 27 → v.getMem (W (0xff35b0 + 64 * j)) = fgL j ∧
            v.getMem (W (0xff35b0 + 64 * j + 8)) = fgM j := by
          intro j hj1 hj2
          rw [vmem, ukeep _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            vmem, ukeep _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hrows j (by omega) hj2
        obtain ⟨t, k, c, st, hk, hc2, tpc, tfr, tcl⟩ := ih (i + 1) v (by omega) (by omega) vpc v5 v31 vg vrows
        refine ⟨t, kv + k, cv + c, sv.trans st, by omega, by omega, tpc, ?_, ?_⟩
        · intro q hq
          by_cases h1 : q.toNat < 0xff35b0 + 64 * (i + 1)
          · rw [tfr q (Or.inl h1), vmem, ukeep q (by omega)]
          · rw [tfr q (by omega), vmem, ukeep q (Or.inr (by omega))]
        · intro j c hj1 hj2 hc'
          by_cases hj : j = i
          · subst hj
            rw [tfr _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), vmem]
            rw [show 0xff35b0 + 64 * j + 16 + 8 * c = fgA j - 896 + 8 * c by unfold fgA; omega]
            exact ucell c hc'
          · exact tcl j c (by omega) hj2 hc'
      by_cases hM0 : fgM i = 0#64
      · rw [if_pos hM0] at upc
        have hcC : CodeAt im 0x77b8#64 rfChkCode := code_slice hc 29 1 (by decide) (by decide) (by decide)
        have sc := symRun_sound rfChkBlk hcC u upc trivial
        let w := rfChkBlk.res.toState u
        have wpc : w.pc = 0x774c#64 := by
          simp only [w, Result.toState_pc, rfChkBlk.res, E.eval, CmpOp.eval, u5, u31]
          have hne : W (fgA i + 64) ≠ W 0xff4000 := W_ne (by unfold fgA; omega) (by decide) (by unfold fgA; omega)
          simp [hne]
        have hcRs : CodeAt im 0x774c#64 rfResetCode := code_slice hc 2 4 (by decide) (by decide) (by decide)
        have sr := symRun_sound rfResetBlk hcRs w wpc trivial
        let v := rfResetBlk.res.toState w
        have vmem : ∀ q, v.getMem q = u.getMem q := fun q =>
          (SymState.memEq_of_nil rfl w _ q).trans (SymState.memEq_of_nil rfl u _ q)
        have v5 : v.getReg .x5 = W (fgA (i + 1)) := by
          have h1 : v.getReg .x5 = w.getReg .x5 := SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl w _ .x5 (by decide)
          have h2 : w.getReg .x5 = u.getReg .x5 := SymState.regsPreserved (clob := []) rfl u _ .x5 (by decide)
          rw [h1, h2, u5]; rfl
        have v31 : v.getReg .x31 = W 0xff4000 := by
          have h1 : v.getReg .x31 = w.getReg .x31 := SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl w _ .x31 (by decide)
          have h2 : w.getReg .x31 = u.getReg .x31 := SymState.regsPreserved (clob := []) rfl u _ .x31 (by decide)
          exact h1.trans (h2.trans u31)
        exact finish v (23 + 1 + 4) (cu + 1 + 4) ((su.trans sc).trans sr) (by omega) (by omega) rfl v5 v31
          (by simp [v, regsFGS, Result.toState_getReg, rfResetBlk.res, RegFile.get, E.eval, fgSt, hM0]; rfl) vmem
      · rw [if_neg hM0] at upc
        exact finish u 23 cu su (by omega) (by omega) upc
          (by rw [u5]; rfl) u31 (by rw [ug]; simp [fgSt, hM0]) (fun _ => rfl)

theorem rf_run {im : Image} (hc : CodeAt im 0x7744#64 rfCode) (s : MachineState) (hpc : s.pc = 0x7744#64)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M)
    (hfs : (M >>> (8 * 3136)) % 2 ^ (8 * 1728) = fSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 762 ∧ c ≤ 1221 ∧ t.pc = 0x77bc#64 ∧
      BytesAt t 0xff2970 54928 ((M % 2 ^ (8 * 3136)) + (fFullNat <<< (8 * 3136)) + ((M >>> (8 * 4864)) <<< (8 * 4864))) ∧
      MemEqOutside [(0xff35b0, 0xff3c70)] s t := by
  have hcI : CodeAt im 0x7744#64 rfInitCode := code_slice hc 0 2 (by decide) (by decide) (by decide)
  have hcRs : CodeAt im 0x774c#64 rfResetCode := code_slice hc 2 4 (by decide) (by decide) (by decide)
  have s0 := symRun_sound rfInitBlk hcI s hpc trivial
  let u0 := rfInitBlk.res.toState s
  have s1 := symRun_sound rfResetBlk hcRs u0 rfl trivial
  let u1 := rfResetBlk.res.toState u0
  have u1m : ∀ q, u1.getMem q = s.getMem q := fun q =>
    (SymState.memEq_of_nil rfl u0 _ q).trans (SymState.memEq_of_nil rfl s _ q)
  have u1_5 : u1.getReg .x5 = W (fgA 0) := by
    have h1 : u1.getReg .x5 = u0.getReg .x5 := SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl u0 _ .x5 (by decide)
    exact h1.trans rfl
  have u1_31 : u1.getReg .x31 = W 0xff4000 := by
    have h1 : u1.getReg .x31 = u0.getReg .x31 := SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl u0 _ .x31 (by decide)
    exact h1.trans rfl
  have rows : ∀ j, 0 ≤ j → j < 27 → u1.getMem (W (0xff35b0 + 64 * j)) = fgL j ∧
      u1.getMem (W (0xff35b0 + 64 * j + 8)) = fgM j := by
    intro j _ hj
    rw [u1m, u1m]
    have sh : ∀ o, o + 8 ≤ 1728 → (M >>> (8 * (3136 + o))) % 2 ^ 64 = (fSparseNat >>> (8 * o)) % 2 ^ 64 := by
      intro o ho
      rw [Nat.mul_add, Nat.shiftRight_add, ← hfs, ← bshift_mod (M >>> (8 * 3136)) 1728 o ho]
    constructor
    · rw [show 0xff35b0 + 64 * j = 0xff2970 + (3136 + 64 * j) by omega,
        bword_of_bytes hb (by decide) _ (by omega) (by omega) (by decide), sh _ (by omega)]
      exact fgL_ok j hj
    · rw [show 0xff35b0 + 64 * j + 8 = 0xff2970 + (3136 + (64 * j + 8)) by omega,
        bword_of_bytes hb (by decide) _ (by omega) (by omega) (by decide), sh _ (by omega)]
      exact fgM_ok j hj
  obtain ⟨t, k, c, s2, hk, hc2, tpc, tfr, tcl⟩ := rf_loop hc 27 0 u1 rfl (by decide) rfl u1_5 u1_31 rfl rows
  have tmem : ∀ q : Word, (q.toNat < 0xff35b0 ∨ 0xff3c70 ≤ q.toNat ∨ (q.toNat - 0xff35b0) % 64 < 16) →
      t.getMem q = s.getMem q := fun q hq => (tfr q (by omega)).trans (u1m q)
  have hf_lt : fFullNat < 2 ^ (8 * 1728) := by decide +kernel
  have hbyte_tgt_gen : ∀ (F : Nat), F < 2 ^ (8 * 1728) → ∀ i < 54928,
      byteOf ((M % 2 ^ (8 * 3136)) + (F <<< (8 * 3136)) + ((M >>> (8 * 4864)) <<< (8 * 4864))) i =
      if 3136 ≤ i ∧ i < 4864 then byteOf F (i - 3136) else byteOf M i := by
    intro F hF i hi
    apply Nat.eq_of_testBit_eq; intro b
    rw [testBit_byteOf]
    by_cases hb8 : b < 8
    · simp only [hb8, decide_true, Bool.true_and]
      have hlo_lt : M % 2 ^ (8 * 3136) < 2 ^ (8 * 3136) := Nat.mod_lt _ (by positivity)
      have hmid_lt : (M % 2 ^ (8 * 3136)) + (F <<< (8 * 3136)) < 2 ^ (8 * 4864) := by
        rw [Nat.shiftLeft_eq]
        have : 2 ^ (8 * 3136) * 2 ^ (8 * 1728) = 2 ^ (8 * 4864) := by rw [← Nat.pow_add]
        have h1 : F * 2 ^ (8 * 3136) + 2 ^ (8 * 3136) ≤ 2 ^ (8 * 1728) * 2 ^ (8 * 3136) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hF
        omega
      have split_add : ∀ (A B k : Nat), A < 2 ^ k → ∀ p, (A + (B <<< k)).testBit p =
          if p < k then A.testBit p else B.testBit (p - k) := by
        intro A B k hA p
        rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
        by_cases hp : p < k
        · rw [if_pos hp]
          have h1 : ((2 ^ k * B + A) % 2 ^ k).testBit p = (2 ^ k * B + A).testBit p := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and]
          rw [← h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hA]
        · rw [if_neg hp]
          have hdiv : (2 ^ k * B + A) / 2 ^ k = B := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]
          have hsr : ((2 ^ k * B + A) >>> k).testBit (p - k) = (2 ^ k * B + A).testBit (k + (p - k)) :=
            Nat.testBit_shiftRight (2 ^ k * B + A)
          rw [Nat.shiftRight_eq_div_pow, hdiv] at hsr
          conv_lhs => rw [show p = k + (p - k) by omega, ← hsr]
      rw [split_add _ _ (8 * 4864) hmid_lt]
      by_cases hge : 4864 ≤ i
      · rw [if_neg (by omega), if_neg (by omega), testBit_byteOf, decide_eq_true hb8, Bool.true_and, Nat.testBit_shiftRight]
        exact congrArg (Nat.testBit _) (by omega)
      · rw [if_pos (by omega), split_add _ _ (8 * 3136) hlo_lt]
        by_cases hlt : i < 3136
        · rw [if_pos (by omega), if_neg (by omega), testBit_byteOf, decide_eq_true hb8, Bool.true_and,
            Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
        · rw [if_neg (by omega), if_pos (by omega), testBit_byteOf, decide_eq_true hb8, Bool.true_and]
          exact congrArg (Nat.testBit _) (by omega)
    · simp only [hb8, decide_false, Bool.false_and]
      split_ifs <;> simp [testBit_byteOf, hb8]
  have hbyte_tgt := hbyte_tgt_gen fFullNat hf_lt
  refine ⟨t, 2 + 4 + k, 2 + 4 + c, (s0.trans s1).trans s2, by omega, by omega, tpc, ?_, ?_⟩
  · intro i hi
    rw [getByte_of_word _ (by decide) i (by omega), hbyte_tgt i hi]
    by_cases hcell : 3136 ≤ i ∧ i < 4864 ∧ 16 ≤ (i - 3136) % 64
    · rw [if_pos ⟨hcell.1, hcell.2.1⟩]
      have e1 : 0xff2970 + 8 * (i / 8) = 0xff35b0 + 64 * ((i - 3136) / 64) + 16 + 8 * (((i - 3136) % 64 - 16) / 8) := by omega
      rw [e1, tcl _ _ (Nat.zero_le _) (by omega) (by omega), fFull_cells _ (by omega) _ (by omega),
        extractByte_W _ _ _ (by omega)]
      congr 2; omega
    · rw [tmem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), ← getByte_of_word _ (by decide) i (by omega), hb i hi]
      split_ifs with hmid
      · have hbi : byteOf M i = byteOf fSparseNat (i - 3136) := by
          rw [← hfs, byteOf_mod_lt (by omega), byteOf_shiftRight, show 3136 + (i - 3136) = i by omega]
        rw [hbi, show i - 3136 = 64 * ((i - 3136) / 64) + (i - 3136) % 64 by omega,
          fSparse_lm _ (by omega) _ (by omega)]
      · rfl
  · intro q hq
    have h1 := hq _ (List.mem_singleton.mpr rfl)
    exact tmem q (by simp only at h1; omega)

-- === PART 2: R-b1 (74w @ 0x77bc..0x78e4) ===
private abbrev rbInitCode  : List (BitVec 32) := rbCode.take 2
private abbrev rbLayerCode : List (BitVec 32) := (rbCode.drop 2).take 13
private abbrev rbRecCode   : List (BitVec 32) := (rbCode.drop 15).take 52
private abbrev rbEndCode   : List (BitVec 32) := (rbCode.drop 67).take 7

shrincs_block rbInitBlk  := symRun {} rbInitCode  0x77bc#64 2
shrincs_block rbLayerBlk := symRun {} rbLayerCode 0x77c4#64 13
shrincs_block rbRecBlk   := symRun {} rbRecCode   0x77f8#64 52
shrincs_block rbEndBlk   := symRun {} rbEndCode   0x78c8#64 7

structure BBS where
  e : Word
  b : Word
  lo : Word
  cnt : Word
  c : Word
  p : Word
  hd : Word

private def regsBBS (s : MachineState) : BBS :=
  ⟨s.getReg .x6, s.getReg .x7, s.getReg .x12, s.getReg .x28, s.getReg .x29, s.getReg .x30, s.getReg .x31⟩
private def bCap (w0 : Word) : Word := BinOp.eval .srl (BinOp.eval .sll w0 32#64) 32#64
private def bMd (w0 : Word) : Word := BinOp.eval .srl w0 32#64
private def bEs (g : BBS) (w0 ds : Word) : Word :=
  let f := BinOp.eval .sltu 0#64 ds
  let c8 := BinOp.eval .sll g.c 3#64
  let m0 := BinOp.eval .sub (BinOp.eval .add c8 40#64) (BinOp.eval .mul (BinOp.eval .add c8 16#64) f)
  let mask := BinOp.eval .add (BinOp.eval .sltu g.lo 2#64) 18446744073709551615#64
  BinOp.eval .mul (bCap w0) (BinOp.eval .and m0 mask)
private def bBs (g : BBS) (w0 : Word) : Word :=
  let lt2 := BinOp.eval .sltu g.lo 2#64
  let sh := BinOp.eval .sub (BinOp.eval .add g.c 4#64) (BinOp.eval .sll (BinOp.eval .and lt2 g.c) 1#64)
  BinOp.eval .sll (bMd w0) sh
private def bD (g : BBS) : Word := BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64
private def bPn (g : BBS) : Word := BinOp.eval .sll g.p (bD g)
private def bHn (g : BBS) : Word := BinOp.eval .sub g.hd (BinOp.eval .sll (bD g) 28#64)
private def bHv (g : BBS) : Word := BinOp.eval .add (BinOp.eval .sll (BinOp.eval .sub g.lo (bPn g)) 16#64) (bHn g)
private def bOuts (g : BBS) (w0 ds w2 : Word) : List Word :=
  [BinOp.eval .add (BinOp.eval .sll g.b 32#64) g.e,
   BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd w0)) (bMd w0),
   BinOp.eval .add (BinOp.eval .sll (bBs g w0) 32#64) (bEs g w0 ds),
   BinOp.eval .add (BinOp.eval .mul (bHv g) (BinOp.eval .sltu w2 1#64)) w2]
private def bStep (g : BBS) (w0 ds n : Word) : BBS :=
  ⟨BinOp.eval .add g.e (BinOp.eval .mul (bEs g w0 ds) n),
   BinOp.eval .add g.b (BinOp.eval .mul (bBs g w0) n),
   BinOp.eval .add g.lo n,
   BinOp.eval .add g.cnt 18446744073709551615#64, g.c, bPn g, bHn g⟩

private def bBaseL : List Word := [0xad3320#64, 0xb0ef60#64, 0xad9bc0#64, 0x98ec00#64]
private def bCntL  : List Word := [0xa#64, 0xe#64, 0xa#64, 0xd#64]
private def bCL    : List Word := [0x0#64, 0x0#64, 0x0#64, 0x1#64]
private def bHd0L  : List Word := [0x80000200#64, 0x90001200#64, 0x80002200#64, 0x80003200#64]
private def bRecOff : List Nat := [32, 96, 160, 224, 288, 352, 416, 480, 544, 608, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1632, 1696, 1760, 1824, 1888, 1952, 2016, 2080, 2144, 2208, 2304, 2368, 2432, 2496, 2560, 2624, 2688, 2752, 2816, 2880, 2944, 3008, 3072]
private def bStarts : List Nat := [0, 10, 24, 34]
private def bW0L : List Word := [
  0x480014c954#64, 0x400000026df#64, 0x10000000d09#64, 0x100000003e8#64, 0x4000000246#64, 0x20000000ec#64,
  0x1000000079#64, 0x1000000049#64, 0x10000003f#64, 0x8#64, 0x5a000f7534#64, 0x4000000257f#64,
  0x10000000ccd#64, 0x100000003de#64, 0x3600000242#64, 0x20000000d9#64, 0x1000000075#64, 0x2000000047#64,
  0x100000047#64, 0x100000051#64, 0x100000009#64, 0x100000009#64, 0x3#64, 0x3#64,
  0x500013e2da#64, 0x40000002814#64, 0x10000000d3a#64, 0x100000003ef#64, 0x4800000248#64, 0x20000000fa#64,
  0x100000007c#64, 0x1000000049#64, 0x10000003f#64, 0x8#64, 0x8000000000001#64, 0x10000001c5c#64,
  0x80000005dd#64, 0x2400000222#64, 0x20000000da#64, 0x10000000a0#64, 0x2000000079#64, 0x100000079#64,
  0x10000008c#64, 0x10000000d#64, 0x10000000d#64, 0x5#64, 0x5#64
]
private def bDsL : List Word := [
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x48#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x48#64, 0x48#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x48#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x48#64, 0x48#64
]
private def bNL : List Word := [
  0x1#64, 0x2#64, 0x4#64, 0x8#64, 0x10#64, 0x20#64,
  0x40#64, 0x80#64, 0x100#64, 0x200#64, 0x1#64, 0x2#64,
  0x4#64, 0x8#64, 0x10#64, 0x20#64, 0x40#64, 0x78#64,
  0x8#64, 0xf0#64, 0x10#64, 0x1e0#64, 0x20#64, 0x3c0#64,
  0x1#64, 0x2#64, 0x4#64, 0x8#64, 0x10#64, 0x20#64,
  0x40#64, 0x80#64, 0x100#64, 0x200#64, 0x1#64, 0x2#64,
  0x4#64, 0x8#64, 0x10#64, 0x20#64, 0x27#64, 0x19#64,
  0x4e#64, 0x32#64, 0x9c#64, 0x64#64, 0x138#64
]
private def bW2L : List Word := [
  0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x100#64, 0x204#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x3c01100#64, 0x1100#64,
  0x204#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x2100#64, 0x204#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0x0#64, 0x0#64, 0x0#64, 0x1383100#64, 0x3100#64
]
private def bW0 (j : Nat) : Word := bW0L.getD j 0
private def bDs (j : Nat) : Word := bDsL.getD j 0
private def bN  (j : Nat) : Word := bNL.getD j 0
private def bW2 (j : Nat) : Word := bW2L.getD j 0
private def bRecA (j : Nat) : Nat := 0xff2970 + bRecOff.getD j 0
private def bHdrOff (l : Nat) : Nat := [0, 672, 1600, 2272].getD l 0
private def bHdrA (l : Nat) : Nat := 0xff2970 + bHdrOff l
private def bStart (l : Nat) : Nat := bStarts.getD l 0
private def bCellOff (c : Nat) : Nat := [8, 32, 40, 16].getD c 0
private def bReset (l : Nat) : BBS := ⟨0x700000#64, bBaseL.getD l 0, 1#64, bCntL.getD l 0, bCL.getD l 0, 1#64, bHd0L.getD l 0⟩
private def bLast (j : Nat) : Bool := j == 9 || j == 23 || j == 33 || j == 46
private def bNextL (j : Nat) : Nat := if j = 9 then 1 else if j = 23 then 2 else 3
private def bLay (j : Nat) : Nat := if j < 10 then 0 else if j < 24 then 1 else if j < 34 then 2 else 3
private def bSt : Nat → BBS
  | 0 => bReset 0
  | j + 1 => if bLast j then bReset (bNextL j) else bStep (bSt j) (bW0 j) (bDs j) (bN j)
private def bClr (j : Nat) : Word :=
  let g' := bStep (bSt j) (bW0 j) (bDs j) (bN j)
  BinOp.eval .sub (BinOp.eval .add g'.b 18446744073709551608#64) (BinOp.eval .sll g'.c 4#64)

private theorem bcnt_ok : ∀ j < 47, ((bStep (bSt j) (bW0 j) (bDs j) (bN j)).cnt = 0#64) = (bLast j = true) := by decide +kernel
private theorem brec_next : ∀ j < 47, bLast j = false → bRecA (j + 1) = bRecA j + 64 := by decide +kernel
private theorem brec_hdr : ∀ j < 46, bLast j = true → bRecA j + 64 = bHdrA (bNextL j) ∧
    bRecA (j + 1) = bHdrA (bNextL j) + 32 ∧ bNextL j < 4 ∧ bStart (bNextL j) = j + 1 := by decide +kernel
private theorem brec_end : bRecA 46 + 64 = 0xff35b0 := by decide
private theorem bmono : ∀ i < 47, ∀ j < 47, i < j → bRecA i + 64 ≤ bRecA j := by decide +kernel
private theorem bhdr_after : ∀ i < 47, ∀ l < 4, i < bStart l → bRecA i + 64 ≤ bHdrA l := by decide +kernel
private theorem brec_range : ∀ j < 47, 0xff2970 + 32 ≤ bRecA j ∧ bRecA j + 64 ≤ 0xff35b0 ∧ bRecA j % 8 = 0 := by decide +kernel
private theorem bhdr_range : ∀ l < 4, 0xff2970 ≤ bHdrA l ∧ bHdrA l + 80 ≤ 0xff35b0 ∧ bHdrA l % 8 = 0 := by decide +kernel
private theorem blay_next : ∀ j < 46, bLast j = false → bLay (j + 1) = bLay j := by decide +kernel
private theorem blay_hdr : ∀ j < 46, bLast j = true → bLay (j + 1) = bNextL j := by decide +kernel
private theorem blay_lt : ∀ j < 47, bLay j < 4 ∧ bStart (bLay j) ≤ j ∧ bHdrA (bLay j) + 32 ≤ bRecA j := by decide +kernel
private theorem blay_start : ∀ j < 47, ∀ l < 4, bLay j < l → j < bStart l := by decide +kernel
private theorem blay_lt_next : ∀ j < 46, bLast j = true → bLay j < bNextL j := by decide +kernel
private theorem blay_succ : ∀ j < 46, bLast j = true → bNextL j = bLay j + 1 := by decide +kernel
private theorem bhdr_before : ∀ j < 47, ∀ l < 4, l ≤ bLay j → bHdrA l + 32 ≤ bRecA j := by decide +kernel
private theorem bhdr_mono : ∀ l < 4, ∀ m < 4, l < m → bHdrA l + 80 ≤ bHdrA m := by decide +kernel
private theorem bsp_hdr : ∀ l < 4,
    W ((booksSparseNat >>> (8 * bHdrOff l)) % 2 ^ 64) = bBaseL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 24))) % 2 ^ 64) = bCntL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 72))) % 2 ^ 64) = bCL.getD l 0 ∧
    W ((booksSparseNat >>> (8 * (bHdrOff l + 8))) % 2 ^ 64) = bHd0L.getD l 0 := by decide +kernel
private theorem bsp_rec : ∀ j < 47,
    W ((booksSparseNat >>> (8 * bRecOff.getD j 0)) % 2 ^ 64) = bW0 j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 48))) % 2 ^ 64) = bDs j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 56))) % 2 ^ 64) = bN j ∧
    W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + 16))) % 2 ^ 64) = bW2 j := by decide +kernel
private theorem bfull_cells : ∀ j < 47, ∀ c < 4,
    (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0 =
      W ((booksFullNat >>> (8 * (bRecOff.getD j 0 + bCellOff c))) % 2 ^ 64) := by decide +kernel
private theorem bfull_hdr8 : ∀ j < 47, bLast j = true →
    bClr j = W ((booksFullNat >>> (8 * (bHdrOff (bLay j) + 8))) % 2 ^ 64) := by decide +kernel
private theorem bfull_hdr16 : ∀ l < 4,
    bCap (bW0 (bStart l)) = W ((booksFullNat >>> (8 * (bHdrOff l + 16))) % 2 ^ 64) := by decide +kernel

private def bWordKind (w : Nat) : Nat :=
  let o := 8 * w
  if o = 8 ∨ o = 680 ∨ o = 1608 ∨ o = 2280 then 1
  else if o = 16 ∨ o = 688 ∨ o = 1616 ∨ o = 2288 then 2
  else if bRecOff.any (fun r => o = r + 8 ∨ o = r + 16 ∨ o = r + 32 ∨ o = r + 40) then 3
  else 0
private theorem bkeep_bytes : ∀ w < 392, bWordKind w = 0 →
    (booksSparseNat >>> (8 * (8 * w))) % 2 ^ 64 = (booksFullNat >>> (8 * (8 * w))) % 2 ^ 64 := by
  decide +kernel

private theorem brec_hdr_ne' {j l off k : Nat} (hj : j < 47) (hl : l < 4) (hoff : off < 64) (hk : k < 32) :
    W (bRecA j + off) ≠ W (bHdrA l + k) := by
  have rj := brec_range j hj; have rl := bhdr_range l hl
  apply W_ne (by omega) (by omega)
  by_cases h : l ≤ bLay j
  · have := bhdr_before j hj l hl h; omega
  · have := bhdr_after j hj l hl (blay_start j hj l hl (by omega)); omega

private theorem bcell_hdr_ne {j l c k : Nat} (hj : j < 47) (hl : l < 4) (hc : c < 4) (hk : k = 8 ∨ k = 16) :
    W (bRecA j + bCellOff c) ≠ W (bHdrA l + k) :=
  brec_hdr_ne' hj hl (by unfold bCellOff; interval_cases c <;> simp) (by omega)

private theorem bhdr_ne' {l m o₁ o₂ : Nat} (hl : l < 4) (hm : m < 4) (hlm : l ≠ m) (h1 : o₁ < 80) (h2 : o₂ < 80) :
    W (bHdrA l + o₁) ≠ W (bHdrA m + o₂) := by
  have rl := bhdr_range l hl; have rm := bhdr_range m hm
  apply W_ne (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hlm with h | h
  · have := bhdr_mono l hl m hm h; omega
  · have := bhdr_mono m hm l hl h; omega

private theorem bhdr_ne {l m : Nat} (hl : l < 4) (hm : m < 4) {k₁ k₂ : Nat} (h1 : k₁ = 8 ∨ k₁ = 16)
    (h2 : k₂ = 8 ∨ k₂ = 16) (hne : l ≠ m ∨ k₁ ≠ k₂) : W (bHdrA l + k₁) ≠ W (bHdrA m + k₂) := by
  have rl := bhdr_range l hl; have rm := bhdr_range m hm
  apply W_ne (by omega) (by omega)
  rcases Nat.lt_trichotomy l m with h | h | h
  · have := bhdr_mono l hl m hm h; omega
  · subst h; rcases hne with h | h
    · exact absurd rfl h
    · omega
  · have := bhdr_mono m hm l hl h; omega

private theorem bcell_ne {j j' c c' : Nat} (hj : j < 47) (hj' : j' < 47) (hc : c < 4) (hc' : c' < 4) (h : j < j') :
    W (bRecA j + bCellOff c) ≠ W (bRecA j' + bCellOff c') := by
  have m := bmono j hj j' hj' h; have rj := brec_range j' hj'
  apply W_ne (by unfold bCellOff; interval_cases c <;> simp <;> omega)
    (by unfold bCellOff; interval_cases c' <;> simp <;> omega)
  unfold bCellOff; interval_cases c <;> interval_cases c' <;> simp <;> omega

private theorem bW_ne_off {a o₁ o₂ : Nat} (ha : a + 64 < 2 ^ 64) (h1 : o₁ < 64) (h2 : o₂ < 64) (hne : o₁ ≠ o₂) :
    W (a + o₁) ≠ W (a + o₂) := W_ne (by omega) (by omega) (by omega)

private theorem rbLayer_run {im : Image} (hc : CodeAt im 0x77c4#64 rbLayerCode) (s : MachineState)
    (hpc : s.pc = 0x77c4#64) {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h5 : s.getReg .x5 = W h) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = 0x77f8#64 ∧ t.getReg .x5 = W (h + 32) ∧ t.getReg .x9 = W h ∧
      regsBBS t = ⟨0x700000#64, s.getMem (W h), 1#64, s.getMem (W (h + 24)), s.getMem (W (h + 72)), 1#64,
        s.getMem (W (h + 8))⟩ ∧
      ∀ q, t.getMem q = if q = W (h + 16) then bCap (s.getMem (W (h + 32))) else s.getMem q := by
  have hm := mem24
  have v (k : Nat) (hk : k + 8 ≤ 80) (hk8 : k % 8 = 0) : accessValid (W (h + k)) 8 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e0 : W h + 0#64 = W h := BitVec.add_zero _
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have e24 : W h + 24#64 = W (h + 24) := bv_ofNat_add h 24
  have e32 : W h + 32#64 = W (h + 32) := bv_ofNat_add h 32
  have e72 : W h + 72#64 = W (h + 72) := bv_ofNat_add h 72
  have e16 : W h + 16#64 = W (h + 16) := bv_ofNat_add h 16
  have hobl : rbLayerBlk.res.obligs s := by
    simp only [rbLayerBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h5, e0, e8, e24, e32, e72, e16, BitVec.add_zero]
    exact ⟨v 16 (by omega) rfl, v 32 (by omega) rfl, v 72 (by omega) rfl,
      v 8 (by omega) rfl, v 24 (by omega) rfl, by simpa using v 0 (by omega) rfl⟩
  have st := symRun_sound rbLayerBlk hc s hpc hobl
  refine ⟨_, st, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval, h5, e32]
  · simp only [Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval, h5, BitVec.add_zero]
  · simp only [regsBBS, Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval,
      h5, e0, e8, e24, e32, e72, BitVec.add_zero]
  · intro q
    rw [Result.toState_getMem]
    simp only [rbLayerBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, e32, e16, bCap, BitVec.add_zero]

set_option maxHeartbeats 2000000 in
private theorem rbRec_run {im : Image} (hc : CodeAt im 0x77f8#64 rbRecCode) (s : MachineState)
    (hpc : s.pc = 0x77f8#64) {a : Nat} (ha2 : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0) (h5 : s.getReg .x5 = W a) :
    ∃ t cy, Steps im s 52 cy t ∧ cy ≤ 180 ∧
      t.pc = (if (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).cnt = 0#64
        then 0x78c8#64 else 0x77f8#64) ∧
      t.getReg .x5 = W (a + 64) ∧ t.getReg .x9 = s.getReg .x9 ∧
      regsBBS t = bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56))) ∧
      (∀ c < 4, t.getMem (W (a + bCellOff c)) =
        (bOuts (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 16)))).getD c 0) ∧
      (∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → q ≠ W (a + 16) → t.getMem q = s.getMem q) := by
  have hm := mem24
  have v (k : Nat) (hk : k + 8 ≤ 64) (hk8 : k % 8 = 0) : accessValid (s.getReg .x5 + BitVec.ofNat 64 k) 8 = true := by
    rw [h5, bv_ofNat_add a k]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e0 : W a + 0#64 = W a := BitVec.add_zero _
  have e8 : W a + 8#64 = W (a + 8) := bv_ofNat_add a 8
  have e16 : W a + 16#64 = W (a + 16) := bv_ofNat_add a 16
  have e32 : W a + 32#64 = W (a + 32) := bv_ofNat_add a 32
  have e40 : W a + 40#64 = W (a + 40) := bv_ofNat_add a 40
  have e48 : W a + 48#64 = W (a + 48) := bv_ofNat_add a 48
  have e56 : W a + 56#64 = W (a + 56) := bv_ofNat_add a 56
  have hobl : rbRecBlk.res.obligs s := by
    simp only [rbRecBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 16 (by omega) rfl, v 56 (by omega) rfl, v 40 (by omega) rfl,
      v 48 (by omega) rfl, v 32 (by omega) rfl, v 8 (by omega) rfl, v 0 (by omega) rfl⟩
  have st := symRun_sound rbRecBlk hc s hpc hobl
  refine ⟨_, _, st, by decide, ?_, ?_, SymState.regsPreserved (clob := [.x5,.x6,.x7,.x8,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x30,.x31]) rfl s _ .x9 (by decide), ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, rbRecBlk.res, E.eval, CmpOp.eval, BinOp.eval, bStep, regsBBS]
    by_cases h : s.getReg Reg.x28 + 18446744073709551615#64 = 0#64 <;> simp [h]
  · simp only [Result.toState_getReg, rbRecBlk.res, RegFile.get, E.eval, BinOp.eval, h5]
    exact bv_ofNat_add a 64
  · simp only [regsBBS, Result.toState_getReg, rbRecBlk.res, RegFile.get, E.eval, BinOp.eval,
      h5, e48, e56, bStep, bEs, bBs, bCap, bMd, bPn, bHn, bD]; rfl
  · intro c hc'
    have n8_16 := bW_ne_off (a:=a) (by omega) (by decide : 8 < 64) (by decide : 16 < 64) (by decide)
    have n8_32 := bW_ne_off (a:=a) (by omega) (by decide : 8 < 64) (by decide : 32 < 64) (by decide)
    have n8_40 := bW_ne_off (a:=a) (by omega) (by decide : 8 < 64) (by decide : 40 < 64) (by decide)
    have n32_16 := bW_ne_off (a:=a) (by omega) (by decide : 32 < 64) (by decide : 16 < 64) (by decide)
    have n32_40 := bW_ne_off (a:=a) (by omega) (by decide : 32 < 64) (by decide : 40 < 64) (by decide)
    have n40_16 := bW_ne_off (a:=a) (by omega) (by decide : 40 < 64) (by decide : 16 < 64) (by decide)
    match c, hc' with
    | 0, _ =>
      rw [show bCellOff 0 = 8 from rfl, Result.toState_getMem]
      simp only [rbRecBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, e0, e8, e16, e32, e40, e48, e56,
        n8_16, n8_32, n8_40, if_true, if_false, bOuts, regsBBS, List.getD_cons_zero]
    | 1, _ =>
      rw [show bCellOff 1 = 32 from rfl, Result.toState_getMem]
      simp only [rbRecBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, e0, e8, e16, e32, e40, e48, e56,
        n32_16, n32_40, if_true, if_false, bOuts, bMd, regsBBS, List.getD_cons_succ, List.getD_cons_zero]
    | 2, _ =>
      rw [show bCellOff 2 = 40 from rfl, Result.toState_getMem]
      simp only [rbRecBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, e0, e8, e16, e32, e40, e48, e56,
        n40_16, if_true, if_false, bOuts, bEs, bBs, bCap, bMd, regsBBS, List.getD_cons_succ, List.getD_cons_zero]; rfl
    | 3, _ =>
      rw [show bCellOff 3 = 16 from rfl, Result.toState_getMem]
      simp only [rbRecBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, e0, e8, e16, e32, e40, e48, e56,
        n8_16.symm, n32_16.symm, n40_16.symm, if_true, if_false, bOuts, bHv, bPn, bHn, bD, regsBBS,
        List.getD_cons_succ, List.getD_cons_zero]; rfl
  · intro q h8 h32 h40 h16
    apply Result.toState_getMem_frame
    simp only [rbRecBlk.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    · simpa only [Addr.eval, E.eval, h5, e16] using h16
    · simpa only [Addr.eval, E.eval, h5, e40] using h40
    · simpa only [Addr.eval, E.eval, h5, e32] using h32
    · simpa only [Addr.eval, E.eval, h5, e8] using h8

private theorem rbEnd_run {im : Image} (hc : CodeAt im 0x78c8#64 rbEndCode) (s : MachineState)
    (hpc : s.pc = 0x78c8#64) {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h9 : s.getReg .x9 = W h) :
    ∃ t, Steps im s 7 7 t ∧
      t.pc = (if s.getReg .x5 = W 0xff35b0 then 0x78e4#64 else 0x77c4#64) ∧
      t.getReg .x5 = s.getReg .x5 ∧
      ∀ q, t.getMem q = if q = W (h + 8) then
        BinOp.eval .sub (BinOp.eval .add (s.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (s.getReg .x29) 4#64)
        else s.getMem q := by
  have hm := mem24
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have hobl : rbEndBlk.res.obligs s := by
    simp only [rbEndBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, e8]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have st := symRun_sound rbEndBlk hc s hpc hobl
  refine ⟨_, st, ?_, SymState.regsPreserved (clob := [.x16, .x17]) rfl s _ .x5 (by decide), ?_⟩
  · simp only [Result.toState_pc, rbEndBlk.res, E.eval, CmpOp.eval, BinOp.eval]
    by_cases he : s.getReg .x5 = W 0xff35b0 <;> simp [he]
  · intro q
    rw [Result.toState_getMem]
    simp only [rbEndBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, e8]

set_option maxHeartbeats 2500000 in
private theorem rb_loop {im : Image} (hc : CodeAt im 0x77bc#64 rbCode) :
    ∀ n i (s : MachineState), i + n = 47 → 0 < n → s.pc = 0x77f8#64 →
      s.getReg .x5 = W (bRecA i) → regsBBS s = bSt i → s.getReg .x9 = W (bHdrA (bLay i)) →
      (∀ j, i ≤ j → j < 47 → s.getMem (W (bRecA j)) = bW0 j ∧ s.getMem (W (bRecA j + 48)) = bDs j ∧
        s.getMem (W (bRecA j + 56)) = bN j ∧ s.getMem (W (bRecA j + 16)) = bW2 j) →
      (∀ l < 4, i < bStart l → s.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
        s.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ s.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
        s.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 72 * n ∧ c ≤ 200 * n ∧ t.pc = 0x78e4#64 ∧
        (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
          (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
          t.getMem q = s.getMem q) ∧
        (∀ j c, i ≤ j → j < 47 → c < 4 →
          t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
        (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
        (∀ l < 4, bLay i < l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i s hin _ hpc h5 hg h9 hrows hhdr
    have hi : i < 47 := by omega
    obtain ⟨ra1, ra2, ra8⟩ := brec_range i hi
    obtain ⟨li4, lstart, lhdr⟩ := blay_lt i hi
    have hcR : CodeAt im 0x77f8#64 rbRecCode := code_slice hc 15 52 (by decide) (by decide) (by decide)
    obtain ⟨u, cu, su, hcu, upc, u5, u9, ug, ucell, uframe⟩ :=
      rbRec_run hcR s hpc (a := bRecA i) (by omega) ra8 h5
    obtain ⟨r0, r48, r56, r16⟩ := hrows i (le_refl _) hi
    rw [r0, r48, r56, hg] at upc ug
    rw [r0, r48, r16, hg] at ucell
    simp only [bcnt_ok i hi] at upc
    have u9' : u.getReg .x9 = W (bHdrA (bLay i)) := u9.trans h9
    have notc : ∀ q : Word, (∀ c < 4, q ≠ W (bRecA i + bCellOff c)) → u.getMem q = s.getMem q :=
      fun q hq => uframe q (hq 0 (by decide)) (hq 1 (by decide)) (hq 2 (by decide)) (hq 3 (by decide))
    have far (x : Nat) (hx : x + 8 ≤ bRecA i ∨ bRecA i + 64 ≤ x) (hx2 : x + 8 < 2 ^ 64) :
        u.getMem (W x) = s.getMem (W x) := by
      apply notc; intro c hc'
      apply W_ne (by omega) (by unfold bCellOff; interval_cases c <;> simp <;> omega)
      unfold bCellOff; interval_cases c <;> simp <;> omega
    cases n with
    | zero =>
      obtain rfl : i = 46 := by omega
      rw [if_pos (by decide)] at upc
      have hcE : CodeAt im 0x78c8#64 rbEndCode := code_slice hc 67 7 (by decide) (by decide) (by decide)
      have hl3 := bhdr_range 3 (by decide)
      obtain ⟨t, st, tpc, _, tm⟩ := rbEnd_run hcE u upc (by omega) hl3.2.2 u9'
      rw [u5, brec_end, if_pos rfl] at tpc
      have tclr : BinOp.eval .sub (BinOp.eval .add (u.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (u.getReg .x29) 4#64) = bClr 46 := by
        have h7 : u.getReg .x7 = (bStep (bSt 46) (bW0 46) (bDs 46) (bN 46)).b := congrArg BBS.b ug
        have h29 : u.getReg .x29 = (bStep (bSt 46) (bW0 46) (bDs 46) (bN 46)).c := congrArg BBS.c ug
        rw [h7, h29]; rfl
      refine ⟨t, 52 + 7, cu + 7, su.trans st, by omega, by omega, tpc, ?_, ?_, ?_, ?_⟩
      · intro q hq1 hq2 _
        rw [tm, if_neg (hq2 3 (by decide) (by decide))]
        exact notc q (hq1 46 (le_refl _) (by decide))
      · intro j c hj1 hj2 hc'
        obtain rfl : j = 46 := by omega
        rw [tm, if_neg (bcell_hdr_ne (by decide) (by decide) hc' (.inl rfl))]
        exact ucell c hc'
      · intro j hj1 hj2 _
        obtain rfl : j = 46 := by omega
        rw [tm, if_pos (by decide), tclr]
      · intro l hl hgt; exfalso; change 3 < l at hgt; omega
    | succ n =>
      have hi1 : i + 1 < 47 := by omega
      have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 72 → cv ≤ 200 →
          v.pc = 0x77f8#64 → v.getReg .x5 = W (bRecA (i + 1)) → regsBBS v = bSt (i + 1) →
          v.getReg .x9 = W (bHdrA (bLay (i + 1))) →
          bLay i ≤ bLay (i + 1) → (bLast i = false → bLay (i + 1) = bLay i) →
          (∀ q : Word, q ≠ W (bHdrA (bLay i) + 8) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
            v.getMem q = u.getMem q) →
          (bLast i = true → v.getMem (W (bHdrA (bLay i) + 8)) = bClr i) →
          (∀ l < 4, bLay i < l → l ≤ bLay (i + 1) → v.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) →
          (∀ j, i + 1 ≤ j → j < 47 → v.getMem (W (bRecA j)) = bW0 j ∧ v.getMem (W (bRecA j + 48)) = bDs j ∧
            v.getMem (W (bRecA j + 56)) = bN j ∧ v.getMem (W (bRecA j + 16)) = bW2 j) →
          (∀ l < 4, i + 1 < bStart l → v.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
            v.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ v.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
            v.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
          ∃ t k c, Steps im s k c t ∧ k ≤ 72 * (n + 2) ∧ c ≤ 200 * (n + 2) ∧ t.pc = 0x78e4#64 ∧
            (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
              (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, bLay i < l → q ≠ W (bHdrA l + 16)) →
              t.getMem q = s.getMem q) ∧
            (∀ j c, i ≤ j → j < 47 → c < 4 →
              t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
            (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
            (∀ l < 4, bLay i < l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
        intro v kv cv sv hkv hcv vpc v5 vg v9 hle hsame vmem v8 v16 vrows vhdrs
        obtain ⟨t, k, c, st, hk, hc', tpc, tfr, tcl, th8, th16⟩ :=
          ih (i + 1) v (by omega) (by omega) vpc v5 vg v9 vrows vhdrs
        refine ⟨t, kv + k, cv + c, sv.trans st, by omega, by omega, tpc, ?_, ?_, ?_, ?_⟩
        · intro q hq1 hq2 hq3
          rw [tfr q (fun j h1 h2 c hc => hq1 j (by omega) h2 c hc)
            (fun l hl h => hq2 l hl (by omega)) (fun l hl h => hq3 l hl (by omega)),
            vmem q (hq2 _ li4 (le_refl _)) hq3]
          exact notc q (hq1 i (le_refl _) hi)
        · intro j c hj1 hj2 hc'
          by_cases hj : j = i
          · subst hj
            rw [tfr _ (fun j' h1 h2 c' hc'' => bcell_ne hi h2 hc' hc'' (by omega))
              (fun l hl _ => bcell_hdr_ne hi hl hc' (.inl rfl))
              (fun l hl _ => bcell_hdr_ne hi hl hc' (.inr rfl)),
              vmem _ (bcell_hdr_ne hi li4 hc' (.inl rfl))
              (fun l hl _ => bcell_hdr_ne hi hl hc' (.inr rfl))]
            exact ucell c hc'
          · exact tcl j c (by omega) hj2 hc'
        · intro j hj1 hj2 hlast
          by_cases hj : j = i
          · subst hj
            have hlt' : bLay j < bLay (j + 1) := by rw [blay_hdr j (by omega) hlast]; exact blay_lt_next j (by omega) hlast
            rw [tfr _ (fun j' h1 h2 c' hc'' => (bcell_hdr_ne h2 li4 hc'' (.inl rfl)).symm)
              (fun l hl h => bhdr_ne li4 hl (.inl rfl) (.inl rfl) (.inl (by omega)))
              (fun l hl h => bhdr_ne li4 hl (.inl rfl) (.inr rfl) (.inr (by decide)))]
            exact v8 hlast
          · exact th8 j (by omega) hj2 hlast
        · intro l hl hlt
          by_cases hle' : l ≤ bLay (i + 1)
          · rw [tfr _ (fun j' h1 h2 c' hc'' => (bcell_hdr_ne h2 hl hc'' (.inr rfl)).symm)
              (fun m hm _ => bhdr_ne hl hm (.inr rfl) (.inl rfl) (.inr (by decide)))
              (fun m hm hm' => bhdr_ne hl hm (.inr rfl) (.inr rfl) (.inl (by omega)))]
            exact v16 l hl hlt hle'
          · exact th16 l hl (by omega)
      cases hlast : bLast i
      · simp [hlast] at upc
        have hrn := brec_next i hi hlast
        have hln := blay_next i (by omega) hlast
        refine finish u 52 cu su (by omega) (by omega) upc (by rw [u5, hrn])
          (by rw [ug]; simp [bSt, hlast]) (by rw [u9', hln]) (by omega) (fun _ => hln)
          (fun _ _ _ => rfl) (fun h => by rw [hlast] at h; cases h) (fun l _ h1 h2 => by omega) ?_ ?_
        · intro j hj1 hj2
          have hm := bmono i hi j hj2 (by omega); have rj := brec_range j hj2
          rw [far _ (.inr hm) (by omega), far _ (.inr (by omega)) (by omega),
            far _ (.inr (by omega)) (by omega), far _ (.inr (by omega)) (by omega)]
          exact hrows j (by omega) hj2
        · intro l hl hlt
          have ha := bhdr_after i hi l hl (by omega); have rl := bhdr_range l hl
          rw [far _ (.inr ha) (by omega), far _ (.inr (by omega)) (by omega),
            far _ (.inr (by omega)) (by omega), far _ (.inr (by omega)) (by omega)]
          exact hhdr l hl (by omega)
      · simp [hlast] at upc
        obtain ⟨hn1, hn2, hn3, hn4⟩ := brec_hdr i (by omega) hlast
        have hln := blay_hdr i (by omega) hlast
        have hls := blay_succ i (by omega) hlast
        have hrl := bhdr_range (bLay i) li4
        have hrn := bhdr_range (bNextL i) hn3
        have hcE : CodeAt im 0x78c8#64 rbEndCode := code_slice hc 67 7 (by decide) (by decide) (by decide)
        obtain ⟨w, sw, wpc, w5, wm⟩ := rbEnd_run hcE u upc (by omega) hrl.2.2 u9'
        have hne_end : bRecA i + 64 ≠ 0xff35b0 := by rw [hn1]; omega
        rw [u5, if_neg (W_ne (by omega) (by decide) hne_end)] at wpc
        have w5' : w.getReg .x5 = W (bHdrA (bNextL i)) := by rw [w5, u5, hn1]
        have hcL : CodeAt im 0x77c4#64 rbLayerCode := code_slice hc 2 13 (by decide) (by decide) (by decide)
        obtain ⟨v, sv, vpc, v5, v9, vg, vm⟩ := rbLayer_run hcL w wpc (by omega) hrn.2.2 w5'
        have wclr : BinOp.eval .sub (BinOp.eval .add (u.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (u.getReg .x29) 4#64) = bClr i := by
          have h7 : u.getReg .x7 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).b := congrArg BBS.b ug
          have h29 : u.getReg .x29 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).c := congrArg BBS.c ug
          rw [h7, h29]; rfl
        have ha_nxt := bhdr_after i hi (bNextL i) hn3 (by omega)
        have hdr_w (o : Nat) (ho : o + 8 ≤ 80) : w.getMem (W (bHdrA (bNextL i) + o)) = s.getMem (W (bHdrA (bNextL i) + o)) := by
          rw [wm, if_neg (bhdr_ne' hn3 li4 (by omega) (by omega) (by decide)), far _ (.inr (by omega)) (by omega)]
        obtain ⟨hb0, hb24, hb72, hb8⟩ := hhdr (bNextL i) hn3 (by omega)
        have hrec0 : w.getMem (W (bHdrA (bNextL i) + 32)) = bW0 (i + 1) := by
          rw [show bHdrA (bNextL i) + 32 = bRecA (i + 1) + 0 by omega, wm,
            if_neg (brec_hdr_ne' hi1 li4 (by decide : 0 < 64) (by decide : 8 < 32)),
            Nat.add_zero, far _ (.inr (bmono i hi (i + 1) hi1 (by omega))) (by have := brec_range (i + 1) hi1; omega)]
          exact (hrows (i + 1) (by omega) hi1).1
        refine finish v (52 + 7 + 13) (cu + 7 + 13) ((su.trans sw).trans sv) (by omega) (by omega) vpc
          (by rw [v5, hn2]) ?_ (by rw [v9, hln]) (by omega) (fun h => by rw [hlast] at h; cases h) ?_ ?_ ?_ ?_ ?_
        · have hdr_w0 : w.getMem (W (bHdrA (bNextL i))) = s.getMem (W (bHdrA (bNextL i))) := hdr_w 0 (by decide)
          rw [vg, hdr_w0, hdr_w 24 (by decide), hdr_w 72 (by decide), hdr_w 8 (by decide),
            hb0, hb24, hb72, hb8]
          simp [bSt, hlast, bReset]
        · intro q hq8 hq16
          rw [vm, if_neg (hq16 (bNextL i) hn3 (by omega)), wm, if_neg hq8]
        · intro _
          rw [vm, if_neg (bhdr_ne li4 hn3 (.inl rfl) (.inr rfl) (.inr (by decide))), wm, if_pos rfl, wclr]
        · intro l hl hgt hle'
          obtain rfl : l = bNextL i := by omega
          rw [vm, if_pos rfl, hrec0, hn4]
        · intro j hj1 hj2
          have hm := bmono i hi j hj2 (by omega); have rj := brec_range j hj2
          have rne (o : Nat) (ho : o < 64) : v.getMem (W (bRecA j + o)) = s.getMem (W (bRecA j + o)) := by
            rw [vm, if_neg (brec_hdr_ne' hj2 hn3 ho (by decide)), wm, if_neg (brec_hdr_ne' hj2 li4 ho (by decide)),
              far _ (.inr (by omega)) (by omega)]
          rw [show W (bRecA j) = W (bRecA j + 0) by rfl, rne 0 (by decide), rne 48 (by decide),
            rne 56 (by decide), rne 16 (by decide)]
          exact hrows j (by omega) hj2
        · intro l hl hlt
          have hgt : bNextL i < l := by
            have hmono : ∀ a < 4, ∀ b < 4, a ≤ b → bStart a ≤ bStart b := by decide +kernel
            by_contra hle'
            have := hmono l hl (bNextL i) hn3 (by omega)
            omega
          have ha := bhdr_after i hi l hl (by omega); have rl := bhdr_range l hl
          have hne (o : Nat) (ho : o < 80) : v.getMem (W (bHdrA l + o)) = s.getMem (W (bHdrA l + o)) := by
            rw [vm, if_neg (bhdr_ne' hl hn3 (by omega) ho (by decide)),
              wm, if_neg (bhdr_ne' hl li4 (by omega) ho (by decide)),
              far _ (.inr (by omega)) (by omega)]
          rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, hne 0 (by decide), hne 24 (by decide),
            hne 72 (by decide), hne 8 (by decide)]
          exact hhdr l hl (by omega)

set_option maxHeartbeats 4000000 in
theorem rb_run {im : Image} (hc : CodeAt im 0x77bc#64 rbCode) (s : MachineState) (hpc : s.pc = 0x77bc#64)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M) (hlo : M % 2 ^ (8 * 3136) = booksSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 3399 ∧ c ≤ 9415 ∧ t.pc = 0x78e4#64 ∧
      BytesAt t 0xff2970 54928 ((M >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat) ∧
      MemEqOutside [(0xff2970, 0xff35b0)] s t := by
  have memw (o : Nat) (ho : o % 8 = 0) (h8 : o + 8 ≤ 3136) :
      s.getMem (W (0xff2970 + o)) = W ((booksSparseNat >>> (8 * o)) % 2 ^ 64) := by
    rw [bword_of_bytes hb (by decide) o ho (by omega) (by decide), bshift_mod M 3136 o h8, hlo]
  have hcI : CodeAt im 0x77bc#64 rbInitCode := code_slice hc 0 2 (by decide) (by decide) (by decide)
  have hcL : CodeAt im 0x77c4#64 rbLayerCode := code_slice hc 2 13 (by decide) (by decide) (by decide)
  have s0 := symRun_sound rbInitBlk hcI s hpc trivial
  let u0 := rbInitBlk.res.toState s
  have u0m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hr0 := bhdr_range 0 (by decide)
  obtain ⟨u1, s1, u1pc, u15, u19, u1g, u1m⟩ := rbLayer_run hcL u0 rfl (h := bHdrA 0) (by omega) hr0.2.2 rfl
  have sprec (j : Nat) (hj : j < 47) (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 64) :
      s.getMem (W (bRecA j + o)) = W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + o))) % 2 ^ 64) := by
    have r2 : bRecOff.getD j 0 + 64 ≤ 3136 := by have := (brec_range j hj).2.1; unfold bRecA at this; omega
    have r8 : bRecOff.getD j 0 % 8 = 0 := by have := (brec_range j hj).2.2; unfold bRecA at this; omega
    rw [show bRecA j + o = 0xff2970 + (bRecOff.getD j 0 + o) by unfold bRecA; omega]
    exact memw _ (by omega) (by omega)
  have sphdr (l : Nat) (hl : l < 4) (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 80) :
      s.getMem (W (bHdrA l + o)) = W ((booksSparseNat >>> (8 * (bHdrOff l + o))) % 2 ^ 64) := by
    have r2 : bHdrOff l + 80 ≤ 3136 := by have := (bhdr_range l hl).2.1; unfold bHdrA at this; omega
    have r8 : bHdrOff l % 8 = 0 := by have := (bhdr_range l hl).2.2; unfold bHdrA at this; omega
    rw [show bHdrA l + o = 0xff2970 + (bHdrOff l + o) by unfold bHdrA; omega]
    exact memw _ (by omega) (by omega)
  obtain ⟨hb0, hb24, hb72, hb8⟩ := bsp_hdr 0 (by decide)
  have g0 : regsBBS u1 = bSt 0 := by
    rw [u1g, u0m, u0m, u0m, u0m]
    show _ = bReset 0; simp only [bReset]
    rw [show W (bHdrA 0) = W (bHdrA 0 + 0) by rfl, sphdr 0 (by decide) 0 (by decide) (by decide),
      sphdr 0 (by decide) 24 (by decide) (by decide), sphdr 0 (by decide) 72 (by decide) (by decide),
      sphdr 0 (by decide) 8 (by decide) (by decide),
      show bHdrOff 0 + 0 = bHdrOff 0 from rfl, hb0, hb24, hb72, hb8]
  rw [show bHdrA 0 + 32 = bRecA 0 from rfl] at u15
  have rows : ∀ j, 0 ≤ j → j < 47 → u1.getMem (W (bRecA j)) = bW0 j ∧ u1.getMem (W (bRecA j + 48)) = bDs j ∧
      u1.getMem (W (bRecA j + 56)) = bN j ∧ u1.getMem (W (bRecA j + 16)) = bW2 j := by
    intro j _ hj
    obtain ⟨a, b, c, d⟩ := bsp_rec j hj
    have rw1 (o : Nat) (ho : o < 64) : u1.getMem (W (bRecA j + o)) = s.getMem (W (bRecA j + o)) := by
      rw [u1m, if_neg (brec_hdr_ne' hj (by decide : 0 < 4) ho (by decide)), u0m]
    rw [show W (bRecA j) = W (bRecA j + 0) by rfl, rw1 0 (by decide), rw1 48 (by decide), rw1 56 (by decide),
      rw1 16 (by decide), sprec j hj 0 (by decide) (by decide), sprec j hj 48 (by decide) (by decide),
      sprec j hj 56 (by decide) (by decide), sprec j hj 16 (by decide) (by decide)]
    exact ⟨by simpa using a, b, c, d⟩
  have hdrs : ∀ l < 4, 0 < bStart l → u1.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ u1.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0 := by
    intro l hl hpos
    obtain ⟨a, b, c, d⟩ := bsp_hdr l hl
    have hl0 : l ≠ 0 := by intro e; subst e; simp [bStart, bStarts] at hpos
    have rw1 (o : Nat) (ho : o < 80) : u1.getMem (W (bHdrA l + o)) = s.getMem (W (bHdrA l + o)) := by
      rw [u1m, if_neg (bhdr_ne' hl (by decide) hl0 ho (by decide)), u0m]
    rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, rw1 0 (by decide), rw1 24 (by decide), rw1 72 (by decide),
      rw1 8 (by decide), sphdr l hl 0 (by decide) (by decide), sphdr l hl 24 (by decide) (by decide),
      sphdr l hl 72 (by decide) (by decide), sphdr l hl 8 (by decide) (by decide)]
    exact ⟨by simpa using a, b, c, d⟩
  obtain ⟨t, k, c, s2, hk, hc2, tpc, tfr, tcl, th8, th16⟩ :=
    rb_loop hc 47 0 u1 rfl (by decide) u1pc u15 g0 u19 rows hdrs
  have h016 : t.getMem (W (bHdrA 0 + 16)) = bCap (bW0 (bStart 0)) := by
    rw [show bStart 0 = 0 from rfl, tfr _ (fun j _ hj c hc' => (bcell_hdr_ne hj (by decide) hc' (.inr rfl)).symm)
      (fun l hl _ => bhdr_ne (by decide) hl (.inr rfl) (.inl rfl) (.inr (by decide)))
      (fun l hl h => bhdr_ne' (by decide : 0 < 4) hl (by have : bLay 0 = 0 := rfl; omega) (by decide) (by decide)),
      u1m, if_pos rfl, u0m, show bHdrA 0 + 32 = bRecA 0 + 0 from rfl, sprec 0 (by decide) 0 (by decide) (by decide)]
    exact congrArg bCap (by simpa using (bsp_rec 0 (by decide)).1)
  have hbf_lt : booksFullNat < 2 ^ (8 * 3136) := by decide +kernel
  have hlow (i : Nat) (hi : i < 3136) :
      byteOf ((M >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat) i = byteOf booksFullNat i := by
    rw [← byteOf_mod_lt (k := 3136) hi, Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hbf_lt]
  have hhigh (i : Nat) (hi : 3136 ≤ i) :
      byteOf ((M >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat) i = byteOf M i := by
    have e : ((M >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat) >>> (8 * 3136) = M >>> (8 * 3136) := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_comm,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hbf_lt, Nat.zero_add]
    rw [show i = 3136 + (i - 3136) by omega, ← byteOf_shiftRight, e, byteOf_shiftRight]
  have word_eq : ∀ w < 392, t.getMem (W (0xff2970 + 8 * w)) = W ((booksFullNat >>> (8 * (8 * w))) % 2 ^ 64) := by
    intro w hw
    -- Split by word kind: hdr+8, hdr+16, rec cell, or unchanged!
    have hcases : (∃ j < 47, bLast j = true ∧ 8 * w = bHdrOff (bLay j) + 8) ∨
        (∃ l < 4, 8 * w = bHdrOff l + 16) ∨
        (∃ j < 47, ∃ c < 4, 8 * w = bRecOff.getD j 0 + bCellOff c) ∨
        (bWordKind w = 0 ∧ (∀ j < 47, ∀ c < 4, 8 * w ≠ bRecOff.getD j 0 + bCellOff c) ∧
          (∀ l < 4, 8 * w ≠ bHdrOff l + 8) ∧ (∀ l < 4, 8 * w ≠ bHdrOff l + 16)) := by
      revert w hw; decide +kernel
    rcases hcases with ⟨j, hj, hlast, heq⟩ | ⟨l, hl, heq⟩ | ⟨j, hj, c, hc', heq⟩ | ⟨hk0, hnr, hn8, hn16⟩
    · rw [show 0xff2970 + 8 * w = bHdrA (bLay j) + 8 by unfold bHdrA; omega, th8 j (Nat.zero_le _) hj hlast,
        bfull_hdr8 j hj hlast, heq]
    · rw [show 0xff2970 + 8 * w = bHdrA l + 16 by unfold bHdrA; omega]
      by_cases hl0 : l = 0
      · subst hl0; rw [h016, bfull_hdr16 0 (by decide), heq]
      · rw [th16 l hl (by change 0 < l; omega), bfull_hdr16 l hl, heq]
    · rw [show 0xff2970 + 8 * w = bRecA j + bCellOff c by unfold bRecA; omega,
        tcl j c (Nat.zero_le _) hj hc', bfull_cells j hj c hc', heq]
    · rw [tfr _ (fun j _ hj c hc' => W_ne (by omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega) (by unfold bRecA; have := hnr j hj c hc'; omega))
        (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by unfold bHdrA; have := hn8 l hl; omega))
        (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by unfold bHdrA; have := hn16 l hl; omega)),
        u1m, if_neg (W_ne (by omega) (by decide) (by have := hn16 0 (by decide); unfold bHdrA bHdrOff at *; simp at *; omega)),
        u0m, memw (8 * w) (by omega) (by omega), bkeep_bytes w hw hk0]
  refine ⟨t, 2 + 13 + k, 2 + 13 + c, (s0.trans s1).trans s2, by omega, by omega, tpc, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < 3136
    · rw [hlow i hlt, getByte_of_word _ (by decide) i (by omega), word_eq (i / 8) (by omega),
        extractByte_W _ _ _ (by omega)]
      congr 2; omega
    · rw [hhigh i (by omega), getByte_of_word _ (by decide) i (by omega),
        tfr _ (fun j _ hj c hc' => W_ne (by omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega))
          (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by have := bhdr_range l hl; omega))
          (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by have := bhdr_range l hl; omega)),
        u1m, if_neg (W_ne (by omega) (by decide) (by unfold bHdrA bHdrOff; simp; omega)),
        u0m, ← getByte_of_word _ (by decide) i (by omega), hb i hi]
  · intro q hq
    have h1 := hq _ (List.mem_singleton.mpr rfl); simp only at h1
    rw [tfr q (fun j _ hj c hc' e => by
        rw [e, bv_ofNat_toNat_of_lt (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega)] at h1
        have := brec_range j hj; unfold bCellOff at h1; interval_cases c <;> simp at h1 <;> omega)
      (fun l hl _ e => by rw [e, bv_ofNat_toNat_of_lt (by have := bhdr_range l hl; omega)] at h1; have := bhdr_range l hl; omega)
      (fun l hl _ e => by rw [e, bv_ofNat_toNat_of_lt (by have := bhdr_range l hl; omega)] at h1; have := bhdr_range l hl; omega),
      u1m, if_neg (fun e => by rw [e, bv_ofNat_toNat_of_lt (by decide)] at h1; unfold bHdrA bHdrOff at h1; simp at h1), u0m]

end RfRbGen

def rtCode : List (BitVec 32) := [
  0x09050693#32, 0x02200e93#32, 0xffe00293#32, 0x00054303#32, 0x00150513#32, 0x01e37393#32, 0x00d383b3#32, 0x0003d383#32,
  0x00a3de13#32, 0x01ce1e1b#32, 0x3ff3f393#32, 0x00c39393#32, 0x01c3e3b3#32, 0x00535313#32, 0x00530333#32, 0x01631313#32,
  0x00736333#32, 0x0065b023#32, 0x00858593#32, 0x00128293#32, 0xfbd29ee3#32, 0x00858593#32, 0xfac598e3#32, 0x00010067#32]
theorem rtCode_len : rtCode.length = 24 := rfl
def signDataCNat : Nat := 0x3e1c220038d830a028802c40042d38283c243020041b00123410380808005452464442402e7a54542c644242307a5454286442400c7a74544a4442420e1c16a4a4585452464442402e7a54542c644242307a545428644244402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a5454484442402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a545448444244404c5a54544a4442424e5c5658
def signRouteTabNat : Nat := 0xffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c080000000000027800000ffffffffe7028000ffffffff87600000ffffffffa6c80000ffffffffa6880000fffffffff6024000ffffffffd6410000ffffffffe5c08000ffffffffe5808000000000001502d000ffffffff85600000ffffffffa4c80000ffffffffa4880000000000001401b000ffffffffd4410000ffffffffe3c080000000000023800000fffffffff2c24000ffffffff83600000ffffffffa3080000ffffffffa2880000ffffffffc2420000ffffffffd2010000ffffffffe1c08000ffffffffe1808000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1410000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c080000000000027800000ffffffffe7028000ffffffff87600000ffffffffa6c80000ffffffffa6880000fffffffff6024000ffffffffd6410000ffffffffe5c08000ffffffffe5808000000000001502d000ffffffff85600000ffffffffa4c80000ffffffffa4880000000000001401b000ffffffffd4410000ffffffffe3c08000ffffffffd38100000000000023400000fffffffff2c24000ffffffff83200000ffffffffa2880000ffffffffa2480000ffffffffc2020000ffffffffd1c10000ffffffffe1808000ffffffffe1408000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c08000ffffffffd78100000000000027400000ffffffffe7028000ffffffff86e00000ffffffffa6880000ffffffffa6480000fffffffff6024000ffffffffd5c10000ffffffffe5808000ffffffffe5408000000000001502d000ffffffff84e00000ffffffffa4880000ffffffffa4480000000000001401b000ffffffffd3c10000ffffffffe38080000000000023400000fffffffff2c24000ffffffff83200000ffffffffa2880000ffffffffa2480000ffffffffc2020000ffffffffd1c10000ffffffffe1808000ffffffffe1408000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c08000ffffffffd78100000000000027400000ffffffffe7028000ffffffff86e00000ffffffffa6880000ffffffffa6480000fffffffff6024000ffffffffd5c10000ffffffffe5808000ffffffffe5408000000000001502d000ffffffff84e00000ffffffffa4880000ffffffffa4480000000000001401b000ffffffffd3c10000ffffffffe3808000ffffffffd34100000000000023000000fffffffff2c24000ffffffff82a00000ffffffffa2480000ffffffffa2080000ffffffffc1c20000ffffffffd1810000ffffffffe1408000ffffffffe1008000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffe00d8000
def signS1TargetNat : Nat := 0x3e1c220038d830a028802c40042d38283c243020041b00123410380808005452464442402e7a54542c644242307a5454286442400c7a74544a4442420e1c16a4a4585452464442402e7a54542c644242307a545428644244402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a5454484442402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a545448444244404c5a54544a4442424e5c56580000000000113d1f000000000013e2da00000000000f7534000000000014c9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f000000000000013800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000490000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000007c000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000fa00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000248000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003ef00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d3a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000028140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000051000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000470000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004700000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000075000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000d900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000242000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003de00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000ccd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000257f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004900000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000ec00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000246000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003e800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d09000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000026df0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320

section RtGen
open ShrincsGolfCandidate.S2769.Machine.Lz (BytesAt byteOf)

private abbrev RT : Word := 0x7940#64
private abbrev SB : Nat := 0xff3c90
private abbrev DT : Nat := 0xfd6000

private def rb (k : Nat) : Nat := byteOf signDataCNat k
private def rdv (e : Nat) : Nat :=
  byteOf signDataCNat (144 + (e &&& 30)) + 256 * byteOf signDataCNat (144 + (e &&& 30) + 1)
private def rpos (k : Nat) : Nat := 37 * (k / 36) + k % 36
private def rt0 (k : Nat) : Word := W (k % 36) + 0xfffffffffffffffe#64
def rtw (m : Nat) : Word := W ((signRouteTabNat >>> (8 * (8 * m))) % 2 ^ 64)
private def rtVal (e dv : Nat) (t0 : Word) : Word :=
  BinOp.eval .or
    (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .srl (W e) 5#64) t0) 22#64)
    (BinOp.eval .or
      (BinOp.eval .sll (BinOp.eval .and (W dv) 1023#64) 12#64)
      (BinOp.eval (.w .sll) (BinOp.eval .srl (W dv) 10#64) 28#64))

private theorem rt_ok : ∀ k < 144, rtVal (rb k) (rdv (rb k)) (rt0 k) = rtw (rpos k) := by decide +kernel
private theorem rb_lt : ∀ k < 144, (rb k &&& 30) % 2 = 0 ∧ (rb k &&& 30) + 2 ≤ 30 := by decide +kernel
private theorem rt_sent_zero : ∀ j < 4, rtw (37 * j + 36) = 0#64 := by decide +kernel
private theorem rt0_next : ∀ j < 36, (rt0 j + 1#64 = 34#64) = (j = 35) := by decide +kernel
private theorem rt0_succ (k : Nat) (h : k % 36 ≠ 35) : rt0 k + 1#64 = rt0 (k + 1) := by
  have e : (k + 1) % 36 = k % 36 + 1 := by omega
  unfold rt0; rw [e]
  have hk := Nat.mod_lt k (show 36 > 0 by decide)
  generalize k % 36 = j at hk h ⊢
  clear e; revert j; decide
private theorem rt0_start (j : Nat) : rt0 (36 * j) = 0xfffffffffffffffe#64 := by
  unfold rt0; rw [show 36 * j % 36 = 0 by omega]; rfl
private theorem rpos_inj {m k : Nat} (h : rpos m = rpos k) : m = k := by unfold rpos at h; omega

private abbrev rtSetCode : List (BitVec 32) := rtCode.take 2
private abbrev rtOutCode : List (BitVec 32) := (rtCode.drop 2).take 1
private abbrev rtACode : List (BitVec 32) := (rtCode.drop 4).take 3
private abbrev rtBCode : List (BitVec 32) := (rtCode.drop 8).take 13
private abbrev rtCCode : List (BitVec 32) := (rtCode.drop 21).take 2

shrincs_block rtSetBlock := symRun {} rtSetCode RT 2
shrincs_block rtOutBlock := symRun {} rtOutCode (RT + 8#64) 1
shrincs_block rtABlock := symRun {} rtACode (RT + 16#64) 3
shrincs_block rtBBlock := symRun {} rtBCode (RT + 32#64) 13
shrincs_block rtCBlock := symRun {} rtCCode (RT + 84#64) 2

private theorem half_of_bytes {s : MachineState} {B n M : Nat} (hb : BytesAt s B n M) (hB : B % 8 = 0)
    (i : Nat) (hi2 : i % 2 = 0) (hin : i + 2 ≤ n) (hBn : B + n < 2 ^ 64) :
    (s.getHalfword (W (B + i))).toNat = byteOf M i + 256 * byteOf M (i + 1) := by
  have h0 := hb i (by omega)
  have h1 := hb (i + 1) (by omega)
  rw [Lz.getByte_of_word s hB i (by omega)] at h0
  rw [Lz.getByte_of_word s hB (i + 1) (by omega), show (i + 1) / 8 = i / 8 by omega,
    show (i + 1) % 8 = i % 8 + 1 by omega] at h1
  have ea : alignToDword (W (B + i)) = W (B + 8 * (i / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have eo : byteOffset (W (B + i)) = i % 8 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  unfold MachineState.getHalfword
  rw [ea, eo]
  generalize s.getMem (W (B + 8 * (i / 8))) = x at h0 h1
  have q0 := congrArg BitVec.toNat h0
  have q1 := congrArg BitVec.toNat h1
  have b0 := Lz.byteOf_lt M i
  have b1 := Lz.byteOf_lt M (i + 1)
  simp only [extractByte, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at q0 q1 ⊢
  rw [Nat.mod_eq_of_lt b0] at q0
  rw [Nat.mod_eq_of_lt b1] at q1
  rw [show i % 8 / 2 * 16 = i % 8 * 8 by omega, ← q0, ← q1,
    show (i % 8 + 1) * 8 = i % 8 * 8 + 8 by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize x.toNat / 2 ^ (i % 8 * 8) = y
  have := Nat.mod_add_div y 256
  have := Nat.mod_add_div (y / 256) 256
  have := Nat.mod_add_div y 65536
  omega

private theorem lhu_step {im : Image} {pc : Word} {code : List (BitVec 32)} (hc : CodeAt im pc code)
    (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w) {rd rs : Reg}
    (hd : decodeInstruction w = some (.base (.LHU rd rs 0#12)))
    {s : MachineState} (hpc : s.pc = pc + BitVec.ofNat 64 (4 * idx))
    {B n M i : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) (hb : BytesAt s B n M) (hi2 : i % 2 = 0)
    (hin : i + 2 ≤ n) (hrs : s.getReg rs = W (B + i)) :
    Steps im s 1 1 ((s.setReg rd (W (byteOf M i + 256 * byteOf M (i + 1)))).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : s.getReg rs + signExtend12 0#12 = W (B + i) := by
    rw [hrs, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have acc : accessValid (W (B + i)) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs 0#12)) =
      some ((s.setReg rd ((s.getHalfword (W (B + i))).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ha, acc]
  have st := Steps.step ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) step (Steps.refl _)
  have b0 := Lz.byteOf_lt M i
  have b1 := Lz.byteOf_lt M (i + 1)
  have hv : (s.getHalfword (W (B + i))).zeroExtend 64 = W (byteOf M i + 256 * byteOf M (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, half_of_bytes hb hB i hi2 hin (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rwa [hv] at st

private theorem w_and30 : ∀ n < 256, W n &&& 30#64 = W (n &&& 30) := by decide

private theorem win_keep {s t : MachineState} {M : Nat} (hw : BytesAt s SB 174 M)
    (h : ∀ q : Word, SB ≤ q.toNat → q.toNat < SB + 176 → t.getMem q = s.getMem q) : BytesAt t SB 174 M := by
  have hSB : SB = 0xff3c90 := rfl
  intro i hi
  rw [Lz.getByte_of_word t (by decide) i (by omega), h _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), ← Lz.getByte_of_word s (by decide) i (by omega)]
  exact hw i hi

private theorem cell_ne {m : Nat} (hm : m < 148) {q : Word} (hq : SB ≤ q.toNat) : q ≠ W (DT + 8 * m) := by
  have hSB : SB = 0xff3c90 := rfl
  have hDT : DT = 0xfd6000 := rfl
  intro e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at hq; omega

private structure RtAt (s : MachineState) (k : Nat) : Prop where
  win : BytesAt s SB 174 signDataCNat
  done : ∀ m < k, s.getMem (W (DT + 8 * rpos m)) = rtw (rpos m)

private theorem rt_entry {im : Image} (hc : CodeAt im RT rtCode) (s : MachineState) (k : Nat) (hk : k < 144)
    (hpc : s.pc = RT + 12#64) (h10 : s.getReg .x10 = W (SB + k)) (h11 : s.getReg .x11 = W (DT + 8 * rpos k))
    (h13 : s.getReg .x13 = W (SB + 144)) (h5 : s.getReg .x5 = rt0 k) (h29 : s.getReg .x29 = 34#64)
    (hw : BytesAt s SB 174 signDataCNat) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = (if k % 36 = 35 then RT + 84#64 else RT + 12#64) ∧
      t.getReg .x10 = W (SB + (k + 1)) ∧ t.getReg .x11 = W (DT + 8 * rpos k + 8) ∧
      t.getReg .x13 = W (SB + 144) ∧ t.getReg .x29 = 34#64 ∧ t.getReg .x12 = s.getReg .x12 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x5 = rt0 k + 1#64 ∧
      t.getMem (W (DT + 8 * rpos k)) = rtw (rpos k) ∧
      ∀ q : Word, q ≠ W (DT + 8 * rpos k) → t.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSB : SB = 0xff3c90 := rfl
  have hDT : DT = 0xfd6000 := rfl
  have hpk : rpos k < 148 := by unfold rpos; omega
  obtain ⟨he2, he30⟩ := rb_lt k hk
  have s1 := Lz.lbu_step hc 3 (w := 0x00054303#32) (rd := .x6) (rs := .x10) rfl rfl hpc
    (B := SB) (n := 174) (by decide) hw (by omega) h10
  generalize hu1 : (s.setReg .x6 (W (byteOf signDataCNat k))).setPC (s.pc + 4#64) = u1 at s1
  have u1pc : u1.pc = RT + 16#64 := by rw [← hu1]; show s.pc + 4#64 = _; rw [hpc]; rfl
  have u1m : ∀ q, u1.getMem q = s.getMem q := fun q => by
    rw [← hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have u1r : ∀ r, r ≠ .x6 → u1.getReg r = s.getReg r := fun r hr => by
    rw [← hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr e.symm)]
  have u16 : u1.getReg .x6 = W (rb k) := by
    rw [← hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  have s2 := symRun_sound rtABlock (CodeAt.sub hc 4 3 (by decide)) u1 u1pc
    (by simp only [rtABlock.res, Result.obligs, Oblig.all])
  generalize hu2 : rtABlock.res.toState u1 = u2 at s2
  have u2pc : u2.pc = RT + 28#64 := by rw [← hu2]; rfl
  have u2m : ∀ q, u2.getMem q = s.getMem q := fun q => by
    rw [← hu2]; exact (SymState.memEq_of_nil (st := rtABlock.res.st) rfl u1 _ q).trans (u1m q)
  have u2r : RegsPreserved [.x7, .x10] u1 u2 := by rw [← hu2]; exact SymState.regsPreserved rfl u1 _
  have u27 : u2.getReg .x7 = W (SB + (144 + (rb k &&& 30))) := by
    have h7 : u2.getReg .x7 = (u1.getReg .x6 &&& 30#64) + u1.getReg .x13 := by rw [← hu2]; rfl
    have hb : rb k < 256 := Lz.byteOf_lt _ _
    rw [h7, u16, u1r .x13 (by decide), h13, w_and30 _ hb, bv_ofNat_add]
    congr 1; omega
  have u210 : u2.getReg .x10 = W (SB + (k + 1)) := by
    rw [← hu2]
    simp only [Result.toState_getReg, rtABlock.res, RegFile.get, E.eval, BinOp.eval, u1r .x10 (by decide), h10]
    exact bv_ofNat_add _ 1
  have hw2 : BytesAt u2 SB 174 signDataCNat := hw.congr u2m
  have s3 := lhu_step hc 7 (w := 0x0003d383#32) (rd := .x7) (rs := .x7) rfl rfl
    (u2pc.trans (by decide)) (B := SB) (n := 174) (i := 144 + (rb k &&& 30)) (by decide) (by decide) hw2
    (by omega) (by omega) u27
  generalize hu3 : (u2.setReg .x7 (W (byteOf signDataCNat (144 + (rb k &&& 30)) +
    256 * byteOf signDataCNat (144 + (rb k &&& 30) + 1)))).setPC (u2.pc + 4#64) = u3 at s3
  have u3pc : u3.pc = RT + 32#64 := by rw [← hu3]; show u2.pc + 4#64 = _; rw [u2pc]; rfl
  have u3m : ∀ q, u3.getMem q = s.getMem q := fun q => by
    rw [← hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, u2m]
  have u3r : ∀ r, r ≠ .x7 → u3.getReg r = u2.getReg r := fun r hr => by
    rw [← hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr e.symm)]
  have u37 : u3.getReg .x7 = W (rdv (rb k)) := by
    rw [← hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  have u36 : u3.getReg .x6 = W (rb k) := by rw [u3r .x6 (by decide), u2r .x6 (by decide), u16]
  have u35 : u3.getReg .x5 = rt0 k := by
    rw [u3r .x5 (by decide), u2r .x5 (by decide), u1r .x5 (by decide), h5]
  have u311 : u3.getReg .x11 = W (DT + 8 * rpos k) := by
    rw [u3r .x11 (by decide), u2r .x11 (by decide), u1r .x11 (by decide), h11]
  have u329 : u3.getReg .x29 = 34#64 := by
    rw [u3r .x29 (by decide), u2r .x29 (by decide), u1r .x29 (by decide), h29]
  have obl : rtBBlock.res.obligs u3 := by
    simp only [rtBBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u311, BitVec.add_zero,
      and_true]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have s4 := symRun_sound rtBBlock (CodeAt.sub hc 8 13 (by decide)) u3 u3pc obl
  generalize hu4 : rtBBlock.res.toState u3 = t at s4
  have tr : RegsPreserved [.x5, .x6, .x7, .x11, .x28] u3 t := by rw [← hu4]; exact SymState.regsPreserved rfl u3 _
  refine ⟨t, ((s1.trans s2).trans s3).trans s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hu4]
    simp only [Result.toState_pc, rtBBlock.res, E.eval, BinOp.eval, CmpOp.eval, u35, u329, bne_iff_ne]
    have hj := Nat.mod_lt k (show 36 > 0 by decide)
    have e := rt0_next (k % 36) hj
    have er : rt0 k = rt0 (k % 36) := by unfold rt0; rw [Nat.mod_mod]
    rw [er]
    by_cases h35 : k % 36 = 35
    · have hy : rt0 (k % 36) + 1#64 = 34#64 := by rw [e]; exact h35
      rw [if_pos h35, if_neg (not_not.mpr hy)]; rfl
    · have hne : ¬ (rt0 (k % 36) + 1#64 = 34#64) := by rw [e]; exact h35
      rw [if_neg h35, if_pos hne]; rfl
  · rw [tr .x10 (by decide), u3r .x10 (by decide), u210]
  · rw [← hu4]
    simp only [Result.toState_getReg, rtBBlock.res, RegFile.get, E.eval, BinOp.eval, u311]
    exact bv_ofNat_add _ 8
  · rw [tr .x13 (by decide), u3r .x13 (by decide), u2r .x13 (by decide), u1r .x13 (by decide), h13]
  · rw [tr .x29 (by decide), u329]
  · rw [tr .x12 (by decide), u3r .x12 (by decide), u2r .x12 (by decide), u1r .x12 (by decide)]
  · rw [tr .x2 (by decide), u3r .x2 (by decide), u2r .x2 (by decide), u1r .x2 (by decide)]
  · rw [← hu4]
    simp only [Result.toState_getReg, rtBBlock.res, RegFile.get, E.eval, BinOp.eval, u35]
  · have hr := Result.toState_getMem_of_read rtBBlock.res u3 (cfg := {}) (k := ⟨some (.reg .x11), 0#64⟩)
      (e := _) (os := []) rfl trivial
    simp only [Addr.eval, E.eval, u311, BitVec.add_zero] at hr
    rw [← hu4, hr, ← rt_ok k hk]
    simp only [E.eval, BinOp.eval, u35, u36, u37, rtVal]
  · intro q hq
    rw [← hu4, Result.toState_getMem_frame _ _ _ (by
      simp only [rtBBlock.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro p rfl
      simpa only [Addr.eval, E.eval, u311, BitVec.add_zero] using hq), u3m]

private theorem rt_tab {im : Image} (hc : CodeAt im RT rtCode) :
    ∀ n k (s : MachineState), k + n ≤ 144 → 0 < n → k % 36 + n = 36 →
      s.pc = RT + 12#64 → s.getReg .x10 = W (SB + k) → s.getReg .x11 = W (DT + 8 * rpos k) →
      s.getReg .x13 = W (SB + 144) → s.getReg .x5 = rt0 k → s.getReg .x29 = 34#64 → RtAt s k →
      ∃ t, Steps im s (18 * n) (18 * n) t ∧ t.pc = RT + 84#64 ∧
        t.getReg .x10 = W (SB + (k + n)) ∧ t.getReg .x11 = W (DT + 8 * rpos (k + n - 1) + 8) ∧
        t.getReg .x13 = W (SB + 144) ∧ t.getReg .x29 = 34#64 ∧ t.getReg .x12 = s.getReg .x12 ∧
        t.getReg .x2 = s.getReg .x2 ∧ RtAt t (k + n) ∧
        ∀ q : Word, (∀ m < 144, q ≠ W (DT + 8 * rpos m)) → t.getMem q = s.getMem q := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro k s hkn _ h36 hpc h10 h11 h13 h5 h29 hat
    have hk : k < 144 := by omega
    have hpk : rpos k < 148 := by unfold rpos; omega
    obtain ⟨u, su, upc, u10, u11, u13, u29, u12, u2, u5, uval, ufr⟩ :=
      rt_entry hc s k hk hpc h10 h11 h13 h5 h29 hat.win
    have hwin : BytesAt u SB 174 signDataCNat :=
      win_keep hat.win (fun q hq _ => ufr q (cell_ne hpk hq))
    have hdone : ∀ m < k + 1, u.getMem (W (DT + 8 * rpos m)) = rtw (rpos m) := by
      intro m hm
      by_cases e : m = k
      · rw [e]; exact uval
      · have hne : W (DT + 8 * rpos m) ≠ W (DT + 8 * rpos k) := by
          intro hq
          have hm' : rpos m < 148 := by unfold rpos; omega
          have := congrArg BitVec.toNat hq
          have hDT : DT = 0xfd6000 := rfl
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          exact e (rpos_inj (by omega))
        rw [ufr _ hne]; exact hat.done m (by omega)
    cases n with
    | zero =>
      have hk35 : k % 36 = 35 := by omega
      rw [if_pos hk35] at upc
      refine ⟨u, su, upc, u10, by simpa using u11, u13, u29, u12, u2, ⟨hwin, hdone⟩,
        fun q hq => ufr q (hq k hk)⟩
    | succ n =>
      have h35 : k % 36 ≠ 35 := by omega
      rw [if_neg h35] at upc
      have hrp : rpos (k + 1) = rpos k + 1 := by unfold rpos; omega
      have u11' : u.getReg .x11 = W (DT + 8 * rpos (k + 1)) := by
        rw [u11, hrp]; congr 1
      obtain ⟨t, st, tpc, t10, t11, t13, t29, t12, t2, tat, tfr⟩ :=
        ih (k + 1) u (by omega) (by omega) (by omega) upc u10 u11' u13 (u5.trans (rt0_succ k h35)) u29
          ⟨hwin, hdone⟩
      refine ⟨t, Steps.of_eq (su.trans st) (by ring) (by ring), tpc,
        by rw [t10]; congr 2; omega, by rw [t11, show k + 1 + (n + 1) - 1 = k + (n + 1 + 1) - 1 by omega], t13, t29, t12.trans u12, t2.trans u2,
        by rw [show k + (n + 1 + 1) = k + 1 + (n + 1) by omega]; exact tat, ?_⟩
      intro q hq; rw [tfr q hq, ufr q (hq k hk)]

private theorem rt_all {im : Image} (hc : CodeAt im RT rtCode) :
    ∀ n j (s : MachineState), j + n = 4 → 0 < n → s.pc = RT + 8#64 →
      s.getReg .x10 = W (SB + 36 * j) → s.getReg .x11 = W (DT + 8 * (37 * j)) → s.getReg .x13 = W (SB + 144) →
      s.getReg .x29 = 34#64 → s.getReg .x12 = W (DT + 1184) → RtAt s (36 * j) →
      ∃ t, Steps im s (651 * n) (651 * n) t ∧ t.pc = RT + 92#64 ∧ t.getReg .x2 = s.getReg .x2 ∧
        RtAt t 144 ∧ ∀ q : Word, (∀ m < 144, q ≠ W (DT + 8 * rpos m)) → t.getMem q = s.getMem q := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro j s hjn _ hpc h10 h11 h13 h29 h12 hat
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have hDT : DT = 0xfd6000 := rfl
    have s0 := symRun_sound rtOutBlock (CodeAt.sub hc 2 1 (by decide)) s hpc
      (by simp only [rtOutBlock.res, Result.obligs, Oblig.all])
    generalize hu : rtOutBlock.res.toState s = u at s0
    have ur : RegsPreserved [.x5] s u := by rw [← hu]; exact SymState.regsPreserved rfl s _
    have um : ∀ q, u.getMem q = s.getMem q := fun q => by
      rw [← hu]; exact SymState.memEq_of_nil (st := rtOutBlock.res.st) rfl s _ q
    have upc : u.pc = RT + 12#64 := by rw [← hu]; rfl
    have u5 : u.getReg .x5 = rt0 (36 * j) := by rw [rt0_start, ← hu]; rfl
    have hrp : rpos (36 * j) = 37 * j := by unfold rpos; omega
    obtain ⟨v, sv, vpc, v10, v11, v13, v29, v12, v2, vat, vfr⟩ :=
      rt_tab hc 36 (36 * j) u (by omega) (by decide) (by omega) upc ((ur .x10 (by decide)).trans h10)
        (by rw [ur .x11 (by decide), h11, hrp]) ((ur .x13 (by decide)).trans h13) u5
        ((ur .x29 (by decide)).trans h29) ⟨hat.win.congr um, fun m hm => (um _).trans (hat.done m hm)⟩
    have hpe : rpos (36 * j + 36 - 1) = 37 * j + 35 := by unfold rpos; omega
    rw [hpe] at v11
    have obl : rtCBlock.res.obligs v := by simp only [rtCBlock.res, Result.obligs, Oblig.all]
    have s2 := symRun_sound rtCBlock (CodeAt.sub hc 21 2 (by decide)) v vpc obl
    generalize hw : rtCBlock.res.toState v = w at s2
    have wr : RegsPreserved [.x11] v w := by rw [← hw]; exact SymState.regsPreserved rfl v _
    have wm : ∀ q, w.getMem q = v.getMem q := fun q => by
      rw [← hw]; exact SymState.memEq_of_nil (st := rtCBlock.res.st) rfl v _ q
    have w11 : w.getReg .x11 = W (DT + 8 * (37 * (j + 1))) := by
      rw [← hw]
      simp only [Result.toState_getReg, rtCBlock.res, RegFile.get, E.eval, BinOp.eval, v11]
      rw [bv_ofNat_add] <;> congr 1 <;> omega
    have wpc : w.pc = (if j + 1 = 4 then RT + 92#64 else RT + 8#64) := by
      rw [← hw]
      simp only [Result.toState_pc, rtCBlock.res, E.eval, BinOp.eval, CmpOp.eval, v11,
        v12.trans ((ur .x12 (by decide)).trans h12), bne_iff_ne]
      have e1 : W (DT + 8 * (37 * j + 35) + 8) + 8#64 = W (DT + 8 * (37 * (j + 1))) := by
        rw [bv_ofNat_add] <;> congr 1 <;> omega
      rw [e1]
      by_cases h4 : j + 1 = 4
      · have : W (DT + 8 * (37 * (j + 1))) = W (DT + 1184) := by rw [h4]
        rw [if_pos h4, this]; simp; rfl
      · have : W (DT + 8 * (37 * (j + 1))) ≠ W (DT + 1184) := by
          intro e; have := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
        rw [if_neg h4]; simp [this]; rfl
    have wat : RtAt w (36 * (j + 1)) := ⟨vat.win.congr wm,
      fun m hm => (wm _).trans (vat.done m (by omega))⟩
    have wfr : ∀ q : Word, (∀ m < 144, q ≠ W (DT + 8 * rpos m)) → w.getMem q = s.getMem q := fun q hq =>
      (wm q).trans ((vfr q hq).trans (um q))
    by_cases h4 : j + 1 = 4
    · rw [if_pos h4] at wpc
      have hn : n = 0 := by omega
      subst hn
      refine ⟨w, Steps.of_eq ((s0.trans sv).trans s2) (by simp only [rtOutBlock.res, rtCBlock.res]) (by simp only [rtOutBlock.res, rtCBlock.res]), wpc, ?_, by rw [h4] at wat; exact wat, wfr⟩
      rw [wr .x2 (by decide), v2, ur .x2 (by decide)]
    · rw [if_neg h4] at wpc
      obtain ⟨t, st, tpc, t2, tat, tfr⟩ := ih (j + 1) w (by omega) (by omega) wpc
        (by rw [wr .x10 (by decide), v10] <;> congr 1 <;> omega) w11
        ((wr .x13 (by decide)).trans v13) ((wr .x29 (by decide)).trans v29)
        (by rw [wr .x12 (by decide), v12, ur .x12 (by decide), h12]) wat
      refine ⟨t, Steps.of_eq (((s0.trans sv).trans s2).trans st) (by simp only [rtOutBlock.res, rtCBlock.res]; ring) (by simp only [rtOutBlock.res, rtCBlock.res]; ring),
        tpc, by rw [t2, wr .x2 (by decide), v2, ur .x2 (by decide)], tat, fun q hq => (tfr q hq).trans (wfr q hq)⟩

theorem rt_run {im : Image} (hc : CodeAt im RT rtCode) (s : MachineState) (hpc : s.pc = RT)
    (h10 : s.getReg .x10 = W SB) (h11 : s.getReg .x11 = W DT)
    (h12 : s.getReg .x12 = W (DT + 1184)) (h2 : s.getReg .x2 = 0x5358#64)
    (hwin : BytesAt s SB 174 signDataCNat)
    (hz : ∀ j < 4, s.getMem (W (DT + 8 * (37 * j + 36))) = 0#64) :
    ∃ t, Steps im s 2607 2607 t ∧ t.pc = 0x5358#64 ∧
      (∀ i < 148, t.getMem (W (0xfd6000 + 8 * i)) = rtw i) ∧
      MemEqOutside [(0xfd6000, 0xfd64a0)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hDT : DT = 0xfd6000 := rfl
  have hSB : SB = 0xff3c90 := rfl
  have s0 := symRun_sound rtSetBlock (CodeAt.sub hc 0 2 (by decide)) s (hpc.trans (by decide))
    (by simp only [rtSetBlock.res, Result.obligs, Oblig.all])
  generalize hu : rtSetBlock.res.toState s = u at s0
  have ur : RegsPreserved [.x13, .x29] s u := by rw [← hu]; exact SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := fun q => by
    rw [← hu]; exact SymState.memEq_of_nil (st := rtSetBlock.res.st) rfl s _ q
  have u13 : u.getReg .x13 = W (SB + 144) := by
    rw [← hu]; simp only [Result.toState_getReg, rtSetBlock.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact bv_ofNat_add _ 144
  have u29 : u.getReg .x29 = 34#64 := by rw [← hu]; rfl
  obtain ⟨v, sv, vpc, v2, vat, vfr⟩ := rt_all hc 4 0 u (by decide) (by decide) (by rw [← hu]; rfl)
    (by rw [ur .x10 (by decide), h10]) (by rw [ur .x11 (by decide), h11])
    u13 u29 (by rw [ur .x12 (by decide), h12]) ⟨hwin.congr um, fun m hm => absurd hm (by omega)⟩
  have hf : fetch im v = some (.base (.JALR .x0 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 23 0x00010067#32 rfl v (vpc.trans (by decide))]; rfl
  have v2' : v.getReg .x2 = 0x5358#64 := by rw [v2, ur .x2 (by decide), h2]
  have sr := Lz.Steps.of_jr hf
  refine ⟨_, (s0.trans sv).trans sr, by
    change v.getReg .x2 &&& ~~~1#64 = _; rw [v2']; rfl, ?_, ?_⟩
  · intro i hi
    rw [MachineState.getMem_setPC]
    by_cases hs : i % 37 = 36
    · have hj : i / 37 < 4 := by omega
      have hi_eq : i = 37 * (i / 37) + 36 := by omega
      rw [vfr (W (DT + 8 * i)) (by
        intro m hm e
        have h1 := congrArg BitVec.toNat e
        have hpm : rpos m < 148 := by unfold rpos; omega
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
        unfold rpos at h1; omega), um, hi_eq, hz (i / 37) hj, rt_sent_zero (i / 37) hj]
    · let m := 36 * (i / 37) + i % 37
      have hm' : m < 144 := by omega
      have hpm : rpos m = i := by unfold rpos m; omega
      rw [← hpm]; exact vat.done m hm'
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    rw [MachineState.getMem_setPC, vfr q (by
      intro m hm e
      have hpm : rpos m < 148 := by unfold rpos; omega
      rw [e, bv_ofNat_toNat_of_lt (by omega)] at hq; omega), um]

end RtGen



def signBootEntry : BitVec 32 := 0x3680406f#32
def signLzGlue1Code : List (BitVec 32) := [
  0x01000537#32, 0x98050513#32, 0x00ff35b7#32, 0x97058593#32, 0x00ff4637#32, 0xd3e60613#32, 0x00c0016f#32, 0x3c00206f#32]
def signLzGlue2Code : List (BitVec 32) := [
  0x01000537#32, 0xc2050513#32, 0x010005b7#32, 0xbf058593#32, 0x01000637#32, 0xff860613#32, 0x04c0016f#32]
def signRtGlueCode : List (BitVec 32) := [
  0x00ff4537#32, 0xc9050513#32, 0x00fd65b7#32, 0x4a058613#32, 0x5ec0216f#32, 0xa84fc06f#32]
def signFoldGlue1Code : List (BitVec 32) := [
  0x01000137#32, 0xc4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32,
  0xf71ff0ef#32, 0x6b50506f#32]
def signFoldGlue2Code : List (BitVec 32) := [
  0x03500613#32, 0x00600693#32, 0x8b0fa0ef#32, 0xc85fd06f#32]
def signMainCode : List (BitVec 32) := [
  0x01000537#32, 0xbf050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x0c0020ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0x0b0020ef#32, 0x01000537#32, 0xc6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x580020ef#32,
  0x25c020ef#32]
def signExitCode : List (BitVec 32) := [
  0x00fea137#32, 0xcc010113#32, 0xaa0fc06f#32]
def s2SlotCode : List (BitVec 32) :=
  signMainCode ++ RankBoot.vsgHead ++ [0x5c40206f#32] ++ signLzGlue2Code ++
  signRtGlueCode ++ signExitCode ++ signLzGlue1Code ++ [0x00000013#32]
theorem s2SlotCode_len : s2SlotCode.length = 146 := by
  simp only [s2SlotCode, List.length_append, RankBoot.vsgHead_len]; rfl
def signBootExtCode : List (BitVec 32) :=
  poolRleCode ++ rfCode ++ rbCode ++ [0xa45fd06f#32] ++ RankBoot.vsgTail ++ [0xa21fd06f#32] ++ rtCode
theorem signBootExtCode_len : signBootExtCode.length = 168 := by
  simp only [signBootExtCode, List.length_append, rfCode_len, rbCode_len, RankBoot.vsgTail_len, rtCode_len]; rfl
def signDiskNat : Nat := 0xd0429218440114232d000128a3ac1018003005d0e892aa0c1c2803092205a80c204004cb5293012ea4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e9379511fa75d275d2c347d3fb173647f7f0784845cdc02d45d7d0790015b223c4d101c4c1f01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c01f03ad84e4569805012284a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b1f03b203cfbaad8408aeac090c2100766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a1f6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05c1e0c2210226ae85e3f0314220233229962fd14e5069967cb03f5a4ad13cc376100042bdf17d13893c3dc9420c6318c6301046318083188430c202282210c64020c2418c411080101082108c42088640214842908428c42010422181f42118c210088840884219906020c642a4e5314850294842148421085031464211f4e92906201955451463199580045150051515500004155564410140501a555551f4140501a41b956a5641941a41b55795ea95a51b403c81a8728186b21102024104804036321494410080080091049489251249001100120028924a689149224a241448052101f0a68926244b49a22522494c904c4400b4406895513062145656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d0921f649244909249224a070b2112000522220013219249a492249b6906052324924db6d249249b370a4924936e3692124904920028900a364929d6892e221ec16e920120080604021022082106010302090507060501020209030607070203001100110c09020304090006081f08000002042517ffff3fd77f05ca529a18710860275117720760364126421663065045413542254315640550544144421f34432444146504606341534243433344235513760370725162425243424432451f226612a081717152615351544155316621a180827073606450654066308008601f17610760266116620660356125621563056044613462246314640460536143621f33632364136503606261526242633264227512860260716161625163416431651f219611808051705260435044405530762026381448e63803470f661a12210300122247492559e74902580f770005000400020f1222bbf3fba89cca254052ae35c56ae50dc001947ed001bff4921807088003bfa8947c6f01ca4492fff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1f1b49602e033e1c220038d830a028802c40042d38283c243020041b00123410380808001d2433400c7a740325230e1c16a4032425402e0108212c6442423004092128640114212441402c7a0225242e3c36a4585452460711224e0008214c0011215000092148444244404c5a54544a4442424e5c56581002989b0cb09610489612e0920280ff0280db12000280cd3f000280cd7500405c0240ff0240ff0240ff404c05000200cd150001c0cc0193010240cc00de01c05520000200ff0200eb0156bf20405d0600405c0000c0550410960314014055b00078255e004054014001a7251d00405404005025255701015405e4910631933d1f01b52538000360b4403764000320ac97c0014f23383101192e050008259c00405d320040550248964e0040558c00082519000260c540262700805508e0ca0c22a00002a0c9022c92da000500c924004921220002a0c8012c9205dd019f2ee14c1c5c0110358f3502a099662467260d0002a09c3200082498ec00020640bc21000640ff0640ed7c0003a0cdfa000220c9042102480103a0cdef000640cd3a0003a0cc28140103a0c9500013e2da040640a422000640959b000825662003a0b4403601c0970360a40e4e011324c01101192e03003525e000405d1000405504a096f000405551000140c8013f93402678008055470002a0cd750002a0cdd90002a0c936008921420002a0cdde0002a0cc0ccd0102a0cc257f0102a0c95a000f75340408250e00282a900012020924b0ef600202019d480037330d00a126182f08003528013fc33f00020d9740544900b4283e4f4c22790034293d4e20000421ec0008251000013f5040008921460008250800405403e80173293d4d4d220d09016726014f0000352226df01082501000143282004001829480014c9540408250a0001290080000203012300ad332003
def vfDiskNat : Nat := 0xad184400300000002da3a3a3a3a3a3a3a3a3a3a3ac1018003000000009aa0c1c284000000005a80c20404000000001a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e937951a75d275d2c347d3fb173647f7f0784845cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e456988484848484a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeac037f0700766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05c13cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000007018710860275117720760364126421663065045413542254315640550544144423443244414650460634153424343334423551376037072516242524342443245226612a081717152615351544155316621a1808270736064506540663080086017610760266116620660356125621563056044613462246314640460536143623363236413650360626152624263326422751286026071616162516341643165219611808051705260435044405530762026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def signDisk : List Byte := Lz.natBytes 1664 signDiskNat
abbrev signDiskBase : Nat := 0xfff980
theorem signDisk_len : signDisk.length = 1664 := Lz.natBytes_length _ _
theorem signDiskNat_lt : signDiskNat < 2 ^ (8 * 1664) := by decide +kernel
def signPreNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
def signPreSparseNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f000000000000013800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000490000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000007c000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000fa00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000248000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003ef00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d3a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000028140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000051000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000470000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004700000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000075000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000d900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000242000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003de00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000ccd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000257f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004900000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000ec00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000246000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003e800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d09000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000026df0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320
def signMid1Nat : Nat := signS1TargetNat + (signDiskNat <<< (8 * 53264))
def signMid2Nat : Nat := (signMid1Nat % 2 ^ (8 * 3136)) + (fFullNat <<< (8 * 3136)) + ((signMid1Nat >>> (8 * 4864)) <<< (8 * 4864))
def signMid3Nat : Nat := (signMid2Nat >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat
def signEndNat : Nat := signMid3Nat % 2 ^ (8 * 53888) + (vfDiskNat <<< (8 * 53888)) + ((signMid3Nat >>> (8 * 54920)) <<< (8 * 54920))
theorem signLz1_run :
    Lz.lzRunE 54928 5070 5070 (signDiskNat <<< (8 * 53264)) 53264 0 = some signMid1Nat := by
  decide +kernel
theorem signEnd_dataC :
    ∀ k < 174, Lz.byteOf (signEndNat >>> (8 * 4896)) k = Lz.byteOf signDataCNat k := by
  decide +kernel
theorem signMid1_fSparse : (signMid1Nat >>> (8 * 3136)) % 2 ^ (8 * 1728) = fSparseNat := by
  decide +kernel
theorem signMid2_bSparse : signMid2Nat % 2 ^ (8 * 3136) = booksSparseNat := by
  decide +kernel
theorem signLz2_run :
    Lz.lzRunE 54928 54920 54920 signMid3Nat 53936 53888 = some signEndNat := by
  decide +kernel
theorem signEnd_vfdisk : (signEndNat >>> (8 * 53888)) % 2 ^ (8 * 1032) = vfDiskNat := by decide +kernel
theorem vfDisk_match : Lz.bytesMatch vfDiskPacked vfDiskNat 0 = true := by decide +kernel
theorem signEnd_zero_4a38 :
    Lz.bytesMatch (List.replicate 8 (0#8)) (signEndNat >>> (8 * 8392)) 0 = true := by
  decide +kernel
theorem signEnd_pre_eq : signEndNat % 2 ^ (8 * 4896) = signPreNat := by decide +kernel
private theorem bytesMatch_mod_eq {bs : List Byte} {M k : Nat} :
    ∀ off, off + bs.length ≤ k → Lz.bytesMatch bs (M % 2 ^ (8 * k)) off = Lz.bytesMatch bs M off := by
  induction bs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro off h
    simp only [Lz.bytesMatch, List.length_cons] at h ⊢
    rw [byteOf_mod_lt (by omega), ih (off + 1) (by omega)]
private theorem signLz_ret {im : Image} (hc : CodeAt im 0x53f4#64 LzSg.retCode) (s : MachineState)
    (hp : s.pc = 0x538c#64 + W (4 * 26)) {a : Word} (h2 : s.getReg .x2 = a)
    (ha : a &&& ~~~1#64 = a) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = a ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.JALR .x0 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 0 0x00010067#32 rfl s (hp.trans (by decide))]; rfl
  refine ⟨_, Lz.Steps.of_jr hf, ?_, fun _ => MachineState.getMem_setPC⟩
  change s.getReg .x2 &&& ~~~1#64 = a
  rw [h2, ha]
private abbrev sgEntryCode : List (BitVec 32) := [signBootEntry]
private abbrev slz1Code    : List (BitVec 32) := signLzGlue1Code.take 6
private abbrev slz2Code    : List (BitVec 32) := signLzGlue2Code.take 6
private abbrev srt0Code    : List (BitVec 32) := signRtGlueCode.take 4
private abbrev sfg0Code    : List (BitVec 32) := signFoldGlue1Code.take 8
private abbrev sfg1Code    : List (BitVec 32) := signFoldGlue2Code.take 2
private abbrev sm0Code     : List (BitVec 32) := signMainCode.take 5
private abbrev sm1Code     : List (BitVec 32) := (signMainCode.drop 6).take 3
private abbrev sm2Code     : List (BitVec 32) := (signMainCode.drop 10).take 5
shrincs_block sgEntryBlk := symRun {} sgEntryCode 0x1000#64 1
shrincs_block slz1Blk    := symRun {} slz1Code    0x5368#64 6
shrincs_block slz2Blk    := symRun {} slz2Code    0x5328#64 6
shrincs_block srt0Blk    := symRun {} srt0Code    0x5344#64 4
shrincs_block sfg0Blk    := symRun {} sfg0Code    0x15dc#64 8
shrincs_block sfg1Blk    := symRun {} sfg1Code    0x74b4#64 2
shrincs_block sm0Blk     := symRun {} sm0Code     0x5144#64 5
shrincs_block sm1Blk     := symRun {} sm1Code     0x515c#64 3
shrincs_block sm2Blk     := symRun {} sm2Code     0x516c#64 5
shrincs_block sgExitBlk  := symRun {} signExitCode 0x535c#64 3
theorem signBoot_core {im : Image}
    (hcE : CodeAt im 0x1000#64 sgEntryCode)
    (hcFold : CodeAt im 0x156c#64 FoldGen.tabCode)
    (hcS3 : CodeAt im 0x15dc#64 signFoldGlue1Code)
    (hcS2 : CodeAt im 0x5144#64 s2SlotCode)
    (hcLz : CodeAt im 0x538c#64 (Lz.lzLoopCode ++ LzSg.retCode))
    (hcS1 : CodeAt im 0x7218#64 (bootDpSub ++ signFoldGlue2Code))
    (hcX : CodeAt im 0x7700#64 signBootExtCode)
    {pre : List Byte} (hpre_len : pre.length = 4896)
    (hpre_match : Lz.bytesMatch pre signPreNat 0 = true)
    {s : MachineState} (hpc : s.pc = 0x1000#64)
    (hdisk : DataAt signDisk signDiskBase s)
    (hzero : ∀ a : Word, 0xfd6000 ≤ a.toNat → a.toNat < signDiskBase → s.getMem a = 0#64) :
    ∃ t m y, m ≤ 176000 ∧ y ≤ 182000 ∧ Steps im s m y t ∧
      t.pc = 0x1604#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t ∧
      (∀ i < 148, t.getMem (W (0xfd6000 + 8 * i)) = rtw i) ∧
      MemEqOutside [(0xfd6000, 0x1000000)] s t := by
  have hm := mem24
  have hcLoop : CodeAt im 0x538c#64 Lz.lzLoopCode := code_slice hcLz 0 26 (by decide) (by decide) (by decide)
  have hcRet : CodeAt im 0x53f4#64 LzSg.retCode := code_slice hcLz 26 1 (by decide) (by decide) (by decide)
  have hcPR : CodeAt im 0x7700#64 poolRleCode := code_slice hcX 0 17 (by decide) (by decide) (by decide)
  have hcRF : CodeAt im 0x7744#64 rfCode := code_slice hcX 17 30 (by decide) (by decide) (by decide)
  have hcRB : CodeAt im 0x77bc#64 rbCode := code_slice hcX 47 74 (by decide) (by decide) (by decide)
  have hcRbJ : CodeAt im 0x78e4#64 [0xa45fd06f#32] := code_slice hcX 121 1 (by decide) (by decide) (by decide)
  have hcRKT : CodeAt im 0x78e8#64 RankBoot.vsgTail := code_slice hcX 122 21 (by decide) (by decide) (by decide)
  have hcRKJ : CodeAt im 0x793c#64 [0xa21fd06f#32] := code_slice hcX 143 1 (by decide) (by decide) (by decide)
  have hcRTCode : CodeAt im 0x7940#64 rtCode := code_slice hcX 144 24 (by decide) (by decide) (by decide)
  have hcSM : CodeAt im 0x5144#64 signMainCode := code_slice hcS2 0 17 (by decide) (by decide) (by decide)
  have hcRKH : CodeAt im 0x5188#64 RankBoot.vsgHead := code_slice hcS2 17 103 (by decide) (by decide) (by decide)
  have hcRKB : CodeAt im 0x5324#64 [0x5c40206f#32] := code_slice hcS2 120 1 (by decide) (by decide) (by decide)
  have hcLZ2 : CodeAt im 0x5328#64 signLzGlue2Code := code_slice hcS2 121 7 (by decide) (by decide) (by decide)
  have hcRTG : CodeAt im 0x5344#64 signRtGlueCode := code_slice hcS2 128 6 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x535c#64 signExitCode := code_slice hcS2 134 3 (by decide) (by decide) (by decide)
  have hcLZ1 : CodeAt im 0x5368#64 signLzGlue1Code := code_slice hcS2 137 8 (by decide) (by decide) (by decide)
  have hcSub : CodeAt im 0x7218#64 bootDpSub := code_slice hcS1 0 167 (by decide) (by decide) (by decide)
  have hcFG2 : CodeAt im 0x74b4#64 signFoldGlue2Code := code_slice hcS1 167 4 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x7218#64 copyWordsCode := code_slice hcSub 0 8 (by decide) (by decide) (by decide)
  let u0 := sgEntryBlk.res.toState s
  have hrE : Steps im s 1 1 u0 := symRun_sound sgEntryBlk hcE s hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  let u1 := slz1Blk.res.toState u0
  have hrL1p : Steps im u0 6 6 u1 := symRun_sound slz1Blk (code_slice hcLZ1 0 6 (by decide) (by decide) (by decide)) u0 rfl trivial
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hfL1 : fetch im u1 = some (.base (.JAL .x2 12#21)) := by
    rw [CodeAt.fetch_at hcLZ1 6 0x00c0016f#32 rfl u1 rfl]; rfl
  have hjL1 := step_jal hfL1
  let v1 := (u1.setReg .x2 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 12#21)
  have hb0 : Lz.BytesAt v1 0xff2970 54928 (signDiskNat <<< (8 * 53264)) :=
    Lz.BytesAt.init (B := 0xff2970) (n := 54928) (k := 53264) (c := 1664) (N := signDiskNat)
      (by decide) (by decide) (by decide) signDiskNat_lt
      (fun i hi => (jal_getMem).trans ((hu1_m _).trans (hdisk i hi)))
      (fun a lo hi hor => (jal_getMem).trans ((hu1_m a).trans (hzero a (by omega) (by rcases hor with h | h <;> [exact h; omega]))))
  obtain ⟨t1, j1, hj1, hrL1, ht1_pc, ht1_2, _, ht1_b, ht1_m⟩ :=
    Lz.loop_runE hcLoop (B := 0xff2970) (n := 54928) (e := 5070) (by decide) (by decide) (by decide)
      5070 _ 53264 0 _ v1 (by decide) (by decide) signLz1_run
      (jal_pc_eq 0x5380#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hb0
  obtain ⟨r1, hrR1, hr1_pc, hr1_m⟩ := signLz_ret hcRet t1 ht1_pc (a := 0x5384#64)
    (ht1_2.trans (by rw [jal_getReg_eq (by decide), show u1.pc = 0x5380#64 from rfl]; decide)) (by decide)
  have hfL1J : fetch im r1 = some (.base (.JAL .x0 9152#21)) := by
    rw [CodeAt.fetch_at hcLZ1 7 0x3c00206f#32 rfl r1 hr1_pc]; rfl
  have hjL1J := step_jal hfL1J
  let r1' := (r1.setReg .x0 (r1.pc + 4#64)).setPC (r1.pc + signExtend21 9152#21)
  have hr1'_pc : r1'.pc = 0x7744#64 := jal_pc_eq 0x5384#64 hr1_pc (by decide)
  obtain ⟨tRf, kRf, cRf, hrRf, hkRf, hcRf, htRf_pc, htRf_b, htRf_m⟩ :=
    rf_run hcRF r1' hr1'_pc (ht1_b.congr (fun q => (jal_getMem).trans (hr1_m q))) signMid1_fSparse
  have htRf_b' : Lz.BytesAt tRf 0xff2970 54928 signMid2Nat := htRf_b
  obtain ⟨tRb, kRb, cRb, hrRb, hkRb, hcRb, htRb_pc, htRb_b, htRb_m⟩ :=
    rb_run hcRB tRf htRf_pc htRf_b' signMid2_bSparse
  have htRb_b' : Lz.BytesAt tRb 0xff2970 54928 signMid3Nat := htRb_b
  have hfRbJ : fetch im tRb = some (.base (.JAL .x0 2087492#21)) := by
    rw [CodeAt.fetch_at hcRbJ 0 0xa45fd06f#32 rfl tRb htRb_pc]; rfl
  have hjRbJ := step_jal hfRbJ
  let tRb' := (tRb.setReg .x0 (tRb.pc + 4#64)).setPC (tRb.pc + signExtend21 2087492#21)
  have htRb'_pc : tRb'.pc = 0x5328#64 := jal_pc_eq 0x78e4#64 htRb_pc (by decide)
  let u2 := slz2Blk.res.toState tRb'
  have hrL2p : Steps im tRb' 6 6 u2 := symRun_sound slz2Blk (code_slice hcLZ2 0 6 (by decide) (by decide) (by decide)) tRb' htRb'_pc trivial
  have hu2_m : ∀ q, u2.getMem q = tRb.getMem q := fun q => (SymState.memEq_of_nil rfl tRb' _ q).trans jal_getMem
  have hfL2 : fetch im u2 = some (.base (.JAL .x2 76#21)) := by
    rw [CodeAt.fetch_at hcLZ2 6 0x04c0016f#32 rfl u2 rfl]; rfl
  have hjL2 := step_jal hfL2
  let v2 := (u2.setReg .x2 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 76#21)
  obtain ⟨t2, j2, hj2, hrL2, ht2_pc, ht2_2, _, ht2_b, ht2_m⟩ :=
    Lz.loop_runE hcLoop (B := 0xff2970) (n := 54928) (e := 54920) (by decide) (by decide) (by decide)
      54920 _ 53936 53888 _ v2 (by decide) (by decide) signLz2_run
      (jal_pc_eq 0x5340#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (htRb_b'.congr (fun q => (jal_getMem).trans (hu2_m q)))
  obtain ⟨r2, hrR2, hr2_pc, hr2_m⟩ := signLz_ret hcRet t2 ht2_pc (a := 0x5344#64)
    (ht2_2.trans (by rw [jal_getReg_eq (by decide), show u2.pc = 0x5340#64 from rfl]; decide)) (by decide)
  have hr2_raw_m_s : MemEqOutside [(0xff2970, 0x1000000)] s r2 := fun q hq => by
    have hq' : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_singleton.mpr rfl)
    exact (hr2_m q).trans ((ht2_m q hq).trans ((jal_getMem).trans ((hu2_m q).trans
      ((htRb_m q (by simp; omega)).trans ((htRf_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hr1_m q).trans ((ht1_m q hq).trans ((jal_getMem).trans (hu1_m q))))))))))
  let uRt := srt0Blk.res.toState r2
  have hrRTp : Steps im r2 4 4 uRt := symRun_sound srt0Blk (code_slice hcRTG 0 4 (by decide) (by decide) (by decide)) r2 hr2_pc trivial
  have huRt_m : ∀ q, uRt.getMem q = r2.getMem q := SymState.memEq_of_nil rfl r2 _
  have hfRT : fetch im uRt = some (.base (.JAL .x2 9708#21)) := by
    rw [CodeAt.fetch_at hcRTG 4 0x5ec0216f#32 rfl uRt rfl]; rfl
  have hjRT := step_jal hfRT
  let vRt := (uRt.setReg .x2 (uRt.pc + 4#64)).setPC (uRt.pc + signExtend21 9708#21)
  have hvRt_m : ∀ q, vRt.getMem q = r2.getMem q := fun q => (jal_getMem).trans (huRt_m q)
  have hvRt_win : Lz.BytesAt vRt 0xff3c90 174 signDataCNat := by
    intro i hi
    have h := ((ht2_b.congr hr2_m).suffix 4896 (by decide)) i (by omega)
    rw [show 0xff2970 + 4896 = 0xff3c90 by decide, signEnd_dataC i hi] at h
    rw [Lz.getByte_congr hvRt_m]; exact h
  have hvRt_hz : ∀ j < 4, vRt.getMem (W (0xfd6000 + 8 * (37 * j + 36))) = 0#64 := fun j hj => by
    have ha : (W (0xfd6000 + 8 * (37 * j + 36))).toNat = 0xfd6000 + 8 * (37 * j + 36) := bv_ofNat_toNat_of_lt (by omega)
    rw [hvRt_m, hr2_raw_m_s _ (by simp [ha]; omega)]
    exact hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold signDiskBase; omega)
  obtain ⟨rRt, hrRT, hrRt_pc, hrRt_rt, hrRt_m⟩ :=
    rt_run hcRTCode vRt (jal_pc_eq 0x5354#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_eq (by decide), show uRt.pc = 0x5354#64 from rfl]; decide)
      hvRt_win hvRt_hz
  have hfL2J : fetch im rRt = some (.base (.JAL .x0 2081412#21)) := by
    rw [CodeAt.fetch_at hcRTG 5 0xa84fc06f#32 rfl rRt hrRt_pc]; rfl
  have hjL2J := step_jal hfL2J
  let r2' := (rRt.setReg .x0 (rRt.pc + 4#64)).setPC (rRt.pc + signExtend21 2081412#21)
  have hr2'_pc : r2'.pc = 0x15dc#64 := jal_pc_eq 0x5358#64 hrRt_pc (by decide)
  have hr2'_rt : ∀ i < 148, r2'.getMem (W (0xfd6000 + 8 * i)) = rtw i := fun i hi =>
    (jal_getMem).trans (hrRt_rt i hi)
  have hr2_m_s : MemEqOutside [(0xfd6000, 0xfd64a0), (0xff2970, 0x1000000)] s r2' := fun q hq => by
    have hq1 : q.toNat < 0xfd6000 ∨ 0xfd64a0 ≤ q.toNat := hq (0xfd6000, 0xfd64a0) (by simp)
    have hq2 : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat := hq (0xff2970, 0x1000000) (by simp)
    exact (jal_getMem).trans ((hrRt_m q (by simp; omega)).trans ((hvRt_m q).trans (hr2_raw_m_s q (by simp; omega))))
  have hr2_b : Lz.BytesAt r2' 0xff2970 54928 signEndNat := by
    intro i hi
    have hq : r2'.getMem (W (0xff2970 + 8 * (i / 8))) = t2.getMem (W (0xff2970 + 8 * (i / 8))) := by
      have ha : (W (0xff2970 + 8 * (i / 8))).toNat = 0xff2970 + 8 * (i / 8) := bv_ofNat_toNat_of_lt (by omega)
      exact (jal_getMem).trans ((hrRt_m _ (by simp [ha]; omega)).trans ((hvRt_m _).trans (hr2_m _)))
    rw [Lz.getByte_of_word _ (by decide) i (by omega), hq, ← Lz.getByte_of_word _ (by decide) i (by omega)]
    exact ht2_b i hi
  have hr2_pre : DataAt pre 0xff2970 r2' := by
    have hm_end : Lz.bytesMatch pre signEndNat 0 = true := by
      rw [← bytesMatch_mod_eq (k := 4896) 0 (by omega), signEnd_pre_eq]
      exact hpre_match
    exact hr2_b.dataAt_le (by decide) (by decide) (by decide) (by decide) hpre_len hm_end
  have hr2_vfdisk : DataAt vfDiskPacked 0xfffbf0 r2' := by
    have hsuf := hr2_b.suffix 53888 (by decide)
    have hm_vf : Lz.bytesMatch vfDiskPacked (signEndNat >>> (8 * 53888)) 0 = true := by
      rw [← bytesMatch_mod_eq (k := 1032) 0 (by rw [vfDiskPacked_len]), signEnd_vfdisk]
      exact vfDisk_match
    exact hsuf.dataAt_le (by decide) (by decide) (by decide) (by decide) vfDiskPacked_len hm_vf
  have hr2_z4a38 : r2'.getMem (W 0xff4a38) = 0#64 := by
    have hsuf := hr2_b.suffix 8392 (by decide)
    have hd : DataAt (List.replicate 8 (0#8)) 0xff4a38 r2' :=
      hsuf.dataAt_le (by decide) (by decide) (by decide) (by decide) List.length_replicate signEnd_zero_4a38
    simpa [bytesToWordLE] using hd 0 (by decide)
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDisk_slices hr2_vfdisk
  let f0 := sfg0Blk.res.toState r2'
  have hrFG0 : Steps im r2' 8 8 f0 := symRun_sound sfg0Blk (code_slice hcS3 0 8 (by decide) (by decide) (by decide)) r2' hr2'_pc trivial
  have hf0_m : ∀ q, f0.getMem q = r2'.getMem q := SymState.memEq_of_nil rfl r2' _
  have hfF1 : fetch im f0 = some (.base (.JAL .x1 2097008#21)) := by
    rw [CodeAt.fetch_at hcS3 8 0xf71ff0ef#32 rfl f0 rfl]; rfl
  have hjF1 := step_jal hfF1
  let vF1 := (f0.setReg .x1 (f0.pc + 4#64)).setPC (f0.pc + signExtend21 2097008#21)
  have hdesc1 : ∀ i < 9, (vF1.getHalfword (W (0xfffc40 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have h1 : vF1.getHalfword (W (0xfffc40 + 2 * i)) = r2'.getHalfword (W (0xfffc40 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hf0_m]
    rw [h1, half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) i (by rw [descAndRleBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFold (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffc40) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF1 (jal_pc_eq 0x15fc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x1600#64 := jal_ret_eq hsF1_pc (by decide) 0x15fc#64 rfl (by decide)
  have hfF1J : fetch im sF1 = some (.base (.JAL .x0 24244#21)) := by
    rw [CodeAt.fetch_at hcS3 9 0x6b50506f#32 rfl sF1 hsF1_pc']; rfl
  have hjF1J := step_jal hfF1J
  let sF1' := (sF1.setReg .x0 (sF1.pc + 4#64)).setPC (sF1.pc + signExtend21 24244#21)
  have hsF1'_pc : sF1'.pc = 0x74b4#64 := jal_pc_eq 0x1600#64 hsF1_pc' (by decide)
  have hsF1_m : MemEqOutside [(0xff3c90, 0xff42a0)] r2' sF1' := by
    have h := wrote_mem_outside hsF1_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (jal_getMem).trans ((h q hq).trans ((jal_getMem).trans (hf0_m q)))
  have hsF1_odd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1' := by
    rw [← FoldGen.tabWords_odd1]
    exact fun i hi => (jal_getMem).trans (dataAt_of_cells hsF1_w.cells (by decide) (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide) i hi)
  let f1 := sfg1Blk.res.toState sF1'
  have hrFG1 : Steps im sF1' 2 2 f1 := symRun_sound sfg1Blk (code_slice hcFG2 0 2 (by decide) (by decide) (by decide)) sF1' hsF1'_pc trivial
  have hf1_m : ∀ q, f1.getMem q = sF1'.getMem q := SymState.memEq_of_nil rfl sF1' _
  have hfF2 : fetch im f1 = some (.base (.JAL .x1 2072752#21)) := by
    rw [CodeAt.fetch_at hcFG2 2 0x8b0fa0ef#32 rfl f1 rfl]; rfl
  have hjF2 := step_jal hfF2
  let vF2 := (f1.setReg .x1 (f1.pc + 4#64)).setPC (f1.pc + signExtend21 2072752#21)
  have hdesc2 : ∀ i < 9, (vF2.getHalfword (W (0xfffc52 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have h2 : vF2.getHalfword (W (0xfffc52 + 2 * i)) = r2'.getHalfword (W (0xfffc52 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hf1_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [h2, show 0xfffc52 + 2 * i = 0xfffc40 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (9 + i) (by rw [descAndRleBytes_len]; omega),
      descEven_halves i hi]
  have hf1_2 : f1.getReg .x2 = sF1'.getReg .x2 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  have hf1_10 : f1.getReg .x10 = sF1'.getReg .x10 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  obtain ⟨sF, hrF2, hsF_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFold (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffc52) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF2 (jal_pc_eq 0x74bc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide), hf1_2, jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide), hf1_10, jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF_pc' : sF.pc = 0x74c0#64 := jal_ret_eq hsF_pc (by decide) 0x74bc#64 rfl (by decide)
  have hfF2J : fetch im sF = some (.base (.JAL .x0 2088068#21)) := by
    rw [CodeAt.fetch_at hcFG2 3 0xc85fd06f#32 rfl sF hsF_pc']; rfl
  have hjF2J := step_jal hfF2J
  let sF' := (sF.setReg .x0 (sF.pc + 4#64)).setPC (sF.pc + signExtend21 2088068#21)
  have hsF'_pc : sF'.pc = 0x5144#64 := jal_pc_eq 0x74c0#64 hsF_pc' (by decide)
  have hsF_m2 : MemEqOutside [(0xff42a0, 0xff4a40)] sF1' sF' := by
    have h := wrote_mem_outside hsF2_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (jal_getMem).trans ((h q hq).trans ((jal_getMem).trans (hf1_m q)))
  have hsF_m : MemEqOutside [(0xff3c90, 0xff4a40)] r2' sF' := mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds : DataAt DpBoot.folds 0xff3c90 sF' := by
    rw [fold_bytes_eq]
    have hodd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF' :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega))
        (by rw [fold_odd_len]; decide)
    have heven : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF' :=
      fun i hi => (jal_getMem).trans (fold_even_data hsF2_w ((jal_getMem).trans ((hf1_m _).trans ((hsF1_m _ (by decide)).trans hr2_z4a38))) i hi)
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  let m0 := sm0Blk.res.toState sF'
  have hrM0 : Steps im sF' 5 5 m0 := symRun_sound sm0Blk (code_slice hcSM 0 5 (by decide) (by decide) (by decide)) sF' hsF'_pc trivial
  have hm0_m : ∀ q, m0.getMem q = sF'.getMem q := SymState.memEq_of_nil rfl sF' _
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 8384#21)) := by
    rw [CodeAt.fetch_at hcSM 5 0x0c0020ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 8384#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfffbf0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x5158#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x515c#64 := jal_ret_eq hsM1_pc (by decide) 0x5158#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := r2') hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  let m1 := sm1Blk.res.toState sM1
  have hrM1a : Steps im sM1 3 3 m1 := symRun_sound sm1Blk (code_slice hcSM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 8368#21)) := by
    rw [CodeAt.fetch_at hcSM 9 0x0b0020ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 8368#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc10) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x5168#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x516c#64 := jal_ret_eq hsM2_pc (by decide) 0x5168#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := r2') hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  let m2 := sm2Blk.res.toState sM2
  have hrM2a : Steps im sM2 5 5 m2 := symRun_sound sm2Blk (code_slice hcSM 10 5 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 9600#21)) := by
    rw [CodeAt.fetch_at hcSM 15 0x580020ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 9600#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffc64 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffc64 + 2 * i)) = r2'.getHalfword (W (0xfffc64 + 2 * i)) := by
      unfold MachineState.getHalfword
      have hi' : i < 89 := hi
      have ha_lo : 0xfffc60 ≤ (alignToDword (W (0xfffc64 + 2 * i))).toNat := by
        rw [align_toNat (by omega)]; omega
      rw [jal_getMem, hm2_m, hsM2_m _ (by simp; omega), jal_getMem, hm1_m, hsM1_m _ (by simp; omega),
        jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffc64 + 2 * i = 0xfffc40 + 2 * (18 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (18 + i) (by rw [descAndRleBytes_len]; have : i < 89 := hi; omega),
      poolRle_halves i hi]
  obtain ⟨sM3, hrM3, hsM3_pc, _, hsM3_data, hsM3_m⟩ :=
    poolRle_run hcPR (src := 0xfffc64) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x5180#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x5184#64 := jal_ret_eq hsM3_pc (by decide) 0x5180#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 8796#21)) := by
    rw [CodeAt.fetch_at hcSM 16 0x25c020ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 8796#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    buildAllDp_run hcSub (s := vM3) (jal_pc_eq 0x5184#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x5188#64 := jal_ret_eq hsM4_pc (by decide) 0x5184#64 hsM3_pc' (by decide)
  have hsM4_m_r2 : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] r2' sM4 := by
    intro q hq
    have hq1 : q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat := hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2 : q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat := hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM4_m q (by simp; omega)).trans ((jal_getMem).trans ((hsM3_m q (by simp; omega)).trans
      ((jal_getMem).trans ((hm2_m q).trans ((hsM2_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans
          ((hm0_m q).trans (hsF_m q (by simp; omega))))))))))))
  have hsM4_pool : DataAt PairedDisk.pool 0xfe9cc0 sM4 := by
    have hdB : DataAt PairedDisk.dataBytes 0xfe9cc0 sM4 :=
      keep_data hsM3_data (fun a _ hi => (hsM4_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans jal_getMem)
        (by rw [PairedDisk.dataBytes_length]; decide)
    have hmt : DataAt PairedDisk.metadata 0xfea4c0 sM4 :=
      keep_data hsM1_meta (fun a lo hi =>
        (hsM4_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
            ((hsM2_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm1_m a)))))))) (by decide)
    have htabs : DataAt PairedDisk.tables 0xfea4c0 sM4 := joinData hmt hsM4_blk (by decide) (by decide)
    have hlc4 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM4 :=
      keep_data hsM2_lc (fun a lo hi =>
        (hsM4_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm2_m a))))) (by decide)
    have hz984 : DataAt (List.replicate 984 (0#8)) 0xff2598 sM4 :=
      dataAt_zeros (by decide) (fun i hi =>
        (hsM4_m_r2 _ (by simp; omega)).trans
          ((hr2_m_s _ (by simp; omega)).trans
            (hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold signDiskBase; omega))))
    have hlit_con_z : DataAt (PairedDisk.literals ++ (PairedDisk.constants ++ List.replicate 984 (0#8))) 0xff2568 sM4 := by
      rw [← List.append_assoc]; exact joinData hlc4 hz984 (by decide) (by decide)
    have hpool_eq : PairedDisk.pool = (PairedDisk.dataBytes ++ PairedDisk.tables) ++
        (PairedDisk.literals ++ (PairedDisk.constants ++ List.replicate 984 (0#8))) := by
      simp only [PairedDisk.pool, List.append_assoc]
    rw [hpool_eq]
    have hdt : DataAt (PairedDisk.dataBytes ++ PairedDisk.tables) 0xfe9cc0 sM4 :=
      joinData hdB htabs (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hlen_dt : (PairedDisk.dataBytes ++ PairedDisk.tables).length = 34984 := by
      rw [List.length_append, PairedDisk.dataBytes_length, PairedDisk.tables, List.length_append, PairedDisk.block_len]; decide
    exact joinData hdt hlit_con_z (by rw [hlen_dt]) (by rw [hlen_dt])
  have hsM4_pre : DataAt pre 0xff2970 sM4 :=
    keep_data hr2_pre (fun a lo hi => hsM4_m_r2 a (by rw [hpre_len] at hi; simp; omega)) (by rw [hpre_len]; decide)
  have hsM4_folds : DataAt DpBoot.folds 0xff3c90 sM4 :=
    keep_data hsF_folds (fun a lo hi =>
      (hsM4_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
        ((hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
          ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm1_m a).trans
            ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm0_m a)))))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM4_sg : DataAt RankBoot.vsgCompactPad 0xfffd20 sM4 :=
    keep_data hsg (fun a lo _ => hsM4_m_r2 a (by simp; omega)) (by rw [RankBoot.vsgCompactPad_len]; decide)
  have hJ_sg : ∀ u : MachineState, u.pc = 0x5188#64 + 412#64 → Steps im u 1 1 (u.setPC 0x78e8#64) := by
    intro u hu
    have hu' : u.pc = 0x5324#64 := hu.trans (by decide)
    have hf : fetch im u = some (.base (.JAL .x0 9668#21)) := by
      rw [CodeAt.fetch_at hcRKB 0 0x5c40206f#32 rfl u hu']; rfl
    have hst := step_jal hf
    rwa [show u.setReg .x0 (u.pc + 4#64) = u from rfl, hu',
      show (0x5324#64 : Word) + signExtend21 9668#21 = 0x78e8#64 by decide] at hst
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ := RankBoot.vsg_install_split hcRKH hJ_sg hcRKT hsM4_pc' hsM4_sg
  have hsR_pc' : sR.pc = 0x793c#64 := by rw [hsR_pc]; decide
  have hfRJ : fetch im sR = some (.base (.JAL .x0 2087456#21)) := by
    rw [CodeAt.fetch_at hcRKJ 0 0xa21fd06f#32 rfl sR hsR_pc']; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 2087456#21)
  have hsR'_pc : sR'.pc = 0x535c#64 := jal_pc_eq 0x793c#64 hsR_pc' (by decide)
  let t := sgExitBlk.res.toState sR'
  have hrEX : Steps im sR' 3 3 t := symRun_sound sgExitBlk hcEX sR' hsR'_pc trivial
  have ht_m : ∀ q, t.getMem q = sR.getMem q := fun q => (SymState.memEq_of_nil rfl sR' _ q).trans jal_getMem
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq => (ht_m q).trans (hsR_m q hq)
  have ht_rt : ∀ i < 148, t.getMem (W (0xfd6000 + 8 * i)) = rtw i := fun i hi => by
    have ha : (W (0xfd6000 + 8 * i)).toNat = 0xfd6000 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    exact (ht_m_sM4 _ (by simp [ha]; omega)).trans ((hsM4_m_r2 _ (by simp [ha]; omega)).trans (hr2'_rt i hi))
  have ht_m_s : MemEqOutside [(0xfd6000, 0x1000000)] s t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m_sM4 q (by simp; omega)).trans ((hsM4_m_r2 q (by simp; omega)).trans (hr2_m_s q (by simp; omega)))
  have ht_pool : DataAt PairedDisk.pool 0xfe9cc0 t :=
    keep_data hsM4_pool (fun a _ hi => ht_m_sM4 a (by rw [PairedDisk.pool_len] at hi; simp; omega))
      (by rw [PairedDisk.pool_len]; decide)
  have ht_pre : DataAt pre 0xff2970 t :=
    keep_data hsM4_pre (fun a _ hi => ht_m_sM4 a (by rw [hpre_len] at hi; simp; omega))
      (by rw [hpre_len]; decide)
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
  have ht_suf : DataAt ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t :=
    joinData (joinData ht_pool ht_pre (by rw [PairedDisk.pool_len]) (by rw [PairedDisk.pool_len]))
      ht_ro (by rw [List.length_append, PairedDisk.pool_len, hpre_len])
      (by rw [List.length_append, PairedDisk.pool_len, hpre_len])
  have hchain := hrE |>.trans hrL1p |>.trans hjL1 |>.trans hrL1 |>.trans hrR1 |>.trans hjL1J
    |>.trans hrRf |>.trans hrRb |>.trans hjRbJ |>.trans hrL2p |>.trans hjL2 |>.trans hrL2 |>.trans hrR2 |>.trans hrRTp |>.trans hjRT |>.trans hrRT |>.trans hjL2J |>.trans hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hjF1J
    |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2 |>.trans hjF2J |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
    |>.trans hjM1 |>.trans hrM2 |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4
    |>.trans hrR |>.trans hjRJ |>.trans hrEX
  have hfs1 : FoldGen.tabSteps 43 = 5386 := by decide
  have hfs2 : FoldGen.tabSteps 54 = 6772 := by decide
  have hfc1 : FoldGen.tabCycles 43 = 7654 := by decide
  have hfc2 : FoldGen.tabCycles 54 = 9634 := by decide
  have hpr : poolRleSteps = 3117 := by decide
  have ht_pad : t.getMem (W 0xfe9cb8) = 0#64 :=
    (ht_m_sM4 (W 0xfe9cb8) (by decide)).trans ((hsM4_m_r2 (W 0xfe9cb8) (by decide)).trans
      ((hr2_m_s (W 0xfe9cb8) (by decide)).trans (hzero (W 0xfe9cb8) (by decide) (by decide))))
  refine ⟨t, _, _, ?_, ?_, hchain, rfl, rfl, ht_pad, ht_suf, ht_rt, ht_m_s⟩
  · rw [hfs1, hfs2, hpr]; omega
  · rw [hfc1, hfc2, hpr]; omega
end ShrincsGolfCandidate.S2769.Machine.BootPack
