import ShrincsGolfCandidate.Match.Machine.Stripe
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
  0x03500613#32, 0x00600693#32, 0x008000ef#32, 0x3d10006f#32]
def poolRleCode : List (BitVec 32) := [
  0x00055283#32, 0x00250513#32, 0x00f2f313#32, 0x0f02f393#32, 0x00439393#32, 0x00736333#32, 0x0082d393#32, 0x00f3fe13#32,
  0x010e1e13#32, 0x01c36333#32, 0x00c2d393#32, 0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfcc512e3#32,
  0x00008067#32]
def vfMainCode : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0xe68ff0ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0xe58ff0ef#32, 0x02450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0xc6cff0ef#32, 0x1b0000ef#32,
  0xbb5ff06f#32]
def vfExitCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xe94ff06f#32]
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
def vfBootExtCode : List (BitVec 32) := vfMainCode ++ dpRowCode ++ dpChainCode ++ vfBuildAllDpCode
theorem bootDpSub_len : bootDpSub.length = 167 := rfl
theorem vfHandoffCode_len : vfHandoffCode.length = 57 := rfl
theorem vfBootExtCode_len : vfBootExtCode.length = 176 := by
  simp only [vfBootExtCode, List.length_append]; rfl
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
  foldDescBytes ++ poolRleBytes ++ List.replicate 10 (0#8) ++ RankBoot.sgCompact
abbrev vfDiskBase : Nat := 0xfff9f0
theorem poolRleBytes_len : poolRleBytes.length = 178 := by decide +kernel
theorem foldDescBytes_len : foldDescBytes.length = 36 := by decide +kernel
theorem vfDiskPacked_len : vfDiskPacked.length = 1552 := by
  simp only [vfDiskPacked, List.length_append, List.length_replicate,
    PairedDisk.metadata, PairedDisk.literals, PairedDisk.constants, wordsLE_length,
    foldDescBytes_len, poolRleBytes_len, RankBoot.sgCompact_len]; rfl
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
-- Forward copies also permit overlap when the destination is lower: a
-- store cannot reach any source word of the remaining suffix.
private theorem copy_loop_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W 8) copyLoopCode) :
    ∀ (n src dst : Nat) (s : MachineState), 1 ≤ n →
      s.pc = pc + W 8 →
      s.getReg .x10 = W src → s.getReg .x11 = W dst → s.getReg .x5 = W (dst + 8 * n) →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * n ≤ MEMORY_BYTES → dst + 8 * n ≤ MEMORY_BYTES →
      (src + 8 * n ≤ dst ∨ dst ≤ src) →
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
    (hsep : src + 8 * n ≤ dst ∨ dst ≤ src) :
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
-- Both pool programs use the same loads, stores, counts and inner loop.
-- The signer can spend two jumps per run to put five decode instructions
-- in the six spare words after fOpen. Both branches stay beside the stores.
def poolSide := (poolRleCode.drop 1).take 5 ++ [0x5090406f#32]
def poolBody : List (BitVec 32) := [0x00055283#32, 0xae8fb06f#32] ++
  (poolRleCode.drop 6).take 9 ++ [0xfcc51ae3#32, 0x00008067#32]
private structure PoolSite (im : Image) (pc start : Word) (n : Nat) : Prop where
  load : CodeAt im start [0x00055283#32]
  decode : ∀ s : MachineState, s.pc = start + 4 →
    Steps im s n n (rleDecBlock.res.st.toState s (pc + W 44))
  store : CodeAt im (pc + W 44) [0x0065a023#32]
  step : CodeAt im (pc + W 48) rleStepCode
  branch : ∀ s : MachineState, s.pc = pc + W 60 →
    Steps im s 1 1 (s.setPC (if s.getReg .x10 != s.getReg .x12 then start else pc + W 64))
  ret : CodeAt im (pc + W 64) [0x00008067#32]
shrincs_block vfBr := symRun {} rleOuterBr 0x29b4#64 1
shrincs_block sgBr := symRun {} [0xfcc51ae3#32] 0x6a40#64 1
shrincs_block sgSkip := symRun {} [0xae8fb06f#32] 0x6a18#64 1
shrincs_block sgLo := symRun {} poolSide 0x1d00#64 6
shrincs_block sgHi := symRun {} ((poolBody.drop 2).take 5) 0x6a1c#64 5
private theorem verifierSite {im : Image} (hc : CodeAt im 0x2978 poolRleCode) :
    PoolSite im 0x2978 0x2978 10 := by
  refine ⟨CodeAt.sub hc 0 1 (by decide), ?_, CodeAt.sub hc 11 1 (by decide),
    CodeAt.sub hc 12 3 (by decide), ?_, CodeAt.sub hc 16 1 (by decide)⟩
  · intro s hp
    exact symRun_reloc rleDecBlock rfl (show CodeAt im 0x297c rleDecCode from
      CodeAt.sub hc 1 10 (by decide)) s hp trivial
  · intro s hp
    have run := symRun_sound vfBr (show CodeAt im 0x29b4 rleOuterBr from
      CodeAt.sub hc 15 1 (by decide)) s hp trivial
    have eq : vfBr.res.toState s = s.setPC (if s.getReg .x10 != s.getReg .x12 then 0x2978 else 0x29b8) := by
      apply MachineState.ext' <;> try rfl
      · funext r; cases r <;> rfl
    rw [eq] at run
    exact run
private theorem signerSite {im : Image} (hc : CodeAt im 0x6a14 poolBody)
    (hs : CodeAt im 0x1d00 poolSide) : PoolSite im 0x6a04 0x6a14 12 := by
  refine ⟨CodeAt.sub hc 0 1 (by decide), ?_, CodeAt.sub hc 7 1 (by decide),
    CodeAt.sub hc 8 3 (by decide), ?_, CodeAt.sub hc 12 1 (by decide)⟩
  · intro s hp
    have a := symRun_sound sgSkip (show CodeAt im 0x6a18 [0xae8fb06f#32] from
      CodeAt.sub hc 1 1 (by decide)) s hp trivial
    have b := symRun_sound sgLo hs (sgSkip.res.toState s) rfl trivial
    have c := symRun_sound sgHi (show CodeAt im 0x6a1c ((poolBody.drop 2).take 5) from
      CodeAt.sub hc 2 5 (by decide)) (sgLo.res.toState (sgSkip.res.toState s)) rfl trivial
    have eq : sgHi.res.toState (sgLo.res.toState (sgSkip.res.toState s)) =
        rleDecBlock.res.st.toState s (0x6a04 + W 44) := by
      apply MachineState.ext' <;> try rfl
      funext r; cases r <;> rfl
    rw [eq] at c
    exact (a.trans b).trans c
  · intro s hp
    have run := symRun_sound sgBr (show CodeAt im 0x6a40 [0xfcc51ae3#32] from
      CodeAt.sub hc 11 1 (by decide)) s hp trivial
    have eq : sgBr.res.toState s = s.setPC (if s.getReg .x10 != s.getReg .x12 then 0x6a14 else 0x6a44) := by
      apply MachineState.ext' <;> try rfl
      · funext r; cases r <;> rfl
    rw [eq] at run
    exact run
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
private theorem rle_inner_run {im : Image} {pc start : Word} {n : Nat} (hc : PoolSite im pc start n) :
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
      rw [CodeAt.fetch_at hc.store 0 0x0065a023#32 rfl s (by simpa using hpc)]; rfl
    have hrW := step_sw hfW (p := dst) (v := v) (by rw [h11]; exact BitVec.add_zero _) h6 hd4 (by omega)
    let u := (s.setWord32 (W dst) (BitVec.ofNat 32 v)).setPC (s.pc + 4)
    have hupc : u.pc = pc + W 48 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
    have huw : Wrote s u dst [v] :=
      (Wrote.one s hd4 (by omega) hv).congr (fun _ => MachineState.getMem_setPC)
    have hcS : CodeAt im (pc + W 48) rleStepCode := hc.step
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
private theorem rle_outer_run {im : Image} {pc start : Word} {n : Nat} (hc : PoolSite im pc start n) :
    ∀ (hs : List Nat) (src dst : Nat) (s : MachineState), 1 ≤ hs.length →
      (∀ h ∈ hs, 1 ≤ rleCnt h ∧ h < 2 ^ 16) →
      s.pc = start → s.getReg .x10 = W src → s.getReg .x11 = W dst →
      s.getReg .x12 = W (src + 2 * hs.length) →
      src % 2 = 0 → src + 2 * hs.length ≤ MEMORY_BYTES →
      dst % 4 = 0 → dst + 4 * (rleExpand hs).length ≤ MEMORY_BYTES →
      dst + 4 * (rleExpand hs).length ≤ src - src % 4 →
      (∀ i < hs.length, (s.getHalfword (W (src + 2 * i))).toNat = hs.getD i 0) →
      ∃ t, Steps im s ((n + 2) * hs.length + 4 * (rleExpand hs).length)
          ((n + 2) * hs.length + 4 * (rleExpand hs).length) t ∧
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
      rw [CodeAt.fetch_at hc.load 0 0x00055283#32 rfl s (by simpa using hpc)]; rfl
    have hrL := step_lhu hfL (a := src) (by rw [h10]; exact BitVec.add_zero _) hs2 (by omega)
    let u1 := (s.setReg .x5 ((s.getHalfword (W src)).zeroExtend 64)).setPC (s.pc + 4)
    have hu1_pc : u1.pc = start + 4 := by show s.pc + 4 = _; rw [hpc]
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
    let pD := pc + W 44
    let u2 := rleDecBlock.res.st.toState u1 pD
    have hrD : Steps im u1 n n u2 := hc.decode u1 hu1_pc
    have hu2_pc : u2.pc = pc + W 44 := rfl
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
    let u4 := u3.setPC (if u3.getReg .x10 != u3.getReg .x12 then start else pc + W 64)
    have hrB : Steps im u3 1 1 u4 := hc.branch u3 hu3_pc
    have hu4_mem : ∀ q, u4.getMem q = u3.getMem q := fun _ => rfl
    have hu4_reg : ∀ r, u4.getReg r = u3.getReg r := fun _ => rfl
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
    have hu4_pc : u4.pc = if rest = [] then pc + W 64 else start := by
      dsimp only [u4]
      rw [hu3_10, hu3_12, W_bne_iff (by omega) (by simp only [List.length_cons] at hsz; omega)]
      by_cases hnil : rest = []
      · rw [decide_eq_false (by subst hnil; simp), if_neg (by decide), if_pos hnil]; rfl
      · have hpos : 0 < rest.length := List.length_pos_iff.mpr hnil
        rw [decide_eq_true (by omega), if_pos rfl, if_neg hnil]; rfl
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
        (by simp only [List.length_cons, hlen_cons, Nat.mul_succ]; omega)
        (by simp only [List.length_cons, hlen_cons, Nat.mul_succ]; omega),
        htpc, hu4_pres.trans htpres (fun _ h => h) (fun _ h => h), ?_⟩
      rw [hexp_cons]
      exact hu4_w.append (by simpa only [List.length_replicate] using htw) hd4
        (by rw [List.length_replicate]; omega)
abbrev poolRleSteps (n : Nat) : Nat := (n + 2) * 89 + 4 * 512 + 1
private theorem poolRle_run {im : Image} {pc start : Word} {n : Nat} (hc : PoolSite im pc start n)
    {src dst : Nat} {s : MachineState} (hp : s.pc = start)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W (src + 178))
    (hs2 : src % 2 = 0) (hd8 : dst % 8 = 0)
    (hsep : dst + 2048 ≤ src - src % 4 ∧ src + 178 ≤ MEMORY_BYTES)
    (hread : ∀ i < poolRleHws.length, (s.getHalfword (W (src + 2 * i))).toNat = poolRleHws.getD i 0) :
    ∃ t, Steps im s (poolRleSteps n) (poolRleSteps n) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t ∧
      DataAt PairedDisk.dataBytes dst t ∧ MemEqOutside [(dst, dst + 2048)] s t := by
  have hlen : poolRleHws.length = 89 := rfl
  obtain ⟨u, hru, hupc, hupres, huw⟩ :=
    rle_outer_run hc poolRleHws src dst s (by rw [hlen]; decide) rleHws_pos hp h10 h11
      (by rw [hlen]; exact h12) hs2 (by rw [hlen]; exact hsep.2) (by omega)
      (by rw [rleExpand_len]; omega) (by rw [rleExpand_len]; exact hsep.1) hread
  have hfJ : fetch im u = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc.ret 0 0x00008067#32 rfl u (by simpa using hupc)]; rfl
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
    (hcRow : CodeAt im 0x3518#64 dpRowCode)
    (hcChain : CodeAt im 0x3658#64 dpChainCode)
    (hcB : CodeAt im 0x36c0#64 vfBuildAllDpCode)
    {s : MachineState} (hpc : s.pc = 0x36c0#64) :
    ∃ t, Steps im s 58361 58361 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  have hpc4 : (0x34f8#64).toNat % 4 = 0 := by decide
  set pcB := 0x34f8#64 + W 456
  have hpcB4 : pcB.toNat % 4 = 0 := pc_add_mod4 hpc4 456 (by decide)
  -- Helper for jal calls inside buildAllDp
  have hret_eq : ∀ k, k % 4 = 0 → (pcB + W k) &&& ~~~1#64 = pcB + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcB4 k hk)
  -- Step 0: ba0 (5w) + jal dpChain (DP43 rows 0..10)
  have hr0 := symRun_reloc ba0Blk rfl (by have := CodeAt.sub hcB 0 5 (by decide); simpa [List.drop_zero, ba0Code, vfBuildAllDpCode, buildAllDpCode] using this) s hpc trivial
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
      (by change u0.pc + signExtend21 2097028#21 = (0x34f8#64 + W 32) + W 320
          rw [hu0_pc, BitVec.add_assoc 0x34f8#64 (W 32) (W 320)]; exact jal_rel 0x34f8#64 456 20 2097028#21 (W 32 + W 320) (by decide))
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
      (by change u1.pc + signExtend21 2096700#21 = 0x34f8#64 + W 32
          rw [hu1_pc]; exact jal_rel 0x34f8#64 456 28 2096700#21 (W 32) (by decide))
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
      (by change u2.pc + signExtend21 2096672#21 = 0x34f8#64 + W 32
          rw [hu2_pc]; exact jal_rel 0x34f8#64 456 56 2096672#21 (W 32) (by decide))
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
      (by change u3.pc + signExtend21 2096664#21 = 0x34f8#64 + W 32
          rw [hu3_pc]; exact jal_rel 0x34f8#64 456 64 2096664#21 (W 32) (by decide))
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
      (by change u4.pc + signExtend21 2096972#21 = (0x34f8#64 + W 32) + W 320
          rw [hu4_pc, BitVec.add_assoc 0x34f8#64 (W 32) (W 320)]; exact jal_rel 0x34f8#64 456 76 2096972#21 (W 32 + W 320) (by decide))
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
      (by change u5.pc + signExtend21 2096644#21 = 0x34f8#64 + W 32
          rw [hu5_pc]; exact jal_rel 0x34f8#64 456 84 2096644#21 (W 32) (by decide))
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
      (by change u6.pc + signExtend21 2096636#21 = 0x34f8#64 + W 32
          rw [hu6_pc]; exact jal_rel 0x34f8#64 456 92 2096636#21 (W 32) (by decide))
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
      (by change u7.pc + signExtend21 2096936#21 = (0x34f8#64 + W 32) + W 320
          rw [hu7_pc, BitVec.add_assoc 0x34f8#64 (W 32) (W 320)]; exact jal_rel 0x34f8#64 456 112 2096936#21 (W 32 + W 320) (by decide))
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
      (by change u8.pc + signExtend21 2096608#21 = 0x34f8#64 + W 32
          rw [hu8_pc]; exact jal_rel 0x34f8#64 456 120 2096608#21 (W 32) (by decide))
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
      (by change u9.pc + signExtend21 2096600#21 = 0x34f8#64 + W 32
          rw [hu9_pc]; exact jal_rel 0x34f8#64 456 128 2096600#21 (W 32) (by decide))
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
  have hf10 : fetch im u10 = some (.base (.JAL .x1 2094080#21)) := by
    rw [CodeAt.fetch_at hcB 36 0xc00ff0ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2094080#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, _, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 2094080#21 = 0x2b50#64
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
  have hf11 : fetch im u11 = some (.base (.JAL .x1 2096560#21)) := by
    rw [CodeAt.fetch_at hcB 42 0xdb1ff0ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 2096560#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, _, _, _, _, hs12_row, hs12_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 2096560#21 = 0x34f8#64 + W 32
          rw [hu11_pc]; exact jal_rel 0x34f8#64 456 168 2096560#21 (W 32) (by decide))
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
  have hf12 : fetch im u12 = some (.base (.JAL .x1 2094044#21)) := by
    rw [CodeAt.fetch_at hcB 45 0xbdcff0ef#32 rfl u12 hu12_pc]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2094044#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, _, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 2094044#21 = 0x2b50#64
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
  have hf13 : fetch im u13 = some (.base (.JAL .x1 2096524#21)) := by
    rw [CodeAt.fetch_at hcB 51 0xd8dff0ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 2096524#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, _, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRow_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 2096524#21 = 0x34f8#64 + W 32
          rw [hu13_pc]; exact jal_rel 0x34f8#64 456 204 2096524#21 (W 32) (by decide))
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
private theorem vfDisk_slices {s : MachineState} (h : DataAt vfDiskPacked 0xfff9f0 s) :
    DataAt PairedDisk.metadata 0xfff9f0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffa10 s ∧
    DataAt descAndRleBytes 0xfffa40 s ∧
    DataAt RankBoot.sgCompact 0xfffb20 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPacked = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      (descAndRleBytes ++ RankBoot.sgCompact)) := by
    simp only [vfDiskPacked, descAndRleBytes, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := split_data (b := 0xfffa10) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, r2⟩ := split_data (b := 0xfffa40) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  obtain ⟨hdr, hsg⟩ := split_data (b := 0xfffb20) r2 (by rw [descAndRleBytes_len]) (by rw [descAndRleBytes_len])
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
private abbrev fg0Code : List (BitVec 32) := vfFoldGlueCode.take 7
private abbrev fg1Code : List (BitVec 32) := (vfFoldGlueCode.drop 8).take 2
private abbrev vm0Code : List (BitVec 32) := vfMainCode.take 5
private abbrev vm1Code : List (BitVec 32) := (vfMainCode.drop 6).take 3
private abbrev vm2Code : List (BitVec 32) := (vfMainCode.drop 10).take 4
shrincs_block fg0Blk     := symRun {} fg0Code     0x28d8#64 7
shrincs_block fg1Blk     := symRun {} fg1Code     0x28f8#64 2
shrincs_block vm0Blk     := symRun {} vm0Code     0x34d4#64 5
shrincs_block vm1Blk     := symRun {} vm1Code     0x34ec#64 3
shrincs_block vm2Blk     := symRun {} vm2Code     0x34fc#64 4
shrincs_block vfExitBlk  := symRun {} vfExitCode  0x2b70#64 4
theorem verifyBoot_core {im : Image}
    (hcH : CodeAt im 0x28d8#64 vfHandoffCode)
    (hcX : CodeAt im 0x34d4#64 vfBootExtCode)
    (hcV1 : CodeAt im 0x30c8#64 (RankBoot.sgCode ++ [0x8d5ff06f#32]))
    (hcV2 : CodeAt im 0x2b50#64 (copyWordsCode ++ vfExitCode))
    {s : MachineState} (hpc : s.pc = 0x28d8#64) (hsp : s.getReg .x2 = W 0xfff9f0)
    (hdisk : DataAt vfDiskPacked 0xfff9f0 s)
    (hzero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xff6000 → s.getMem a = 0#64) :
    ∃ t, Steps im s 98093 103223 t ∧ t.pc = Survive.VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = W STACK_TOP ∧
      DataAt verifyData 0xff3c90 t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDisk_slices hdisk
  have hcFG : CodeAt im 0x28d8#64 vfFoldGlueCode := code_slice hcH 0 12 (by decide) (by decide) (by decide)
  have hcFT : CodeAt im 0x2908#64 FoldGen.tabCode := code_slice hcH 12 28 (by decide) (by decide) (by decide)
  have hcPR : CodeAt im 0x2978#64 poolRleCode := code_slice hcH 40 17 (by decide) (by decide) (by decide)
  have hcVM : CodeAt im 0x34d4#64 vfMainCode := code_slice hcX 0 17 (by decide) (by decide) (by decide)
  have hcRow : CodeAt im 0x3518#64 dpRowCode := code_slice hcX 17 80 (by decide) (by decide) (by decide)
  have hcChain : CodeAt im 0x3658#64 dpChainCode := code_slice hcX 97 26 (by decide) (by decide) (by decide)
  have hcB : CodeAt im 0x36c0#64 vfBuildAllDpCode := code_slice hcX 123 53 (by decide) (by decide) (by decide)
  have hcRK : CodeAt im 0x30c8#64 RankBoot.sgCode := code_slice hcV1 0 117 (by decide) (by decide) (by decide)
  have hcRKJ : CodeAt im 0x329c#64 [0x8d5ff06f#32] := code_slice hcV1 117 1 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x2b50#64 copyWordsCode := code_slice hcV2 0 8 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x2b70#64 vfExitCode := code_slice hcV2 8 4 (by decide) (by decide) (by decide)
  let u0 := s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := fun _ => rfl
  have hu0_2 : u0.getReg .x2 = W 0xfff9f0 := hsp
  have hrFG0 := symRun_sound fg0Blk (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 hpc trivial
  let u1 := fg0Blk.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2 : u1.getReg .x2 = W 0xfffa40 := by
    change u0.getReg .x2 + 0x50#64 = _; rw [hu0_2]; decide
  have hfF1 : fetch im u1 = some (.base (.JAL .x1 20#21)) := by
    rw [CodeAt.fetch_at hcFG 7 0x014000ef#32 rfl u1 rfl]; rfl
  have hjF1 := step_jal hfF1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 20#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xfffa40 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have hm1 : v1.getHalfword (W (0xfffa40 + 2 * i)) = s.getHalfword (W (0xfffa40 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) i (by rw [descAndRleBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffa40) (ds := FoldGen.descOdd)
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
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xfffa52 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have hm2 : v2.getHalfword (W (0xfffa52 + 2 * i)) = s.getHalfword (W (0xfffa52 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [hm2, show 0xfffa52 + 2 * i = 0xfffa40 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (9 + i) (by rw [descAndRleBytes_len]; omega),
      descEven_halves i hi]
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffa52) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x2900#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc' : sF2.pc = 0x2904#64 := jal_ret_eq hsF2_pc (by decide) 0x2900#64 rfl (by decide)
  have hfFJ : fetch im sF2 = some (.base (.JAL .x0 3024#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0x3d10006f#32 rfl sF2 hsF2_pc']; rfl
  have hjFJ := step_jal hfFJ
  let sF := (sF2.setReg .x0 (sF2.pc + 4#64)).setPC (sF2.pc + signExtend21 3024#21)
  have hsF_pc : sF.pc = 0x34d4#64 := jal_pc_eq 0x2904#64 hsF2_pc' (by decide)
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
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 2094696#21)) := by
    rw [CodeAt.fetch_at hcVM 5 0xe68ff0ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 2094696#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfff9f0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x34e8#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x34ec#64 := jal_ret_eq hsM1_pc (by decide) 0x34e8#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := s) hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  have hrM1a := symRun_sound vm1Blk (code_slice hcVM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1 := vm1Blk.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 2094680#21)) := by
    rw [CodeAt.fetch_at hcVM 9 0xe58ff0ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 2094680#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffa10) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x34f8#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x34fc#64 := jal_ret_eq hsM2_pc (by decide) 0x34f8#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := s) hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  have hrM2a := symRun_sound vm2Blk (code_slice hcVM 10 4 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  let m2 := vm2Blk.res.toState sM2
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 2094188#21)) := by
    rw [CodeAt.fetch_at hcVM 14 0xc6cff0ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 2094188#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffa64 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffa64 + 2 * i)) = s.getHalfword (W (0xfffa64 + 2 * i)) := by
      unfold MachineState.getHalfword
      have hi' : i < 89 := hi
      have ha_lo : 0xfffa60 ≤ (alignToDword (W (0xfffa64 + 2 * i))).toNat := by
        rw [align_toNat (by omega)]; omega
      rw [jal_getMem, hm2_m, hsM2_m _ (by simp; omega), jal_getMem, hm1_m, hsM1_m _ (by simp; omega),
        jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffa64 + 2 * i = 0xfffa40 + 2 * (18 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (18 + i) (by rw [descAndRleBytes_len]; have : i < 89 := hi; omega),
      poolRle_halves i hi]
  have hm2_10 : m2.getReg .x10 = W 16775780 := by
    change sM2.getReg .x10 + 36#64 = W 16775780
    rw [hsM2_10]; decide
  have hm2_12 : m2.getReg .x12 = W (16775780 + 178) := by
    change sM2.getReg .x10 + 214#64 = W (16775780 + 178)
    rw [hsM2_10]; decide
  obtain ⟨sM3, hrM3, hsM3_pc, _, hsM3_data, hsM3_m⟩ :=
    poolRle_run (verifierSite hcPR) (src := 0xfffa64) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x350c#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact hm2_12)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x3510#64 := jal_ret_eq hsM3_pc (by decide) 0x350c#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 432#21)) := by
    rw [CodeAt.fetch_at hcVM 15 0x1b0000ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 432#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    vfBuildAllDp_run hcCopy hcRow hcChain hcB (s := vM3) (jal_pc_eq 0x3510#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x3514#64 := jal_ret_eq hsM4_pc (by decide) 0x3510#64 hsM3_pc' (by decide)
  have hfM4 : fetch im sM4 = some (.base (.JAL .x0 2096052#21)) := by
    rw [CodeAt.fetch_at hcVM 16 0xbb5ff06f#32 rfl sM4 hsM4_pc']; rfl
  have hjM4 := step_jal hfM4
  let sM5 := (sM4.setReg .x0 (sM4.pc + 4#64)).setPC (sM4.pc + signExtend21 2096052#21)
  have hsM5_pc : sM5.pc = 0x30c8#64 := jal_pc_eq 0x3514#64 hsM4_pc' (by decide)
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
  have hsM4_sg : DataAt RankBoot.sgCompact 0xfffb20 sM4 :=
    keep_data hsg (fun a lo _ => hsM4_m_s a (by simp; omega)) (by rw [RankBoot.sgCompact_len]; decide)
  have hsM5_sg : DataAt RankBoot.sgCompact 0xfffb20 sM5 :=
    fun i hi => (jal_getMem).trans (hsM4_sg i hi)
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ := RankBoot.sg_install hcRK hsM5_pc hsM5_sg
  have hsR_pc' : sR.pc = 0x329c#64 := by rw [hsR_pc]; decide
  have hfRJ : fetch im sR = some (.base (.JAL .x0 2095316#21)) := by
    rw [CodeAt.fetch_at hcRKJ 0 0x8d5ff06f#32 rfl sR hsR_pc']; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 2095316#21)
  have hsR'_pc : sR'.pc = 0x2b70#64 := jal_pc_eq 0x329c#64 hsR_pc' (by decide)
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
  have hsteps : Steps im s 98093 103223 t := by
    have hchain := hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2
      |>.trans hjFJ |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a |>.trans hjM1 |>.trans hrM2
      |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4 |>.trans hjM4 |>.trans hrR |>.trans hjRJ |>.trans hrEX
    exact Steps.of_eq hchain
      (by unfold FoldGen.tabSteps; decide)
      (by unfold FoldGen.tabCycles; decide)
  exact ⟨t, hsteps, rfl, rfl, rfl, ht_ro, ht_pool, ht_m_s⟩
def signBootEntry : BitVec 32 := 0x3680406f#32
-- Only [0xff5000, 0xff6195) needs materializing. The remaining 426 bytes
-- of the 4927-byte permutation are already zero in the initial memory.
-- The first LZ pass targets scratch. The second expands forward from the
-- top of memory, after the row/column permutation has restored the books.
def signLzGlue1Code : List (BitVec 32) := [
  0x00fff537#32, 0x74050513#32, 0x00ff55b7#32, 0x00058593#32, 0x00ff6637#32, 0x19560613#32, 0x00c0016f#32, 0xbc0ff06f#32]
def signLzGlue2Code : List (BitVec 32) := [
  0xbdb60513#32, 0x9f060593#32, 0x2500016f#32, 0xc9cfc06f#32]
def signFoldGlue1Code : List (BitVec 32) := [
  0x01000137#32, 0xa4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0xf71ff0ef#32, 0x1b40606f#32]
def signFoldGlue2Code : List (BitVec 32) := [
  0x03500613#32, 0x00600693#32, 0xdb1f90ef#32, 0x985fd06f#32]
def signMainCode : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x3c0020ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0x3b0020ef#32, 0x01000537#32, 0xa6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x095010ef#32,
  0x55c020ef#32]
def signExitCode : List (BitVec 32) := [
  0x00fea137#32, 0xcc010113#32, 0xaa0fc06f#32]
def s2SlotCode : List (BitVec 32) :=
  signMainCode ++ RankBoot.sgCode ++ signExitCode ++ signLzGlue1Code ++ [0x00000013#32]
theorem s2SlotCode_len : s2SlotCode.length = 146 := by
  simp only [s2SlotCode, List.length_append, RankBoot.sgCode_len]; rfl
def signDiskNat : Nat := 0x2d006022110c092a0358252700502524004825210040251e0038251b0030251800282557212023120018250f0010250c0008250900282104689205000821044093d5cf91043092ffffc8d0b11788150705509a32c30e6503f92406150000fa0eec0efa01090540977ff5a2cba9ee830605389601009c2de001c9889be421cc38426bc456c06c0000a0746084304fbb4d0189825df491179b22986f507903d5589cd763010100ad1c00e0259c00f02601009c2b40010100c501000100b5130001009e2aff6e028021c7709500288002ce8898131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e40071d9b22a46f4c3503af2cddb70180258e00a0252b0098259f209029d38091d2d8960a35ffb3b0041821c1779525e001602bffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d1a1b225cadf9a0033825c23795b7e001d3a995c5e795d03492c4309bd3499ed3389309e01600050fe05c070c8f0429202210226ae85e3f0314220233229962fd14e5069967cb03f5a4ad13cc376100042bdf17cf3894d2d09320c6318c6301046318083188430c202282210c64020c2418c411080101082108c42088640214842908428c42010422181f42118c210088840884219906020c642a4e5314850294842148421085031464211f4e92906201955451463199580045150051515500004155564410140501a555551f4140501a41b956a5641941a41b55795ea95a51b403c81a8728187621104924104804924912494410080080091049489251249001100120028924a6891f149224a241448052100a68926244b49a22522494c904c4400b440689551c062145656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d0921f649244909249224a249249120b052222d249249249a492249b690a052324924db6d249249b370a4924936e3692124904920028900a364929d6892e221ecb61920808080604010206082306010302090507060501020209030607070203001100110c09020304090006081fd0a891042517ffff3fd77f05d1329a18710860275117720760364126421663065045413542254315640550544144421f34432444146504606341534243433344235513760370725162425243424432451f226612a081717152615351544155316621a180827073606450654066308008601f17610760266116620660356125621563056044613462246314640460536143621f33632364136503606261526242633264227512860260716161625163416431651f219611808051705260435044405530762026381448e63803470f66000500031e122247492559e74902580f77000500040dd03a94bbf3fba89cca254052ae35c56ae50dd062947ed0000000031807088009d098947c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e11f17cea1b51f2d1b49602e0900192909919d09c8a2112c0faf9f19280300010203349c09c8a109bf9709b79638649c324e192706192408fa99c020e010f008780609919508f9a6018f018f018e19381000097ca10bc6d7112708260101017f2d21000125220201662c7501010126097c940a21092708210ad89300781002182b010009959903b39b3400bd28018f065d9300b0b0021726192d0120afaeaeae030121ad009a4004020404100447213828a86828e06020a09b0905f396020301099193c7b737f7b777f7b73733094d3c01212b2209a993012705ee910121ff226000097b9200000126a02001018f5d211920daa89e99948f051928023197b4a79d98938e89847c08097c950a200927020008231e201b144305000002021a16161e2866195100d2afd7234b69b5ca8619012e940c0b0b12215a9a00db0009bee63278dc2d4b251207220a240927088892012010000880927878707040b0b000e060704000880d0123408040000048486868a8181848e850b008d8007813012450b001018f017819380995bb19241d22500004f69f04f791400004214800017211280826020501072b9d04d099342bb00009549b023112020925033e22020824047bae0cd504192cec00192628e201662cef000995950d26c9020a21d0d848020924c848f8b003082248f08820b0889806322806229319217cfa48ef3a14da06192709a4921060083f4979ec46e809df540b018f018f018f0158bc11000121a29f0109230121a09e01082201219f0001219e0d0d0218340d0e0165353d8878706c0c050923aaa29e9cec040822bbb7b5b4dc8c05004097091934404e01182a3c200a271f004c3ac000194480402010080402010a08018f018f018c0440911827472b0300101020203040506070800b332b9c9b9a8d0309249494938b0308230120918901028e9338004e002704182f1300c000f00078060484a1e26ca43cc6040924922e5c7d030823d1950452ddab0000313109012732001929e211110201281202012528c9dad002092b08230121d0503000031936da00192b0448010a2754000268f70124da000121d9d898021929b4b4010121b3000121b2b1b1b0b004a445d2d2bfb8afac10d0906c2cecec0c192705000909ebeadbdbebab6b35b575f5ef0f010892020410104004054d3ba0a020e0200403bd981d27012213276000100208258000016b02a99ae62f989896968e8b8884827f7a0a192ab0ababa8a89c9c97928e88837b70700e0291960600af75030a24092707200820015a96592aae3435fe89c93b08a20a192313275b9d114300382d24816a8d34016f328db7b7135a21090b12245a9c091200c7340a0a24092720000821013d92b0403850c0e0a0c04010090121408001192360104058102000b8070722509001012150d0b00000c0d868e8e0f04068d800980f018f4c220800b36901002d3604004e4818252480011b2d012101201020360404215a00013fe6140001092e08271100cb35ad00b32b0f003328adc9010a2309266720082503040d253d041828051c0172299b000e2702030c257504582833540305123f75060924051593de03082203061d145e1d571f05050d0d8c7979a0da22dd5c01141d241922c00303090951474775d942decd7f340e0b27102001
def vfDiskNat : Nat := 0x2d00000300110c092a000003000608082700000300060808240000030006080821000003000608081e000003000608081b000003000608081800000300060808150000030006080812000003000608080f000003000608080c00000300060808090000030006080805000004050706060100000408080604ffffc8d0b11788150000000000017ed00000000332c30e6500000000000106150000fa0eec0efa010000000000147c6f007ff5a2cba9ee830000003ffff9398d2aff6eb000ff7b200000000000002de000000000000001380000000000ff6eb0cc38426bc456c06c0000a0746084304fbb4d0189825df49100000001986f50790000000000000000000000000000d763000000000000018e000000000000002b0000000000000016000000000000001c000000000000019c000000000000000935ffb3b000ffc1880000000000002b4000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a00000000000000001000000000000b7e000000000000001bb000000000000003600000000000000150000000000000013000000000000020000000000000000092aff6eb000ff7b20000000000000288000000000000003c00000131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e400700000001a46f4c350000000000000002000000000000ddb7000000000000018e000000000000002b0000000000000016000000000000000900000000000003e0000000000000000a35ffb3b000ffc18800000000000025e000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a0000000000000000c000000000000b7e000000000000001bb000000000000003600000000000000150000000000000000000000000000020000000000000000090000000009e01600050fe05c13cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000007018710860275117720760364126421663065045413542254315640550544144423443244414650460634153424343334423551376037072516242524342443245226612a081717152615351544155316621a1808270736064506540663080086017610760266116620660356125621563056044613462246314640460536143623363236413650360626152624263326422751286026071616162516341643165219611808051705260435044405530762026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def signDisk : List Byte := Lz.natBytes 2240 signDiskNat
abbrev signDiskBase : Nat := 0xfff740
theorem signDisk_len : signDisk.length = 2240 := Lz.natBytes_length _ _
theorem signDiskNat_lt : signDiskNat < 2 ^ (8 * 2240) := by decide +kernel
def signPreNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
def stripeNat : Nat := 0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000d00000000000000000000020100000000000000000100000000000000000000000000000000010000000000000000000000000040000000000000000000030001000000000000000000000000400000000000000000000000008040201008040201008040201008040201804020100804020138649c324e19272010080402010d00000000000000000000c020e010f00878402010080402010e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020304050607000000000000000000000000000000000000010203040506070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000101000000000000000101000000000000010100000000000000000000000000000021222222222222222202000000000000000000000000000075010202020202020202020000000000a0000000781000000000a00000781000000000a0007810484800000000000000000000000100000000000000000004484800000000000000000000000034000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000b0b0afafafaeaeaeadad000000000000000000000000000000afafafaeaeaeadadadad0000000000000000000000000000000000000000000000000000000000000000000004020404102000003828a86828e06020a09b000000000000020102031010400500c7b737f7b777f7b73733000000000000000000000000000000000000000000000000000000000000202020200000008000000000c0c0c0c0c0c0c0c0c0c000001010101000000060000000a000a0a0a0a0a0a0a0a0a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010500daa89e99948f89847c70700000000000000000000000020500b4a79d98938e89847c707000000000001b0202144305000000001b02144305000000001b144305000002021a16161e2866195100d2afd7234b69b5ca860000000001010c0b0b12215a9a00db0009bee63278dc2d4b250000000010101000000000800000101010000000800000101010000080007878707040b0b000e060704000884040404040408040000048486868a8181848e850b008d8007850505050505050b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010104000000000000000000000000000000000000000000000101040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011010204800000050000000000000000000000000000000000110102040000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002050000000000000002050000000000000205000000000000000000000000000098000000000000000000130000000000000000000000000000b00000000000000000001400000002311222ae0cd5000000033e22ae0cd5000000047bae0cd50000000000000000000000000000ec000000000002030d28e20000000000000000000000000000ef000000000002030d26c90048c8d0d848b0b088980048c848f8b0b088980048f08820b08898000000000000000000001000000000083f497cfa48ef3a14da000000000000000000340000001060083f4979ec46e809df540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a2a2a2a29f9e9e9e9e9ea0a0a0a09e9e9e9e9e9f9f9f9f9e9e9e9e0d0d000000000000000000000000000000000000000000000d0e00000000000000000000000000000000000000000000003d8878706c0cecdc8c0500aaa29e9cecdc8c0500bbb7b5b4dc8c0500409700000000000000000000000201000000000000000000404e00000000000000000000000002010000000000000000001f00000000000000000000000000000000000000000000000000000000c00000000000000000000000000080402010080402010a0000000000000000000000000000000080402010080402010a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010102020304050607000000000000000000000000000030010102020304050607080000000000000000000000000139c9b9a8d8b89837b70709494938b89837b707091919189837b70700038004e002700000000000000000000000000000000001300c000f0007800000000000000000000000000000000000014e26ca43cc67d52ddab0000922e5c7d52ddab0000d1950452ddab00003131323232323232323232320200000000000000000000e2111112121212121212121212120200000000000000000000c9dad0d0d0d0d0d050300000d0d0d0d0d050300000d0d0d0d0503000000000000000000000000000000448000000000000000000da00000000000000000000000000044800000000000000000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dadadadadadadad9d9d9d9d8980000000000000000000000b4b4b3b3b3b3b2b2b2b2b1b1b0b0000000000000000000000000000000000000000000000000000000000000000000000000000000d2d2bfb8afac10d0906c2cecec00000101020410104005000909ebeadbdbebab6b35b575f5ef000001010204101040040000000000000000000000000000000000000000000000000000000000a0a020e020000000000000000000100000008000000000008080808080000000000000000060001000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000989896968e8b8884827f7a707000000000000000020600b0ababa8a89c9c97928e88837b707000000000000000020600af75000000000100000104000000000001000104000000000001010400592aae3435fe89c93b08a2000000090b13275b9d114300382d24816a8d34016f328db7b7000000090b12245a9c091200c73400010101b0202040385000010101b02040385000010101b0403850c0e0a0c0401040404040800000c0d86860104058102000b8505050d0509050505050d0b00000c0d868e8e0f04068d8009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000001010400000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101201020248000000000000000000000000000000001010101201020360000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000001100000000000000001100000000000000110000000000000000000000000000000000000000000000ad000000000000000000000000000f00000000000000000000adc9000000010000040d253d0000000100040d253d00000003040d253d00000000000000000002051c00000000000000000000009b00000000000000000002030c25750000000000000000000033540305123f75de5e1d571f03051593de5e1d571f03061d145e1d571f05050d0d8c7979a0da22dd5c0100000000001000000010c00303090951474775d942decd7f340000000000000000001020
def stripeMem : Nat := (stripeNat <<< (8 * 9872)) + (signDiskNat <<< (8 * 52688))
def signMidNat : Nat := signPreNat + stripeMem
def signEndNat : Nat := signMidNat % 2 ^ (8 * 53376) + (vfDiskNat <<< (8 * 53376))
theorem signLz1_run :
    Lz.lzRunE 54928 14373 4501 (signDiskNat <<< (8 * 52688)) 52688 9872 = some stripeMem := by
  decide +kernel
theorem unstripe_run : unstripe 4896 stripeMem 9872 0 = some signMidNat := by
  decide +kernel
theorem signLz2_run :
    Lz.lzRun 54928 54928 signMidNat 53867 53376 = some signEndNat := by
  decide +kernel
theorem signEnd_vfdisk : signEndNat >>> (8 * 53376) = vfDiskNat := by decide +kernel
theorem vfDisk_match : Lz.bytesMatch vfDiskPacked vfDiskNat 0 = true := by decide +kernel
theorem signEnd_zero_4a38 :
    Lz.bytesMatch (List.replicate 8 (0#8)) (signEndNat >>> (8 * 8392)) 0 = true := by
  decide +kernel
theorem signEnd_pre_eq : signEndNat % 2 ^ (8 * 4896) = signPreNat := by decide +kernel
private theorem byteOf_mod_lt {M k i : Nat} (hi : i < k) :
    Lz.byteOf (M % 2 ^ (8 * k)) i = Lz.byteOf M i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Lz.testBit_byteOf, Lz.testBit_byteOf]
  by_cases hb : b < 8
  · simp only [decide_eq_true hb, Bool.true_and, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : 8 * i + b < 8 * k)]
  · simp only [decide_eq_false hb, Bool.false_and]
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
private abbrev slz2Code    : List (BitVec 32) := signLzGlue2Code.take 2
private abbrev sfg0Code    : List (BitVec 32) := signFoldGlue1Code.take 8
private abbrev sfg1Code    : List (BitVec 32) := signFoldGlue2Code.take 2
private abbrev sm0Code     : List (BitVec 32) := signMainCode.take 5
private abbrev sm1Code     : List (BitVec 32) := (signMainCode.drop 6).take 3
private abbrev sm2Code     : List (BitVec 32) := (signMainCode.drop 10).take 5
shrincs_block sgEntryBlk := symRun {} sgEntryCode 0x1000#64 1
shrincs_block slz1Blk    := symRun {} slz1Code    0x5368#64 6
shrincs_block slz2Blk    := symRun {} slz2Code    0x5134#64 2
shrincs_block sfg0Blk    := symRun {} sfg0Code    0x15dc#64 8
shrincs_block sfg1Blk    := symRun {} sfg1Code    0x77b4#64 2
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
    (hcS1 : CodeAt im 0x7518#64 (bootDpSub ++ signFoldGlue2Code))
    (hcPR : CodeAt im 0x6a14#64 poolBody) (hcSide : CodeAt im 0x1d00#64 poolSide)
    (hcStripe : CodeAt im 0x4744#64 stripeInit)
    (hcGather : CodeAt im 0x5114#64 (stripeCode ++ signLzGlue2Code))
    {pre : List Byte} (hpre_len : pre.length = 4896)
    (hpre_match : Lz.bytesMatch pre signPreNat 0 = true)
    {s : MachineState} (hpc : s.pc = 0x1000#64)
    (hdisk : DataAt signDisk signDiskBase s)
    (hzero : ∀ a : Word, 0xfe9cb8 ≤ a.toNat → a.toNat < signDiskBase → s.getMem a = 0#64) :
    ∃ t m y, m ≤ 210759 ∧ y ≤ 230889 ∧ Steps im s m y t ∧
      t.pc = 0x1604#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  have hcLoop : CodeAt im 0x538c#64 Lz.lzLoopCode := code_slice hcLz 0 26 (by decide) (by decide) (by decide)
  have hcRet : CodeAt im 0x53f4#64 LzSg.retCode := code_slice hcLz 26 1 (by decide) (by decide) (by decide)
  have hcLoopS : CodeAt im 0x5114#64 stripeCode := code_slice hcGather 0 8 (by decide) (by decide) (by decide)
  have hcLZ2 : CodeAt im 0x5134#64 signLzGlue2Code := code_slice hcGather 8 4 (by decide) (by decide) (by decide)
  have hcSM : CodeAt im 0x5144#64 signMainCode := code_slice hcS2 0 17 (by decide) (by decide) (by decide)
  have hcRK : CodeAt im 0x5188#64 RankBoot.sgCode := code_slice hcS2 17 117 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x535c#64 signExitCode := code_slice hcS2 134 3 (by decide) (by decide) (by decide)
  have hcLZ1 : CodeAt im 0x5368#64 signLzGlue1Code := code_slice hcS2 137 8 (by decide) (by decide) (by decide)
  have hcSub : CodeAt im 0x7518#64 bootDpSub := code_slice hcS1 0 167 (by decide) (by decide) (by decide)
  have hcFG2 : CodeAt im 0x77b4#64 signFoldGlue2Code := code_slice hcS1 167 4 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x7518#64 copyWordsCode := code_slice hcSub 0 8 (by decide) (by decide) (by decide)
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
  have hb0 : Lz.BytesAt v1 0xff2970 54928 (signDiskNat <<< (8 * 52688)) :=
    Lz.BytesAt.init (B := 0xff2970) (n := 54928) (k := 52688) (c := 2240) (N := signDiskNat)
      (by decide) (by decide) (by decide) signDiskNat_lt
      (fun i hi => (jal_getMem).trans ((hu1_m _).trans (hdisk i hi)))
      (fun a lo hi hor => (jal_getMem).trans ((hu1_m a).trans (hzero a (by omega) (by rcases hor with h | h <;> [exact h; omega]))))
  obtain ⟨t1, j1, hj1, hrL1, ht1_pc, ht1_2, _, ht1_b, ht1_m⟩ :=
    Lz.loop_runE hcLoop (B := 0xff2970) (n := 54928) (e := 14373) (by decide) (by decide) (by decide)
      4501 _ 52688 9872 _ v1 (by decide) (by decide) signLz1_run
      (jal_pc_eq 0x5380#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hb0
  obtain ⟨r1, hrR1, hr1_pc, hr1_m⟩ := signLz_ret hcRet t1 ht1_pc (a := 0x5384#64)
    (ht1_2.trans (by rw [jal_getReg_eq (by decide), show u1.pc = 0x5380#64 from rfl]; decide)) (by decide)
  have hfL1J : fetch im r1 = some (.base (.JAL .x0 2094016#21)) := by
    rw [CodeAt.fetch_at hcLZ1 7 0xbc0ff06f#32 rfl r1 hr1_pc]; rfl
  have hjL1J := step_jal hfL1J
  let r1' := (r1.setReg .x0 (r1.pc + 4#64)).setPC (r1.pc + signExtend21 2094016#21)
  have hr1'_pc : r1'.pc = 0x4744#64 := jal_pc_eq 0x5384#64 hr1_pc (by decide)
  obtain ⟨uS, hrS, huS_pc, huS12, huS_b, huS_m⟩ := stripe_run hcStripe hcLoopS unstripe_run hr1'_pc
    (ht1_b.congr (fun q => jal_getMem.trans (hr1_m q)))
  let u2 := slz2Blk.res.toState uS
  have hrL2p : Steps im uS 2 2 u2 := symRun_sound slz2Blk (code_slice hcLZ2 0 2 (by decide) (by decide) (by decide)) uS huS_pc trivial
  have hu2_m : ∀ q, u2.getMem q = uS.getMem q := SymState.memEq_of_nil rfl uS _
  have hfL2 : fetch im u2 = some (.base (.JAL .x2 592#21)) := by
    rw [CodeAt.fetch_at hcLZ2 2 0x2500016f#32 rfl u2 rfl]; rfl
  have hjL2 := step_jal hfL2
  let v2 := (u2.setReg .x2 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 592#21)
  obtain ⟨t2, j2, hj2, hrL2, ht2_pc, ht2_2, ht2_b, ht2_m⟩ :=
    Lz.loop_run hcLoop (B := 0xff2970) (n := 54928) (by decide) (by decide)
      54928 _ 53867 53376 _ v2 (by decide) (by decide) signLz2_run
      (jal_pc_eq 0x513c#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; change uS.getReg .x12 + 18446744073709550555#64 = _; rw [huS12]; rfl)
      (by rw [jal_getReg_ne (by decide)]; change uS.getReg .x12 + 18446744073709550064#64 = _; rw [huS12]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact huS12)
      (huS_b.congr (fun q => (jal_getMem).trans (hu2_m q)))
  obtain ⟨r2, hrR2, hr2_pc, hr2_m⟩ := signLz_ret hcRet t2 ht2_pc (a := 0x5140#64)
    (ht2_2.trans (by rw [jal_getReg_eq (by decide), show u2.pc = 0x513c#64 from rfl]; decide)) (by decide)
  have hfL2J : fetch im r2 = some (.base (.JAL .x0 2081948#21)) := by
    rw [CodeAt.fetch_at hcLZ2 3 0xc9cfc06f#32 rfl r2 hr2_pc]; rfl
  have hjL2J := step_jal hfL2J
  let r2' := (r2.setReg .x0 (r2.pc + 4#64)).setPC (r2.pc + signExtend21 2081948#21)
  have hr2'_pc : r2'.pc = 0x15dc#64 := jal_pc_eq 0x5140#64 hr2_pc (by decide)
  have hr2_m_s : MemEqOutside [(0xff2970, 0x1000000)] s r2' := fun q hq =>
    (jal_getMem).trans ((hr2_m q).trans ((ht2_m q hq).trans ((jal_getMem).trans (((hu2_m q).trans ((huS_m q hq).trans ((jal_getMem).trans (hr1_m q)))).trans ((ht1_m q hq).trans ((jal_getMem).trans (hu1_m q)))))))
  have hr2_b : Lz.BytesAt r2' 0xff2970 54928 signEndNat := ht2_b.congr (fun q => (jal_getMem).trans (hr2_m q))
  have hr2_pre : DataAt pre 0xff2970 r2' := by
    have hm_end : Lz.bytesMatch pre signEndNat 0 = true := by
      rw [← bytesMatch_mod_eq (k := 4896) 0 (by omega), signEnd_pre_eq]
      exact hpre_match
    exact hr2_b.dataAt_le (by decide) (by decide) (by decide) (by decide) hpre_len hm_end
  have hr2_vfdisk : DataAt vfDiskPacked 0xfff9f0 r2' := by
    have hsuf := hr2_b.suffix 53376 (by decide)
    rw [signEnd_vfdisk] at hsuf
    exact hsuf.dataAt (by decide) (by decide) (by decide) vfDiskPacked_len vfDisk_match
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
  have hdesc1 : ∀ i < 9, (vF1.getHalfword (W (0xfffa40 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have h1 : vF1.getHalfword (W (0xfffa40 + 2 * i)) = r2'.getHalfword (W (0xfffa40 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hf0_m]
    rw [h1, half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) i (by rw [descAndRleBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFold (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffa40) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF1 (jal_pc_eq 0x15fc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x1600#64 := jal_ret_eq hsF1_pc (by decide) 0x15fc#64 rfl (by decide)
  have hfF1J : fetch im sF1 = some (.base (.JAL .x0 25012#21)) := by
    rw [CodeAt.fetch_at hcS3 9 0x1b40606f#32 rfl sF1 hsF1_pc']; rfl
  have hjF1J := step_jal hfF1J
  let sF1' := (sF1.setReg .x0 (sF1.pc + 4#64)).setPC (sF1.pc + signExtend21 25012#21)
  have hsF1'_pc : sF1'.pc = 0x77b4#64 := jal_pc_eq 0x1600#64 hsF1_pc' (by decide)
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
  have hfF2 : fetch im f1 = some (.base (.JAL .x1 2071984#21)) := by
    rw [CodeAt.fetch_at hcFG2 2 0xdb1f90ef#32 rfl f1 rfl]; rfl
  have hjF2 := step_jal hfF2
  let vF2 := (f1.setReg .x1 (f1.pc + 4#64)).setPC (f1.pc + signExtend21 2071984#21)
  have hdesc2 : ∀ i < 9, (vF2.getHalfword (W (0xfffa52 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have h2 : vF2.getHalfword (W (0xfffa52 + 2 * i)) = r2'.getHalfword (W (0xfffa52 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hf1_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [h2, show 0xfffa52 + 2 * i = 0xfffa40 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (9 + i) (by rw [descAndRleBytes_len]; omega),
      descEven_halves i hi]
  have hf1_2 : f1.getReg .x2 = sF1'.getReg .x2 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  have hf1_10 : f1.getReg .x10 = sF1'.getReg .x10 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  obtain ⟨sF, hrF2, hsF_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFold (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffa52) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF2 (jal_pc_eq 0x77bc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide), hf1_2, jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide), hf1_10, jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF_pc' : sF.pc = 0x77c0#64 := jal_ret_eq hsF_pc (by decide) 0x77bc#64 rfl (by decide)
  have hfF2J : fetch im sF = some (.base (.JAL .x0 2087300#21)) := by
    rw [CodeAt.fetch_at hcFG2 3 0x985fd06f#32 rfl sF hsF_pc']; rfl
  have hjF2J := step_jal hfF2J
  let sF' := (sF.setReg .x0 (sF.pc + 4#64)).setPC (sF.pc + signExtend21 2087300#21)
  have hsF'_pc : sF'.pc = 0x5144#64 := jal_pc_eq 0x77c0#64 hsF_pc' (by decide)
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
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 9152#21)) := by
    rw [CodeAt.fetch_at hcSM 5 0x3c0020ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 9152#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfff9f0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x5158#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x515c#64 := jal_ret_eq hsM1_pc (by decide) 0x5158#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := r2') hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  let m1 := sm1Blk.res.toState sM1
  have hrM1a : Steps im sM1 3 3 m1 := symRun_sound sm1Blk (code_slice hcSM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 9136#21)) := by
    rw [CodeAt.fetch_at hcSM 9 0x3b0020ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 9136#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffa10) (dst := 0xff2568) (n := 6) (s := vM1)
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
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 6292#21)) := by
    rw [CodeAt.fetch_at hcSM 15 0x095010ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 6292#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffa64 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffa64 + 2 * i)) = r2'.getHalfword (W (0xfffa64 + 2 * i)) := by
      unfold MachineState.getHalfword
      have hi' : i < 89 := hi
      have ha_lo : 0xfffa60 ≤ (alignToDword (W (0xfffa64 + 2 * i))).toNat := by
        rw [align_toNat (by omega)]; omega
      rw [jal_getMem, hm2_m, hsM2_m _ (by simp; omega), jal_getMem, hm1_m, hsM1_m _ (by simp; omega),
        jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffa64 + 2 * i = 0xfffa40 + 2 * (18 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (18 + i) (by rw [descAndRleBytes_len]; have : i < 89 := hi; omega),
      poolRle_halves i hi]
  obtain ⟨sM3, hrM3, hsM3_pc, _, hsM3_data, hsM3_m⟩ :=
    poolRle_run (signerSite hcPR hcSide) (src := 0xfffa64) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x5180#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x5184#64 := jal_ret_eq hsM3_pc (by decide) 0x5180#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 9564#21)) := by
    rw [CodeAt.fetch_at hcSM 16 0x55c020ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 9564#21)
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
  have hsM4_sg : DataAt RankBoot.sgCompact 0xfffb20 sM4 :=
    keep_data hsg (fun a lo _ => hsM4_m_r2 a (by simp; omega)) (by rw [RankBoot.sgCompact_len]; decide)
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ := RankBoot.sg_install hcRK hsM4_pc' hsM4_sg
  have hsR_pc' : sR.pc = 0x535c#64 := by rw [hsR_pc]; decide
  let t := sgExitBlk.res.toState sR
  have hrEX : Steps im sR 3 3 t := symRun_sound sgExitBlk hcEX sR hsR_pc' trivial
  have ht_m : ∀ q, t.getMem q = sR.getMem q := SymState.memEq_of_nil rfl sR _
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq => (ht_m q).trans (hsR_m q hq)
  have ht_m_s : MemEqOutside [(0xfe9cc0, 0x1000000)] s t := fun q hq => by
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
    |>.trans hrS |>.trans hrL2p |>.trans hjL2 |>.trans hrL2 |>.trans hrR2 |>.trans hjL2J |>.trans hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hjF1J
    |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2 |>.trans hjF2J |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
    |>.trans hjM1 |>.trans hrM2 |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4
    |>.trans hrR |>.trans hrEX
  have hfs1 : FoldGen.tabSteps 43 = 5386 := by decide
  have hfs2 : FoldGen.tabSteps 54 = 6772 := by decide
  have hfc1 : FoldGen.tabCycles 43 = 7654 := by decide
  have hfc2 : FoldGen.tabCycles 54 = 9634 := by decide
  have hpr : poolRleSteps 12 = 3295 := by decide
  refine ⟨t, _, _, ?_, ?_, hchain, rfl, rfl,
    (ht_m_s (W 0xfe9cb8) (by decide)).trans (hzero (W 0xfe9cb8) (by decide) (by decide)),
    ht_suf, ht_m_s⟩
  · rw [hfs1, hfs2, hpr]; omega
  · rw [hfc1, hfc2, hpr]; omega
end ShrincsGolfCandidate.S2769.Machine.BootPack
