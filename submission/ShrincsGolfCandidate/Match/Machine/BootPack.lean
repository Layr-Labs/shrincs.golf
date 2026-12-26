-- Modified 2026-12-24. Move the signer boot subroutines (184 words) into the NOP padding of the header slot at 0x6dac; the appended boot extension is empty; signer 30,760 bytes, instruction count unchanged; total 45,592 bytes.
-- Modified 2026-12-24. Move the linear part of the signer boot stage (162 words) from the appended extension into the 173-word NOP run of Mid.Pack.core at 0x78e0; signer 31,496 bytes, instruction count unchanged; total 46,328 bytes.
-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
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
  0x05010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0x014000ef#32, 0x03500613#32, 0x00600693#32,
  0x008000ef#32, 0x24c0006f#32
]
def poolRleCode : List (BitVec 32) := [
  0x00055283#32, 0x00250513#32, 0x00f2f313#32, 0x0f02f393#32, 0x00439393#32, 0x00736333#32, 0x0082d393#32, 0x00f3fe13#32,
  0x010e1e13#32, 0x01c36333#32, 0x00c2d393#32, 0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfcc512e3#32,
  0x00008067#32]
def vfMainCode : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x181000ef#32, 0x00ff25b7#32, 0x56858593#32, 0x00600613#32, 0x171000ef#32,
  0x01000537#32, 0xa6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x65c010ef#32, 0x38c020ef#32
]
def vfExitCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xd31fe06f#32
]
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
def bootDpSub : List (BitVec 32) := copyWordsCode ++ dpRowCode ++ dpChainCode ++ buildAllDpCode
def vfHandoffCode : List (BitVec 32) := vfFoldGlueCode ++ FoldGen.tabCode ++ poolRleCode
def vfToRank : BitVec 32 := 0x5a50106f#32
def vfFromRank : BitVec 32 := 0x2380006f#32
def vfHoleCode : List (BitVec 32) := RankBoot.sgCode ++ [vfFromRank]
def vfMainA : List (BitVec 32) := vfMainCode.take 10 ++ [0xf90fe06f#32]
def vfMainB : List (BitVec 32) := vfMainCode.drop 10 ++ [vfToRank]
def vfBootExtCode : List (BitVec 32) := vfExitCode ++ bootDpSub
theorem bootDpSub_len : bootDpSub.length = 167 := rfl
theorem vfHandoffCode_len : vfHandoffCode.length = 57 := rfl
theorem vfBootExtCode_len : vfBootExtCode.length = 171 := by
  simp only [vfBootExtCode, List.length_append, bootDpSub_len]; rfl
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
    -- 1. lhu t0, 0(a0)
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
    -- 2. decode block (10 insns)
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
    -- 3. inner loop
    have hexp_cons : rleExpand (h :: rest) = List.replicate (rleCnt h) (rleWord h) ++ rleExpand rest := by
      simp [rleExpand]
    have hlen_cons : (rleExpand (h :: rest)).length = rleCnt h + (rleExpand rest).length := by
      rw [hexp_cons, List.length_append, List.length_replicate]
    obtain ⟨u3, hrI, hu3_pc, hu3_pres, hu3_11, hu3_w⟩ :=
      rle_inner_run hc (rleCnt h) dst (rleWord h) u2 hcnt1 hcnt_lt hw_lt hu2_pc
        ((hu2_pres .x11 (by decide)).trans h11) hu2_6 hu2_7 hd4 (by omega)
    -- 4. outer branch: bne a0, a2, rle_outer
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
-- Symbolic blocks of `dpRowCode` (80 words):
--  0.. 5: dpInitCode (6w)
--  6..11: dpP1Code   (6w)
-- 12..13: dpM2ACode  (2w)
-- 14..14: dpM2BCode  (1w)
-- 15..18: dpM2CCode  (4w)
-- 19..32: dpP2xCode  (14w, 2x unrolled, alias-free!)
-- 33..33: dpP2RChk   (1w)
-- 34..41: dpP2Rem    (8w)
-- 42..44: dpEndChk   (3w)
-- 45..49: dpM3ACode  (5w)
-- 50..50: dpM3BCode  (1w)
-- 51..52: dpM3CCode  (2w)
-- 53..61: dpP3Code   (9w)
-- 62..62: dpP3Done   (1w)
-- 63..65: dpP4Init   (3w)
-- 66..74: dpP4Code   (9w)
-- 75..78: dpRetCode  (4w)
-- 79:     jalr zero, ra, 0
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
  -- 1. Init (6 words)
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
  -- 2. Phase 1 (6 * Ww steps)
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
  -- 3. Compute m2 = min S L (2 or 3 steps) + setup end2 / t6 + branch to p2_2x or p2_rem (4 steps)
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
  -- 4. dpM2CCode (4 steps): t3 = dst + 8*m2, t6 = t3 - 8, bgeu a1, t6, dp_p2_rem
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
  -- 5. Phase 2 (2x loop + optional odd remainder)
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
  -- 5b. Remainder check (1 step) + optional 1 word (8 steps)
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
  -- Combine Phases 1 + 2 up to u7 (pc + W 168)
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
  -- 6. End check (3 steps): a7 = dst + 8*S; beq a1, a7, dp_ret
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
    -- Merge Phase 1+2+3 up to u10 (pc + W 248)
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
    -- dpP3Done (1 step): beq a1, a7, dp_ret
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
  -- 1. Head (5 words) -> fill1 ((W0-1)/2 + 2 ones) -> mid (2 words) -> ramp (W0 words) -> setup (3 words)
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
  -- 2. Loop `cnt` iterations of `ch_loop` (calling `dpRow` at `pcR`!)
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
      -- chIterPre (4 words): a5 = (a4 + a2 - 1) >> 1 + 1 = chainSpan W0 (3 + j)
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
      -- jal ra, dpRow (word 22 of dpChainCode = 0xe69ff0ef, offset = -408 = -320 - 88!)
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
      -- chIterPost (2 words): addi s2, s2, -1; bne s2, zero, ch_loop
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
  -- Final return: jalr zero, s3 (x19), 0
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
private abbrev vfEntryCode : List (BitVec 32) := [0x0d9010ef#32]
private abbrev fg0Code : List (BitVec 32) := vfFoldGlueCode.take 7
private abbrev fg1Code : List (BitVec 32) := (vfFoldGlueCode.drop 8).take 2
private abbrev vm0Code : List (BitVec 32) := vfMainCode.take 5
private abbrev vm1Code : List (BitVec 32) := (vfMainCode.drop 6).take 3
private abbrev vm2Code : List (BitVec 32) := (vfMainCode.drop 10).take 5
def vfFoldGlueCode2 : List (BitVec 32) := [
  0x20c10113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0x014000ef#32, 0x03500613#32, 0x00600693#32,
  0x008000ef#32, 0x24c0006f#32]
def rleNibbleHeadCode : List (BitVec 32) := [
  0x00800613#32, 0x00000893#32, 0x00000693#32, 0x40d602b3#32, 0x00600713#32, 0x00e2d463#32, 0x00028713#32, 0xff828793#32, 0x0007d463#32, 0x00000793#32,
  0x40e28333#32, 0x00831313#32, 0x00d36333#32, 0x01071393#32, 0x00736333#32, 0x00054e03#32, 0x5c90006f#32]
def rleNibbleRestCode : List (BitVec 32) := [
  0x011e5e33#32, 0x00fe7e13#32, 0x004e0e13#32, 0x0048c893#32, 0x00089463#32, 0x00150513#32, 0x0065a023#32, 0x00458593#32, 0xfffe0e13#32, 0xfe0e1ae3#32,
  0xfff70713#32, 0x9ef75a63#32, 0x00168693#32, 0x00900393#32, 0x9c769663#32, 0x00160613#32, 0x00a00393#32, 0x9a761e63#32, 0x00008067#32]
def vfHandoffCode2 : List (BitVec 32) := vfFoldGlueCode2 ++ FoldGen.tabCode ++ rleNibbleHeadCode
theorem vfHandoffCode2_len : vfHandoffCode2.length = 57 := rfl
def vfMainA2 : List (BitVec 32) := [
  0x01000537#32, 0xcb050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x181000ef#32, 0x00ff25b7#32, 0x56858593#32, 0x00600613#32, 0x171000ef#32,
  0xf90fe06f#32]
def vfMainB2 : List (BitVec 32) := [
  0x2c650513#32, 0x00fea5b7#32, 0xcc058593#32, 0x664010ef#32, 0x394020ef#32, 0x5ad0106f#32, 0x00000013#32, 0x00000013#32]
def vfTailHeadCode : List (BitVec 32) := [
  0x01000737#32, 0xe7070713#32, 0x02070793#32, 0x07070813#32, 0x03600293#32, 0x02429293#32, 0x0054b023#32, 0x01048493#32, 0x09048513#32, 0x0007e283#32,
  0x0054b023#32, 0x00478793#32, 0x01048493#32, 0xfea498e3#32, 0xf804b283#32, 0x20048513#32, 0x0054b023#32, 0x01048493#32, 0xfea49ce3#32, 0x0007e283#32,
  0x0054b023#32, 0x0047e283#32, 0x0054b823#32, 0x02048493#32, 0x00000693#32, 0x10048513#32, 0x00000293#32, 0x00000313#32, 0x00084383#32, 0x00180813#32,
  0x07f3f593#32, 0x5340006f#32]
def vfTailRestCode : List (BitVec 32) := [
  0x006595b3#32, 0x00b2e2b3#32, 0x00730313#32, 0x0803f393#32, 0xaa0398e3#32, 0x0054b023#32, 0x00848493#32, 0xa8a49ee3#32, 0x04069463#32, 0xf0048593#32,
  0x08048513#32, 0x0005b283#32, 0x0054b023#32, 0x00858593#32, 0x00848493#32, 0xfea498e3#32, 0x01300293#32, 0xf854b823#32, 0x00100293#32, 0xfa54bc23#32,
  0xff04b283#32, 0x56028293#32, 0xfe54b823#32, 0x00100693#32, 0x0c048513#32, 0xa55ff06f#32, 0x08848513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32,
  0x00073283#32, 0x0054b023#32, 0x00873283#32, 0x0054b423#32, 0x01073283#32, 0x00300313#32, 0x03831313#32, 0x01048493#32, 0x06048513#32, 0x0054b023#32,
  0x006282b3#32, 0x00848493#32, 0xfea49ae3#32, 0x01873283#32, 0x0054b023#32, 0x00848493#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32,
  0xc41ff06f#32]
def vfBootExtCode2 : List (BitVec 32) :=
  vfExitCode ++ bootDpSub ++ rleNibbleRestCode ++ vfTailRestCode
theorem vfBootExtCode2_len : vfBootExtCode2.length = 241 := by
  simp only [vfBootExtCode2, List.length_append, bootDpSub_len]; rfl
def cwCode2 : List (BitVec 32) :=
  [0x01000437#32, 0xd0040413#32] ++ RankBoot.CwGen.code.drop 2
def vfHoleCode2 : List (BitVec 32) := cwCode2 ++ vfTailHeadCode ++ [0x2380006f#32]
theorem cwCode2_len : cwCode2.length = 85 := by
  simp only [cwCode2, List.length_append, List.length_drop, RankBoot.CwGen.code_len]; rfl
def poolRleNibbleBytes : List Byte := [
  0x13#8, 0x00#8, 0x11#8, 0x54#8, 0x22#8, 0x22#8, 0x22#8, 0x34#8, 0x22#8, 0x22#8, 0x22#8, 0x22#8, 0x22#8, 0x22#8, 0x22#8, 0x22#8,
  0x22#8, 0x22#8, 0x22#8, 0x22#8, 0x42#8, 0x22#8, 0x32#8, 0x64#8, 0x12#8, 0x11#8, 0x31#8, 0x26#8, 0x00#8, 0x00#8, 0x31#8, 0x13#8,
  0x00#8, 0x00#8, 0x22#8, 0x00#8, 0x00#8, 0x21#8, 0x00#8, 0x10#8, 0x02#8, 0x20#8, 0x13#8, 0x32#8, 0x03#8]
def vfRndPacked : List Byte := [
  0x04#8, 0x06#8, 0x08#8, 0x08#8, 0x04#8, 0x00#8, 0x00#8, 0x01#8, 0x06#8, 0x06#8, 0x07#8, 0x05#8, 0x04#8, 0x00#8, 0x00#8, 0x05#8,
  0x08#8, 0x08#8, 0x06#8, 0x00#8, 0x03#8, 0x00#8, 0x00#8, 0x09#8, 0x09#8, 0x0c#8, 0x11#8, 0x00#8, 0x03#8, 0x00#8, 0x00#8, 0x2d#8]
def vfDivPacked : List Byte := [
  0xdf#8, 0x2b#8, 0x04#8, 0x00#8, 0x61#8, 0x37#8, 0xcc#8, 0x13#8, 0xad#8, 0xa4#8, 0xf5#8, 0x03#8, 0xcb#8, 0x67#8, 0x99#8, 0x06#8,
  0xe5#8, 0x14#8, 0xfd#8, 0x62#8, 0x99#8, 0x22#8, 0x33#8, 0x02#8, 0x61#8, 0x37#8, 0xcc#8, 0x13#8, 0x3f#8, 0x5e#8, 0xe8#8, 0x6a#8,
  0xe5#8, 0x14#8, 0xfd#8, 0x62#8, 0x5c#8, 0xe0#8, 0x0f#8, 0x05#8, 0x00#8, 0x16#8, 0xe0#8, 0x09#8]
def vfInfoPacked : List Byte := [
  0x09#8, 0x80#8, 0x04#8, 0x00#8, 0x15#8, 0x36#8, 0xbb#8, 0x03#8, 0xe0#8, 0xef#8, 0x02#8, 0x0c#8, 0xa0#8, 0xf3#8, 0xb7#8, 0xe5#8,
  0x15#8, 0xbd#8, 0xb8#8, 0x9a#8, 0xeb#8, 0x80#8, 0xf3#8, 0xf3#8, 0xd3#8, 0x05#8, 0xa6#8, 0x90#8, 0xfc#8, 0xde#8, 0xc1#8, 0xfe#8,
  0x2e#8, 0x96#8, 0xb5#8, 0xfa#8, 0xd5#8, 0xa1#8, 0x8a#8, 0xd2#8, 0xab#8, 0xae#8, 0x01#8, 0x90#8, 0x83#8, 0xff#8, 0x07#8, 0x80#8,
  0x04#8, 0xe0#8, 0x4b#8, 0x88#8, 0x83#8, 0xff#8, 0x87#8, 0x80#8, 0xf6#8, 0xec#8, 0xff#8, 0x35#8, 0x0a#8, 0xe0#8, 0x07#8, 0x09#8,
  0x16#8, 0x2b#8, 0x8e#8, 0x03#8, 0xb7#8, 0xbb#8, 0x03#8, 0x02#8, 0xb5#8, 0x98#8, 0xbd#8, 0xa3#8, 0x1a#8, 0x87#8, 0x80#8, 0xb9#8,
  0xe8#8, 0xff#8, 0x9e#8, 0xeb#8, 0xa5#8, 0xb9#8, 0x01#8, 0xc4#8, 0xcc#8, 0xc7#8, 0xe8#8, 0x81#8, 0xfc#8, 0x26#8, 0xf4#8, 0xbd#8,
  0xff#8, 0x9c#8, 0x8b#8, 0x9b#8, 0x86#8, 0x9c#8, 0xd2#8, 0x01#8, 0xb8#8, 0x83#8, 0xfe#8, 0x87#8, 0x80#8, 0xe2#8, 0x04#8, 0xc0#8,
  0x07#8, 0x80#8, 0x51#8, 0xa0#8, 0xf6#8, 0xfd#8, 0x87#8, 0x80#8, 0xd6#8, 0xdb#8, 0xff#8, 0x2a#8, 0x09#8, 0x9c#8, 0x03#8, 0x1c#8,
  0x16#8, 0x2b#8, 0x8e#8, 0x03#8, 0xe3#8, 0xae#8, 0x03#8, 0x00#8, 0xf9#8, 0xa0#8, 0xbd#8, 0xc3#8, 0x19#8, 0x91#8, 0xe9#8, 0xf7#8,
  0x92#8, 0x98#8, 0xb1#8, 0xc0#8, 0xa6#8, 0xbb#8, 0x01#8, 0xcf#8, 0xe0#8, 0x90#8, 0x84#8, 0xc6#8, 0x8e#8, 0x28#8, 0xec#8, 0x80#8,
  0xdb#8, 0xa2#8, 0xbc#8, 0xcd#8, 0x90#8, 0x9c#8, 0xcc#8, 0x01#8, 0xb0#8, 0xdd#8, 0xfd#8, 0x07#8, 0xb8#8, 0x02#8, 0xe0#8, 0x5b#8,
  0xa0#8, 0xf6#8, 0xfd#8, 0x87#8, 0x80#8, 0xd6#8, 0xdb#8, 0xff#8, 0x2a#8, 0x8d#8, 0xf3#8, 0xe4#8, 0xff#8, 0xff#8, 0x07#8, 0x83#8,
  0xdd#8, 0xa7#8, 0xdd#8, 0xac#8, 0xb4#8, 0xfd#8, 0x3f#8, 0xef#8, 0xf8#8, 0x51#8, 0x81#8, 0xf4#8, 0xbb#8, 0xe0#8, 0xee#8, 0xc1#8,
  0x3e#8, 0x95#8, 0x8c#8, 0x04#8, 0xe5#8, 0x9c#8, 0x8c#8, 0x96#8, 0x33#8, 0xd0#8, 0xfd#8, 0x05#8, 0x95#8, 0x90#8, 0xde#8, 0x88#8,
  0x8b#8, 0x9a#8, 0xf2#8, 0xff#8, 0xff#8, 0x01#8]
theorem poolRleNibbleBytes_len : poolRleNibbleBytes.length = 45 := rfl
theorem vfRndPacked_len : vfRndPacked.length = 32 := rfl
theorem vfDivPacked_len : vfDivPacked.length = 44 := rfl
theorem vfInfoPacked_len : vfInfoPacked.length = 230 := rfl
def vfDiskPacked2 : List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++
  RankBoot.masks ++ RankBoot.CwGen.packet ++ vfRndPacked ++ vfDivPacked ++
  foldDescBytes ++ vfInfoPacked ++ poolRleNibbleBytes
abbrev vfDiskBase2 : Nat := 0xfffcb0
theorem vfDiskPacked2_len : vfDiskPacked2.length = 835 := by
  simp only [vfDiskPacked2, List.length_append,
    PairedDisk.metadata, PairedDisk.literals, PairedDisk.constants, wordsLE_length,
    RankBoot.masks_len, RankBoot.CwGen.packet_len,
    vfRndPacked_len, vfDivPacked_len, foldDescBytes_len,
    vfInfoPacked_len, poolRleNibbleBytes_len]; rfl
def vfDiskTailPacked : List Byte :=
  vfDivPacked ++ foldDescBytes ++ vfInfoPacked ++ poolRleNibbleBytes
theorem vfDiskTailPacked_len : vfDiskTailPacked.length = 355 := by
  simp only [vfDiskTailPacked, List.length_append,
    vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len, poolRleNibbleBytes_len]
private theorem vfDisk2_slices {s : MachineState} (h : DataAt vfDiskPacked2 0xfffcb0 s) :
    DataAt PairedDisk.metadata 0xfffcb0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffcd0 s ∧
    DataAt RankBoot.masks 0xfffd00 s ∧
    DataAt RankBoot.CwGen.packet 0xfffd10 s ∧
    DataAt vfRndPacked 0xfffe70 s ∧
    DataAt vfDiskTailPacked 0xfffe90 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPacked2 = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      (RankBoot.masks ++ (RankBoot.CwGen.packet ++ (vfRndPacked ++ vfDiskTailPacked)))) := by
    simp only [vfDiskPacked2, vfDiskTailPacked, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := split_data (b := 0xfffcd0) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, r2⟩ := split_data (b := 0xfffd00) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  obtain ⟨hmk, r3⟩ := split_data (b := 0xfffd10) r2 (by rw [RankBoot.masks_len]) (by rw [RankBoot.masks_len])
  obtain ⟨hpkt, r4⟩ := split_data (b := 0xfffe70) r3 (by rw [RankBoot.CwGen.packet_len]) (by rw [RankBoot.CwGen.packet_len])
  obtain ⟨hrnd, htail⟩ := split_data (b := 0xfffe90) r4 (by rw [vfRndPacked_len]) (by rw [vfRndPacked_len])
  exact ⟨hmeta, hlc, hmk, hpkt, hrnd, htail⟩
private def bytesToWord32LE (bs : List Byte) : BitVec 32 := (bytesToWordLE bs).truncate 32
private theorem vfTailDisk_byte {s : MachineState} {off : Nat}
    (h : DataAt vfDiskTailPacked 0xfffe90 s) (ho : off < 355) :
    s.getByte (W (0xfffe90 + off)) = vfDiskTailPacked.getD off 0#8 := by
  have hi : 8 * (off / 8) < vfDiskTailPacked.length := by rw [vfDiskTailPacked_len]; omega
  have hw := h (off / 8) hi
  have hal : alignToDword (W (0xfffe90 + off)) = W (0xfffe90 + 8 * (off / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hmod : byteOffset (W (0xfffe90 + off)) = off % 8 := by
    rw [byteOffset_eq, W, bv_ofNat_toNat_of_lt (by omega)]; omega
  unfold MachineState.getByte
  rw [hal, hw, hmod, extractByte_bytesToWordLE _ (off % 8) (by omega)]
  have htake : ((vfDiskTailPacked.drop (8 * (off / 8))).take 8).length =
      min 8 (vfDiskTailPacked.length - 8 * (off / 8)) := by simp
  have hpos : off % 8 < ((vfDiskTailPacked.drop (8 * (off / 8))).take 8).length := by
    rw [htake, vfDiskTailPacked_len]; omega
  rw [List.getElem?_eq_getElem hpos, Option.getD_some,
    List.getD_eq_getElem _ _ (by rw [vfDiskTailPacked_len]; exact ho)]
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega
private theorem vfTailDisk_word32 {s : MachineState} {i : Nat}
    (h : DataAt vfDiskTailPacked 0xfffe90 s) (hi : i < 11) :
    (s.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 =
      (bytesToWord32LE ((vfDivPacked.drop (4 * i)).take 4)).zeroExtend 64 := by
  have hd : 8 * (i / 2) < vfDiskTailPacked.length := by rw [vfDiskTailPacked_len]; omega
  have hw := h (i / 2) hd
  have hal : alignToDword (W (0xfffe90 + 4 * i)) = W (0xfffe90 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hmod : byteOffset (W (0xfffe90 + 4 * i)) = 4 * (i % 2) := by
    rw [byteOffset_eq, W, bv_ofNat_toNat_of_lt (by omega)]; omega
  unfold MachineState.getWord32
  rw [hal, hw, hmod]
  congr 1
  generalize hi' : i = j at hi ⊢
  interval_cases j <;> decide +kernel
private theorem vfTailDisk_half {s : MachineState} {i : Nat}
    (h : DataAt vfDiskTailPacked 0xfffe90 s) (hi : i < 18) :
    (s.getHalfword (W (0xfffebc + 2 * i))).toNat =
      (FoldGen.descOdd ++ FoldGen.descEven).getD i 0 := by
  have hlo : 0xfffebc + 2 * i = 0xfffe90 + 2 * (22 + i) := by omega
  rw [hlo, half_of_dataAt h (by decide) (by rw [vfDiskTailPacked_len]; decide) (22 + i)
    (by rw [vfDiskTailPacked_len]; omega)]
  interval_cases i <;> decide +kernel

private theorem step_ld_reg {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LD rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (ha : a % 8 = 0) (hz : a + 8 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd (s.getMem (W a))).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 8 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LD rd rs off)) =
      some ((s.setReg rd (s.getMem (W a))).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)
private theorem step_sd_reg {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SD rs1 rs2 off))) {a : Nat}
    (addr : s.getReg rs1 + signExtend12 off = W a) (ha : a % 8 = 0) (hz : a + 8 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setMem (W a) (s.getReg rs2)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 8 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (W a) (s.getReg rs2)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)
private theorem step_lbu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LBU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (hz : a + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getByte (W a)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (s.getReg rs + signExtend12 off) 1 = true := by
    rw [addr]; apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have h := Steps.of_lbu hf acc
  rwa [addr] at h
private theorem step_lwu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LWU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (ha : a % 4 = 0) (hz : a + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getWord32 (W a)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (W a) 4 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LWU rd rs off)) =
      some ((s.setReg rd ((s.getWord32 (W a)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, execInstrBr]
  exact Steps.step hf step (Steps.refl _)

/-! ### 7a. `poolRleNibble_run` (3,519 steps, split `0x2978` + `0x3780`) -/
abbrev poolRleNibbleSteps : Nat := 3519
private abbrev rleNInitCode  : List (BitVec 32) := rleNibbleHeadCode.take 3
private abbrev rleND0Code    : List (BitVec 32) := (rleNibbleHeadCode.drop 3).take 3
private abbrev rleND1Code    : List (BitVec 32) := (rleNibbleHeadCode.drop 7).take 2
private abbrev rleNCWordCode : List (BitVec 32) := (rleNibbleHeadCode.drop 10).take 5
private abbrev rleNNibCode   : List (BitVec 32) := rleNibbleRestCode.take 5
private abbrev rleNStepCode  : List (BitVec 32) := (rleNibbleRestCode.drop 7).take 3
private abbrev rleNCEndCode  : List (BitVec 32) := (rleNibbleRestCode.drop 10).take 2
private abbrev rleNDEndCode  : List (BitVec 32) := (rleNibbleRestCode.drop 12).take 3
private abbrev rleNMEndCode  : List (BitVec 32) := (rleNibbleRestCode.drop 15).take 3
shrincs_block rleNInitBlk  := symRun {} rleNInitCode  0x2978#64 3
shrincs_block rleND0Blk    := symRun {} rleND0Code    0x2984#64 3
shrincs_block rleND1Blk    := symRun {} rleND1Code    0x2994#64 2
shrincs_block rleNCWordBlk := symRun {} rleNCWordCode 0x29a0#64 5
shrincs_block rleNNibBlk   := symRun {} rleNNibCode   0x3780#64 5
shrincs_block rleNStepBlk  := symRun {} rleNStepCode  0x379c#64 3
shrincs_block rleNCEndBlk  := symRun {} rleNCEndCode  0x37a8#64 2
shrincs_block rleNDEndBlk  := symRun {} rleNDEndCode  0x37b0#64 3
shrincs_block rleNMEndBlk  := symRun {} rleNMEndCode  0x37bc#64 3

private theorem rleN_word_arith {m d c : Nat} (hd : d ≤ 8) (hc : c ≤ 6) (hdm : d + c ≤ m) (hm : m ≤ 9) :
    (((W (m - d) - W c) <<< ((8#64 : Word).toNat % 64)) ||| W d) |||
      (W c <<< ((16#64 : Word).toNat % 64)) =
      W (((m - d - c) * 256) + d + c * 65536) := by
  have hsub : W (m - d) - W c = W (m - d - c) := W_sub (by omega)
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    show (8#64 : Word).toNat % 64 = 8 from rfl,
    show (16#64 : Word).toNat % 64 = 16 from rfl,
    W, W, W, W,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e1 : ((m - d - c) * 2 ^ 8) ||| d = (m - d - c) * 256 + d := by
    rw [Nat.or_comm, show (m - d - c) * 2 ^ 8 = (m - d - c) <<< 8 by rw [Nat.shiftLeft_eq],
      nat_lor_eq_add_of_shift (by omega)]
    rw [show 2 ^ 8 = 256 from rfl]; omega
  rw [e1, show c * 2 ^ 16 = c <<< 16 by rw [Nat.shiftLeft_eq],
    nat_lor_eq_add_of_shift (by omega)]
  rw [show 2 ^ 16 = 65536 from rfl, Nat.add_comm]

private def rleNibbleRun (i : Nat) : Nat :=
  ((poolRleNibbleBytes.getD (i / 2) 0#8).toNat >>> (4 * (i % 2))) % 16 + 4
private def rleNibbleTriples : List (Nat × Nat × Nat) :=
  ([8, 9]).flatMap fun m =>
    (List.range 9).flatMap fun d =>
      let s := m - d
      let chi := min 6 s
      let clo := if 8 ≤ s then s - 8 else 0
      (List.range (chi + 1 - clo)).map fun k => (m, d, chi - k)
private theorem rleNibble_matches_poolRleHws :
    ∀ i < 89,
      let (m, d, c) := rleNibbleTriples.getD i (0, 0, 0)
      (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) = poolRleHws.getD i 0 := by
  decide +kernel
private theorem rleNibble_cnt_bounds :
    ∀ i < 89, 4 ≤ rleNibbleRun i ∧ rleNibbleRun i < 16 := by decide +kernel
private theorem rleNibble_expand_eq :
    (List.range 89).flatMap (fun i =>
      let (m, d, c) := rleNibbleTriples.getD i (0, 0, 0)
      List.replicate (rleNibbleRun i) ((m - d - c) * 256 + d + c * 65536)) =
    rleExpand poolRleHws := by
  have hlen : poolRleHws.length = 89 := by decide
  unfold rleExpand
  have hmap : poolRleHws = (List.range 89).map (fun i => poolRleHws.getD i 0) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem _ _ hi1, List.getElem?_eq_getElem hi1]
  rw [hmap, List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have hi' : i < 89 := List.mem_range.mp hi
  have hmatch := rleNibble_matches_poolRleHws i hi'
  have ⟨_, hcnt16⟩ := rleNibble_cnt_bounds i hi'
  set t := rleNibbleTriples.getD i (0, 0, 0)
  have hbnd : t.1 ≤ 9 ∧ t.2.1 ≤ 8 ∧ t.2.2 ≤ 6 ∧ t.2.1 + t.2.2 ≤ t.1 := by
    dsimp only [t]; interval_cases i <;> decide
  rcases t with ⟨m, d, c⟩
  dsimp only at hmatch hbnd ⊢
  rcases hbnd with ⟨hm, hd, hc, hdm⟩
  rw [← hmatch]
  dsimp only [rleCnt, rleWord]
  have h1 : rleNibbleRun i = (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) / 4096 % 16 := by
    have he : rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d =
        (c * 256 + (m - d - c) * 16 + d) + rleNibbleRun i * 4096 := by omega
    rw [he, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (m - d - c) * 256 + d + c * 65536 =
      (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) % 16 +
      256 * ((rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) / 16 % 16) +
      65536 * ((rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) / 256 % 16) := by
    have hm0 : (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) % 16 = d := by
      have he : rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d =
          d + (rleNibbleRun i * 256 + c * 16 + (m - d - c)) * 16 := by omega
      rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm1 : (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) / 16 % 16 = m - d - c := by
      have he : rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d =
          d + (rleNibbleRun i * 256 + c * 16 + (m - d - c)) * 16 := by omega
      rw [he, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have he2 : rleNibbleRun i * 256 + c * 16 + (m - d - c) =
          (m - d - c) + (rleNibbleRun i * 16 + c) * 16 := by omega
      rw [he2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d) / 256 % 16 = c := by
      have he : rleNibbleRun i * 4096 + c * 256 + (m - d - c) * 16 + d =
          ((m - d - c) * 16 + d) + (rleNibbleRun i * 16 + c) * 256 := by omega
      rw [he, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have he2 : rleNibbleRun i * 16 + c = c + rleNibbleRun i * 16 := by omega
      rw [he2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm0, hm1, hm2]; omega
  exact congrArg₂ List.replicate h1 h2

private theorem rleNibble_inner_run {im : Image} (hcR : CodeAt im 0x3780#64 rleNibbleRestCode) :
    ∀ (cnt dst v : Nat) (s : MachineState), 1 ≤ cnt → cnt < 20 → v < 2 ^ 32 →
      s.pc = 0x3798#64 →
      s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x28 = W cnt →
      dst % 4 = 0 → dst + 4 * cnt ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * cnt) (4 * cnt) t ∧ t.pc = 0x37a8#64 ∧
        RegsPreserved [.x28, .x11] s t ∧ t.getReg .x11 = W (dst + 4 * cnt) ∧
        Wrote s t dst (List.replicate cnt v) := by
  have hm := mem24
  intro cnt
  induction cnt with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro dst v s _ hlt hv hpc h11 h6 h28 hd4 hdz
    have hfW : fetch im s = some (.base (.SW .x11 .x6 0#12)) := by
      rw [CodeAt.fetch_at hcR 6 0x0065a023#32 rfl s hpc]; rfl
    have hrW := step_sw hfW (p := dst) (v := v) (by rw [h11]; exact BitVec.add_zero _) h6 hd4 (by omega)
    let u := (s.setWord32 (W dst) (BitVec.ofNat 32 v)).setPC (s.pc + 4)
    have hupc : u.pc = 0x379c#64 := by show s.pc + 4 = _; rw [hpc]; decide
    have huw : Wrote s u dst [v] :=
      (Wrote.one s hd4 (by omega) hv).congr (fun _ => MachineState.getMem_setPC)
    have hcS : CodeAt im 0x379c#64 rleNStepCode := code_slice hcR 7 3 (by decide) (by decide) (by decide)
    let v1 := rleNStepBlk.res.toState u
    have hrS : Steps im u 3 3 v1 := symRun_sound rleNStepBlk hcS u hupc trivial
    have hv1_mem : ∀ q, v1.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
    have hv1_pres : RegsPreserved [.x28, .x11] s v1 := fun r hr =>
      (SymState.regsPreserved rfl u _ r hr).trans (by simp only [u, MachineState.getReg_setPC, FoldGen.getReg_setWord32])
    have hv1_11 : v1.getReg .x11 = W (dst + 4) := by
      simp only [v1, Result.toState_getReg, rleNStepBlk.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h11]
      rw [show (4#64 : Word) = W 4 from rfl]; exact W_add dst 4
    have hv1_28 : v1.getReg .x28 = W k := by
      simp only [v1, Result.toState_getReg, rleNStepBlk.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h28]
      exact W_sub1 (by omega) (by omega)
    have hv1_pc : v1.pc = if k = 0 then 0x37a8#64 else 0x3798#64 := by
      simp only [v1, Result.toState_pc, rleNStepBlk.res, E.eval, BinOp.eval, CmpOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h28]
      rw [W_sub1 (by omega) (by omega), show k + 1 - 1 = k by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
      by_cases hk0 : k = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hk0]
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hk0]
    cases k with
    | zero =>
      rw [if_pos rfl] at hv1_pc
      exact ⟨v1, Steps.of_eq (hrW.trans hrS) (by omega) (by omega), hv1_pc, hv1_pres, hv1_11,
        huw.congr hv1_mem⟩
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hv1_pc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw⟩ :=
        ih (dst + 4) v v1 (by omega) (by omega) hv hv1_pc hv1_11
          ((hv1_pres .x6 (by decide)).trans h6) hv1_28 (by omega) (by omega)
      refine ⟨t, Steps.of_eq ((hrW.trans hrS).trans hrt) (by omega) (by omega), htpc,
        hv1_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_⟩
      have ha := (huw.congr hv1_mem).append (by simpa only [List.length_singleton, Nat.mul_one] using htw)
        hd4 (by simp only [List.length_singleton, List.length_replicate]; omega)
      rw [List.replicate_succ]; exact ha

private def rleNibbleCLoopData (idx m d c clo : Nat) : List Nat × Nat :=
  let rec go (k : Nat) (curIdx curC : Nat) : List Nat × Nat :=
    match k with
    | 0 => ([], 0)
    | k' + 1 =>
      let cnt := rleNibbleRun curIdx
      let w := (m - d - curC) * 256 + d + curC * 65536
      let rest := go k' (curIdx + 1) (curC - 1)
      let extra := if curIdx % 2 = 1 then 1 else 0
      (List.replicate cnt w ++ rest.1, (7 + 5 + extra + 4 * cnt + 2) + rest.2)
  go (c + 1 - clo) idx c

private theorem rleNibble_c_run {im : Image}
    (hcH : CodeAt im 0x2978#64 rleNibbleHeadCode)
    (hcR : CodeAt im 0x3780#64 rleNibbleRestCode) :
    ∀ (k idx m d c clo dst : Nat) (s : MachineState),
      1 ≤ k → c + 1 - clo = k → clo ≤ c → c ≤ 6 → d ≤ 8 → d + c ≤ m → m ≤ 9 →
      idx + k ≤ 89 →
      dst % 4 = 0 → dst + 4 * (rleNibbleCLoopData.go m d k idx c).1.length ≤ 0xfea4c0 →
      DataAt vfDiskTailPacked 0xfffe90 s →
      s.pc = 0x29a0#64 →
      s.getReg .x10 = W (0xffffc6 + idx / 2) →
      s.getReg .x17 = W (4 * (idx % 2)) →
      s.getReg .x11 = W dst →
      s.getReg .x12 = W m → s.getReg .x13 = W d →
      s.getReg .x14 = W c → s.getReg .x15 = W clo → s.getReg .x5 = W (m - d) →
      ∃ t, Steps im s (rleNibbleCLoopData.go m d k idx c).2
          (rleNibbleCLoopData.go m d k idx c).2 t ∧
        t.pc = 0x37b0#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x17, .x28] s t ∧
        t.getReg .x10 = W (0xffffc6 + (idx + k) / 2) ∧
        t.getReg .x17 = W (4 * ((idx + k) % 2)) ∧
        t.getReg .x11 = W (dst + 4 * (rleNibbleCLoopData.go m d k idx c).1.length) ∧
        Wrote s t dst (rleNibbleCLoopData.go m d k idx c).1 := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ k' ih =>
    intro idx m d c clo dst s _ hkeq hclo hc6 hd8 hdm hm9 hidx89 hd4 hdz hdisk hpc h10 h17 h11 h12 h13 h14 h15 h5
    let cnt := rleNibbleRun idx
    let w := (m - d - c) * 256 + d + c * 65536
    have ⟨hcnt4, hcnt20⟩ := rleNibble_cnt_bounds idx (by omega)
    have hw_lt : w < 2 ^ 32 := by omega
    have hstep_unfold : rleNibbleCLoopData.go m d (k' + 1) idx c =
        (List.replicate cnt w ++ (rleNibbleCLoopData.go m d k' (idx + 1) (c - 1)).1,
         (7 + 5 + (if idx % 2 = 1 then 1 else 0) + 4 * cnt + 2) +
           (rleNibbleCLoopData.go m d k' (idx + 1) (c - 1)).2) := rfl
    rw [hstep_unfold] at hdz ⊢
    -- head[10..15]: rleNCWordBlk
    let u1 := rleNCWordBlk.res.toState s
    have hr1 : Steps im s 5 5 u1 := symRun_sound rleNCWordBlk (code_slice hcH 10 5 (by decide) (by decide) (by decide)) s hpc trivial
    have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_p : RegsPreserved [.x6, .x7] s u1 := SymState.regsPreserved rfl s _
    have hu1_6 : u1.getReg .x6 = W w := by
      simp only [u1, Result.toState_getReg, rleNCWordBlk.res, RegFile.get, E.eval, BinOp.eval, h5, h13, h14]
      exact rleN_word_arith hd8 hc6 hdm hm9
    -- head[15]: lbu x28, 0(x10)
    have hfL : fetch im u1 = some (.base (.LBU .x28 .x10 0#12)) := by
      rw [CodeAt.fetch_at hcH 15 0x00054e03#32 rfl u1 rfl]; rfl
    have hrL := step_lbu hfL (a := 0xffffc6 + idx / 2)
      (by rw [(hu1_p .x10 (by decide)).trans h10]; exact BitVec.add_zero _) (by omega)
    let u2 := (u1.setReg .x28 ((u1.getByte (W (0xffffc6 + idx / 2))).zeroExtend 64)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = 0x29b8#64 := by
      have hu1_pc : u1.pc = 0x29b4#64 := rfl
      show u1.pc + 4 = _; rw [hu1_pc]; decide
    have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => hu1_m q
    have hu2_28 : u2.getReg .x28 = ((s.getByte (W (0xffffc6 + idx / 2))).zeroExtend 64) := by
      show ((u1.getByte (W (0xffffc6 + idx / 2))).zeroExtend 64) = _
      simp only [MachineState.getByte, hu1_m]
    -- head[16]: jal x0, 0x3780
    have hfJ : fetch im u2 = some (.base (.JAL .x0 3528#21)) := by
      rw [CodeAt.fetch_at hcH 16 0x5c90006f#32 rfl u2 hu2_pc]; rfl
    have hrJ := step_jal hfJ
    let u3 := (u2.setReg .x0 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 3528#21)
    have hu3_pc : u3.pc = 0x3780#64 := jal_pc_eq 0x29b8#64 hu2_pc (by decide)
    have hu3_m : ∀ q, u3.getMem q = s.getMem q := fun q => (jal_getMem).trans (hu2_m q)
    have hu3_p : RegsPreserved [.x6, .x7, .x28] s u3 := fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by simpa using hr
      by_cases h0 : r = .x0
      · subst h0; rfl
      · exact (jal_getReg_ne h0).trans ((MachineState.getReg_setPC).trans
          ((MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.symm).trans (hu1_p r (by simp [hne]))))
    -- rest[0..5]: rleNNibBlk
    let u4 := rleNNibBlk.res.toState u3
    have hrN : Steps im u3 5 5 u4 := symRun_sound rleNNibBlk (code_slice hcR 0 5 (by decide) (by decide) (by decide)) u3 hu3_pc trivial
    have hu4_m : ∀ q, u4.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u3 _ q).trans (hu3_m q)
    have hu4_p : RegsPreserved [.x17, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu3_28 : u3.getReg .x28 = ((s.getByte (W (0xffffc6 + idx / 2))).zeroExtend 64) :=
      (jal_getReg_ne (by decide)).trans hu2_28
    have hu3_17 : u3.getReg .x17 = W (4 * (idx % 2)) := (hu3_p .x17 (by decide)).trans h17
    have hu4_28 : u4.getReg .x28 = W cnt := by
      simp only [u4, Result.toState_getReg, rleNNibBlk.res, RegFile.get, E.eval, BinOp.eval, hu3_28, hu3_17]
      have hb : s.getByte (W (0xffffc6 + idx / 2)) = vfDiskTailPacked.getD (310 + idx / 2) 0#8 := by
        rw [show 0xffffc6 + idx / 2 = 0xfffe90 + (310 + idx / 2) by omega]
        exact vfTailDisk_byte hdisk (by omega)
      have hb2 : vfDiskTailPacked.getD (310 + idx / 2) 0#8 = poolRleNibbleBytes.getD (idx / 2) 0#8 := by
        simp only [vfDiskTailPacked]
        have : (vfDivPacked ++ foldDescBytes ++ vfInfoPacked).length = 310 := by
          simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len]
        rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem _ _ (by simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len, poolRleNibbleBytes_len]; omega),
          List.getD_eq_getElem _ _ (by simp [poolRleNibbleBytes_len]; omega)]
        rw [List.getElem_append_right (by simp [vfDivPacked_len]; omega)]
        rw [List.getElem_append_right (by simp [vfDivPacked_len, foldDescBytes_len]; omega)]
        rw [List.getElem_append_right (by simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len]; omega)]
        congr 1; simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len]; omega
      rw [hb, hb2]
      apply BitVec.eq_of_toNat_eq
      change ((((poolRleNibbleBytes.getD (idx / 2) 0#8).zeroExtend 64) >>> ((W (4 * (idx % 2))).toNat % 64) &&& 15#64) + 4#64).toNat = (W cnt).toNat
      have hs : (W (4 * (idx % 2))).toNat % 64 = 4 * (idx % 2) := by
        rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hs, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        BitVec.zeroExtend, BitVec.toNat_setWidth,
        show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      change ((((poolRleNibbleBytes.getD (idx / 2) 0#8).toNat % 2 ^ 64) / 2 ^ (4 * (idx % 2))) % 16 + 4) % 2 ^ 64 = _
      have hlt8 : (poolRleNibbleBytes.getD (idx / 2) 0#8).toNat < 256 := BitVec.isLt _
      rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), ← Nat.shiftRight_eq_div_pow]
      dsimp only [cnt, rleNibbleRun]
      have hcnt_lt : (poolRleNibbleBytes.getD (idx / 2) 0#8).toNat >>> (4 * (idx % 2)) % 16 + 4 < 2 ^ 64 := by
        have := rleNibble_cnt_bounds idx (by omega); dsimp only [rleNibbleRun] at this; omega
      rw [W, bv_ofNat_toNat_of_lt hcnt_lt]
      have hlt64 : (poolRleNibbleBytes.getD (idx / 2) 0#8).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
    have hxor : (W (4 * (idx % 2)) ^^^ 4#64) = W (if idx % 2 = 1 then 0 else 4) := by
      rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hu4_17 : u4.getReg .x17 = W (4 * ((idx + 1) % 2)) := by
      simp only [u4, Result.toState_getReg, rleNNibBlk.res, RegFile.get, E.eval, BinOp.eval, hu3_17, hxor]
      rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
      · rw [h0, show (idx + 1) % 2 = 1 by omega]; rfl
      · rw [h1, show (idx + 1) % 2 = 0 by omega]; rfl
    -- Optional addi x10, x10, 1 when idx % 2 = 1
    have hu4_branch : ∃ u5, Steps im u4 (if idx % 2 = 1 then 1 else 0) (if idx % 2 = 1 then 1 else 0) u5 ∧
        u5.pc = 0x3798#64 ∧ (∀ q, u5.getMem q = s.getMem q) ∧
        u5.getReg .x10 = W (0xffffc6 + (idx + 1) / 2) ∧
        RegsPreserved [.x10] u4 u5 := by
      have hu3_10 : u3.getReg .x10 = W (0xffffc6 + idx / 2) := (hu3_p .x10 (by decide)).trans h10
      rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
      · have hne : (u3.getReg .x17 ^^^ 4#64 != 0#64) = true := by rw [hu3_17, h0]; decide
        have hpc4 : u4.pc = 0x3798#64 := by
          simp only [u4, Result.toState_pc, rleNNibBlk.res, E.eval, BinOp.eval, CmpOp.eval, hne, if_true]
        refine ⟨u4, by rw [if_neg (by omega)]; exact Steps.refl _, hpc4, hu4_m,
          by rw [(hu4_p .x10 (by decide)).trans hu3_10]; congr 1; omega, fun _ _ => rfl⟩
      · have heq0 : (u3.getReg .x17 ^^^ 4#64 != 0#64) = false := by rw [hu3_17, h1]; decide
        have hpc4 : u4.pc = 0x3794#64 := by
          simp only [u4, Result.toState_pc, rleNNibBlk.res, E.eval, BinOp.eval, CmpOp.eval, heq0]; decide
        have hfA : fetch im u4 = some (.base (.ADDI .x10 .x10 1#12)) := by
          rw [CodeAt.fetch_at hcR 5 0x00150513#32 rfl u4 hpc4]; rfl
        have hsA : ordinaryStep u4 (.base (.ADDI .x10 .x10 1#12)) =
            some ((u4.setReg .x10 (u4.getReg .x10 + 1#64)).setPC (u4.pc + 4)) := by
          simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
        refine ⟨(u4.setReg .x10 (u4.getReg .x10 + 1#64)).setPC (u4.pc + 4),
          by rw [if_pos h1]; exact Steps.step hfA hsA (Steps.refl _),
          by show u4.pc + 4 = _; rw [hpc4]; decide,
          fun q => hu4_m q,
          by show u4.getReg .x10 + 1#64 = _
             rw [(hu4_p .x10 (by decide)).trans hu3_10, show (1#64 : Word) = W 1 from rfl, W_add]; congr 1; omega,
          fun r hr => (MachineState.getReg_setPC).trans
            (MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by simp [e])))⟩
    obtain ⟨u5, hr5, hu5_pc, hu5_m, hu5_10, hu5_p⟩ := hu4_branch
    -- Inner loop: 4 * cnt steps
    have hu5_11 : u5.getReg .x11 = W dst :=
      (hu5_p .x11 (by decide)).trans ((hu4_p .x11 (by decide)).trans ((hu3_p .x11 (by decide)).trans h11))
    have hu5_6 : u5.getReg .x6 = W w :=
      (hu5_p .x6 (by decide)).trans ((hu4_p .x6 (by decide)).trans ((jal_getReg_ne (by decide)).trans
        ((MachineState.getReg_setPC).trans ((MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans hu1_6))))
    have hu5_28 : u5.getReg .x28 = W cnt := (hu5_p .x28 (by decide)).trans hu4_28
    obtain ⟨u6, hr6, hu6_pc, hu6_p, hu6_11, hu6_w⟩ :=
      rleNibble_inner_run hcR cnt dst w u5 (by omega) (by omega) hw_lt hu5_pc hu5_11 hu5_6 hu5_28 hd4
        (by simp only [List.length_append, List.length_replicate] at hdz; omega)
    -- rest[10..11]: rleNCEndBlk
    have hu6_14 : u6.getReg .x14 = W c :=
      (hu6_p .x14 (by decide)).trans ((hu5_p .x14 (by decide)).trans ((hu4_p .x14 (by decide)).trans ((hu3_p .x14 (by decide)).trans h14)))
    have hu6_15 : u6.getReg .x15 = W clo :=
      (hu6_p .x15 (by decide)).trans ((hu5_p .x15 (by decide)).trans ((hu4_p .x15 (by decide)).trans ((hu3_p .x15 (by decide)).trans h15)))
    let u7 := rleNCEndBlk.res.toState u6
    have hr7 : Steps im u6 2 2 u7 := symRun_sound rleNCEndBlk (code_slice hcR 10 2 (by decide) (by decide) (by decide)) u6 hu6_pc trivial
    have hu7_m : ∀ q, u7.getMem q = u6.getMem q := SymState.memEq_of_nil rfl u6 _
    have hu7_p : RegsPreserved [.x14] u6 u7 := SymState.regsPreserved rfl u6 _
    have hu7_w : Wrote s u7 dst (List.replicate cnt w) :=
      ⟨fun g hg => (FoldGen.w32_congr hu7_m _).trans (hu6_w.cells g hg),
       fun a ha haz ho => ((FoldGen.w32_congr hu7_m _).trans (hu6_w.out a ha haz ho)).trans (FoldGen.w32_congr hu5_m a),
       fun q hq => ((hu7_m q).trans (hu6_w.keys q hq)).trans (hu5_m q)⟩
    have hu7_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x17, .x28] s u7 := by
      intro r hr
      have hr' : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x17 ∧ r ≠ .x28 := by
        simpa using hr
      exact (hu7_p r (by simp [hr'])).trans ((hu6_p r (by simp [hr'])).trans ((hu5_p r (by simp [hr'])).trans
        ((hu4_p r (by simp [hr'])).trans (hu3_p r (by simp [hr'])))))
    have hu7_10 : u7.getReg .x10 = W (0xffffc6 + (idx + 1) / 2) :=
      (hu7_p .x10 (by decide)).trans ((hu6_p .x10 (by decide)).trans hu5_10)
    have hu7_17 : u7.getReg .x17 = W (4 * ((idx + 1) % 2)) :=
      (hu7_p .x17 (by decide)).trans ((hu6_p .x17 (by decide)).trans ((hu5_p .x17 (by decide)).trans hu4_17))
    have hu7_11 : u7.getReg .x11 = W (dst + 4 * cnt) := (hu7_p .x11 (by decide)).trans hu6_11
    have hstep1 : Steps im s (7 + 5 + (if idx % 2 = 1 then 1 else 0) + 4 * cnt + 2)
        (7 + 5 + (if idx % 2 = 1 then 1 else 0) + 4 * cnt + 2) u7 :=
      Steps.of_eq ((((((hr1.trans hrL).trans hrJ).trans hrN).trans hr5).trans hr6).trans hr7) (by omega) (by omega)
    cases k' with
    | zero =>
      have hce : c = clo := by omega
      have hpc7 : u7.pc = 0x37b0#64 := by
        simp only [u7, Result.toState_pc, rleNCEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu6_14, hu6_15, hce]
        cases clo with
        | zero => decide
        | succ clo' =>
          have hs : (W (clo' + 1) + 18446744073709551615#64).slt (W (clo' + 1)) = true := by
            rw [W_sub1 (by omega) (by omega), W_slt_iff (by omega) (by omega)]; exact decide_eq_true (by omega)
          rw [hs]; decide
      refine ⟨u7, by simpa [rleNibbleCLoopData.go] using hstep1, hpc7, hu7_pres,
        by simpa using hu7_10, by simpa using hu7_17,
        by simpa [rleNibbleCLoopData.go] using hu7_11,
        by simpa [rleNibbleCLoopData.go] using hu7_w⟩
    | succ k'' =>
      have hgt : clo < c := by omega
      have hpc7 : u7.pc = 0x29a0#64 := by
        simp only [u7, Result.toState_pc, rleNCEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu6_14, hu6_15]
        rw [W_sub1 (by omega) (by omega), W_slt_iff (by omega) (by omega)]
        rw [decide_eq_false (by omega)]; decide
      have hu7_14 : u7.getReg .x14 = W (c - 1) := by
        simp only [u7, Result.toState_getReg, rleNCEndBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_14]
        exact W_sub1 (by omega) (by omega)
      have hdz_cnt : dst + 4 * cnt ≤ 0xfea4c0 := by
        simp only [List.length_append, List.length_replicate] at hdz; omega
      have hdisk7 : DataAt vfDiskTailPacked 0xfffe90 u7 :=
        keep_data hdisk (fun a lo hi => (hu7_m a).trans ((hu6_w.keys a (Or.inr (by rw [List.length_replicate]; omega))).trans (hu5_m a)))
          (by rw [vfDiskTailPacked_len]; decide)
      obtain ⟨t, hrt, htpc, htpres, ht10, ht17, ht11, htw⟩ :=
        ih (idx + 1) m d (c - 1) clo (dst + 4 * cnt) u7 (by omega) (by omega) (by omega) (by omega)
          hd8 (by omega) hm9 (by omega) (by omega)
          (by simp only [List.length_append, List.length_replicate] at hdz; omega)
          hdisk7 hpc7 hu7_10 hu7_17 hu7_11
          ((hu7_pres .x12 (by decide)).trans h12) ((hu7_pres .x13 (by decide)).trans h13)
          hu7_14 ((hu7_p .x15 (by decide)).trans hu6_15)
          ((hu7_p .x5 (by decide)).trans ((hu6_p .x5 (by decide)).trans ((hu5_p .x5 (by decide)).trans
            ((hu4_p .x5 (by decide)).trans ((hu3_p .x5 (by decide)).trans h5)))))
      refine ⟨t, Steps.of_eq (hstep1.trans hrt) (by omega) (by omega), htpc,
        hu7_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht10]; congr 1; omega, by rw [ht17]; congr 1; omega,
        by rw [ht11, List.length_append, List.length_replicate]; congr 1; omega,
        hu7_w.append (by simpa only [List.length_replicate] using htw) hd4
          (by rw [List.length_replicate]; simp only [List.length_append, List.length_replicate] at hdz; omega)⟩

private def rleNibbleDLoopData (m : Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, _ => ([], 0)
  | k' + 1, d, idx =>
    let s := m - d
    let chi := min 6 s
    let clo := if 8 ≤ s then s - 8 else 0
    let cCnt := chi + 1 - clo
    let cd := rleNibbleCLoopData.go m d cCnt idx chi
    let dCost := 3 + (if 6 ≤ s then 0 else 1) + 2 + (if 8 ≤ s then 0 else 1)
    let rest := rleNibbleDLoopData m k' (d + 1) (idx + cCnt)
    (cd.1 ++ rest.1, dCost + cd.2 + 3 + rest.2)

private theorem rleNibbleCLoopData_len_ge (m d : Nat) :
    ∀ k idx c, k ≤ (rleNibbleCLoopData.go m d k idx c).1.length
  | 0, _, _ => by simp [rleNibbleCLoopData.go]
  | k' + 1, idx, c => by
    simp only [rleNibbleCLoopData.go, List.length_append, List.length_replicate]
    have h1 := rleNibbleCLoopData_len_ge m d k' (idx + 1) (c - 1)
    have h4 : 1 ≤ rleNibbleRun idx := by
      unfold rleNibbleRun; omega
    omega

private theorem rleNibble_d_run {im : Image}
    (hcH : CodeAt im 0x2978#64 rleNibbleHeadCode)
    (hcR : CodeAt im 0x3780#64 rleNibbleRestCode) :
    ∀ (k m d idx dst : Nat) (s : MachineState),
      1 ≤ k → d + k = 9 → (m = 8 ∨ m = 9) →
      idx + (rleNibbleDLoopData m k d idx).1.length ≤ 1000 →
      (∀ i < k, let sv := m - (d + i); (min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0) ≥ 1) →
      dst % 4 = 0 → dst + 4 * (rleNibbleDLoopData m k d idx).1.length ≤ 0xfea4c0 →
      idx + (List.range k).foldl (fun acc i =>
        let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 ≤ 89 →
      DataAt vfDiskTailPacked 0xfffe90 s →
      s.pc = 0x2984#64 →
      s.getReg .x10 = W (0xffffc6 + idx / 2) →
      s.getReg .x17 = W (4 * (idx % 2)) →
      s.getReg .x11 = W dst →
      s.getReg .x12 = W m → s.getReg .x13 = W d →
      ∃ t, Steps im s (rleNibbleDLoopData m k d idx).2 (rleNibbleDLoopData m k d idx).2 t ∧
        t.pc = 0x37bc#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x17, .x28] s t ∧
        t.getReg .x10 = W (0xffffc6 + (idx + (List.range k).foldl (fun acc i =>
          let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0) / 2) ∧
        t.getReg .x17 = W (4 * ((idx + (List.range k).foldl (fun acc i =>
          let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0) % 2)) ∧
        t.getReg .x11 = W (dst + 4 * (rleNibbleDLoopData m k d idx).1.length) ∧
        Wrote s t dst (rleNibbleDLoopData m k d idx).1 := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h; omega
  | succ k' ih =>
    intro m d idx dst s _ hdk hm89 hdz_idx hpos hd4 hdz hidx89 hdisk hpc h10 h17 h11 h12 h13
    let sv := m - d
    let chi := min 6 sv
    let clo := if 8 ≤ sv then sv - 8 else 0
    let cCnt := chi + 1 - clo
    have hfold_step :
        (List.range (k' + 1)).foldl (fun acc i =>
          let s0 := m - (d + i); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) 0 =
        cCnt + (List.range k').foldl (fun acc i =>
          let s0 := m - ((d + 1) + i); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) 0 := by
      have : ∀ a n, (List.range n).foldl (fun acc i =>
          let s0 := m - ((d + 1) + i); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) a =
        a + (List.range n).foldl (fun acc i =>
          let s0 := m - ((d + 1) + i); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) 0 := by
        intro a n; induction n generalizing a with
        | zero => simp
        | succ n ih' =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ih' a, ih' 0]; omega
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero, Nat.zero_add]
      have hcongr : (List.range k').foldl (fun acc i =>
          let s0 := m - (d + (i + 1)); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) cCnt =
        (List.range k').foldl (fun acc i =>
          let s0 := m - ((d + 1) + i); acc + ((min 6 s0) + 1 - (if 8 ≤ s0 then s0 - 8 else 0))) cCnt := by
        congr 1; funext acc i; dsimp only; rw [show d + (i + 1) = d + 1 + i by omega]
      rw [hcongr]
      exact this cCnt k'
    have hcCnt_pos : 1 ≤ cCnt := by
      have := hpos 0 (by omega); simpa [sv, chi, clo, cCnt] using this
    rw [hfold_step] at hidx89 ⊢
    dsimp only [rleNibbleDLoopData] at hdz ⊢
    -- d-setup: [3..10) of rleNibbleHeadCode
    let u0 := rleND0Blk.res.toState s
    have hr0 : Steps im s 3 3 u0 := symRun_sound rleND0Blk (code_slice hcH 3 3 (by decide) (by decide) (by decide)) s hpc trivial
    have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu0_p : RegsPreserved [.x5, .x14] s u0 := SymState.regsPreserved rfl s _
    have hu0_5 : u0.getReg .x5 = W sv := by
      simp only [u0, Result.toState_getReg, rleND0Blk.res, RegFile.get, E.eval, BinOp.eval, h12, h13]
      exact W_sub (by omega)
    have hbranch0 : ∃ u1, Steps im u0 (if 6 ≤ sv then 0 else 1) (if 6 ≤ sv then 0 else 1) u1 ∧
        u1.pc = 0x2994#64 ∧ (∀ q, u1.getMem q = s.getMem q) ∧
        u1.getReg .x5 = W sv ∧ u1.getReg .x14 = W chi ∧ RegsPreserved [.x5, .x14] s u1 := by
      have hcmp : (s.getReg .x12 - s.getReg .x13).slt 6#64 = decide (sv < 6) := by
        rw [h12, h13, W_sub (by omega)]; exact W_slt_iff (by omega) (by decide)
      by_cases h6 : 6 ≤ sv
      · have hf0 : decide (sv < 6) = false := decide_eq_false (by omega)
        have hpc0 : u0.pc = 0x2994#64 := by
          simp only [u0, Result.toState_pc, rleND0Blk.res, E.eval, BinOp.eval, CmpOp.eval, hcmp, hf0]; decide
        have h14_0 : u0.getReg .x14 = W chi := by
          simp only [u0, Result.toState_getReg, rleND0Blk.res, RegFile.get, E.eval, chi]
          congr 1; omega
        exact ⟨u0, by rw [if_pos h6]; exact Steps.refl _, hpc0, hu0_m, hu0_5, h14_0, hu0_p⟩
      · have ht0 : decide (sv < 6) = true := decide_eq_true (by omega)
        have hpc0 : u0.pc = 0x2990#64 := by
          simp only [u0, Result.toState_pc, rleND0Blk.res, E.eval, BinOp.eval, CmpOp.eval, hcmp, ht0]; decide
        have hf : fetch im u0 = some (.base (.ADDI .x14 .x5 0#12)) := by
          rw [CodeAt.fetch_at hcH 6 0x00028713#32 rfl u0 hpc0]; rfl
        have hs : ordinaryStep u0 (.base (.ADDI .x14 .x5 0#12)) =
            some ((u0.setReg .x14 (u0.getReg .x5 + 0#64)).setPC (u0.pc + 4)) := by
          simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
        refine ⟨(u0.setReg .x14 (u0.getReg .x5 + 0#64)).setPC (u0.pc + 4),
          by rw [if_neg h6]; exact Steps.step hf hs (Steps.refl _),
          by show u0.pc + 4 = _; rw [hpc0]; decide,
          hu0_m, hu0_5,
          by show u0.getReg .x5 + 0#64 = _; rw [hu0_5, BitVec.add_zero]; congr 1; omega,
          fun r hr => (MachineState.getReg_setPC).trans
            ((MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by simp [e]))).trans (hu0_p r hr))⟩
    obtain ⟨u1, hr1, hu1_pc, hu1_m, hu1_5, hu1_14, hu1_p⟩ := hbranch0
    let u2 := rleND1Blk.res.toState u1
    have hr2 : Steps im u1 2 2 u2 := symRun_sound rleND1Blk (code_slice hcH 7 2 (by decide) (by decide) (by decide)) u1 hu1_pc trivial
    have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 _ q).trans (hu1_m q)
    have hu2_p : RegsPreserved [.x15] u1 u2 := SymState.regsPreserved rfl u1 _
    have hbranch1 : ∃ u3, Steps im u2 (if 8 ≤ sv then 0 else 1) (if 8 ≤ sv then 0 else 1) u3 ∧
        u3.pc = 0x29a0#64 ∧ (∀ q, u3.getMem q = s.getMem q) ∧
        u3.getReg .x15 = W clo ∧ u3.getReg .x14 = W chi ∧ u3.getReg .x5 = W sv ∧
        RegsPreserved [.x5, .x14, .x15] s u3 := by
      by_cases h8 : 8 ≤ sv
      · have hsub8 : u1.getReg .x5 + 18446744073709551608#64 = W (sv - 8) := by
          rw [hu1_5]; exact W_sub8 h8 (by omega)
        have hslt : (W (sv - 8)).slt (W 0) = false := by
          rw [W_slt_iff (by omega) (by decide)]; exact decide_eq_false (by omega)
        have hpc2 : u2.pc = 0x29a0#64 := by
          simp only [u2, Result.toState_pc, rleND1Blk.res, E.eval, BinOp.eval, CmpOp.eval, hsub8,
            show (0#64 : Word) = W 0 from rfl, hslt]; decide
        have h15_2 : u2.getReg .x15 = W clo := by
          simp only [u2, Result.toState_getReg, rleND1Blk.res, RegFile.get, E.eval, BinOp.eval, hsub8, clo, if_pos h8]
        exact ⟨u2, by rw [if_pos h8]; exact Steps.refl _, hpc2, hu2_m, h15_2,
          (hu2_p .x14 (by decide)).trans hu1_14,
          (hu2_p .x5 (by decide)).trans hu1_5,
          hu1_p.trans hu2_p
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; subst hr; simp)⟩
      · have hsub8_neg : (u1.getReg .x5 + 18446744073709551608#64).slt 0#64 = true := by
          rw [hu1_5]
          have : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 ∨ sv = 4 ∨ sv = 5 ∨ sv = 6 ∨ sv = 7 := by omega
          rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        have hpc2 : u2.pc = 0x299c#64 := by
          simp only [u2, Result.toState_pc, rleND1Blk.res, E.eval, BinOp.eval, CmpOp.eval, hsub8_neg]; decide
        have hf : fetch im u2 = some (.base (.ADDI .x15 .x0 0#12)) := by
          rw [CodeAt.fetch_at hcH 9 0x00000793#32 rfl u2 hpc2]; rfl
        have hs : ordinaryStep u2 (.base (.ADDI .x15 .x0 0#12)) =
            some ((u2.setReg .x15 0#64).setPC (u2.pc + 4)) := by
          simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
        refine ⟨(u2.setReg .x15 0#64).setPC (u2.pc + 4),
          by rw [if_neg h8]; exact Steps.step hf hs (Steps.refl _),
          by show u2.pc + 4 = _; rw [hpc2]; decide,
          hu2_m,
          by show (0#64 : Word) = W clo; simp [clo, if_neg h8],
          (MachineState.getReg_setPC).trans ((MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans ((hu2_p .x14 (by decide)).trans hu1_14)),
          (MachineState.getReg_setPC).trans ((MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans ((hu2_p .x5 (by decide)).trans hu1_5)),
          fun r hr => (MachineState.getReg_setPC).trans
            ((MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by simp [e]))).trans
              ((hu2_p r (by simp at hr ⊢; exact hr.2.2)).trans (hu1_p r (by simp at hr ⊢; exact ⟨hr.1, hr.2.1⟩))))⟩
    obtain ⟨u3, hr3, hu3_pc, hu3_m, hu3_15, hu3_14, hu3_5, hu3_p⟩ := hbranch1
    have hdisk3 : DataAt vfDiskTailPacked 0xfffe90 u3 := fun i hi => (hu3_m _).trans (hdisk i hi)
    -- c-loop
    have hchi_le : chi ≤ 6 := Nat.min_le_left _ _
    have hchi_sv : chi ≤ sv := Nat.min_le_right _ _
    have hdm_le : d ≤ m := by omega
    have hclo_le : clo ≤ chi := by dsimp only [clo, chi]; omega
    have hdcm : d + chi ≤ m := by dsimp only [sv] at hchi_sv; omega
    have hdz1 : dst + 4 * (rleNibbleCLoopData.go m d cCnt idx chi).1.length ≤ 0xfea4c0 := by
      dsimp only [cCnt, chi, clo, sv]
      simp only [rleNibbleDLoopData, List.length_append] at hdz; omega
    obtain ⟨u4, hr4, hu4_pc, hu4_p, hu4_10, hu4_17, hu4_11, hu4_w⟩ :=
      rleNibble_c_run hcH hcR cCnt idx m d chi clo dst u3 hcCnt_pos rfl hclo_le hchi_le (by omega)
        hdcm (by omega) (by omega) hd4 hdz1 hdisk3 hu3_pc
        ((hu3_p .x10 (by decide)).trans h10) ((hu3_p .x17 (by decide)).trans h17)
        ((hu3_p .x11 (by decide)).trans h11) ((hu3_p .x12 (by decide)).trans h12)
        ((hu3_p .x13 (by decide)).trans h13) hu3_14 hu3_15 hu3_5
    -- d-end: [12..15) of rleNibbleRestCode
    have hu4_13 : u4.getReg .x13 = W d := (hu4_p .x13 (by decide)).trans ((hu3_p .x13 (by decide)).trans h13)
    have hchi_le : chi ≤ 6 := Nat.min_le_left _ _
    have hchi_sv : chi ≤ sv := Nat.min_le_right _ _
    have hclo_le : clo ≤ chi := by dsimp only [clo, chi]; omega
    let u5 := rleNDEndBlk.res.toState u4
    have hr5 : Steps im u4 3 3 u5 := symRun_sound rleNDEndBlk (code_slice hcR 12 3 (by decide) (by decide) (by decide)) u4 hu4_pc trivial
    have hu5_m : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 _
    have hu5_p : RegsPreserved [.x7, .x13] u4 u5 := SymState.regsPreserved rfl u4 _
    have hu5_w : Wrote s u5 dst (rleNibbleCLoopData.go m d cCnt idx chi).1 :=
      ⟨fun g hg => (FoldGen.w32_congr hu5_m _).trans (hu4_w.cells g hg),
       fun a ha haz ho => ((FoldGen.w32_congr hu5_m _).trans (hu4_w.out a ha haz ho)).trans (FoldGen.w32_congr hu3_m a),
       fun q hq => ((hu5_m q).trans (hu4_w.keys q hq)).trans (hu3_m q)⟩
    have hu5_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x17, .x28] s u5 := by
      intro r hr
      have hr' : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x17 ∧ r ≠ .x28 := by
        simpa using hr
      exact (hu5_p r (by simp [hr'])).trans ((hu4_p r (by simp [hr'])).trans (hu3_p r (by simp [hr'])))
    have hstep1 : Steps im s ((3 + (if 6 ≤ sv then 0 else 1) + 2 + (if 8 ≤ sv then 0 else 1)) +
        (rleNibbleCLoopData.go m d cCnt idx chi).2 + 3)
        ((3 + (if 6 ≤ sv then 0 else 1) + 2 + (if 8 ≤ sv then 0 else 1)) +
        (rleNibbleCLoopData.go m d cCnt idx chi).2 + 3) u5 :=
      Steps.of_eq (((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5) (by omega) (by omega)
    cases k' with
    | zero =>
      have hd8' : d = 8 := by omega
      have hpc5 : u5.pc = 0x37bc#64 := by
        simp only [u5, Result.toState_pc, rleNDEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu4_13, hd8']; decide
      refine ⟨u5, by simpa [rleNibbleDLoopData] using hstep1, hpc5, hu5_pres,
        by simpa using (hu5_p .x10 (by decide)).trans hu4_10,
        by simpa using (hu5_p .x17 (by decide)).trans hu4_17,
        by simpa [rleNibbleDLoopData] using (hu5_p .x11 (by decide)).trans hu4_11,
        by simpa [rleNibbleDLoopData] using hu5_w⟩
    | succ k'' =>
      have hne9 : d + 1 ≠ 9 := by omega
      have hu4_13 : u4.getReg .x13 = W d := (hu4_p .x13 (by decide)).trans ((hu3_p .x13 (by decide)).trans h13)
      have hpc5 : u5.pc = 0x2984#64 := by
        have hne9' : decide (d + 1 ≠ 9) = true := decide_eq_true hne9
        simp only [u5, Result.toState_pc, rleNDEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu4_13]
        rw [show (1#64 : Word) = W 1 from rfl, W_add, show (9#64 : Word) = W 9 from rfl,
          W_bne_iff (by omega) (by decide), hne9']; decide
      have hu5_13 : u5.getReg .x13 = W (d + 1) := by
        simp only [u5, Result.toState_getReg, rleNDEndBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_13]
        rw [show (1#64 : Word) = W 1 from rfl]; exact W_add d 1
      have hcCnt_le_len : cCnt ≤ (rleNibbleCLoopData.go m d cCnt idx chi).1.length :=
        rleNibbleCLoopData_len_ge m d cCnt idx chi
      have hdisk5 : DataAt vfDiskTailPacked 0xfffe90 u5 :=
        keep_data hdisk (fun a lo hi => (hu5_m a).trans ((hu4_w.keys a (Or.inr (by
          dsimp only [cCnt, chi, clo, sv] at hdz ⊢
          simp only [rleNibbleDLoopData, List.length_append] at hdz; omega))).trans (hu3_m a)))
          (by rw [vfDiskTailPacked_len]; decide)
      have hfold_step :
          (List.range (k'' + 1)).foldl (fun acc i =>
            let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 =
          cCnt + (List.range k'').foldl (fun acc i =>
            let sv := m - (d + 1 + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 := by
        let g : Nat → Nat := fun j => (min 6 (m - j)) + 1 - (if 8 ≤ m - j then m - j - 8 else 0)
        have hsh : ∀ (xs : List Nat) (f : Nat → Nat) (a b : Nat),
            xs.foldl (fun x i => x + f i) (a + b) = a + xs.foldl (fun x i => x + f i) b := by
          intro xs f; induction xs with
          | nil => intro a b; simp
          | cons y ys ihy =>
            intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact ihy a (b + f y)
        have hmap : ∀ (xs : List Nat) (f1 f2 : Nat → Nat) (acc : Nat),
            (∀ i ∈ xs, f1 i = f2 i) → xs.foldl (fun x i => x + f1 i) acc = xs.foldl (fun x i => x + f2 i) acc := by
          intro xs f1 f2; induction xs with
          | nil => intro acc _; rfl
          | cons y ys ihy =>
            intro acc h
            simp only [List.foldl_cons, h y (List.mem_cons_self ..)]
            exact ihy _ (fun i hi => h i (List.mem_cons_of_mem _ hi))
        show (List.range (k'' + 1)).foldl (fun acc i => acc + g (d + i)) 0 =
          g d + (List.range k'').foldl (fun acc i => acc + g (d + 1 + i)) 0
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.add_zero]
        rw [hmap (List.range k'') (fun i => g (d + i.succ)) (fun i => g (d + 1 + i)) (g d)
          (fun i _ => by rw [show d + i.succ = d + 1 + i by omega])]
        have := hsh (List.range k'') (fun i => g (d + 1 + i)) (g d) 0
        rwa [Nat.add_zero] at this
      have hlen_step :
          (rleNibbleDLoopData m (k'' + 1 + 1) d idx).1.length =
          (rleNibbleCLoopData.go m d cCnt idx chi).1.length +
            (rleNibbleDLoopData m (k'' + 1) (d + 1) (idx + cCnt)).1.length := by
        dsimp only [cCnt, chi, clo, sv]
        simp only [rleNibbleDLoopData, List.length_append]
      have hcost_step :
          (rleNibbleDLoopData m (k'' + 1 + 1) d idx).2 =
          (3 + (if 6 ≤ sv then 0 else 1) + 2 + (if 8 ≤ sv then 0 else 1) +
            (rleNibbleCLoopData.go m d cCnt idx chi).2 + 3) +
            (rleNibbleDLoopData m (k'' + 1) (d + 1) (idx + cCnt)).2 := by
        dsimp only [cCnt, chi, clo, sv]
        simp only [rleNibbleDLoopData]
      obtain ⟨t, hrt, htpc, htpres, ht10, ht17, ht11, htw⟩ :=
        ih m (d + 1) (idx + cCnt) (dst + 4 * (rleNibbleCLoopData.go m d cCnt idx chi).1.length) u5
          (by omega) (by omega) hm89 (by rw [hlen_step] at hdz_idx; omega)
          (fun i hi => by
            have := hpos (i + 1) (by omega)
            rwa [show d + (i + 1) = d + 1 + i by omega] at this)
          (by omega) (by dsimp only [cCnt, chi, clo, sv] at hdz ⊢; rw [List.length_append] at hdz; omega)
          (by
            have : (List.range (k'' + 1 + 1)).foldl (fun acc i =>
                let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 =
              cCnt + (List.range (k'' + 1)).foldl (fun acc i =>
                let sv := m - (d + 1 + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 := by
              let g : Nat → Nat := fun j => (min 6 (m - j)) + 1 - (if 8 ≤ m - j then m - j - 8 else 0)
              have hsh : ∀ (xs : List Nat) (f : Nat → Nat) (a b : Nat),
                  xs.foldl (fun x i => x + f i) (a + b) = a + xs.foldl (fun x i => x + f i) b := by
                intro xs f; induction xs with
                | nil => intro a b; simp
                | cons y ys ihy =>
                  intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact ihy a (b + f y)
              have hmap : ∀ (xs : List Nat) (f1 f2 : Nat → Nat) (acc : Nat),
                  (∀ i ∈ xs, f1 i = f2 i) → xs.foldl (fun x i => x + f1 i) acc = xs.foldl (fun x i => x + f2 i) acc := by
                intro xs f1 f2; induction xs with
                | nil => intro acc _; rfl
                | cons y ys ihy =>
                  intro acc h
                  simp only [List.foldl_cons, h y (List.mem_cons_self ..)]
                  exact ihy _ (fun i hi => h i (List.mem_cons_of_mem _ hi))
              show (List.range (k'' + 1 + 1)).foldl (fun acc i => acc + g (d + i)) 0 =
                g d + (List.range (k'' + 1)).foldl (fun acc i => acc + g (d + 1 + i)) 0
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.add_zero]
              rw [hmap (List.range (k'' + 1)) (fun i => g (d + i.succ)) (fun i => g (d + 1 + i)) (g d)
                (fun i _ => by rw [show d + i.succ = d + 1 + i by omega])]
              have := hsh (List.range (k'' + 1)) (fun i => g (d + 1 + i)) (g d) 0
              rwa [Nat.add_zero] at this
            omega)
          hdisk5 hpc5
          ((hu5_p .x10 (by decide)).trans hu4_10) ((hu5_p .x17 (by decide)).trans hu4_17)
          ((hu5_p .x11 (by decide)).trans hu4_11) ((hu5_pres .x12 (by decide)).trans h12) hu5_13
      have hfold_step2 :
          (List.range (k'' + 1 + 1)).foldl (fun acc i =>
            let sv := m - (d + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 =
          cCnt + (List.range (k'' + 1)).foldl (fun acc i =>
            let sv := m - (d + 1 + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 := by
        let g : Nat → Nat := fun j => (min 6 (m - j)) + 1 - (if 8 ≤ m - j then m - j - 8 else 0)
        have hsh : ∀ (xs : List Nat) (f : Nat → Nat) (a b : Nat),
            xs.foldl (fun x i => x + f i) (a + b) = a + xs.foldl (fun x i => x + f i) b := by
          intro xs f; induction xs with
          | nil => intro a b; simp
          | cons y ys ihy =>
            intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact ihy a (b + f y)
        have hmap : ∀ (xs : List Nat) (f1 f2 : Nat → Nat) (acc : Nat),
            (∀ i ∈ xs, f1 i = f2 i) → xs.foldl (fun x i => x + f1 i) acc = xs.foldl (fun x i => x + f2 i) acc := by
          intro xs f1 f2; induction xs with
          | nil => intro acc _; rfl
          | cons y ys ihy =>
            intro acc h
            simp only [List.foldl_cons, h y (List.mem_cons_self ..)]
            exact ihy _ (fun i hi => h i (List.mem_cons_of_mem _ hi))
        show (List.range (k'' + 1 + 1)).foldl (fun acc i => acc + g (d + i)) 0 =
          g d + (List.range (k'' + 1)).foldl (fun acc i => acc + g (d + 1 + i)) 0
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.add_zero]
        rw [hmap (List.range (k'' + 1)) (fun i => g (d + i.succ)) (fun i => g (d + 1 + i)) (g d)
          (fun i _ => by rw [show d + i.succ = d + 1 + i by omega])]
        have := hsh (List.range (k'' + 1)) (fun i => g (d + 1 + i)) (g d) 0
        rwa [Nat.add_zero] at this
      refine ⟨t, Steps.of_eq (hstep1.trans hrt) (by dsimp only [cCnt, chi, clo, sv]) (by dsimp only [cCnt, chi, clo, sv]), htpc,
        hu5_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht10]; simp only [Nat.add_assoc],
        by rw [ht17]; simp only [Nat.add_assoc],
        by rw [ht11]; dsimp only [cCnt, chi, clo, sv]; rw [List.length_append, Nat.mul_add, ← Nat.add_assoc],
        hu5_w.append htw hd4 (by dsimp only [cCnt, chi, clo, sv] at hdz ⊢; rw [List.length_append] at hdz; omega)⟩

private theorem rleNibble_m8_eq :
    (rleNibbleDLoopData 8 9 0 0).1 =
      (List.range 42).flatMap (fun i =>
        let (m, d, c) := rleNibbleTriples.getD i (0, 0, 0)
        List.replicate (rleNibbleRun i) ((m - d - c) * 256 + d + c * 65536)) := by
  decide +kernel
private theorem rleNibble_m9_eq :
    (rleNibbleDLoopData 9 9 0 42).1 =
      ((List.range 47).map (· + 42)).flatMap (fun i =>
        let (m, d, c) := rleNibbleTriples.getD i (0, 0, 0)
        List.replicate (rleNibbleRun i) ((m - d - c) * 256 + d + c * 65536)) := by
  decide +kernel
private theorem rleNibble_m8_steps : (rleNibbleDLoopData 8 9 0 0).2 = 1719 := by decide +kernel
private theorem rleNibble_m9_steps : (rleNibbleDLoopData 9 9 0 42).2 = 1789 := by decide +kernel
private theorem rleNibble_m8_idx :
    (List.range 9).foldl (fun acc i =>
      let sv := 8 - (0 + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 = 42 := by decide
private theorem rleNibble_m9_idx :
    (List.range 9).foldl (fun acc i =>
      let sv := 9 - (0 + i); acc + ((min 6 sv) + 1 - (if 8 ≤ sv then sv - 8 else 0))) 0 = 47 := by decide
private theorem rleNibble_m8_len : (rleNibbleDLoopData 8 9 0 0).1.length = 256 := by decide +kernel
private theorem rleNibble_m9_len : (rleNibbleDLoopData 9 9 0 42).1.length = 256 := by decide +kernel

theorem poolRleNibble_run {im : Image}
    (hcH : CodeAt im 0x2978#64 rleNibbleHeadCode)
    (hcR : CodeAt im 0x3780#64 rleNibbleRestCode)
    {s : MachineState} (hp : s.pc = 0x2978#64)
    (h10 : s.getReg .x10 = W 0xffffc6) (h11 : s.getReg .x11 = W 0xfe9cc0)
    (hdisk : DataAt vfDiskTailPacked 0xfffe90 s) :
    ∃ t, Steps im s poolRleNibbleSteps poolRleNibbleSteps t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DataAt PairedDisk.dataBytes 0xfe9cc0 t ∧ MemEqOutside [(0xfe9cc0, 0xfea4c0)] s t := by
  have hm := mem24
  let u0 := rleNInitBlk.res.toState s
  have hr0 : Steps im s 3 3 u0 := symRun_sound rleNInitBlk (code_slice hcH 0 3 (by decide) (by decide) (by decide)) s hp trivial
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_p : RegsPreserved [.x12, .x13, .x17] s u0 := SymState.regsPreserved rfl s _
  have hdisk0 : DataAt vfDiskTailPacked 0xfffe90 u0 := fun i hi => (hu0_m _).trans (hdisk i hi)
  obtain ⟨u1, hr1, hu1_pc, hu1_p, hu1_10, hu1_17, hu1_11, hu1_w⟩ :=
    rleNibble_d_run hcH hcR 9 8 0 0 0xfe9cc0 u0 (by decide) (by decide) (Or.inl rfl) (by rw [rleNibble_m8_len]; decide)
      (by intro i hi; interval_cases i <;> decide) (by decide) (by rw [rleNibble_m8_len]; decide)
      (by rw [rleNibble_m8_idx]; decide) hdisk0 rfl
      ((hu0_p .x10 (by decide)).trans h10) rfl ((hu0_p .x11 (by decide)).trans h11) rfl rfl
  let u2 := rleNMEndBlk.res.toState u1
  have hr2 : Steps im u1 3 3 u2 := symRun_sound rleNMEndBlk (code_slice hcR 15 3 (by decide) (by decide) (by decide)) u1 hu1_pc trivial
  have hu2_m : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl u1 _
  have hu2_p : RegsPreserved [.x7, .x12] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu1_12 : u1.getReg .x12 = W 8 := hu1_p .x12 (by decide)
  have hu2_pc : u2.pc = 0x2980#64 := by
    simp only [u2, Result.toState_pc, rleNMEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu1_12]; decide
  have hf13 : fetch im u2 = some (.base (.ADDI .x13 .x0 0#12)) := by
    rw [CodeAt.fetch_at hcH 2 0x00000693#32 rfl u2 hu2_pc]; rfl
  have hs13 : ordinaryStep u2 (.base (.ADDI .x13 .x0 0#12)) =
      some ((u2.setReg .x13 0#64).setPC (u2.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  let u3 := (u2.setReg .x13 0#64).setPC (u2.pc + 4)
  have hr3 : Steps im u2 1 1 u3 := Steps.step hf13 hs13 (Steps.refl _)
  have hu3_pc : u3.pc = 0x2984#64 := by show u2.pc + 4 = _; rw [hu2_pc]; decide
  have hu3_m : ∀ q, u3.getMem q = u1.getMem q := fun q => hu2_m q
  have hdisk3 : DataAt vfDiskTailPacked 0xfffe90 u3 :=
    keep_data hdisk (fun a lo hi => (hu3_m a).trans ((hu1_w.keys a (by rw [rleNibble_m8_len]; omega)).trans (hu0_m a)))
      (by rw [vfDiskTailPacked_len]; decide)
  obtain ⟨u4, hr4, hu4_pc, hu4_p, _, _, _, hu4_w⟩ :=
    rleNibble_d_run hcH hcR 9 9 0 42 (0xfe9cc0 + 4 * 256) u3 (by decide) (by decide) (Or.inr rfl)
      (by rw [rleNibble_m9_len]; omega) (by intro i hi; dsimp only; interval_cases i <;> decide)
      (by decide) (by rw [rleNibble_m9_len]) (by rw [rleNibble_m9_idx]) hdisk3 hu3_pc
      (by show u2.getReg .x10 = _; rw [hu2_p .x10 (by decide), hu1_10, rleNibble_m8_idx])
      (by show u2.getReg .x17 = _; rw [hu2_p .x17 (by decide), hu1_17, rleNibble_m8_idx])
      (by show u2.getReg .x11 = _; rw [hu2_p .x11 (by decide), hu1_11, rleNibble_m8_len])
      (by show u2.getReg .x12 = _; simp only [u2, Result.toState_getReg, rleNMEndBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_12]; decide)
      rfl
  let u5 := rleNMEndBlk.res.toState u4
  have hr5 : Steps im u4 3 3 u5 := symRun_sound rleNMEndBlk (code_slice hcR 15 3 (by decide) (by decide) (by decide)) u4 hu4_pc trivial
  have hu5_m : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 _
  have hu5_p : RegsPreserved [.x7, .x12] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu4_12 : u4.getReg .x12 = W 9 :=
    (hu4_p .x12 (by decide)).trans ((MachineState.getReg_setPC).trans
      ((MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans
        (by show u2.getReg .x12 = _; simp only [u2, Result.toState_getReg, rleNMEndBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_12]; decide)))
  have hu5_pc : u5.pc = 0x37c8#64 := by
    simp only [u5, Result.toState_pc, rleNMEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu4_12]; decide
  have hfJ : fetch im u5 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcR 18 0x00008067#32 rfl u5 hu5_pc]; rfl
  have hrJ := step_jalr0 hfJ
  have hu5_1 : u5.getReg .x1 = s.getReg .x1 :=
    (hu5_p .x1 (by decide)).trans ((hu4_p .x1 (by decide)).trans ((MachineState.getReg_setPC).trans
      ((MachineState.getReg_setReg_ne _ _ _ _ (by decide)).trans ((hu2_p .x1 (by decide)).trans
        ((hu1_p .x1 (by decide)).trans (hu0_p .x1 (by decide)))))))
  have hall_w : Wrote s u5 0xfe9cc0 (rleExpand poolRleHws) := by
    have heq : (rleNibbleDLoopData 8 9 0 0).1 ++ (rleNibbleDLoopData 9 9 0 42).1 = rleExpand poolRleHws := by
      rw [rleNibble_m8_eq, rleNibble_m9_eq, ← rleNibble_expand_eq]
      rw [show (89 : Nat) = 42 + 47 by decide, List.range_add, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      simp only [Nat.add_comm 42]
    rw [← heq]
    have hw1 : Wrote s u3 0xfe9cc0 (rleNibbleDLoopData 8 9 0 0).1 :=
      ⟨fun g hg => (FoldGen.w32_congr hu3_m _).trans (hu1_w.cells g hg),
       fun a ha haz ho => ((FoldGen.w32_congr hu3_m _).trans (hu1_w.out a ha haz ho)).trans (FoldGen.w32_congr hu0_m a),
       fun q hq => ((hu3_m q).trans (hu1_w.keys q hq)).trans (hu0_m q)⟩
    have hw2 : Wrote u3 u5 (0xfe9cc0 + 4 * (rleNibbleDLoopData 8 9 0 0).1.length) (rleNibbleDLoopData 9 9 0 42).1 := by
      rw [rleNibble_m8_len]
      exact ⟨fun g hg => (FoldGen.w32_congr hu5_m _).trans (hu4_w.cells g hg),
        fun a ha haz ho => (FoldGen.w32_congr hu5_m _).trans (hu4_w.out a ha haz ho),
        fun q hq => (hu5_m q).trans (hu4_w.keys q hq)⟩
    exact hw1.append hw2 (by decide) (by rw [rleNibble_m8_len, rleNibble_m9_len]; decide)
  refine ⟨u5.setPC (u5.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5).trans hrJ)
      (by rw [rleNibble_m8_steps, rleNibble_m9_steps])
      (by rw [rleNibble_m8_steps, rleNibble_m9_steps]),
    by rw [hu5_1]; rfl, ?_, ?_⟩
  · rw [← rleExpand_bytes]
    exact dataAt_of_cells (t := u5.setPC _) (fun g hg => hall_w.cells g hg) (by decide)
      (by rw [rleExpand_len]; decide)
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact hall_w.keys q (by rw [rleExpand_len]; omega)

/-! ### 7b. `cw_install2` (23,391 steps @ `0x30c8`, wrapping `RankBoot.CwGen.cw_install_core`) -/
shrincs_block cw2HeadBlk := symRun {} (cwCode2.take 2) 0x30c8#64 2
theorem cw_install2 {im : Image} (hc : CodeAt im 0x30c8#64 cwCode2)
    {s : MachineState} (hp : s.pc = 0x30c8#64)
    (hm : DataAt RankBoot.masks 0xfffd00 s)
    (hpkt : DataAt RankBoot.CwGen.packet 0xfffd10 s) :
    ∃ t, Steps im s 23391 23391 t ∧ t.pc = 0x321c#64 ∧
      DataAt RankBoot.masks 0xffcf70 t ∧
      DataAt (RankBoot.serial RankBoot.CwGen.expectedCells) 0xffcf80 t ∧
      MemEqOutside [(0xffcf70, 0xfff7b0)] s t ∧
      t.getReg .x8 = W 0xfffe70 ∧ t.getReg .x9 = W 0xfff7b0 := by
  have hrH := symRun_sound cw2HeadBlk (code_slice hc 0 2 (by decide) (by decide) (by decide)) s hp trivial
  let u := cw2HeadBlk.res.toState s
  have hu_m : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu_x8 : u.getReg .x8 = W 0xfffd00 := by
    simp only [u, Result.toState_getReg, cw2HeadBlk.res, RegFile.get, E.eval]
  have hcCore : CodeAt im 0x30d0#64 RankBoot.CwGen.coreCode := by
    have h := CodeAt.sub hc 2 83 (by rw [cwCode2_len])
    have hpc : 0x30c8#64 + BitVec.ofNat 64 (4 * 2) = 0x30d0#64 := by decide
    have hsub : (cwCode2.drop 2).take 83 = RankBoot.CwGen.coreCode := by
      simp [cwCode2, RankBoot.CwGen.coreCode, RankBoot.CwGen.sl]
    rwa [hpc, hsub] at h
  obtain ⟨t, hrt, htpc, htm, htd, htf, htx8, htx9⟩ :=
    RankBoot.CwGen.cw_install_core hcCore (pc := 0x30d0#64) (src := 0xfffd10) (s := u)
      rfl (by decide) (by decide) (by decide) hu_x8
      (fun i hi => (hu_m _).trans (hm i hi))
      (fun i hi => (hu_m _).trans (hpkt i hi))
  refine ⟨t, Steps.of_eq (hrH.trans hrt) (by decide) (by decide),
    by rw [htpc]; decide, htm, htd,
    fun q hq => (htf q hq).trans (hu_m q), htx8, htx9⟩

/-! ### 7c. `vfTail_install` (2,939 steps, split `0x321c` + `0x37cc` -> `0x2b70`) -/
abbrev vfTail2Steps : Nat := 2939
private abbrev vtInitCode     : List (BitVec 32) := vfTailHeadCode.take 9
private abbrev vtDiv1TailCode : List (BitVec 32) := (vfTailHeadCode.drop 10).take 4
private abbrev vtDiv2InitCode : List (BitVec 32) := (vfTailHeadCode.drop 14).take 2
private abbrev vtDiv2LoopCode : List (BitVec 32) := (vfTailHeadCode.drop 16).take 3
private abbrev vtMidCCode     : List (BitVec 32) := (vfTailHeadCode.drop 23).take 3
private abbrev vtUlebInitCode : List (BitVec 32) := (vfTailHeadCode.drop 26).take 2
private abbrev vtUlebACode    : List (BitVec 32) := (vfTailHeadCode.drop 29).take 2
private abbrev vtUlebBCode    : List (BitVec 32) := vfTailRestCode.take 5
private abbrev vtUlebEndCode  : List (BitVec 32) := (vfTailRestCode.drop 5).take 3
private abbrev vtBrDoneCode   : List (BitVec 32) := (vfTailRestCode.drop 8).take 1
private abbrev vtCpInitCode   : List (BitVec 32) := (vfTailRestCode.drop 9).take 2
private abbrev vtCpLoopCode   : List (BitVec 32) := (vfTailRestCode.drop 11).take 5
private abbrev vtPatchCode    : List (BitVec 32) := (vfTailRestCode.drop 16).take 9
private abbrev vtGapInitCode  : List (BitVec 32) := (vfTailRestCode.drop 26).take 1
private abbrev vtZeroLoopCode : List (BitVec 32) := (vfTailRestCode.drop 27).take 3
private abbrev vtRndTailCode  : List (BitVec 32) := (vfTailRestCode.drop 35).take 4
private abbrev vtRndLoopCode  : List (BitVec 32) := (vfTailRestCode.drop 39).take 4
private abbrev vtPadInitCode  : List (BitVec 32) := (vfTailRestCode.drop 43).take 4
shrincs_block vtInitBlk     := symRun {} vtInitCode     0x321c#64 9
shrincs_block vtDiv1TailBlk := symRun {} vtDiv1TailCode 0x3244#64 4
shrincs_block vtDiv2InitBlk := symRun {} vtDiv2InitCode 0x3254#64 2
shrincs_block vtDiv2LoopBlk := symRun {} vtDiv2LoopCode 0x325c#64 3
shrincs_block vtMidCBlk     := symRun {} vtMidCCode     0x3278#64 3
shrincs_block vtUlebInitBlk := symRun {} vtUlebInitCode 0x3284#64 2
shrincs_block vtUlebABlk    := symRun {} vtUlebACode    0x3290#64 2
shrincs_block vtUlebBBlk    := symRun {} vtUlebBCode    0x37cc#64 5
shrincs_block vtUlebEndBlk  := symRun {} vtUlebEndCode  0x37e0#64 3
shrincs_block vtBrDoneBlk   := symRun {} vtBrDoneCode   0x37ec#64 1
shrincs_block vtCpInitBlk   := symRun {} vtCpInitCode   0x37f0#64 2
shrincs_block vtCpLoopBlk   := symRun {} vtCpLoopCode   0x37f8#64 5
shrincs_block vtPatchBlk    := symRun {} vtPatchCode    0x380c#64 9
shrincs_block vtGapInitBlk  := symRun {} vtGapInitCode  0x3834#64 1
shrincs_block vtZeroLoopBlk := symRun {} vtZeroLoopCode 0x1000#64 3
shrincs_block vtRndTailBlk  := symRun {} vtRndTailCode  0x3858#64 4
shrincs_block vtRndLoopBlk  := symRun {} vtRndLoopCode  0x3868#64 4
shrincs_block vtPadInitBlk  := symRun {} vtPadInitCode  0x3878#64 4

private def ulebChunks (bs : List Byte) : List (List Byte) :=
  let rec go (acc : List Byte) (rem : List Byte) : List (List Byte) :=
    match rem with
    | [] => if acc.isEmpty then [] else [acc.reverse]
    | b :: rest =>
      if b.toNat < 128 then (b :: acc).reverse :: go [] rest
      else go (b :: acc) rest
  go [] bs
private def ulebDecode (cs : List Byte) : Nat :=
  let rec go (sh acc : Nat) : List Byte → Nat
    | [] => acc
    | b :: rest => go (sh + 7) (acc ||| ((b.toNat % 128) <<< sh)) rest
  go 0 0 cs
private theorem vfInfo_chunks_len : (ulebChunks vfInfoPacked).length = 56 := by decide +kernel
private theorem vfInfo_pass0_bytes : ((ulebChunks vfInfoPacked).take 32).flatten.length = 124 := by decide +kernel
private theorem vfInfo_pass1_bytes : ((ulebChunks vfInfoPacked).drop 32).flatten.length = 106 := by decide +kernel
private theorem vfInfo_chunks_wf : ∀ c ∈ ulebChunks vfInfoPacked,
    1 ≤ c.length ∧ c.length ≤ 10 ∧
    (∀ i < c.length, (c.getD i 0#8).toNat < 128 ↔ i + 1 = c.length) := by decide +kernel
private theorem vfInfo_pass0_0 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD i [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * i)).take 8) := by decide +kernel
private theorem vfInfo_pass0_1 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (8 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (8 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass0_2 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (16 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (16 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass0_3 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (24 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (24 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass0_vals : ∀ i < 32,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD i [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * i)).take 8) := by
  intro i hi
  by_cases h1 : i < 8
  · exact vfInfo_pass0_0 i h1
  · by_cases h2 : i < 16
    · simpa [show 8 + (i - 8) = i by omega] using vfInfo_pass0_1 (i - 8) (by omega)
    · by_cases h3 : i < 24
      · simpa [show 16 + (i - 16) = i by omega] using vfInfo_pass0_2 (i - 16) (by omega)
      · simpa [show 24 + (i - 24) = i by omega] using vfInfo_pass0_3 (i - 24) (by omega)
private theorem vfInfo_pass1_0 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (32 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (48 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass1_1 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (40 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (56 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass1_2 : ∀ i < 8,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (48 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (64 + i))).take 8) := by decide +kernel
private theorem vfInfo_pass1_vals : ∀ i < 24,
    W (ulebDecode ((ulebChunks vfInfoPacked).getD (32 + i) [])) =
      bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (48 + i))).take 8) := by
  intro i hi
  by_cases h1 : i < 8
  · exact vfInfo_pass1_0 i h1
  · by_cases h2 : i < 16
    · simpa [show 40 + (i - 8) = 32 + i by omega, show 56 + (i - 8) = 48 + i by omega] using vfInfo_pass1_1 (i - 8) (by omega)
    · simpa [show 48 + (i - 16) = 32 + i by omega, show 64 + (i - 16) = 48 + i by omega] using vfInfo_pass1_2 (i - 16) (by omega)
private theorem vfInfo_mid_vals : ∀ i < 16,
    (if i = 2 then (19#64 : Word)
     else if i = 7 then (1#64 : Word)
     else if i = 14 then bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * 14)).take 8) + 0x560#64
     else bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * i)).take 8)) =
    bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (32 + i))).take 8) := by decide +kernel
private theorem vfDiv_vals : ∀ i < 43,
    (if i < 9 then (bytesToWord32LE ((vfDivPacked.drop (4 * i)).take 4)).zeroExtend 64
     else if i < 41 then (bytesToWord32LE ((vfDivPacked.drop 4).take 4)).zeroExtend 64
     else (bytesToWord32LE ((vfDivPacked.drop (4 * (i - 32))).take 4)).zeroExtend 64) =
    bytesToWordLE ((RankBoot.part 17 |>.drop (8 * (2 * i))).take 8) := by decide +kernel
private theorem vfLimit_val :
    (54#64 : Word) <<< 36 = bytesToWordLE ((RankBoot.part 16).take 8) := by decide +kernel
private theorem vfRnd_vals : ∀ i < 15,
    (if i = 0 then bytesToWordLE (vfRndPacked.take 8)
     else if i = 1 then bytesToWordLE ((vfRndPacked.drop 8).take 8)
     else if i < 14 then bytesToWordLE ((vfRndPacked.drop 16).take 8) + W (i - 2) * ((3#64 : Word) <<< 56)
     else bytesToWordLE ((vfRndPacked.drop 24).take 8)) =
    bytesToWordLE ((RankBoot.Tail.rounds.drop (8 * i)).take 8) := by decide +kernel

private theorem vt_div1_step {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode) (f : Nat → Word)
    (src dst n : Nat) (s : MachineState)
    (hn : 1 ≤ n) (hsrc_lo : 0xfffe90 ≤ src) (hsrc4 : src % 4 = 0)
    (hsrc : src + 4 * n ≤ 0xfffe90 + 36) (hd8 : dst % 8 = 0) (hdst : dst + 16 * n ≤ 0xfff850)
    (hread : (s.getWord32 (W src)).zeroExtend 64 = f (src - 0xfffe90))
    (hpc : s.pc = 0x3240#64) (h15 : s.getReg .x15 = W src)
    (h9 : s.getReg .x9 = W dst) (h10 : s.getReg .x10 = W (dst + 16 * n)) :
    ∃ u, Steps im s 5 5 u ∧
      u.pc = (if n = 1 then 0x3254#64 else 0x3240#64) ∧
      RegsPreserved [.x5, .x9, .x15] s u ∧
      u.getReg .x15 = W (src + 4) ∧ u.getReg .x9 = W (dst + 16) ∧
      u.getMem (W dst) = f (src - 0xfffe90) ∧
      MemEqOutside [(dst, dst + 8)] s u ∧
      u.getMem (W (dst + 8)) = s.getMem (W (dst + 8)) := by
  have hm := mem24
  have hfL : fetch im s = some (.base (.LWU .x5 .x15 0#12)) := by
    rw [CodeAt.fetch_at hcTH 9 0x0007e283#32 rfl s hpc]; rfl
  have hrL := step_lwu hfL (a := src) (by rw [h15]; exact BitVec.add_zero _) hsrc4 (by omega)
  let u1 := (s.setReg .x5 ((s.getWord32 (W src)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = 0x3244#64 := by show s.pc + 4 = _; rw [hpc]; decide
  have hu1_5 : u1.getReg .x5 = f (src - 0xfffe90) := hread
  have hu1_9 : u1.getReg .x9 = W dst := h9
  have hu1_15 : u1.getReg .x15 = W src := h15
  have hu1_10 : u1.getReg .x10 = W (dst + 16 * n) := h10
  let u2 := vtDiv1TailBlk.res.toState u1
  have hob : vtDiv1TailBlk.res.obligs u1 := by
    simp only [vtDiv1TailBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_9, BitVec.add_zero]
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hr2 : Steps im u1 4 4 u2 := symRun_sound vtDiv1TailBlk (code_slice hcTH 10 4 (by decide) (by decide) (by decide)) u1 hu1_pc hob
  have hu2_p : RegsPreserved [.x9, .x15] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_15 : u2.getReg .x15 = W (src + 4) := by
    simp only [u2, Result.toState_getReg, vtDiv1TailBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_15]
    rw [show (4#64 : Word) = W 4 from rfl]; exact W_add src 4
  have hu2_9 : u2.getReg .x9 = W (dst + 16) := by
    simp only [u2, Result.toState_getReg, vtDiv1TailBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_9]
    rw [show (16#64 : Word) = W 16 from rfl]; exact W_add dst 16
  have hu2_w : u2.getMem (W dst) = f (src - 0xfffe90) := by
    simp only [u2, Result.toState_getMem, vtDiv1TailBlk.res, memEval, Addr.eval, E.eval, hu1_9, BitVec.add_zero, if_true]
    exact hu1_5
  have hu2_mem : MemEqOutside [(dst, dst + 8)] s u2 := by
    have hm12 : MemEqOutside [(dst, dst + 8)] u1 u2 := by
      apply SymState.memEqOutside u1 _
      intro kv hk b hb
      simp only [vtDiv1TailBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      have hb' := hb _ List.mem_cons_self
      rintro rfl
      simp only [Addr.eval, E.eval, hu1_9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hb'
      omega
    intro q hq
    exact (hm12 q hq).trans (by simp [u1])
  have hu2_8 : u2.getMem (W (dst + 8)) = s.getMem (W (dst + 8)) :=
    hu2_mem (W (dst + 8)) (by simp only [List.forall_mem_singleton, W, bv_ofNat_toNat_of_lt (by omega : dst + 8 < 2 ^ 64)]; omega)
  have hu2_pres : RegsPreserved [.x5, .x9, .x15] s u2 := by
    intro r hr
    have hne : r ≠ .x5 ∧ r ≠ .x9 ∧ r ≠ .x15 := by simpa using hr
    exact (hu2_p r (by simp [hne])).trans (MachineState.getReg_setReg_ne _ _ _ _ hne.1.symm)
  have hpc2 : u2.pc = (if n = 1 then 0x3254#64 else 0x3240#64) := by
    simp only [u2, Result.toState_pc, vtDiv1TailBlk.res, E.eval, BinOp.eval, CmpOp.eval,
      hu1_9, hu1_10, show (16#64 : Word) = W 16 from rfl, W_add dst 16]
    rw [W_bne_iff (by omega) (by omega)]
    by_cases h1 : n = 1
    · rw [if_pos h1, decide_eq_false (by omega)]; decide
    · rw [if_neg h1, decide_eq_true (by omega)]; decide
  exact ⟨u2, Steps.of_eq (hrL.trans hr2) (by omega) (by omega), hpc2, hu2_pres, hu2_15, hu2_9, hu2_w, hu2_mem, hu2_8⟩

private theorem vt_div1_9 {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode) (f : Nat → Word) (s0 : MachineState)
    (hread : ∀ i < 9, (s0.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i))
    (hpc : s0.pc = 0x3240#64) (h15 : s0.getReg .x15 = W 0xfffe90)
    (h9 : s0.getReg .x9 = W 0xfff7c0) (h10 : s0.getReg .x10 = W (0xfff7c0 + 16 * 9)) :
    ∃ t, Steps im s0 45 45 t ∧ t.pc = 0x3254#64 ∧
      RegsPreserved [.x5, .x9, .x15] s0 t ∧
      t.getReg .x15 = W (0xfffe90 + 4 * 9) ∧ t.getReg .x9 = W (0xfff7c0 + 16 * 9) ∧
      (∀ i < 9, t.getMem (W (0xfff7c0 + 16 * i)) = f (4 * i)) ∧
      MemEqOutside [(0xfff7c0, 0xfff7c0 + 16 * 9)] s0 t ∧
      (∀ i < 9, t.getMem (W (0xfff7c0 + 16 * i + 8)) = s0.getMem (W (0xfff7c0 + 16 * i + 8))) := by
  have hm := mem24
  have hkeep_src : ∀ (a b : MachineState) (d : Nat) (i : Nat),
      d ≤ 0xfff840 → i < 9 → MemEqOutside [(d, d + 8)] a b →
      (a.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) →
      (b.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := by
    intro a b d i hd hi hmem h0
    rw [← h0]; congr 1; unfold MachineState.getWord32
    rw [hmem _ (by simp only [List.forall_mem_singleton, alignToDword_toNat, W, bv_ofNat_toNat_of_lt (by omega : 0xfffe90 + 4 * i < 2 ^ 64)]; omega)]
  have hrd_out : ∀ (a b : MachineState) (d q : Nat),
      q < d → d < 2 ^ 64 → MemEqOutside [(d, d + 8)] a b → b.getMem (W q) = a.getMem (W q) := by
    intro a b d q hq hdlt hmem
    exact hmem _ (by simp only [List.forall_mem_singleton, W, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]; omega)
  have hrd_hi : ∀ (a b : MachineState) (d q : Nat),
      d + 8 ≤ q → q < 2 ^ 64 → MemEqOutside [(d, d + 8)] a b → b.getMem (W q) = a.getMem (W q) := by
    intro a b d q hq hlt hmem
    exact hmem _ (by simp only [List.forall_mem_singleton, W, bv_ofNat_toNat_of_lt hlt]; omega)
  have h0_0 : (s0.getWord32 (W 0xfffe90)).zeroExtend 64 = f (0xfffe90 - 0xfffe90) := by simpa using hread 0 (by decide)
  obtain ⟨s1, hr1, hpc1, hp1, h15_1, h9_1, hw1, hm1, hz1⟩ :=
    vt_div1_step hcTH f 0xfffe90 0xfff7c0 9 s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0_0 hpc h15 h9 h10
  rw [if_neg (by decide)] at hpc1
  have h10_1 : s1.getReg .x10 = W (0xfff7d0 + 16 * 8) := (hp1 .x10 (by decide)).trans h10
  have h1_r : ∀ i < 9, (s1.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s0 s1 0xfff7c0 i (by decide) hi hm1 (hread i hi)
  obtain ⟨s2, hr2, hpc2, hp2, h15_2, h9_2, hw2, hm2, hz2⟩ :=
    vt_div1_step hcTH f 0xfffe94 0xfff7d0 8 s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h1_r 1 (by decide)) hpc1 h15_1 h9_1 h10_1
  rw [if_neg (by decide)] at hpc2
  have h10_2 : s2.getReg .x10 = W (0xfff7e0 + 16 * 7) := (hp2 .x10 (by decide)).trans h10_1
  have h2_r : ∀ i < 9, (s2.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s1 s2 0xfff7d0 i (by decide) hi hm2 (h1_r i hi)
  obtain ⟨s3, hr3, hpc3, hp3, h15_3, h9_3, hw3, hm3, hz3⟩ :=
    vt_div1_step hcTH f 0xfffe98 0xfff7e0 7 s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h2_r 2 (by decide)) hpc2 h15_2 h9_2 h10_2
  rw [if_neg (by decide)] at hpc3
  have h10_3 : s3.getReg .x10 = W (0xfff7f0 + 16 * 6) := (hp3 .x10 (by decide)).trans h10_2
  have h3_r : ∀ i < 9, (s3.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s2 s3 0xfff7e0 i (by decide) hi hm3 (h2_r i hi)
  obtain ⟨s4, hr4, hpc4, hp4, h15_4, h9_4, hw4, hm4, hz4⟩ :=
    vt_div1_step hcTH f 0xfffe9c 0xfff7f0 6 s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h3_r 3 (by decide)) hpc3 h15_3 h9_3 h10_3
  rw [if_neg (by decide)] at hpc4
  have h10_4 : s4.getReg .x10 = W (0xfff800 + 16 * 5) := (hp4 .x10 (by decide)).trans h10_3
  have h4_r : ∀ i < 9, (s4.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s3 s4 0xfff7f0 i (by decide) hi hm4 (h3_r i hi)
  obtain ⟨s5, hr5, hpc5, hp5, h15_5, h9_5, hw5, hm5, hz5⟩ :=
    vt_div1_step hcTH f 0xfffea0 0xfff800 5 s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h4_r 4 (by decide)) hpc4 h15_4 h9_4 h10_4
  rw [if_neg (by decide)] at hpc5
  have h10_5 : s5.getReg .x10 = W (0xfff810 + 16 * 4) := (hp5 .x10 (by decide)).trans h10_4
  have h5_r : ∀ i < 9, (s5.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s4 s5 0xfff800 i (by decide) hi hm5 (h4_r i hi)
  obtain ⟨s6, hr6, hpc6, hp6, h15_6, h9_6, hw6, hm6, hz6⟩ :=
    vt_div1_step hcTH f 0xfffea4 0xfff810 4 s5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h5_r 5 (by decide)) hpc5 h15_5 h9_5 h10_5
  rw [if_neg (by decide)] at hpc6
  have h10_6 : s6.getReg .x10 = W (0xfff820 + 16 * 3) := (hp6 .x10 (by decide)).trans h10_5
  have h6_r : ∀ i < 9, (s6.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s5 s6 0xfff810 i (by decide) hi hm6 (h5_r i hi)
  obtain ⟨s7, hr7, hpc7, hp7, h15_7, h9_7, hw7, hm7, hz7⟩ :=
    vt_div1_step hcTH f 0xfffea8 0xfff820 3 s6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h6_r 6 (by decide)) hpc6 h15_6 h9_6 h10_6
  rw [if_neg (by decide)] at hpc7
  have h10_7 : s7.getReg .x10 = W (0xfff830 + 16 * 2) := (hp7 .x10 (by decide)).trans h10_6
  have h7_r : ∀ i < 9, (s7.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s6 s7 0xfff820 i (by decide) hi hm7 (h6_r i hi)
  obtain ⟨s8, hr8, hpc8, hp8, h15_8, h9_8, hw8, hm8, hz8⟩ :=
    vt_div1_step hcTH f 0xfffeac 0xfff830 2 s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h7_r 7 (by decide)) hpc7 h15_7 h9_7 h10_7
  rw [if_neg (by decide)] at hpc8
  have h10_8 : s8.getReg .x10 = W (0xfff840 + 16 * 1) := (hp8 .x10 (by decide)).trans h10_7
  have h8_r : ∀ i < 9, (s8.getWord32 (W (0xfffe90 + 4 * i))).zeroExtend 64 = f (4 * i) := fun i hi => hkeep_src s7 s8 0xfff830 i (by decide) hi hm8 (h7_r i hi)
  obtain ⟨s9, hr9, hpc9, hp9, h15_9, h9_9, hw9, hm9, hz9⟩ :=
    vt_div1_step hcTH f 0xfffeb0 0xfff840 1 s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using h8_r 8 (by decide)) hpc8 h15_8 h9_8 h10_8
  rw [if_pos rfl] at hpc9
  have hmem : MemEqOutside [(0xfff7c0, 0xfff7c0 + 16 * 9)] s0 s9 := by
    intro a ha
    have ha' : a.toNat < 0xfff7c0 ∨ 0xfff850 ≤ a.toNat := by simp only [List.forall_mem_singleton] at ha; omega
    have h1 := hm1 a (by simp only [List.forall_mem_singleton]; omega)
    have h2 := hm2 a (by simp only [List.forall_mem_singleton]; omega)
    have h3 := hm3 a (by simp only [List.forall_mem_singleton]; omega)
    have h4 := hm4 a (by simp only [List.forall_mem_singleton]; omega)
    have h5 := hm5 a (by simp only [List.forall_mem_singleton]; omega)
    have h6 := hm6 a (by simp only [List.forall_mem_singleton]; omega)
    have h7 := hm7 a (by simp only [List.forall_mem_singleton]; omega)
    have h8 := hm8 a (by simp only [List.forall_mem_singleton]; omega)
    have h9 := hm9 a (by simp only [List.forall_mem_singleton]; omega)
    exact h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))))
  have hpres : RegsPreserved [.x5, .x9, .x15] s0 s9 := by
    intro r hr
    exact (hp9 r hr).trans ((hp8 r hr).trans ((hp7 r hr).trans ((hp6 r hr).trans ((hp5 r hr).trans
      ((hp4 r hr).trans ((hp3 r hr).trans ((hp2 r hr).trans (hp1 r hr))))))))
  have hlo : ∀ (a b : MachineState) (d q : Nat),
      q < d → d < 0x1000000 → MemEqOutside [(d, d + 8)] a b → b.getMem (W q) = a.getMem (W q) :=
    fun a b d q hq hd hmem => hrd_out a b d q hq (by omega) hmem
  refine ⟨s9, Steps.of_eq (((((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans hr6).trans hr7).trans hr8 |>.trans hr9) (by decide) (by decide),
    hpc9, hpres, h15_9, h9_9, ?_, hmem, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact (hlo s8 s9 0xfff840 0xfff7c0 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7c0 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7c0 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7c0 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7c0 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7c0 (by decide) (by decide) hm4).trans ((hlo s2 s3 0xfff7e0 0xfff7c0 (by decide) (by decide) hm3).trans ((hlo s1 s2 0xfff7d0 0xfff7c0 (by decide) (by decide) hm2).trans (by simpa using hw1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff7d0 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7d0 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7d0 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7d0 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7d0 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7d0 (by decide) (by decide) hm4).trans ((hlo s2 s3 0xfff7e0 0xfff7d0 (by decide) (by decide) hm3).trans (by simpa using hw2)))))))
    · exact (hlo s8 s9 0xfff840 0xfff7e0 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7e0 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7e0 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7e0 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7e0 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7e0 (by decide) (by decide) hm4).trans (by simpa using hw3))))))
    · exact (hlo s8 s9 0xfff840 0xfff7f0 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7f0 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7f0 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7f0 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7f0 (by decide) (by decide) hm5).trans (by simpa using hw4)))))
    · exact (hlo s8 s9 0xfff840 0xfff800 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff800 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff800 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff800 (by decide) (by decide) hm6).trans (by simpa using hw5))))
    · exact (hlo s8 s9 0xfff840 0xfff810 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff810 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff810 (by decide) (by decide) hm7).trans (by simpa using hw6)))
    · exact (hlo s8 s9 0xfff840 0xfff820 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff820 (by decide) (by decide) hm8).trans (by simpa using hw7))
    · exact (hlo s8 s9 0xfff840 0xfff830 (by decide) (by decide) hm9).trans (by simpa using hw8)
    · simpa using hw9
    · omega
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact (hlo s8 s9 0xfff840 0xfff7c8 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7c8 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7c8 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7c8 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7c8 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7c8 (by decide) (by decide) hm4).trans ((hlo s2 s3 0xfff7e0 0xfff7c8 (by decide) (by decide) hm3).trans ((hlo s1 s2 0xfff7d0 0xfff7c8 (by decide) (by decide) hm2).trans hz1)))))))
    · exact (hlo s8 s9 0xfff840 0xfff7d8 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7d8 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7d8 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7d8 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7d8 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7d8 (by decide) (by decide) hm4).trans ((hlo s2 s3 0xfff7e0 0xfff7d8 (by decide) (by decide) hm3).trans (hz2.trans (hrd_hi s0 s1 0xfff7c0 0xfff7d8 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff7e8 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7e8 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7e8 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7e8 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7e8 (by decide) (by decide) hm5).trans ((hlo s3 s4 0xfff7f0 0xfff7e8 (by decide) (by decide) hm4).trans (hz3.trans ((hrd_hi s1 s2 0xfff7d0 0xfff7e8 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff7e8 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff7f8 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff7f8 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff7f8 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff7f8 (by decide) (by decide) hm6).trans ((hlo s4 s5 0xfff800 0xfff7f8 (by decide) (by decide) hm5).trans (hz4.trans ((hrd_hi s2 s3 0xfff7e0 0xfff7f8 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff7f8 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff7f8 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff808 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff808 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff808 (by decide) (by decide) hm7).trans ((hlo s5 s6 0xfff810 0xfff808 (by decide) (by decide) hm6).trans (hz5.trans ((hrd_hi s3 s4 0xfff7f0 0xfff808 (by decide) (by decide) hm4).trans ((hrd_hi s2 s3 0xfff7e0 0xfff808 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff808 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff808 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff818 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff818 (by decide) (by decide) hm8).trans ((hlo s6 s7 0xfff820 0xfff818 (by decide) (by decide) hm7).trans (hz6.trans ((hrd_hi s4 s5 0xfff800 0xfff818 (by decide) (by decide) hm5).trans ((hrd_hi s3 s4 0xfff7f0 0xfff818 (by decide) (by decide) hm4).trans ((hrd_hi s2 s3 0xfff7e0 0xfff818 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff818 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff818 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff828 (by decide) (by decide) hm9).trans ((hlo s7 s8 0xfff830 0xfff828 (by decide) (by decide) hm8).trans (hz7.trans ((hrd_hi s5 s6 0xfff810 0xfff828 (by decide) (by decide) hm6).trans ((hrd_hi s4 s5 0xfff800 0xfff828 (by decide) (by decide) hm5).trans ((hrd_hi s3 s4 0xfff7f0 0xfff828 (by decide) (by decide) hm4).trans ((hrd_hi s2 s3 0xfff7e0 0xfff828 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff828 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff828 (by decide) (by decide) hm1))))))))
    · exact (hlo s8 s9 0xfff840 0xfff838 (by decide) (by decide) hm9).trans (hz8.trans ((hrd_hi s6 s7 0xfff820 0xfff838 (by decide) (by decide) hm7).trans ((hrd_hi s5 s6 0xfff810 0xfff838 (by decide) (by decide) hm6).trans ((hrd_hi s4 s5 0xfff800 0xfff838 (by decide) (by decide) hm5).trans ((hrd_hi s3 s4 0xfff7f0 0xfff838 (by decide) (by decide) hm4).trans ((hrd_hi s2 s3 0xfff7e0 0xfff838 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff838 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff838 (by decide) (by decide) hm1))))))))
    · exact hz9.trans ((hrd_hi s7 s8 0xfff830 0xfff848 (by decide) (by decide) hm8).trans ((hrd_hi s6 s7 0xfff820 0xfff848 (by decide) (by decide) hm7).trans ((hrd_hi s5 s6 0xfff810 0xfff848 (by decide) (by decide) hm6).trans ((hrd_hi s4 s5 0xfff800 0xfff848 (by decide) (by decide) hm5).trans ((hrd_hi s3 s4 0xfff7f0 0xfff848 (by decide) (by decide) hm4).trans ((hrd_hi s2 s3 0xfff7e0 0xfff848 (by decide) (by decide) hm3).trans ((hrd_hi s1 s2 0xfff7d0 0xfff848 (by decide) (by decide) hm2).trans (hrd_hi s0 s1 0xfff7c0 0xfff848 (by decide) (by decide) hm1))))))))
    · omega

private theorem vt_div2_run {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode) :
    ∀ (k dst : Nat) (val : Word) (s : MachineState), 1 ≤ k →
      dst % 8 = 0 → dst + 16 * k ≤ 0xfffa50 →
      s.pc = 0x325c#64 → s.getReg .x5 = val → s.getReg .x9 = W dst → s.getReg .x10 = W (dst + 16 * k) →
      ∃ t, Steps im s (3 * k) (3 * k) t ∧ t.pc = 0x3268#64 ∧
        RegsPreserved [.x9] s t ∧ t.getReg .x9 = W (dst + 16 * k) ∧
        (∀ i < k, t.getMem (W (dst + 16 * i)) = val) ∧
        MemEqOutside [(dst, dst + 16 * k)] s t ∧
        (∀ i < k, t.getMem (W (dst + 16 * i + 8)) = s.getMem (W (dst + 16 * i + 8))) := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k' ih =>
    intro dst val s _ hd8 hdst hpc h5 h9 h10
    let u := vtDiv2LoopBlk.res.toState s
    have hob : vtDiv2LoopBlk.res.obligs s := by
      simp only [vtDiv2LoopBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hr := symRun_sound vtDiv2LoopBlk (code_slice hcTH 16 3 (by decide) (by decide) (by decide)) s hpc hob
    have hu_p : RegsPreserved [.x9] s u := SymState.regsPreserved rfl s _
    have hu_9 : u.getReg .x9 = W (dst + 16) := by
      simp only [u, Result.toState_getReg, vtDiv2LoopBlk.res, RegFile.get, E.eval, BinOp.eval, h9]
      rw [show (16#64 : Word) = W 16 from rfl]; exact W_add dst 16
    have hu_w : u.getMem (W dst) = val := by
      simp only [u, Result.toState_getMem, vtDiv2LoopBlk.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero, if_true, h5]
    have hu_mem : MemEqOutside [(dst, dst + 8)] s u := by
      apply SymState.memEqOutside s _
      intro kv hk b hb
      simp only [vtDiv2LoopBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      have hb' := hb _ List.mem_cons_self
      rintro rfl
      simp only [Addr.eval, E.eval, h9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hb'
      omega
    have hu_8 : u.getMem (W (dst + 8)) = s.getMem (W (dst + 8)) :=
      hu_mem (W (dst + 8)) (by simp only [List.forall_mem_singleton, W, bv_ofNat_toNat_of_lt (by omega : dst + 8 < 2 ^ 64)]; omega)
    cases k' with
    | zero =>
      have hpc' : u.pc = 0x3268#64 := by
        simp only [u, Result.toState_pc, vtDiv2LoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (16#64 : Word) = W 16 from rfl, W_add dst 16]
        rw [W_bne_iff (by omega) (by omega), decide_eq_false (by omega)]; decide
      exact ⟨u, hr, hpc', hu_p, hu_9,
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simp [hu_w]),
        mem_mono_single hu_mem (by omega) (by omega),
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simp [hu_8])⟩
    | succ k'' =>
      have hpc' : u.pc = 0x325c#64 := by
        simp only [u, Result.toState_pc, vtDiv2LoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (16#64 : Word) = W 16 from rfl, W_add dst 16]
        rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega)]; decide
      obtain ⟨t, hrt, htpc, htpres, ht9, htw, htmem, ht8⟩ :=
        ih (dst + 16) val u (by omega) (by omega) (by omega) hpc'
          ((hu_p .x5 (by decide)).trans h5) hu_9 (by rw [(hu_p .x10 (by decide)).trans h10]; congr 1; omega)
      refine ⟨t, Steps.of_eq (hr.trans hrt) (by simp only [vtDiv2LoopBlk.res]; omega) (by simp only [vtDiv2LoopBlk.res]; omega), htpc,
        hu_p.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht9]; congr 1; omega, ?_,
        mem_trans_single (mem_mono_single (a' := dst) (b' := dst + 16) hu_mem (by omega) (by omega))
          (by simpa only [show dst + 16 + 16 * (k'' + 1) = dst + 16 * (k'' + 1 + 1) by omega] using htmem)
          (by omega) (by omega), ?_⟩
      · intro i hi
        cases i with
        | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu_w
        | succ j =>
          have := htw j (by omega)
          rwa [show dst + 16 + 16 * j = dst + 16 * (j + 1) by omega] at this
      · intro i hi
        cases i with
        | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu_8
        | succ j =>
          have := ht8 j (by omega)
          rw [show dst + 16 + 16 * j + 8 = dst + 16 * (j + 1) + 8 by omega] at this
          exact this.trans (read_away hu_mem (by omega) (.inr (by omega)))

private theorem vt_uleb_inner_run {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode)
    (hcTR : CodeAt im 0x37cc#64 vfTailRestCode) :
    ∀ (bs : List Byte) (src sh acc : Nat) (s : MachineState),
      1 ≤ bs.length → sh + 7 * bs.length ≤ 70 → src + bs.length ≤ 0xffffc6 →
      (∀ i < bs.length, (bs.getD i 0#8).toNat < 128 ↔ i + 1 = bs.length) →
      (∀ i < bs.length, s.getByte (W (src + i)) = bs.getD i 0#8) →
      s.pc = 0x328c#64 → s.getReg .x16 = W src →
      s.getReg .x6 = W sh → s.getReg .x5 = W acc →
      ∃ t, Steps im s (9 * bs.length) (9 * bs.length) t ∧ t.pc = 0x37e0#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x16] s t ∧
        t.getReg .x16 = W (src + bs.length) ∧
        t.getReg .x5 = W (ulebDecode.go sh acc bs) ∧
        (∀ q, t.getMem q = s.getMem q) := by
  have hm := mem24
  intro bs
  induction bs with
  | nil => intro _ _ _ _ h; simp at h
  | cons b rest ih =>
    intro src sh acc s _ hsh hsrc hwf hread hpc h16 h6 h5
    have hfL : fetch im s = some (.base (.LBU .x7 .x16 0#12)) := by
      rw [CodeAt.fetch_at hcTH 28 0x00084383#32 rfl s hpc]; rfl
    have hrL := step_lbu hfL (a := src) (by rw [h16]; exact BitVec.add_zero _) (by omega)
    let u1 := (s.setReg .x7 ((s.getByte (W src)).zeroExtend 64)).setPC (s.pc + 4)
    have hu1_pc : u1.pc = 0x3290#64 := by show s.pc + 4 = _; rw [hpc]; decide
    have hu1_7 : u1.getReg .x7 = (b.zeroExtend 64) := by
      have := hread 0 (by simp); simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at this
      show (s.getByte (W src)).zeroExtend 64 = _; rw [this]
    let u2 := vtUlebABlk.res.toState u1
    have hr2 : Steps im u1 2 2 u2 := symRun_sound vtUlebABlk (code_slice hcTH 29 2 (by decide) (by decide) (by decide)) u1 hu1_pc trivial
    have hfJ : fetch im u2 = some (.base (.JAL .x0 1332#21)) := by
      rw [CodeAt.fetch_at hcTH 31 0x5340006f#32 rfl u2 rfl]; rfl
    have hrJ := step_jal hfJ
    let u3 := (u2.setReg .x0 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 1332#21)
    have hu3_pc : u3.pc = 0x37cc#64 := jal_pc_eq 0x3298#64 rfl (by decide)
    let u4 := vtUlebBBlk.res.toState u3
    have hr4 : Steps im u3 5 5 u4 := symRun_sound vtUlebBBlk (code_slice hcTR 0 5 (by decide) (by decide) (by decide)) u3 hu3_pc trivial
    have hu4_m : ∀ q, u4.getMem q = s.getMem q := fun q =>
      (SymState.memEq_of_nil rfl u3 _ q).trans (jal_getMem.trans (SymState.memEq_of_nil rfl u1 _ q))
    have hu4_p : RegsPreserved [.x5, .x6, .x7, .x11, .x16] s u4 := by
      have hpB : RegsPreserved [.x5, .x6, .x7, .x11] u3 u4 := SymState.regsPreserved rfl u3 _
      have hpA : RegsPreserved [.x11, .x16] u1 u2 := SymState.regsPreserved rfl u1 _
      intro r hr
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 ∧ r ≠ .x16 := by simpa using hr
      by_cases h0 : r = .x0
      · subst h0; rfl
      · exact (hpB r (by simp [hne])).trans
          ((jal_getReg_ne h0).trans
            ((hpA r (by simp [hne])).trans
              (MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.1.symm)))
    have hu1_5 : u1.getReg .x5 = W acc := by
      simp only [u1, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact h5
    have hu1_6 : u1.getReg .x6 = W sh := by
      simp only [u1, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact h6
    have hu1_16 : u1.getReg .x16 = W src := by
      simp only [u1, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact h16
    have hu3_5 : u3.getReg .x5 = W acc := by
      rw [jal_getReg_ne (by decide)]; simp only [u2, Result.toState_getReg, vtUlebABlk.res, RegFile.get, E.eval]
      exact hu1_5
    have hu3_6 : u3.getReg .x6 = W sh := by
      rw [jal_getReg_ne (by decide)]; simp only [u2, Result.toState_getReg, vtUlebABlk.res, RegFile.get, E.eval]
      exact hu1_6
    have hu3_7 : u3.getReg .x7 = b.zeroExtend 64 := by
      rw [jal_getReg_ne (by decide)]; simp only [u2, Result.toState_getReg, vtUlebABlk.res, RegFile.get, E.eval]
      exact hu1_7
    have hu3_11 : u3.getReg .x11 = W (b.toNat % 128) := by
      rw [jal_getReg_ne (by decide)]; simp only [u2, Result.toState_getReg, vtUlebABlk.res, RegFile.get, E.eval, BinOp.eval, hu1_7]
      apply BitVec.eq_of_toNat_eq
      have hb : b.toNat < 256 := BitVec.isLt _
      rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth,
        show (127#64 : Word).toNat = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        W, bv_ofNat_toNat_of_lt (by omega : b.toNat % 128 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
    have hu3_16 : u3.getReg .x16 = W (src + 1) := by
      rw [jal_getReg_ne (by decide)]; simp only [u2, Result.toState_getReg, vtUlebABlk.res, RegFile.get, E.eval, BinOp.eval, hu1_16]
      rw [show (1#64 : Word) = W 1 from rfl]; exact W_add src 1
    have hu4_5 : u4.getReg .x5 = W (acc ||| ((b.toNat % 128) <<< sh)) := by
      simp only [u4, Result.toState_getReg, vtUlebBBlk.res, RegFile.get, E.eval, BinOp.eval, hu3_5, hu3_6, hu3_11]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and,
        bv_ofNat_toNat_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 64),
        Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : k < sh
      · simp [hlt]
      · simp [hlt, not_lt.mp hlt, show k - sh < 64 by omega]
    have hu4_6 : u4.getReg .x6 = W (sh + 7) := by
      simp only [u4, Result.toState_getReg, vtUlebBBlk.res, RegFile.get, E.eval, BinOp.eval, hu3_6]
      rw [show (7#64 : Word) = W 7 from rfl]; exact W_add sh 7
    have hu4_16 : u4.getReg .x16 = W (src + 1) := by
      simp only [u4, Result.toState_getReg, vtUlebBBlk.res, RegFile.get, E.eval, hu3_16]
    have hstep1 : Steps im s 9 9 u4 := Steps.of_eq (((hrL.trans hr2).trans hrJ).trans hr4) (by decide) (by decide)
    have hand_b : ((b.zeroExtend 64 : Word) &&& 128#64) = if b.toNat < 128 then 0#64 else 128#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth,
        show (128#64 : Word).toNat = 128 by rfl]
      have hb : b.toNat < 256 := BitVec.isLt _
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hlt : b.toNat < 128
      · rw [if_pos hlt]; change b.toNat &&& 128 = 0
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        by_cases hi : i = 7
        · subst hi; rw [Nat.testBit_lt_two_pow (by omega), Bool.false_and]; simp
        · have : (128 : Nat).testBit i = false := by
            rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
          rw [this, Bool.and_false]; simp
      · rw [if_neg hlt]; change b.toNat &&& 128 = 128
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        by_cases hi : i = 7
        · subst hi; have : b.toNat.testBit 7 = true := by simp [Nat.testBit_eq_decide_div_mod_eq]; omega
          rw [this]; decide
        · have : (128 : Nat).testBit i = false := by
            rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
          rw [this, Bool.and_false]
    cases rest with
    | nil =>
      have hlt : b.toNat < 128 := (hwf 0 (by simp)).mpr rfl
      have hpc4 : u4.pc = 0x37e0#64 := by
        simp only [u4, Result.toState_pc, vtUlebBBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu3_7, hand_b, if_pos hlt]; decide
      exact ⟨u4, by simpa using hstep1, hpc4, hu4_p, by simpa using hu4_16,
        by simpa [ulebDecode.go] using hu4_5, hu4_m⟩
    | cons b2 rest2 =>
      have hge : ¬(b.toNat < 128) := by
        intro hlt; have := (hwf 0 (by simp)).mp hlt; simp at this
      have hpc4 : u4.pc = 0x328c#64 := by
        simp only [u4, Result.toState_pc, vtUlebBBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu3_7, hand_b, if_neg hge]; decide
      have hread' : ∀ i < (b2 :: rest2).length, u4.getByte (W (src + 1 + i)) = (b2 :: rest2).getD i 0#8 := by
        intro i hi
        have := hread (i + 1) (by simp at hi ⊢; omega)
        rw [show src + (i + 1) = src + 1 + i by omega, List.getD_cons_succ] at this
        unfold MachineState.getByte at this ⊢; rw [hu4_m]; exact this
      obtain ⟨t, hrt, htpc, htpres, ht16, ht5, htm⟩ :=
        ih (src + 1) (sh + 7) (acc ||| ((b.toNat % 128) <<< sh)) u4 (by simp)
          (by simp at hsh ⊢; omega) (by simp at hsrc ⊢; omega)
          (fun i hi => by have := hwf (i + 1) (by simp at hi ⊢; omega); simpa [Nat.add_right_comm] using this)
          hread' hpc4 hu4_16 hu4_6 hu4_5
      exact ⟨t, Steps.of_eq (hstep1.trans hrt) (by simp; omega) (by simp; omega), htpc,
        hu4_p.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht16]; congr 1; simp; omega,
        by simpa [ulebDecode.go] using ht5,
        fun q => (htm q).trans (hu4_m q)⟩

private theorem vt_uleb_outer_run {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode)
    (hcTR : CodeAt im 0x37cc#64 vfTailRestCode) :
    ∀ (chunks : List (List Byte)) (src dst : Nat) (s : MachineState),
      1 ≤ chunks.length →
      (∀ c ∈ chunks, 1 ≤ c.length ∧ c.length ≤ 10 ∧
        (∀ i < c.length, (c.getD i 0#8).toNat < 128 ↔ i + 1 = c.length)) →
      src + chunks.flatten.length ≤ 0xffffc6 →
      0xfffcb0 ≤ src →
      dst % 8 = 0 → dst + 8 * chunks.length ≤ 0xfffcb0 →
      (∀ i < chunks.flatten.length, s.getByte (W (src + i)) = chunks.flatten.getD i 0#8) →
      s.pc = 0x3284#64 → s.getReg .x16 = W src → s.getReg .x9 = W dst →
      s.getReg .x10 = W (dst + 8 * chunks.length) →
      ∃ t, Steps im s (5 * chunks.length + 9 * chunks.flatten.length)
          (5 * chunks.length + 9 * chunks.flatten.length) t ∧
        t.pc = 0x37ec#64 ∧ RegsPreserved [.x5, .x6, .x7, .x9, .x11, .x16] s t ∧
        t.getReg .x16 = W (src + chunks.flatten.length) ∧
        t.getReg .x9 = W (dst + 8 * chunks.length) ∧
        (∀ i < chunks.length, t.getMem (W (dst + 8 * i)) = W (ulebDecode (chunks.getD i []))) ∧
        MemEqOutside [(dst, dst + 8 * chunks.length)] s t := by
  have hm := mem24
  intro chunks
  induction chunks with
  | nil => intro _ _ _ h; simp at h
  | cons c rest ih =>
    intro src dst s _ hwf hsrc hsrc_lo hd8 hdst hread hpc h16 h9 h10
    have ⟨hcl1, hcl10, hcwf⟩ := hwf c (List.mem_cons_self ..)
    let u1 := vtUlebInitBlk.res.toState s
    have hr1 : Steps im s 2 2 u1 := symRun_sound vtUlebInitBlk (code_slice hcTH 26 2 (by decide) (by decide) (by decide)) s hpc trivial
    have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_p : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved rfl s _
    have hread_c : ∀ i < c.length, u1.getByte (W (src + i)) = c.getD i 0#8 := by
      intro i hi
      have h0 := hread i (by simp; omega)
      unfold MachineState.getByte at h0 ⊢; rw [hu1_m, h0, List.flatten_cons]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega : i < (c ++ rest.flatten).length), List.getElem_append_left hi]
    obtain ⟨u2, hr2, hu2_pc, hu2_p, hu2_16, hu2_5, hu2_m⟩ :=
      vt_uleb_inner_run hcTH hcTR c src 0 0 u1 hcl1 (by omega)
        (by simp at hsrc ⊢; omega) hcwf hread_c rfl
        ((hu1_p .x16 (by decide)).trans h16) rfl rfl
    have hu2_9 : u2.getReg .x9 = W dst := (hu2_p .x9 (by decide)).trans ((hu1_p .x9 (by decide)).trans h9)
    have hu2_10 : u2.getReg .x10 = W (dst + 8 * (rest.length + 1)) :=
      (hu2_p .x10 (by decide)).trans ((hu1_p .x10 (by decide)).trans h10)
    let u3 := vtUlebEndBlk.res.toState u2
    have hob : vtUlebEndBlk.res.obligs u2 := by
      simp only [vtUlebEndBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_9, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by simp at hdst ⊢; omega)] <;> (simp at hdst ⊢; omega)
    have hr3 : Steps im u2 3 3 u3 := symRun_sound vtUlebEndBlk (code_slice hcTR 5 3 (by decide) (by decide) (by decide)) u2 hu2_pc hob
    have hu3_p : RegsPreserved [.x9] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_9 : u3.getReg .x9 = W (dst + 8) := by
      simp only [u3, Result.toState_getReg, vtUlebEndBlk.res, RegFile.get, E.eval, BinOp.eval, hu2_9]
      rw [show (8#64 : Word) = W 8 from rfl]; exact W_add dst 8
    have hu3_w : u3.getMem (W dst) = W (ulebDecode c) := by
      simp only [u3, Result.toState_getMem, vtUlebEndBlk.res, memEval, Addr.eval, E.eval, hu2_9, BitVec.add_zero, if_true, hu2_5, ulebDecode]
    have hu3_mem : MemEqOutside [(dst, dst + 8)] s u3 := by
      have hm3 : MemEqOutside [(dst, dst + 8)] u2 u3 := by
        apply SymState.memEqOutside u2 _
        intro kv hk b hb
        simp only [vtUlebEndBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        have hb' := hb _ List.mem_cons_self
        rintro rfl
        simp only [Addr.eval, E.eval, hu2_9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by simp at hdst ⊢; omega : dst < 2 ^ 64)] at hb'
        omega
      intro q hq
      exact (hm3 q hq).trans ((hu2_m q).trans (hu1_m q))
    have hu3_pres : RegsPreserved [.x5, .x6, .x7, .x9, .x11, .x16] s u3 :=
      (hu1_p.trans hu2_p (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp) (fun _ h => h)).trans
        hu3_p (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
        (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; subst h; simp)
    have hstep1 : Steps im s (5 + 9 * c.length) (5 + 9 * c.length) u3 :=
      Steps.of_eq ((hr1.trans hr2).trans hr3) (by omega) (by omega)
    cases rest with
    | nil =>
      have hpc3 : u3.pc = 0x37ec#64 := by
        simp only [u3, Result.toState_pc, vtUlebEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu2_9, hu2_10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [List.length_nil, show 8 * (0 + 1) = 8 by omega,
          W_bne_iff (by simp at hdst ⊢; omega) (by simp at hdst ⊢; omega), decide_eq_false (by omega)]; decide
      exact ⟨u3, by simpa using hstep1, hpc3, hu3_pres,
        by simpa using (hu3_p .x16 (by decide)).trans hu2_16,
        by simpa using hu3_9,
        (fun i hi => by
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0; simpa using hu3_w),
        by simpa using hu3_mem⟩
    | cons c2 rest2 =>
      have hpc3 : u3.pc = 0x3284#64 := by
        simp only [u3, Result.toState_pc, vtUlebEndBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu2_9, hu2_10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by simp only [List.length_cons] at hdst ⊢; omega) (by simp only [List.length_cons] at hdst ⊢; omega),
          decide_eq_true (by simp only [List.length_cons]; omega)]; decide
      have hread' : ∀ i < (c2 :: rest2).flatten.length, u3.getByte (W (src + c.length + i)) = (c2 :: rest2).flatten.getD i 0#8 := by
        intro i hi
        have h0 := hread (c.length + i) (by simp at hi ⊢; omega)
        have hm' : u3.getByte (W (src + c.length + i)) = s.getByte (W (src + c.length + i)) := by
          unfold MachineState.getByte
          rw [hu3_mem _ (by
            simp only [List.flatten_cons, List.length_append] at hsrc hi
            simp only [List.forall_mem_singleton, alignToDword_toNat, W,
              bv_ofNat_toNat_of_lt (by omega : src + c.length + i < 2 ^ 64)]
            have hdiv_lo : 0xfffcb0 ≤ (src + c.length + i) / 8 * 8 := by
              have hq : 0xfffcb0 / 8 ≤ (src + c.length + i) / 8 := Nat.div_le_div_right (by omega)
              exact Nat.mul_le_mul_right 8 hq |> fun h => by simpa using h
            simp only [List.length_cons] at hdst
            have hdst_hi : dst + 8 ≤ 0xfffcb0 := by omega
            omega)]
        rw [hm', show src + c.length + i = src + (c.length + i) by omega, h0, List.flatten_cons]
        rw [List.getD_eq_getElem _ _ (by simp at hi ⊢; omega : c.length + i < (c ++ (c2 :: rest2).flatten).length),
          List.getD_eq_getElem _ _ hi, List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
      obtain ⟨t, hrt, htpc, htpres, ht16, ht9, htw, htmem⟩ :=
        ih (src + c.length) (dst + 8) u3 (by simp)
          (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
          (by simp at hsrc ⊢; omega) (by omega) (by omega) (by simp only [List.length_cons] at hdst ⊢; omega) hread' hpc3
          ((hu3_p .x16 (by decide)).trans hu2_16) hu3_9
          (by rw [(hu3_p .x10 (by decide)).trans hu2_10]; congr 1; simp; omega)
      refine ⟨t, Steps.of_eq (hstep1.trans hrt) (by simp; omega) (by simp; omega), htpc,
        hu3_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht16]; congr 1; simp; omega, by rw [ht9]; congr 1; simp; omega, ?_,
        mem_trans_single hu3_mem (by simpa only [show dst + 8 + 8 * (c2 :: rest2).length = dst + 8 * (c :: c2 :: rest2).length by simp; omega] using htmem)
          (by omega) (by simp only [List.length_cons] at hdst ⊢; omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu3_w
      | succ j =>
        have := htw j (by simp at hi ⊢; omega)
        rwa [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] at this

private theorem vt_cp_run {im : Image} (hcTR : CodeAt im 0x37cc#64 vfTailRestCode) :
    ∀ (k src dst : Nat) (s : MachineState), 1 ≤ k →
      src % 8 = 0 → dst % 8 = 0 → src + 8 * k ≤ dst → dst + 8 * k ≤ 0xfffcb0 →
      s.pc = 0x37f8#64 → s.getReg .x11 = W src → s.getReg .x9 = W dst → s.getReg .x10 = W (dst + 8 * k) →
      ∃ t, Steps im s (5 * k) (5 * k) t ∧ t.pc = 0x380c#64 ∧
        RegsPreserved [.x5, .x9, .x11] s t ∧ t.getReg .x9 = W (dst + 8 * k) ∧
        (∀ i < k, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
        MemEqOutside [(dst, dst + 8 * k)] s t := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k' ih =>
    intro src dst s _ hs8 hd8 hsep hdz hpc h11 h9 h10
    let u := vtCpLoopBlk.res.toState s
    have hob : vtCpLoopBlk.res.obligs s := by
      simp only [vtCpLoopBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, h11, BitVec.add_zero]
      exact ⟨by apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega,
             by apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega⟩
    have hr := symRun_sound vtCpLoopBlk (code_slice hcTR 11 5 (by decide) (by decide) (by decide)) s hpc hob
    have hu_p : RegsPreserved [.x5, .x9, .x11] s u := SymState.regsPreserved rfl s _
    have hu_11 : u.getReg .x11 = W (src + 8) := by
      simp only [u, Result.toState_getReg, vtCpLoopBlk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [show (8#64 : Word) = W 8 from rfl]; exact W_add src 8
    have hu_9 : u.getReg .x9 = W (dst + 8) := by
      simp only [u, Result.toState_getReg, vtCpLoopBlk.res, RegFile.get, E.eval, BinOp.eval, h9]
      rw [show (8#64 : Word) = W 8 from rfl]; exact W_add dst 8
    have hu_w : u.getMem (W dst) = s.getMem (W src) := by
      simp only [u, Result.toState_getMem, vtCpLoopBlk.res, memEval, Addr.eval, E.eval, h9, h11, BitVec.add_zero, if_true]
    have hu_mem : MemEqOutside [(dst, dst + 8)] s u := by
      apply SymState.memEqOutside s _
      intro kv hk b hb
      simp only [vtCpLoopBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      have hb' := hb _ List.mem_cons_self
      rintro rfl
      simp only [Addr.eval, E.eval, h9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hb'
      omega
    cases k' with
    | zero =>
      have hpc' : u.pc = 0x380c#64 := by
        simp only [u, Result.toState_pc, vtCpLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_false (by omega)]; decide
      exact ⟨u, hr, hpc', hu_p, hu_9,
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simp [hu_w]), hu_mem⟩
    | succ k'' =>
      have hpc' : u.pc = 0x37f8#64 := by
        simp only [u, Result.toState_pc, vtCpLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega)]; decide
      obtain ⟨t, hrt, htpc, htpres, ht9, htw, htmem⟩ :=
        ih (src + 8) (dst + 8) u (by omega) (by omega) (by omega) (by omega) (by omega) hpc' hu_11 hu_9
          (by rw [(hu_p .x10 (by decide)).trans h10]; congr 1; omega)
      refine ⟨t, Steps.of_eq (hr.trans hrt) (by simp only [vtCpLoopBlk.res]; omega) (by simp only [vtCpLoopBlk.res]; omega), htpc,
        hu_p.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht9]; congr 1; omega, ?_,
        mem_trans_single hu_mem (by simpa only [show dst + 8 + 8 * (k'' + 1) = dst + 8 * (k'' + 1 + 1) by omega] using htmem)
          (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu_w
      | succ j =>
        have := htw j (by omega)
        rw [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega,
          show src + 8 + 8 * j = src + 8 * (j + 1) by omega] at this
        exact this.trans (read_away hu_mem (by omega) (.inl (by omega)))

private theorem vt_zero_run {im : Image} (hcTR : CodeAt im 0x37cc#64 vfTailRestCode)
    (off : Nat) (pc0 : Word) (hcZ : CodeAt im pc0 vtZeroLoopCode) :
    ∀ (k dst : Nat) (s : MachineState), 1 ≤ k →
      dst % 8 = 0 → dst + 8 * k ≤ MEMORY_BYTES →
      s.pc = pc0 → s.getReg .x9 = W dst → s.getReg .x10 = W (dst + 8 * k) →
      ∃ t, Steps im s (3 * k) (3 * k) t ∧ t.pc = pc0 + 12#64 ∧
        RegsPreserved [.x9] s t ∧ t.getReg .x9 = W (dst + 8 * k) ∧
        DataAt (List.replicate (8 * k) (0#8)) dst t ∧
        MemEqOutside [(dst, dst + 8 * k)] s t := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k' ih =>
    intro dst s _ hd8 hdz hpc h9 h10
    let p := vtZeroLoopBlk.res.pc.eval s + (pc0 - 0x1000#64)
    let u := vtZeroLoopBlk.res.st.toState s p
    have hob : vtZeroLoopBlk.res.obligs s := by
      simp only [vtZeroLoopBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hr : Steps im s 3 3 u := symRun_reloc vtZeroLoopBlk rfl hcZ s hpc hob
    have hu_p : RegsPreserved [.x9] s u := SymState.regsPreserved rfl s p
    have hu_9 : u.getReg .x9 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, vtZeroLoopBlk.res, RegFile.get, E.eval, BinOp.eval, h9]
      rw [show (8#64 : Word) = W 8 from rfl]; exact W_add dst 8
    have hu_z : u.getMem (W dst) = 0#64 := by
      simp only [u, SymState.toState_getMem, vtZeroLoopBlk.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero, if_true]
    have hu_mem : MemEqOutside [(dst, dst + 8)] s u := by
      apply SymState.memEqOutside s _
      intro kv hk b hb
      simp only [vtZeroLoopBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      have hb' := hb _ List.mem_cons_self
      rintro rfl
      simp only [Addr.eval, E.eval, h9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hb'
      omega
    cases k' with
    | zero =>
      have hpc' : u.pc = pc0 + 12#64 := by
        simp only [u, SymState.toState_pc, p, vtZeroLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_false (by omega)]
        change (W (0x1000 + 12) + (pc0 - 0x1000#64)) = pc0 + 12#64
        simp only [W]; bv_omega
      exact ⟨u, hr, hpc', hu_p, hu_9,
        dataAt_zeros (by omega) (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simp [hu_z]),
        hu_mem⟩
    | succ k'' =>
      have hpc' : u.pc = pc0 := by
        simp only [u, SymState.toState_pc, p, vtZeroLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega)]
        change (W 0x1000 + (pc0 - 0x1000#64)) = pc0
        simp only [W]; bv_omega
      obtain ⟨t, hrt, htpc, htpres, ht9, htz, htmem⟩ :=
        ih (dst + 8) u (by omega) (by omega) (by omega) hpc' hu_9
          (by rw [(hu_p .x10 (by decide)).trans h10]; congr 1; omega)
      refine ⟨t, Steps.of_eq (hr.trans hrt) (by omega) (by omega), htpc,
        hu_p.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht9]; congr 1; omega,
        dataAt_zeros (by omega) (fun i hi => by
          cases i with
          | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu_z
          | succ j =>
            have := htz j (by rw [List.length_replicate]; omega)
            rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega),
              show bytesToWordLE (List.replicate 8 (0#8)) = 0#64 from rfl] at this
            rwa [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] at this),
        mem_trans_single hu_mem (by simpa only [show dst + 8 + 8 * (k'' + 1) = dst + 8 * (k'' + 1 + 1) by omega] using htmem)
          (by omega) (by omega)⟩

private theorem vt_rnd_run {im : Image} (hcTR : CodeAt im 0x37cc#64 vfTailRestCode) :
    ∀ (k dst : Nat) (val step : Word) (s : MachineState), 1 ≤ k →
      dst % 8 = 0 → dst + 8 * k ≤ 0xfffda8 →
      s.pc = 0x3868#64 → s.getReg .x5 = val → s.getReg .x6 = step →
      s.getReg .x9 = W dst → s.getReg .x10 = W (dst + 8 * k) →
      ∃ t, Steps im s (4 * k) (4 * k) t ∧ t.pc = 0x3878#64 ∧
        RegsPreserved [.x5, .x9] s t ∧ t.getReg .x9 = W (dst + 8 * k) ∧
        (∀ i < k, t.getMem (W (dst + 8 * i)) = val + W i * step) ∧
        MemEqOutside [(dst, dst + 8 * k)] s t := by
  have hm := mem24
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
    intro dst val step s _ hd8 hdz hpc h5 h6 h9 h10
    let u := vtRndLoopBlk.res.toState s
    have hob : vtRndLoopBlk.res.obligs s := by
      simp only [vtRndLoopBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hr := symRun_sound vtRndLoopBlk (code_slice hcTR 39 4 (by decide) (by decide) (by decide)) s hpc hob
    have hu_p : RegsPreserved [.x5, .x9] s u := SymState.regsPreserved rfl s _
    have hu_5 : u.getReg .x5 = val + step := by
      simp only [u, Result.toState_getReg, vtRndLoopBlk.res, RegFile.get, E.eval, BinOp.eval, h5, h6]
    have hu_9 : u.getReg .x9 = W (dst + 8) := by
      simp only [u, Result.toState_getReg, vtRndLoopBlk.res, RegFile.get, E.eval, BinOp.eval, h9]
      rw [show (8#64 : Word) = W 8 from rfl]; exact W_add dst 8
    have hu_w : u.getMem (W dst) = val := by
      simp only [u, Result.toState_getMem, vtRndLoopBlk.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero, if_true, h5]
    have hu_mem : MemEqOutside [(dst, dst + 8)] s u := by
      apply SymState.memEqOutside s _
      intro kv hk b hb
      simp only [vtRndLoopBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      have hb' := hb _ List.mem_cons_self
      rintro rfl
      simp only [Addr.eval, E.eval, h9, BitVec.add_zero, W, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hb'
      omega
    cases k' with
    | zero =>
      have hpc' : u.pc = 0x3878#64 := by
        simp only [u, Result.toState_pc, vtRndLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_false (by omega)]; decide
      exact ⟨u, hr, hpc', hu_p, hu_9,
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simp [W, hu_w]), hu_mem⟩
    | succ k'' =>
      have hpc' : u.pc = 0x3868#64 := by
        simp only [u, Result.toState_pc, vtRndLoopBlk.res, E.eval, BinOp.eval, CmpOp.eval, h9, h10,
          show (8#64 : Word) = W 8 from rfl, W_add dst 8]
        rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega)]; decide
      obtain ⟨t, hrt, htpc, htpres, ht9, htw, htmem⟩ :=
        ih (dst + 8) (val + step) step u (by omega) (by omega) (by omega) hpc' hu_5
          ((hu_p .x6 (by decide)).trans h6) hu_9 (by rw [(hu_p .x10 (by decide)).trans h10]; congr 1; omega)
      refine ⟨t, Steps.of_eq (hr.trans hrt) (by simp only [vtRndLoopBlk.res]; omega) (by simp only [vtRndLoopBlk.res]; omega), htpc,
        hu_p.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht9]; congr 1; omega, ?_,
        mem_trans_single hu_mem (by simpa only [show dst + 8 + 8 * (k'' + 1) = dst + 8 * (k'' + 1 + 1) by omega] using htmem)
          (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans (by simpa [W] using hu_w)
      | succ j =>
        have h1 := htw j (by omega)
        rw [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] at h1
        rw [h1]; change val + step + W j * step = val + W (j + 1) * step
        rw [show W (j + 1) = W j + 1#64 from by rw [show (1#64 : Word) = W 1 from rfl, W_add]]
        rw [BitVec.add_mul, BitVec.one_mul]; bv_omega

private theorem vfTail_phase1 {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode)
    {s : MachineState} (hp : s.pc = 0x321c#64) (h9 : s.getReg .x9 = W 0xfff7b0)
    (hdisk : DataAt vfDiskTailPacked 0xfffe90 s)
    (hzero : ∀ a : Word, 0xfff7b0 ≤ a.toNat → a.toNat < 0xfffcb0 → s.getMem a = 0#64) :
    ∃ u4, Steps im s 159 159 u4 ∧ u4.pc = 0x3284#64 ∧
      u4.getReg .x9 = W 0xfffa70 ∧ u4.getReg .x10 = W (0xfffa70 + 8 * 32) ∧
      u4.getReg .x13 = W 0 ∧ u4.getReg .x14 = W 0xfffe70 ∧ u4.getReg .x16 = W 0xfffee0 ∧
      DataAt vfDiskTailPacked 0xfffe90 u4 ∧
      DataAt (RankBoot.part 16) 0xfff7b0 u4 ∧
      DataAt (RankBoot.part 17) 0xfff7c0 u4 ∧
      MemEqOutside [(0xfff7b0, 0xfffa70)] s u4 := by
  have hm := mem24
  -- 1. vtInitBlk (9 w @ 0x321c..0x3240): sets x14=0xfffe70, x15=0xfffe90, x16=0xfffee0, writes limit @ 0xfff7b0
  let u0 := vtInitBlk.res.toState s
  have hob0 : vtInitBlk.res.obligs s := by
    simp only [vtInitBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hr0 : Steps im s 9 9 u0 := symRun_sound vtInitBlk (code_slice hcTH 0 9 (by decide) (by decide) (by decide)) s hp hob0
  have hu0_m : MemEqOutside [(0xfff7b0, 0xfff7b8)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hk b hb
    simp only [vtInitBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    have hb' := hb _ List.mem_cons_self
    rintro rfl
    simp only [Addr.eval, E.eval, h9, BitVec.add_zero] at hb'; exact absurd hb' (by decide)
  have hu0_lim : u0.getMem (W 0xfff7b0) = (54#64 : Word) <<< 36 := by
    simp only [u0, Result.toState_getMem, vtInitBlk.res, memEval, Addr.eval, E.eval, h9, BitVec.add_zero, if_true]; rfl
  have hu0_9 : u0.getReg .x9 = W 0xfff7c0 := by
    simp only [u0, Result.toState_getReg, vtInitBlk.res, RegFile.get, E.eval, BinOp.eval, h9]; decide
  have hu0_10 : u0.getReg .x10 = W (0xfff7c0 + 16 * 9) := by
    simp only [u0, Result.toState_getReg, vtInitBlk.res, RegFile.get, E.eval, BinOp.eval, h9]; decide
  have hu0_14 : u0.getReg .x14 = W 0xfffe70 := by
    simp only [u0, Result.toState_getReg, vtInitBlk.res, RegFile.get, E.eval, BinOp.eval]
  have hu0_15 : u0.getReg .x15 = W 0xfffe90 := by
    simp only [u0, Result.toState_getReg, vtInitBlk.res, RegFile.get, E.eval, BinOp.eval]
  have hu0_16 : u0.getReg .x16 = W 0xfffee0 := by
    simp only [u0, Result.toState_getReg, vtInitBlk.res, RegFile.get, E.eval, BinOp.eval]
  have hdisk0 : DataAt vfDiskTailPacked 0xfffe90 u0 :=
    keep_data hdisk (fun a lo hi => hu0_m a (by simp; omega)) (by rw [vfDiskTailPacked_len]; decide)
  -- 2. div1 loop (9 iters, 45 steps @ 0x3240..0x3254)
  obtain ⟨u1, hr1, hu1_pc, hu1_p, hu1_15, hu1_9, hu1_div1, hu1_m, hu1_div1_z⟩ :=
    vt_div1_9 hcTH (fun off => (bytesToWord32LE ((vfDivPacked.drop off).take 4)).zeroExtend 64) u0
      (fun i hi => vfTailDisk_word32 hdisk0 (by omega)) rfl hu0_15 hu0_9 hu0_10
  have hu1_div1_val : u1.getMem (W 0xfff7d0) = (bytesToWord32LE ((vfDivPacked.drop 4).take 4)).zeroExtend 64 := by
    simpa using hu1_div1 1 (by decide)
  -- 3. vtDiv2InitBlk (2 w @ 0x3254..0x325c)
  let u2 := vtDiv2InitBlk.res.toState u1
  have hob2 : vtDiv2InitBlk.res.obligs u1 := by
    simp only [vtDiv2InitBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_9]
    exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hr2 : Steps im u1 2 2 u2 := symRun_sound vtDiv2InitBlk (code_slice hcTH 14 2 (by decide) (by decide) (by decide)) u1 hu1_pc hob2
  have hu2_m : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl u1 _
  have hu2_p : RegsPreserved [.x5, .x10] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_5 : u2.getReg .x5 = (bytesToWord32LE ((vfDivPacked.drop 4).take 4)).zeroExtend 64 := by
    simp only [u2, Result.toState_getReg, vtDiv2InitBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_9]
    simpa [show W (0xfff7c0 + 16 * 9) + 18446744073709551488#64 = W 0xfff7d0 from by decide] using hu1_div1_val
  have hu2_9 : u2.getReg .x9 = W 0xfff850 := (hu2_p .x9 (by decide)).trans hu1_9
  have hu2_10 : u2.getReg .x10 = W (0xfff850 + 16 * 32) := by
    simp only [u2, Result.toState_getReg, vtDiv2InitBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_9]; decide
  -- 4. div2 loop (32 iters, 96 steps @ 0x325c..0x3268)
  obtain ⟨u3, hr3, hu3_pc, hu3_p, hu3_9, hu3_div2, hu3_m, hu3_div2_z⟩ :=
    vt_div2_run hcTH 32 0xfff850 ((bytesToWord32LE ((vfDivPacked.drop 4).take 4)).zeroExtend 64) u2
      (by decide) (by decide) (by decide) rfl hu2_5 hu2_9 hu2_10
  have hu3_15 : u3.getReg .x15 = W 0xfffeb4 := (hu3_p .x15 (by decide)).trans ((hu2_p .x15 (by decide)).trans hu1_15)
  have hu3_16 : u3.getReg .x16 = W 0xfffee0 := (hu3_p .x16 (by decide)).trans ((hu2_p .x16 (by decide)).trans ((hu1_p .x16 (by decide)).trans hu0_16))
  have hu3_14 : u3.getReg .x14 = W 0xfffe70 := (hu3_p .x14 (by decide)).trans ((hu2_p .x14 (by decide)).trans ((hu1_p .x14 (by decide)).trans hu0_14))
  have hdisk3 : DataAt vfDiskTailPacked 0xfffe90 u3 :=
    keep_data hdisk (fun a lo hi => (hu3_m a (by simp; omega)).trans ((hu2_m a).trans ((hu1_m a (by simp; omega)).trans (hu0_m a (by simp; omega)))))
      (by rw [vfDiskTailPacked_len]; decide)
  -- 5. vtMid (7 w @ 0x3268..0x3284): lwu+sd (div[41]), lwu+sd (div[42]), vtMidCBlk (x9=0xfffa70, x13=0, x10=0xfffb70)
  have hfM0 : fetch im u3 = some (.base (.LWU .x5 .x15 0#12)) := by
    rw [CodeAt.fetch_at hcTH 19 0x0007e283#32 rfl u3 hu3_pc]; rfl
  have hrM0 := step_lwu hfM0 (a := 0xfffeb4) (by rw [hu3_15]; decide) (by decide) (by decide)
  let m1 := (u3.setReg .x5 ((u3.getWord32 (W 0xfffeb4)).zeroExtend 64)).setPC (u3.pc + 4#64)
  have hm1_pc : m1.pc = 0x326c#64 := by show u3.pc + 4#64 = _; rw [hu3_pc]; decide
  have hm1_5 : m1.getReg .x5 = (bytesToWord32LE ((vfDivPacked.drop 36).take 4)).zeroExtend 64 := by
    show (u3.getWord32 (W 0xfffeb4)).zeroExtend 64 = _
    simpa [show 0xfffe90 + 4 * 9 = 0xfffeb4 by decide] using vfTailDisk_word32 hdisk3 (i := 9) (by decide)
  have hfM1 : fetch im m1 = some (.base (.SD .x9 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcTH 20 0x0054b023#32 rfl m1 hm1_pc]; rfl
  have hrM1 := step_sd_reg hfM1 (a := 0xfffa50) (by show u3.getReg .x9 + signExtend12 0#12 = _; rw [hu3_9]; decide) (by decide) (by decide)
  let m2 := (m1.setMem (W 0xfffa50) (m1.getReg .x5)).setPC (m1.pc + 4#64)
  have hm2_pc : m2.pc = 0x3270#64 := by show m1.pc + 4#64 = _; rw [hm1_pc]; decide
  have hm2_15 : m2.getReg .x15 = W 0xfffeb4 := hu3_15
  have hfM2 : fetch im m2 = some (.base (.LWU .x5 .x15 4#12)) := by
    rw [CodeAt.fetch_at hcTH 21 0x0047e283#32 rfl m2 hm2_pc]; rfl
  have hrM2 := step_lwu hfM2 (a := 0xfffeb8) (by rw [hm2_15]; decide) (by decide) (by decide)
  let m3 := (m2.setReg .x5 ((m2.getWord32 (W 0xfffeb8)).zeroExtend 64)).setPC (m2.pc + 4#64)
  have hm3_pc : m3.pc = 0x3274#64 := by show m2.pc + 4#64 = _; rw [hm2_pc]; decide
  have hm3_5 : m3.getReg .x5 = (bytesToWord32LE ((vfDivPacked.drop 40).take 4)).zeroExtend 64 := by
    have hmw : m2.getWord32 (W 0xfffeb8) = u3.getWord32 (W 0xfffeb8) := by
      unfold MachineState.getWord32; rw [show m2.getMem (alignToDword (W 0xfffeb8)) = u3.getMem (alignToDword (W 0xfffeb8)) by
        simp only [m2, m1, MachineState.getMem_setPC, MachineState.getMem_setReg]
        exact MachineState.getMem_setMem_ne (by decide)]
    show (m2.getWord32 (W 0xfffeb8)).zeroExtend 64 = _; rw [hmw]
    simpa [show 0xfffe90 + 4 * 10 = 0xfffeb8 by decide] using vfTailDisk_word32 hdisk3 (i := 10) (by decide)
  have hfM3 : fetch im m3 = some (.base (.SD .x9 .x5 16#12)) := by
    rw [CodeAt.fetch_at hcTH 22 0x0054b823#32 rfl m3 hm3_pc]; rfl
  have hrM3 := step_sd_reg hfM3 (a := 0xfffa60) (by show u3.getReg .x9 + signExtend12 16#12 = _; rw [hu3_9]; decide) (by decide) (by decide)
  let m4 := (m3.setMem (W 0xfffa60) (m3.getReg .x5)).setPC (m3.pc + 4#64)
  have hm4_pc : m4.pc = 0x3278#64 := by show m3.pc + 4#64 = _; rw [hm3_pc]; decide
  let u4 := vtMidCBlk.res.toState m4
  have hr4c : Steps im m4 3 3 u4 := symRun_sound vtMidCBlk (code_slice hcTH 23 3 (by decide) (by decide) (by decide)) m4 hm4_pc trivial
  have hr4 : Steps im u3 7 7 u4 := Steps.of_eq ((((hrM0.trans hrM1).trans hrM2).trans hrM3).trans hr4c) (by decide) (by decide)
  have hu4_mc : ∀ q, u4.getMem q = m4.getMem q := SymState.memEq_of_nil rfl m4 _
  have hu4_pc : u4.pc = 0x3284#64 := rfl
  have hu4_m : MemEqOutside [(0xfffa50, 0xfffa68)] u3 u4 := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    have hq1 : q ≠ W 0xfffa60 := by intro e; subst e; simp at hq
    have hq2 : q ≠ W 0xfffa50 := by intro e; subst e; simp at hq
    rw [hu4_mc]; dsimp only [m4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hq1]
    dsimp only [m3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [m2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hq2]
    dsimp only [m1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu4_d41 : u4.getMem (W 0xfffa50) = (bytesToWord32LE ((vfDivPacked.drop 36).take 4)).zeroExtend 64 := by
    have hne : (W 0xfffa50 : Word) ≠ W 0xfffa60 := by decide
    rw [hu4_mc]; dsimp only [m4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne]
    dsimp only [m3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [m2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_eq]; exact hm1_5
  have hu4_d42 : u4.getMem (W 0xfffa60) = (bytesToWord32LE ((vfDivPacked.drop 40).take 4)).zeroExtend 64 := by
    rw [hu4_mc]; simp only [m4, MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
    show m3.getReg .x5 = _; exact hm3_5
  have hu4_9 : u4.getReg .x9 = W 0xfffa70 := by
    simp only [u4, Result.toState_getReg, vtMidCBlk.res, RegFile.get, E.eval, BinOp.eval]
    show u3.getReg .x9 + 0x20#64 = _; rw [hu3_9]; decide
  have hu4_10 : u4.getReg .x10 = W (0xfffa70 + 8 * 32) := by
    simp only [u4, Result.toState_getReg, vtMidCBlk.res, RegFile.get, E.eval, BinOp.eval]
    show m4.getReg .x9 + 288#64 = _
    have hm4_9 : m4.getReg .x9 = W 0xfffa50 := hu3_9
    rw [hm4_9]; decide
  have hu4_13 : u4.getReg .x13 = W 0 := by
    simp only [u4, Result.toState_getReg, vtMidCBlk.res, RegFile.get, E.eval]
  have hu4_16 : u4.getReg .x16 = W 0xfffee0 :=
    (SymState.regsPreserved (clob := [.x9, .x10, .x13]) rfl m4 _ .x16 (by decide)).trans hu3_16
  have hu4_14 : u4.getReg .x14 = W 0xfffe70 :=
    (SymState.regsPreserved (clob := [.x9, .x10, .x13]) rfl m4 _ .x14 (by decide)).trans hu3_14
  have hdisk4 : DataAt vfDiskTailPacked 0xfffe90 u4 :=
    keep_data hdisk3 (fun a lo hi => hu4_m a (by simp; omega)) (by rw [vfDiskTailPacked_len]; decide)
  have hmem4 : MemEqOutside [(0xfff7b0, 0xfffa70)] s u4 := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (hu4_m q (by simp; omega)).trans ((hu3_m q (by simp; omega)).trans ((hu2_m q).trans
      ((hu1_m q (by simp; omega)).trans (hu0_m q (by simp; omega)))))
  have hp16 : DataAt (RankBoot.part 16) 0xfff7b0 u4 := by
    intro i hi; rw [RankBoot.Tail.htop] at hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · have hfr : u4.getMem (W 0xfff7b0) = u0.getMem (W 0xfff7b0) :=
        (hu4_m _ (by simp)).trans ((hu3_m _ (by simp)).trans ((hu2_m _).trans (hu1_m _ (by simp))))
      simpa [hu0_lim] using hfr.trans (hu0_lim.trans vfLimit_val)
    · have hfr : u4.getMem (W 0xfff7b8) = s.getMem (W 0xfff7b8) :=
        (hu4_m _ (by simp)).trans ((hu3_m _ (by simp)).trans ((hu2_m _).trans
          ((hu1_m _ (by simp)).trans (hu0_m _ (by simp)))))
      simpa [hzero (W 0xfff7b8) (by decide) (by decide)] using hfr.trans (by
        rw [hzero (W 0xfff7b8) (by decide) (by decide)]; decide +kernel)
  have hp17 : DataAt (RankBoot.part 17) 0xfff7c0 u4 := by
    intro i hi; rw [RankBoot.Tail.hwide] at hi
    have heven_odd := Nat.mod_two_eq_zero_or_one i
    have hdiv_i : i / 2 < 43 := by omega
    rcases heven_odd with hev | hod
    · rw [show 0xfff7c0 + 8 * i = 0xfff7c0 + 16 * (i / 2) by omega]
      rw [show i = 2 * (i / 2) by omega, ← vfDiv_vals (i / 2) hdiv_i]
      by_cases h9' : i / 2 < 9
      · rw [if_pos h9', hu4_m _ (by simp; omega), hu3_m _ (by simp; omega), hu2_m]
        simpa using hu1_div1 (i / 2) h9'
      · by_cases h41' : i / 2 < 41
        · rw [if_neg h9', if_pos h41', hu4_m _ (by simp; omega)]
          simpa [show 0xfff7c0 + 16 * (i / 2) = 0xfff850 + 16 * (i / 2 - 9) by omega] using hu3_div2 (i / 2 - 9) (by omega)
        · rw [if_neg h9', if_neg h41']
          have : i / 2 = 41 ∨ i / 2 = 42 := by omega
          rcases this with h41 | h42
          · rw [h41]; exact hu4_d41
          · rw [h42]; exact hu4_d42
    · rw [show 0xfff7c0 + 8 * i = 0xfff7c0 + 16 * (i / 2) + 8 by omega]
      have hz_eq : bytesToWordLE ((RankBoot.part 17 |>.drop (8 * i)).take 8) = 0#64 := by
        rw [RankBoot.Tail.div_value i (by omega), if_neg (by omega)]; rfl
      rw [hz_eq]
      by_cases h9' : i / 2 < 9
      · rw [hu4_m _ (by simp; omega), hu3_m _ (by simp; omega), hu2_m, hu1_div1_z (i / 2) h9', hu0_m _ (by simp; omega)]
        exact hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
      · by_cases h41' : i / 2 < 41
        · rw [hu4_m _ (by simp; omega), show 0xfff7c0 + 16 * (i / 2) + 8 = 0xfff850 + 16 * (i / 2 - 9) + 8 by omega,
            hu3_div2_z (i / 2 - 9) (by omega), hu2_m, hu1_m _ (by simp; omega), hu0_m _ (by simp; omega)]
          exact hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
        · have : i / 2 = 41 ∨ i / 2 = 42 := by omega
          rcases this with h41 | h42
          · rw [h41]
            have hu4_d41z : u4.getMem (W 0xfffa58) = u3.getMem (W 0xfffa58) := by
              rw [hu4_mc]; dsimp only [m4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne (by decide)]
              dsimp only [m3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
              dsimp only [m2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne (by decide)]
              dsimp only [m1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
            rw [hu4_d41z, hu3_m _ (by simp), hu2_m, hu1_m _ (by simp), hu0_m _ (by simp)]
            exact hzero _ (by decide) (by decide)
          · rw [h42, hu4_m _ (by simp), hu3_m _ (by simp), hu2_m, hu1_m _ (by simp), hu0_m _ (by simp)]
            exact hzero _ (by decide) (by decide)
  exact ⟨u4, Steps.of_eq ((((hr0.trans hr1).trans hr2).trans hr3).trans hr4) (by decide) (by decide),
    hu4_pc, hu4_9, hu4_10, hu4_13, hu4_14, hu4_16, hdisk4, hp16, hp17, hmem4⟩

private theorem vtPatch_getMem_eq {u8 u9 : MachineState}
    (hu8_9 : u8.getReg .x9 = W (0xfffb70 + 8 * 16))
    (hu9_def : u9 = vtPatchBlk.res.toState u8)
    (q : Word)
    (ha1 : q ≠ W 0xfffbe0) (ha2 : q ≠ W 0xfffba8) (ha3 : q ≠ W 0xfffb80) :
    u9.getMem q = u8.getMem q := by
  simp only [hu9_def, Result.toState_getMem, vtPatchBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu8_9]
  rw [if_neg (by simpa [W] using ha1), if_neg (by simpa [W] using ha2), if_neg (by simpa [W] using ha3)]

private theorem vtPatch_getMem_2 {u8 u9 : MachineState}
    (hu8_9 : u8.getReg .x9 = W (0xfffb70 + 8 * 16))
    (hu9_def : u9 = vtPatchBlk.res.toState u8) :
    u9.getMem (W (0xfffb70 + 8 * 2)) = W 19 := by
  have h1 := congrArg (fun st => st.getMem (W (0xfffb70 + 8 * 2))) hu9_def
  rw [h1, Result.toState_getMem]
  have hn1 : W (0xfffb70 + 8 * 2) ≠ W (0xfffb70 + 8 * 16) + 18446744073709551600#64 := by
    intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hn2 : W (0xfffb70 + 8 * 2) ≠ W (0xfffb70 + 8 * 16) + 18446744073709551544#64 := by
    intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hp : W (0xfffb70 + 8 * 2) = W (0xfffb70 + 8 * 16) + 18446744073709551504#64 := rfl
  simp only [vtPatchBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu8_9]
  rw [if_neg hn1, if_neg hn2, if_pos hp]

private theorem vtPatch_getMem_7 {u8 u9 : MachineState}
    (hu8_9 : u8.getReg .x9 = W (0xfffb70 + 8 * 16))
    (hu9_def : u9 = vtPatchBlk.res.toState u8) :
    u9.getMem (W (0xfffb70 + 8 * 7)) = W 1 := by
  have h1 := congrArg (fun st => st.getMem (W (0xfffb70 + 8 * 7))) hu9_def
  rw [h1, Result.toState_getMem]
  have hn1 : W (0xfffb70 + 8 * 7) ≠ W (0xfffb70 + 8 * 16) + 18446744073709551600#64 := by
    intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hp : W (0xfffb70 + 8 * 7) = W (0xfffb70 + 8 * 16) + 18446744073709551544#64 := rfl
  simp only [vtPatchBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu8_9]
  rw [if_neg hn1, if_pos hp]

private theorem vtPatch_getMem_14 {u8 u9 : MachineState}
    (hu8_9 : u8.getReg .x9 = W (0xfffb70 + 8 * 16))
    (hu9_def : u9 = vtPatchBlk.res.toState u8) :
    u9.getMem (W (0xfffb70 + 8 * 14)) = u8.getMem (W (0xfffb70 + 8 * 14)) + W 1376 := by
  have h1 := congrArg (fun st => st.getMem (W (0xfffb70 + 8 * 14))) hu9_def
  rw [h1, Result.toState_getMem]
  have h14 : W (0xfffb70 + 8 * 16) + 18446744073709551600#64 = W (0xfffb70 + 8 * 14) := rfl
  have hstep : memEval u8 vtPatchBlk.res.st.mem (W (0xfffb70 + 8 * 14)) =
      u8.getMem (W (0xfffb70 + 8 * 16) + 18446744073709551600#64) + 1376#64 := by
    simp only [vtPatchBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu8_9]
    exact if_pos h14.symm
  rw [hstep, h14]

private theorem vfTail_info_mid_gen (f g : Nat → Word)
    (u5 u7 u8 u9 : MachineState)
    (hu8_9 : u8.getReg .x9 = W (0xfffb70 + 8 * 16))
    (hu9_def : u9 = vtPatchBlk.res.toState u8)
    (hu8_cp : ∀ j < 16, u8.getMem (W (0xfffb70 + 8 * j)) = u7.getMem (W (0xfffa70 + 8 * j)))
    (hu7_m : ∀ q, u7.getMem q = u5.getMem q)
    (hu5_i0 : ∀ i < 16, u5.getMem (W (0xfffa70 + 8 * i)) = f i)
    (hmid : ∀ j < 16, (if j = 2 then W 19 else if j = 7 then W 1 else if j = 14 then f 14 + W 1376 else f j) = g j) :
    ∀ j < 16, u9.getMem (W (0xfffb70 + 8 * j)) = g j := by
  intro j hj
  by_cases h2 : j = 2
  · subst h2; rw [← hmid 2 (by omega), if_pos rfl]; exact vtPatch_getMem_2 hu8_9 hu9_def
  · by_cases h7 : j = 7
    · subst h7; rw [← hmid 7 (by omega), if_neg h2, if_pos rfl]; exact vtPatch_getMem_7 hu8_9 hu9_def
    · by_cases h14 : j = 14
      · subst h14; rw [← hmid 14 (by omega), if_neg h2, if_neg h7, if_pos rfl]
        rw [vtPatch_getMem_14 hu8_9 hu9_def, hu8_cp 14 (by omega), hu7_m, hu5_i0 14 (by omega)]
      · rw [← hmid j hj, if_neg h2, if_neg h7, if_neg h14]
        have ha1 : W (0xfffb70 + 8 * j) ≠ W 0xfffbe0 := by
          intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        have ha2 : W (0xfffb70 + 8 * j) ≠ W 0xfffba8 := by
          intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        have ha3 : W (0xfffb70 + 8 * j) ≠ W 0xfffb80 := by
          intro e; have := congrArg BitVec.toNat e; simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        rw [vtPatch_getMem_eq hu8_9 hu9_def _ ha1 ha2 ha3, hu8_cp j hj, hu7_m, hu5_i0 j hj]

private theorem vfTail_phase2 {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode)
    (hcTR : CodeAt im 0x37cc#64 vfTailRestCode)
    {u4 : MachineState} (hu4_pc : u4.pc = 0x3284#64)
    (hu4_9 : u4.getReg .x9 = W 0xfffa70) (hu4_10 : u4.getReg .x10 = W (0xfffa70 + 8 * 32))
    (hu4_13 : u4.getReg .x13 = W 0) (hu4_14 : u4.getReg .x14 = W 0xfffe70)
    (hu4_16 : u4.getReg .x16 = W 0xfffee0)
    (hdisk4 : DataAt vfDiskTailPacked 0xfffe90 u4) :
    ∃ u11, Steps im u4 2443 2443 u11 ∧ u11.pc = 0x37ec#64 ∧
      u11.getReg .x9 = W 0xfffcb0 ∧ u11.getReg .x13 = W 1 ∧ u11.getReg .x14 = W 0xfffe70 ∧
      DataAt RankBoot.Tail.infoBlock 0xfffa70 u11 ∧
      MemEqOutside [(0xfffa70, 0xfffcb0)] u4 u11 := by
  have hm := mem24
  -- 6. ULEB pass 0: 32 values, 124 bytes (1276 steps)
  let c0 := (ulebChunks vfInfoPacked).take 32
  let c1 := (ulebChunks vfInfoPacked).drop 32
  have hc0_len : c0.length = 32 := by simp [c0, vfInfo_chunks_len]
  have hc1_len : c1.length = 24 := by simp [c1, vfInfo_chunks_len]
  have hc0_bytes : c0.flatten.length = 124 := vfInfo_pass0_bytes
  have hc1_bytes : c1.flatten.length = 106 := vfInfo_pass1_bytes
  have hc01 : c0.flatten ++ c1.flatten = vfInfoPacked := by
    rw [← List.flatten_append, List.take_append_drop]
    have : ∀ bs, (ulebChunks bs).flatten = bs := by
      intro bs; unfold ulebChunks
      have hgo : ∀ acc rem, (ulebChunks.go acc rem).flatten = acc.reverse ++ rem := by
        intro acc rem; induction rem generalizing acc with
        | nil => cases acc <;> simp [ulebChunks.go]
        | cons b rest ih =>
          unfold ulebChunks.go
          split
          · simp only [List.flatten_cons, List.reverse_cons, List.append_assoc, List.nil_append]
            rw [ih []]; simp
          · rw [ih (b :: acc)]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      simpa using hgo [] bs
    exact this vfInfoPacked
  have hread_info : ∀ i < 230, u4.getByte (W (0xfffee0 + i)) = vfInfoPacked.getD i 0#8 := by
    intro i hi
    rw [show 0xfffee0 + i = 0xfffe90 + (80 + i) by omega, vfTailDisk_byte hdisk4 (by omega)]
    simp only [vfDiskTailPacked]
    rw [List.append_assoc, List.append_assoc,
      List.getD_eq_getElem _ _ (by simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len, poolRleNibbleBytes_len]; omega),
      List.getD_eq_getElem _ _ (by simp [vfInfoPacked_len]; omega)]
    rw [List.getElem_append_right (by simp [vfDivPacked_len]; omega)]
    rw [List.getElem_append_right (by simp [vfDivPacked_len, foldDescBytes_len]; omega)]
    rw [List.getElem_append_left (by simp [vfDivPacked_len, foldDescBytes_len, vfInfoPacked_len]; omega)]
    exact getElem_congr_idx (by simp [vfDivPacked_len, foldDescBytes_len]; omega)
  obtain ⟨u5, hr5, hu5_pc, hu5_p, hu5_16, hu5_9, hu5_i0, hu5_m⟩ :=
    vt_uleb_outer_run hcTH hcTR c0 0xfffee0 0xfffa70 u4 (by rw [hc0_len]; decide)
      (fun c hc => vfInfo_chunks_wf c (List.mem_of_mem_take hc))
      (by rw [hc0_bytes]; decide) (by decide) (by decide) (by rw [hc0_len]; decide)
      (fun i hi => by
        rw [hc0_bytes] at hi; rw [hread_info i (by omega), ← hc01]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hc0_bytes, hc1_bytes]; omega : i < (c0.flatten ++ c1.flatten).length),
          List.getD_eq_getElem _ _ (by rw [hc0_bytes]; omega : i < c0.flatten.length),
          List.getElem_append_left (by rw [hc0_bytes]; omega)])
      hu4_pc hu4_16 hu4_9 (by rw [hc0_len]; exact hu4_10)
  -- 7. vtBrDone (not taken, x13=0) + vtCpInit (2 w) + cp loop (16 iters, 80 steps)
  let u6 := vtBrDoneBlk.res.toState u5
  have hr6 : Steps im u5 1 1 u6 := symRun_sound vtBrDoneBlk (code_slice hcTR 8 1 (by decide) (by decide) (by decide)) u5 hu5_pc trivial
  have hu5_13 : u5.getReg .x13 = W 0 := (hu5_p .x13 (by decide)).trans hu4_13
  have hu6_pc : u6.pc = 0x37f0#64 := by
    simp only [u6, Result.toState_pc, vtBrDoneBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu5_13]; decide
  have hu6_m : ∀ q, u6.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  let u7 := vtCpInitBlk.res.toState u6
  have hr7 : Steps im u6 2 2 u7 := symRun_sound vtCpInitBlk (code_slice hcTR 9 2 (by decide) (by decide) (by decide)) u6 hu6_pc trivial
  have hu7_m : ∀ q, u7.getMem q = u5.getMem q := fun q => (SymState.memEq_of_nil rfl u6 _ q).trans (hu6_m q)
  have hu7_p : RegsPreserved [.x10, .x11] u6 u7 := SymState.regsPreserved rfl u6 _
  have hu6_9 : u6.getReg .x9 = W 0xfffb70 := by
    simp only [u6, Result.toState_getReg, vtBrDoneBlk.res, RegFile.get, E.eval]
    rw [hu5_9, hc0_len]
  have hu7_11 : u7.getReg .x11 = W 0xfffa70 := by
    simp only [u7, Result.toState_getReg, vtCpInitBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_9]; decide
  have hu7_9 : u7.getReg .x9 = W 0xfffb70 := (hu7_p .x9 (by decide)).trans hu6_9
  have hu7_10 : u7.getReg .x10 = W (0xfffb70 + 8 * 16) := by
    simp only [u7, Result.toState_getReg, vtCpInitBlk.res, RegFile.get, E.eval, BinOp.eval, hu6_9]; decide
  obtain ⟨u8, hr8, hu8_pc, hu8_p, hu8_9, hu8_cp, hu8_m⟩ :=
    vt_cp_run hcTR 16 0xfffa70 0xfffb70 u7 (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl hu7_11 hu7_9 hu7_10
  -- WAIT: cp_loop reads info[0..15] from 0xfffa70 — wait! 0xfffb70 - 256 = 0xfffa70!
  -- Let's double-check vtCpInit: addi x11, x9, -256 -> x9=0xfffb70 => x11=0xfffa70!
  -- 8. vtPatchBlk (9 w @ 0x380c..0x3830) + jal x0, 0x3284
  have hu8_16 : u8.getReg .x16 = W (0xfffee0 + 124) :=
    (hu8_p .x16 (by decide)).trans ((hu7_p .x16 (by decide)).trans
      ((SymState.regsPreserved (clob := []) rfl u5 _ .x16 (by simp)).trans (by rw [hu5_16, hc0_bytes])))
  have hu8_14 : u8.getReg .x14 = W 0xfffe70 :=
    (hu8_p .x14 (by decide)).trans ((hu7_p .x14 (by decide)).trans
      ((SymState.regsPreserved (clob := []) rfl u5 _ .x14 (by simp)).trans ((hu5_p .x14 (by decide)).trans hu4_14)))
  let u9 := vtPatchBlk.res.toState u8
  have hob9 : vtPatchBlk.res.obligs u8 := by
    simp only [vtPatchBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu8_9]
    refine ⟨?_, ?_, ?_⟩ <;> exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hr9 : Steps im u8 9 9 u9 := symRun_sound vtPatchBlk (code_slice hcTR 16 9 (by decide) (by decide) (by decide)) u8 hu8_pc hob9
  have hfJ9 : fetch im u9 = some (.base (.JAL .x0 2095700#21)) := by
    rw [CodeAt.fetch_at hcTR 25 0xa55ff06f#32 rfl u9 rfl]; rfl
  have hrJ9 := step_jal hfJ9
  let u10 := (u9.setReg .x0 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 2095700#21)
  have hu10_pc : u10.pc = 0x3284#64 := jal_pc_eq 0x3830#64 rfl (by decide)
  have hu10_m : ∀ q, u10.getMem q = u9.getMem q := fun _ => jal_getMem
  have hu9_p : RegsPreserved [.x5, .x10, .x13] u8 u9 := SymState.regsPreserved rfl u8 _
  have hu9_m : MemEqOutside [(0xfffb80, 0xfffbe8)] u8 u9 := by
    apply SymState.memEqOutside u8 _
    intro kv hk b hb
    simp only [vtPatchBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hb' := hb _ List.mem_cons_self
    rcases hk with rfl | rfl | rfl <;> (rintro rfl; simp only [Addr.eval, E.eval, BinOp.eval, hu8_9] at hb'; exact absurd hb' (by decide))
  have hu10_9 : u10.getReg .x9 = W 0xfffbf0 := (jal_getReg_ne (by decide)).trans ((hu9_p .x9 (by decide)).trans hu8_9)
  have hu10_10 : u10.getReg .x10 = W (0xfffbf0 + 8 * c1.length) := by
    rw [jal_getReg_ne (by decide), hc1_len]; simp only [u9, Result.toState_getReg, vtPatchBlk.res, RegFile.get, E.eval, BinOp.eval, hu8_9]; decide
  have hu10_13 : u10.getReg .x13 = W 1 := by
    rw [jal_getReg_ne (by decide)]; simp only [u9, Result.toState_getReg, vtPatchBlk.res, RegFile.get, E.eval]
  have hu10_16 : u10.getReg .x16 = W (0xfffee0 + 124) := (jal_getReg_ne (by decide)).trans ((hu9_p .x16 (by decide)).trans hu8_16)
  have hu10_14 : u10.getReg .x14 = W 0xfffe70 := (jal_getReg_ne (by decide)).trans ((hu9_p .x14 (by decide)).trans hu8_14)
  -- 9. ULEB pass 1: 24 values, 106 bytes (1074 steps)
  have hread_info1 : ∀ i < c1.flatten.length, u10.getByte (W (0xfffee0 + 124 + i)) = c1.flatten.getD i 0#8 := by
    intro i hi
    rw [hc1_bytes] at hi
    have hmeq : u10.getByte (W (0xfffee0 + 124 + i)) = u4.getByte (W (0xfffee0 + 124 + i)) := by
      have ha_lt : 0xfffee0 + 124 + i < 2 ^ 64 := by omega
      unfold MachineState.getByte
      rw [hu10_m, hu9_m _ (by simp only [List.forall_mem_singleton, alignToDword_toNat, W, bv_ofNat_toNat_of_lt ha_lt]; omega),
        hu8_m _ (by simp only [List.forall_mem_singleton, alignToDword_toNat, W, bv_ofNat_toNat_of_lt ha_lt]; omega),
        hu7_m, hu5_m _ (by simp only [List.forall_mem_singleton, alignToDword_toNat, W, bv_ofNat_toNat_of_lt ha_lt]; rw [hc0_len]; omega)]
    rw [hmeq, show 0xfffee0 + 124 + i = 0xfffee0 + (124 + i) by omega, hread_info (124 + i) (by omega), ← hc01]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hc0_bytes, hc1_bytes]; omega : 124 + i < (c0.flatten ++ c1.flatten).length),
      List.getD_eq_getElem _ _ (by rw [hc1_bytes]; omega : i < c1.flatten.length),
      List.getElem_append_right (by rw [hc0_bytes]; omega)]
    exact getElem_congr_idx (by rw [hc0_bytes]; omega)
  obtain ⟨u11, hr11, hu11_pc, hu11_p, _, hu11_9, hu11_i1, hu11_m⟩ :=
    vt_uleb_outer_run hcTH hcTR c1 (0xfffee0 + 124) 0xfffbf0 u10 (by rw [hc1_len]; decide)
      (fun c hc => vfInfo_chunks_wf c (List.mem_of_mem_drop hc))
      (by rw [hc1_bytes]) (by decide) (by decide) (by rw [hc1_len])
      hread_info1 hu10_pc hu10_16 hu10_9 hu10_10
  have hu11_13 : u11.getReg .x13 = W 1 := (hu11_p .x13 (by decide)).trans hu10_13
  have hu11_9' : u11.getReg .x9 = W 0xfffcb0 := by rw [hu11_9, hc1_len]
  have hu11_14 : u11.getReg .x14 = W 0xfffe70 := (hu11_p .x14 (by decide)).trans hu10_14
  have hmem11 : MemEqOutside [(0xfffa70, 0xfffcb0)] u4 u11 := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (hu11_m q (by simp; rw [hc1_len]; omega)).trans ((hu10_m q).trans
      ((hu9_m q (by simp; omega)).trans ((hu8_m q (by simp; omega)).trans ((hu7_m q).trans
        (hu5_m q (by simp; rw [hc0_len]; omega))))))
  have hinfo11 : DataAt RankBoot.Tail.infoBlock 0xfffa70 u11 := by
    intro i hi; rw [RankBoot.Tail.hmeta] at hi
    by_cases h32 : i < 32
    · have hfr : u11.getMem (W (0xfffa70 + 8 * i)) = u5.getMem (W (0xfffa70 + 8 * i)) :=
        (hu11_m _ (by simp; rw [hc1_len]; omega)).trans ((hu10_m _).trans
          ((hu9_m _ (by simp; omega)).trans ((hu8_m _ (by simp; omega)).trans (hu7_m _))))
      rw [hfr, hu5_i0 i (by rw [hc0_len]; exact h32), ← vfInfo_pass0_vals i h32]
      have hce : c0.getD i [] = (ulebChunks vfInfoPacked).getD i [] := by
        dsimp only [c0]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, vfInfo_chunks_len]; omega),
          List.getD_eq_getElem _ _ (by rw [vfInfo_chunks_len]; omega), List.getElem_take]
      rw [hce]
    · by_cases h48 : i < 48
      · let j := i - 32
        have hfr : u11.getMem (W (0xfffa70 + 8 * i)) = u9.getMem (W (0xfffb70 + 8 * j)) := by
          rw [show 0xfffa70 + 8 * i = 0xfffb70 + 8 * j by omega]
          exact (hu11_m _ (by simp; rw [hc1_len]; omega)).trans (hu10_m _)
        rw [hfr, show i = 32 + j by omega]
        exact vfTail_info_mid_gen
          (fun i => W (ulebDecode (c0.getD i [])))
          (fun j => bytesToWordLE ((RankBoot.Tail.infoBlock.drop (8 * (32 + j))).take 8))
          u5 u7 u8 u9 hu8_9 rfl hu8_cp hu7_m (fun i hi => hu5_i0 i (by rw [hc0_len]; omega))
          (fun j hj => by
            have hce : ∀ k < 16, c0.getD k [] = (ulebChunks vfInfoPacked).getD k [] := fun k hk => by
              rw [show c0 = (ulebChunks vfInfoPacked).take 32 from rfl,
                List.getD_eq_getElem _ _ (by rw [List.length_take, vfInfo_chunks_len]; omega),
                List.getD_eq_getElem _ _ (by rw [vfInfo_chunks_len]; omega), List.getElem_take]
            rw [← vfInfo_mid_vals j hj, hce j hj, hce 14 (by decide),
              ← vfInfo_pass0_vals j (by omega), ← vfInfo_pass0_vals 14 (by decide)])
          j (by omega)
      · let j := i - 48
        rw [show 0xfffa70 + 8 * i = 0xfffbf0 + 8 * j by omega,
          hu11_i1 j (by rw [hc1_len]; omega), show i = 48 + j by omega, ← vfInfo_pass1_vals j (by omega)]
        have hce : c1.getD j [] = (ulebChunks vfInfoPacked).getD (32 + j) [] := by
          dsimp only [c1]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_drop, vfInfo_chunks_len]; omega),
            List.getD_eq_getElem _ _ (by rw [vfInfo_chunks_len]; omega), List.getElem_drop]
        rw [hce]
  have hsteps2 : Steps im u4 2443 2443 u11 :=
    Steps.of_eq ((((((hr5.trans hr6).trans hr7).trans hr8).trans hr9).trans hrJ9).trans hr11)
      (by rw [hc0_len, hc1_len, hc0_bytes, hc1_bytes])
      (by rw [hc0_len, hc1_len, hc0_bytes, hc1_bytes])
  exact ⟨u11, hsteps2, hu11_pc, hu11_9', hu11_13, hu11_14, hinfo11, hmem11⟩

theorem vfTail_install {im : Image}
    (hcTH : CodeAt im 0x321c#64 vfTailHeadCode)
    (hcTR : CodeAt im 0x37cc#64 vfTailRestCode)
    {s : MachineState} (hp : s.pc = 0x321c#64) (h9 : s.getReg .x9 = W 0xfff7b0)
    (hrnd : DataAt vfRndPacked 0xfffe70 s)
    (hdisk : DataAt vfDiskTailPacked 0xfffe90 s)
    (hzero : ∀ a : Word, 0xfff7b0 ≤ a.toNat → a.toNat < 0xfffcb0 → s.getMem a = 0#64) :
    ∃ t, Steps im s vfTail2Steps vfTail2Steps t ∧ t.pc = 0x34d4#64 ∧
      DataAt RankBoot.Tail.layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨u4, hr04, hu4_pc, hu4_9, hu4_10, hu4_13, hu4_14, hu4_16, hdisk4, hp16_4, hp17_4, hmem4⟩ :=
    vfTail_phase1 hcTH hp h9 hdisk hzero
  obtain ⟨u11, hr511, hu11_pc, hu11_9', hu11_13, hu11_14, hinfo11, hmem11⟩ :=
    vfTail_phase2 hcTH hcTR hu4_pc hu4_9 hu4_10 hu4_13 hu4_14 hu4_16 hdisk4
  -- 10. vtBrDone (taken, x13=1) + vtGapInit (1 w) + gap loop (17 iters, 51 steps)
  let u12 := vtBrDoneBlk.res.toState u11
  have hr12 : Steps im u11 1 1 u12 := symRun_sound vtBrDoneBlk (code_slice hcTR 8 1 (by decide) (by decide) (by decide)) u11 hu11_pc trivial
  have hu12_pc : u12.pc = 0x3834#64 := by
    simp only [u12, Result.toState_pc, vtBrDoneBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu11_13]; decide
  have hu12_m : ∀ q, u12.getMem q = u11.getMem q := SymState.memEq_of_nil rfl u11 _
  let u13 := vtGapInitBlk.res.toState u12
  have hr13 : Steps im u12 1 1 u13 := symRun_sound vtGapInitBlk (code_slice hcTR 26 1 (by decide) (by decide) (by decide)) u12 hu12_pc trivial
  have hu13_m : ∀ q, u13.getMem q = u11.getMem q := fun q => (SymState.memEq_of_nil rfl u12 _ q).trans (hu12_m q)
  have hu12_9 : u12.getReg .x9 = W 0xfffcb0 := by
    simp only [u12, Result.toState_getReg, vtBrDoneBlk.res, RegFile.get, E.eval]
    exact hu11_9'
  have hu13_9 : u13.getReg .x9 = W 0xfffcb0 :=
    (SymState.regsPreserved (clob := [.x10]) rfl u12 _ .x9 (by decide)).trans hu12_9
  have hu13_10 : u13.getReg .x10 = W (0xfffcb0 + 8 * 17) := by
    simp only [u13, Result.toState_getReg, vtGapInitBlk.res, RegFile.get, E.eval, BinOp.eval, hu12_9]; decide
  obtain ⟨u14, hr14, hu14_pc, hu14_p, hu14_9, hu14_gap, hu14_m⟩ :=
    vt_zero_run hcTR 27 0x3838#64 (code_slice hcTR 27 3 (by decide) (by decide) (by decide))
      17 0xfffcb0 u13 (by decide) (by decide) (by decide) rfl hu13_9 hu13_10
  have hu14_14 : u14.getReg .x14 = W 0xfffe70 :=
    (hu14_p .x14 (by decide)).trans ((SymState.regsPreserved (clob := [.x10]) rfl u12 _ .x14 (by decide)).trans
      ((SymState.regsPreserved (clob := []) rfl u11 _ .x14 (by simp)).trans hu11_14))
  -- 11. vtRndInit (9 w @ 0x3844..0x3868) + rnd loop (12 iters, 48 steps) + vtPadInit (4 w) + pad loop (74 iters, 222 steps) + jal 0x2b70
  have hrnd14 : DataAt vfRndPacked 0xfffe70 u14 :=
    keep_data hrnd (fun a lo hi => by
      have hm_le : 0xfffe70 ≤ a.toNat := by omega
      have h0 : u4.getMem a = s.getMem a := hmem4 a (by simp; omega)
      have h1 : u11.getMem a = u4.getMem a := hmem11 a (by simp; omega)
      have h2 : u13.getMem a = u11.getMem a := hu13_m a
      have h3 : u14.getMem a = u13.getMem a := hu14_m a (by simp; omega)
      rw [h3, h2, h1, h0])
      (by rw [vfRndPacked_len]; decide)
  -- vtRndInit (9 w @ 0x3844..0x3868): ld+sd (rnd[0]), ld+sd (rnd[1]), ld (rnd[2]), vtRndTailBlk (4 w)
  have hu14_9' : u14.getReg .x9 = W 0xfffd38 := by rw [hu14_9]
  have hr14_pc : u14.pc = 0x3844#64 := by rw [hu14_pc]; decide
  have hfR0 : fetch im u14 = some (.base (.LD .x5 .x14 0#12)) := by
    rw [CodeAt.fetch_at hcTR 30 0x00073283#32 rfl u14 hr14_pc]; rfl
  have hrR0 := step_ld_reg hfR0 (a := 0xfffe70) (by rw [hu14_14]; decide) (by decide) (by decide)
  let r1 := (u14.setReg .x5 (u14.getMem (W 0xfffe70))).setPC (u14.pc + 4#64)
  have hr1_pc : r1.pc = 0x3848#64 := by show u14.pc + 4#64 = _; rw [hr14_pc]; decide
  have hr1_5 : r1.getReg .x5 = bytesToWordLE (vfRndPacked.take 8) := by
    simp only [r1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)]
    simpa using hrnd14 0 (by rw [vfRndPacked_len]; decide)
  have hfR1 : fetch im r1 = some (.base (.SD .x9 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcTR 31 0x0054b023#32 rfl r1 hr1_pc]; rfl
  have hrR1 := step_sd_reg hfR1 (a := 0xfffd38) (by show u14.getReg .x9 + signExtend12 0#12 = _; rw [hu14_9']; decide) (by decide) (by decide)
  let r2 := (r1.setMem (W 0xfffd38) (r1.getReg .x5)).setPC (r1.pc + 4#64)
  have hr2_pc : r2.pc = 0x384c#64 := by show r1.pc + 4#64 = _; rw [hr1_pc]; decide
  have hfR2 : fetch im r2 = some (.base (.LD .x5 .x14 8#12)) := by
    rw [CodeAt.fetch_at hcTR 32 0x00873283#32 rfl r2 hr2_pc]; rfl
  have hrR2 := step_ld_reg hfR2 (a := 0xfffe78) (by show u14.getReg .x14 + signExtend12 8#12 = _; rw [hu14_14]; decide) (by decide) (by decide)
  let r3 := (r2.setReg .x5 (r2.getMem (W 0xfffe78))).setPC (r2.pc + 4#64)
  have hr3_pc : r3.pc = 0x3850#64 := by show r2.pc + 4#64 = _; rw [hr2_pc]; decide
  have hr3_5 : r3.getReg .x5 = bytesToWordLE ((vfRndPacked.drop 8).take 8) := by
    have hm : r2.getMem (W 0xfffe78) = u14.getMem (W 0xfffe78) := by
      simp only [r2, r1, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact MachineState.getMem_setMem_ne (by decide)
    show r2.getMem (W 0xfffe78) = _; rw [hm]
    simpa using hrnd14 1 (by rw [vfRndPacked_len]; decide)
  have hfR3 : fetch im r3 = some (.base (.SD .x9 .x5 8#12)) := by
    rw [CodeAt.fetch_at hcTR 33 0x0054b423#32 rfl r3 hr3_pc]; rfl
  have hrR3 := step_sd_reg hfR3 (a := 0xfffd40) (by show u14.getReg .x9 + signExtend12 8#12 = _; rw [hu14_9']; decide) (by decide) (by decide)
  let r4 := (r3.setMem (W 0xfffd40) (r3.getReg .x5)).setPC (r3.pc + 4#64)
  have hr4_pc : r4.pc = 0x3854#64 := by show r3.pc + 4#64 = _; rw [hr3_pc]; decide
  have hfR4 : fetch im r4 = some (.base (.LD .x5 .x14 16#12)) := by
    rw [CodeAt.fetch_at hcTR 34 0x01073283#32 rfl r4 hr4_pc]; rfl
  have hrR4 := step_ld_reg hfR4 (a := 0xfffe80) (by show u14.getReg .x14 + signExtend12 16#12 = _; rw [hu14_14]; decide) (by decide) (by decide)
  let r5 := (r4.setReg .x5 (r4.getMem (W 0xfffe80))).setPC (r4.pc + 4#64)
  have hr5_pc : r5.pc = 0x3858#64 := by show r4.pc + 4#64 = _; rw [hr4_pc]; decide
  have hr5_5 : r5.getReg .x5 = bytesToWordLE ((vfRndPacked.drop 16).take 8) := by
    have hm : r4.getMem (W 0xfffe80) = u14.getMem (W 0xfffe80) := by
      dsimp only [r4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne (by decide)]
      dsimp only [r3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      dsimp only [r2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne (by decide)]
      dsimp only [r1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    show r4.getMem (W 0xfffe80) = _; rw [hm]
    simpa using hrnd14 2 (by rw [vfRndPacked_len]; decide)
  let u15 := vtRndTailBlk.res.toState r5
  have hr15t : Steps im r5 4 4 u15 := symRun_sound vtRndTailBlk (code_slice hcTR 35 4 (by decide) (by decide) (by decide)) r5 hr5_pc trivial
  have hr15 : Steps im u14 9 9 u15 := Steps.of_eq (((((hrR0.trans hrR1).trans hrR2).trans hrR3).trans hrR4).trans hr15t) (by decide) (by decide)
  have hu15_mc : ∀ q, u15.getMem q = r5.getMem q := SymState.memEq_of_nil rfl r5 _
  have hu15_pc : u15.pc = 0x3868#64 := rfl
  have hu15_p : RegsPreserved [.x5, .x6, .x9, .x10] u14 u15 := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x9 ∧ r ≠ .x10 := by simpa using hr
    exact (SymState.regsPreserved (clob := [.x6, .x9, .x10]) rfl r5 _ r (by simp [hne])).trans (by
      dsimp only [r5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.1.symm]
      dsimp only [r4]; rw [MachineState.getReg_setPC]
      change r3.getReg r = u14.getReg r
      dsimp only [r3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.1.symm]
      dsimp only [r2]; rw [MachineState.getReg_setPC]
      change r1.getReg r = u14.getReg r
      dsimp only [r1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.1.symm])
  have hu15_m : MemEqOutside [(0xfffd38, 0xfffd48)] u14 u15 := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    have hq1 : q ≠ W 0xfffd40 := by intro e; subst e; simp at hq
    have hq2 : q ≠ W 0xfffd38 := by intro e; subst e; simp at hq
    rw [hu15_mc]; dsimp only [r5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [r4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hq1]
    dsimp only [r3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [r2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hq2]
    dsimp only [r1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu15_r0 : u15.getMem (W 0xfffd38) = bytesToWordLE (vfRndPacked.take 8) := by
    have hne : (W 0xfffd38 : Word) ≠ W 0xfffd40 := by decide
    rw [hu15_mc]; dsimp only [r5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [r4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne]
    dsimp only [r3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [r2]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_eq]; exact hr1_5
  have hu15_r1 : u15.getMem (W 0xfffd40) = bytesToWordLE ((vfRndPacked.drop 8).take 8) := by
    rw [hu15_mc]; dsimp only [r5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    dsimp only [r4]; rw [MachineState.getMem_setPC, MachineState.getMem_setMem_eq]; exact hr3_5
  have hu15_5 : u15.getReg .x5 = bytesToWordLE ((vfRndPacked.drop 16).take 8) :=
    (SymState.regsPreserved (clob := [.x6, .x9, .x10]) rfl r5 _ .x5 (by decide)).trans hr5_5
  have hu15_6 : u15.getReg .x6 = (3#64 : Word) <<< 56 := by
    simp only [u15, Result.toState_getReg, vtRndTailBlk.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hu15_9 : u15.getReg .x9 = W 0xfffd48 := by
    simp only [u15, Result.toState_getReg, vtRndTailBlk.res, RegFile.get, E.eval, BinOp.eval]
    show r5.getReg .x9 + 0x10#64 = _
    have hr5_9 : r5.getReg .x9 = W 0xfffd38 := hu14_9'
    rw [hr5_9]; decide
  have hu15_10 : u15.getReg .x10 = W (0xfffd48 + 8 * 12) := by
    simp only [u15, Result.toState_getReg, vtRndTailBlk.res, RegFile.get, E.eval, BinOp.eval]
    show r5.getReg .x9 + 0x70#64 = _
    have hr5_9 : r5.getReg .x9 = W 0xfffd38 := hu14_9'
    rw [hr5_9]; decide
  obtain ⟨u16, hr16, hu16_pc, hu16_p, hu16_9, hu16_rnd, hu16_m⟩ :=
    vt_rnd_run hcTR 12 0xfffd48 (bytesToWordLE ((vfRndPacked.drop 16).take 8)) ((3#64 : Word) <<< 56) u15
      (by decide) (by decide) (by decide) rfl hu15_5 hu15_6 hu15_9 hu15_10
  have hrnd16 : DataAt vfRndPacked 0xfffe70 u16 :=
    keep_data hrnd14 (fun a lo hi => (hu16_m a (by simp; omega)).trans (hu15_m a (by simp; omega)))
      (by rw [vfRndPacked_len]; decide)
  have hu16_14 : u16.getReg .x14 = W 0xfffe70 := (hu16_p .x14 (by decide)).trans ((hu15_p .x14 (by decide)).trans hu14_14)
  let u17 := vtPadInitBlk.res.toState u16
  have hob17 : vtPadInitBlk.res.obligs u16 := by
    simp only [vtPadInitBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu16_9, hu16_14, BitVec.add_zero]
    exact ⟨accessValid_of_nat _ 8 (by decide) (by decide), accessValid_of_nat _ 8 (by decide) (by decide)⟩
  have hr17 : Steps im u16 4 4 u17 := symRun_sound vtPadInitBlk (code_slice hcTR 43 4 (by decide) (by decide) (by decide)) u16 hu16_pc hob17
  have hu17_m : MemEqOutside [(0xfffda8, 0xfffdb0)] u16 u17 := by
    apply SymState.memEqOutside u16 _
    intro kv hk b hb
    simp only [vtPadInitBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    have hb' := hb _ List.mem_cons_self
    rintro rfl
    simp only [Addr.eval, E.eval, hu16_9, BitVec.add_zero] at hb'; exact absurd hb' (by decide)
  have hu17_r14 : u17.getMem (W 0xfffda8) = bytesToWordLE ((vfRndPacked.drop 24).take 8) := by
    simp only [u17, Result.toState_getMem, vtPadInitBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu16_9, hu16_14, BitVec.add_zero, if_true]
    simpa [show W 0xfffe70 + 24#64 = W (0xfffe70 + 8 * 3) from by decide] using hrnd16 3 (by rw [vfRndPacked_len]; decide)
  have hu17_9 : u17.getReg .x9 = W 0xfffdb0 := by
    simp only [u17, Result.toState_getReg, vtPadInitBlk.res, RegFile.get, E.eval, BinOp.eval, hu16_9]; decide
  have hu17_10 : u17.getReg .x10 = W (0xfffdb0 + 8 * 74) := by
    simp only [u17, Result.toState_getReg, vtPadInitBlk.res, RegFile.get, E.eval, BinOp.eval, hu16_9]; decide
  obtain ⟨u18, hr18, hu18_pc, _, _, hu18_pad, hu18_m⟩ :=
    vt_zero_run hcTR 47 0x3888#64 (code_slice hcTR 47 3 (by decide) (by decide) (by decide))
      74 0xfffdb0 u17 (by decide) (by decide) (by decide) rfl hu17_9 hu17_10
  have hfJ18 : fetch im u18 = some (.base (.JAL .x0 2096192#21)) := by
    rw [CodeAt.fetch_at hcTR 50 0xc41ff06f#32 rfl u18 (by rw [hu18_pc]; decide)]; rfl
  have hrJ18 := step_jal hfJ18
  let t := (u18.setReg .x0 (u18.pc + 4#64)).setPC (u18.pc + signExtend21 2096192#21)
  have ht_pc : t.pc = 0x34d4#64 := jal_pc_eq 0x3894#64 (by rw [hu18_pc]; decide) (by decide)
  have ht_m : ∀ q, t.getMem q = u18.getMem q := fun _ => jal_getMem
  -- Frame outside [0xfff7b0, 0x1000000)
  have hmem_out : MemEqOutside [(0xfff7b0, 0x1000000)] s t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m q).trans ((hu18_m q (by simp; omega)).trans ((hu17_m q (by simp; omega)).trans
      ((hu16_m q (by simp; omega)).trans ((hu15_m q (by simp; omega)).trans ((hu14_m q (by simp; omega)).trans
        ((hu13_m q).trans ((hmem11 q (by simp; omega)).trans (hmem4 q (by simp; omega)))))))))
  -- Assemble DataAt RankBoot.Tail.layout 0xfff7b0 t
  have ht_layout : DataAt RankBoot.Tail.layout 0xfff7b0 t := by
    unfold RankBoot.Tail.layout
    have hp16 : DataAt (RankBoot.part 16) 0xfff7b0 t :=
      keep_data hp16_4 (fun a lo hi => by
        rw [RankBoot.Tail.htop] at hi
        exact (ht_m a).trans ((hu18_m a (by simp; omega)).trans ((hu17_m a (by simp; omega)).trans
          ((hu16_m a (by simp; omega)).trans ((hu15_m a (by simp; omega)).trans ((hu14_m a (by simp; omega)).trans
            ((hu13_m a).trans (hmem11 a (by simp; omega)))))))))
        (by rw [RankBoot.Tail.htop]; decide)
    have hp17 : DataAt (RankBoot.part 17) 0xfff7c0 t :=
      keep_data hp17_4 (fun a lo hi => by
        rw [RankBoot.Tail.hwide] at hi
        exact (ht_m a).trans ((hu18_m a (by simp; omega)).trans ((hu17_m a (by simp; omega)).trans
          ((hu16_m a (by simp; omega)).trans ((hu15_m a (by simp; omega)).trans ((hu14_m a (by simp; omega)).trans
            ((hu13_m a).trans (hmem11 a (by simp; omega)))))))))
        (by rw [RankBoot.Tail.hwide]; decide)
    have hinfo : DataAt RankBoot.Tail.infoBlock 0xfffa70 t :=
      keep_data hinfo11 (fun a lo hi => by
        rw [RankBoot.Tail.hmeta] at hi
        exact (ht_m a).trans ((hu18_m a (by simp; omega)).trans ((hu17_m a (by simp; omega)).trans
          ((hu16_m a (by simp; omega)).trans ((hu15_m a (by simp; omega)).trans ((hu14_m a (by simp; omega)).trans
            (hu13_m a)))))))
        (by rw [RankBoot.Tail.hmeta]; decide)
    have hgap : DataAt (List.replicate 136 0) 0xfffcb0 t :=
      keep_data hu14_gap (fun a lo hi => by
        rw [List.length_replicate] at hi
        exact (ht_m a).trans ((hu18_m a (by simp; omega)).trans
          ((hu17_m a (by simp; omega)).trans ((hu16_m a (by simp; omega)).trans (hu15_m a (by simp; omega))))))
        (by rw [List.length_replicate]; decide)
    have hrnds : DataAt RankBoot.Tail.rounds 0xfffd38 t := by
      intro i hi; rw [RankBoot.Tail.hrnd] at hi
      have hfr17 : t.getMem (W (0xfffd38 + 8 * i)) = u17.getMem (W (0xfffd38 + 8 * i)) :=
        (ht_m _).trans (hu18_m _ (by simp; omega))
      rw [hfr17, ← vfRnd_vals i (by omega)]
      by_cases h0 : i = 0
      · subst h0; simp only [if_true, Nat.mul_zero, Nat.add_zero]
        exact (hu17_m _ (by simp)).trans ((hu16_m _ (by simp)).trans hu15_r0)
      · by_cases h1 : i = 1
        · subst h1; simp only [h0, if_false, if_true]
          exact (hu17_m _ (by simp)).trans ((hu16_m _ (by simp)).trans hu15_r1)
        · by_cases h14 : i < 14
          · simp only [h0, h1, h14, if_false, if_true]
            rw [hu17_m _ (by simp; omega), show 0xfffd38 + 8 * i = 0xfffd48 + 8 * (i - 2) by omega]
            exact hu16_rnd (i - 2) (by omega)
          · have hi14 : i = 14 := by omega
            subst hi14
            simp only [show (14 : Nat) ≠ 0 by decide, show (14 : Nat) ≠ 1 by decide,
              show ¬ ((14 : Nat) < 14) by decide, if_false]
            exact hu17_r14
    have hpad : DataAt (List.replicate 592 0) 0xfffdb0 t := fun i hi => (ht_m _).trans (hu18_pad i hi)
    have hrp := joinData hrnds hpad (by rw [RankBoot.Tail.hrnd]) (by rw [RankBoot.Tail.hrnd])
    have hgrp := joinData hgap hrp (by rw [List.length_replicate]) (by rw [List.length_replicate])
    have higrp := joinData hinfo hgrp (by rw [RankBoot.Tail.hmeta]) (by rw [RankBoot.Tail.hmeta])
    have hp17igrp := joinData hp17 higrp (by rw [RankBoot.Tail.hwide]) (by rw [RankBoot.Tail.hwide])
    exact joinData hp16 hp17igrp (by rw [RankBoot.Tail.htop]) (by rw [RankBoot.Tail.htop])
  have hsteps : Steps im s vfTail2Steps vfTail2Steps t := by
    have hchain := hr04 |>.trans hr511 |>.trans hr12 |>.trans hr13
      |>.trans hr14 |>.trans hr15 |>.trans hr16 |>.trans hr17 |>.trans hr18 |>.trans hrJ18
    exact Steps.of_eq hchain (by decide) (by decide)
  exact ⟨t, hsteps, ht_pc, ht_layout, hmem_out⟩

private abbrev fg0Code2 : List (BitVec 32) := vfFoldGlueCode2.take 7
private abbrev fg1Code2 : List (BitVec 32) := (vfFoldGlueCode2.drop 8).take 2

shrincs_block vfEntryBlk := symRun {} vfEntryCode 0x1000#64 1
shrincs_block fg0Blk2    := symRun {} fg0Code2    0x28d8#64 7
shrincs_block fg1Blk2    := symRun {} fg1Code2    0x28f8#64 2
private abbrev vm0Code2 : List (BitVec 32) := vfMainA2.take 5
private abbrev vm1Code2 : List (BitVec 32) := (vfMainA2.drop 6).take 3
private abbrev vm2Code2 : List (BitVec 32) := vfMainB2.take 3
shrincs_block vm0Blk2    := symRun {} vm0Code2    0x2b50#64 5
shrincs_block vm1Blk2    := symRun {} vm1Code2    0x2b68#64 3
shrincs_block vm2Blk2    := symRun {} vm2Code2    0x1308#64 3
shrincs_block vfExitBlk  := symRun {} vfExitCode  0x34d4#64 4
theorem verifyBoot_core {im : Image}
    (hcE : CodeAt im 0x1000#64 [0x0d9010ef#32])
    (hcH : CodeAt im 0x28d8#64 vfHandoffCode2)
    (hcX : CodeAt im 0x34d4#64 vfBootExtCode2)
    (hcK : CodeAt im 0x30c8#64 vfHoleCode2)
    (hcA : CodeAt im 0x2b50#64 vfMainA2)
    (hcB : CodeAt im 0x1308#64 vfMainB2)
    {s : MachineState} (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = W 0xfffcb0)
    (hdisk : DataAt vfDiskPacked2 0xfffcb0 s)
    (hzero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffcb0 → s.getMem a = 0#64) :
    ∃ t, Steps im s 100458 105588 t ∧ t.pc = Survive.VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = W STACK_TOP ∧
      DataAt verifyData 0xff3c90 t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨hmeta, hlc, hmasks, hcw, hrnd, htail⟩ := vfDisk2_slices hdisk
  -- Code slices
  have hcFG : CodeAt im 0x28d8#64 vfFoldGlueCode2 := code_slice hcH 0 12 (by decide) (by decide) (by decide)
  have hcFT : CodeAt im 0x2908#64 FoldGen.tabCode := code_slice hcH 12 28 (by decide) (by decide) (by decide)
  have hcPRH : CodeAt im 0x2978#64 rleNibbleHeadCode := code_slice hcH 40 17 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x34d4#64 vfExitCode := code_slice hcX 0 4 (by decide) (by decide) (by decide)
  have hcSub : CodeAt im 0x34e4#64 bootDpSub := code_slice hcX 4 167 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x34e4#64 copyWordsCode := code_slice hcSub 0 8 (by decide) (by decide) (by decide)
  have hcRow : CodeAt im 0x3504#64 dpRowCode := code_slice hcSub 8 80 (by decide) (by decide) (by decide)
  have hcChain : CodeAt im 0x3644#64 dpChainCode := code_slice hcSub 88 26 (by decide) (by decide) (by decide)
  have hcDp : CodeAt im 0x36ac#64 buildAllDpCode := code_slice hcSub 114 53 (by decide) (by decide) (by decide)
  have hcPRR : CodeAt im 0x3780#64 rleNibbleRestCode := code_slice hcX 171 19 (by decide) (by decide) (by decide)
  have hcTR : CodeAt im 0x37cc#64 vfTailRestCode := code_slice hcX 190 51 (by decide) (by decide) (by decide)
  have hcCW : CodeAt im 0x30c8#64 cwCode2 := code_slice hcK 0 85 (by decide) (by decide) (by decide)
  have hcTH : CodeAt im 0x321c#64 vfTailHeadCode := code_slice hcK 85 32 (by decide) (by decide) (by decide)
  -- 1. Entry jump 0x1000 -> 0x28d8 (1 step)
  have hrE := symRun_sound vfEntryBlk hcE s hpc trivial
  let u0 := vfEntryBlk.res.toState s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_2 : u0.getReg .x2 = W 0xfffcb0 := hsp
  -- 2. FoldGlue2 part 0 (7w) + jal FoldGen.tab (odd fold table at 0xff3c90)
  have hrFG0 := symRun_sound fg0Blk2 (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 rfl trivial
  let u1 := fg0Blk2.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2 : u1.getReg .x2 = W 0xfffebc := by
    change u0.getReg .x2 + 0x20c#64 = _; rw [hu0_2]; decide
  have hfF1 : fetch im u1 = some (.base (.JAL .x1 20#21)) := by
    rw [CodeAt.fetch_at hcFG 7 0x014000ef#32 rfl u1 rfl]; rfl
  have hjF1 := step_jal hfF1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 20#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xfffebc + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have hm1 : v1.getHalfword (W (0xfffebc + 2 * i)) = s.getHalfword (W (0xfffebc + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, show 0xfffebc + 2 * i = 0xfffe90 + 2 * (22 + i) by omega,
      half_of_dataAt htail (by decide) (by decide) (22 + i) (by rw [vfDiskTailPacked_len]; omega)]
    have hdo : ∀ j < 9, (extractHalfword (bytesToWordLE ((vfDiskTailPacked.drop (8 * ((22 + j) / 4))).take 8)) ((22 + j) % 4)).toNat = FoldGen.descOdd.getD j 0 := by
      decide +kernel
    exact hdo i hi
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffebc) (ds := FoldGen.descOdd)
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
  -- 3. FoldGlue2 part 1 (2w) + jal FoldGen.tab (even fold table at 0xff42a0) + j 0x2b50
  have hrFG1 := symRun_sound fg1Blk2 (code_slice hcFG 8 2 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  let u2 := fg1Blk2.res.toState sF1
  have hu2_m : ∀ q, u2.getMem q = sF1.getMem q := SymState.memEq_of_nil rfl sF1 _
  have hfF2 : fetch im u2 = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hcFG 10 0x008000ef#32 rfl u2 rfl]; rfl
  have hjF2 := step_jal hfF2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 8#21)
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xfffece + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have hm2 : v2.getHalfword (W (0xfffece + 2 * i)) = s.getHalfword (W (0xfffece + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [hm2, show 0xfffece + 2 * i = 0xfffebc + 2 * (9 + i) by omega,
      show 0xfffebc + 2 * (9 + i) = 0xfffe90 + 2 * (31 + i) by omega,
      half_of_dataAt htail (by decide) (by decide) (31 + i) (by rw [vfDiskTailPacked_len]; omega)]
    have hde : ∀ j < 9, (extractHalfword (bytesToWordLE ((vfDiskTailPacked.drop (8 * ((31 + j) / 4))).take 8)) ((31 + j) % 4)).toNat = FoldGen.descEven.getD j 0 := by
      decide +kernel
    exact hde i hi
  -- Wait: 0xfffebc + 18 = 0xfffec... wait: descEven is at 0xfffebc + 18 = 0xfffcce? NO! 0xfffebc + 0x12 = 0xfffece!
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffece) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x2900#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc' : sF2.pc = 0x2904#64 := jal_ret_eq hsF2_pc (by decide) 0x2900#64 rfl (by decide)
  have hfFJ : fetch im sF2 = some (.base (.JAL .x0 588#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0x24c0006f#32 rfl sF2 hsF2_pc']; rfl
  have hjFJ := step_jal hfFJ
  let sF := (sF2.setReg .x0 (sF2.pc + 4#64)).setPC (sF2.pc + signExtend21 588#21)
  have hsF_pc : sF.pc = 0x2b50#64 := jal_pc_eq 0x2904#64 hsF2_pc' (by decide)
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
  -- 4. vfMainA2 @ 0x2b50: copy metadata (4w -> 0xfea4c0), copy lits+consts (6w -> 0xff2568), j 0x1308
  have hrM0 := symRun_sound vm0Blk2 (code_slice hcA 0 5 (by decide) (by decide) (by decide)) sF hsF_pc trivial
  let m0 := vm0Blk2.res.toState sF
  have hm0_m : ∀ q, m0.getMem q = sF.getMem q := SymState.memEq_of_nil rfl sF _
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 2432#21)) := by
    rw [CodeAt.fetch_at hcA 5 0x181000ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 2432#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfffcb0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x2b64#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x2b68#64 := jal_ret_eq hsM1_pc (by decide) 0x2b64#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := s) hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  have hrM1a := symRun_sound vm1Blk2 (code_slice hcA 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1 := vm1Blk2.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 2416#21)) := by
    rw [CodeAt.fetch_at hcA 9 0x171000ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 2416#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, hsM2_10, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffcd0) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x2b74#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x2b78#64 := jal_ret_eq hsM2_pc (by decide) 0x2b74#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := s) hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  have hfMAJ : fetch im sM2 = some (.base (.JAL .x0 2090896#21)) := by
    rw [CodeAt.fetch_at hcA 10 0xf90fe06f#32 rfl sM2 hsM2_pc']; rfl
  have hjMAJ := step_jal hfMAJ
  let sMAJ := (sM2.setReg .x0 (sM2.pc + 4#64)).setPC (sM2.pc + signExtend21 2090896#21)
  have hsMAJ_pc : sMAJ.pc = 0x1308#64 := jal_pc_eq 0x2b78#64 hsM2_pc' (by decide)
  -- 5. vfMainB2 @ 0x1308: poolRleNibble (-> 0xfe9cc0), buildAllDp, j 0x30c8
  have hrM2a := symRun_sound vm2Blk2 (code_slice hcB 0 3 (by decide) (by decide) (by decide)) sMAJ hsMAJ_pc trivial
  let m2 := vm2Blk2.res.toState sMAJ
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := fun q => (SymState.memEq_of_nil rfl sMAJ _ q).trans jal_getMem
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 5732#21)) := by
    rw [CodeAt.fetch_at hcB 3 0x664010ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 5732#21)
  have htail_v : DataAt vfDiskTailPacked 0xfffe90 vM2 :=
    keep_data htail (fun a lo hi =>
      (jal_getMem).trans ((hm2_m a).trans ((hsM2_m a (by simp; omega)).trans ((jal_getMem).trans
        ((hm1_m a).trans ((hsM1_m a (by simp; omega)).trans ((jal_getMem).trans
          ((hm0_m a).trans (hsF_m a (by simp; omega))))))))))
      (by rw [vfDiskTailPacked_len]; decide)
  obtain ⟨sM3, hrM3, hsM3_pc, hsM3_dB, hsM3_m⟩ :=
    poolRleNibble_run hcPRH hcPRR (s := vM2) (jal_pc_eq 0x1314#64 rfl (by decide))
      (by
        dsimp only [vM2]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        change sMAJ.getReg .x10 + 0x2c6#64 = _
        have h10 : sMAJ.getReg .x10 = sM2.getReg .x10 := jal_getReg_ne (by decide)
        rw [h10, hsM2_10]; decide)
      (by
        dsimp only [vM2]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        rfl) htail_v
  have hsM3_pc' : sM3.pc = 0x1318#64 := jal_ret_eq hsM3_pc (by decide) 0x1314#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 9108#21)) := by
    rw [CodeAt.fetch_at hcB 4 0x394020ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 9108#21)
  have hcSub : CodeAt im 0x34e4#64 bootDpSub := code_slice hcX 4 167 (by decide) (by decide) (by decide)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    buildAllDp_run hcSub (s := vM3) (jal_pc_eq 0x1318#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x131c#64 := jal_ret_eq hsM4_pc (by decide) 0x1318#64 hsM3_pc' (by decide)
  have hsM4_m_s : MemEqOutside [(0xfe9cc0, 0xfffcb0)] s sM4 := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (hsM4_m q (by simp; omega)).trans ((jal_getMem).trans
      ((hsM3_m q (by simp; omega)).trans ((jal_getMem).trans ((hm2_m q).trans
        ((hsM2_m q (by simp; omega)).trans ((jal_getMem).trans ((hm1_m q).trans
          ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans ((hm0_m q).trans (hsF_m q (by simp; omega))))))))))))
  have hsM4_pool : DataAt PairedDisk.pool 0xfe9cc0 sM4 := by
    have hdB : DataAt PairedDisk.dataBytes 0xfe9cc0 sM4 :=
      keep_data hsM3_dB (fun a lo hi => (hsM4_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans jal_getMem)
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
      dataAt_zeros (by decide) (fun i hi => by
        have hlt : 0xff2598 + 8 * i < 2 ^ 64 := by omega
        have hmem_eq : sM4.getMem (W (0xff2598 + 8 * i)) = s.getMem (W (0xff2598 + 8 * i)) :=
          (hsM4_m _ (by simp [W]; omega)).trans ((jal_getMem).trans
            ((hsM3_m _ (by simp [W]; omega)).trans ((jal_getMem).trans
              ((hm2_m _).trans ((hsM2_m _ (by simp [W]; omega)).trans
                ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by simp [W]; omega)).trans
                  ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by simp [W]; omega))))))))))))
        exact hmem_eq.trans (hzero _ (by rw [W, bv_ofNat_toNat_of_lt hlt]; omega)
          (by rw [W, bv_ofNat_toNat_of_lt hlt]; omega)))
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
  -- 6. Jump to cwCode2 @ 0x30c8
  have hsM4_masks : DataAt RankBoot.masks 0xfffd00 sM4 :=
    keep_data hmasks (fun a lo _ => hsM4_m_s a (by simp; omega)) (by decide)
  have hsM4_cw : DataAt RankBoot.CwGen.packet 0xfffd10 sM4 :=
    keep_data hcw (fun a lo _ => hsM4_m_s a (by simp; omega)) (by decide)
  have hsM4_rnd : DataAt vfRndPacked 0xfffe70 sM4 :=
    keep_data hrnd (fun a lo _ => hsM4_m_s a (by simp; omega)) (by rw [vfRndPacked_len]; decide)
  have hsM4_tail : DataAt vfDiskTailPacked 0xfffe90 sM4 :=
    keep_data htail (fun a lo _ => hsM4_m_s a (by simp; omega)) (by rw [vfDiskTailPacked_len]; decide)
  have hfJ1 : fetch im sM4 = some (.base (.JAL .x0 7596#21)) := by
    rw [CodeAt.fetch_at hcB 5 0x5ad0106f#32 rfl sM4 hsM4_pc']; rfl
  have hjJ1 := step_jal hfJ1
  let sJ1 := (sM4.setReg .x0 (sM4.pc + 4#64)).setPC (sM4.pc + signExtend21 7596#21)
  have hsJ1_pc : sJ1.pc = 0x30c8#64 := jal_pc_eq 0x131c#64 hsM4_pc' (by decide)
  obtain ⟨sC, hrC, hsC_pc, hsC_mk, hsC_cw, hsC_m, _, hsC_9⟩ :=
    cw_install2 hcCW hsJ1_pc (fun i hi => (jal_getMem).trans (hsM4_masks i hi))
      (fun i hi => (jal_getMem).trans (hsM4_cw i hi))
  -- 7. vfTail_install (0x321c -> 0x37cc -> 0x34d4)
  have hsC_rnd : DataAt vfRndPacked 0xfffe70 sC :=
    keep_data hsM4_rnd (fun a lo _ => (hsC_m a (by simp; omega)).trans jal_getMem) (by rw [vfRndPacked_len]; decide)
  have hsC_tail : DataAt vfDiskTailPacked 0xfffe90 sC :=
    keep_data hsM4_tail (fun a lo _ => (hsC_m a (by simp; omega)).trans jal_getMem) (by rw [vfDiskTailPacked_len]; decide)
  have hsC_zero : ∀ a : Word, 0xfff7b0 ≤ a.toNat → a.toNat < 0xfffcb0 → sC.getMem a = 0#64 :=
    fun a lo hi =>
      (hsC_m a (by simp; omega)).trans ((jal_getMem).trans
        ((hsM4_m a (by simp; omega)).trans ((jal_getMem).trans
          ((hsM3_m a (by simp; omega)).trans ((jal_getMem).trans
            ((hm2_m a).trans ((hsM2_m a (by simp; omega)).trans ((jal_getMem).trans
              ((hm1_m a).trans ((hsM1_m a (by simp; omega)).trans ((jal_getMem).trans
                ((hm0_m a).trans ((hsF_m a (by simp; omega)).trans (hzero a (by omega) hi))))))))))))))
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ :=
    vfTail_install hcTH hcTR hsC_pc hsC_9 hsC_rnd hsC_tail hsC_zero
  -- 8. vfExit @ 0x34d4 (4w: ra = 0x1004, sp = 0xfa0000, j 0x2210)
  have hrEX := symRun_sound vfExitBlk hcEX sR hsR_pc trivial
  let t := vfExitBlk.res.toState sR
  have ht_m : ∀ q, t.getMem q = sR.getMem q := SymState.memEq_of_nil rfl sR _
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m q).trans ((hsR_m q (by simp; omega)).trans ((hsC_m q (by simp; omega)).trans jal_getMem))
  have ht_m_s : MemEqOutside [(0xfe9cc0, 0x1000000)] s t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m_sM4 q (by simp; omega)).trans (hsM4_m_s q (by simp; omega))
  have ht_pool : DataAt PairedDisk.pool 0xfe9cc0 t :=
    keep_data hsM4_pool (fun a lo hi => ht_m_sM4 a (by rw [PairedDisk.pool_len] at hi; simp; omega))
      (by rw [PairedDisk.pool_len]; decide)
  have ht_data : DataAt verifyData 0xff3c90 t := by
    rw [DpBoot.original]
    have hf : DataAt DpBoot.folds 0xff3c90 t :=
      keep_data hsM4_folds (fun a _ hi => ht_m_sM4 a (by rw [DpBoot.folds_len] at hi; simp; omega))
        (by rw [DpBoot.folds_len]; decide)
    have htb : DataAt DpBoot.tables 0xff4a40 t :=
      keep_data hsM4_tabs (fun a _ hi => ht_m_sM4 a (by rw [DpBoot.table_bytes] at hi; simp; omega))
        (by rw [DpBoot.table_bytes]; decide)
    have hmk : DataAt RankBoot.masks 0xffcf70 t :=
      keep_data hsC_mk (fun a _ hi => (ht_m a).trans (hsR_m a (by rw [RankBoot.masks_len] at hi; simp; omega)))
        (by rw [RankBoot.masks_len]; decide)
    have hsC_rk : DataAt RankBoot.ranks 0xffcf80 sC := by rw [← RankBoot.cw_ranks]; exact hsC_cw
    have hrk : DataAt RankBoot.ranks 0xffcf80 t :=
      keep_data hsC_rk (fun a _ hi => (ht_m a).trans (hsR_m a (by rw [RankBoot.ranks_len] at hi; simp; omega)))
        (by rw [RankBoot.ranks_len]; decide)
    have htl : DataAt RankBoot.Tail.layout 0xfff7b0 t := fun i hi => (ht_m _).trans (hsR_tail i hi)
    have hft : DataAt DpBoot.fixedTail 0xffcf70 t := by
      rw [RankBoot.orig, show RankBoot.rest = RankBoot.Tail.layout from rfl]
      have hcwt := joinData hrk htl (by rw [RankBoot.ranks_len]) (by rw [RankBoot.ranks_len])
      exact joinData hmk hcwt (by rw [RankBoot.masks_len]) (by rw [RankBoot.masks_len])
    exact joinData (joinData hf htb (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len]))
      hft (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
  have hsteps : Steps im s 100458 105588 t := by
    have hchain := hrE |>.trans hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2
      |>.trans hrF2 |>.trans hjFJ |>.trans hrM0 |>.trans hjM0 |>.trans hrM1
      |>.trans hrM1a |>.trans hjM1 |>.trans hrM2 |>.trans hjMAJ |>.trans hrM2a |>.trans hjM2
      |>.trans hrM3 |>.trans hjM3 |>.trans hrM4 |>.trans hjJ1 |>.trans hrC |>.trans hrR |>.trans hrEX
    exact Steps.of_eq hchain
      (by unfold FoldGen.tabSteps vfTail2Steps poolRleNibbleSteps; decide)
      (by unfold FoldGen.tabCycles vfTail2Steps poolRleNibbleSteps; decide)
  exact ⟨t, hsteps, rfl, rfl, rfl, ht_data, ht_pool, ht_m_s⟩

def signBootEntry : BitVec 32 := 0x0e10606f#32
def signLzGlueCode : List (BitVec 32) := [
  0x01000537#32, 0x9cb50513#32, 0x00ff35b7#32, 0x97058593#32, 0x00ff4637#32, 0xc9060613#32, 0xa95fd16f#32, 0x00fff537#32,
  0x5a050513#32, 0x010005b7#32, 0x9f058593#32, 0x01000637#32, 0xa7dfd16f#32]
def signFoldGlueCode : List (BitVec 32) := [
  0x01000137#32, 0xa4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32,
  0xc39f90ef#32, 0x03500613#32, 0x00600693#32, 0xc2df90ef#32]
def signMainCode : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x4b4000ef#32, 0x00ff25b7#32, 0x56858593#32,
  0x00600613#32, 0x4a4000ef#32, 0x01000537#32, 0xa6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x448000ef#32,
  0x650000ef#32]
def signExitCode : List (BitVec 32) := [
  0x00fea137#32, 0xcc010113#32, 0xaa1f906f#32]
def signBootLin : List (BitVec 32) :=
  signLzGlueCode ++ signFoldGlueCode ++ signMainCode ++ RankBoot.sgCode ++ signExitCode
def signBootExtCode : List (BitVec 32) := poolRleCode ++ bootDpSub
theorem signBootExtCode_len : signBootExtCode.length = 184 := by
  simp only [signBootExtCode, List.length_append, bootDpSub_len]; rfl
def signDiskNat : Nat := 0x6d89b0cc09610589612e09702000280aca28801071a956c0004c0a571260280a5a27801f1249ba4010280a60240a502d001402408b1959a3c01402d5f200440ac31d801f823a26c01f0248dc60102809e3f00702d04c09d0d78959f0c0102409d02809775001178a50240ad40260240ff0440ff0440b5074fa68025aa00402592000240a602009eb026c800aa24a200f124942e01402e05000200ac0348016a24037f95935c0102409e15000200ac3ef8012a2403e1958b7d0102409d0193010f389d02409d22004025ec0002009d02409600de010a40a171280200a70d70960200ff0200e50c209ab82b0b90949fbb018025d1d001982d0800964000803408a8959fb70140259500402e06000c20a0402a0488014024b500e924910401402d001d010d38a4f8267b2001ff239fb401ff248952d002d02c0314010c209d0a44951b00f925aeb001c024dc00f82483dd5002d025096095045e016f26792c064995020c8802802401d9957bab30029025af250d1d010c209c0100c825438001e224d598014024d925ea27040050252557010c209d1000a92cff259e00ff25ea2809e094113d1f0000046624403cf126402659c001402d640009609d0730999a2297c00002cf2238310000dad2a000982ae00a05339d9c0040421923dabf200096aea006402de721802a02700140334e00c022b8e0009634c00580250248964e00402c1a40010920a48022af20008e35400540258c00e5251900592b403627004022ac00008bfe10050a6c9540262700802c16b00108e0a4c021da100000888905802608e0a51e000108e0a4c022d0000084c940056425a00008e0a428e00108e0a48022900000823b0402609603a096f22409a09766600109a0a2500040236c00007f084005083b92e821220008e0a30119700208e0a44021d92c00007aa28006076c9405dd019f2e0809930551400208e0a4320000d8034025f8231c5c00029f2e0826a308e0992c227000662767260d0001572adad28802ef2398ec00020640bc210000b038c000a8af40090640c4c021b028c0009ed740060640c48022a8c000992340050640ac1360010640a4402268c000944b400597257c000640a42710010640a4c021af28c0008f694006064095fa000640a164215b40013329a6298022e0c00089b5400504d4940248010640a49d58010640a4402260c00084ca8005064095ef000640a41110010640a44021ae20c0007c8640060640953a000640a44320010640a4220000ada0c00506409828140103a0a1ef2a0640a12c21064094dc20102606409613e2da0203a89438b8010640949bc000026625403b03a09740262d00402d046097082601809c0e4e011324c0110000b4098000ab24500a01d396056195e0004042fe20c022eb8000a8815005402d8c21802a0168014033f0008022ea8000a86ad005d72504a096f000402c0ca8010320a4402380009c8d50049725510003e0a0f422403578120000b3db00009c34900a572540267800802c0b180102e0a4c022eb00009701048026470002a0a5480002e0a48022ab0000926f50059725f32102a0a221e80102e0a440226b00008e320402a096d90003b8a0036000005a5005ff25340002e09cc021b2350000888d5000000036000002420e02a0a49ab00102e0a44022b5000083b7d00502a095de0002a0a402509a02e09a4021b17500007bb7b006ec240ccd0102a0a305db01e0338000120000b0f5000702a098257f00029f2f05a00102a0ab2c2202a0945a00102700000e02ff230f753402f723b4097802ef23b0ef600202019d4800fb25c000c72b0d4001a428afc7a000a7be500601489c020199f42309d80002ff324023c0219de6500257253f00e5258000402c0b6801c032e620c021af37a00098320540264900a527ff27e82212e801c0324f208022c0219378500297257900e5253422f52924e001c03230004023c0218edc01402220000000ec044b2975295af001c032a620c021ae77a000892d50069724024601e7250800cd2c9c400180320b208022f7a000844b50058d2403e8018b268d2b02096802403260004023b7a0007c25b0054d240d090167265c284000000612d805023000007000020000ad37a000700b18235f2126df01402501001c280480010f291000022a00000204032c2200700122234800102700000a02102314c954020823afc7980000000000ad33200a0000000000002d006022110c092a0358252700502524004825210040251e0038251b0030251800282557212023120018250f0010250c0008250900282104689205000821044093d5cf91043092ffffc8d0b11788150705509a32c30e6503f92406150000fa0eec0efa01090540977ff5a2cba9ee830605389601009c2de001c9889be421cc38426bc456c06c0000a0746084304fbb4d0189825df491179b22986f507903d5589cd763010100ad1c00e0259c00f02601009c2b40010100c501000100b5130001009e2aff6e028021c7709500288002ce8898131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e40071d9b22a46f4c3503af2cddb70180258e00a0252b0098259f209029d38091d2d8960a35ffb3b0041821c1779525e001602bffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d1a1b225cadf9a0033825c23795b7e001d3a995c5e795d03492c4309bd3499ed3389309e01600050fe05c070c8f0429202210226ae85e3f0314220233229962fd14e5069967cb03f5a4ad13cc376100042bdf17cf3894d2d09320c6318c6301046318083188430c202282210c64020c2418c411080101082108c42088640214842908428c42010422181f42118c210088840884219906020c642a4e5314850294842148421085031464211f4e92906201955451463199580045150051515500004155564410140501a555551f4140501a41b956a5641941a41b55795ea95a51b403c81a8728187621104924104804924912494410080080091049489251249001100120028924a6891f149224a241448052100a68926244b49a22522494c904c4400b440689551c062145656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d0921f649244909249224a249249120b052222d249249249a492249b690a052324924db6d249249b370a4924936e3692124904920028900a364929d6892e221ecb61920808080604010206082306010302090507060501020209030607070203001100110c09020304090006081fd0a891042517ffff3fd77f05d1329a18710860275117720760364126421663065045413542254315640550544144421f34432444146504606341534243433344235513760370725162425243424432451f226612a081717152615351544155316621a180827073606450654066308008601f17610760266116620660356125621563056044613462246314640460536143621f33632364136503606261526242633264227512860260716161625163416431651f219611808051705260435044405530762026381448e63803470f66000500031e122247492559e74902580f77000500040dd03a94bbf3fba89cca254052ae35c56ae50dd062947ed0000000031807088009d098947c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e11f17cea1b51f2d1b49602e09
def vfDiskNat : Nat := 0x2d00000300110c092a000003000608082700000300060808240000030006080821000003000608081e000003000608081b000003000608081800000300060808150000030006080812000003000608080f000003000608080c00000300060808090000030006080805000004050706060100000408080604ffffc8d0b11788150000000000017ed00000000332c30e6500000000000106150000fa0eec0efa010000000000147c6f007ff5a2cba9ee830000003ffff9398d2aff6eb000ff7b200000000000002de000000000000001380000000000ff6eb0cc38426bc456c06c0000a0746084304fbb4d0189825df49100000001986f50790000000000000000000000000000d763000000000000018e000000000000002b0000000000000016000000000000001c000000000000019c000000000000000935ffb3b000ffc1880000000000002b4000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a00000000000000001000000000000b7e000000000000001bb000000000000003600000000000000150000000000000013000000000000020000000000000000092aff6eb000ff7b20000000000000288000000000000003c00000131000ff81b8d23818d8b39fdef400009be01d11e644b94bacf7fd0e400700000001a46f4c350000000000000002000000000000ddb7000000000000018e000000000000002b0000000000000016000000000000000900000000000003e0000000000000000a35ffb3b000ffc18800000000000025e000000000000002000000000000ffc190ae5748521abe9a960000bbf41bdf082605a7cf980d669c3d000000015cadf9a0000000000000000c000000000000b7e000000000000001bb000000000000003600000000000000150000000000000000000000000000020000000000000000090000000009e01600050fe05c13cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376113cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000007018710860275117720760364126421663065045413542254315640550544144423443244414650460634153424343334423551376037072516242524342443245226612a081717152615351544155316621a1808270736064506540663080086017610760266116620660356125621563056044613462246314640460536143623363236413650360626152624263326422751286026071616162516341643165219611808051705260435044405530762026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def signDisk : List Byte := Lz.natBytes 2656 signDiskNat
abbrev signDiskBase : Nat := 0xfff5a0
theorem signDisk_len : signDisk.length = 2656 := Lz.natBytes_length _ _
theorem signDiskNat_lt : signDiskNat < 2 ^ (8 * 2656) := by decide +kernel
def signPreNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
def signMidNat : Nat := signPreNat + (signDiskNat <<< (8 * 52272))
def signEndNat : Nat := signMidNat % 2 ^ (8 * 53376) + (vfDiskNat <<< (8 * 53376))
theorem signLz1_run :
    Lz.lzRunE 54928 4896 4896 (signDiskNat <<< (8 * 52272)) 53339 0 = some signMidNat := by
  decide +kernel
theorem signLz2_run :
    Lz.lzRun 54928 54928 signMidNat 52272 53376 = some signEndNat := by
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
private abbrev slz1Code    : List (BitVec 32) := signLzGlueCode.take 6
private abbrev slz2Code    : List (BitVec 32) := (signLzGlueCode.drop 7).take 5
private abbrev sfg0Code    : List (BitVec 32) := signFoldGlueCode.take 8
private abbrev sfg1Code    : List (BitVec 32) := (signFoldGlueCode.drop 9).take 2
private abbrev sm0Code     : List (BitVec 32) := signMainCode.take 5
private abbrev sm1Code     : List (BitVec 32) := (signMainCode.drop 6).take 3
private abbrev sm2Code     : List (BitVec 32) := (signMainCode.drop 10).take 5
shrincs_block sgEntryBlk := symRun {} sgEntryCode 0x1000#64 1
shrincs_block slz1Blk    := symRun {} slz1Code    0x78e0#64 6
shrincs_block slz2Blk    := symRun {} slz2Code    0x78fc#64 5
shrincs_block sfg0Blk    := symRun {} sfg0Code    0x7914#64 8
shrincs_block sfg1Blk    := symRun {} sfg1Code    0x7938#64 2
shrincs_block sm0Blk     := symRun {} sm0Code     0x7944#64 5
shrincs_block sm1Blk     := symRun {} sm1Code     0x795c#64 3
shrincs_block sm2Blk     := symRun {} sm2Code     0x796c#64 5
shrincs_block sgExitBlk  := symRun {} signExitCode 0x7b5c#64 3
theorem signBoot_core {im : Image}
    (hcE : CodeAt im 0x1000#64 sgEntryCode)
    (hcFold : CodeAt im 0x156c#64 FoldGen.tabCode)
    (hcLz : CodeAt im 0x538c#64 (Lz.lzLoopCode ++ LzSg.retCode))
    (hcX : CodeAt im 0x7dc8#64 signBootExtCode)
    (hcB : CodeAt im 0x78e0#64 signBootLin)
    {pre : List Byte} (hpre_len : pre.length = 4896)
    (hpre_match : Lz.bytesMatch pre signPreNat 0 = true)
    {s : MachineState} (hpc : s.pc = 0x1000#64)
    (hdisk : DataAt signDisk signDiskBase s)
    (hzero : ∀ a : Word, 0xfe9cb8 ≤ a.toNat → a.toNat < signDiskBase → s.getMem a = 0#64) :
    ∃ t m y, m ≤ 170755 ∧ y ≤ 175885 ∧ Steps im s m y t ∧
      t.pc = 0x1604#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  have hcLoop : CodeAt im 0x538c#64 Lz.lzLoopCode := code_slice hcLz 0 26 (by decide) (by decide) (by decide)
  have hcRet : CodeAt im 0x53f4#64 LzSg.retCode := code_slice hcLz 26 1 (by decide) (by decide) (by decide)
  have hcLZ : CodeAt im 0x78e0#64 signLzGlueCode := code_slice hcB 0 13 (by decide) (by decide) (by decide)
  have hcFG : CodeAt im 0x7914#64 signFoldGlueCode := code_slice hcB 13 12 (by decide) (by decide) (by decide)
  have hcSM : CodeAt im 0x7944#64 signMainCode := code_slice hcB 25 17 (by decide) (by decide) (by decide)
  have hcRK : CodeAt im 0x7988#64 RankBoot.sgCode := code_slice hcB 42 117 (by decide) (by decide) (by decide)
  have hcEX : CodeAt im 0x7b5c#64 signExitCode := code_slice hcB 159 3 (by decide) (by decide) (by decide)
  have hcPR : CodeAt im 0x7dc8#64 poolRleCode := code_slice hcX 0 17 (by decide) (by decide) (by decide)
  have hcSub : CodeAt im 0x7e0c#64 bootDpSub := code_slice hcX 17 167 (by decide) (by decide) (by decide)
  have hcCopy : CodeAt im 0x7e0c#64 copyWordsCode := code_slice hcSub 0 8 (by decide) (by decide) (by decide)
  let u0 := sgEntryBlk.res.toState s
  have hrE : Steps im s 1 1 u0 := symRun_sound sgEntryBlk hcE s hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  let u1 := slz1Blk.res.toState u0
  have hrL1p : Steps im u0 6 6 u1 := symRun_sound slz1Blk (code_slice hcLZ 0 6 (by decide) (by decide) (by decide)) u0 rfl trivial
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hfL1 : fetch im u1 = some (.base (.JAL .x2 2087572#21)) := by
    rw [CodeAt.fetch_at hcLZ 6 0xa95fd16f#32 rfl u1 rfl]; rfl
  have hjL1 := step_jal hfL1
  let v1 := (u1.setReg .x2 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2087572#21)
  have hb0 : Lz.BytesAt v1 0xff2970 54928 (signDiskNat <<< (8 * 52272)) :=
    Lz.BytesAt.init (B := 0xff2970) (n := 54928) (k := 52272) (c := 2656) (N := signDiskNat)
      (by decide) (by decide) (by decide) signDiskNat_lt
      (fun i hi => (jal_getMem).trans ((hu1_m _).trans (hdisk i hi)))
      (fun a lo hi hor => (jal_getMem).trans ((hu1_m a).trans (hzero a (by omega) (by rcases hor with h | h <;> [exact h; omega]))))
  obtain ⟨t1, j1, hj1, hrL1, ht1_pc, ht1_2, _, ht1_b, ht1_m⟩ :=
    Lz.loop_runE hcLoop (B := 0xff2970) (n := 54928) (e := 4896) (by decide) (by decide) (by decide)
      4896 _ 53339 0 _ v1 (by decide) (by decide) signLz1_run
      (jal_pc_eq 0x78f8#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hb0
  obtain ⟨r1, hrR1, hr1_pc, hr1_m⟩ := signLz_ret hcRet t1 ht1_pc (a := 0x78fc#64)
    (ht1_2.trans (by rw [jal_getReg_eq (by decide), show u1.pc = 0x78f8#64 from rfl]; decide)) (by decide)
  let u2 := slz2Blk.res.toState r1
  have hrL2p : Steps im r1 5 5 u2 := symRun_sound slz2Blk (code_slice hcLZ 7 5 (by decide) (by decide) (by decide)) r1 hr1_pc trivial
  have hu2_m : ∀ q, u2.getMem q = t1.getMem q := fun q => (SymState.memEq_of_nil rfl r1 _ q).trans (hr1_m q)
  have hfL2 : fetch im u2 = some (.base (.JAL .x2 2087548#21)) := by
    rw [CodeAt.fetch_at hcLZ 12 0xa7dfd16f#32 rfl u2 rfl]; rfl
  have hjL2 := step_jal hfL2
  let v2 := (u2.setReg .x2 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 2087548#21)
  obtain ⟨t2, j2, hj2, hrL2, ht2_pc, ht2_2, ht2_b, ht2_m⟩ :=
    Lz.loop_run hcLoop (B := 0xff2970) (n := 54928) (by decide) (by decide)
      54928 _ 52272 53376 _ v2 (by decide) (by decide) signLz2_run
      (jal_pc_eq 0x7910#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (ht1_b.congr (fun q => (jal_getMem).trans (hu2_m q)))
  obtain ⟨r2, hrR2, hr2_pc, hr2_m⟩ := signLz_ret hcRet t2 ht2_pc (a := 0x7914#64)
    (ht2_2.trans (by rw [jal_getReg_eq (by decide), show u2.pc = 0x7910#64 from rfl]; decide)) (by decide)
  have hr2_m_s : MemEqOutside [(0xff2970, 0x1000000)] s r2 := fun q hq =>
    (hr2_m q).trans ((ht2_m q hq).trans ((jal_getMem).trans ((hu2_m q).trans ((ht1_m q hq).trans ((jal_getMem).trans (hu1_m q))))))
  have hr2_b : Lz.BytesAt r2 0xff2970 54928 signEndNat := ht2_b.congr hr2_m
  have hr2_pre : DataAt pre 0xff2970 r2 := by
    have hm_end : Lz.bytesMatch pre signEndNat 0 = true := by
      rw [← bytesMatch_mod_eq (k := 4896) 0 (by omega), signEnd_pre_eq]
      exact hpre_match
    exact hr2_b.dataAt_le (by decide) (by decide) (by decide) (by decide) hpre_len hm_end
  have hr2_vfdisk : DataAt vfDiskPacked 0xfff9f0 r2 := by
    have hsuf := hr2_b.suffix 53376 (by decide)
    rw [signEnd_vfdisk] at hsuf
    exact hsuf.dataAt (by decide) (by decide) (by decide) vfDiskPacked_len vfDisk_match
  have hr2_z4a38 : r2.getMem (W 0xff4a38) = 0#64 := by
    have hsuf := hr2_b.suffix 8392 (by decide)
    have hd : DataAt (List.replicate 8 (0#8)) 0xff4a38 r2 :=
      hsuf.dataAt_le (by decide) (by decide) (by decide) (by decide) List.length_replicate signEnd_zero_4a38
    simpa [bytesToWordLE] using hd 0 (by decide)
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDisk_slices hr2_vfdisk
  let f0 := sfg0Blk.res.toState r2
  have hrFG0 : Steps im r2 8 8 f0 := symRun_sound sfg0Blk (code_slice hcFG 0 8 (by decide) (by decide) (by decide)) r2 hr2_pc trivial
  have hf0_m : ∀ q, f0.getMem q = r2.getMem q := SymState.memEq_of_nil rfl r2 _
  have hfF1 : fetch im f0 = some (.base (.JAL .x1 2071608#21)) := by
    rw [CodeAt.fetch_at hcFG 8 0xc39f90ef#32 rfl f0 rfl]; rfl
  have hjF1 := step_jal hfF1
  let vF1 := (f0.setReg .x1 (f0.pc + 4#64)).setPC (f0.pc + signExtend21 2071608#21)
  have hdesc1 : ∀ i < 9, (vF1.getHalfword (W (0xfffa40 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have h1 : vF1.getHalfword (W (0xfffa40 + 2 * i)) = r2.getHalfword (W (0xfffa40 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hf0_m]
    rw [h1, half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) i (by rw [descAndRleBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFold (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffa40) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF1 (jal_pc_eq 0x7934#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x7938#64 := jal_ret_eq hsF1_pc (by decide) 0x7934#64 rfl (by decide)
  have hsF1_m : MemEqOutside [(0xff3c90, 0xff42a0)] r2 sF1 := by
    have h := wrote_mem_outside hsF1_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (h q hq).trans ((jal_getMem).trans (hf0_m q))
  have hsF1_odd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1 := by
    rw [← FoldGen.tabWords_odd1]
    exact dataAt_of_cells hsF1_w.cells (by decide) (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  let f1 := sfg1Blk.res.toState sF1
  have hrFG1 : Steps im sF1 2 2 f1 := symRun_sound sfg1Blk (code_slice hcFG 9 2 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  have hf1_m : ∀ q, f1.getMem q = sF1.getMem q := SymState.memEq_of_nil rfl sF1 _
  have hfF2 : fetch im f1 = some (.base (.JAL .x1 2071596#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0xc2df90ef#32 rfl f1 rfl]; rfl
  have hjF2 := step_jal hfF2
  let vF2 := (f1.setReg .x1 (f1.pc + 4#64)).setPC (f1.pc + signExtend21 2071596#21)
  have hdesc2 : ∀ i < 9, (vF2.getHalfword (W (0xfffa52 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have h2 : vF2.getHalfword (W (0xfffa52 + 2 * i)) = r2.getHalfword (W (0xfffa52 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hf1_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [h2, show 0xfffa52 + 2 * i = 0xfffa40 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndRleBytes_len]; decide) (9 + i) (by rw [descAndRleBytes_len]; omega),
      descEven_halves i hi]
  obtain ⟨sF, hrF2, hsF_pc, hsF2_w, _, _, _⟩ :=
    FoldGen.tab_run hcFold (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffa52) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF2 (jal_pc_eq 0x7940#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF_pc' : sF.pc = 0x7944#64 := jal_ret_eq hsF_pc (by decide) 0x7940#64 rfl (by decide)
  have hsF_m2 : MemEqOutside [(0xff42a0, 0xff4a40)] sF1 sF := by
    have h := wrote_mem_outside hsF2_w (by decide)
    rw [FoldGen.tabCells_length _ _ _ (by decide)] at h
    exact fun q hq => (h q hq).trans ((jal_getMem).trans (hf1_m q))
  have hsF_m : MemEqOutside [(0xff3c90, 0xff4a40)] r2 sF := mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds : DataAt DpBoot.folds 0xff3c90 sF := by
    rw [fold_bytes_eq]
    have hodd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega))
        (by rw [fold_odd_len]; decide)
    have heven : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF :=
      fold_even_data hsF2_w ((jal_getMem).trans ((hf1_m _).trans ((hsF1_m _ (by decide)).trans hr2_z4a38)))
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  let m0 := sm0Blk.res.toState sF
  have hrM0 : Steps im sF 5 5 m0 := symRun_sound sm0Blk (code_slice hcSM 0 5 (by decide) (by decide) (by decide)) sF hsF_pc' trivial
  have hm0_m : ∀ q, m0.getMem q = sF.getMem q := SymState.memEq_of_nil rfl sF _
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 1204#21)) := by
    rw [CodeAt.fetch_at hcSM 5 0x4b4000ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 1204#21)
  obtain ⟨sM1, hrM1, hsM1_pc, _, hsM1_10, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfff9f0) (dst := 0xfea4c0) (n := 4) (s := vM0)
      (jal_pc_eq 0x7958#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x795c#64 := jal_ret_eq hsM1_pc (by decide) 0x7958#64 rfl (by decide)
  have hsM1_meta : DataAt PairedDisk.metadata 0xfea4c0 sM1 :=
    dataAt_copy_eq (s := r2) hmeta rfl (fun i hi => (hsM1_cp i hi).trans ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))
  let m1 := sm1Blk.res.toState sM1
  have hrM1a : Steps im sM1 3 3 m1 := symRun_sound sm1Blk (code_slice hcSM 6 3 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 1188#21)) := by
    rw [CodeAt.fetch_at hcSM 9 0x4a4000ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 1188#21)
  obtain ⟨sM2, hrM2, hsM2_pc, _, _, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffa10) (dst := 0xff2568) (n := 6) (s := vM1)
      (jal_pc_eq 0x7968#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hsM1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x796c#64 := jal_ret_eq hsM2_pc (by decide) 0x7968#64 rfl (by decide)
  have hsM2_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM2 :=
    dataAt_copy_eq (s := r2) hlc rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega))))))))
  let m2 := sm2Blk.res.toState sM2
  have hrM2a : Steps im sM2 5 5 m2 := symRun_sound sm2Blk (code_slice hcSM 10 5 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 1096#21)) := by
    rw [CodeAt.fetch_at hcSM 15 0x448000ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 1096#21)
  have hrle_hws : ∀ i < poolRleHws.length, (vM2.getHalfword (W (0xfffa64 + 2 * i))).toNat = poolRleHws.getD i 0 := fun i hi => by
    have hm_eq : vM2.getHalfword (W (0xfffa64 + 2 * i)) = r2.getHalfword (W (0xfffa64 + 2 * i)) := by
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
    poolRle_run hcPR (src := 0xfffa64) (dst := 0xfe9cc0) (s := vM2)
      (jal_pc_eq 0x7980#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) hrle_hws
  have hsM3_pc' : sM3.pc = 0x7984#64 := jal_ret_eq hsM3_pc (by decide) 0x7980#64 rfl (by decide)
  have hfM3 : fetch im sM3 = some (.base (.JAL .x1 1616#21)) := by
    rw [CodeAt.fetch_at hcSM 16 0x650000ef#32 rfl sM3 hsM3_pc']; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (sM3.setReg .x1 (sM3.pc + 4#64)).setPC (sM3.pc + signExtend21 1616#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_tabs, hsM4_blk, hsM4_m⟩ :=
    buildAllDp_run hcSub (s := vM3) (jal_pc_eq 0x7984#64 hsM3_pc' (by decide))
  have hsM4_pc' : sM4.pc = 0x7988#64 := jal_ret_eq hsM4_pc (by decide) 0x7984#64 hsM3_pc' (by decide)
  have hsM4_m_r2 : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] r2 sM4 := by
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
  have hsR_pc' : sR.pc = 0x7b5c#64 := by rw [hsR_pc]; decide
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
  have hchain := hrE |>.trans hrL1p |>.trans hjL1 |>.trans hrL1 |>.trans hrR1
    |>.trans hrL2p |>.trans hjL2 |>.trans hrL2 |>.trans hrR2 |>.trans hrFG0 |>.trans hjF1 |>.trans hrF1
    |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2 |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
    |>.trans hjM1 |>.trans hrM2 |>.trans hrM2a |>.trans hjM2 |>.trans hrM3 |>.trans hjM3 |>.trans hrM4
    |>.trans hrR |>.trans hrEX
  have hfs1 : FoldGen.tabSteps 43 = 5386 := by decide
  have hfs2 : FoldGen.tabSteps 54 = 6772 := by decide
  have hfc1 : FoldGen.tabCycles 43 = 7654 := by decide
  have hfc2 : FoldGen.tabCycles 54 = 9634 := by decide
  have hpr : poolRleSteps = 3117 := by decide
  refine ⟨t, _, _, ?_, ?_, hchain, rfl, rfl,
    (ht_m_s (W 0xfe9cb8) (by decide)).trans (hzero (W 0xfe9cb8) (by decide) (by decide)),
    ht_suf, ht_m_s⟩
  · rw [hfs1, hfs2, hpr]; omega
  · rw [hfc1, hfc2, hpr]; omega
end ShrincsGolfCandidate.S2769.Machine.BootPack
