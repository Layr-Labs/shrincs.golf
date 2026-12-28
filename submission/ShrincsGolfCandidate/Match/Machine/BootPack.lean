import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.DpJoin
import ShrincsGolfCandidate.Match.Machine.Lz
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
def poolRleCode : List (BitVec 32) := [
  0x00055283#32, 0x00250513#32, 0x00f2f313#32, 0x0f02f393#32, 0x00439393#32, 0x00736333#32, 0x0082d393#32, 0x00f3fe13#32,
  0x010e1e13#32, 0x01c36333#32, 0x00c2d393#32, 0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfcc512e3#32,
  0x00008067#32]
def copyWordsCode : List (BitVec 32) := [
  0x00361293#32, 0x005582b3#32, 0x00053303#32, 0x0065b023#32, 0x00850513#32, 0x00858593#32, 0xfe5598e3#32, 0x00008067#32]
def dpChainCode : List (BitVec 32) := [
  0x00008993#32, 0xfff60293#32, 0x0012d293#32, 0x00228293#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0xfff28293#32,
  0xfe029ae3#32, 0x00058513#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0x00130313#32, 0xfe667ae3#32, 0x00060693#32,
  0xfff60713#32, 0x00171713#32, 0x00c707b3#32, 0xfff78793#32, 0x0017d793#32, 0x00178793#32, 0xa49ff0ef#32, 0xfff90913#32,
  0xfe0914e3#32, 0x00098067#32]
def buildAllDpCode : List (BitVec 32) := [
  0x00008a13#32, 0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0x175000ef#32, 0x18f00793#32, 0x40c000ef#32,
  0x00ff6537#32, 0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0x3f0000ef#32, 0x18f00793#32,
  0x3e8000ef#32, 0x03600613#32, 0x00700913#32, 0x13d000ef#32, 0x1bc00793#32, 0x3d4000ef#32, 0x03500613#32, 0x3cc000ef#32,
  0x00fea5b7#32, 0x4e058593#32, 0x03500613#32, 0x00700913#32, 0x119000ef#32, 0x1b700793#32, 0x3b0000ef#32, 0x1c100793#32,
  0x3a8000ef#32, 0x00ff9537#32, 0xe3050513#32, 0x3c100613#32, 0x4d8000ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32,
  0x1a800713#32, 0x18c00793#32, 0x380000ef#32, 0x00050a93#32, 0x0ef00613#32, 0x4b4000ef#32, 0x000a8513#32, 0x03500613#32,
  0x18c00693#32, 0x1dc00713#32, 0x1c100793#32, 0x35c000ef#32, 0x000a0067#32]
def bootDpSub : List (BitVec 32) := copyWordsCode ++ dpChainCode ++ buildAllDpCode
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
abbrev vfDiskBase : Nat := 0xfffbf0
theorem poolRleBytes_len : poolRleBytes.length = 178 := by decide +kernel
theorem foldDescBytes_len : foldDescBytes.length = 36 := by decide +kernel
def poolNibBytes : List Byte := [
  0x57#8, 0x44#8, 0x55#8, 0x98#8, 0x66#8, 0x66#8, 0x66#8, 0x78#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x86#8, 0x66#8, 0x76#8, 0xa8#8, 0x56#8, 0x55#8, 0x75#8, 0x6a#8, 0x44#8, 0x44#8, 0x75#8, 0x57#8, 0x44#8, 0x44#8, 0x66#8, 0x44#8, 0x44#8, 0x65#8, 0x44#8, 0x54#8, 0x46#8, 0x64#8, 0x57#8, 0x76#8, 0x07#8]
theorem poolNibBytes_len : poolNibBytes.length = 45 := rfl
def descAndNibBytes : List Byte := foldDescBytes ++ (poolNibBytes ++ List.replicate 7 (0#8))
theorem descAndNibBytes_len : descAndNibBytes.length = 88 := by
  rw [descAndNibBytes, List.length_append, List.length_append, foldDescBytes_len, poolNibBytes_len]; rfl
def vfDiskPackedNib : List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++
  descAndNibBytes ++ RankBoot.vsgCompactPad
theorem vfDiskPackedNib_len : vfDiskPackedNib.length = 896 := by
  simp only [vfDiskPackedNib, List.length_append,
    PairedDisk.metadata, PairedDisk.literals, PairedDisk.constants, wordsLE_length,
    descAndNibBytes_len, RankBoot.vsgCompactPad_len]; rfl
def sgPoolNibPart1 : List (BitVec 32) := [
  0x00800713#32, 0x00900e93#32, 0x00000793#32, 0x00600893#32, 0x40f70e33#32, 0x411e0e33#32, 0x03de7e63#32, 0x01089313#32,
  0x008e1293#32, 0x00536333#32, 0x00f36333#32, 0x000f1663#32, 0x00054f03#32, 0x00150513#32, 0x00ff7393#32, 0x004f5f13#32, 0x0040006f#32]
def sgPoolNibPart2 : List (BitVec 32) := [
  0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfff88893#32, 0xfa08dce3#32, 0x00178793#32, 0xfbd796e3#32,
  0x00170713#32, 0xfbd700e3#32, 0x00008067#32]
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
def dpRowClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
def chainSpan (W : Nat) : Nat → Nat
  | 0 => 1
  | 1 => (W - 1) / 2 + 1
  | k + 2 => ((k + 2) * (W - 1)) / 2 + 1
def chainStart (W : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => chainStart W k + chainSpan W k
def dpRow27Step (W L x : Nat) : Nat :=
  11 + (if x < L then 0 else 1) + (if x < W then 0 else 6 + (if x - W < L then 0 else 1))
def dpRow27Sum (W L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dpRow27Sum W L n + dpRow27Step W L n
def dpRow27Cost (W L S : Nat) : Nat :=
  8 + 11 * S + (S - L) + 6 * (S - W) + (S - (W + L))
def dpChainCost (W : Nat) : Nat → Nat
  | 0 => 5 + 4 * ((W - 1) / 2 + 2) + 2 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dpChainCost W cnt + 4 + 1 + dpRow27Cost W (chainSpan W k) (chainSpan W (k + 1)) + 2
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
private abbrev ba11aCode : List (BitVec 32) := ba11Code.take 4
private abbrev ba11bCode : List (BitVec 32) := ba11Code.drop 4
shrincs_block ba11aBlk := symRun {} ba11aCode 0x1000#64 4
shrincs_block ba11bBlk := symRun {} ba11bCode 0x1000#64 1
shrincs_block ba12Blk := symRun {} ba12Code 0x1000#64 2
shrincs_block ba13Blk := symRun {} ba13Code 0x1000#64 5
def vfDiskNat : Nat := 0xad184400300000002da3a3a3a3a3a3a3a3a3a3a3ac1018003000000009aa0c1c284000000005a80c20404000000001a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e937951a75d275d2c347d3fb173647f7f0784845cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e456988484848484a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeac037f0700766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05c13cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000007018710860275117720760364126421663065045413542254315640550544144423443244414650460634153424343334423551376037072516242524342443245226612a081717152615351544155316621a1808270736064506540663080086017610760266116620660356125621563056044613462246314640460536143623363236413650360626152624263326422751286026071616162516341643165219611808051705260435044405530762026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def signPreNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
end ShrincsGolfCandidate.S2769.Machine.BootPack
