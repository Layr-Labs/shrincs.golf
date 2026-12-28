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
def copyWordsCode : List (BitVec 32) := [
  0x00329293#32, 0x005582b3#32, 0x00050393#32, 0x0003b303#32, 0x0065b023#32, 0x00838393#32, 0x00858593#32, 0xfe5598e3#32,
  0x00008067#32]
def dpChainCode : List (BitVec 32) := [
  0x00008993#32, 0x00360293#32, 0x0012d293#32, 0x00100a13#32, 0x0145b023#32, 0x00858593#32, 0xfff28293#32, 0xfe029ae3#32,
  0x00058513#32, 0x0145b023#32, 0x00858593#32, 0x001a0a13#32, 0xff467ae3#32, 0x00060693#32, 0xfff60713#32, 0x00171713#32,
  0x014707b3#32, 0x0017d793#32, 0xa59ff0ef#32, 0xfff90913#32, 0xfe0918e3#32, 0x00098067#32]
def buildAllDpCode : List (BitVec 32) := [
  0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0x191000ef#32, 0x18f00793#32, 0x428000ef#32, 0x00ff6537#32,
  0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0x40c000ef#32, 0x18f00793#32, 0x404000ef#32,
  0x03600613#32, 0x00700913#32, 0x159000ef#32, 0x1bc00793#32, 0x3f0000ef#32, 0x03500613#32, 0x3e8000ef#32, 0x00fea5b7#32,
  0x4e058593#32, 0x00700913#32, 0x139000ef#32, 0x1b700793#32, 0x3d0000ef#32, 0x1c100793#32, 0x3c8000ef#32, 0x00ff9537#32,
  0xe3050513#32, 0x3c100293#32, 0x4f8000ef#32, 0x95858513#32, 0x0d500693#32, 0x1a800713#32, 0x18c00793#32, 0x3a4000ef#32,
  0x0ef00293#32, 0x4dc000ef#32, 0x1c100793#32, 0x394000ef#32, 0xfac10513#32, 0x2ec0306f#32]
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
def foldDescBytes : List Byte := FoldGen.descBytes (FoldGen.descOdd ++ FoldGen.descEven)
abbrev vfDiskBase : Nat := 0xfffbf0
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
  0x00800713#32, 0x00900e93#32, 0x00000793#32, 0x00600893#32, 0x40f70e33#32, 0x411e0e33#32, 0x03de7c63#32, 0x01089313#32,
  0x008e1293#32, 0x00536333#32, 0x00f36333#32, 0x000f1663#32, 0x00054f03#32, 0x00150513#32, 0x00ff7393#32, 0x004f5f13#32]
def sgPoolNibPart2 : List (BitVec 32) := [
  0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfff88893#32, 0xfa08dee3#32, 0x00178793#32, 0xfbd798e3#32,
  0x00170713#32, 0xfbd702e3#32, 0x00008067#32]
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
private theorem jal_x0_getReg {s : MachineState} {r : Reg} {a b : Word} :
    ((s.setReg .x0 a).setPC b).getReg r = s.getReg r := by
  by_cases h : r = .x0
  · subst h; rfl
  · exact jal_getReg_ne h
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
private abbrev copyHeadCode : List (BitVec 32) := copyWordsCode.take 3
private abbrev copyLoopCode : List (BitVec 32) := (copyWordsCode.drop 3).take 5
shrincs_block copyHeadBlock := symRun {} copyHeadCode 0x1000#64 3
shrincs_block copyLoopBlock := symRun {} copyLoopCode 0x1000#64 5
private def copyClob : List Reg := [.x5, .x6, .x7, .x11]
private theorem copy_loop_run {im : Image} {pc : Word} (hc : CodeAt im (pc + W 12) copyLoopCode) :
    ∀ (n src dst : Nat) (s : MachineState), 1 ≤ n →
      s.pc = pc + W 12 →
      s.getReg .x7 = W src → s.getReg .x11 = W dst → s.getReg .x5 = W (dst + 8 * n) →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * n ≤ MEMORY_BYTES → dst + 8 * n ≤ MEMORY_BYTES →
      (src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) →
      ∃ t, Steps im s (5 * n) (5 * n) t ∧ t.pc = pc + W 32 ∧
        RegsPreserved copyClob s t ∧
        t.getReg .x7 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
        (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
        MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro src dst s _ hpc h7 h11 h5 hs8 hd8 hsz hdz hsep
    let p := copyLoopBlock.res.pc.eval s + ((pc + W 12) - 0x1000#64)
    let u := copyLoopBlock.res.st.toState s p
    have hrun : Steps im s 5 5 u := symRun_reloc copyLoopBlock rfl hc s hpc (by
      simp only [Result.obligs, copyLoopBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        h7, h11, W]
      refine ⟨safeWord hd8 (by decide) (by omega), safeWord hs8 (by decide) (by omega)⟩)
    have hu7 : u.getReg .x7 = W (src + 8) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, BinOp.eval, h7]
      exact W_add src 8
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, BinOp.eval, h11]
      exact W_add dst 8
    have hu_pres : RegsPreserved copyClob s u := SymState.regsPreserved rfl s p
    have hu5' : u.getReg .x5 = W (dst + 8 * (k + 1)) := by
      simp only [u, SymState.toState_getReg, copyLoopBlock.res, RegFile.get, E.eval, h5]
    have huw : u.getMem (W dst) = s.getMem (W src) := by
      simp only [u, SymState.toState_getMem, copyLoopBlock.res, memEval, Addr.eval, E.eval,
        h7, h11, BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [copyLoopBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if k = 0 then pc + W 32 else pc + W 12 := by
      dsimp only [u, SymState.toState_pc, p]
      simp only [copyLoopBlock.res, E.eval, BinOp.eval, CmpOp.eval, h11, h5, W_add dst 8]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hk0 : k = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hk0]
        simpa only [show 4 * (3 + 5) = 32 from rfl] using rel_pc pc 3 5
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hk0]
        simpa only [show 4 * (3 + 0) = 12 from rfl] using rel_pc pc 3 0
    cases k with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu7, hu11, ?_, humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hupc
      have hu5'' : u.getReg .x5 = W (dst + 8 + 8 * (k' + 1)) := by
        rw [hu5']; congr 1; omega
      obtain ⟨t, ht, htpc, htpres, ht7, ht11, htw, htmem⟩ :=
        ih (src + 8) (dst + 8) u (by omega) hupc hu7 hu11 hu5''
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans ht) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht7]; congr 1; omega, by rw [ht11]; congr 1; omega, ?_,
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
    (h5 : s.getReg .x5 = W n) (hn : 1 ≤ n)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * n ≤ MEMORY_BYTES) (hdz : dst + 8 * n ≤ MEMORY_BYTES)
    (hsep : src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) :
    ∃ t, Steps im s (4 + 5 * n) (4 + 5 * n) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved copyClob s t ∧
      t.getReg .x11 = W (dst + 8 * n) ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
      MemEqOutside [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  have hcH : CodeAt im pc copyHeadCode := by
    simpa [copyHeadCode] using CodeAt.sub hc 0 3 (by decide)
  have hcL : CodeAt im (pc + W 12) copyLoopCode := CodeAt.sub hc 3 5 (by decide)
  let p1 := copyHeadBlock.res.pc.eval s + (pc - 0x1000#64)
  let u := copyHeadBlock.res.st.toState s p1
  have hrH : Steps im s 3 3 u := symRun_reloc copyHeadBlock rfl hcH s hp trivial
  have hupc : u.pc = pc + W 12 := bv_reloc_pc0 pc 12
  have hu_pres : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved rfl s p1
  have hu_mem : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s p1
  have hu5 : u.getReg .x5 = W (dst + 8 * n) := by
    simp only [u, SymState.toState_getReg, copyHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h11, h5]
    rw [W_shl3 (by omega), W_add]
  have hu7 : u.getReg .x7 = W src := by
    simp only [u, SymState.toState_getReg, copyHeadBlock.res, RegFile.get, E.eval, h10]
  obtain ⟨v, hrL, hvpc, hv_pres, _, hv11, hvw, hvmem⟩ :=
    copy_loop_run hcL n src dst u hn hupc hu7
      ((hu_pres .x11 (by decide)).trans h11) hu5 hs8 hd8 hsz hdz hsep
  have hfJ : fetch im v = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 8 0x00008067#32 rfl v hvpc]; rfl
  have hrJ := step_jalr0 hfJ
  have hv1 : v.getReg .x1 = s.getReg .x1 :=
    (hv_pres .x1 (by decide)).trans (hu_pres .x1 (by decide))
  refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hrH.trans hrL).trans hrJ) (by omega) (by omega), by rw [hv1]; rfl,
    ?_, hv11, fun i hi => (hvw i hi).trans (hu_mem _), fun q hq => (hvmem q hq).trans (hu_mem q)⟩
  intro r hr
  exact (hv_pres r hr).trans (hu_pres r (fun h => hr (by simp [copyClob] at h ⊢; tauto)))
def rleWord (h : Nat) : Nat :=
  (h % 16) + 256 * ((h / 16) % 16) + 65536 * ((h / 256) % 16)
def rleCnt (h : Nat) : Nat := (h / 4096) % 16
def rleExpand (hs : List Nat) : List Nat :=
  hs.flatMap fun h => List.replicate (rleCnt h) (rleWord h)
theorem rleExpand_bytes : wordsLE (pairWords (rleExpand poolRleHws)) = PairedDisk.dataBytes := by
  decide +kernel
theorem rleExpand_len : (rleExpand poolRleHws).length = 512 := by decide +kernel
theorem rleHws_pos : ∀ h ∈ poolRleHws, 1 ≤ rleCnt h ∧ h < 2 ^ 16 := by decide +kernel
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
def dpRowClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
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

/-- Wave 5J: compact 25-word toggle-sign unified sliding-window DP row kernel for signer (frees 2w in hole2DpExtCode for rbInitCode). -/
def dpRow25 : List (BitVec 32) := [
  0x00058813#32, 0x00000393#32, 0x00000293#32, 0x00100e13#32, 0x00028313#32, 0x00d36463#32, 0x40670333#32, 0x00331313#32,
  0x00650333#32, 0x00033e83#32, 0x03ce8eb3#32, 0x01d383b3#32, 0x00c2e863#32, 0x40c28333#32, 0x41c00e33#32, 0xfc0e4ce3#32,
  0x0075b023#32, 0x00858593#32, 0x00128293#32, 0xfcf2e2e3#32, 0x00080513#32, 0x00078693#32, 0x00c70733#32, 0xfff70713#32,
  0x00008067#32]
theorem dpRow25_len : dpRow25.length = 25 := rfl

private abbrev d25InitCode    : List (BitVec 32) := dpRow25.take 4
private abbrev d25PreCode     : List (BitVec 32) := (dpRow25.drop 4).take 1
private abbrev d25ChkCode     : List (BitVec 32) := (dpRow25.drop 5).take 1
private abbrev d25RefCode     : List (BitVec 32) := (dpRow25.drop 6).take 1
private abbrev d25LdCode      : List (BitVec 32) := (dpRow25.drop 7).take 5
private abbrev d25SubGateCode : List (BitVec 32) := (dpRow25.drop 12).take 1
private abbrev d25FlipCode    : List (BitVec 32) := (dpRow25.drop 13).take 3
private abbrev d25StoreCode   : List (BitVec 32) := (dpRow25.drop 16).take 4
private abbrev d25RetCode     : List (BitVec 32) := (dpRow25.drop 20).take 4

shrincs_block d25InitBlk    := symRun {} d25InitCode    0x1000#64 4
shrincs_block d25PreBlk     := symRun {} d25PreCode     0x1000#64 1
shrincs_block d25ChkBlk     := symRun {} d25ChkCode     0x1000#64 1
shrincs_block d25RefBlk     := symRun {} d25RefCode     0x1000#64 1
shrincs_block d25LdBlk      := symRun {} d25LdCode      0x1000#64 5
shrincs_block d25SubGateBlk := symRun {} d25SubGateCode 0x1000#64 1
shrincs_block d25FlipBlk    := symRun {} d25FlipCode    0x1000#64 3
shrincs_block d25StoreBlk   := symRun {} d25StoreCode   0x1000#64 4
shrincs_block d25RetBlk     := symRun {} d25RetCode     0x1000#64 4

def dpRow25Step (W L x : Nat) : Nat :=
  12 + (if x < L then 0 else 1) + (if x < W then 0 else 13 + (if x - W < L then 0 else 1))

def dpRow25CycStep (W L x : Nat) : Nat :=
  dpRow25Step W L x + 3 + (if x < W then 0 else 3)

def dpRow25Sum (W L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dpRow25Sum W L n + dpRow25Step W L n

def dpRow25CycSum (W L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dpRow25CycSum W L n + dpRow25CycStep W L n

def dpRow25Steps (W L S : Nat) : Nat :=
  9 + 12 * S + (S - L) + 13 * (S - W) + (S - (W + L))

def dpRow25Cycles (W L S : Nat) : Nat :=
  dpRow25Steps W L S + 3 * S + 3 * (S - W)

private theorem dpRow25Sum_eq (W L : Nat) :
    ∀ S, dpRow25Sum W L S = 12 * S + (S - L) + 13 * (S - W) + (S - (W + L))
  | 0 => by simp [dpRow25Sum]
  | n + 1 => by
    rw [dpRow25Sum, dpRow25Sum_eq W L n, dpRow25Step]
    split_ifs <;> omega

private theorem dpRow25CycSum_eq (W L : Nat) :
    ∀ S, dpRow25CycSum W L S = dpRow25Sum W L S + 3 * S + 3 * (S - W)
  | 0 => by simp [dpRow25CycSum, dpRow25Sum]
  | n + 1 => by
    rw [dpRow25CycSum, dpRow25CycSum_eq W L n, dpRow25CycStep, dpRow25Sum]
    split_ifs <;> omega

private theorem dp25_load {im : Image} {pc : Word} (hc : CodeAt im pc dpRow25)
    {w p k src L j : Nat} {s : MachineState} {sgn : Word}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L) (hjD : j ≤ dpDegree w p k)
    (hpc : s.pc = pc + W 20)
    (h6 : s.getReg .x6 = W j) (h10 : s.getReg .x10 = W src)
    (h13 : s.getReg .x13 = W L) (h14 : s.getReg .x14 = W (dpDegree w p k))
    (h28 : s.getReg .x28 = sgn)
    (hhr : HalfRow s w p k src L)
    (hs8 : src % 8 = 0) (hsz : src + 8 * L ≤ MEMORY_BYTES) :
    ∃ u, Steps im s (6 + (if j < L then 0 else 1)) (9 + (if j < L then 0 else 1)) u ∧
      u.pc = pc + W 48 ∧ RegsPreserved [.x6, .x7, .x29] s u ∧
      u.getReg .x7 = s.getReg .x7 + W (WDp.count w p k j) * sgn ∧
      ∀ q, u.getMem q = s.getMem q := by
  have hm := mem24
  set D := dpDegree w p k
  have hL_lt : L < 2 ^ 22 := by omega
  have hD_lt : D < 2 ^ 23 := by omega
  have hrC := symRun_reloc d25ChkBlk rfl (CodeAt.sub hc 5 1 (by decide)) s hpc trivial
  let pC := d25ChkBlk.res.pc.eval s + ((pc + W 20) - 0x1000#64)
  let u1 := d25ChkBlk.res.st.toState s pC
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pC
  have hu1_p : RegsPreserved [] s u1 := SymState.regsPreserved rfl s pC
  have hu1_pc : u1.pc = if j < L then pc + W 28 else pc + W 24 := by
    dsimp only [u1, SymState.toState_pc, pC]
    simp only [d25ChkBlk.res, E.eval, CmpOp.eval, h6, h13]
    rw [W_ult_iff (by omega) (by omega)]
    by_cases hjl : j < L
    · rw [decide_eq_true hjl, if_pos rfl, if_pos hjl]
      simpa only [show 4 * (5 + 2) = 28 from rfl] using rel_pc pc 5 2
    · rw [decide_eq_false hjl, if_neg (by decide), if_neg hjl]
      simpa only [show 4 * (5 + 1) = 24 from rfl] using rel_pc pc 5 1
  let idx : Nat := if j < L then j else D - j
  have hidx_lt : idx < L := by dsimp only [idx]; split_ifs <;> omega
  have hval : s.getMem (W (src + 8 * idx)) = W (WDp.count w p k j) := by
    dsimp only [idx]; split_ifs with hjl
    · exact hhr j hjl
    · exact hhr.read_reflect hw hl (by omega) (by omega)
  have hstep1 : ∃ u2, Steps im s (1 + (if j < L then 0 else 1)) (1 + (if j < L then 0 else 1)) u2 ∧
      u2.pc = pc + W 28 ∧ RegsPreserved [.x6] s u2 ∧
      u2.getReg .x6 = W idx ∧ ∀ q, u2.getMem q = s.getMem q := by
    by_cases hjl : j < L
    · rw [if_pos hjl] at hu1_pc
      refine ⟨u1, Steps.of_eq hrC (by rw [if_pos hjl]; rfl) (by rw [if_pos hjl]; rfl),
        hu1_pc, hu1_p.mono (by decide), by rw [hu1_p .x6 (by decide), h6]; simp [idx, hjl], hu1_m⟩
    · rw [if_neg hjl] at hu1_pc
      have hrR := symRun_reloc d25RefBlk rfl (CodeAt.sub hc 6 1 (by decide)) u1 hu1_pc trivial
      let pR := d25RefBlk.res.pc.eval u1 + ((pc + W 24) - 0x1000#64)
      let u2 := d25RefBlk.res.st.toState u1 pR
      refine ⟨u2, Steps.of_eq (hrC.trans hrR) (by rw [if_neg hjl]; rfl) (by rw [if_neg hjl]; rfl),
        by dsimp only [u2, SymState.toState_pc, pR]; simp only [d25RefBlk.res, E.eval]
           simpa only [show 4 * (6 + 1) = 28 from rfl] using rel_pc pc 6 1,
        (hu1_p.mono (by decide)).trans (SymState.regsPreserved rfl u1 pR) (fun _ h => h) (fun _ h => h), ?_,
        fun q => (SymState.memEq_of_nil rfl u1 pR q).trans (hu1_m q)⟩
      simp only [u2, SymState.toState_getReg, d25RefBlk.res, RegFile.get, E.eval, BinOp.eval,
        (hu1_p .x14 (by decide)).trans h14, (hu1_p .x6 (by decide)).trans h6]
      rw [W_sub (by omega)]; simp [idx, hjl]
  obtain ⟨u2, hst1, hu2_pc, hu2_p, hu2_6, hu2_m⟩ := hstep1
  have hu2_10 : u2.getReg .x10 = W src := (hu2_p .x10 (by decide)).trans h10
  have hu2_7 : u2.getReg .x7 = s.getReg .x7 := hu2_p .x7 (by decide)
  have hu2_28 : u2.getReg .x28 = sgn := (hu2_p .x28 (by decide)).trans h28
  have haddr : W src + (W idx <<< ((3#64 : Word).toNat % 64)) = W (src + 8 * idx) := by
    rw [W_shl3 (by omega), W_add]
  have hrL := symRun_reloc d25LdBlk rfl (CodeAt.sub hc 7 5 (by decide)) u2 hu2_pc (by
    simp only [Result.obligs, d25LdBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_10, hu2_6]
    rw [haddr, W]
    exact safeWord (by omega) (by decide) (by omega))
  let pL := d25LdBlk.res.pc.eval u2 + ((pc + W 28) - 0x1000#64)
  let u3 := d25LdBlk.res.st.toState u2 pL
  have hu3_pc : u3.pc = pc + W 48 := by
    dsimp only [u3, SymState.toState_pc, pL]; simp only [d25LdBlk.res, E.eval]
    simpa only [show 4 * (7 + 5) = 48 from rfl] using rel_pc pc 7 5
  have hu3_7 : u3.getReg .x7 = s.getReg .x7 + W (WDp.count w p k j) * sgn := by
    simp only [u3, SymState.toState_getReg, d25LdBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu2_7, hu2_10, hu2_6, hu2_28]
    rw [haddr, hu2_m, hval]
  refine ⟨u3, Steps.of_eq (hst1.trans hrL)
    (by dsimp only [d25LdBlk.res]; omega) (by dsimp only [d25LdBlk.res]; omega),
    hu3_pc,
    (hu2_p.mono (by decide)).trans (SymState.regsPreserved rfl u2 pL) (fun _ h => h) (fun _ h => h),
    hu3_7, fun q => (SymState.memEq_of_nil rfl u2 pL q).trans (hu2_m q)⟩

private theorem dp25_iter {im : Image} {pc : Word} (hc : CodeAt im pc dpRow25)
    {w p k src dst L S x : Nat} {s : MachineState}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hxS : x < S) (hSD : S ≤ dpDegree w p k)
    (hpc : s.pc = pc + W 16)
    (h5 : s.getReg .x5 = W x)
    (h7 : s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))))
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W (dst + 8 * x))
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h13 : s.getReg .x13 = W L)
    (h14 : s.getReg .x14 = W (dpDegree w p k)) (h15 : s.getReg .x15 = W S)
    (h28 : s.getReg .x28 = 1#64)
    (hhr : HalfRow s w p k src L)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∃ t, Steps im s (dpRow25Step (widthAt w p k) L x) (dpRow25CycStep (widthAt w p k) L x) t ∧
      t.pc = (if x + 1 < S then pc + W 16 else pc + W 80) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x29] s t ∧
      t.getReg .x5 = W (x + 1) ∧
      t.getReg .x7 = W (WDp.count w p (k + 1) x) ∧
      t.getReg .x11 = W (dst + 8 * (x + 1)) ∧
      t.getReg .x28 = 1#64 ∧
      t.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) ∧
      MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s t := by
  have hm := mem24
  set Ww := widthAt w p k
  set D := dpDegree w p k
  have hWw1 : 1 ≤ Ww := by unfold Ww widthAt; split <;> omega
  have hL_lt : L < 2 ^ 22 := by omega
  have hS_lt : S < 2 ^ 22 := by omega
  have hD_lt : D < 2 ^ 23 := by omega
  have hrPr := symRun_reloc d25PreBlk rfl (CodeAt.sub hc 4 1 (by decide)) s hpc trivial
  let pPr := d25PreBlk.res.pc.eval s + ((pc + W 16) - 0x1000#64)
  let u0 := d25PreBlk.res.st.toState s pPr
  have hu0_pc : u0.pc = pc + W 20 := by
    dsimp only [u0, SymState.toState_pc, pPr]; simp only [d25PreBlk.res, E.eval]
    simpa only [show 4 * (4 + 1) = 20 from rfl] using rel_pc pc 4 1
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pPr
  have hu0_p : RegsPreserved [.x6] s u0 := SymState.regsPreserved rfl s pPr
  have hu0_6 : u0.getReg .x6 = W x := by
    simp only [u0, SymState.toState_getReg, d25PreBlk.res, RegFile.get, E.eval, h5, BitVec.add_zero]
  obtain ⟨u1, hrL1, hu1_pc, hu1_p, hu1_7raw, hu1_m⟩ :=
    dp25_load hc hw hl (by omega) hu0_pc hu0_6
      ((hu0_p .x10 (by decide)).trans h10) ((hu0_p .x13 (by decide)).trans h13)
      ((hu0_p .x14 (by decide)).trans h14) ((hu0_p .x28 (by decide)).trans h28)
      (fun i hi => (hu0_m _).trans (hhr i hi)) hs8 hsz
  have hu1_p_s : RegsPreserved [.x6, .x7, .x29] s u1 :=
    (hu0_p.mono (by decide)).trans hu1_p (fun _ h => h) (fun _ h => h)
  have hu1_m_s : ∀ q, u1.getMem q = s.getMem q := fun q => (hu1_m q).trans (hu0_m q)
  have hu1_5 : u1.getReg .x5 = W x := (hu1_p_s .x5 (by decide)).trans h5
  have hu1_12 : u1.getReg .x12 = W Ww := (hu1_p_s .x12 (by decide)).trans h12
  have hu1_28 : u1.getReg .x28 = 1#64 := (hu1_p_s .x28 (by decide)).trans h28
  have hu1_7 : u1.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) + W (WDp.count w p k x) := by
    rw [hu1_7raw, hu0_p .x7 (by decide), h7, BitVec.mul_one]
  have hrSG1 := symRun_reloc d25SubGateBlk rfl (CodeAt.sub hc 12 1 (by decide)) u1 hu1_pc trivial
  let pSG1 := d25SubGateBlk.res.pc.eval u1 + ((pc + W 48) - 0x1000#64)
  let u2 := d25SubGateBlk.res.st.toState u1 pSG1
  have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 pSG1 q).trans (hu1_m_s q)
  have hu2_p : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 pSG1
  have hu2_p_s : RegsPreserved [.x6, .x7, .x29] s u2 := hu1_p_s.trans hu2_p (fun _ h => h) (by decide)
  have hu2_pc : u2.pc = if x < Ww then pc + W 64 else pc + W 52 := by
    dsimp only [u2, SymState.toState_pc, pSG1]
    simp only [d25SubGateBlk.res, E.eval, CmpOp.eval, hu1_5, hu1_12]
    rw [W_ult_iff (by omega) (by omega)]
    by_cases hxw : x < Ww
    · rw [decide_eq_true hxw, if_pos rfl, if_pos hxw]
      simpa only [show 4 * (12 + 4) = 64 from rfl] using rel_pc pc 12 4
    · rw [decide_eq_false hxw, if_neg (by decide), if_neg hxw]
      simpa only [show 4 * (12 + 1) = 52 from rfl] using rel_pc pc 12 1
  have hmid : ∃ u5, Steps im u2 (if x < Ww then 0 else 13 + (if x - Ww < L then 0 else 1))
      (if x < Ww then 0 else 16 + (if x - Ww < L then 0 else 1)) u5 ∧
      u5.pc = pc + W 64 ∧ RegsPreserved [.x6, .x7, .x28, .x29] u2 u5 ∧
      u5.getReg .x7 = W (WDp.count w p (k + 1) x) ∧ u5.getReg .x28 = 1#64 ∧
      ∀ q, u5.getMem q = s.getMem q := by
    by_cases hxw : x < Ww
    · rw [if_pos hxw] at hu2_pc
      refine ⟨u2, Steps.of_eq (Steps.refl u2) (by rw [if_pos hxw]) (by rw [if_pos hxw]),
        hu2_pc, fun _ _ => rfl, ?_, (hu2_p .x28 (by decide)).trans hu1_28, hu2_m⟩
      rw [hu2_p .x7 (by decide), hu1_7]
      by_cases hx0 : x = 0
      · subst hx0; rw [if_pos rfl, BitVec.zero_add, WDp.count_zero w p k hw]
      · rw [if_neg hx0]
        simpa only [show x - 1 + 1 = x by omega] using dp_step_add (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    · rw [if_neg hxw] at hu2_pc
      have hrF1 := symRun_reloc d25FlipBlk rfl (CodeAt.sub hc 13 3 (by decide)) u2 hu2_pc trivial
      let pF1 := d25FlipBlk.res.pc.eval u2 + ((pc + W 52) - 0x1000#64)
      let v1 := d25FlipBlk.res.st.toState u2 pF1
      have hv1_m : ∀ q, v1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u2 pF1 q).trans (hu2_m q)
      have hv1_p : RegsPreserved [.x6, .x28] u2 v1 := SymState.regsPreserved rfl u2 pF1
      have hv1_6 : v1.getReg .x6 = W (x - Ww) := by
        simp only [v1, SymState.toState_getReg, d25FlipBlk.res, RegFile.get, E.eval, BinOp.eval,
          (hu2_p .x5 (by decide)).trans hu1_5, (hu2_p .x12 (by decide)).trans hu1_12]
        exact W_sub (by omega)
      have hv1_28 : v1.getReg .x28 = 0xffffffffffffffff#64 := by
        simp only [v1, SymState.toState_getReg, d25FlipBlk.res, RegFile.get, E.eval, BinOp.eval,
          (hu2_p .x28 (by decide)).trans hu1_28]; decide
      have hv1_pc : v1.pc = pc + W 20 := by
        dsimp only [v1, SymState.toState_pc, pF1]
        simp only [d25FlipBlk.res, E.eval, BinOp.eval, CmpOp.eval, (hu2_p .x28 (by decide)).trans hu1_28]
        rw [show (if BitVec.slt (0#64 - 1#64) 0#64 then (4064#64 : Word) else 4108#64) = 4064#64 by decide, W, W]; bv_omega
      obtain ⟨v2, hrL2, hv2_pc, hv2_p, hv2_7raw, hv2_m⟩ :=
        dp25_load hc hw hl (by omega) hv1_pc hv1_6
          ((hv1_p .x10 (by decide)).trans ((hu2_p_s .x10 (by decide)).trans h10))
          ((hv1_p .x13 (by decide)).trans ((hu2_p_s .x13 (by decide)).trans h13))
          ((hv1_p .x14 (by decide)).trans ((hu2_p_s .x14 (by decide)).trans h14))
          hv1_28 (fun i hi => (hv1_m _).trans (hhr i hi)) hs8 hsz
      have hv2_m_s : ∀ q, v2.getMem q = s.getMem q := fun q => (hv2_m q).trans (hv1_m q)
      have hv2_p_u2 : RegsPreserved [.x6, .x7, .x28, .x29] u2 v2 :=
        (hv1_p.mono (by decide)).trans (hv2_p.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hv2_5 : v2.getReg .x5 = W x := (hv2_p_u2 .x5 (by decide)).trans ((hu2_p .x5 (by decide)).trans hu1_5)
      have hv2_12 : v2.getReg .x12 = W Ww := (hv2_p_u2 .x12 (by decide)).trans ((hu2_p .x12 (by decide)).trans hu1_12)
      have hv2_28 : v2.getReg .x28 = 0xffffffffffffffff#64 := (hv2_p .x28 (by decide)).trans hv1_28
      have hv2_7 : v2.getReg .x7 = W (WDp.count w p (k + 1) x) := by
        rw [hv2_7raw, hv1_p .x7 (by decide), hu2_p .x7 (by decide), hu1_7]
        have hneg : ∀ a b : Word, a + b * 0xffffffffffffffff#64 = a - b := by intro a b; bv_omega
        rw [hneg]
        have hx1 : x ≠ 0 := by omega
        rw [if_neg hx1]
        simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
      have hrSG2 := symRun_reloc d25SubGateBlk rfl (CodeAt.sub hc 12 1 (by decide)) v2 hv2_pc trivial
      let pSG2 := d25SubGateBlk.res.pc.eval v2 + ((pc + W 48) - 0x1000#64)
      let v3 := d25SubGateBlk.res.st.toState v2 pSG2
      have hv3_m : ∀ q, v3.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl v2 pSG2 q).trans (hv2_m_s q)
      have hv3_p : RegsPreserved [] v2 v3 := SymState.regsPreserved rfl v2 pSG2
      have hv3_pc : v3.pc = pc + W 52 := by
        dsimp only [v3, SymState.toState_pc, pSG2]
        simp only [d25SubGateBlk.res, E.eval, CmpOp.eval, hv2_5, hv2_12]
        rw [W_ult_iff (by omega) (by omega), decide_eq_false hxw, if_neg (by decide)]
        simpa only [show 4 * (12 + 1) = 52 from rfl] using rel_pc pc 12 1
      have hrF2 := symRun_reloc d25FlipBlk rfl (CodeAt.sub hc 13 3 (by decide)) v3 hv3_pc trivial
      let pF2 := d25FlipBlk.res.pc.eval v3 + ((pc + W 52) - 0x1000#64)
      let v4 := d25FlipBlk.res.st.toState v3 pF2
      have hv4_m : ∀ q, v4.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl v3 pF2 q).trans (hv3_m q)
      have hv4_p : RegsPreserved [.x6, .x28] v3 v4 := SymState.regsPreserved rfl v3 pF2
      have hv4_28 : v4.getReg .x28 = 1#64 := by
        simp only [v4, SymState.toState_getReg, d25FlipBlk.res, RegFile.get, E.eval, BinOp.eval,
          (hv3_p .x28 (by decide)).trans hv2_28]; decide
      have hv4_pc : v4.pc = pc + W 64 := by
        dsimp only [v4, SymState.toState_pc, pF2]
        simp only [d25FlipBlk.res, E.eval, BinOp.eval, CmpOp.eval, (hv3_p .x28 (by decide)).trans hv2_28]
        rw [show (if BitVec.slt (0#64 - 0xffffffffffffffff#64) 0#64 then (4064#64 : Word) else 4108#64) = 4108#64 by decide, W, W]; bv_omega
      refine ⟨v4, Steps.of_eq (((hrF1.trans hrL2).trans hrSG2).trans hrF2)
        (by rw [if_neg hxw]; dsimp only [d25FlipBlk.res, d25SubGateBlk.res]; omega)
        (by rw [if_neg hxw]; dsimp only [d25FlipBlk.res, d25SubGateBlk.res]; omega),
        hv4_pc,
        hv2_p_u2.trans ((hv3_p.mono (by decide)).trans (hv4_p.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        (hv4_p .x7 (by decide)).trans ((hv3_p .x7 (by decide)).trans hv2_7),
        hv4_28, hv4_m⟩
  obtain ⟨u5, hrMid, hu5_pc, hu5_p, hu5_7, hu5_28, hu5_m⟩ := hmid
  have hu5_p_s : RegsPreserved [.x6, .x7, .x28, .x29] s u5 :=
    (hu2_p_s.mono (by decide)).trans hu5_p (fun _ h => h) (fun _ h => h)
  have hu5_5 : u5.getReg .x5 = W x := (hu5_p_s .x5 (by decide)).trans h5
  have hu5_11 : u5.getReg .x11 = W (dst + 8 * x) := (hu5_p_s .x11 (by decide)).trans h11
  have hu5_15 : u5.getReg .x15 = W S := (hu5_p_s .x15 (by decide)).trans h15
  have hrST := symRun_reloc d25StoreBlk rfl (CodeAt.sub hc 16 4 (by decide)) u5 hu5_pc (by
    simp only [Result.obligs, d25StoreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5_11, W]
    exact safeWord (by omega) (by decide) (by omega))
  let pST := d25StoreBlk.res.pc.eval u5 + ((pc + W 64) - 0x1000#64)
  let t := d25StoreBlk.res.st.toState u5 pST
  have hst_p : RegsPreserved [.x5, .x11] u5 t := SymState.regsPreserved rfl u5 pST
  have ht_p : RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x29] s t :=
    (hu5_p_s.mono (by decide)).trans (hst_p.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have ht_5 : t.getReg .x5 = W (x + 1) := by
    simp only [t, SymState.toState_getReg, d25StoreBlk.res, RegFile.get, E.eval, BinOp.eval, hu5_5]
    rw [W_add]
  have ht_7 : t.getReg .x7 = W (WDp.count w p (k + 1) x) :=
    (hst_p .x7 (by decide)).trans hu5_7
  have ht_11 : t.getReg .x11 = W (dst + 8 * (x + 1)) := by
    simp only [t, SymState.toState_getReg, d25StoreBlk.res, RegFile.get, E.eval, BinOp.eval, hu5_11]
    rw [W_add]; exact congrArg W (by omega)
  have ht_28 : t.getReg .x28 = 1#64 :=
    (hst_p .x28 (by decide)).trans hu5_28
  have ht_pc : t.pc = if x + 1 < S then pc + W 16 else pc + W 80 := by
    dsimp only [t, SymState.toState_pc, pST]
    simp only [d25StoreBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu5_5, hu5_15, W_add]
    rw [W_ult_iff (by omega) (by omega)]
    by_cases hx1 : x + 1 < S
    · rw [decide_eq_true hx1, if_pos rfl, if_pos hx1]
      rw [W, W]; bv_omega
    · rw [decide_eq_false hx1, if_neg (by decide), if_neg hx1]
      simpa only [show 4 * (16 + 4) = 80 from rfl] using rel_pc pc 16 4
  have ht_mem : t.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
    simp only [t, SymState.toState_getMem, d25StoreBlk.res, memEval, Addr.eval, E.eval,
      hu5_11, hu5_7, BitVec.add_zero, if_true]
  have ht_out : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s t := by
    have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] u5 t := by
      apply region u5 pST .x11 hu5_11 (len := 8) (by omega)
      intro kv hk
      simp only [d25StoreBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
    exact fun q hq => (h1 q hq).trans (hu5_m q)
  refine ⟨t, Steps.of_eq ((((hrPr.trans hrL1).trans hrSG1).trans hrMid).trans hrST)
    (by dsimp only [d25PreBlk.res, d25SubGateBlk.res, d25StoreBlk.res]; unfold dpRow25Step; split_ifs <;> omega)
    (by dsimp only [d25PreBlk.res, d25SubGateBlk.res, d25StoreBlk.res]; unfold dpRow25CycStep dpRow25Step; split_ifs <;> omega),
    ht_pc, ht_p, ht_5, ht_7, ht_11, ht_28, ht_mem, ht_out⟩

private theorem dp25_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpRow25)
    {w p k src dst L S : Nat}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hSD : S ≤ dpDegree w p k)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → x + rem = S →
      s.pc = pc + W 16 →
      s.getReg .x5 = W x →
      s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) →
      s.getReg .x10 = W src → s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x12 = W (widthAt w p k) → s.getReg .x13 = W L →
      s.getReg .x14 = W (dpDegree w p k) → s.getReg .x15 = W S →
      s.getReg .x28 = 1#64 →
      HalfRow s w p k src L →
      ∃ t, Steps im s (dpRow25Sum (widthAt w p k) L S - dpRow25Sum (widthAt w p k) L x)
          (dpRow25CycSum (widthAt w p k) L S - dpRow25CycSum (widthAt w p k) L x) t ∧
        t.pc = pc + W 80 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x29] s t ∧
        t.getReg .x11 = W (dst + 8 * S) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * S)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxr hpc h5 h7 h10 h11 h12 h13 h14 h15 h28 hhr
    obtain ⟨u, hst, hupc, hup, hu5, hu7, hu11, hu28, hum, huout⟩ :=
      dp25_iter hc hw hl hWL (by omega) hSD hpc h5 h7 h10 h11 h12 h13 h14 h15 h28 hhr hs8 hd8 hsz hdz hsep
    have hmono : ∀ a b, a ≤ b → dpRow25Sum (widthAt w p k) L a ≤ dpRow25Sum (widthAt w p k) L b := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih' => exact ih'.trans (by rw [dpRow25Sum]; omega)
    have hcmono : ∀ a b, a ≤ b → dpRow25CycSum (widthAt w p k) L a ≤ dpRow25CycSum (widthAt w p k) L b := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih' => exact ih'.trans (by rw [dpRow25CycSum]; omega)
    cases r with
    | zero =>
      have hS : x + 1 = S := by omega
      rw [if_neg (by omega)] at hupc
      have hdiff : dpRow25Sum (widthAt w p k) L S - dpRow25Sum (widthAt w p k) L x = dpRow25Step (widthAt w p k) L x := by
        rw [← hS, dpRow25Sum]; omega
      have hcdiff : dpRow25CycSum (widthAt w p k) L S - dpRow25CycSum (widthAt w p k) L x = dpRow25CycStep (widthAt w p k) L x := by
        rw [← hS, dpRow25CycSum]; omega
      refine ⟨u, by rw [hdiff, hcdiff]; exact hst, hupc, hup, by rw [hu11, hS], ?_, by rw [← hS]; exact huout⟩
      intro i hi; obtain rfl : i = 0 := (by omega); simpa using hum
    | succ r' =>
      rw [if_pos (by omega)] at hupc
      have huhr : HalfRow u w p k src L :=
        hhr.keep huout hsz (by rcases hsep with h | h <;> [left; right] <;> omega)
      obtain ⟨t, hst2, htpc, htp, ht11, htm, htout⟩ :=
        ih (x + 1) u (by omega) (by omega) hupc hu5
          (by rw [if_neg (by omega), Nat.add_sub_cancel]; exact hu7)
          ((hup .x10 (by decide)).trans h10) hu11
          ((hup .x12 (by decide)).trans h12) ((hup .x13 (by decide)).trans h13)
          ((hup .x14 (by decide)).trans h14) ((hup .x15 (by decide)).trans h15) hu28 huhr
      have hsum : dpRow25Step (widthAt w p k) L x +
          (dpRow25Sum (widthAt w p k) L S - dpRow25Sum (widthAt w p k) L (x + 1)) =
          dpRow25Sum (widthAt w p k) L S - dpRow25Sum (widthAt w p k) L x := by
        have hle := hmono (x + 1) S (by omega); rw [dpRow25Sum] at hle ⊢; omega
      have hcsum : dpRow25CycStep (widthAt w p k) L x +
          (dpRow25CycSum (widthAt w p k) L S - dpRow25CycSum (widthAt w p k) L (x + 1)) =
          dpRow25CycSum (widthAt w p k) L S - dpRow25CycSum (widthAt w p k) L x := by
        have hle := hcmono (x + 1) S (by omega); rw [dpRow25CycSum] at hle ⊢; omega
      refine ⟨t, Steps.of_eq (hst.trans hst2) hsum hcsum, htpc,
        hup.trans htp (fun _ h => h) (fun _ h => h), ht11, ?_,
        mem_trans_single huout htout (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero]; have hm := mem24
        exact (read_away htout (by omega) (.inl (by omega))).trans hum
      | succ i' =>
        have h := htm i' (by omega)
        rwa [show x + 1 + i' = x + (i' + 1) by omega] at h

theorem dpRow25_run {im : Image} {pc : Word} (hc : CodeAt im pc dpRow25)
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
    ∃ t, Steps im s (dpRow25Steps (widthAt w p k) L S) (dpRow25Cycles (widthAt w p k) L S) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowClob s t ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k) ∧ t.getReg .x13 = W S ∧
      t.getReg .x14 = W (dpDegree w p (k + 1)) ∧ t.getReg .x15 = W S ∧
      HalfRow t w p (k + 1) dst S ∧
      MemEqOutside [(dst, dst + 8 * S)] s t := by
  have hm := mem24
  set Ww := widthAt w p k
  have hWw1 : 1 ≤ Ww := by unfold Ww widthAt; split <;> omega
  have hrI := symRun_reloc d25InitBlk rfl (by simpa [d25InitCode] using CodeAt.sub hc 0 4 (by decide)) s hpc trivial
  let pI := d25InitBlk.res.pc.eval s + (pc - 0x1000#64)
  let u1 := d25InitBlk.res.st.toState s pI
  have hu1_pc : u1.pc = pc + W 16 := bv_reloc_pc0 pc 16
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pI
  have hu1_p : RegsPreserved [.x5, .x7, .x16, .x28] s u1 := SymState.regsPreserved rfl s pI
  have hu1_16 : u1.getReg .x16 = W dst := by
    simp only [u1, SymState.toState_getReg, d25InitBlk.res, RegFile.get, E.eval, h11, BitVec.add_zero]
  obtain ⟨u2, hrL, hu2_pc, hu2_p, hu2_11, hu2_rows, hu2_m⟩ :=
    dp25_loop hc hw hl hWL hSD hs8 hd8 hsz hdz hsep S 0 u1 (by omega) (Nat.zero_add S) hu1_pc
      rfl (by rw [if_pos rfl]; rfl) ((hu1_p .x10 (by decide)).trans h10)
      (by simpa using (hu1_p .x11 (by decide)).trans h11)
      ((hu1_p .x12 (by decide)).trans h12) ((hu1_p .x13 (by decide)).trans h13)
      ((hu1_p .x14 (by decide)).trans h14) ((hu1_p .x15 (by decide)).trans h15) rfl
      (fun i hi => (hu1_m _).trans (hhr i hi))
  have hrRet := symRun_reloc d25RetBlk rfl (CodeAt.sub hc 20 4 (by decide)) u2 hu2_pc trivial
  let pRet := d25RetBlk.res.pc.eval u2 + ((pc + W 80) - 0x1000#64)
  let w1 := d25RetBlk.res.st.toState u2 pRet
  have hw1_pc : w1.pc = pc + W 96 := by
    dsimp only [w1, SymState.toState_pc, pRet]; simp only [d25RetBlk.res, E.eval]
    simpa only [show 4 * (20 + 4) = 96 from rfl] using rel_pc pc 20 4
  have hw1_m : ∀ q, w1.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pRet
  have hw1_p : RegsPreserved [.x10, .x13, .x14] u2 w1 := SymState.regsPreserved rfl u2 pRet
  have hret_f : fetch im w1 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 24 0x00008067#32 rfl w1 hw1_pc]; rfl
  have hrJ := step_jalr0 hret_f
  have hu2_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x16, .x28, .x29] s u2 :=
    (hu1_p.mono (by decide)).trans (hu2_p.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu2_12 : u2.getReg .x12 = W Ww := (hu2_pres .x12 (by decide)).trans h12
  have hu2_14 : u2.getReg .x14 = W (dpDegree w p k) := (hu2_pres .x14 (by decide)).trans h14
  have hu2_15 : u2.getReg .x15 = W S := (hu2_pres .x15 (by decide)).trans h15
  have hw1_1 : w1.getReg .x1 = s.getReg .x1 :=
    (hw1_p .x1 (by decide)).trans (hu2_pres .x1 (by decide))
  have hw1_10 : w1.getReg .x10 = W dst := by
    simp only [w1, SymState.toState_getReg, d25RetBlk.res, RegFile.get, E.eval,
      (hu2_p .x16 (by decide)).trans hu1_16]
  have hw1_13 : w1.getReg .x13 = W S := by
    simp only [w1, SymState.toState_getReg, d25RetBlk.res, RegFile.get, E.eval, hu2_15]
  have hw1_14 : w1.getReg .x14 = W (dpDegree w p (k + 1)) := by
    simp only [w1, SymState.toState_getReg, d25RetBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu2_14, hu2_12, WDp.degree_succ hw p k]
    rw [W_add, W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
  have htot : d25InitBlk.res.steps + (dpRow25Sum Ww L S - dpRow25Sum Ww L 0) + d25RetBlk.res.steps + 1 = dpRow25Steps Ww L S := by
    dsimp only [d25InitBlk.res, d25RetBlk.res]
    rw [dpRow25Sum_eq, dpRow25Sum, Nat.sub_zero, dpRow25Steps]; omega
  have hctot : d25InitBlk.res.cycles + (dpRow25CycSum Ww L S - dpRow25CycSum Ww L 0) + d25RetBlk.res.cycles + 1 = dpRow25Cycles Ww L S := by
    dsimp only [d25InitBlk.res, d25RetBlk.res]
    rw [dpRow25CycSum_eq, dpRow25CycSum, Nat.sub_zero, dpRow25Sum_eq, dpRow25Cycles, dpRow25Steps]; omega
  refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (((hrI.trans hrL).trans hrRet).trans hrJ) htot hctot,
    by change w1.getReg .x1 &&& ~~~1#64 = _; rw [hw1_1],
    (hu2_pres.mono (by decide)).trans (hw1_p.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hw1_10, (hw1_p .x11 (by decide)).trans hu2_11,
    (hw1_p .x12 (by decide)).trans hu2_12,
    hw1_13, hw1_14, (hw1_p .x15 (by decide)).trans hu2_15,
    fun i hi => (hw1_m _).trans (by simpa using hu2_rows i hi),
    fun q hq => (hw1_m q).trans ((hu2_m q (by simpa using hq)).trans (hu1_m q))⟩

def dpChainSteps (W : Nat) : Nat → Nat
  | 0 => 4 + 4 * ((W - 1) / 2 + 2) + 1 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dpChainSteps W cnt + 2 + 1 + dpRow25Steps W (chainSpan W k) (chainSpan W (k + 1)) + 2
def dpChainCycles (W : Nat) : Nat → Nat
  | 0 => 4 + 4 * ((W - 1) / 2 + 2) + 1 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dpChainCycles W cnt + 2 + 1 + dpRow25Cycles W (chainSpan W k) (chainSpan W (k + 1)) + 2
private abbrev chHeadCode  : List (BitVec 32) := dpChainCode.take 4
private abbrev chFill1Code : List (BitVec 32) := (dpChainCode.drop 4).take 4
private abbrev chMidCode   : List (BitVec 32) := (dpChainCode.drop 8).take 1
private abbrev chRampCode  : List (BitVec 32) := (dpChainCode.drop 9).take 4
private abbrev chSetupCode : List (BitVec 32) := (dpChainCode.drop 13).take 3
private abbrev chIterPre   : List (BitVec 32) := (dpChainCode.drop 16).take 2
private abbrev chIterPost  : List (BitVec 32) := (dpChainCode.drop 19).take 2
shrincs_block chHeadBlk  := symRun {} chHeadCode  0x1000#64 4
shrincs_block chFill1Blk := symRun {} chFill1Code 0x1000#64 4
shrincs_block chMidBlk   := symRun {} chMidCode   0x1000#64 1
shrincs_block chRampBlk  := symRun {} chRampCode  0x1000#64 4
shrincs_block chSetupBlk := symRun {} chSetupCode 0x1000#64 3
shrincs_block chPreBlk   := symRun {} chIterPre   0x1000#64 2
shrincs_block chPostBlk  := symRun {} chIterPost  0x1000#64 2
private def chLoopClob : List Reg := .x1 :: .x15 :: .x18 :: dpRowClob
private def chClob : List Reg := .x1 :: .x15 :: .x18 :: .x19 :: .x20 :: dpRowClob
private theorem ch_fill1_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 16) chFill1Code) :
    ∀ (rem dst : Nat) (s : MachineState), 1 ≤ rem →
      s.pc = pc + W 16 → s.getReg .x11 = W dst → s.getReg .x5 = W rem → s.getReg .x20 = 1#64 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 32 ∧
        RegsPreserved [.x5, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = 1#64) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro dst s _ hpc h11 h5 h20 hd8 hdz
    let p1 := chFill1Blk.res.pc.eval s + ((pc + W 16) - 0x1000#64)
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
      simp only [u, SymState.toState_getMem, chFill1Blk.res, memEval, Addr.eval, E.eval, h11, h20,
        BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [chFill1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 32 else pc + W 16 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chFill1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h5]
      rw [W_sub1 (by omega) (by omega), show r + 1 - 1 = r by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (4 + 4) = 32 from rfl] using rel_pc pc 4 4
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (4 + 0) = 16 from rfl] using rel_pc pc 4 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, ?_, humem⟩
      intro i hi; obtain rfl : i = 0 := (by omega); simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (dst + 8) u (by omega) hupc hu11 hu5 ((hu_pres .x20 (by decide)).trans h20) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] using htw j (by omega)
private theorem ch_ramp_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 36) chRampCode)
    (W0 : Nat) (hW0 : W0 < 2 ^ 63) :
    ∀ (rem v dst : Nat) (s : MachineState), 1 ≤ rem → v + rem = W0 + 1 →
      s.pc = pc + W 36 → s.getReg .x11 = W dst → s.getReg .x20 = W v → s.getReg .x12 = W W0 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 52 ∧
        RegsPreserved [.x11, .x20] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        t.getReg .x20 = W (W0 + 1) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = W (v + i)) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro v dst s _ hvr hpc h11 h20 h12 hd8 hdz
    let p1 := chRampBlk.res.pc.eval s + ((pc + W 36) - 0x1000#64)
    let u := chRampBlk.res.st.toState s p1
    have hrun : Steps im s 4 4 u := symRun_reloc chRampBlk rfl hc s hpc (by
      simp only [Result.obligs, chRampBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu20 : u.getReg .x20 = W (v + 1) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h20, W_add]
    have hu_pres : RegsPreserved [.x11, .x20] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W dst) = W v := by
      simp only [u, SymState.toState_getMem, chRampBlk.res, memEval, Addr.eval, E.eval, h11, h20,
        BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [chRampBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 52 else pc + W 36 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chRampBlk.res, E.eval, BinOp.eval, CmpOp.eval, h12, h20, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (9 + 4) = 52 from rfl] using rel_pc pc 9 4
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (9 + 0) = 36 from rfl] using rel_pc pc 9 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, by rw [hu20]; exact congrArg W (by omega), ?_, humem⟩
      intro i hi; obtain rfl : i = 0 := (by omega); simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, ht20, htw, htmem⟩ :=
        ih (v + 1) (dst + 8) u (by omega) (by omega) hupc hu11 hu20 ((hu_pres .x12 (by decide)).trans h12)
          (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ht20, ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega, show v + 1 + j = v + (j + 1) by omega] using htw j (by omega)
theorem dpChain_run {im : Image} {pcR : Word}
    (hcR : CodeAt im pcR dpRow25) (hcC : CodeAt im (pcR + W 1376) dpChainCode)
    {w p W0 cnt dst : Nat} {s : MachineState}
    (hw : 1 < w) (hW0 : 4 ≤ W0) (hW_le : W0 ≤ 54) (hcnt : 1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc : s.pc = pcR + W 1376)
    (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W W0) (h18 : s.getReg .x18 = W cnt)
    (hd8 : dst % 8 = 0) (hdz : dst + 8 * chainStart W0 (3 + cnt) ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (dpChainSteps W0 cnt) (dpChainCycles W0 cnt) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved chClob s t ∧
      t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
      t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
      t.getReg .x12 = W W0 ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt)) ∧
      t.getReg .x14 = W (dpDegree w p (2 + cnt)) ∧
      (∀ r ≤ 2 + cnt, HalfRow t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
      MemEqOutside [(dst, dst + 8 * chainStart W0 (3 + cnt))] s t := by
  have hm := mem24
  set pcC := pcR + W 1376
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
  have hrH : Steps im s 4 4 u1 := symRun_reloc chHeadBlk rfl (by simpa [chHeadCode] using CodeAt.sub hcC 0 4 (by decide)) s hpc trivial
  have hu1_pc : u1.pc = pcC + W 16 := bv_reloc_pc0 pcC 16
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pH
  have hu1_pres : RegsPreserved [.x5, .x19, .x20] s u1 := SymState.regsPreserved rfl s pH
  have hu1_19 : u1.getReg .x19 = s.getReg .x1 := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have hu1_20 : u1.getReg .x20 = 1#64 := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_5 : u1.getReg .x5 = W ((W0 - 1) / 2 + 2) := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_add, W_shr1 (by omega)]; exact congrArg W (by omega)
  have hst2_le : chainStart W0 2 ≤ chainStart W0 (3 + cnt) := hmono 2 (3 + cnt) (by omega)
  have hst3_le : chainStart W0 3 ≤ chainStart W0 (3 + cnt) := hmono 3 (3 + cnt) (by omega)
  obtain ⟨u2, hrF, hu2_pc, hu2_pres, hu2_11, hu2_w, hu2_m⟩ :=
    ch_fill1_loop (CodeAt.sub hcC 4 4 (by decide)) ((W0 - 1) / 2 + 2) dst u1 (by omega) hu1_pc
      ((hu1_pres .x11 (by decide)).trans h11) hu1_5 hu1_20 hd8 (by rw [hst2] at hst2_le; omega)
  let pM := chMidBlk.res.pc.eval u2 + ((pcC + W 32) - 0x1000#64)
  let u3 := chMidBlk.res.st.toState u2 pM
  have hrM : Steps im u2 1 1 u3 := symRun_reloc chMidBlk rfl (CodeAt.sub hcC 8 1 (by decide)) u2 hu2_pc trivial
  have hu3_pc : u3.pc = pcC + W 36 := rel_pc pcC 8 1
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pM
  have hu3_pres : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved rfl u2 pM
  have hu3_10 : u3.getReg .x10 = W (dst + 8 * chainStart W0 2) := by
    simp only [u3, SymState.toState_getReg, chMidBlk.res, RegFile.get, E.eval, BinOp.eval, hu2_11, BitVec.add_zero]
    rw [hst2]
  have hu3_11 : u3.getReg .x11 = W (dst + 8 * chainStart W0 2) := by
    rw [(hu3_pres .x11 (by decide)), hu2_11, hst2]
  have hu3_20 : u3.getReg .x20 = W 1 :=
    (hu3_pres .x20 (by decide)).trans ((hu2_pres .x20 (by decide)).trans hu1_20)
  have hu3_12 : u3.getReg .x12 = W W0 :=
    (hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12))
  obtain ⟨u4, hrRm, hu4_pc, hu4_pres, hu4_11, hu4_20, hu4_w, hu4_m⟩ :=
    ch_ramp_loop (CodeAt.sub hcC 9 4 (by decide)) W0 (by omega) W0 1 (dst + 8 * chainStart W0 2) u3
      (by omega) (by omega) hu3_pc hu3_11 hu3_20 hu3_12 (by omega) (by rw [hst3] at hst3_le; rw [hst2] at *; omega)
  let pS := chSetupBlk.res.pc.eval u4 + ((pcC + W 52) - 0x1000#64)
  let u5 := chSetupBlk.res.st.toState u4 pS
  have hrS : Steps im u4 3 3 u5 := symRun_reloc chSetupBlk rfl (CodeAt.sub hcC 13 3 (by decide)) u4 hu4_pc trivial
  have hu5_pc : u5.pc = pcC + W 64 := rel_pc pcC 13 3
  have hu5_mem : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 pS
  have hu5_pres : RegsPreserved [.x13, .x14] u4 u5 := SymState.regsPreserved rfl u4 pS
  have hu4_12 : u4.getReg .x12 = W W0 := (hu4_pres .x12 (by decide)).trans hu3_12
  have hu5_10 : u5.getReg .x10 = W (dst + 8 * chainStart W0 2) :=
    (hu5_pres .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10)
  have hu5_11 : u5.getReg .x11 = W (dst + 8 * chainStart W0 3) := by
    rw [(hu5_pres .x11 (by decide)), hu4_11, hst3, hst2]; exact congrArg W (by omega)
  have hu5_12 : u5.getReg .x12 = W W0 := (hu5_pres .x12 (by decide)).trans hu4_12
  have hu5_13 : u5.getReg .x13 = W (chainSpan W0 2) := by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_12, BitVec.add_zero, hspan2]
  have hu5_14 : u5.getReg .x14 = W (dpDegree w p 2) := by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_12]
    rw [W_sub1 (by omega) (by omega), W_shl1 (by omega), hdeg 2 (by omega)]
  have hu5_18 : u5.getReg .x18 = W cnt :=
    (hu5_pres .x18 (by decide)).trans ((hu4_pres .x18 (by decide)).trans
      ((hu3_pres .x18 (by decide)).trans ((hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18))))
  have hu5_19 : u5.getReg .x19 = s.getReg .x1 :=
    (hu5_pres .x19 (by decide)).trans ((hu4_pres .x19 (by decide)).trans
      ((hu3_pres .x19 (by decide)).trans ((hu2_pres .x19 (by decide)).trans hu1_19)))
  have hu5_20 : u5.getReg .x20 = W (W0 + 1) := (hu5_pres .x20 (by decide)).trans hu4_20
  have hu5_pres_s : RegsPreserved chClob s u5 := by
    have hsub1 : ∀ r ∈ ([.x5, .x19, .x20] : List Reg), r ∈ chClob := by unfold chClob dpRowClob; decide
    have hsub2 : ∀ r ∈ ([.x5, .x11] : List Reg), r ∈ chClob := by unfold chClob dpRowClob; decide
    have hsub3 : ∀ r ∈ ([.x10] : List Reg), r ∈ chClob := by unfold chClob dpRowClob; decide
    have hsub4 : ∀ r ∈ ([.x11, .x20] : List Reg), r ∈ chClob := by unfold chClob dpRowClob; decide
    have hsub5 : ∀ r ∈ ([.x13, .x14] : List Reg), r ∈ chClob := by unfold chClob dpRowClob; decide
    intro r hr
    exact (hu5_pres r (fun h => hr (hsub5 r h))).trans
      ((hu4_pres r (fun h => hr (hsub4 r h))).trans
      ((hu3_pres r (fun h => hr (hsub3 r h))).trans
      ((hu2_pres r (fun h => hr (hsub2 r h))).trans
      (hu1_pres r (fun h => hr (hsub1 r h))))))
  have hu5_m : MemEqOutside [(dst, dst + 8 * chainStart W0 3)] s u5 := by
    have h1 : MemEqOutside [(dst, dst + 8 * chainStart W0 2)] s u3 := fun q hq =>
      (hu3_mem q).trans ((hu2_m q (by simpa only [hst2] using hq)).trans (hu1_mem q))
    have h2 : MemEqOutside [(dst + 8 * chainStart W0 2, dst + 8 * chainStart W0 3)] u3 u5 := fun q hq =>
      (hu5_mem q).trans (hu4_m q (by simpa only [hst3, hst2, show dst + 8 * ((W0 - 1) / 2 + 2) + 8 * W0 = dst + 8 * ((W0 - 1) / 2 + 2 + W0) by omega] using hq))
    exact mem_trans_single h1 h2 (by omega) (by rw [hst2, hst3]; omega)
  have hu5_rows : ∀ r ≤ 2, HalfRow u5 w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r) := by
    intro r hr i hi
    rw [hu5_mem]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · obtain rfl : i = 0 := by simpa [chainSpan] using hi
      rw [count_r0, hst0, Nat.mul_zero, Nat.add_zero]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega)
        (.inl (by rw [hst2]; omega))).trans ((hu3_mem _).trans (by simpa using hu2_w 0 (by omega)))
    · rw [hspan1] at hi
      rw [count_r1 hw (by rw [hconst 0 (by omega)]; omega)]
      have hidx : dst + 8 * 1 + 8 * i = dst + 8 * (1 + i) := by omega
      rw [hst1, hidx]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega)
        (.inl (by rw [hst2]; omega))).trans ((hu3_mem _).trans (hu2_w (1 + i) (by omega)))
    · rw [hspan2] at hi
      rw [count_r2 hw (by rw [hconst 0 (by omega), hconst 1 (by omega)]) (by rw [hconst 1 (by omega)]; exact hi)]
      simpa only [show 1 + i = i + 1 by omega] using hu4_w i hi
  have hloop : ∀ (rem j : Nat) (v : MachineState), 1 ≤ rem → j + rem = cnt →
      v.pc = pcC + W 64 →
      v.getReg .x10 = W (dst + 8 * chainStart W0 (2 + j)) →
      v.getReg .x11 = W (dst + 8 * chainStart W0 (3 + j)) →
      v.getReg .x12 = W W0 →
      v.getReg .x13 = W (chainSpan W0 (2 + j)) →
      v.getReg .x14 = W (dpDegree w p (2 + j)) →
      v.getReg .x18 = W rem →
      v.getReg .x20 = W (W0 + 1) →
      (∀ r ≤ 2 + j, HalfRow v w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) →
      ∃ t, Steps im v (dpChainSteps W0 cnt - dpChainSteps W0 j)
          (dpChainCycles W0 cnt - dpChainCycles W0 j) t ∧
        t.pc = pcC + W 84 ∧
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
      intro j v _ hjr vpc v10 v11 v12 v13 v14 v18 v20 vrows
      let pP := chPreBlk.res.pc.eval v + ((pcC + W 64) - 0x1000#64)
      let w1 := chPreBlk.res.st.toState v pP
      have hrP : Steps im v 2 2 w1 := symRun_reloc chPreBlk rfl (CodeAt.sub hcC 16 2 (by decide)) v vpc trivial
      have hw1_pc : w1.pc = pcC + W 72 := rel_pc pcC 16 2
      have hw1_mem : ∀ q, w1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v pP
      have hw1_pres : RegsPreserved [.x15] v w1 := SymState.regsPreserved rfl v pP
      have hsp_le : chainSpan W0 (3 + j) ≤ chainStart W0 (3 + cnt) := by
        have hm4 := hmono (4 + j) (3 + cnt) (by omega)
        have hst4 : chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) :=
          chainStart_add_succ W0 3 j
        omega
      have hdeg_lt : (2 + j) * (W0 - 1) + (W0 + 1) < 2 ^ 64 := by
        have hsp_def := chainSpan_ge2 W0 (3 + j) (by omega)
        have heq : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        omega
      have hw1_15 : w1.getReg .x15 = W (chainSpan W0 (3 + j)) := by
        simp only [w1, SymState.toState_getReg, chPreBlk.res, RegFile.get, E.eval, BinOp.eval,
          v14, v20, hdeg (2 + j) (by omega)]
        rw [W_add, W_shr1 (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]
        apply congrArg W
        have : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        omega
      have hfCall : fetch im w1 = some (.base (.JAL .x1 2095704#21)) := by
        rw [CodeAt.fetch_at hcC 18 0xa59ff0ef#32 rfl w1 hw1_pc]; rfl
      have hrCall := step_jal hfCall
      let w2 := (w1.setReg .x1 (w1.pc + 4#64)).setPC (w1.pc + signExtend21 2095704#21)
      have hw2_pc : w2.pc = pcR := by
        change w1.pc + signExtend21 2095704#21 = pcR
        rw [hw1_pc]
        exact jal_rel0 pcR 1376 72 2095704#21 (by decide)
      have hw2_ra : w2.getReg .x1 = pcC + W 76 := by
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
        dpRow25_run hcR (w := w) (p := p) (k := 2 + j) (src := dst + 8 * chainStart W0 (2 + j))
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
      have hw3_pc' : w3.pc = pcC + W 76 := by
        rw [hw3_pc, hw2_ra]
        exact bv_and_not1_of_mod4 (pc_add_mod4 hcC.2.1 76 (by decide))
      let pPo := chPostBlk.res.pc.eval w3 + ((pcC + W 76) - 0x1000#64)
      let w4 := chPostBlk.res.st.toState w3 pPo
      have hrPo : Steps im w3 2 2 w4 := symRun_reloc chPostBlk rfl (CodeAt.sub hcC 19 2 (by decide)) w3 hw3_pc' trivial
      have hw4_mem : ∀ q, w4.getMem q = w3.getMem q := SymState.memEq_of_nil rfl w3 pPo
      have hw4_pres : RegsPreserved [.x18] w3 w4 := SymState.regsPreserved rfl w3 pPo
      have hw3_18 : w3.getReg .x18 = W (r + 1) :=
        (hw3_pres .x18 (by decide)).trans ((hw2_reg .x18 (by decide)).trans ((hw1_pres .x18 (by decide)).trans v18))
      have hw4_18 : w4.getReg .x18 = W r := by
        simp only [w4, SymState.toState_getReg, chPostBlk.res, RegFile.get, E.eval, BinOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
      have hw4_pc : w4.pc = if r = 0 then pcC + W 84 else pcC + W 64 := by
        dsimp only [w4, SymState.toState_pc, pPo]
        simp only [chPostBlk.res, E.eval, BinOp.eval, CmpOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega), show r + 1 - 1 = r by omega,
          show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
        by_cases hr0 : r = 0
        · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]; simpa only [show 4 * (19 + 2) = 84 from rfl] using rel_pc pcC 19 2
        · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]; simpa only [show 4 * (19 - 3) = 64 from rfl] using rel_pc_back pcC 19 3 (by decide) (by decide)
      have hw4_m : MemEqOutside [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (4 + j))] v w4 := fun q hq =>
        (hw4_mem q).trans ((hw3_m q (by simpa only [show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (4 + j) by omega] using hq)).trans (hw1_mem q))
      have hw4_rows : ∀ q ≤ 3 + j, HalfRow w4 w p q (dst + 8 * chainStart W0 q) (chainSpan W0 q) := by
        intro q hq
        by_cases hql : q = 3 + j
        · subst hql; intro i hi; rw [hw4_mem]; simpa only [show 2 + j + 1 = 3 + j by omega] using hw3_hr i hi
        · have hlt : q + 1 ≤ 3 + j := by omega
          have hm_q := hmono (q + 1) (3 + j) hlt
          have hm_3j := hmono (3 + j) (3 + cnt) (by omega)
          have hst_q : chainStart W0 (q + 1) = chainStart W0 q + chainSpan W0 q := rfl
          exact (vrows q (by omega)).keep hw4_m (by omega) (.inl (by omega))
      have hw4_pres_v : RegsPreserved chLoopClob v w4 := by
        have hs1 : ∀ r ∈ ([.x15] : List Reg), r ∈ chLoopClob := by unfold chLoopClob dpRowClob; decide
        have hs3 : ∀ r ∈ dpRowClob, r ∈ chLoopClob := by unfold chLoopClob dpRowClob; decide
        have hs4 : ∀ r ∈ ([.x18] : List Reg), r ∈ chLoopClob := by unfold chLoopClob dpRowClob; decide
        intro x hx
        exact (hw4_pres x (fun h => hx (hs4 x h))).trans
          ((hw3_pres x (fun h => hx (hs3 x h))).trans
          ((hw2_reg x (fun h => hx (by rw [h]; unfold chLoopClob dpRowClob; decide))).trans
          (hw1_pres x (fun h => hx (hs1 x h)))))
      have hcost_step : dpChainSteps W0 (j + 1) = dpChainSteps W0 j + 2 + 1 +
          dpRow25Steps W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2 := by
        simp only [dpChainSteps]; rw [show j + 2 = 2 + j by omega, show 2 + j + 1 = 3 + j by omega]
      have hccost_step : dpChainCycles W0 (j + 1) = dpChainCycles W0 j + 2 + 1 +
          dpRow25Cycles W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2 := by
        simp only [dpChainCycles]; rw [show j + 2 = 2 + j by omega, show 2 + j + 1 = 3 + j by omega]
      have hcost_mono : ∀ a b, a ≤ b → dpChainSteps W0 a ≤ dpChainSteps W0 b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => simp only [dpChainSteps]; omega
      have hccost_mono : ∀ a b, a ≤ b → dpChainCycles W0 a ≤ dpChainCycles W0 b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => simp only [dpChainCycles]; omega
      have hstep_one : Steps im v (2 + 1 + dpRow25Steps W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2)
          (2 + 1 + dpRow25Cycles W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2) w4 :=
        Steps.of_eq (((hrP.trans hrCall).trans (by rw [hW_eq] at hrRow; exact hrRow)).trans hrPo) (by omega) (by omega)
      cases r with
      | zero =>
        obtain rfl : cnt = j + 1 := by omega
        rw [if_pos rfl] at hw4_pc
        refine ⟨w4, Steps.of_eq hstep_one (by omega) (by omega), hw4_pc, hw4_pres_v,
          (hw4_pres .x10 (by decide)).trans (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw3_10),
          (hw4_pres .x11 (by decide)).trans (by rw [hw3_11, show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (3 + (j + 1)) by rw [show 3 + (j + 1) = 4 + j by omega, ← hst_next]; omega]),
          (hw4_pres .x12 (by decide)).trans (by rw [hW_eq] at hw3_12; exact hw3_12),
          (hw4_pres .x13 (by decide)).trans (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw3_13),
          (hw4_pres .x14 (by decide)).trans (by simpa only [show 2 + j + 1 = 2 + (j + 1) by omega] using hw3_14),
          fun q hq => hw4_rows q (by omega),
          by simpa only [show 3 + (j + 1) = 4 + j by omega] using hw4_m⟩
      | succ r' =>
        rw [if_neg (Nat.succ_ne_zero r')] at hw4_pc
        obtain ⟨t, hrt, htpc, htpres, ht10, ht11, ht12, ht13, ht14, htrows, htm⟩ :=
          ih (j + 1) w4 (by omega) (by omega) hw4_pc
            ((hw4_pres .x10 (by decide)).trans (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw3_10))
            ((hw4_pres .x11 (by decide)).trans (by rw [hw3_11, show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (3 + (j + 1)) by rw [show 3 + (j + 1) = 4 + j by omega, ← hst_next]; omega]))
            ((hw4_pres .x12 (by decide)).trans (by rw [hW_eq] at hw3_12; exact hw3_12))
            ((hw4_pres .x13 (by decide)).trans (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw3_13))
            ((hw4_pres .x14 (by decide)).trans (by simpa only [show 2 + j + 1 = 2 + (j + 1) by omega] using hw3_14))
            hw4_18 (hw4_pres_v .x20 (by decide) |>.trans v20)
            (fun q hq => hw4_rows q (by omega))
        have hcm1 := hcost_mono (j + 1) cnt (by omega)
        have hcm2 := hcost_mono j (j + 1) (by omega)
        have hccm1 := hccost_mono (j + 1) cnt (by omega)
        have hccm2 := hccost_mono j (j + 1) (by omega)
        refine ⟨t, Steps.of_eq (hstep_one.trans hrt) (by omega) (by omega), htpc,
          hw4_pres_v.trans htpres (fun _ h => h) (fun _ h => h),
          ht10, ht11, ht12, ht13, ht14, htrows,
          mem_trans_single hw4_m (by simpa only [show 3 + (j + 1) = 4 + j by omega] using htm)
            (by omega) (by have := hmono (4 + j) (3 + cnt) (by omega); omega)⟩
  obtain ⟨u6, hrL, hu6_pc, hu6_pres, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows, hu6_m⟩ :=
    hloop cnt 0 u5 hcnt (by omega) hu5_pc hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_18 hu5_20 hu5_rows
  have hfRet : fetch im u6 = some (.base (.JALR .x0 .x19 0#12)) := by
    rw [CodeAt.fetch_at hcC 21 0x00098067#32 rfl u6 hu6_pc]; rfl
  have hrRet := step_jalr0 hfRet
  have hu6_19 : u6.getReg .x19 = s.getReg .x1 := (hu6_pres .x19 (by decide)).trans hu5_19
  have hcost_ge : ∀ n, dpChainSteps W0 0 ≤ dpChainSteps W0 n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ k ih => change dpChainSteps W0 0 ≤ dpChainSteps W0 k + 2 + 1 + _ + 2; omega
  have hccost_ge : ∀ n, dpChainCycles W0 0 ≤ dpChainCycles W0 n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ k ih => change dpChainCycles W0 0 ≤ dpChainCycles W0 k + 2 + 1 + _ + 2; omega
  have hcost_ge_cnt := hcost_ge cnt
  have hccost_ge_cnt := hccost_ge cnt
  have hcost0 : dpChainSteps W0 0 = 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1 := rfl
  have hccost0 : dpChainCycles W0 0 = 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1 := rfl
  refine ⟨u6.setPC (u6.getReg .x19 &&& ~~~1#64),
    Steps.of_eq ((((((hrH.trans hrF).trans hrM).trans hrRm).trans hrS).trans hrL).trans hrRet)
      (by omega) (by omega),
    by rw [hu6_19]; rfl,
    hu5_pres_s.trans hu6_pres (fun _ h => h) (by unfold chLoopClob chClob dpRowClob; decide),
    hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows,
    mem_trans_single hu5_m hu6_m (by omega) (by omega)⟩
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
private abbrev ba0Code  : List (BitVec 32) := buildAllDpCode.take 4
private abbrev ba1Code  : List (BitVec 32) := (buildAllDpCode.drop 5).take 1
private abbrev ba2Code  : List (BitVec 32) := (buildAllDpCode.drop 7).take 6
private abbrev ba3Code  : List (BitVec 32) := (buildAllDpCode.drop 14).take 1
private abbrev ba4Code  : List (BitVec 32) := (buildAllDpCode.drop 16).take 2
private abbrev ba5Code  : List (BitVec 32) := (buildAllDpCode.drop 19).take 1
private abbrev ba6Code  : List (BitVec 32) := (buildAllDpCode.drop 21).take 1
private abbrev ba7Code  : List (BitVec 32) := (buildAllDpCode.drop 23).take 3
private abbrev ba8Code  : List (BitVec 32) := (buildAllDpCode.drop 27).take 1
private abbrev ba9Code  : List (BitVec 32) := (buildAllDpCode.drop 29).take 1
private abbrev ba10Code : List (BitVec 32) := (buildAllDpCode.drop 31).take 3
private abbrev ba11Code : List (BitVec 32) := (buildAllDpCode.drop 35).take 4
private abbrev ba12Code : List (BitVec 32) := (buildAllDpCode.drop 40).take 1
private abbrev ba13Code : List (BitVec 32) := (buildAllDpCode.drop 42).take 1
private abbrev ba14Code : List (BitVec 32) := (buildAllDpCode.drop 44).take 1
shrincs_block ba0Blk  := symRun {} ba0Code  0x1000#64 4
shrincs_block ba1Blk  := symRun {} ba1Code  0x1000#64 1
shrincs_block ba2Blk  := symRun {} ba2Code  0x1000#64 6
shrincs_block ba3Blk  := symRun {} ba3Code  0x1000#64 1
shrincs_block ba4Blk  := symRun {} ba4Code  0x1000#64 2
shrincs_block ba5Blk  := symRun {} ba5Code  0x1000#64 1
shrincs_block ba6Blk  := symRun {} ba6Code  0x1000#64 1
shrincs_block ba7Blk  := symRun {} ba7Code  0x1000#64 3
shrincs_block ba8Blk  := symRun {} ba8Code  0x1000#64 1
shrincs_block ba9Blk  := symRun {} ba9Code  0x1000#64 1
shrincs_block ba10Blk := symRun {} ba10Code 0x1000#64 3
shrincs_block ba11Blk := symRun {} ba11Code 0x1000#64 4
shrincs_block ba12Blk := symRun {} ba12Code 0x1000#64 1
shrincs_block ba13Blk := symRun {} ba13Code 0x1000#64 1
shrincs_block ba14Blk := symRun {} ba14Code 0x1000#64 1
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
theorem buildAllDp_run {im : Image}
    (hcRow : CodeAt im 0x1f90#64 dpRow25)
    (hcCopy : CodeAt im 0x20d0#64 copyWordsCode)
    (hcChain : CodeAt im 0x24f0#64 dpChainCode)
    (hcB : CodeAt im 0x1b50#64 buildAllDpCode)
    {s : MachineState} (hpc : s.pc = 0x1b50#64) (hsp : s.getReg .x2 = W 0xfffce4) :
    ∃ t, Steps im s 163340 200399 t ∧ t.pc = 0x4ef0#64 ∧
      t.getReg .x2 = W 0xfffce4 ∧ t.getReg .x10 = W 0xfffc90 ∧ t.getReg .x11 = W 0xff2568 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  have hcChain : CodeAt im (0x1f90#64 + W 1376) dpChainCode := hcChain
  set pcB : Word := 0x1b50#64
  have hpcB4 : pcB.toNat % 4 = 0 := by decide
  have hret_eq : ∀ k, k % 4 = 0 → (pcB + W k) &&& ~~~1#64 = pcB + W k := fun k hk =>
    bv_and_not1_of_mod4 (pc_add_mod4 hpcB4 k hk)
  have hr0 := symRun_reloc ba0Blk rfl (by simpa [ba0Code] using CodeAt.sub hcB 0 4 (by decide)) s hpc trivial
  let u0 := ba0Blk.res.st.toState s (ba0Blk.res.pc.eval s + (pcB - 0x1000#64))
  have hu0_pc : u0.pc = pcB + W 16 := bv_reloc_pc0 pcB 16
  have hu0_pres : RegsPreserved [.x11, .x12, .x18] s u0 := SymState.regsPreserved rfl s _
  have hu0_2 : u0.getReg .x2 = W 0xfffce4 := (hu0_pres .x2 (by decide)).trans hsp
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hf0 : fetch im u0 = some (.base (.JAL .x1 2448#21)) := by
    rw [CodeAt.fetch_at hcB 4 0x191000ef#32 rfl u0 hu0_pc]; rfl
  have hj0 := step_jal hf0
  let v0 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 2448#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain_run hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 2448#21 = 0x1f90#64 + W 1376; rw [hu0_pc]; decide)
      rfl rfl rfl (by decide) (by decide)
  have hs1_pc' : s1.pc = pcB + W 20 := by
    rw [hs1_pc]; change (u0.pc + 4#64) &&& ~~~1#64 = pcB + W 20
    rw [hu0_pc, BitVec.add_assoc]; exact hret_eq 20 (by decide)
  have hs1_2 : s1.getReg .x2 = W 0xfffce4 := (hs1_pres .x2 (by decide)).trans hu0_2
  have hr1a := symRun_reloc ba1Blk rfl (CodeAt.sub hcB 5 1 (by decide)) s1 hs1_pc' trivial
  let u1 := ba1Blk.res.st.toState s1 (ba1Blk.res.pc.eval s1 + ((pcB + W 20) - 0x1000#64))
  have hu1_pc : u1.pc = pcB + W 24 := rel_pc pcB 5 1
  have hu1_m : ∀ q, u1.getMem q = s1.getMem q := SymState.memEq_of_nil rfl s1 _
  have hu1_pres : RegsPreserved [.x15] s1 u1 := SymState.regsPreserved rfl s1 _
  have hf1 : fetch im u1 = some (.base (.JAL .x1 1064#21)) := by
    rw [CodeAt.fetch_at hcB 6 0x428000ef#32 rfl u1 hu1_pc]; rfl
  have hj1 := step_jal hf1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1064#21)
  obtain ⟨s2, hr2, hs2_pc, hs2_pres, _, hs2_11, _, _, _, _, hs2_row, hs2_m⟩ :=
    dpRow25_run hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 1064#21 = 0x1f90#64; rw [hu1_pc]; decide)
      ((hu1_pres .x10 (by decide)).trans hs1_10) ((hu1_pres .x11 (by decide)).trans hs1_11)
      ((hu1_pres .x12 (by decide)).trans hs1_12) ((hu1_pres .x13 (by decide)).trans hs1_13)
      ((hu1_pres .x14 (by decide)).trans hs1_14) rfl
      (fun i hi => (hu1_m _).trans (hs1_rows 10 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs2_pc' : s2.pc = pcB + W 28 := by
    rw [hs2_pc]; change (u1.pc + 4#64) &&& ~~~1#64 = pcB + W 28
    rw [hu1_pc, BitVec.add_assoc]; exact hret_eq 28 (by decide)
  have hs2_2 : s2.getReg .x2 = W 0xfffce4 := (hs2_pres .x2 (by decide)).trans ((hu1_pres .x2 (by decide)).trans hs1_2)
  have hs2_m_s : MemEqOutside [(0xff4a40, 0xff7b28)] s s2 :=
    mem_trans_single (fun q hq => (hu1_m q).trans ((hs1_m q hq).trans (hu0_m q))) hs2_m (by decide) (by decide)
  have hs2_dp43 : DataAt (dpBytes 43 0 11) 0xff4a40 s2 :=
    dpPack_43_data (fun r hr => (hs1_rows r hr).keep (fun q hq => (hs2_m q hq).trans (hu1_m q))
      (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide))) hs2_row
  have hs2_row9 : HalfRow s2 43 9 9 0xff6228 190 :=
    (hs1_rows 9 (by decide)).keep (fun q hq => (hs2_m q hq).trans (hu1_m q)) (by decide) (.inl (by decide))
  have hr2a := symRun_reloc ba2Blk rfl (CodeAt.sub hcB 7 6 (by decide)) s2 hs2_pc' trivial
  let u2 := ba2Blk.res.st.toState s2 (ba2Blk.res.pc.eval s2 + ((pcB + W 28) - 0x1000#64))
  have hu2_pc : u2.pc = pcB + W 52 := rel_pc pcB 7 6
  have hu2_m : ∀ q, u2.getMem q = s2.getMem q := SymState.memEq_of_nil rfl s2 _
  have hu2_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s2 u2 := SymState.regsPreserved rfl s2 _
  have hf2 : fetch im u2 = some (.base (.JAL .x1 1036#21)) := by
    rw [CodeAt.fetch_at hcB 13 0x40c000ef#32 rfl u2 hu2_pc]; rfl
  have hj2 := step_jal hf2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 1036#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRow25_run hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 1036#21 = 0x1f90#64; rw [hu2_pc]; decide)
      rfl ((hu2_pres .x11 (by decide)).trans hs2_11) rfl rfl rfl rfl
      (fun i hi => (hu2_m _).trans (hs2_row9 i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs3_pc' : s3.pc = pcB + W 56 := by
    rw [hs3_pc]; change (u2.pc + 4#64) &&& ~~~1#64 = pcB + W 56
    rw [hu2_pc, BitVec.add_assoc]; exact hret_eq 56 (by decide)
  have hs3_2 : s3.getReg .x2 = W 0xfffce4 := (hs3_pres .x2 (by decide)).trans ((hu2_pres .x2 (by decide)).trans hs2_2)
  have hr3a := symRun_reloc ba3Blk rfl (CodeAt.sub hcB 14 1 (by decide)) s3 hs3_pc' trivial
  let u3 := ba3Blk.res.st.toState s3 (ba3Blk.res.pc.eval s3 + ((pcB + W 56) - 0x1000#64))
  have hu3_pc : u3.pc = pcB + W 60 := rel_pc pcB 14 1
  have hu3_m : ∀ q, u3.getMem q = s3.getMem q := SymState.memEq_of_nil rfl s3 _
  have hu3_pres : RegsPreserved [.x15] s3 u3 := SymState.regsPreserved rfl s3 _
  have hf3 : fetch im u3 = some (.base (.JAL .x1 1028#21)) := by
    rw [CodeAt.fetch_at hcB 15 0x404000ef#32 rfl u3 hu3_pc]; rfl
  have hj3 := step_jal hf3
  let v3 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 1028#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRow25_run hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 1028#21 = 0x1f90#64; rw [hu3_pc]; decide)
      ((hu3_pres .x10 (by decide)).trans hs3_10) ((hu3_pres .x11 (by decide)).trans hs3_11)
      ((hu3_pres .x12 (by decide)).trans hs3_12) ((hu3_pres .x13 (by decide)).trans hs3_13)
      ((hu3_pres .x14 (by decide)).trans hs3_14) rfl
      (fun i hi => (hu3_m _).trans (hs3_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs4_pc' : s4.pc = pcB + W 64 := by
    rw [hs4_pc]; change (u3.pc + 4#64) &&& ~~~1#64 = pcB + W 64
    rw [hu3_pc, BitVec.add_assoc]; exact hret_eq 64 (by decide)
  have hs4_2 : s4.getReg .x2 = W 0xfffce4 := (hs4_pres .x2 (by decide)).trans ((hu3_pres .x2 (by decide)).trans hs3_2)
  have hs4_m_s2 : MemEqOutside [(0xff7b28, 0xff8e30)] s2 s4 :=
    mem_trans_single (fun q hq => (hu3_m q).trans ((hs3_m q hq).trans (hu2_m q))) hs4_m (by decide) (by decide)
  have hs4_mid : DataAt DpBoot.middle 0xff7b28 s4 :=
    middle_data (hs3_row.keep (fun q hq => (hs4_m q hq).trans (hu3_m q)) (by decide) (.inl (by decide))) hs4_row
  have hr4a := symRun_reloc ba4Blk rfl (CodeAt.sub hcB 16 2 (by decide)) s4 hs4_pc' trivial
  let u4 := ba4Blk.res.st.toState s4 (ba4Blk.res.pc.eval s4 + ((pcB + W 64) - 0x1000#64))
  have hu4_pc : u4.pc = pcB + W 72 := rel_pc pcB 16 2
  have hu4_m : ∀ q, u4.getMem q = s4.getMem q := SymState.memEq_of_nil rfl s4 _
  have hu4_pres : RegsPreserved [.x12, .x18] s4 u4 := SymState.regsPreserved rfl s4 _
  have hf4 : fetch im u4 = some (.base (.JAL .x1 2392#21)) := by
    rw [CodeAt.fetch_at hcB 18 0x159000ef#32 rfl u4 hu4_pc]; rfl
  have hj4 := step_jal hf4
  let v4 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2392#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2392#21 = 0x1f90#64 + W 1376; rw [hu4_pc]; decide)
      ((hu4_pres .x11 (by decide)).trans hs4_11) rfl rfl (by decide) (by decide)
  have hs5_pc' : s5.pc = pcB + W 76 := by
    rw [hs5_pc]; change (u4.pc + 4#64) &&& ~~~1#64 = pcB + W 76
    rw [hu4_pc, BitVec.add_assoc]; exact hret_eq 76 (by decide)
  have hs5_2 : s5.getReg .x2 = W 0xfffce4 := (hs5_pres .x2 (by decide)).trans ((hu4_pres .x2 (by decide)).trans hs4_2)
  have hr5a := symRun_reloc ba5Blk rfl (CodeAt.sub hcB 19 1 (by decide)) s5 hs5_pc' trivial
  let u5 := ba5Blk.res.st.toState s5 (ba5Blk.res.pc.eval s5 + ((pcB + W 76) - 0x1000#64))
  have hu5_pc : u5.pc = pcB + W 80 := rel_pc pcB 19 1
  have hu5_m : ∀ q, u5.getMem q = s5.getMem q := SymState.memEq_of_nil rfl s5 _
  have hu5_pres : RegsPreserved [.x15] s5 u5 := SymState.regsPreserved rfl s5 _
  have hf5 : fetch im u5 = some (.base (.JAL .x1 1008#21)) := by
    rw [CodeAt.fetch_at hcB 20 0x3f0000ef#32 rfl u5 hu5_pc]; rfl
  have hj5 := step_jal hf5
  let v5 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 1008#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 1008#21 = 0x1f90#64; rw [hu5_pc]; decide)
      ((hu5_pres .x10 (by decide)).trans hs5_10) ((hu5_pres .x11 (by decide)).trans hs5_11)
      ((hu5_pres .x12 (by decide)).trans hs5_12) ((hu5_pres .x13 (by decide)).trans hs5_13)
      ((hu5_pres .x14 (by decide)).trans hs5_14) rfl
      (fun i hi => (hu5_m _).trans (hs5_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs6_pc' : s6.pc = pcB + W 84 := by
    rw [hs6_pc]; change (u5.pc + 4#64) &&& ~~~1#64 = pcB + W 84
    rw [hu5_pc, BitVec.add_assoc]; exact hret_eq 84 (by decide)
  have hs6_2 : s6.getReg .x2 = W 0xfffce4 := (hs6_pres .x2 (by decide)).trans ((hu5_pres .x2 (by decide)).trans hs5_2)
  have hr6a := symRun_reloc ba6Blk rfl (CodeAt.sub hcB 21 1 (by decide)) s6 hs6_pc' trivial
  let u6 := ba6Blk.res.st.toState s6 (ba6Blk.res.pc.eval s6 + ((pcB + W 84) - 0x1000#64))
  have hu6_pc : u6.pc = pcB + W 88 := rel_pc pcB 21 1
  have hu6_m : ∀ q, u6.getMem q = s6.getMem q := SymState.memEq_of_nil rfl s6 _
  have hu6_pres : RegsPreserved [.x12] s6 u6 := SymState.regsPreserved rfl s6 _
  have hf6 : fetch im u6 = some (.base (.JAL .x1 1000#21)) := by
    rw [CodeAt.fetch_at hcB 22 0x3e8000ef#32 rfl u6 hu6_pc]; rfl
  have hj6 := step_jal hf6
  let v6 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 1000#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, hs7_12, _, _, _, hs7_row, hs7_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 1000#21 = 0x1f90#64; rw [hu6_pc]; decide)
      ((hu6_pres .x10 (by decide)).trans hs6_10) ((hu6_pres .x11 (by decide)).trans hs6_11)
      rfl ((hu6_pres .x13 (by decide)).trans hs6_13)
      ((hu6_pres .x14 (by decide)).trans hs6_14) ((hu6_pres .x15 (by decide)).trans hs6_15)
      (fun i hi => (hu6_m _).trans (hs6_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs7_pc' : s7.pc = pcB + W 92 := by
    rw [hs7_pc]; change (u6.pc + 4#64) &&& ~~~1#64 = pcB + W 92
    rw [hu6_pc, BitVec.add_assoc]; exact hret_eq 92 (by decide)
  have hs7_2 : s7.getReg .x2 = W 0xfffce4 := (hs7_pres .x2 (by decide)).trans ((hu6_pres .x2 (by decide)).trans hs6_2)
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
    have h1 : DataAt (dpBytes 43 0 11) 0xff4a40 s7 :=
      keep_data hs2_dp43 (fun a _ hi => (hs7_m_s4 a (by simp; rw [DpBoot.plain_bytes] at hi; omega)).trans
        (hs4_m_s2 a (by simp; rw [DpBoot.plain_bytes] at hi; omega))) (by rw [DpBoot.plain_bytes]; decide)
    have h2 : DataAt DpBoot.middle 0xff7b28 s7 :=
      keep_data hs4_mid (fun a _ hi => hs7_m_s4 a (by simp; rw [DpBoot.middle_bytes] at hi; omega))
        (by rw [DpBoot.middle_bytes]; decide)
    exact joinData (joinData h1 h2 (by rw [DpBoot.plain_bytes]) (by rw [DpBoot.plain_bytes])) hs7_dp54
      (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
      (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
  have hr7a := symRun_reloc ba7Blk rfl (CodeAt.sub hcB 23 3 (by decide)) s7 hs7_pc' trivial
  let u7 := ba7Blk.res.st.toState s7 (ba7Blk.res.pc.eval s7 + ((pcB + W 92) - 0x1000#64))
  have hu7_pc : u7.pc = pcB + W 104 := rel_pc pcB 23 3
  have hu7_m : ∀ q, u7.getMem q = s7.getMem q := SymState.memEq_of_nil rfl s7 _
  have hu7_pres : RegsPreserved [.x11, .x18] s7 u7 := SymState.regsPreserved rfl s7 _
  have hf7 : fetch im u7 = some (.base (.JAL .x1 2360#21)) := by
    rw [CodeAt.fetch_at hcB 26 0x139000ef#32 rfl u7 hu7_pc]; rfl
  have hj7 := step_jal hf7
  let v7 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 2360#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain_run hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_neg (by omega)])
      (by change u7.pc + signExtend21 2360#21 = 0x1f90#64 + W 1376; rw [hu7_pc]; decide)
      rfl ((hu7_pres .x12 (by decide)).trans hs7_12) rfl (by decide) (by decide)
  have hs8_pc' : s8.pc = pcB + W 108 := by
    rw [hs8_pc]; change (u7.pc + 4#64) &&& ~~~1#64 = pcB + W 108
    rw [hu7_pc, BitVec.add_assoc]; exact hret_eq 108 (by decide)
  have hs8_2 : s8.getReg .x2 = W 0xfffce4 := (hs8_pres .x2 (by decide)).trans ((hu7_pres .x2 (by decide)).trans hs7_2)
  have hr8a := symRun_reloc ba8Blk rfl (CodeAt.sub hcB 27 1 (by decide)) s8 hs8_pc' trivial
  let u8 := ba8Blk.res.st.toState s8 (ba8Blk.res.pc.eval s8 + ((pcB + W 108) - 0x1000#64))
  have hu8_pc : u8.pc = pcB + W 112 := rel_pc pcB 27 1
  have hu8_m : ∀ q, u8.getMem q = s8.getMem q := SymState.memEq_of_nil rfl s8 _
  have hu8_pres : RegsPreserved [.x15] s8 u8 := SymState.regsPreserved rfl s8 _
  have hf8 : fetch im u8 = some (.base (.JAL .x1 976#21)) := by
    rw [CodeAt.fetch_at hcB 28 0x3d0000ef#32 rfl u8 hu8_pc]; rfl
  have hj8 := step_jal hf8
  let v8 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 976#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 976#21 = 0x1f90#64; rw [hu8_pc]; decide)
      ((hu8_pres .x10 (by decide)).trans hs8_10) ((hu8_pres .x11 (by decide)).trans hs8_11)
      ((hu8_pres .x12 (by decide)).trans hs8_12) ((hu8_pres .x13 (by decide)).trans hs8_13)
      ((hu8_pres .x14 (by decide)).trans hs8_14) rfl
      (fun i hi => (hu8_m _).trans (hs8_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs9_pc' : s9.pc = pcB + W 116 := by
    rw [hs9_pc]; change (u8.pc + 4#64) &&& ~~~1#64 = pcB + W 116
    rw [hu8_pc, BitVec.add_assoc]; exact hret_eq 116 (by decide)
  have hs9_2 : s9.getReg .x2 = W 0xfffce4 := (hs9_pres .x2 (by decide)).trans ((hu8_pres .x2 (by decide)).trans hs8_2)
  have hr9a := symRun_reloc ba9Blk rfl (CodeAt.sub hcB 29 1 (by decide)) s9 hs9_pc' trivial
  let u9 := ba9Blk.res.st.toState s9 (ba9Blk.res.pc.eval s9 + ((pcB + W 116) - 0x1000#64))
  have hu9_pc : u9.pc = pcB + W 120 := rel_pc pcB 29 1
  have hu9_m : ∀ q, u9.getMem q = s9.getMem q := SymState.memEq_of_nil rfl s9 _
  have hu9_pres : RegsPreserved [.x15] s9 u9 := SymState.regsPreserved rfl s9 _
  have hf9 : fetch im u9 = some (.base (.JAL .x1 968#21)) := by
    rw [CodeAt.fetch_at hcB 30 0x3c8000ef#32 rfl u9 hu9_pc]; rfl
  have hj9 := step_jal hf9
  let v9 := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 968#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, hs10_11, hs10_12, _, _, _, hs10_row, hs10_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 968#21 = 0x1f90#64; rw [hu9_pc]; decide)
      ((hu9_pres .x10 (by decide)).trans hs9_10) ((hu9_pres .x11 (by decide)).trans hs9_11)
      ((hu9_pres .x12 (by decide)).trans hs9_12) ((hu9_pres .x13 (by decide)).trans hs9_13)
      ((hu9_pres .x14 (by decide)).trans hs9_14) rfl
      (fun i hi => (hu9_m _).trans (hs9_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs10_pc' : s10.pc = pcB + W 124 := by
    rw [hs10_pc]; change (u9.pc + 4#64) &&& ~~~1#64 = pcB + W 124
    rw [hu9_pc, BitVec.add_assoc]; exact hret_eq 124 (by decide)
  have hs10_2 : s10.getReg .x2 = W 0xfffce4 := (hs10_pres .x2 (by decide)).trans ((hu9_pres .x2 (by decide)).trans hs9_2)
  have hs10_m_s7 : MemEqOutside [(0xfea4e0, 0xfee580)] s7 s10 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu8_m q).trans ((hs8_m q hq).trans (hu7_m q)))
      (fun q hq => (hu9_m q).trans (hs9_m q hq)) (by decide) (by decide)) hs10_m (by decide) (by decide)
  have hs10_m_s8 : MemEqOutside [(0xfec9c0, 0xfee580)] s8 s10 :=
    mem_trans_single (fun q hq => (hu9_m q).trans ((hs9_m q hq).trans (hu8_m q))) hs10_m (by decide) (by decide)
  have hs10_spec0 : DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 s10 :=
    dataAt_pd_spec0
      (fun r hr => (hs8_rows r hr).keep hs10_m_s8 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs9_row.keep (fun q hq => (hs10_m q hq).trans (hu9_m q)) (by decide) (.inl (by decide))) hs10_row
  have hr10a := symRun_reloc ba10Blk rfl (CodeAt.sub hcB 31 3 (by decide)) s10 hs10_pc' trivial
  let u10 := ba10Blk.res.st.toState s10 (ba10Blk.res.pc.eval s10 + ((pcB + W 124) - 0x1000#64))
  have hu10_pc : u10.pc = pcB + W 136 := rel_pc pcB 31 3
  have hu10_m : ∀ q, u10.getMem q = s10.getMem q := SymState.memEq_of_nil rfl s10 _
  have hu10_pres : RegsPreserved [.x5, .x10] s10 u10 := SymState.regsPreserved rfl s10 _
  have hf10 : fetch im u10 = some (.base (.JAL .x1 1272#21)) := by
    rw [CodeAt.fetch_at hcB 34 0x4f8000ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 1272#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 1272#21 = 0x20d0#64; rw [hu10_pc]; decide)
      rfl ((hu10_pres .x11 (by decide)).trans hs10_11) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hs11_pc' : s11.pc = pcB + W 140 := by
    rw [hs11_pc]; change (u10.pc + 4#64) &&& ~~~1#64 = pcB + W 140
    rw [hu10_pc, BitVec.add_assoc]; exact hret_eq 140 (by decide)
  have hs11_2 : s11.getReg .x2 = W 0xfffce4 := (hs11_pres .x2 (by decide)).trans ((hu10_pres .x2 (by decide)).trans hs10_2)
  have hs11_12 : s11.getReg .x12 = W 53 := (hs11_pres .x12 (by decide)).trans ((hu10_pres .x12 (by decide)).trans hs10_12)
  have hs11_rows : ∀ r ≤ 8, HalfRow s11 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r) := by
    intro r hr i hi
    have hidx : chainStart 54 r + i < 961 := by
      have : chainStart 54 r + chainSpan 54 r ≤ 961 := by interval_cases r <;> decide
      omega
    have hread := hs11_cp (chainStart 54 r + i) hidx
    rw [show 0xfee580 + 8 * chainStart 54 r + 8 * i = 0xfee580 + 8 * (chainStart 54 r + i) by omega,
      hread, show v10.getMem _ = u10.getMem _ from rfl, hu10_m,
      hs10_m_s7 _ (by simp only [W, List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hs7_m_s5 _ (by simp only [W, List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      show 0xff8e30 + 8 * (chainStart 54 r + i) = 0xff8e30 + 8 * chainStart 54 r + 8 * i by omega,
      ← count_54_eq hr i]
    exact hs5_rows r (by omega) i hi
  have hs11_spec1a : DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 s11 :=
    dataAt_pd_spec1a hs11_rows
  have hr11a := symRun_reloc ba11Blk rfl (CodeAt.sub hcB 35 4 (by decide)) s11 hs11_pc' trivial
  let u11 := ba11Blk.res.st.toState s11 (ba11Blk.res.pc.eval s11 + ((pcB + W 140) - 0x1000#64))
  have hu11_pc : u11.pc = pcB + W 156 := rel_pc pcB 35 4
  have hu11_m : ∀ q, u11.getMem q = s11.getMem q := SymState.memEq_of_nil rfl s11 _
  have hu11_pres : RegsPreserved [.x10, .x13, .x14, .x15] s11 u11 := SymState.regsPreserved rfl s11 _
  have hu11_10 : u11.getReg .x10 = W 0xfefce0 := by
    simp only [u11, SymState.toState_getReg, ba11Blk.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hf11 : fetch im u11 = some (.base (.JAL .x1 932#21)) := by
    rw [CodeAt.fetch_at hcB 39 0x3a4000ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 932#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, hs12_12, hs12_13, hs12_14, _, hs12_row, hs12_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 932#21 = 0x1f90#64; rw [hu11_pc]; decide)
      hu11_10 ((hu11_pres .x11 (by decide)).trans hs11_11)
      ((hu11_pres .x12 (by decide)).trans hs11_12) rfl rfl rfl
      (fun i hi => (hu11_m _).trans (hs11_rows 8 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs12_pc' : s12.pc = pcB + W 160 := by
    rw [hs12_pc]; change (u11.pc + 4#64) &&& ~~~1#64 = pcB + W 160
    rw [hu11_pc, BitVec.add_assoc]; exact hret_eq 160 (by decide)
  have hs12_2 : s12.getReg .x2 = W 0xfffce4 := (hs12_pres .x2 (by decide)).trans ((hu11_pres .x2 (by decide)).trans hs11_2)
  have hr12a := symRun_reloc ba12Blk rfl (CodeAt.sub hcB 40 1 (by decide)) s12 hs12_pc' trivial
  let u12 := ba12Blk.res.st.toState s12 (ba12Blk.res.pc.eval s12 + ((pcB + W 160) - 0x1000#64))
  have hu12_pc : u12.pc = pcB + W 164 := rel_pc pcB 40 1
  have hu12_m : ∀ q, u12.getMem q = s12.getMem q := SymState.memEq_of_nil rfl s12 _
  have hu12_pres : RegsPreserved [.x5] s12 u12 := SymState.regsPreserved rfl s12 _
  have hf12 : fetch im u12 = some (.base (.JAL .x1 1244#21)) := by
    rw [CodeAt.fetch_at hcB 41 0x4dc000ef#32 rfl u12 hu12_pc]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 1244#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 1244#21 = 0x20d0#64; rw [hu12_pc]; decide)
      ((hu12_pres .x10 (by decide)).trans hs12_10) ((hu12_pres .x11 (by decide)).trans hs12_11) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs13_pc' : s13.pc = pcB + W 168 := by
    rw [hs13_pc]; change (u12.pc + 4#64) &&& ~~~1#64 = pcB + W 168
    rw [hu12_pc, BitVec.add_assoc]; exact hret_eq 168 (by decide)
  have hs13_2 : s13.getReg .x2 = W 0xfffce4 := (hs13_pres .x2 (by decide)).trans ((hu12_pres .x2 (by decide)).trans hs12_2)
  have hs13_10 : s13.getReg .x10 = W 0xff0388 := (hs13_pres .x10 (by decide)).trans ((hu12_pres .x10 (by decide)).trans hs12_10)
  have hs13_12 : s13.getReg .x12 = W 53 := (hs13_pres .x12 (by decide)).trans ((hu12_pres .x12 (by decide)).trans hs12_12)
  have hs13_13 : s13.getReg .x13 = W 396 := (hs13_pres .x13 (by decide)).trans ((hu12_pres .x13 (by decide)).trans hs12_13)
  have hs13_14 : s13.getReg .x14 = W 476 := (hs13_pres .x14 (by decide)).trans ((hu12_pres .x14 (by decide)).trans hs12_14)
  have hs13_row9b : HalfRow s13 54 8 9 0xff0fe8 239 := fun i hi =>
    (hs13_cp i hi).trans ((hu12_m _).trans (hs12_row i (by omega)))
  have hr13a := symRun_reloc ba13Blk rfl (CodeAt.sub hcB 42 1 (by decide)) s13 hs13_pc' trivial
  let u13 := ba13Blk.res.st.toState s13 (ba13Blk.res.pc.eval s13 + ((pcB + W 168) - 0x1000#64))
  have hu13_pc : u13.pc = pcB + W 172 := rel_pc pcB 42 1
  have hu13_m : ∀ q, u13.getMem q = s13.getMem q := SymState.memEq_of_nil rfl s13 _
  have hu13_pres : RegsPreserved [.x15] s13 u13 := SymState.regsPreserved rfl s13 _
  have hf13 : fetch im u13 = some (.base (.JAL .x1 916#21)) := by
    rw [CodeAt.fetch_at hcB 43 0x394000ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 916#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, hs14_11, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRow25_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 916#21 = 0x1f90#64; rw [hu13_pc]; decide)
      ((hu13_pres .x10 (by decide)).trans hs13_10) ((hu13_pres .x11 (by decide)).trans hs13_11)
      ((hu13_pres .x12 (by decide)).trans hs13_12) ((hu13_pres .x13 (by decide)).trans hs13_13)
      ((hu13_pres .x14 (by decide)).trans hs13_14) rfl
      (fun i hi => (hu13_m _).trans ((read_away hs13_m (by omega) (.inl (by omega))).trans ((hu12_m _).trans (hs12_row i hi))))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs14_pc' : s14.pc = pcB + W 176 := by
    rw [hs14_pc]; change (u13.pc + 4#64) &&& ~~~1#64 = pcB + W 176
    rw [hu13_pc, BitVec.add_assoc]; exact hret_eq 176 (by decide)
  have hs14_2 : s14.getReg .x2 = W 0xfffce4 := (hs14_pres .x2 (by decide)).trans ((hu13_pres .x2 (by decide)).trans hs13_2)
  have hr14a := symRun_reloc ba14Blk rfl (CodeAt.sub hcB 44 1 (by decide)) s14 hs14_pc' trivial
  let u14 := ba14Blk.res.st.toState s14 (ba14Blk.res.pc.eval s14 + ((pcB + W 176) - 0x1000#64))
  have hu14_pc : u14.pc = pcB + W 180 := rel_pc pcB 44 1
  have hu14_m : ∀ q, u14.getMem q = s14.getMem q := SymState.memEq_of_nil rfl s14 _
  have hu14_pres : RegsPreserved [.x10] s14 u14 := SymState.regsPreserved rfl s14 _
  have hu14_10 : u14.getReg .x10 = W 0xfffc90 := by
    simp only [u14, SymState.toState_getReg, ba14Blk.res, RegFile.get, E.eval, BinOp.eval, hs14_2]; decide
  have hfRet : fetch im u14 = some (.base (.JAL .x0 13036#21)) := by
    rw [CodeAt.fetch_at hcB 45 0x2ec0306f#32 rfl u14 hu14_pc]; rfl
  have hrRet := step_jal hfRet
  let t := (u14.setReg .x0 (u14.pc + 4#64)).setPC (u14.pc + signExtend21 13036#21)
  have ht_pc : t.pc = 0x4ef0#64 := by
    change u14.pc + signExtend21 13036#21 = 0x4ef0#64; rw [hu14_pc]; decide
  have ht_m : ∀ q, t.getMem q = s14.getMem q := fun q => (jal_getMem).trans (hu14_m q)
  have hm_pd : MemEqOutside [(0xfea4e0, 0xff2568)] s7 t := by
    have m1 : MemEqOutside [(0xfea4e0, 0xff0388)] s7 s11 :=
      mem_trans_single hs10_m_s7 (fun q hq => (hs11_m q hq).trans (hu10_m q)) (by decide) (by decide)
    have m2 : MemEqOutside [(0xff0388, 0xff1760)] s11 s13 :=
      mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
        (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide)
    have m3 : MemEqOutside [(0xff1760, 0xff2568)] s13 t :=
      fun q hq => (ht_m q).trans ((hs14_m q hq).trans (hu13_m q))
    exact mem_trans_single (mem_trans_single m1 m2 (by decide) (by decide)) m3 (by decide) (by decide)
  have hm_s10_t : MemEqOutside [(0xfee580, 0xff2568)] s10 t :=
    mem_trans_single (fun q hq => (hs11_m q hq).trans (hu10_m q))
      (mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
        (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide))
        (fun q hq => (ht_m q).trans ((hs14_m q hq).trans (hu13_m q))) (by decide) (by decide)) (by decide) (by decide)
  have hm_s11_t : MemEqOutside [(0xff0388, 0xff2568)] s11 t :=
    mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q))
      (fun q hq => (hs13_m q hq).trans (hu12_m q)) (by decide) (by decide))
      (fun q hq => (ht_m q).trans ((hs14_m q hq).trans (hu13_m q))) (by decide) (by decide)
  have hm_s12_t : MemEqOutside [(0xff0fe8, 0xff2568)] s12 t :=
    mem_trans_single (fun q hq => (hs13_m q hq).trans (hu12_m q))
      (fun q hq => (ht_m q).trans ((hs14_m q hq).trans (hu13_m q))) (by decide) (by decide)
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
      dataAt_pd_chunk (hs13_row9b.keep (fun q hq => (ht_m q).trans ((hs14_m q hq).trans (hu13_m q))) (by decide) (.inl (by decide)))
        (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
    have h10b : DataAt (PairedDisk.chunk (8, 10, 449)) 0xff1760 t :=
      dataAt_pd_chunk (fun i hi => (ht_m _).trans (hs14_row i hi))
        (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
    have l0 : ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk).length = 16544 := by
      rw [PairedDisk.chunk_len]; decide
    have l1a : (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk).length = 7688 := by
      rw [PairedDisk.chunk_len]; decide
    have l9a : (PairedDisk.chunk (8, 9, 396)).length = 3168 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have l9b : (PairedDisk.chunk (8, 9, 239)).length = 1912 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have h01 := joinData hsp0 hsp1a (by rw [l0]) (by rw [l0])
    have h02 := joinData h01 h9a (by rw [List.length_append, l0, l1a]) (by rw [List.length_append, l0, l1a])
    have h03 := joinData h02 h9b (by rw [List.length_append, List.length_append, l0, l1a, l9a])
      (by rw [List.length_append, List.length_append, l0, l1a, l9a])
    exact joinData h03 h10b (by rw [List.length_append, List.length_append, List.length_append, l0, l1a, l9a, l9b])
      (by rw [List.length_append, List.length_append, List.length_append, l0, l1a, l9a, l9b])
  have hsteps_eq :
      ((((((((((((((((((((((((((((((4 + 1) + dpChainSteps 43 8) + 1) + 1) + dpRow25Steps 43 211 399) + 6) + 1) +
      dpRow25Steps 42 190 210) + 1) + 1) + dpRow25Steps 42 210 399) + 2) + 1) + dpChainSteps 54 7) + 1) + 1) +
      dpRow25Steps 54 239 444) + 1) + 1) + dpRow25Steps 53 444 444) + 3) + 1) + dpChainSteps 53 7) + 1) + 1) +
      dpRow25Steps 53 235 439) + 1) + 1) + dpRow25Steps 53 439 449) + 3) + 1 + (4 + 5 * 961) + 4 + 1 +
      dpRow25Steps 53 213 396 + 1 + 1 + (4 + 5 * 239) + 1 + 1 + dpRow25Steps 53 396 449 + 1 + 1 = 163340 := by decide
  have hcycles_eq :
      ((((((((((((((((((((((((((((((4 + 1) + dpChainCycles 43 8) + 1) + 1) + dpRow25Cycles 43 211 399) + 6) + 1) +
      dpRow25Cycles 42 190 210) + 1) + 1) + dpRow25Cycles 42 210 399) + 2) + 1) + dpChainCycles 54 7) + 1) + 1) +
      dpRow25Cycles 54 239 444) + 1) + 1) + dpRow25Cycles 53 444 444) + 3) + 1) + dpChainCycles 53 7) + 1) + 1) +
      dpRow25Cycles 53 235 439) + 1) + 1) + dpRow25Cycles 53 439 449) + 3) + 1 + (4 + 5 * 961) + 4 + 1 +
      dpRow25Cycles 53 213 396 + 1 + 1 + (4 + 5 * 239) + 1 + 1 + dpRow25Cycles 53 396 449 + 1 + 1 = 200399 := by decide
  have hchain := hr0 |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2
    |>.trans hr2a |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
    |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hr5a |>.trans hj5 |>.trans hr6
    |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hr7a |>.trans hj7 |>.trans hr8
    |>.trans hr8a |>.trans hj8 |>.trans hr9 |>.trans hr9a |>.trans hj9 |>.trans hr10
    |>.trans hr10a |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12
    |>.trans hr12a |>.trans hj12 |>.trans hr13 |>.trans hr13a |>.trans hj13 |>.trans hr14
    |>.trans hr14a |>.trans hrRet
  refine ⟨t, Steps.of_eq hchain hsteps_eq hcycles_eq, ht_pc,
    (jal_getReg_ne (by decide)).trans ((hu14_pres .x2 (by decide)).trans hs14_2),
    (jal_getReg_ne (by decide)).trans hu14_10,
    (jal_getReg_ne (by decide)).trans ((hu14_pres .x11 (by decide)).trans hs14_11),
    ht_tables, ht_block, ?_⟩
  intro q hq
  have h1 : q.toNat < 0xff4a40 ∨ 0xffcf70 ≤ q.toNat := hq (0xff4a40, 0xffcf70) (by simp)
  have h2 : q.toNat < 0xfea4e0 ∨ 0xff2568 ≤ q.toNat := hq (0xfea4e0, 0xff2568) (by simp)
  exact (hm_pd q (by simp [h2])).trans (hs7_m_s q (by simp [h1]))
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
private theorem descOdd_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndNibBytes.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel
private theorem descEven_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((descAndNibBytes.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel
private theorem vfDiskNib_slices {s : MachineState} (h : DataAt vfDiskPackedNib 0xfffc70 s) :
    DataAt PairedDisk.metadata 0xfffc70 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffc90 s ∧
    DataAt descAndNibBytes 0xfffcc0 s ∧
    DataAt RankBoot.vsgCompactPad 0xfffd18 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPackedNib = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      (descAndNibBytes ++ RankBoot.vsgCompactPad)) := by
    simp only [vfDiskPackedNib, descAndNibBytes, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := split_data (b := 0xfffc90) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, r2⟩ := split_data (b := 0xfffcc0) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  obtain ⟨hdr, hsg⟩ := split_data (b := 0xfffd18) r2 (by rw [descAndNibBytes_len]) (by rw [descAndNibBytes_len])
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
/-! ### W2-Boot: Contiguous `R-f` (30w @ `0x4dc4`) + `R-b1` (74w @ `0x4e3c`) generators -/

def rfCode : List (BitVec 32) := [
  0x00ff4fb7#32, 0x940f8293#32, 0x00700337#32, 0x009e03b7#32, 0x00100e13#32, 0x00000e93#32, 0xc702b603#32, 0xc782b683#32,
  0xc862b023#32, 0xc872b423#32, 0x0016b713#32, 0x00471713#32, 0x40ee8733#32, 0x02c70733#32, 0xc8e2b823#32, 0x00469793#32,
  0xc8f2bc23#32, 0x40d00833#32, 0x02d87833#32, 0xcb02b023#32, 0xcbc2b423#32, 0x03c70733#32, 0x00e30333#32, 0x03c787b3#32,
  0x00f383b3#32, 0x001e1e13#32, 0x02800e93#32, 0x04028293#32, 0xfa0694e3#32, 0xf9f29ae3#32
]
theorem rfCode_len : rfCode.length = 30 := rfl

def rbInitCode : List (BitVec 32) := [0x00ff32b7#32, 0x97028293#32]
theorem rbInitCode_len : rbInitCode.length = 2 := rfl

def rbHoleA : List (BitVec 32) := [
  0x01800813#32, 0x00079663#32, 0x003e9813#32, 0x02880813#32,
  0x004e8793#32, 0x01e61a63#32, 0xfed2b823#32, 0x00000693#32,
  0x41d787b3#32, 0x41d787b3#32, 0x030686b3#32, 0x00f71733#32, 0xbd1fd06f#32]
theorem rbHoleA_len : rbHoleA.length = 13 := rfl

def rbHoleB : List (BitVec 32) := [
  0x02d2a423#32, 0x02e2a623#32, 0x0382b783#32, 0x02f68833#32,
  0x01030333#32, 0x02f70833#32, 0x010383b3#32, 0x53c0006f#32]
theorem rbHoleB_len : rbHoleB.length = 8 := rfl

def rbHoleC : List (BitVec 32) := [
  0x001f1693#32, 0x00d66863#32, 0x00068f13#32, 0x100006b7#32,
  0x40df8fb3#32, 0x41e606b3#32, 0x01069693#32, 0x01f686b3#32,
  0x0102b803#32, 0x00081463#32, 0x00d2b823#32, 0x1190206f#32]
theorem rbHoleC_len : rbHoleC.length = 12 := rfl

def rbHoleB1 : List (BitVec 32) := [
  0x00f60633#32, 0x04028293#32, 0xfffe0e13#32, 0x000e1e63#32,
  0xff838813#32, 0x004e9893#32, 0x41180833#32, 0x0104b423#32,
  0xe60e8a63#32, 0x4d40006f#32, 0x0002e683#32, 0xc11fd06f#32]
theorem rbHoleB1_len : rbHoleB1.length = 12 := rfl

def rbHoleA1 : List (BitVec 32) := [0x0042e703#32, 0x0062a423#32, 0x2440006f#32]
theorem rbHoleA1_len : rbHoleA1.length = 3 := rfl

def rbHoleA2 : List (BitVec 32) := [0x0072a623#32, 0x40e00833#32, 0x02e87833#32, 0x1350006f#32]
theorem rbHoleA2_len : rbHoleA2.length = 4 := rfl

def rbHoleF : List (BitVec 32) := [0x0302b023#32, 0x0302b783#32, 0x5950006f#32]
theorem rbHoleF_len : rbHoleF.length = 3 := rfl

structure RbHolesAt (im : Image) : Prop where
  holeA  : CodeAt im 0x40e0#64 rbHoleA
  holeB  : CodeAt im 0x1ce0#64 rbHoleB
  holeC  : CodeAt im 0x2238#64 rbHoleC
  holeB1 : CodeAt im 0x4b7c#64 rbHoleB1
  holeA1 : CodeAt im 0x27b8#64 rbHoleA1
  holeA2 : CodeAt im 0x2a04#64 rbHoleA2
  holeF  : CodeAt im 0x3344#64 rbHoleF

def rbCode : List (BitVec 32) := [
  0x0002b383#32, 0x0182be03#32, 0x00700337#32, 0x00100613#32, 0x0082bf83#32,
  0x00100f13#32, 0x00028493#32, 0x02028293#32, 0x0282be83#32, 0x1710006f#32]
theorem rbCode_len : rbCode.length = 10 := rfl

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

private abbrev rfInitCode  : List (BitVec 32) := rfCode.take 2
private abbrev rfResetCode : List (BitVec 32) := (rfCode.drop 2).take 4
private abbrev rfRowCode   : List (BitVec 32) := (rfCode.drop 6).take 23
private abbrev rfChkCode   : List (BitVec 32) := (rfCode.drop 29).take 1

shrincs_block rfInitBlk  := symRun {} rfInitCode  0x1ff4#64 2
shrincs_block rfResetBlk := symRun {} rfResetCode 0x1ffc#64 4
shrincs_block rfRowBlk   := symRun {} rfRowCode   0x200c#64 23
shrincs_block rfChkBlk   := symRun {} rfChkCode   0x2068#64 1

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

private theorem rfRow_run {im : Image} (hc : CodeAt im 0x200c#64 rfRowCode) (s : MachineState)
    (hpc : s.pc = 0x200c#64) {a : Nat} (ha1 : 912 ≤ a) (ha2 : a + 64 < 2 ^ 24) (ha8 : a % 8 = 0)
    (h5 : s.getReg .x5 = W a) :
    ∃ t cy, Steps im s 23 cy t ∧ cy ≤ 40 ∧
      t.pc = (if s.getMem (W (a - 904)) = 0#64 then 0x2068#64 else 0x200c#64) ∧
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
private theorem rf_loop {im : Image} (hc : CodeAt im 0x1ff4#64 rfCode) :
    ∀ n i (s : MachineState), i + n = 27 → 0 < n → s.pc = 0x200c#64 →
      s.getReg .x5 = W (fgA i) → s.getReg .x31 = W 0xff4000 → regsFGS s = fgSt i →
      (∀ j, i ≤ j → j < 27 → s.getMem (W (0xff35b0 + 64 * j)) = fgL j ∧
        s.getMem (W (0xff35b0 + 64 * j + 8)) = fgM j) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 28 * n ∧ c ≤ 45 * n ∧ t.pc = 0x206c#64 ∧ t.getReg .x10 = s.getReg .x10 ∧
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
    have hcR : CodeAt im 0x200c#64 rfRowCode := code_slice hc 6 23 (by decide) (by decide) (by decide)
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
      have hcC : CodeAt im 0x2068#64 rfChkCode := code_slice hc 29 1 (by decide) (by decide) (by decide)
      have sc := symRun_sound rfChkBlk hcC u upc trivial
      let t := rfChkBlk.res.toState u
      have tpc : t.pc = 0x206c#64 := by
        simp only [t, Result.toState_pc, rfChkBlk.res, E.eval, CmpOp.eval, u5, u31]; decide
      have tm : ∀ q, t.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
      have t10 : t.getReg .x10 = s.getReg .x10 := (SymState.regsPreserved (clob := []) rfl u _ .x10 (by decide)).trans (upres .x10 (by decide))
      refine ⟨t, 23 + 1, cu + 1, su.trans sc, by omega, by omega, tpc, t10, ?_, ?_⟩
      · intro q hq
        rw [tm, ukeep q (by omega)]
      · intro j c hj1 hj2 hc'
        obtain rfl : j = 26 := by omega
        rw [tm]; simpa [fgA] using ucell c hc'
    | succ n =>
      have hi1 : i + 1 < 27 := by omega
      have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 28 → cv ≤ 45 →
          v.pc = 0x200c#64 → v.getReg .x5 = W (fgA (i + 1)) → v.getReg .x31 = W 0xff4000 → v.getReg .x10 = s.getReg .x10 →
          regsFGS v = fgSt (i + 1) → (∀ q, v.getMem q = u.getMem q) →
          ∃ t k c, Steps im s k c t ∧ k ≤ 28 * (n + 2) ∧ c ≤ 45 * (n + 2) ∧ t.pc = 0x206c#64 ∧ t.getReg .x10 = s.getReg .x10 ∧
            (∀ q : Word, (q.toNat < 0xff35b0 + 64 * i ∨ 0xff3c70 ≤ q.toNat ∨ (q.toNat - 0xff35b0) % 64 < 16) →
              t.getMem q = s.getMem q) ∧
            (∀ j c, i ≤ j → j < 27 → c < 6 →
              t.getMem (W (0xff35b0 + 64 * j + 16 + 8 * c)) = (fOuts (fgSt j) (fgL j) (fgM j)).getD c 0) := by
        intro v kv cv sv hkv hcv vpc v5 v31 v10 vg vmem
        have vrows : ∀ j, i + 1 ≤ j → j < 27 → v.getMem (W (0xff35b0 + 64 * j)) = fgL j ∧
            v.getMem (W (0xff35b0 + 64 * j + 8)) = fgM j := by
          intro j hj1 hj2
          rw [vmem, ukeep _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            vmem, ukeep _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hrows j (by omega) hj2
        obtain ⟨t, k, c, st, hk, hc2, tpc, t10, tfr, tcl⟩ := ih (i + 1) v (by omega) (by omega) vpc v5 v31 vg vrows
        refine ⟨t, kv + k, cv + c, sv.trans st, by omega, by omega, tpc, t10.trans v10, ?_, ?_⟩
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
        have hcC : CodeAt im 0x2068#64 rfChkCode := code_slice hc 29 1 (by decide) (by decide) (by decide)
        have sc := symRun_sound rfChkBlk hcC u upc trivial
        let w := rfChkBlk.res.toState u
        have wpc : w.pc = 0x1ffc#64 := by
          simp only [w, Result.toState_pc, rfChkBlk.res, E.eval, CmpOp.eval, u5, u31]
          have hne : W (fgA i + 64) ≠ W 0xff4000 := W_ne (by unfold fgA; omega) (by decide) (by unfold fgA; omega)
          simp [hne]
        have hcRs : CodeAt im 0x1ffc#64 rfResetCode := code_slice hc 2 4 (by decide) (by decide) (by decide)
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
        have v10 : v.getReg .x10 = s.getReg .x10 := (SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl w _ .x10 (by decide)).trans ((SymState.regsPreserved (clob := []) rfl u _ .x10 (by decide)).trans (upres .x10 (by decide)))
        exact finish v (23 + 1 + 4) (cu + 1 + 4) ((su.trans sc).trans sr) (by omega) (by omega) rfl v5 v31 v10
          (by simp [v, regsFGS, Result.toState_getReg, rfResetBlk.res, RegFile.get, E.eval, fgSt, hM0]; rfl) vmem
      · rw [if_neg hM0] at upc
        exact finish u 23 cu su (by omega) (by omega) upc
          (by rw [u5]; rfl) u31 (upres .x10 (by decide)) (by rw [ug]; simp [fgSt, hM0]) (fun _ => rfl)

theorem rf_run {im : Image} (hc : CodeAt im 0x1ff4#64 rfCode) (s : MachineState) (hpc : s.pc = 0x1ff4#64)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M)
    (hfs : (M >>> (8 * 3136)) % 2 ^ (8 * 1728) = fSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 762 ∧ c ≤ 1221 ∧ t.pc = 0x206c#64 ∧ t.getReg .x10 = s.getReg .x10 ∧
      BytesAt t 0xff2970 54928 ((M % 2 ^ (8 * 3136)) + (fFullNat <<< (8 * 3136)) + ((M >>> (8 * 4864)) <<< (8 * 4864))) ∧
      MemEqOutside [(0xff35b0, 0xff3c70)] s t := by
  have hcI : CodeAt im 0x1ff4#64 rfInitCode := code_slice hc 0 2 (by decide) (by decide) (by decide)
  have hcRs : CodeAt im 0x1ffc#64 rfResetCode := code_slice hc 2 4 (by decide) (by decide) (by decide)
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
  obtain ⟨t, k, c, s2, hk, hc2, tpc, t10, tfr, tcl⟩ := rf_loop hc 27 0 u1 rfl (by decide) rfl u1_5 u1_31 rfl rows
  have ht10_s : t.getReg .x10 = s.getReg .x10 := t10.trans ((SymState.regsPreserved (clob := [.x6, .x7, .x28, .x29]) rfl u0 _ .x10 (by decide)).trans (SymState.regsPreserved (clob := [.x5, .x31]) rfl s _ .x10 (by decide)))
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
  refine ⟨t, 2 + 4 + k, 2 + 4 + c, (s0.trans s1).trans s2, by omega, by omega, tpc, ht10_s, ?_, ?_⟩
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

private abbrev rbLayerCode   : List (BitVec 32) := rbCode.take 9
private abbrev rbRec1aCode   : List (BitVec 32) := (rbHoleA2.drop 1).take 2
private abbrev rbRec1bCode   : List (BitVec 32) := rbHoleF.take 2
private abbrev rbRec1ChkCode : List (BitVec 32) := rbHoleA.take 2
private abbrev rbRec1ZCode   : List (BitVec 32) := (rbHoleA.drop 2).take 2
private abbrev rbRecLoChkCode: List (BitVec 32) := (rbHoleA.drop 4).take 2
private abbrev rbRecLo1Code  : List (BitVec 32) := (rbHoleA.drop 6).take 4
private abbrev rbRecMulCode  : List (BitVec 32) := (rbHoleA.drop 10).take 2
private abbrev rbRecUpd1Code : List (BitVec 32) := (rbHoleB.drop 2).take 5
private abbrev rbRecUpd2Code : List (BitVec 32) := rbHoleC.take 2
private abbrev rbRecD1Code   : List (BitVec 32) := (rbHoleC.drop 2).take 3
private abbrev rbRecHvCode   : List (BitVec 32) := (rbHoleC.drop 5).take 5
private abbrev rbRecW2ZCode  : List (BitVec 32) := (rbHoleC.drop 10).take 1
private abbrev rbRec3Code    : List (BitVec 32) := rbHoleB1.take 4
private abbrev rbEndCode     : List (BitVec 32) := (rbHoleB1.drop 4).take 5

shrincs_block rbInitBlk     := symRun {} rbInitCode     0x206c#64 2
shrincs_block rbLayerBlk    := symRun {} rbLayerCode    0x4210#64 9
shrincs_block rbRec1aBlk    := symRun {} rbRec1aCode    0x2a08#64 2
shrincs_block rbRec1bBlk    := symRun {} rbRec1bCode    0x3344#64 2
shrincs_block rbRec1ChkBlk  := symRun {} rbRec1ChkCode  0x40e0#64 2
shrincs_block rbRec1ZBlk    := symRun {} rbRec1ZCode    0x40e8#64 2
shrincs_block rbRecLoChkBlk := symRun {} rbRecLoChkCode 0x40f0#64 2
shrincs_block rbRecLo1Blk   := symRun {} rbRecLo1Code   0x40f8#64 4
shrincs_block rbRecMulBlk   := symRun {} rbRecMulCode   0x4108#64 2
shrincs_block rbRecUpd1Blk  := symRun {} rbRecUpd1Code  0x1ce8#64 5
shrincs_block rbRecUpd2Blk  := symRun {} rbRecUpd2Code  0x2238#64 2
shrincs_block rbRecD1Blk    := symRun {} rbRecD1Code    0x2240#64 3
shrincs_block rbRecHvBlk    := symRun {} rbRecHvCode    0x224c#64 5
shrincs_block rbRecW2ZBlk   := symRun {} rbRecW2ZCode   0x2260#64 1
shrincs_block rbRec3Blk     := symRun {} rbRec3Code     0x4b7c#64 4
shrincs_block rbEndBlk      := symRun {} rbEndCode      0x4b8c#64 5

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

private theorem step_lwu {im : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LWU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps im s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]

private theorem lwu_lo_eq_bCap (w : Word) : (extractWord32 w 0).zeroExtend 64 = bCap w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [extractWord32, bCap, BinOp.eval, BitVec.zeroExtend, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.toNat_ofNat]
  by_cases h32 : k < 32
  · have hk32 : 32 + k < 64 := by omega
    simp [hk, h32, hk32]
  · simp [hk, h32]; omega

private theorem lwu_hi_eq_bMd (w : Word) : (extractWord32 w 1).zeroExtend 64 = bMd w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [extractWord32, bMd, BinOp.eval, BitVec.zeroExtend, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.toNat_ofNat]
  by_cases h32 : k < 32
  · simp [hk, h32]
  · simp only [hk, h32, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge w (32 + k) (by omega)).symm

private theorem align_add4 {a : Nat} (ha8 : a % 8 = 0) (ha : a + 8 < 2 ^ 64) :
    alignToDword (W (a + 4)) = W a ∧ byteOffset (W (a + 4)) / 4 = 1 := by
  have ht : (W (a + 4)).toNat = a + 4 := bv_ofNat_toNat_of_lt (by omega)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ht, bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [byteOffset_eq, ht]; omega

private theorem align_self {a : Nat} (ha8 : a % 8 = 0) (ha : a < 2 ^ 64) :
    alignToDword (W a) = W a ∧ byteOffset (W a) / 4 = 0 := by
  have ht : (W a).toNat = a := bv_ofNat_toNat_of_lt ha
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ht]; omega
  · rw [byteOffset_eq, ht]; omega

private theorem bEs_branch (c ds : Word) :
    (if ds = 0#64 then BinOp.eval .add (BinOp.eval .sll c 3#64) 40#64 else 24#64) =
    BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sll c 3#64) 40#64)
      (BinOp.eval .mul (BinOp.eval .add (BinOp.eval .sll c 3#64) 16#64) (BinOp.eval .sltu 0#64 ds)) := by
  by_cases h : ds = 0#64
  · subst h; simp [BinOp.eval]
  · have hlt : BitVec.ult 0#64 ds = true := by
      rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero (fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0)))
    simp only [if_neg h, BinOp.eval, hlt, if_true]; bv_omega

private theorem bHv_branch (hv w2 : Word) :
    (if w2 = 0#64 then hv else w2) =
    BinOp.eval .add (BinOp.eval .mul hv (BinOp.eval .sltu w2 1#64)) w2 := by
  by_cases h : w2 = 0#64
  · subst h; simp [BinOp.eval]
  · have hlt : BitVec.ult w2 1#64 = false := by
      rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt]
      exact Nat.pos_of_ne_zero (fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0)))
    simp [if_neg h, BinOp.eval, hlt]

private theorem setWord32_pair_getMem (s : MachineState) {p : Nat} (hp8 : p % 8 = 0) (hp : p + 8 ≤ MEMORY_BYTES)
    (lo hi : Word) (hlo : lo.toNat < 2 ^ 32) (q : Word) :
    ((s.setWord32 (W p) (BitVec.ofNat 32 lo.toNat)).setWord32 (W (p + 4)) (BitVec.ofNat 32 hi.toNat)).getMem q =
      if q = W p then BinOp.eval .add (BinOp.eval .sll hi 32#64) lo else s.getMem q := by
  have hm := mem24
  by_cases hqp : q = W p
  · subst hqp
    rw [if_pos rfl, FoldGen.dword_w32 _ hp8 hp,
      FoldGen.w32_setWord32 _ _ (by omega) (by omega) (by omega) (by omega), if_neg (by omega),
      FoldGen.w32_setWord32 _ _ (by omega) (by omega) (by omega) (by omega), if_pos rfl,
      FoldGen.w32_setWord32 _ _ (by omega) (by omega) (by omega) (by omega), if_pos rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [W, BinOp.eval, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h32 : 32 % 2 ^ 64 % 64 = 32 := rfl
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
    rw [h32, Nat.mod_eq_of_lt hlo, Nat.mul_comm hi.toNat (2 ^ 32), h64, Nat.mul_mod_mul_left, Nat.add_comm]
  · rw [if_neg hqp]
    have hne : q.toNat ≠ p := fun e => hqp (BitVec.eq_of_toNat_eq (by rw [e, bv_ofNat_toNat_of_lt (by omega)]))
    rw [FoldGen.key_setWord32 _ _ (by omega) q (by omega), FoldGen.key_setWord32 _ _ (by omega) q (by omega)]

private theorem bEs_lo_branch (g : BBS) (w0 ds : Word) (hlo : 1 ≤ g.lo.toNat) :
    BinOp.eval .mul (if g.lo = 1#64 then 0#64 else bCap w0)
      (BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sll g.c 3#64) 40#64)
        (BinOp.eval .mul (BinOp.eval .add (BinOp.eval .sll g.c 3#64) 16#64) (BinOp.eval .sltu 0#64 ds))) =
    bEs g w0 ds := by
  unfold bEs
  by_cases h1 : g.lo = 1#64
  · rw [if_pos h1, h1]
    have hm0 : BinOp.eval .add (BinOp.eval .sltu 1#64 2#64) 18446744073709551615#64 = 0#64 := by decide
    dsimp only; rw [hm0]; simp only [BinOp.eval, BitVec.zero_mul, BitVec.and_zero, BitVec.mul_zero]
  · rw [if_neg h1]
    have hge : 2 ≤ g.lo.toNat := by
      have : g.lo.toNat ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq e)
      omega
    have hlt : BinOp.eval .sltu g.lo 2#64 = 0#64 := by
      change (if BitVec.ult g.lo 2#64 then 1#64 else 0#64) = 0#64
      rw [if_neg (by rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    have hm1 : BinOp.eval .add 0#64 18446744073709551615#64 = BitVec.allOnes 64 := by decide
    dsimp only; rw [hlt, hm1]; simp only [BinOp.eval, BitVec.and_allOnes]

private theorem bBs_lo_branch (g : BBS) (w0 : Word) (hlo : 1 ≤ g.lo.toNat) (hc : g.c = 0#64 ∨ g.c = 1#64) :
    BinOp.eval .sll (bMd w0)
      (if g.lo = 1#64 then BinOp.eval .sub (BinOp.eval .sub (BinOp.eval .add g.c 4#64) g.c) g.c
       else BinOp.eval .add g.c 4#64) = bBs g w0 := by
  unfold bBs
  by_cases h1 : g.lo = 1#64
  · rw [if_pos h1, h1]; dsimp only; congr 1; rcases hc with hc | hc <;> rw [hc] <;> decide
  · rw [if_neg h1]
    have hge : 2 ≤ g.lo.toNat := by
      have : g.lo.toNat ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq e)
      omega
    have hlt : BinOp.eval .sltu g.lo 2#64 = 0#64 := by
      change (if BitVec.ult g.lo 2#64 then 1#64 else 0#64) = 0#64
      rw [if_neg (by rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    dsimp only; rw [hlt]; congr 1; rcases hc with hc | hc <;> rw [hc] <;> decide

private theorem bPn_branch (g : BBS) :
    (if g.lo < BinOp.eval .sll g.p 1#64 then g.p else BinOp.eval .sll g.p 1#64) = bPn g := by
  unfold bPn bD
  have heq : (g.lo < BinOp.eval .sll g.p 1#64) ↔ BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) = true := by
    simp [BitVec.ult, BitVec.lt_def]
  by_cases h : BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) = true
  · rw [if_pos (heq.mpr h)]
    have h0 : BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64 = 0#64 := by
      change (if BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) then 1#64 else 0#64) ^^^ 1#64 = 0#64
      rw [if_pos h]; decide
    rw [h0]; simp only [BinOp.eval]; rw [show (0#64 : Word).toNat % 64 = 0 from rfl, BitVec.shiftLeft_zero]
  · rw [if_neg (fun h' => h (heq.mp h'))]
    have h1 : BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64 = 1#64 := by
      change (if BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) then 1#64 else 0#64) ^^^ 1#64 = 1#64
      rw [if_neg h]; decide
    rw [h1]

private theorem bHn_branch (g : BBS) :
    (if g.lo < BinOp.eval .sll g.p 1#64 then g.hd else BinOp.eval .sub g.hd 0x10000000#64) = bHn g := by
  unfold bHn bD
  have heq : (g.lo < BinOp.eval .sll g.p 1#64) ↔ BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) = true := by
    simp [BitVec.ult, BitVec.lt_def]
  by_cases h : BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) = true
  · rw [if_pos (heq.mpr h)]
    have h0 : BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64) 28#64 = 0#64 := by
      change ((if BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) then 1#64 else 0#64) ^^^ 1#64) <<< ((28#64 : Word).toNat % 64) = 0#64
      rw [if_pos h]; decide
    rw [h0]; simp only [BinOp.eval, BitVec.sub_zero]
  · rw [if_neg (fun h' => h (heq.mp h'))]
    have h1 : BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .sltu g.lo (BinOp.eval .sll g.p 1#64)) 1#64) 28#64 = 0x10000000#64 := by
      change ((if BitVec.ult g.lo (BinOp.eval .sll g.p 1#64) then 1#64 else 0#64) ^^^ 1#64) <<< ((28#64 : Word).toNat % 64) = 0x10000000#64
      rw [if_neg h]; decide
    rw [h1]

private def bStOk1 (i : Nat) (g : BBS) : Bool :=
  let es := bEs g (bW0 i) (bDs i)
  let g' := bStep g (bW0 i) (bDs i) (bN i)
  BitVec.ult g.e 0x100000000#64 &&
  BitVec.ult es 0x100000000#64 &&
  BitVec.ule 1#64 g.lo &&
  (g.c == 0#64 || g.c == 1#64) &&
  ((g.lo == 1#64) == (i == bStart (bLay i))) &&
  ((g.lo == g.p) == (g.lo == 1#64)) &&
  (!bLast i || ((g'.c == 0#64) == decide (i < 46)))

private def bStWalk : Nat → Nat → BBS → Bool
  | 0, _, _ => true
  | k + 1, i, g =>
    bStOk1 i g &&
    bStWalk k (i + 1) (if bLast i then bReset (bNextL i) else bStep g (bW0 i) (bDs i) (bN i))

private theorem bStWalk_ok : bStWalk 47 0 (bReset 0) = true := by decide +kernel

private theorem bStWalk_sound : ∀ (k i : Nat) (g : BBS),
    bStWalk k i g = true → g = bSt i → ∀ j, i ≤ j → j < i + k → bStOk1 j (bSt j) = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h1 h2; omega
  | succ k ih =>
    intro i g hw hg j h1 h2
    simp only [bStWalk, Bool.and_eq_true] at hw
    by_cases hji : j = i
    · subst hji; rw [← hg]; exact hw.1
    · exact ih (i + 1) _ hw.2 (by rw [hg]; rfl) j (by omega) (by omega)

private theorem bSt_props : ∀ i < 47,
    (bSt i).e.toNat < 2 ^ 32 ∧
    (bEs (bSt i) (bW0 i) (bDs i)).toNat < 2 ^ 32 ∧
    1 ≤ (bSt i).lo.toNat ∧
    ((bSt i).c = 0#64 ∨ (bSt i).c = 1#64) ∧
    ((bSt i).lo = 1#64 ↔ i = bStart (bLay i)) ∧
    ((bSt i).lo = (bSt i).p ↔ (bSt i).lo = 1#64) ∧
    (bLast i = true → ((bStep (bSt i) (bW0 i) (bDs i) (bN i)).c = 0#64 ↔ i < 46)) := by
  intro i hi
  have h := bStWalk_sound 47 0 (bReset 0) bStWalk_ok rfl i (Nat.zero_le i) hi
  simp only [bStOk1, BitVec.ult, BitVec.ule, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, beq_eq_beq] at h
  refine ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  intro hl
  rcases h.2 with hf | hiff
  · rw [hl] at hf; cases hf
  · exact iff_of_eq (by simpa only [decide_eq_true_eq, beq_iff_eq] using congrArg (· = true) hiff)

private theorem bStart_hdr16 : ∀ l < 4, bRecA (bStart l) - 16 = bHdrA l + 16 := by decide +kernel
private theorem bLast_c : ∀ i < 47, bLast i = true → ((bStep (bSt i) (bW0 i) (bDs i) (bN i)).c = 0#64 ↔ i < 46) := by
  intro i hi hl
  exact (bSt_props i hi).2.2.2.2.2.2 hl

private theorem rbLayer_run {im : Image} (hc : CodeAt im 0x4210#64 rbLayerCode) (s : MachineState)
    (hpc : s.pc = 0x4210#64) {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h5 : s.getReg .x5 = W h) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = 0x4234#64 ∧ t.getReg .x5 = W (h + 32) ∧ t.getReg .x9 = W h ∧
      t.getReg .x10 = s.getReg .x10 ∧
      regsBBS t = ⟨0x700000#64, s.getMem (W h), 1#64, s.getMem (W (h + 24)), s.getMem (W (h + 72)), 1#64,
        s.getMem (W (h + 8))⟩ ∧
      ∀ q, t.getMem q = s.getMem q := by
  have hm := mem24
  have v (k : Nat) (hk : k + 8 ≤ 80) (hk8 : k % 8 = 0) : accessValid (W (h + k)) 8 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e0 : W h + 0#64 = W h := BitVec.add_zero _
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have e24 : W h + 24#64 = W (h + 24) := bv_ofNat_add h 24
  have e32 : W h + 32#64 = W (h + 32) := bv_ofNat_add h 32
  have e72 : W h + 72#64 = W (h + 72) := bv_ofNat_add h 72
  have hobl : rbLayerBlk.res.obligs s := by
    simp only [rbLayerBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h5, e0, e8, e24, e32, e72, BitVec.add_zero]
    exact ⟨v 72 (by omega) rfl, v 8 (by omega) rfl, v 24 (by omega) rfl, by simpa using v 0 (by omega) rfl⟩
  have stA := symRun_sound rbLayerBlk hc s hpc hobl
  let t := rbLayerBlk.res.toState s
  refine ⟨t, stA, rfl,
    by simp only [t, Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval, h5, e32],
    by simp only [t, Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval, h5, BitVec.add_zero],
    SymState.regsPreserved (clob := [.x5, .x6, .x7, .x9, .x12, .x28, .x29, .x30, .x31]) rfl s _ .x10 (by decide),
    by simp only [regsBBS, t, Result.toState_getReg, rbLayerBlk.res, RegFile.get, E.eval, BinOp.eval,
         h5, e0, e8, e24, e32, e72, BitVec.add_zero],
    SymState.memEq_of_nil rfl s _⟩

set_option maxHeartbeats 2500000 in
private theorem rbRec_run {im : Image}
    (hh : RbHolesAt im) (s : MachineState)
    (hpc : s.pc = 0x4ba4#64) {a : Nat} (ha1 : 16 ≤ a) (ha : a + 64 ≤ 2 ^ 24) (ha8 : a % 8 = 0)
    (h5 : s.getReg .x5 = W a)
    (he32 : (s.getReg .x6).toNat < 2 ^ 32)
    (hes32 : (bEs (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48)))).toNat < 2 ^ 32)
    (hlo : 1 ≤ (s.getReg .x12).toNat)
    (hlo_p : s.getReg .x12 = s.getReg .x30 ↔ s.getReg .x12 = 1#64)
    (hc01 : s.getReg .x29 = 0#64 ∨ s.getReg .x29 = 1#64) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 50 ∧ c ≤ 140 ∧
      t.pc = (if (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).cnt = 0#64
              then 0x4b8c#64 else 0x4ba4#64) ∧
      t.getReg .x5 = W (a + 64) ∧ t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x10 = s.getReg .x10 ∧
      regsBBS t = bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56))) ∧
      (∀ idx < 4, t.getMem (W (a + bCellOff idx)) =
        (bOuts (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 16)))).getD idx 0) ∧
      (s.getReg .x12 = 1#64 → t.getMem (W (a - 16)) = bCap (s.getMem (W a))) ∧
      (∀ q : Word, q ≠ W (a + 8) → q ≠ W (a + 32) → q ≠ W (a + 40) → q ≠ W (a + 16) →
        (s.getReg .x12 = 1#64 → q ≠ W (a - 16)) → t.getMem q = s.getMem q) := by
  have hm := mem24
  have v (k : Nat) (hk : k + 8 ≤ 64) (hk8 : k % 8 = 0) : accessValid (W (a + k)) 8 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have vm16 : accessValid (W (a - 16)) 8 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e4  : W a + 4#64 = W (a + 4)   := bv_ofNat_add a 4
  have e8  : W a + 8#64 = W (a + 8)   := bv_ofNat_add a 8
  have e12 : W a + 12#64 = W (a + 12) := bv_ofNat_add a 12
  have e16 : W a + 16#64 = W (a + 16) := bv_ofNat_add a 16
  have e32 : W a + 32#64 = W (a + 32) := bv_ofNat_add a 32
  have e40 : W a + 40#64 = W (a + 40) := bv_ofNat_add a 40
  have e44 : W a + 44#64 = W (a + 44) := bv_ofNat_add a 44
  have e48 : W a + 48#64 = W (a + 48) := bv_ofNat_add a 48
  have e56 : W a + 56#64 = W (a + 56) := bv_ofNat_add a 56
  have em16 : W a + 18446744073709551600#64 = W (a - 16) := by
    have : W (a - 16) + 16#64 = W a := by rw [bv_ofNat_add, show a - 16 + 16 = a by omega]
    bv_omega
  have n8_32  : W (a + 8)  ≠ W (a + 32) := W_ne (by omega) (by omega) (by omega)
  have n8_48  : W (a + 8)  ≠ W (a + 48) := W_ne (by omega) (by omega) (by omega)
  have n32_48 : W (a + 32) ≠ W (a + 48) := W_ne (by omega) (by omega) (by omega)
  have n8_40  : W (a + 8)  ≠ W (a + 40) := W_ne (by omega) (by omega) (by omega)
  have n32_40 : W (a + 32) ≠ W (a + 40) := W_ne (by omega) (by omega) (by omega)
  have n8_56  : W (a + 8)  ≠ W (a + 56) := W_ne (by omega) (by omega) (by omega)
  have n32_56 : W (a + 32) ≠ W (a + 56) := W_ne (by omega) (by omega) (by omega)
  have n40_56 : W (a + 40) ≠ W (a + 56) := W_ne (by omega) (by omega) (by omega)
  have n8_16  : W (a + 8)  ≠ W (a + 16) := W_ne (by omega) (by omega) (by omega)
  have n32_16 : W (a + 32) ≠ W (a + 16) := W_ne (by omega) (by omega) (by omega)
  have n40_16 : W (a + 40) ≠ W (a + 16) := W_ne (by omega) (by omega) (by omega)
  have nm16_8  : W (a - 16) ≠ W (a + 8)  := W_ne (by omega) (by omega) (by omega)
  have nm16_16 : W (a - 16) ≠ W (a + 16) := W_ne (by omega) (by omega) (by omega)
  have nm16_32 : W (a - 16) ≠ W (a + 32) := W_ne (by omega) (by omega) (by omega)
  have nm16_40 : W (a - 16) ≠ W (a + 40) := W_ne (by omega) (by omega) (by omega)
  have nm16_56 : W (a - 16) ≠ W (a + 56) := W_ne (by omega) (by omega) (by omega)
  have hcL0   : CodeAt im 0x4ba4#64 [0x0002e683#32] := code_slice hh.holeB1 10 1 (by decide) (by decide) (by decide)
  have hcJ0a  : CodeAt im 0x4ba8#64 [0xc11fd06f#32] := code_slice hh.holeB1 11 1 (by decide) (by decide) (by decide)
  have hcL1   : CodeAt im 0x27b8#64 [0x0042e703#32] := code_slice hh.holeA1 0 1 (by decide) (by decide) (by decide)
  have hcSW0  : CodeAt im 0x27bc#64 [0x0062a423#32] := code_slice hh.holeA1 1 1 (by decide) (by decide) (by decide)
  have hcJ0b  : CodeAt im 0x27c0#64 [0x2440006f#32] := code_slice hh.holeA1 2 1 (by decide) (by decide) (by decide)
  have hcSW1  : CodeAt im 0x2a04#64 [0x0072a623#32] := code_slice hh.holeA2 0 1 (by decide) (by decide) (by decide)
  have hc1a   : CodeAt im 0x2a08#64 rbRec1aCode     := code_slice hh.holeA2 1 2 (by decide) (by decide) (by decide)
  have hcJ0c  : CodeAt im 0x2a10#64 [0x1350006f#32] := code_slice hh.holeA2 3 1 (by decide) (by decide) (by decide)
  have hc1b   : CodeAt im 0x3344#64 rbRec1bCode     := code_slice hh.holeF 0 2 (by decide) (by decide) (by decide)
  have hcJ1   : CodeAt im 0x334c#64 [0x5950006f#32] := code_slice hh.holeF 2 1 (by decide) (by decide) (by decide)
  have hc3    : CodeAt im 0x4b7c#64 rbRec3Code      := code_slice hh.holeB1 0 4 (by decide) (by decide) (by decide)
  have hc1Chk : CodeAt im 0x40e0#64 rbRec1ChkCode     := code_slice hh.holeA 0 2 (by decide) (by decide) (by decide)
  have hc1Z   : CodeAt im 0x40e8#64 rbRec1ZCode       := code_slice hh.holeA 2 2 (by decide) (by decide) (by decide)
  have hcLC   : CodeAt im 0x40f0#64 rbRecLoChkCode    := code_slice hh.holeA 4 2 (by decide) (by decide) (by decide)
  have hcL1b  : CodeAt im 0x40f8#64 rbRecLo1Code      := code_slice hh.holeA 6 4 (by decide) (by decide) (by decide)
  have hcMul  : CodeAt im 0x4108#64 rbRecMulCode      := code_slice hh.holeA 10 2 (by decide) (by decide) (by decide)
  have hcJ2   : CodeAt im 0x4110#64 [0xbd1fd06f#32] := code_slice hh.holeA 12 1 (by decide) (by decide) (by decide)
  have hcSW2 : CodeAt im 0x1ce0#64 [0x02d2a423#32] := code_slice hh.holeB 0 1 (by decide) (by decide) (by decide)
  have hcSW3 : CodeAt im 0x1ce4#64 [0x02e2a623#32] := code_slice hh.holeB 1 1 (by decide) (by decide) (by decide)
  have hcU1  : CodeAt im 0x1ce8#64 rbRecUpd1Code   := code_slice hh.holeB 2 5 (by decide) (by decide) (by decide)
  have hcJ3  : CodeAt im 0x1cfc#64 [0x53c0006f#32] := code_slice hh.holeB 7 1 (by decide) (by decide) (by decide)
  have hcU2  : CodeAt im 0x2238#64 rbRecUpd2Code   := code_slice hh.holeC 0 2 (by decide) (by decide) (by decide)
  have hcD1  : CodeAt im 0x2240#64 rbRecD1Code     := code_slice hh.holeC 2 3 (by decide) (by decide) (by decide)
  have hcHv  : CodeAt im 0x224c#64 rbRecHvCode     := code_slice hh.holeC 5 5 (by decide) (by decide) (by decide)
  have hcW2Z : CodeAt im 0x2260#64 rbRecW2ZCode    := code_slice hh.holeC 10 1 (by decide) (by decide) (by decide)
  have hcJ4  : CodeAt im 0x2264#64 [0x1190206f#32] := code_slice hh.holeC 11 1 (by decide) (by decide) (by decide)
  have hfL0 : fetch im s = some (.base (.LWU .x13 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcL0 0 0x0002e683#32 rfl s hpc]; rfl
  have stL0 := step_lwu hfL0 (by
    rw [h5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)
  let s1 := (s.setReg .x13 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
  have s1_pc0 : s1.pc = 0x4ba8#64 := by change s.pc + 4#64 = _; rw [hpc]; rfl
  have hfJ0a : fetch im s1 = some (.base (.JAL .x0 2087952#21)) := by
    rw [CodeAt.fetch_at hcJ0a 0 0xc11fd06f#32 rfl s1 s1_pc0]; rfl
  obtain ⟨s1J, stJ0a, s1J_pc, s1J_m, s1J_r⟩ :
      ∃ x : MachineState, Steps im s1 1 1 x ∧ x.pc = 0x27b8#64 ∧
        (∀ q, x.getMem q = s1.getMem q) ∧ (∀ r, x.getReg r = s1.getReg r) :=
    ⟨_, step_jal hfJ0a, jal_pc_eq 0x4ba8#64 s1_pc0 (by decide), fun _ => jal_getMem, fun _ => jal_x0_getReg⟩
  have s1_r : ∀ r, r ≠ .x13 → s1.getReg r = s.getReg r := fun r hr => by
    change (s.setReg .x13 _).getReg r = _; exact MachineState.getReg_setReg_ne s .x13 r _ hr.symm
  have s1_5 : s1.getReg .x5 = W a := (s1_r .x5 (by decide)).trans h5
  have s1_13 : s1.getReg .x13 = bCap (s.getMem (W a)) := by
    change (s.setReg .x13 _).getReg .x13 = _
    rw [MachineState.getReg_setReg_eq (by decide), h5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    unfold MachineState.getWord32; obtain ⟨ha1', ha2'⟩ := align_self ha8 (by omega); rw [ha1', ha2']; exact lwu_lo_eq_bCap _
  have hfL1 : fetch im s1J = some (.base (.LWU .x14 .x5 4#12)) := by
    rw [CodeAt.fetch_at hcL1 0 0x0042e703#32 rfl s1J s1J_pc]; rfl
  have stL1 := step_lwu hfL1 (by
    rw [s1J_r, s1_5, show signExtend12 4#12 = 4#64 from rfl, e4]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)
  let s2 := (s1J.setReg .x14 ((s1J.getWord32 (s1J.getReg .x5 + signExtend12 4#12)).zeroExtend 64)).setPC (s1J.pc + 4#64)
  have s2_pc : s2.pc = 0x27bc#64 := by change s1J.pc + 4#64 = _; rw [s1J_pc]; rfl
  have s2_m : ∀ q, s2.getMem q = s.getMem q := fun q => s1J_m q
  have s2_r : ∀ r, r ≠ .x13 → r ≠ .x14 → s2.getReg r = s.getReg r := fun r h13 h14 => by
    change (s1J.setReg .x14 _).getReg r = _
    rw [MachineState.getReg_setReg_ne s1J .x14 r _ h14.symm, s1J_r]; exact s1_r r h13
  have s2_13 : s2.getReg .x13 = bCap (s.getMem (W a)) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), s1J_r]; exact s1_13
  have s2_14 : s2.getReg .x14 = bMd (s.getMem (W a)) := by
    change (s1J.setReg .x14 _).getReg .x14 = _
    rw [MachineState.getReg_setReg_eq (by decide), s1J_r, s1_5, show signExtend12 4#12 = 4#64 from rfl, e4]
    unfold MachineState.getWord32; obtain ⟨ha1', ha2'⟩ := align_add4 ha8 (by omega)
    rw [ha1', ha2', s1J_m]; exact lwu_hi_eq_bMd _
  have hfSW0 : fetch im s2 = some (.base (.SW .x5 .x6 8#12)) := by
    rw [CodeAt.fetch_at hcSW0 0 0x0062a423#32 rfl s2 s2_pc]; rfl
  have stSW0 := step_sw hfSW0 (p := a + 8) (v := (s.getReg .x6).toNat)
    (by rw [s2_r .x5 (by decide) (by decide), h5]; exact e8)
    (by rw [s2_r .x6 (by decide) (by decide)]; exact BitVec.eq_of_toNat_eq (by simp [W])) (by omega) (by omega)
  let s2a := (s2.setWord32 (W (a + 8)) (BitVec.ofNat 32 (s.getReg .x6).toNat)).setPC (s2.pc + 4#64)
  have s2a_pc0 : s2a.pc = 0x27c0#64 := by change s2.pc + 4#64 = _; rw [s2_pc]; rfl
  have hfJ0b : fetch im s2a = some (.base (.JAL .x0 580#21)) := by
    rw [CodeAt.fetch_at hcJ0b 0 0x2440006f#32 rfl s2a s2a_pc0]; rfl
  let s2aJ := (s2a.setReg .x0 (s2a.pc + 4#64)).setPC (s2a.pc + signExtend21 580#21)
  have stJ0b : Steps im s2a 1 1 s2aJ := step_jal hfJ0b
  have s2aJ_pc : s2aJ.pc = 0x2a04#64 := jal_pc_eq 0x27c0#64 s2a_pc0 (by decide)
  have s2aJ_r : ∀ r, s2aJ.getReg r = s2.getReg r := fun _ => jal_x0_getReg
  have hfSW1 : fetch im s2aJ = some (.base (.SW .x5 .x7 12#12)) := by
    rw [CodeAt.fetch_at hcSW1 0 0x0072a623#32 rfl s2aJ s2aJ_pc]; rfl
  have stSW1 := step_sw hfSW1 (p := a + 12) (v := (s.getReg .x7).toNat)
    (by rw [s2aJ_r, s2_r .x5 (by decide) (by decide), h5]; exact e12)
    (by rw [s2aJ_r, s2_r .x7 (by decide) (by decide)]; exact BitVec.eq_of_toNat_eq (by simp [W])) (by omega) (by omega)
  let s2b := (s2aJ.setWord32 (W (a + 12)) (BitVec.ofNat 32 (s.getReg .x7).toNat)).setPC (s2aJ.pc + 4#64)
  have s2b_pc : s2b.pc = 0x2a08#64 := by change s2aJ.pc + 4#64 = _; rw [s2aJ_pc]; rfl
  have s2b_r : ∀ r, s2b.getReg r = s2.getReg r := fun r => s2aJ_r r
  have s2b_m : ∀ q, s2b.getMem q = if q = W (a + 8) then BinOp.eval .add (BinOp.eval .sll (s.getReg .x7) 32#64) (s.getReg .x6) else s.getMem q := fun q => by
    change (((((s2.setWord32 (W (a + 8)) (BitVec.ofNat 32 (s.getReg .x6).toNat)).setPC _).setReg .x0 _).setPC _).setWord32 (W (a + 12)) (BitVec.ofNat 32 (s.getReg .x7).toNat)).getMem q = _
    have hsw : ∀ (m : MachineState) (p1 p2 : Word) (v1 v2 : BitVec 32) (pc1 pc2 : Word) (ra0 : Word),
        (((((m.setWord32 p1 v1).setPC pc1).setReg .x0 ra0).setPC pc2).setWord32 p2 v2).getMem q = ((m.setWord32 p1 v1).setWord32 p2 v2).getMem q :=
      fun _ _ _ _ _ _ _ _ => rfl
    rw [hsw, show a + 12 = (a + 8) + 4 by omega, setWord32_pair_getMem s2 (p := a + 8) (by omega) (by omega) (s.getReg .x6) (s.getReg .x7) he32 q, s2_m]
  have st1a := symRun_sound rbRec1aBlk hc1a s2b s2b_pc trivial
  let u1_0 := rbRec1aBlk.res.toState s2b
  have u1_0_mem : ∀ q, u1_0.getMem q = s2b.getMem q := SymState.memEq_of_nil rfl s2b _
  have u1_0_r : ∀ r, r ∉ ([.x16] : List Reg) → u1_0.getReg r = s2.getReg r := fun r hr =>
    (SymState.regsPreserved (clob := [.x16]) rfl s2b _ r hr).trans (s2b_r r)
  have u1_0_16 : u1_0.getReg .x16 = BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd (s.getMem (W a)))) (bMd (s.getMem (W a))) := by
    simp only [u1_0, Result.toState_getReg, rbRec1aBlk.res, RegFile.get, E.eval, BinOp.eval, s2b_r, s2_14]
  have hfJ0c : fetch im u1_0 = some (.base (.JAL .x0 2356#21)) := by
    rw [CodeAt.fetch_at hcJ0c 0 0x1350006f#32 rfl u1_0 rfl]; rfl
  obtain ⟨u1_0J, stJ0c, u1_0J_pc, u1_0J_m, u1_0J_r⟩ :
      ∃ x : MachineState, Steps im u1_0 1 1 x ∧ x.pc = 0x3344#64 ∧
        (∀ q, x.getMem q = s2b.getMem q) ∧ (∀ r, x.getReg r = u1_0.getReg r) :=
    ⟨_, step_jal hfJ0c, jal_pc_eq 0x2a10#64 rfl (by decide), fun q => (jal_getMem).trans (u1_0_mem q), fun _ => jal_x0_getReg⟩
  have hobl1b : rbRec1bBlk.res.obligs u1_0J := by
    simp only [rbRec1bBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u1_0J_r, u1_0_r .x5 (by decide), s2_r .x5 (by decide) (by decide), h5, e32, e48]
    exact ⟨v 48 (by omega) rfl, v 32 (by omega) rfl⟩
  have st1b := symRun_sound rbRec1bBlk hc1b u1_0J u1_0J_pc hobl1b
  let u1a := rbRec1bBlk.res.toState u1_0J
  have u1a_mem : ∀ q, u1a.getMem q =
      if q = W (a + 32) then BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd (s.getMem (W a)))) (bMd (s.getMem (W a)))
      else s2b.getMem q := fun q => by
    rw [show u1a = rbRec1bBlk.res.toState u1_0J from rfl, Result.toState_getMem]
    simp only [rbRec1bBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, u1_0J_r, u1_0_r .x5 (by decide), s2_r .x5 (by decide) (by decide), u1_0_16, h5, e32, u1_0J_m]
  have u1a_r : ∀ r, r ∉ ([.x15, .x16] : List Reg) → u1a.getReg r = s2.getReg r := fun r hr =>
    ((SymState.regsPreserved (clob := [.x15]) rfl u1_0J _ r (by intro h; apply hr; simp at h; simp [h])).trans (u1_0J_r r)).trans
      (u1_0_r r (by intro h; apply hr; simp at h; simp [h]))
  have u1a_15 : u1a.getReg .x15 = s.getMem (W (a + 48)) := by
    simp only [u1a, Result.toState_getReg, rbRec1bBlk.res, RegFile.get, E.eval, BinOp.eval, memEval, Addr.eval,
      UnOp.eval, LoadKind.fromWord, u1_0J_r, u1_0_r .x5 (by decide), s2_r .x5 (by decide) (by decide), h5, e48, e32, n32_48.symm, if_false, u1_0J_m, s2b_m, n8_48.symm]
  have hfJ1 : fetch im u1a = some (.base (.JAL .x0 3476#21)) := by
    rw [CodeAt.fetch_at hcJ1 0 0x5950006f#32 rfl u1a rfl]; rfl
  obtain ⟨u1aJ, stJ1, u1aJ_pc, u1aJ_m, u1aJ_r⟩ :
      ∃ x : MachineState, Steps im u1a 1 1 x ∧ x.pc = 0x40e0#64 ∧
        (∀ q, x.getMem q = u1a.getMem q) ∧ (∀ r, x.getReg r = u1a.getReg r) :=
    ⟨_, step_jal hfJ1, jal_pc_eq 0x334c#64 rfl (by decide), fun _ => jal_getMem, fun _ => jal_x0_getReg⟩
  have st1chk := symRun_sound rbRec1ChkBlk hc1Chk u1aJ u1aJ_pc trivial
  let u1 := rbRec1ChkBlk.res.toState u1aJ
  have u1_mem : ∀ q, u1.getMem q =
      if q = W (a + 32) then BinOp.eval .remu (BinOp.eval .sub 0#64 (bMd (s.getMem (W a)))) (bMd (s.getMem (W a)))
      else s2b.getMem q := fun q => ((SymState.memEq_of_nil rfl u1aJ _ q).trans (u1aJ_m q)).trans (u1a_mem q)
  have u1_r : ∀ r, r ∉ ([.x15, .x16] : List Reg) → u1.getReg r = s2.getReg r := fun r hr =>
    ((SymState.regsPreserved (clob := [.x16]) rfl u1aJ _ r (by intro h; apply hr; simp at h; simp [h])).trans (u1aJ_r r)).trans (u1a_r r hr)
  have u1_16 : u1.getReg .x16 = 24#64 := rfl
  have u1_pc : u1.pc = if s.getMem (W (a + 48)) = 0#64 then 0x40e8#64 else 0x40f0#64 := by
    simp only [u1, Result.toState_pc, rbRec1ChkBlk.res, E.eval, CmpOp.eval, BinOp.eval, u1aJ_r, u1a_15]
    by_cases h48 : s.getMem (W (a + 48)) = 0#64 <;> simp [h48]
  have st1 := (((st1a.trans stJ0c).trans st1b).trans stJ1).trans st1chk
  have hbr1 : ∃ u2 k1 c1, Steps im s2b k1 c1 u2 ∧ k1 ≤ 10 ∧ c1 ≤ 52 ∧ u2.pc = 0x40f0#64 ∧
      (∀ q, u2.getMem q = u1.getMem q) ∧
      (∀ r, r ∉ ([.x15, .x16] : List Reg) → u2.getReg r = s2.getReg r) ∧
      u2.getReg .x16 = BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sll (s.getReg .x29) 3#64) 40#64)
        (BinOp.eval .mul (BinOp.eval .add (BinOp.eval .sll (s.getReg .x29) 3#64) 16#64) (BinOp.eval .sltu 0#64 (s.getMem (W (a + 48))))) := by
    by_cases h48 : s.getMem (W (a + 48)) = 0#64
    · rw [if_pos h48] at u1_pc
      have st1Z := symRun_sound rbRec1ZBlk hc1Z u1 u1_pc trivial
      let u2 := rbRec1ZBlk.res.toState u1
      refine ⟨u2, rbRec1aBlk.res.steps + 1 + rbRec1bBlk.res.steps + 1 + rbRec1ChkBlk.res.steps + rbRec1ZBlk.res.steps,
        rbRec1aBlk.res.cycles + 1 + rbRec1bBlk.res.cycles + 1 + rbRec1ChkBlk.res.cycles + rbRec1ZBlk.res.cycles,
        st1.trans st1Z, by decide, by decide, rfl, SymState.memEq_of_nil rfl u1 _,
        fun r hr => (SymState.regsPreserved (clob := [.x16]) rfl u1 _ r (by intro h; apply hr; simp at h; simp [h])).trans (u1_r r hr), ?_⟩
      rw [← bEs_branch, if_pos h48]
      simp only [u2, Result.toState_getReg, rbRec1ZBlk.res, RegFile.get, E.eval, BinOp.eval,
        u1_r .x29 (by decide), s2_r .x29 (by decide) (by decide)]
    · rw [if_neg h48] at u1_pc
      refine ⟨u1, rbRec1aBlk.res.steps + 1 + rbRec1bBlk.res.steps + 1 + rbRec1ChkBlk.res.steps,
        rbRec1aBlk.res.cycles + 1 + rbRec1bBlk.res.cycles + 1 + rbRec1ChkBlk.res.cycles, st1, by decide, by decide, u1_pc, fun _ => rfl, u1_r, ?_⟩
      rw [← bEs_branch, if_neg h48, u1_16]
  obtain ⟨u2, k1, c1, st12, hk1, hc1', u2_pc, u2_m, u2_r, u2_16⟩ := hbr1
  have stLC := symRun_sound rbRecLoChkBlk hcLC u2 u2_pc trivial
  let u2a := rbRecLoChkBlk.res.toState u2
  have u2a_m : ∀ q, u2a.getMem q = u1.getMem q := fun q => (SymState.memEq_of_nil rfl u2 _ q).trans (u2_m q)
  have u2a_r : ∀ r, r ∉ ([.x15] : List Reg) → u2a.getReg r = u2.getReg r :=
    SymState.regsPreserved (clob := [.x15]) rfl u2 _
  have u2a_15 : u2a.getReg .x15 = BinOp.eval .add (s.getReg .x29) 4#64 := by
    simp only [u2a, Result.toState_getReg, rbRecLoChkBlk.res, RegFile.get, E.eval, BinOp.eval,
      u2_r .x29 (by decide), s2_r .x29 (by decide) (by decide)]
  have u2a_pc : u2a.pc = if s.getReg .x12 = 1#64 then 0x40f8#64 else 0x4108#64 := by
    simp only [u2a, Result.toState_pc, rbRecLoChkBlk.res, E.eval, CmpOp.eval,
      u2_r .x12 (by decide), s2_r .x12 (by decide) (by decide),
      u2_r .x30 (by decide), s2_r .x30 (by decide) (by decide)]
    by_cases h1 : s.getReg .x12 = 1#64
    · have heq : s.getReg .x30 = 1#64 := (hlo_p.mpr h1).symm.trans h1
      simp [h1, heq]
    · have hne : s.getReg .x12 ≠ s.getReg .x30 := fun h => h1 (hlo_p.mp h)
      simp [h1, hne]
  have hbrLo : ∃ u2b kLo cLo, Steps im u2a kLo cLo u2b ∧ kLo ≤ 4 ∧ cLo ≤ 4 ∧ u2b.pc = 0x4108#64 ∧
      (∀ q, u2b.getMem q = if s.getReg .x12 = 1#64 ∧ q = W (a - 16) then bCap (s.getMem (W a)) else u1.getMem q) ∧
      (∀ r, r ∉ ([.x13, .x15] : List Reg) → u2b.getReg r = u2a.getReg r) ∧
      u2b.getReg .x13 = (if s.getReg .x12 = 1#64 then 0#64 else bCap (s.getMem (W a))) ∧
      u2b.getReg .x15 = (if s.getReg .x12 = 1#64 then BinOp.eval .sub (BinOp.eval .sub (BinOp.eval .add (s.getReg .x29) 4#64) (s.getReg .x29)) (s.getReg .x29) else BinOp.eval .add (s.getReg .x29) 4#64) := by
    by_cases h1 : s.getReg .x12 = 1#64
    · rw [if_pos h1] at u2a_pc
      have u2a_5 : u2a.getReg .x5 = W a := (u2a_r .x5 (by decide)).trans ((u2_r .x5 (by decide)).trans ((s2_r .x5 (by decide) (by decide)).trans h5))
      have u2a_13 : u2a.getReg .x13 = bCap (s.getMem (W a)) := (u2a_r .x13 (by decide)).trans ((u2_r .x13 (by decide)).trans s2_13)
      have u2a_29 : u2a.getReg .x29 = s.getReg .x29 := (u2a_r .x29 (by decide)).trans ((u2_r .x29 (by decide)).trans (s2_r .x29 (by decide) (by decide)))
      have hoblL : rbRecLo1Blk.res.obligs u2a := by
        simp only [rbRecLo1Blk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2a_5, em16]; exact vm16
      have stL1b := symRun_sound rbRecLo1Blk hcL1b u2a u2a_pc hoblL
      let u2b := rbRecLo1Blk.res.toState u2a
      refine ⟨u2b, 4, 4, stL1b, by decide, by decide, rfl, ?_,
        SymState.regsPreserved (clob := [.x13, .x15]) rfl u2a _,
        by simp [u2b, Result.toState_getReg, rbRecLo1Blk.res, RegFile.get, E.eval, BinOp.eval, h1],
        by simp [u2b, Result.toState_getReg, rbRecLo1Blk.res, RegFile.get, E.eval, BinOp.eval, h1, u2a_15, u2a_29]⟩
      intro q
      rw [show u2b = rbRecLo1Blk.res.toState u2a from rfl, Result.toState_getMem]
      simp only [rbRecLo1Blk.res, memEval, Addr.eval, E.eval, u2a_5, u2a_13, em16, u2a_m, h1, true_and]
    · rw [if_neg h1] at u2a_pc
      refine ⟨u2a, 0, 0, Steps.refl _, by decide, by decide, u2a_pc,
        fun q => by simp [h1, u2a_m], fun _ _ => rfl,
        by rw [if_neg h1]; exact (u2a_r .x13 (by decide)).trans ((u2_r .x13 (by decide)).trans s2_13),
        by rw [if_neg h1]; exact u2a_15⟩
  obtain ⟨u2b, kLo, cLo, stLo, hkLo, hcLo, u2b_pc, u2b_m, u2b_r, u2b_13, u2b_15⟩ := hbrLo
  have stMul := symRun_sound rbRecMulBlk hcMul u2b u2b_pc trivial
  let u2c := rbRecMulBlk.res.toState u2b
  have u2c_m : ∀ q, u2c.getMem q = u2b.getMem q := SymState.memEq_of_nil rfl u2b _
  have u2c_r : ∀ r, r ∉ ([.x13, .x14] : List Reg) → u2c.getReg r = u2b.getReg r :=
    SymState.regsPreserved (clob := [.x13, .x14]) rfl u2b _
  have u2c_13 : u2c.getReg .x13 = bEs (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) := by
    have h16 : u2b.getReg .x16 = _ := (u2b_r .x16 (by decide)).trans ((u2a_r .x16 (by decide)).trans u2_16)
    simp only [u2c, Result.toState_getReg, rbRecMulBlk.res, RegFile.get, E.eval, BinOp.eval, u2b_13, h16]
    exact bEs_lo_branch (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) hlo
  have u2c_14 : u2c.getReg .x14 = bBs (regsBBS s) (s.getMem (W a)) := by
    have h14 : u2b.getReg .x14 = bMd (s.getMem (W a)) := (u2b_r .x14 (by decide)).trans ((u2a_r .x14 (by decide)).trans ((u2_r .x14 (by decide)).trans s2_14))
    simp only [u2c, Result.toState_getReg, rbRecMulBlk.res, RegFile.get, E.eval, BinOp.eval, h14, u2b_15]
    exact bBs_lo_branch (regsBBS s) (s.getMem (W a)) hlo hc01
  have u2c_r_s : ∀ r, r ∉ ([.x13, .x14, .x15, .x16, .x17] : List Reg) → u2c.getReg r = s.getReg r := fun r hr =>
    (u2c_r r (fun h => hr ((by decide : ∀ x ∈ ([.x13, .x14] : List Reg), x ∈ [.x13, .x14, .x15, .x16, .x17]) r h))).trans
      ((u2b_r r (fun h => hr ((by decide : ∀ x ∈ ([.x13, .x15] : List Reg), x ∈ [.x13, .x14, .x15, .x16, .x17]) r h))).trans
      ((u2a_r r (fun h => hr ((by decide : ∀ x ∈ ([.x15] : List Reg), x ∈ [.x13, .x14, .x15, .x16, .x17]) r h))).trans
      ((u2_r r (fun h => hr ((by decide : ∀ x ∈ ([.x15, .x16] : List Reg), x ∈ [.x13, .x14, .x15, .x16, .x17]) r h))).trans
      (s2_r r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))))))
  have hfJ2 : fetch im u2c = some (.base (.JAL .x0 2087888#21)) := by
    rw [CodeAt.fetch_at hcJ2 0 0xbd1fd06f#32 rfl u2c rfl]; rfl
  obtain ⟨u2cJ, stJ2, u2cJ_pc, u2cJ_m, u2cJ_r⟩ :
      ∃ x : MachineState, Steps im u2c 1 1 x ∧ x.pc = 0x1ce0#64 ∧
        (∀ q, x.getMem q = u2b.getMem q) ∧ (∀ r, x.getReg r = u2c.getReg r) :=
    ⟨_, step_jal hfJ2, jal_pc_eq 0x4110#64 rfl (by decide), fun q => (jal_getMem).trans (u2c_m q), fun _ => jal_x0_getReg⟩
  have hfSW2 : fetch im u2cJ = some (.base (.SW .x5 .x13 40#12)) := by
    rw [CodeAt.fetch_at hcSW2 0 0x02d2a423#32 rfl u2cJ u2cJ_pc]; rfl
  have stSW2 := step_sw hfSW2 (p := a + 40) (v := (bEs (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48)))).toNat)
    (by rw [u2cJ_r, u2c_r_s .x5 (by decide), h5]; exact e40) (by rw [u2cJ_r, u2c_13]; exact BitVec.eq_of_toNat_eq (by simp [W])) (by omega) (by omega)
  let u2d := (u2cJ.setWord32 (W (a + 40)) (BitVec.ofNat 32 (bEs (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48)))).toNat)).setPC (u2cJ.pc + 4#64)
  have u2d_pc : u2d.pc = 0x1ce4#64 := by change u2cJ.pc + 4#64 = _; rw [u2cJ_pc]; rfl
  have hfSW3 : fetch im u2d = some (.base (.SW .x5 .x14 44#12)) := by
    rw [CodeAt.fetch_at hcSW3 0 0x02e2a623#32 rfl u2d u2d_pc]; rfl
  have stSW3 := step_sw hfSW3 (p := a + 44) (v := (bBs (regsBBS s) (s.getMem (W a))).toNat)
    (by rw [show u2d.getReg .x5 = u2cJ.getReg .x5 from rfl, u2cJ_r, u2c_r_s .x5 (by decide), h5]; exact e44)
    (by rw [show u2d.getReg .x14 = u2cJ.getReg .x14 from rfl, u2cJ_r, u2c_14]; exact BitVec.eq_of_toNat_eq (by simp [W])) (by omega) (by omega)
  let u2e := (u2d.setWord32 (W (a + 44)) (BitVec.ofNat 32 (bBs (regsBBS s) (s.getMem (W a))).toNat)).setPC (u2d.pc + 4#64)
  have u2e_pc : u2e.pc = 0x1ce8#64 := by change u2d.pc + 4#64 = _; rw [u2d_pc]; rfl
  have u2e_r : ∀ r, u2e.getReg r = u2c.getReg r := fun r => u2cJ_r r
  have u2e_m : ∀ q, u2e.getMem q =
      if q = W (a + 40) then BinOp.eval .add (BinOp.eval .sll (bBs (regsBBS s) (s.getMem (W a))) 32#64)
        (bEs (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))))
      else u2b.getMem q := fun q => by
    have hsw : ∀ (m : MachineState) (p1 p2 : Word) (v1 v2 : BitVec 32) (pc1 : Word),
        (((m.setWord32 p1 v1).setPC pc1).setWord32 p2 v2).getMem q = ((m.setWord32 p1 v1).setWord32 p2 v2).getMem q :=
      fun _ _ _ _ _ _ => rfl
    change (((u2cJ.setWord32 _ _).setPC _).setWord32 _ _).getMem q = _
    rw [hsw, show a + 44 = (a + 40) + 4 by omega, setWord32_pair_getMem u2cJ (p := a + 40) (by omega) (by omega) _ _ hes32 q, u2cJ_m]
  have u2e_56 : u2e.getMem (W (a + 56)) = s.getMem (W (a + 56)) := by
    rw [u2e_m, if_neg n40_56.symm, u2b_m, if_neg (by intro h; exact nm16_56 h.2.symm), u1_mem, if_neg n32_56.symm, s2b_m, if_neg n8_56.symm]
  have hoblU1 : rbRecUpd1Blk.res.obligs u2e := by
    simp only [rbRecUpd1Blk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2e_r, u2c_r_s .x5 (by decide), h5, e56]
    exact v 56 (by omega) rfl
  have stUpd1 := symRun_sound rbRecUpd1Blk hcU1 u2e u2e_pc hoblU1
  let u2f := rbRecUpd1Blk.res.toState u2e
  have u2f_m : ∀ q, u2f.getMem q = u2e.getMem q := SymState.memEq_of_nil rfl u2e _
  have u2f_r : ∀ r, r ∉ ([.x6, .x7, .x15, .x16] : List Reg) → u2f.getReg r = u2c.getReg r := fun r hr =>
    (SymState.regsPreserved (clob := [.x6, .x7, .x15, .x16]) rfl u2e _ r hr).trans (u2e_r r)
  have u2f_6 : u2f.getReg .x6 = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).e := by
    simp only [u2f, Result.toState_getReg, rbRecUpd1Blk.res, RegFile.get, E.eval, BinOp.eval,
      u2e_r, u2c_r_s .x5 (by decide), u2c_r_s .x6 (by decide), u2c_13, h5, e56, u2e_56, bStep, regsBBS]
  have u2f_7 : u2f.getReg .x7 = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).b := by
    simp only [u2f, Result.toState_getReg, rbRecUpd1Blk.res, RegFile.get, E.eval, BinOp.eval,
      u2e_r, u2c_r_s .x5 (by decide), u2c_r_s .x7 (by decide), u2c_14, h5, e56, u2e_56, bStep, regsBBS]
  have u2f_15 : u2f.getReg .x15 = s.getMem (W (a + 56)) := by
    simp only [u2f, Result.toState_getReg, rbRecUpd1Blk.res, RegFile.get, E.eval, BinOp.eval, u2e_r, u2c_r_s .x5 (by decide), h5, e56, u2e_56]
  have hfJ3 : fetch im u2f = some (.base (.JAL .x0 1340#21)) := by
    rw [CodeAt.fetch_at hcJ3 0 0x53c0006f#32 rfl u2f rfl]; rfl
  obtain ⟨u2fJ, stJ3, u2fJ_pc, u2fJ_m, u2fJ_r⟩ :
      ∃ x : MachineState, Steps im u2f 1 1 x ∧ x.pc = 0x2238#64 ∧
        (∀ q, x.getMem q = u2e.getMem q) ∧ (∀ r, x.getReg r = u2f.getReg r) :=
    ⟨_, step_jal hfJ3, jal_pc_eq 0x1cfc#64 rfl (by decide), fun q => (jal_getMem).trans (u2f_m q), fun _ => jal_x0_getReg⟩
  have stUpd2 := symRun_sound rbRecUpd2Blk hcU2 u2fJ u2fJ_pc trivial
  let u3a := rbRecUpd2Blk.res.toState u2fJ
  have u3a_m : ∀ q, u3a.getMem q = u2e.getMem q := fun q => (SymState.memEq_of_nil rfl u2fJ _ q).trans (u2fJ_m q)
  have u3a_r_u2f : ∀ r, r ∉ ([.x13] : List Reg) → u3a.getReg r = u2f.getReg r := fun r hr =>
    (SymState.regsPreserved (clob := [.x13]) rfl u2fJ _ r hr).trans (u2fJ_r r)
  have u3a_r : ∀ r, r ∉ ([.x6, .x7, .x13, .x15, .x16] : List Reg) → u3a.getReg r = u2c.getReg r := fun r hr =>
    (u3a_r_u2f r (fun h => hr ((by decide : ∀ x ∈ ([.x13] : List Reg), x ∈ [.x6, .x7, .x13, .x15, .x16]) r h))).trans
      (u2f_r r (fun h => hr ((by decide : ∀ x ∈ ([.x6, .x7, .x15, .x16] : List Reg), x ∈ [.x6, .x7, .x13, .x15, .x16]) r h)))
  have u3a_6 : u3a.getReg .x6 = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).e :=
    (u3a_r_u2f .x6 (by decide)).trans u2f_6
  have u3a_7 : u3a.getReg .x7 = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).b :=
    (u3a_r_u2f .x7 (by decide)).trans u2f_7
  have u3a_15 : u3a.getReg .x15 = s.getMem (W (a + 56)) :=
    (u3a_r_u2f .x15 (by decide)).trans u2f_15
  have u3a_13 : u3a.getReg .x13 = BinOp.eval .sll (s.getReg .x30) 1#64 := by
    simp only [u3a, Result.toState_getReg, rbRecUpd2Blk.res, RegFile.get, E.eval, BinOp.eval,
      u2fJ_r, u2f_r .x30 (by decide), u2c_r_s .x30 (by decide)]
  have u3a_pc : u3a.pc = if s.getReg .x12 < BinOp.eval .sll (s.getReg .x30) 1#64 then 0x224c#64 else 0x2240#64 := by
    simp only [u3a, Result.toState_pc, rbRecUpd2Blk.res, E.eval, CmpOp.eval, BinOp.eval,
      u2fJ_r, u2f_r .x12 (by decide), u2f_r .x30 (by decide), u2c_r_s .x12 (by decide), u2c_r_s .x30 (by decide)]
    simp [BitVec.ult, BitVec.lt_def]
  have hbrD : ∃ u3b kD cD, Steps im u3a kD cD u3b ∧ kD ≤ 3 ∧ cD ≤ 3 ∧ u3b.pc = 0x224c#64 ∧
      (∀ q, u3b.getMem q = u2e.getMem q) ∧
      (∀ r, r ∉ ([.x13, .x30, .x31] : List Reg) → u3b.getReg r = u3a.getReg r) ∧
      u3b.getReg .x30 = bPn (regsBBS s) ∧ u3b.getReg .x31 = bHn (regsBBS s) := by
    by_cases hlt : s.getReg .x12 < BinOp.eval .sll (s.getReg .x30) 1#64
    · rw [if_pos hlt] at u3a_pc
      refine ⟨u3a, 0, 0, Steps.refl _, by decide, by decide, u3a_pc, u3a_m, fun _ _ => rfl, ?_, ?_⟩
      · rw [← bPn_branch (regsBBS s)]; simp only [regsBBS, hlt, ↓reduceIte]; exact (u3a_r .x30 (by decide)).trans (u2c_r_s .x30 (by decide))
      · rw [← bHn_branch (regsBBS s)]; simp only [regsBBS, hlt, ↓reduceIte]; exact (u3a_r .x31 (by decide)).trans (u2c_r_s .x31 (by decide))
    · rw [if_neg hlt] at u3a_pc
      have stD1 := symRun_sound rbRecD1Blk hcD1 u3a u3a_pc trivial
      let u3b := rbRecD1Blk.res.toState u3a
      refine ⟨u3b, 3, 3, stD1, by decide, by decide, rfl,
        fun q => (SymState.memEq_of_nil rfl u3a _ q).trans (u3a_m q),
        SymState.regsPreserved (clob := [.x13, .x30, .x31]) rfl u3a _, ?_, ?_⟩
      · rw [← bPn_branch (regsBBS s)]; simp only [regsBBS, hlt, ↓reduceIte]
        simp only [u3b, Result.toState_getReg, rbRecD1Blk.res, RegFile.get, E.eval, BinOp.eval, u3a_13, BitVec.add_zero]
      · rw [← bHn_branch (regsBBS s)]; simp only [regsBBS, hlt, ↓reduceIte]
        have h31 : u3a.getReg .x31 = s.getReg .x31 := (u3a_r .x31 (by decide)).trans (u2c_r_s .x31 (by decide))
        simp only [u3b, Result.toState_getReg, rbRecD1Blk.res, RegFile.get, E.eval, BinOp.eval, h31]
        bv_omega
  obtain ⟨u3b, kD, cD, stD, hkD, hcD, u3b_pc, u3b_m, u3b_r, u3b_30, u3b_31⟩ := hbrD
  have u3b_5 : u3b.getReg .x5 = W a := (u3b_r .x5 (by decide)).trans ((u3a_r .x5 (by decide)).trans ((u2c_r_s .x5 (by decide)).trans h5))
  have u3b_16m : u3b.getMem (W (a + 16)) = s.getMem (W (a + 16)) := by
    rw [u3b_m, u2e_m, if_neg n40_16.symm, u2b_m, if_neg (by intro h; exact nm16_16 h.2.symm), u1_mem, if_neg n32_16.symm, s2b_m, if_neg n8_16.symm]
  have hoblHv : rbRecHvBlk.res.obligs u3b := by
    simp only [rbRecHvBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3b_5, e16]
    exact v 16 (by omega) rfl
  have stHv := symRun_sound rbRecHvBlk hcHv u3b u3b_pc hoblHv
  let u3 := rbRecHvBlk.res.toState u3b
  have u3_m : ∀ q, u3.getMem q = u2e.getMem q := fun q => (SymState.memEq_of_nil rfl u3b _ q).trans (u3b_m q)
  have u3_r : ∀ r, r ∉ ([.x13, .x16] : List Reg) → u3.getReg r = u3b.getReg r :=
    SymState.regsPreserved (clob := [.x13, .x16]) rfl u3b _
  have u3_13 : u3.getReg .x13 = bHv (regsBBS s) := by
    simp only [u3, Result.toState_getReg, rbRecHvBlk.res, RegFile.get, E.eval, BinOp.eval,
      (u3b_r .x12 (by decide)).trans ((u3a_r .x12 (by decide)).trans (u2c_r_s .x12 (by decide))),
      u3b_30, u3b_31, bHv, regsBBS]
  have u3_pc : u3.pc = if s.getMem (W (a + 16)) = 0#64 then 0x2260#64 else 0x2264#64 := by
    simp only [u3, Result.toState_pc, rbRecHvBlk.res, E.eval, CmpOp.eval, BinOp.eval, u3b_5, e16, u3b_16m]
    by_cases h16 : s.getMem (W (a + 16)) = 0#64 <;> simp [h16]
  have hbr2 : ∃ u4 k2 c2, Steps im u3 k2 c2 u4 ∧ k2 ≤ 1 ∧ c2 ≤ 1 ∧ u4.pc = 0x2264#64 ∧
      (∀ r, u4.getReg r = u3.getReg r) ∧
      (∀ q, u4.getMem q = if q = W (a + 16) then BinOp.eval .add (BinOp.eval .mul (bHv (regsBBS s)) (BinOp.eval .sltu (s.getMem (W (a + 16))) 1#64)) (s.getMem (W (a + 16))) else u2e.getMem q) := by
    by_cases h16 : s.getMem (W (a + 16)) = 0#64
    · rw [if_pos h16] at u3_pc
      have hobl2Z : rbRecW2ZBlk.res.obligs u3 := by
        simp only [rbRecW2ZBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3_r .x5 (by decide), u3b_5, e16]
        exact v 16 (by omega) rfl
      have st2Z := symRun_sound rbRecW2ZBlk hcW2Z u3 u3_pc hobl2Z
      let u4 := rbRecW2ZBlk.res.toState u3
      refine ⟨u4, 1, 1, st2Z, by decide, by decide, rfl,
        fun r => SymState.regsPreserved (clob := []) rfl u3 _ r (by simp), fun q => ?_⟩
      rw [show u4 = rbRecW2ZBlk.res.toState u3 from rfl, Result.toState_getMem]
      simp only [rbRecW2ZBlk.res, memEval, Addr.eval, E.eval, u3_r .x5 (by decide), u3b_5, u3_13, e16, u3_m]
      by_cases hq : q = W (a + 16)
      · rw [if_pos hq, if_pos hq, ← bHv_branch, if_pos h16]
      · rw [if_neg hq, if_neg hq]
    · rw [if_neg h16] at u3_pc
      refine ⟨u3, 0, 0, Steps.refl _, by decide, by decide, u3_pc, fun _ => rfl, fun q => ?_⟩
      by_cases hq : q = W (a + 16)
      · subst hq; rw [if_pos rfl, ← bHv_branch, if_neg h16, u3_m, ← u3b_m, u3b_16m]
      · rw [if_neg hq, u3_m]
  obtain ⟨u4, k2, c2, st23, hk2, hc2, u4_pc, u4_r, u4_m⟩ := hbr2
  have hfJ4 : fetch im u4 = some (.base (.JAL .x0 10520#21)) := by
    rw [CodeAt.fetch_at hcJ4 0 0x1190206f#32 rfl u4 u4_pc]; rfl
  obtain ⟨u4J, stJ4, u4J_pc, u4J_m, u4J_r⟩ :
      ∃ x : MachineState, Steps im u4 1 1 x ∧ x.pc = 0x4b7c#64 ∧
        (∀ q, x.getMem q = u4.getMem q) ∧ (∀ r, x.getReg r = u3.getReg r) :=
    ⟨_, step_jal hfJ4, jal_pc_eq 0x2264#64 u4_pc (by decide), fun _ => jal_getMem, fun r => jal_x0_getReg.trans (u4_r r)⟩
  have st3 := symRun_sound rbRec3Blk hc3 u4J u4J_pc trivial
  let t := rbRec3Blk.res.toState u4J
  have t_m : ∀ q, t.getMem q = u4.getMem q := fun q => (SymState.memEq_of_nil rfl u4J _ q).trans (u4J_m q)
  have u3_5  : u3.getReg .x5  = W a := (u3_r .x5  (by decide)).trans u3b_5
  have u3_9  : u3.getReg .x9  = s.getReg .x9  := (u3_r .x9  (by decide)).trans ((u3b_r .x9  (by decide)).trans ((u3a_r .x9  (by decide)).trans (u2c_r_s .x9  (by decide))))
  have u3_10 : u3.getReg .x10 = s.getReg .x10 := (u3_r .x10 (by decide)).trans ((u3b_r .x10 (by decide)).trans ((u3a_r .x10 (by decide)).trans (u2c_r_s .x10 (by decide))))
  have u3_6  : u3.getReg .x6  = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).e := (u3_r .x6  (by decide)).trans ((u3b_r .x6  (by decide)).trans u3a_6)
  have u3_7  : u3.getReg .x7  = (bStep (regsBBS s) (s.getMem (W a)) (s.getMem (W (a + 48))) (s.getMem (W (a + 56)))).b := (u3_r .x7  (by decide)).trans ((u3b_r .x7  (by decide)).trans u3a_7)
  have u3_12 : u3.getReg .x12 = s.getReg .x12 := (u3_r .x12 (by decide)).trans ((u3b_r .x12 (by decide)).trans ((u3a_r .x12 (by decide)).trans (u2c_r_s .x12 (by decide))))
  have u3_15 : u3.getReg .x15 = s.getMem (W (a + 56)) := (u3_r .x15 (by decide)).trans ((u3b_r .x15 (by decide)).trans u3a_15)
  have u3_28 : u3.getReg .x28 = s.getReg .x28 := (u3_r .x28 (by decide)).trans ((u3b_r .x28 (by decide)).trans ((u3a_r .x28 (by decide)).trans (u2c_r_s .x28 (by decide))))
  have u3_29 : u3.getReg .x29 = s.getReg .x29 := (u3_r .x29 (by decide)).trans ((u3b_r .x29 (by decide)).trans ((u3a_r .x29 (by decide)).trans (u2c_r_s .x29 (by decide))))
  have u3_30 : u3.getReg .x30 = bPn (regsBBS s) := (u3_r .x30 (by decide)).trans u3b_30
  have u3_31 : u3.getReg .x31 = bHn (regsBBS s) := (u3_r .x31 (by decide)).trans u3b_31
  have hchain := ((((((((((stL0.trans stJ0a).trans stL1).trans stSW0).trans stJ0b).trans stSW1).trans st12).trans stLC).trans stLo).trans stMul).trans stJ2).trans stSW2 |>.trans stSW3 |>.trans stUpd1 |>.trans stJ3 |>.trans stUpd2 |>.trans stD |>.trans stHv |>.trans st23 |>.trans stJ4 |>.trans st3
  refine ⟨t, _, _, hchain, by dsimp only [rbRecLoChkBlk.res, rbRecMulBlk.res, rbRecUpd1Blk.res, rbRecUpd2Blk.res, rbRecHvBlk.res, rbRec3Blk.res]; omega, by dsimp only [rbRecLoChkBlk.res, rbRecMulBlk.res, rbRecUpd1Blk.res, rbRecUpd2Blk.res, rbRecHvBlk.res, rbRec3Blk.res]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, Result.toState_pc, rbRec3Blk.res, E.eval, CmpOp.eval, BinOp.eval, u4J_r, u3_28, bStep, regsBBS]
    by_cases h : s.getReg Reg.x28 + 18446744073709551615#64 = 0#64 <;> simp [h]
  · simp only [t, Result.toState_getReg, rbRec3Blk.res, RegFile.get, E.eval, BinOp.eval, u4J_r, u3_5]; exact bv_ofNat_add a 64
  · simp only [t, Result.toState_getReg, rbRec3Blk.res, RegFile.get, E.eval, u4J_r, u3_9]
  · simp only [t, Result.toState_getReg, rbRec3Blk.res, RegFile.get, E.eval, u4J_r, u3_10]
  · simp only [regsBBS, t, Result.toState_getReg, rbRec3Blk.res, RegFile.get, E.eval, BinOp.eval, u4J_r,
      u3_6, u3_7, u3_12, u3_15, u3_28, u3_29, u3_30, u3_31, bStep, regsBBS]
  · intro c hc'
    match c, hc' with
    | 0, _ => rw [show bCellOff 0 = 8 from rfl, t_m, u4_m, if_neg n8_16, u2e_m, if_neg n8_40, u2b_m, if_neg (by intro h; exact nm16_8 h.2.symm), u1_mem, if_neg n8_32, s2b_m, if_pos rfl]; rfl
    | 1, _ => rw [show bCellOff 1 = 32 from rfl, t_m, u4_m, if_neg n32_16, u2e_m, if_neg n32_40, u2b_m, if_neg (by intro h; exact nm16_32 h.2.symm), u1_mem, if_pos rfl]; rfl
    | 2, _ => rw [show bCellOff 2 = 40 from rfl, t_m, u4_m, if_neg n40_16, u2e_m, if_pos rfl]; rfl
    | 3, _ => rw [show bCellOff 3 = 16 from rfl, t_m, u4_m, if_pos rfl]; rfl
  · intro h1
    rw [t_m, u4_m, if_neg nm16_16, u2e_m, if_neg nm16_40, u2b_m, if_pos ⟨h1, rfl⟩]
  · intro q h8 h32 h40 h16 hm16
    rw [t_m, u4_m, if_neg h16, u2e_m, if_neg h40, u2b_m, if_neg (by intro h; exact hm16 h.1 h.2), u1_mem, if_neg h32, s2b_m, if_neg h8]

private theorem rbEnd_run {im : Image} (hc : CodeAt im 0x4b8c#64 rbEndCode) (s : MachineState)
    (hpc : s.pc = 0x4b8c#64) {h : Nat} (hh : h + 80 ≤ 2 ^ 24) (h8 : h % 8 = 0) (h9 : s.getReg .x9 = W h) :
    ∃ t, Steps im s 5 5 t ∧
      t.pc = (if s.getReg .x29 = 0#64 then 0x4210#64 else 0x4ba0#64) ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧
      ∀ q, t.getMem q = if q = W (h + 8) then
        BinOp.eval .sub (BinOp.eval .add (s.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (s.getReg .x29) 4#64)
        else s.getMem q := by
  have hm := mem24
  have e8 : W h + 8#64 = W (h + 8) := bv_ofNat_add h 8
  have hobl : rbEndBlk.res.obligs s := by
    simp only [rbEndBlk.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, e8]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have st := symRun_sound rbEndBlk hc s hpc hobl
  refine ⟨_, st, ?_,
    SymState.regsPreserved (clob := [.x16, .x17]) rfl s _ .x5 (by decide),
    SymState.regsPreserved (clob := [.x16, .x17]) rfl s _ .x10 (by decide), ?_⟩
  · simp only [Result.toState_pc, rbEndBlk.res, E.eval, CmpOp.eval, BinOp.eval]
    by_cases he : s.getReg .x29 = 0#64 <;> simp [he]
  · intro q; rw [Result.toState_getMem]; simp only [rbEndBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, e8]

set_option maxHeartbeats 2500000 in
private theorem rb_loop {im : Image} (hc : CodeAt im 0x4210#64 rbCode) (hh : RbHolesAt im) :
    ∀ n i (s : MachineState), i + n = 47 → 0 < n → s.pc = 0x4ba4#64 →
      s.getReg .x5 = W (bRecA i) → regsBBS s = bSt i → s.getReg .x9 = W (bHdrA (bLay i)) →
      (∀ j, i ≤ j → j < 47 → s.getMem (W (bRecA j)) = bW0 j ∧ s.getMem (W (bRecA j + 48)) = bDs j ∧
        s.getMem (W (bRecA j + 56)) = bN j ∧ s.getMem (W (bRecA j + 16)) = bW2 j) →
      (∀ l < 4, i < bStart l → s.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
        s.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ s.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
        s.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
      ∃ t k c, Steps im s k c t ∧ k ≤ 65 * n ∧ c ≤ 160 * n ∧ t.pc = 0x4ba0#64 ∧
        t.getReg .x10 = s.getReg .x10 ∧
        (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
          (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, i ≤ bStart l → q ≠ W (bHdrA l + 16)) →
          t.getMem q = s.getMem q) ∧
        (∀ j c, i ≤ j → j < 47 → c < 4 →
          t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
        (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
        (∀ l < 4, i ≤ bStart l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i s hin _ hpc h5 hg h9 hrows hhdr
    have hi : i < 47 := by omega
    obtain ⟨ra1, ra2, ra8⟩ := brec_range i hi
    obtain ⟨li4, lstart, lhdr⟩ := blay_lt i hi
    obtain ⟨he32, hes32, hlo1, hc01, hlo_iff, hlo_p_iff, _⟩ := bSt_props i hi
    have hs_e : (s.getReg .x6).toNat < 2 ^ 32 := by have := congrArg BBS.e hg; change s.getReg .x6 = (bSt i).e at this; rw [this]; exact he32
    have hs_lo : 1 ≤ (s.getReg .x12).toNat := by have := congrArg BBS.lo hg; change s.getReg .x12 = (bSt i).lo at this; rw [this]; exact hlo1
    have hs_c : s.getReg .x29 = 0#64 ∨ s.getReg .x29 = 1#64 := by have := congrArg BBS.c hg; change s.getReg .x29 = (bSt i).c at this; rw [this]; exact hc01
    obtain ⟨r0, r48, r56, r16⟩ := hrows i (le_refl _) hi
    have hs_lo_p : s.getReg .x12 = s.getReg .x30 ↔ s.getReg .x12 = 1#64 := by
      have h1 := congrArg BBS.lo hg; have h2 := congrArg BBS.p hg
      change s.getReg .x12 = (bSt i).lo at h1; change s.getReg .x30 = (bSt i).p at h2
      rw [h1, h2]; exact hlo_p_iff
    obtain ⟨u, ku, cu, su, hku, hcu, upc, u5, u9, u10, ug, ucell, uh16, uframe⟩ :=
      rbRec_run hh s hpc (a := bRecA i) (by omega) (by omega) ra8 h5 hs_e (by rw [r0, r48, hg]; exact hes32) hs_lo hs_lo_p hs_c
    rw [r0, r48, r56, hg] at upc ug
    rw [r0, r48, r16, hg] at ucell
    rw [r0] at uh16
    simp only [bcnt_ok i hi] at upc
    have u9' : u.getReg .x9 = W (bHdrA (bLay i)) := u9.trans h9
    have hs_lo_eq : s.getReg .x12 = 1#64 ↔ i = bStart (bLay i) := by
      have := congrArg BBS.lo hg; change s.getReg .x12 = (bSt i).lo at this; rw [this]; exact hlo_iff
    have notc : ∀ q : Word, (∀ c < 4, q ≠ W (bRecA i + bCellOff c)) →
        (i = bStart (bLay i) → q ≠ W (bHdrA (bLay i) + 16)) → u.getMem q = s.getMem q := fun q hq hq16 =>
      uframe q (hq 0 (by decide)) (hq 1 (by decide)) (hq 2 (by decide)) (hq 3 (by decide)) (fun h1 => by
        have hi0 := hs_lo_eq.mp h1
        rw [hi0, bStart_hdr16 (bLay i) li4]; exact hq16 hi0)
    have far (x : Nat) (hx : x + 8 ≤ bRecA i - 16 ∨ bRecA i + 64 ≤ x) (hx2 : x + 8 < 2 ^ 64) :
        u.getMem (W x) = s.getMem (W x) := by
      apply notc
      · intro c hc'
        apply W_ne (by omega) (by unfold bCellOff; interval_cases c <;> simp <;> omega)
        unfold bCellOff; interval_cases c <;> simp <;> omega
      · intro hi0
        apply W_ne (by omega) (by have := bhdr_range (bLay i) li4; omega)
        have := bStart_hdr16 (bLay i) li4; rw [← hi0] at this; omega
    cases n with
    | zero =>
      obtain rfl : i = 46 := by omega
      rw [if_pos (by decide)] at upc
      have hcE : CodeAt im 0x4b8c#64 rbEndCode := code_slice hh.holeB1 4 5 (by decide) (by decide) (by decide)
      have hl3 := bhdr_range 3 (by decide)
      obtain ⟨t, st, tpc, _, t10, tm⟩ := rbEnd_run hcE u upc (by omega) hl3.2.2 u9'
      have hu29 : u.getReg .x29 = (bStep (bSt 46) (bW0 46) (bDs 46) (bN 46)).c := congrArg BBS.c ug
      rw [hu29] at tpc
      have htpc : t.pc = 0x4ba0#64 := by rw [tpc]; decide
      have tclr : BinOp.eval .sub (BinOp.eval .add (u.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (u.getReg .x29) 4#64) = bClr 46 := by
        have h7 : u.getReg .x7 = (bStep (bSt 46) (bW0 46) (bDs 46) (bN 46)).b := congrArg BBS.b ug
        rw [h7, hu29]; rfl
      refine ⟨t, ku + 5, cu + 5, su.trans st, by omega, by omega, htpc, t10.trans u10, ?_, ?_, ?_, ?_⟩
      · intro q hq1 hq2 _
        rw [tm, if_neg (hq2 3 (by decide) (by decide))]
        exact notc q (hq1 46 (le_refl _) (by decide)) (fun h => by simp [bLay, bStart, bStarts] at h)
      · intro j c hj1 hj2 hc'
        obtain rfl : j = 46 := by omega
        rw [tm, if_neg (bcell_hdr_ne (by decide) (by decide) hc' (.inl rfl))]
        exact ucell c hc'
      · intro j hj1 hj2 _
        obtain rfl : j = 46 := by omega
        rw [tm, if_pos (by decide), tclr]
      · intro l hl hle; exfalso; interval_cases l <;> simp [bStart, bStarts] at hle
    | succ n =>
      have hi1 : i + 1 < 47 := by omega
      have finish : ∀ (v : MachineState) (kv cv : Nat), Steps im s kv cv v → kv ≤ 65 → cv ≤ 160 →
          v.pc = 0x4ba4#64 → v.getReg .x5 = W (bRecA (i + 1)) → regsBBS v = bSt (i + 1) →
          v.getReg .x9 = W (bHdrA (bLay (i + 1))) → v.getReg .x10 = s.getReg .x10 →
          bLay i ≤ bLay (i + 1) → (bLast i = false → bLay (i + 1) = bLay i) →
          (∀ q : Word, q ≠ W (bHdrA (bLay i) + 8) → v.getMem q = u.getMem q) →
          (bLast i = true → v.getMem (W (bHdrA (bLay i) + 8)) = bClr i) →
          (∀ j, i + 1 ≤ j → j < 47 → v.getMem (W (bRecA j)) = bW0 j ∧ v.getMem (W (bRecA j + 48)) = bDs j ∧
            v.getMem (W (bRecA j + 56)) = bN j ∧ v.getMem (W (bRecA j + 16)) = bW2 j) →
          (∀ l < 4, i + 1 < bStart l → v.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
            v.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ v.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
            v.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0) →
          ∃ t k c, Steps im s k c t ∧ k ≤ 65 * (n + 2) ∧ c ≤ 160 * (n + 2) ∧ t.pc = 0x4ba0#64 ∧
            t.getReg .x10 = s.getReg .x10 ∧
            (∀ q : Word, (∀ j, i ≤ j → j < 47 → ∀ c < 4, q ≠ W (bRecA j + bCellOff c)) →
              (∀ l < 4, bLay i ≤ l → q ≠ W (bHdrA l + 8)) → (∀ l < 4, i ≤ bStart l → q ≠ W (bHdrA l + 16)) →
              t.getMem q = s.getMem q) ∧
            (∀ j c, i ≤ j → j < 47 → c < 4 →
              t.getMem (W (bRecA j + bCellOff c)) = (bOuts (bSt j) (bW0 j) (bDs j) (bW2 j)).getD c 0) ∧
            (∀ j, i ≤ j → j < 47 → bLast j = true → t.getMem (W (bHdrA (bLay j) + 8)) = bClr j) ∧
            (∀ l < 4, i ≤ bStart l → t.getMem (W (bHdrA l + 16)) = bCap (bW0 (bStart l))) := by
        intro v kv cv sv hkv hcv vpc v5 vg v9 v10 hlay_le hlay_eq vfr vclr vrows vhdr
        obtain ⟨t, kt, ct, st, hkt, hct, tpc, t10, tfr, tcell, th8, th16⟩ :=
          ih (i + 1) v (by omega) (by omega) vpc v5 vg v9 vrows vhdr
        refine ⟨t, kv + kt, cv + ct, sv.trans st, by omega, by omega, tpc, t10.trans v10, ?_, ?_, ?_, ?_⟩
        · intro q hq1 hq2 hq3
          rw [tfr q (fun j hj1 hj2 c hc' => hq1 j (by omega) hj2 c hc')
            (fun l hl hle => hq2 l hl (by omega)) (fun l hl hle => hq3 l hl (by omega)),
            vfr q (hq2 (bLay i) li4 (le_refl _))]
          exact notc q (hq1 i (le_refl _) hi) (fun hi0 => hq3 (bLay i) li4 (by omega))
        · intro j c hj1 hj2 hc'
          by_cases hji : j = i
          · subst hji
            have hne16 : ∀ l < 4, j + 1 ≤ bStart l → W (bRecA j + bCellOff c) ≠ W (bHdrA l + 16) := fun l hl hle =>
              bcell_hdr_ne hi hl hc' (.inr rfl)
            rw [tfr _ (fun j' hj1' hj2' c' hc'' => bcell_ne hi hj2' hc' hc'' (by omega))
              (fun l hl _ => bcell_hdr_ne hi hl hc' (.inl rfl)) hne16,
              vfr _ (bcell_hdr_ne hi li4 hc' (.inl rfl))]
            exact ucell c hc'
          · exact tcell j c (by omega) hj2 hc'
        · intro j hj1 hj2 hlast'
          by_cases hji : j = i
          · subst hji
            have hne16 : ∀ l < 4, j + 1 ≤ bStart l → W (bHdrA (bLay j) + 8) ≠ W (bHdrA l + 16) := fun l hl _ =>
              bhdr_ne li4 hl (.inl rfl) (.inr rfl) (.inr (by decide))
            have hlt : bLay j < bLay (j + 1) := by rw [blay_hdr j (by omega) hlast']; exact blay_lt_next j (by omega) hlast'
            rw [tfr _ (fun j' hj1' hj2' c' hc'' => (bcell_hdr_ne hj2' li4 hc'' (.inl rfl)).symm)
              (fun l hl hle => bhdr_ne li4 hl (.inl rfl) (.inl rfl) (.inl (by omega))) hne16]
            exact vclr hlast'
          · exact th8 j (by omega) hj2 hlast'
        · intro l hl hle
          by_cases heq : i = bStart l
          · have hli : bLay i = l := by
              have hmono : ∀ a < 4, bLay (bStart a) = a := by decide +kernel
              rw [heq, hmono l hl]
            have hne8 : ∀ l' < 4, bLay (i + 1) ≤ l' → W (bHdrA l + 16) ≠ W (bHdrA l' + 8) := fun l' hl' _ =>
              bhdr_ne hl hl' (.inr rfl) (.inl rfl) (.inr (by decide))
            have hne16 : ∀ l' < 4, i + 1 ≤ bStart l' → W (bHdrA l + 16) ≠ W (bHdrA l' + 16) := fun l' hl' hle' => by
              have hne : l ≠ l' := fun e => by subst e; omega
              exact bhdr_ne hl hl' (.inr rfl) (.inr rfl) (.inl hne)
            rw [tfr _ (fun j' hj1' hj2' c' hc'' => (bcell_hdr_ne hj2' hl hc'' (.inr rfl)).symm) hne8 hne16,
              vfr _ (bhdr_ne hl li4 (.inr rfl) (.inl rfl) (.inr (by decide)))]
            have h1 : s.getReg .x12 = 1#64 := hs_lo_eq.mpr (by rw [hli]; exact heq)
            have haddr := bStart_hdr16 l hl; rw [← heq] at haddr
            rw [← haddr, uh16 h1, heq]
          · exact th16 l hl (by omega)
      by_cases hlast : bLast i = true
      · rw [if_pos hlast] at upc
        obtain ⟨hn1, hn2, hn3, hn4⟩ := brec_hdr i (by omega) hlast
        have hln := blay_hdr i (by omega) hlast
        have hltl := blay_lt_next i (by omega) hlast
        have hcE : CodeAt im 0x4b8c#64 rbEndCode := code_slice hh.holeB1 4 5 (by decide) (by decide) (by decide)
        have hcL : CodeAt im 0x4210#64 rbLayerCode := code_slice hc 0 9 (by decide) (by decide) (by decide)
        have hli := bhdr_range (bLay i) li4
        obtain ⟨w, sw, wpc, w5, w10, wm⟩ := rbEnd_run hcE u upc (by omega) hli.2.2 u9'
        have hu29 : u.getReg .x29 = 0#64 := by
          have h29 : u.getReg .x29 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).c := congrArg BBS.c ug
          rw [h29]; exact (bLast_c i hi hlast).mpr (by omega)
        rw [if_pos hu29] at wpc
        have hrn := bhdr_range (bNextL i) hn3
        have w5' : w.getReg .x5 = W (bHdrA (bNextL i)) := by rw [w5, u5, hn1]
        obtain ⟨v0, sv0, v0pc, v05, v09, v010, v0g, v0m⟩ := rbLayer_run hcL w wpc (by omega) hrn.2.2 w5'
        have hcJ0 : CodeAt im 0x4234#64 [0x1710006f#32] := code_slice hc 9 1 (by decide) (by decide) (by decide)
        have hfJ0 : fetch im v0 = some (.base (.JAL .x0 2416#21)) := by
          rw [CodeAt.fetch_at hcJ0 0 0x1710006f#32 rfl v0 v0pc]; rfl
        let v := (v0.setReg .x0 (v0.pc + 4#64)).setPC (v0.pc + signExtend21 2416#21)
        have sv : Steps im w 10 10 v := sv0.trans (step_jal hfJ0)
        have vpc : v.pc = 0x4ba4#64 := jal_pc_eq 0x4234#64 v0pc (by decide)
        have v5 : v.getReg .x5 = W (bHdrA (bNextL i) + 32) := (jal_x0_getReg).trans v05
        have v9 : v.getReg .x9 = W (bHdrA (bNextL i)) := (jal_x0_getReg).trans v09
        have v10 : v.getReg .x10 = w.getReg .x10 := (jal_x0_getReg).trans v010
        have vg : regsBBS v = regsBBS v0 := by simp only [regsBBS, v, jal_x0_getReg]
        rw [v0g] at vg
        have vm : ∀ q, v.getMem q = w.getMem q := fun q => (jal_getMem).trans (v0m q)
        have wclr : BinOp.eval .sub (BinOp.eval .add (u.getReg .x7) 18446744073709551608#64) (BinOp.eval .sll (u.getReg .x29) 4#64) = bClr i := by
          have h7 : u.getReg .x7 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).b := congrArg BBS.b ug
          have h29 : u.getReg .x29 = (bStep (bSt i) (bW0 i) (bDs i) (bN i)).c := congrArg BBS.c ug
          rw [h7, h29]; rfl
        have ha_nxt := bhdr_after i hi (bNextL i) hn3 (by omega)
        have hdr_w (o : Nat) (ho : o + 8 ≤ 80) : w.getMem (W (bHdrA (bNextL i) + o)) = s.getMem (W (bHdrA (bNextL i) + o)) := by
          rw [wm, if_neg (bhdr_ne' hn3 li4 (by omega) (by omega) (by decide)), far _ (.inr (by omega)) (by omega)]
        obtain ⟨hb0, hb24, hb72, hb8⟩ := hhdr (bNextL i) hn3 (by omega)
        refine finish v (ku + 5 + 10) (cu + 5 + 10) ((su.trans sw).trans sv) (by omega) (by omega) vpc
          (by rw [v5, hn2]) ?_ (by rw [v9, hln]) (v10.trans (w10.trans u10)) (by omega) (fun h => by rw [hlast] at h; cases h) ?_ ?_ ?_ ?_
        · have hdr_w0 : w.getMem (W (bHdrA (bNextL i))) = s.getMem (W (bHdrA (bNextL i))) := hdr_w 0 (by decide)
          rw [vg, hdr_w0, hdr_w 24 (by decide), hdr_w 72 (by decide), hdr_w 8 (by decide), hb0, hb24, hb72, hb8]
          simp [bSt, hlast, bReset]
        · intro q hq8; rw [vm, wm, if_neg hq8]
        · intro _; rw [vm, wm, if_pos rfl, wclr]
        · intro j hj1 hj2
          have hm' := bmono i hi j hj2 (by omega); have rj := brec_range j hj2
          have rne (o : Nat) (ho : o < 64) : v.getMem (W (bRecA j + o)) = s.getMem (W (bRecA j + o)) := by
            rw [vm, wm, if_neg (brec_hdr_ne' hj2 li4 ho (by decide)), far _ (.inr (by omega)) (by omega)]
          rw [show W (bRecA j) = W (bRecA j + 0) by rfl, rne 0 (by decide), rne 48 (by decide), rne 56 (by decide), rne 16 (by decide)]
          exact hrows j (by omega) hj2
        · intro l hl hlt
          have ha := bhdr_after i hi l hl (by omega); have rl := bhdr_range l hl
          have hne_l : l ≠ bLay i := fun e => by subst e; have := (blay_lt i hi).2.1; omega
          have hne (o : Nat) (ho : o < 80) : v.getMem (W (bHdrA l + o)) = s.getMem (W (bHdrA l + o)) := by
            rw [vm, wm, if_neg (bhdr_ne' hl li4 hne_l ho (by decide)), far _ (.inr (by omega)) (by omega)]
          rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, hne 0 (by decide), hne 24 (by decide), hne 72 (by decide), hne 8 (by decide)]
          exact hhdr l hl (by omega)
      · have hlf : bLast i = false := Bool.eq_false_iff.mpr hlast
        rw [if_neg hlast] at upc
        have hm1 := brec_next i hi hlf
        have hm2 := blay_next i (by omega) hlf
        refine finish u ku cu su (by omega) (by omega) upc (by rw [u5, hm1])
          (by rw [ug]; simp [bSt, hlf]) (by rw [u9', hm2]) u10 (by omega) (fun _ => hm2)
          (fun _ _ => rfl) (fun h => by rw [hlf] at h; cases h) ?_ ?_
        · intro j hj1 hj2
          have hm' := bmono i hi j hj2 (by omega); have rj := brec_range j hj2
          rw [show W (bRecA j) = W (bRecA j + 0) by rfl,
            far (bRecA j + 0) (.inr (by omega)) (by omega), far (bRecA j + 48) (.inr (by omega)) (by omega),
            far (bRecA j + 56) (.inr (by omega)) (by omega), far (bRecA j + 16) (.inr (by omega)) (by omega)]
          exact hrows j (by omega) hj2
        · intro l hl hlt
          have ha := bhdr_after i hi l hl (by omega); have rl := bhdr_range l hl
          rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl,
            far (bHdrA l + 0) (.inr (by omega)) (by omega), far (bHdrA l + 24) (.inr (by omega)) (by omega),
            far (bHdrA l + 72) (.inr (by omega)) (by omega), far (bHdrA l + 8) (.inr (by omega)) (by omega)]
          exact hhdr l hl (by omega)

set_option maxHeartbeats 4000000 in
theorem rb_run {im : Image} (hc : CodeAt im 0x4210#64 rbCode) (hh : RbHolesAt im) (s : MachineState) (hpc : s.pc = 0x4210#64)
    (h5 : s.getReg .x5 = W 0xff2970)
    {M : Nat} (hb : BytesAt s 0xff2970 54928 M) (hlo : M % 2 ^ (8 * 3136) = booksSparseNat) :
    ∃ t k c, Steps im s k c t ∧ k ≤ 3070 ∧ c ≤ 7540 ∧ t.pc = 0x4ba0#64 ∧
      t.getReg .x10 = s.getReg .x10 ∧
      BytesAt t 0xff2970 54928 ((M >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat) ∧
      MemEqOutside [(0xff2970, 0xff35b0)] s t := by
  have memw (o : Nat) (ho : o % 8 = 0) (h8 : o + 8 ≤ 3136) :
      s.getMem (W (0xff2970 + o)) = W ((booksSparseNat >>> (8 * o)) % 2 ^ 64) := by
    rw [bword_of_bytes hb (by decide) o ho (by omega) (by decide), bshift_mod M 3136 o h8, hlo]
  have hcL : CodeAt im 0x4210#64 rbLayerCode := code_slice hc 0 9 (by decide) (by decide) (by decide)
  have u0m : ∀ q, s.getMem q = s.getMem q := fun _ => rfl
  have u0_10 : s.getReg .x10 = s.getReg .x10 := rfl
  have hr0 := bhdr_range 0 (by decide)
  obtain ⟨u1a, s1a, u1apc, u1a5, u1a9, u1a_10, u1ag, u1am⟩ := rbLayer_run hcL s hpc (h := bHdrA 0) (by omega) hr0.2.2 h5
  have hcJ0 : CodeAt im 0x4234#64 [0x1710006f#32] := code_slice hc 9 1 (by decide) (by decide) (by decide)
  have hfJ0 : fetch im u1a = some (.base (.JAL .x0 2416#21)) := by
    rw [CodeAt.fetch_at hcJ0 0 0x1710006f#32 rfl u1a u1apc]; rfl
  let u1 := (u1a.setReg .x0 (u1a.pc + 4#64)).setPC (u1a.pc + signExtend21 2416#21)
  have s1 : Steps im s 10 10 u1 := s1a.trans (step_jal hfJ0)
  have u1pc : u1.pc = 0x4ba4#64 := jal_pc_eq 0x4234#64 u1apc (by decide)
  have u15 : u1.getReg .x5 = W (bHdrA 0 + 32) := (jal_x0_getReg).trans u1a5
  have u19 : u1.getReg .x9 = W (bHdrA 0) := (jal_x0_getReg).trans u1a9
  have u1_10 : u1.getReg .x10 = s.getReg .x10 := (jal_x0_getReg).trans u1a_10
  have u1g : regsBBS u1 = regsBBS u1a := by simp only [regsBBS, u1, jal_x0_getReg]
  rw [u1ag] at u1g
  have u1m : ∀ q, u1.getMem q = s.getMem q := fun q => (jal_getMem).trans (u1am q)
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
  have u1g' : regsBBS u1 = bSt 0 := by
    obtain ⟨hb0, hb24, hb72, hb8⟩ := bsp_hdr 0 (by decide)
    rw [u1g, u0m, u0m, u0m, u0m, show W (bHdrA 0) = W (bHdrA 0 + 0) by rfl,
      sphdr 0 (by decide) 0 (by decide) (by decide), sphdr 0 (by decide) 24 (by decide) (by decide),
      sphdr 0 (by decide) 72 (by decide) (by decide), sphdr 0 (by decide) 8 (by decide) (by decide)]
    rw [Nat.add_zero, hb0, hb24, hb72, hb8]; rfl
  have u1_rows : ∀ j, 0 ≤ j → j < 47 → u1.getMem (W (bRecA j)) = bW0 j ∧
      u1.getMem (W (bRecA j + 48)) = bDs j ∧ u1.getMem (W (bRecA j + 56)) = bN j ∧
      u1.getMem (W (bRecA j + 16)) = bW2 j := by
    intro j _ hj
    have r (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 64) :
        u1.getMem (W (bRecA j + o)) = W ((booksSparseNat >>> (8 * (bRecOff.getD j 0 + o))) % 2 ^ 64) := by
      rw [u1m, u0m]; exact sprec j hj o h8 ho
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show W (bRecA j) = W (bRecA j + 0) by rfl, r 0 (by decide) (by decide)]; exact (bsp_rec j hj).1
    · rw [r 48 (by decide) (by decide)]; exact (bsp_rec j hj).2.1
    · rw [r 56 (by decide) (by decide)]; exact (bsp_rec j hj).2.2.1
    · rw [r 16 (by decide) (by decide)]; exact (bsp_rec j hj).2.2.2
  have u1_hdr : ∀ l < 4, 0 < bStart l → u1.getMem (W (bHdrA l)) = bBaseL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 24)) = bCntL.getD l 0 ∧ u1.getMem (W (bHdrA l + 72)) = bCL.getD l 0 ∧
      u1.getMem (W (bHdrA l + 8)) = bHd0L.getD l 0 := by
    intro l hl hgt
    have r (o : Nat) (h8 : o % 8 = 0) (ho : o + 8 ≤ 80) :
        u1.getMem (W (bHdrA l + o)) = W ((booksSparseNat >>> (8 * (bHdrOff l + o))) % 2 ^ 64) := by
      rw [u1m, u0m]; exact sphdr l hl o h8 ho
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show W (bHdrA l) = W (bHdrA l + 0) by rfl, r 0 (by decide) (by decide)]; exact (bsp_hdr l hl).1
    · rw [r 24 (by decide) (by decide)]; exact (bsp_hdr l hl).2.1
    · rw [r 72 (by decide) (by decide)]; exact (bsp_hdr l hl).2.2.1
    · rw [r 8 (by decide) (by decide)]; exact (bsp_hdr l hl).2.2.2
  obtain ⟨t, k, c, s2, hk, hc', tpc, t10, tfr, tcl, th8, th16⟩ :=
    rb_loop hc hh 47 0 u1 (by decide) (by decide) u1pc u15 u1g' u19 u1_rows u1_hdr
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
    have hcases : (∃ j < 47, bLast j = true ∧ 8 * w = bHdrOff (bLay j) + 8) ∨
        (∃ l < 4, 8 * w = bHdrOff l + 16) ∨
        (∃ j < 47, ∃ c < 4, 8 * w = bRecOff.getD j 0 + bCellOff c) ∨
        (bWordKind w = 0 ∧ (∀ j < 47, ∀ c < 4, 8 * w ≠ bRecOff.getD j 0 + bCellOff c) ∧
          (∀ l < 4, 8 * w ≠ bHdrOff l + 8) ∧ (∀ l < 4, 8 * w ≠ bHdrOff l + 16)) := by
      revert w hw; decide +kernel
    rcases hcases with ⟨j, hj, hlast, heq⟩ | ⟨l, hl, heq⟩ | ⟨j, hj, c, hc', heq⟩ | ⟨hk0, hnr, hn8, hn16⟩
    · rw [show 0xff2970 + 8 * w = bHdrA (bLay j) + 8 by unfold bHdrA; omega, th8 j (Nat.zero_le _) hj hlast,
        bfull_hdr8 j hj hlast, heq]
    · rw [show 0xff2970 + 8 * w = bHdrA l + 16 by unfold bHdrA; omega,
        th16 l hl (Nat.zero_le _), bfull_hdr16 l hl, heq]
    · rw [show 0xff2970 + 8 * w = bRecA j + bCellOff c by unfold bRecA; omega,
        tcl j c (Nat.zero_le _) hj hc', bfull_cells j hj c hc', heq]
    · rw [tfr _ (fun j _ hj c hc' => W_ne (by omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega) (by unfold bRecA; have := hnr j hj c hc'; omega))
        (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by unfold bHdrA; have := hn8 l hl; omega))
        (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by unfold bHdrA; have := hn16 l hl; omega)),
        u1m, u0m, memw (8 * w) (by omega) (by omega), bkeep_bytes w hw hk0]
  refine ⟨t, 10 + k, 10 + c, s1.trans s2, by omega, by omega, tpc, t10.trans (u1_10.trans u0_10), ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < 3136
    · rw [hlow i hlt, getByte_of_word _ (by decide) i (by omega), word_eq (i / 8) (by omega),
        extractByte_W _ _ _ (by omega)]
      congr 2; omega
    · rw [hhigh i (by omega), getByte_of_word _ (by decide) i (by omega),
        tfr _ (fun j _ hj c hc' => W_ne (by omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega) (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega))
          (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by have := bhdr_range l hl; omega))
          (fun l hl _ => W_ne (by omega) (by have := bhdr_range l hl; omega) (by have := bhdr_range l hl; omega)),
        u1m, u0m, ← getByte_of_word _ (by decide) i (by omega), hb i hi]
  · intro q hq
    have h1 := hq _ (List.mem_singleton.mpr rfl); simp only at h1
    rw [tfr q (fun j _ hj c hc' e => by
        rw [e, bv_ofNat_toNat_of_lt (by have := brec_range j hj; unfold bCellOff; interval_cases c <;> simp <;> omega)] at h1
        have := brec_range j hj; unfold bCellOff at h1; interval_cases c <;> simp at h1 <;> omega)
      (fun l hl _ e => by rw [e, bv_ofNat_toNat_of_lt (by have := bhdr_range l hl; omega)] at h1; have := bhdr_range l hl; omega)
      (fun l hl _ e => by rw [e, bv_ofNat_toNat_of_lt (by have := bhdr_range l hl; omega)] at h1; have := bhdr_range l hl; omega),
      u1m, u0m]

end RfRbGen

def rtCode : List (BitVec 32) := [
  0x09050693#32, 0x02200e93#32, 0xffe00293#32, 0x00054303#32, 0x00150513#32, 0x01e37393#32, 0x00d383b3#32, 0x0003d383#32,
  0x00a3de13#32, 0x01ce1e1b#32, 0x3ff3f393#32, 0x00c39393#32, 0x01c3e3b3#32, 0x00535313#32, 0x00530333#32, 0x01631313#32,
  0x00736333#32, 0x0065b023#32, 0x00858593#32, 0x00128293#32, 0xfbd29ee3#32, 0x00858593#32, 0xfac598e3#32, 0x00010067#32]
theorem rtCode_len : rtCode.length = 24 := rfl
def signDataCNat : Nat := 0x3e1c220038d830a028802c40042d38283c243020041b00123410380808005452464442402e7a54542c644242307a5454286442400c7a74544a4442420e1c16a4a4585452464442402e7a54542c644242307a545428644244402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a5454484442402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a545448444244404c5a54544a4442424e5c5658
def signRouteTabNat : Nat := 0x803080503005e4e5e518f051b011b878787878787870f8787878705878787038787870f8787871b878787870f87870000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c080000000000027800000ffffffffe7028000ffffffff87600000ffffffffa6c80000ffffffffa6880000fffffffff6024000ffffffffd6410000ffffffffe5c08000ffffffffe5808000000000001502d000ffffffff85600000ffffffffa4c80000ffffffffa4880000000000001401b000ffffffffd4410000ffffffffe3c080000000000023800000fffffffff2c24000ffffffff83600000ffffffffa3080000ffffffffa2880000ffffffffc2420000ffffffffd2010000ffffffffe1c08000ffffffffe1808000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1410000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c080000000000027800000ffffffffe7028000ffffffff87600000ffffffffa6c80000ffffffffa6880000fffffffff6024000ffffffffd6410000ffffffffe5c08000ffffffffe5808000000000001502d000ffffffff85600000ffffffffa4c80000ffffffffa4880000000000001401b000ffffffffd4410000ffffffffe3c08000ffffffffd38100000000000023400000fffffffff2c24000ffffffff83200000ffffffffa2880000ffffffffa2480000ffffffffc2020000ffffffffd1c10000ffffffffe1808000ffffffffe1408000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c08000ffffffffd78100000000000027400000ffffffffe7028000ffffffff86e00000ffffffffa6880000ffffffffa6480000fffffffff6024000ffffffffd5c10000ffffffffe5808000ffffffffe5408000000000001502d000ffffffff84e00000ffffffffa4880000ffffffffa4480000000000001401b000ffffffffd3c10000ffffffffe38080000000000023400000fffffffff2c24000ffffffff83200000ffffffffa2880000ffffffffa2480000ffffffffc2020000ffffffffd1c10000ffffffffe1808000ffffffffe1408000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffd1010000ffffffffe00d80000000000000000000ffffffffa8c80000ffffffffb88400000000000008412000ffffffffd8010000ffffffffe7c08000ffffffffd78100000000000027400000ffffffffe7028000ffffffff86e00000ffffffffa6880000ffffffffa6480000fffffffff6024000ffffffffd5c10000ffffffffe5808000ffffffffe5408000000000001502d000ffffffff84e00000ffffffffa4880000ffffffffa4480000000000001401b000ffffffffd3c10000ffffffffe3808000ffffffffd34100000000000023000000fffffffff2c24000ffffffff82a00000ffffffffa2480000ffffffffa2080000ffffffffc1c20000ffffffffd1810000ffffffffe1408000ffffffffe1008000ffffffffe0c28000fffffffff0a1c000ffffffffc04a0000ffffffffe00d8000
def signS1TargetNat : Nat := 0x803080503005e4e5e518f051b011b878787878787870f8787878705878787038787870f8787871b878787870f878700003e1c220038d830a028802c40042d38283c243020041b00123410380808005452464442402e7a54542c644242307a5454286442400c7a74544a4442420e1c16a4a4585452464442402e7a54542c644242307a545428644244402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a5454484442402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a545448444244404c5a54544a4442424e5c56580000000000113d1f000000000013e2da00000000000f7534000000000014c9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f000000000000013800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000490000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000007c000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000fa00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000248000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003ef00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d3a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000028140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000051000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000470000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004700000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000075000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000d900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000242000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003de00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000ccd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000257f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004900000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000ec00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000246000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003e800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d09000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000026df0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320

section RtGen
open ShrincsGolfCandidate.S2769.Machine.Lz (BytesAt byteOf)

private abbrev RT : Word := 0x2288#64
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
        t.getReg .x10 = W (SB + 144) ∧ t.getReg .x11 = W (DT + 1184) ∧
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
      refine ⟨w, Steps.of_eq ((s0.trans sv).trans s2) (by simp only [rtOutBlock.res, rtCBlock.res]) (by simp only [rtOutBlock.res, rtCBlock.res]), wpc,
        by rw [wr .x2 (by decide), v2, ur .x2 (by decide)],
        by rw [wr .x10 (by decide), v10]; congr 1; omega,
        by rw [w11, h4],
        by rw [h4] at wat; exact wat, wfr⟩
    · rw [if_neg h4] at wpc
      obtain ⟨t, st, tpc, t2, t10, t11, tat, tfr⟩ := ih (j + 1) w (by omega) (by omega) wpc
        (by rw [wr .x10 (by decide), v10] <;> congr 1 <;> omega) w11
        ((wr .x13 (by decide)).trans v13) ((wr .x29 (by decide)).trans v29)
        (by rw [wr .x12 (by decide), v12, ur .x12 (by decide), h12]) wat
      refine ⟨t, Steps.of_eq (((s0.trans sv).trans s2).trans st) (by simp only [rtOutBlock.res, rtCBlock.res]; ring) (by simp only [rtOutBlock.res, rtCBlock.res]; ring),
        tpc, by rw [t2, wr .x2 (by decide), v2, ur .x2 (by decide)], t10, t11, tat, fun q hq => (tfr q hq).trans (wfr q hq)⟩

theorem rt_run {im : Image} (hc : CodeAt im RT rtCode) (s : MachineState) (hpc : s.pc = RT)
    (h10 : s.getReg .x10 = W SB) (h11 : s.getReg .x11 = W DT)
    (h12 : s.getReg .x12 = W (DT + 1184)) (h2 : s.getReg .x2 = 0x5094#64)
    (hwin : BytesAt s SB 174 signDataCNat)
    (hz : ∀ j < 4, s.getMem (W (DT + 8 * (37 * j + 36))) = 0#64) :
    ∃ t, Steps im s 2607 2607 t ∧ t.pc = 0x5094#64 ∧
      t.getReg .x10 = W (SB + 144) ∧ t.getReg .x11 = W (DT + 1184) ∧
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
  obtain ⟨v, sv, vpc, v2, v10, v11, vat, vfr⟩ := rt_all hc 4 0 u (by decide) (by decide) (by rw [← hu]; rfl)
    (by rw [ur .x10 (by decide), h10]) (by rw [ur .x11 (by decide), h11])
    u13 u29 (by rw [ur .x12 (by decide), h12]) ⟨hwin.congr um, fun m hm => absurd hm (by omega)⟩
  have hf : fetch im v = some (.base (.JALR .x0 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 23 0x00010067#32 rfl v (vpc.trans (by decide))]; rfl
  have v2' : v.getReg .x2 = 0x5094#64 := by rw [v2, ur .x2 (by decide), h2]
  have sr := Lz.Steps.of_jr hf
  refine ⟨_, (s0.trans sv).trans sr, by
    change v.getReg .x2 &&& ~~~1#64 = _; rw [v2']; rfl, by simpa using v10, by simpa using v11, ?_, ?_⟩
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



def signBootEntry : BitVec 32 := 0x4500106f#32
def signLzGlue1PartA : List (BitVec 32) := [
  0x00010513#32, 0x00ff45b7#32, 0xc9058593#32, 0x0ec0006f#32]
def signLzGlue1PartB : List (BitVec 32) := [
  0x00ff4637#32, 0xfdc60613#32, 0x3550216f#32, 0x42d0006f#32]
def scatterCode : List (BitVec 32) := [
  0xeca58593#32, 0x00ff32b7#32, 0xeca5c303#32, 0x006282b3#32,
  0x0005c303#32, 0x96628823#32, 0x00158593#32, 0xfec596e3#32,
  0xe55fe06f#32]
-- LZ07 expands the second stream one word lower. Its last literal reads three loader zeros.
def signLzGlue2Code : List (BitVec 32) := [
  0xfab50593#32, 0x38058613#32, 0x0280016f#32]
def signRtGlueCode : List (BitVec 32) := [
  0x00ff4537#32, 0xc9050513#32, 0x00fd65b7#32, 0x4a058613#32, 0x9f8fd16f#32, 0x02050513#32, 0x00600293#32, 0x834fd0ef#32,
  0xd3cfc06f#32]
def signFoldGlue1Code : List (BitVec 32) := [
  0x01000137#32, 0xcc010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32,
  0xf71ff0ef#32, 0x6e10006f#32]
def signFoldGlue2Code : List (BitVec 32) := [
  0x03500613#32, 0x00600693#32, 0x884ff0ef#32, 0x1e10206f#32]
def signMainCode : List (BitVec 32) := [
  0x00010513#32, 0x00fea5b7#32, 0xcc058593#32, 0x00000f13#32, 0xd08fd0ef#32, 0xf8c10513#32, 0x00400293#32, 0x9e8fd0ef#32,
  0xc65fc06f#32, 0x00600293#32, 0x9dcfd0ef#32]
def signExitCode : List (BitVec 32) := [
  0x00fea137#32, 0xcc010113#32, 0x979fc06f#32]
def s2RvsPrefix25 : List (BitVec 32) := [
  0xf78fd06f#32, 0xb29fc0ef#32, 0x00050713#32, 0x00060593#32, 0x0398d513#32, 0x00781293#32, 0x00556533#32, 0x08700613#32,
  0xb0dfc0ef#32, 0x00078e13#32, 0x00789893#32, 0x8c9ff06f#32, 0xde860693#32, 0x12068713#32, 0x02000613#32, 0x0006b503#32,
  0x0086b303#32, 0x02031313#32, 0x00656533#32, 0x0106b583#32, 0xdecfffef#32, 0x01868693#32, 0xfee6e2e3#32, 0x00068613#32,
  0xc20fd06f#32]
def s2SlotCode : List (BitVec 32) :=
  s2RvsPrefix25 ++ signMainCode ++ RankBoot.vsgHead ++ [0x808fd06f#32] ++
  signLzGlue2Code ++ signRtGlueCode
theorem s2SlotCode_len : s2SlotCode.length = 143 := by
  simp only [s2SlotCode, List.length_append, RankBoot.vsgHead_len]; rfl
def hole2DpExtCode : List (BitVec 32) :=
  dpRow25 ++ rfCode ++ rbInitCode ++ [0x19c0206f#32] ++ RankBoot.vsgTail ++ [0x3b90206f#32]
theorem hole2DpExtCode_len : hole2DpExtCode.length = 80 := by
  simp only [hole2DpExtCode, List.length_append, dpRow25_len, rfCode_len, rbInitCode_len, RankBoot.vsgTail_len]; rfl
def rbExtCode : List (BitVec 32) := []
theorem rbExtCode_len : rbExtCode.length = 0 := rfl
structure RbCodeAt (im : Image) : Prop where
  ext   : CodeAt im 0x4210#64 rbCode
  holes : RbHolesAt im
def pnExitCode : List (BitVec 32) :=
  sgPoolNibPart1 ++ sgPoolNibPart2 ++ signLzGlue1PartA
theorem pnExitCode_len : pnExitCode.length = 31 := rfl
def signDiskNat : Nat := 0xad184400c6942dc001a6a3ac10180030c54909aa0c1c28c48905a80c20404000000001c901aca4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e937951a75d275d2c347d3fb173647f7f07ed385cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e45698f58184a58484dab9b790adc4767d0700565b7f2aa451e407dc037ed8336204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeacee4c00766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05cfe8c906ae85e3fc3940233229962fd14e5069967cb03f5a4ad13cc376100042bdf0000036000dc81000420c6318c63010463180831884301cf608221c12b282418c411080101082108c42088640214842908428c420104221842118c2100888408e10e9906020c642a4e5314850294842148421085031464214e9290620195545146319958004515005151550000415556ed2e140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a872824df081024104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b44068955fa4645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224ae74b12c08522c0539249a492249b6924c78524924db6d249249b370a4924936e3692124904920028900a364929d6892e2200df7e9f01080604c290480601030209050706050102020903060707d0080200110c090203040900060808cb0f04a317ffff3fd77fc501a30007765764465444654444664444577544446a755556a8766686d901a766786666669855445726381448e63803470f66d212329247492559e74902580f77000500040002cf92bbf3fba89cca254052ae35c56ae500ce8f017ed0c2480318070880c48100147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602eeb65b99ff89f14c954c29c12c08b9f1cd09e1aae05011501019301b0de20c918aa030106011d01031401b0045e01400d1d0438255750113d1fd70c7b0964480d97c0013831059c010d32010d4e018c1901792720792010a01020da08240222048005dd02011c5c01ea6c0c0d803298ec02c57021c071a57c2020fa10480248080103ef04010d3a020428140102045013e2da0a8022ad9bc0e00b419f0820480e4e03c0110301e00109100109f001510801477820474010752020d910360242e16fde04010ccd0204257fc86f5a0f75340e9012b0ef6002480d40cd3f293f8010494010792020ec10400246080103e804010d09020426df0102044814c9540a8002ad3320e603a41cab1ab614a89840c0420838c104a637c0463806c16ba90105c16a9f836bb225a41017010a06c46e7171bf42a80341a0b89e3b06010111c33003af2fba0709160108110735c703a504083403c304a63304010827010c020101080d0207010100000803080503005e4e5e518f051b011be0818d9105c04403c089441bc041870f878700003e1c220038d830a028802c40042d38283c243020041b0012341038080800e324b1400c7a74c325a10e1c16a4c324a3402ec1482c64424230c4492864c15424bf402c7ac225a22e3c36a458545246c7914ec0484cc05150c04948444244404c5a54544a4442424e5c5658d0
def vfDiskNat : Nat := 0xad184400300000002da3a3a3a3a3a3a3a3a3a3a3ac1018003000000009aa0c1c284000000005a80c20404000000001a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e937951a75d275d2c347d3fb173647f7f0784845cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e456988484848484a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeac037f0700766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05c13cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f00000000000000000000007018710860275117720760364126421663065045413542254315640550544144423443244414650460634153424343334423551376037072516242524342443245226612a081717152615351544155316621a1808270736064506540663080086017610760266116620660356125621563056044613462246314640460536143623363236413650360626152624263326422751286026071616162516341643165219611808051705260435044405530762026381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def vfDiskNibNat : Nat := 0xad184400300000002da3a3a3a3a3a3a3a3a3a3a3ac1018003000000009aa0c1c284000000005a80c20404000000001a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4b9105e080b1a727f7f01f47d05891d0c1633b90c04a5743b606e413e937951a75d275d2c347d3fb173647f7f0784845cdc02d45d7d0790015b223c4d101c4c01f3601004460e28b5697712183140263b019d213d4319a4872f0384cfbac0c003ad84e456988484848484a58484dab9b790adc4767d0700565b7f2aa451e407dc037e07006204983e7f1c0b1b061c5201e84c4768017c26ab0039687f1e6b253901d9183d231aa6db3b03b203cfbaad8408aeac037f0700766c7f35844c98b4037f07ba357a55210a522b2e01ca107c5e417e2ee1381a6b0073735305c473376515b0847002df03dab9a4a404ad09e01600050fe05c13cc376162fd14e56ae85e3f13cc37610233229962fd14e5069967cb03f5a4ad13cc376100042bdf000003600000000000000420c6318c6301046318083188430104221882210c64020c2418c411080101082108c42088640214842908428c420104221842118c210088840884219906020c642a4e5314850294842148421085031464214e92906201955451463199580045150051515500004155564410140501a555554140501a41b956a5641941a41b55795ea95a51b403c81a8728249249104924104804924912494410080080091049489251249001100120028924a689149224a241448052100a68926244b49a22522494c904c4400b4406895565565645656965565656a5556565696e9996579696e6ebea9a9695e5d7bfeae5d0d092649244909249224a24924912d249249222d249249249a492249b6924924db6d224924db6d249249b370a4924936e3692124904920028900a364929d6892e220000050008080806040102020905070606010302090507060501020209030607070203001100110c0902030409000608080000ffff3f17ffff3f17ffff3fd77f000000000000000007765764465444654444664444577544446a755556a8766686666666666666666666666666786666669855445726381448e63803470f66000500030002000047492559e74902580f7700050004000200000000bbf3fba89cca254052ae35c56ae50000000000017ed000000003180708800000000000147c6f0000003ffff9398d00ff038800ff0fe001ff176000ff25600000bb0913e117cea1b51f2d1b49602e
def signDisk : List Byte := Lz.natBytes 1314 signDiskNat
abbrev signDiskBase : Nat := 0xfffad0
theorem signDisk_len : signDisk.length = 1314 := Lz.natBytes_length _ _
theorem signDiskNat_lt : signDiskNat < 2 ^ (8 * 1314) := by decide +kernel
def signS1SparseNat : Nat := 0x113d1f13e2da0f753414c954030105011201013f01b07520de20045e01400d1d0438255750113d1f030105011501019301b0de20045e01400d1d0438255750113d1f030106011d01031401b0045e01400d1d0438255750113d1f0138480d40310564480d97c0013831059c010d32010d4e018c1901792720792010a01020da08240222048005dd02011c5c0101020408010d803298ec02480d40210801013f80104940107c2020fa10480248080103ef04010d3a020428140102045013e2da0a8022ad9bc003c0480d40110320480e4e03c0110301e00109100109f001510801477820474010752020d910360242080103de04010ccd0204257f0102045a0f75340e9012b0ef6002480d40010801013f8010494010792020ec10400246080103e804010d09020426df0102044814c9540a8002ad3320010106010106010106010140380838083807013701083808380701370107013701070138060101403808380838070137010838070137010701370107013806010140380838083807013701070137010701370107013806010107010816010811080816010105010111083404083404083404083404083404083404083404083403010834030108330401081017010a06080d020701080916010811073504083404083404083404083403010833040108330401083304010827010c020101080d0207010107010816010811080816010601011107013404083404083404083404083404083404083404083403010833040108330401083304010827010c020101080d02070101070916010811073504083404083404083404083403010833040108330401083304010827010c020101080d0207010100000803080503005e4e5e518f051b011b878787878787870f8787878705878787038787870f8787871b878787870f878700003e1c220038d830a028802c40042d38283c243020041b00123410380808005452464442402e7a54542c644242307a5454286442400c7a74544a4442420e1c16a4a4585452464442402e7a54542c644242307a545428644244402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a5454484442402c7a54544a4442422e3c36a458545246444244404e5a54544c444242505a545448444244404c5a54544a4442424e5c5658
def signPreNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c95400000000000002000000000000000000000000000000000000000000000000480000000000a2880000000000009c6cd00000000000000000000000000000000300000000000001000000000000000000000000000000001000000000000000c80000000000a2780000000000009ba4d00000000000000001000000000000000500000000000000800000000000000000000000000000001000000000000002d00000000000a2700000000000009a3cd00000000000000001000000000000001200000000000000400000000000000000000000000000001000000000000031d80000000000a26c0000000000008dc6d00000000000000001000000000000013f000000000000002000000000000000a00000000000001b00000000000000124800000000009f0c0000000000008b7dd000000000000001b0000000000000007500000000000000100000000000000000000000000000020000000000000022b000000000009eec0000000000008952d0000000000000002000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f00000000000001000000000000000000000000000000000000000000000000480000000000a0aa0000000000009492d00000000000000000000000000000000300000000000000800000000000000000000000000000001000000000000000c80000000000a0a2000000000000942ed00000000000000001000000000000000500000000000000400000000000000000000000000000001000000000000003480000000000a09e000000000000935cd0000000000000000100000000000000150000000000000020000000000000000000000000000000100000000000003ef80000000000a09c0000000000008b7dd000000000000000010000000000000193000000000000001000000000000000a00000000000001b0000000000000022b000000000009eec0000000000008952d000000000000001b000000000000000de000000000000000800000000000000000000000000000200000000000000aeb000000000009edc00000000000083dd500000000000000020000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000008000000000000000000000000000000000000000000000004800000000009fbb00000000000091d1d00000000000000000000000000000000300000000000000400000000000000000000000000000001000000000000000f000000000009fb70000000000009195d000000000000000010000000000000006000000000000002000000000000000000000000000000010000000000000048800000000009fb50000000000009104d00000000000000001000000000000001d0000000000000010000000000000000000000000000000100000000000007b2000000000009fb40000000000008952d000000000000000010000000000000314000000000000000800000000000000a00000000000001b00000000000000aeb000000000009edc00000000000083dd5000000000000001b0000000000000045e0000000000000004000000000000010000000000000014000000000000020c8800000000009e8c0000000000007bab3000000000000001400000000000000d1d000000000000000200000000000001780000000000004380000000000005d59800000000009e0500000000000070000000000000000004380000000000002557000000000000000100000000000000100000000000000500000000000000000000000000009e0000000000000070000000000000000000500000000000113d1f000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec000000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000210000b038c000a8af4000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000220000b028c0009ed740000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000220000afa8c000992340000000100000004900000000000000400000000000000000000001000000136000000000000000000000000000000000000000002000220000af68c000944b40000000100000007c00000000000000200000000000000000000002000000271000000000000000000000000000000000000000003000220000af28c0008f694000000020000000fa000000000000001000000000000000000000048000005b4000000000000000100000000000000000000000004000220000aee0c00089b5400000004800000248000000000000000800000000000000000000100000009d5800000000000000000000000000000000000000005000220000ae60c00084ca8000000100000003ef00000000000000040000000000000000000010000002111000000000000000000000000000000000000000006000220000ae20c0007c86400000010000000d3a00000000000000020000000000000000000040000006432000000000000000000000000000000000000000007000220000ada0c000700000000004000000281400000000000000010000000000000000000005000000000000000000000000100000000000000000000000000000020400ad9bc000700000000000500013e2da000000000000000a000000000013e2da0000000000b038b80000000000ad9bc000000000000003c000000000000000480000000000000048000000000000000000000000000d4000000000000000110000b4098000ab2d500000000000000003000000000000002000000000000000480000000000000048000000000000000000000000000e4e000000000003c0110000b4098000ab2450000000000000000300000000000001e00000000000000000000000100000016800000000000000000000000000000000000000000000120000b3eb8000a881500000000100000009000000000000001000000000000000000000001000000168000000000000000000000000000000000000000010f0120000b3ea8000a86ad0000000010000000900000000000000f000000000000000000000001000000ca800000000000000000000000000000000000000001000120000b3db80009c8d500000000100000051000000000000000800000000000000000000001000000b1800000000000000000000000000000000000000002078120000b3db00009c34900000000100000047000000000000007800000000000000000000020000000b1800000000000000000000000000000000000000002000120000b2eb0000970150000000200000004700000000000000400000000000000000000001000000124800000000000000000000000000000000000000003000120000b2ab0000926f5000000010000000750000000000000020000000000000000000000200000021e800000000000000000000000000000000000000004000120000b26b00008e325000000020000000d9000000000000001000000000000000000000036000005a5000000000000000340000000000000000000000005000120000b2350000888d500000003600000242000000000000000800000000000000000000100000009ab000000000000000000000000000000000000000006000120000b1b5000083b7d000000100000003de00000000000000040000000000000000000010000002000800000000000000000000000000000000000000007000120000b17500007bb7b00000010000000ccd00000000000000020000000000000000000040000005dbd800000000000000000000000000000000000000008000120000b0f50000700000000004000000257f00000000000000010000000000000000000005a00000000000000000000000100000000000000000000000000000020400b0ef60007000000000005a000f7534000000000000000e00000000000f75340000000000b409780000000000b0ef600000000000000200000000000000004800000000000000c0000000000000000000000000000d4000000000000000010000afc7a000a7be5000000000000000080000000000000100000000000000000000000010000009d800000000000000000000000000000000000000000000020000afb7a0009de650000000010000003f000000000000008000000000000000000000010000000b6800000000000000000000000000000000000000001000020000af37a00098325000000010000000490000000000000040000000000000000000000100000012e800000000000000000000000000000000000000002000020000aef7a00093785000000010000000790000000000000020000000000000000000000200000024e000000000000000000000000000000000000000003000020000aeb7a0008edc5000000020000000ec000000000000001000000000000000000000040000005af000000000000000000000000000000000000000004000020000ae77a000892d500000004000000246000000000000000800000000000000000000100000009c4000000000000000000000000000000000000000005000020000adf7a000844b5000000100000003e800000000000000040000000000000000000010000002096800000000000000000000000000000000000000006000020000adb7a0007c25b00000010000000d090000000000000002000000000000000000004000000612d800000000000000000000000000000000000000007000020000ad37a00070000000000400000026df00000000000000010000000000000000000004800000000000000000000000100000000000000000000000000000020400ad332000700000000000480014c954000000000000000a000000000014c9540000000000afc7980000000000ad3320
def signPreSparseNat : Nat := 0x113d1f000000000013e2da00000000000f7534000000000014c9540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000013f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000d1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438000000000000255700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000113d1f000000000000013800000000000000480000000000000000000000000000000000000000000d4000000000000000310000000000000000000000000000000005000000000000006400000000000000480000000000000000000000000000000000000000000d97c0000000000138310000000000000000000000000000000005000000000000009c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d0000000000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c0000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000007900000000000000270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000da00000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000222000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000005dd00000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001c5c00000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000020400000000000000000008000000000001000000000000000d00000000000000000000000080003200000000000098ec00000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000002100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000490000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000007c000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000fa00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000248000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003ef00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d3a000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000028140000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000500013e2da000000000000000a000000000000000000000000800022000000000000ad9bc000000000000003c000000000000000480000000000000000000000000000000000000000000d4000000000000000110000000000000000000000000000000003000000000000002000000000000000480000000000000000000000000000000000000000000e4e000000000003c011000000000000000000000000000000000300000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000090000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000900000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000051000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000470000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000004700000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000075000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000d900000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000242000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003de00000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000ccd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000257f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000005a000f7534000000000000000e000000000000000000000000900012000000000000b0ef60000000000000020000000000000000480000000000000000000000000000000000000000000d40000000000000000100000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000003f0000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004900000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000079000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000ec00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000246000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000003e800000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000d09000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000026df0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000480014c954000000000000000a000000000000000000000000800002000000000000ad3320
def signMid0Nat : Nat := (signS1SparseNat <<< (8 * 4896)) + (signDiskNat <<< (8 * 53600))
def signMid1Nat : Nat := signS1TargetNat + ((signS1SparseNat >>> (8 * 224)) <<< (8 * 5120)) + (signDiskNat <<< (8 * 53600))
def signMid2Nat : Nat := (signMid1Nat % 2 ^ (8 * 3136)) + (fFullNat <<< (8 * 3136)) + ((signMid1Nat >>> (8 * 4864)) <<< (8 * 4864))
def signMid3Nat : Nat := (signMid2Nat >>> (8 * 3136)) <<< (8 * 3136) + booksFullNat
def signEndNat : Nat := signMid3Nat % 2 ^ (8 * 54016) + (vfDiskNibNat <<< (8 * 54016)) + ((signMid3Nat >>> (8 * 54912)) <<< (8 * 54912))
theorem signLz1_runR :
    Lz.SgC.lzRunER 54928 5740 5740 (signDiskNat <<< (8 * 53600)) 53600 4896 = some (signMid0Nat, 54101) := by
  decide +kernel
def scatterRun : Nat → Nat → Nat → Nat → Option Nat
  | 0, M, _, _ => some M
  | rem + 1, M, pos, k =>
    let pos' := pos + Lz.byteOf M (5120 + k)
    if pos' < 4896 then
      scatterRun rem (Lz.setB M pos' (Lz.byteOf M (5430 + k))) pos' (k + 1)
    else none
theorem signScatter_run : scatterRun 310 signMid0Nat 0 0 = some signMid1Nat := by
  decide +kernel
theorem signEnd_dataC :
    ∀ k < 174, Lz.byteOf (signEndNat >>> (8 * 4896)) k = Lz.byteOf signDataCNat k := by
  decide +kernel
theorem signMid1_fSparse : (signMid1Nat >>> (8 * 3136)) % 2 ^ (8 * 1728) = fSparseNat := by
  decide +kernel
theorem signMid2_bSparse : signMid2Nat % 2 ^ (8 * 3136) = booksSparseNat := by
  decide +kernel
theorem signLz2_run :
    Lz.SgC.lzRunE 54928 54912 54912 signMid3Nat 54101 54016 = some signEndNat := by
  decide +kernel
theorem signEnd_vfdisk : (signEndNat >>> (8 * 54016)) % 2 ^ (8 * 896) = vfDiskNibNat := by decide +kernel
theorem vfDiskNib_match : Lz.bytesMatch vfDiskPackedNib vfDiskNibNat 0 = true := by decide +kernel
theorem signEnd_zero_4a38 :
    Lz.bytesMatch (List.replicate 8 (0#8)) (signEndNat >>> (8 * 8392)) 0 = true := by
  decide +kernel
theorem signEnd_pre_eq : signEndNat % 2 ^ (8 * 4896) = signPreNat := by decide +kernel
theorem signEnd_zero_rank : (signEndNat >>> (8 * 42512)) % (1 <<< (8 * 10304)) = 0 := by decide +kernel
theorem signEnd_rad48 : ∀ i < 6, W ((signEndNat >>> (8 * (5072 + 8 * i))) % 2 ^ 64) = rtw (148 + i) := by decide +kernel
private theorem bytesMatch_mod_eq {bs : List Byte} {M k : Nat} :
    ∀ off, off + bs.length ≤ k → Lz.bytesMatch bs (M % 2 ^ (8 * k)) off = Lz.bytesMatch bs M off := by
  induction bs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro off h
    simp only [Lz.bytesMatch, List.length_cons] at h ⊢
    rw [byteOf_mod_lt (by omega), ih (off + 1) (by omega)]
private theorem signLz_ret {im : Image} (hc : CodeAt im 0x510c#64 LzSg.retCode) (s : MachineState)
    (hp : s.pc = 0x50a4#64 + W (4 * 26)) {a : Word} (h2 : s.getReg .x2 = a)
    (ha : a &&& ~~~1#64 = a) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = a ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x12 = s.getReg .x12 ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.JALR .x0 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 0 0x00010067#32 rfl s (hp.trans (by decide))]; rfl
  refine ⟨_, Lz.Steps.of_jr hf, ?_, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩
  change s.getReg .x2 &&& ~~~1#64 = a
  rw [h2, ha]
private def nibA (S c : Nat) : Nat → Nat → Nat → Nat × Nat × Nat × List Nat
  | 0, ptr, buf => (ptr, buf, 0, [])
  | k + 1, ptr, buf =>
    let a := k
    if a + c ≤ S ∧ S - c - a < 9 then
      let b := S - c - a
      let val := a * 65536 + b * 256 + c
      match (if buf = 0 then (ptr + 1, (poolNibBytes.getD ptr 0#8).toNat, 2) else (ptr, buf, 0)) with
      | (ptr1, buf1, lc) =>
        let cnt := buf1 % 16
        let buf2 := buf1 / 16
        match nibA S c k ptr1 buf2 with
        | (p', b', s', o') =>
          (p', b', 3 + 5 + lc + 2 + 4 * cnt + 2 + s', List.replicate cnt val ++ o')
    else
      match nibA S c k ptr buf with
      | (p', b', s', o') =>
        (p', b', 3 + 2 + s', o')

private def nibC (S : Nat) : Nat → Nat → Nat → Nat × Nat × Nat × List Nat
  | 0, ptr, buf => (ptr, buf, 0, [])
  | k + 1, ptr, buf =>
    let c := 8 - k
    match nibA S c 7 ptr buf with
    | (p1, b1, s1, o1) =>
      match nibC S k p1 b1 with
      | (p', b', s', o') =>
        (p', b', 1 + s1 + 2 + s', o1 ++ o')

private def nibAOk (S c : Nat) : Nat → Nat → Nat → Bool
  | 0, ptr, buf => decide (ptr ≤ 45 ∧ buf < 256)
  | k + 1, ptr, buf =>
    let a := k
    if a + c ≤ S ∧ S - c - a < 9 then
      if buf = 0 then
        let b1 := (poolNibBytes.getD ptr 0#8).toNat
        decide (ptr < 45 ∧ 1 ≤ b1 % 16 ∧ b1 < 256) && nibAOk S c k (ptr + 1) (b1 / 16)
      else
        decide (1 ≤ buf % 16 ∧ buf < 256) && nibAOk S c k ptr (buf / 16)
    else
      nibAOk S c k ptr buf

private def nibCOk (S : Nat) : Nat → Nat → Nat → Bool
  | 0, ptr, buf => decide (ptr ≤ 45 ∧ buf < 256)
  | k + 1, ptr, buf =>
    let c := 8 - k
    match nibA S c 7 ptr buf with
    | (p1, b1, _, _) =>
      nibAOk S c 7 ptr buf && nibCOk S k p1 b1

private def nibO_8_0 : List Nat := [393728,393728,393728,393728,393728,393728,393728,328448,328448,328448,328448,328448,263168,263168,263168,263168,197888,197888,197888,197888,132608,132608,132608,132608,132608,67328,67328,67328,67328,67328,2048,2048,2048,2048,2048,2048,2048,2048]
private theorem nibA_8_0 : nibA 8 0 7 0 0 = (4, 9, 244, nibO_8_0) := by decide +kernel
private theorem nibAOk_8_0 : nibAOk 8 0 7 0 0 = true := by decide +kernel
private def nibO_8_1 : List Nat := [393473,393473,393473,393473,393473,393473,393473,393473,393473,328193,328193,328193,328193,328193,328193,262913,262913,262913,262913,262913,262913,197633,197633,197633,197633,197633,197633,132353,132353,132353,132353,132353,132353,67073,67073,67073,67073,67073,67073,1793,1793,1793,1793,1793,1793]
private theorem nibA_8_1 : nibA 8 1 7 4 9 = (7, 0, 270, nibO_8_1) := by decide +kernel
private theorem nibAOk_8_1 : nibAOk 8 1 7 4 9 = true := by decide +kernel
private def nibO_8_2 : List Nat := [393218,393218,393218,393218,393218,393218,393218,393218,327938,327938,327938,327938,327938,327938,327938,262658,262658,262658,262658,262658,262658,197378,197378,197378,197378,197378,197378,132098,132098,132098,132098,132098,132098,66818,66818,66818,66818,66818,66818,1538,1538,1538,1538,1538,1538]
private theorem nibA_8_2 : nibA 8 2 7 7 0 = (11, 6, 272, nibO_8_2) := by decide +kernel
private theorem nibAOk_8_2 : nibAOk 8 2 7 7 0 = true := by decide +kernel
private def nibO_8_3 : List Nat := [327683,327683,327683,327683,327683,327683,262403,262403,262403,262403,262403,262403,197123,197123,197123,197123,197123,197123,131843,131843,131843,131843,131843,131843,66563,66563,66563,66563,66563,66563,1283,1283,1283,1283,1283,1283]
private theorem nibA_8_3 : nibA 8 3 7 11 6 = (14, 6, 227, nibO_8_3) := by decide +kernel
private theorem nibAOk_8_3 : nibAOk 8 3 7 11 6 = true := by decide +kernel
private def nibO_8_4 : List Nat := [262148,262148,262148,262148,262148,262148,196868,196868,196868,196868,196868,196868,131588,131588,131588,131588,131588,131588,66308,66308,66308,66308,66308,66308,1028,1028,1028,1028,1028,1028]
private theorem nibA_8_4 : nibA 8 4 7 14 6 = (16, 0, 194, nibO_8_4) := by decide +kernel
private theorem nibAOk_8_4 : nibAOk 8 4 7 14 6 = true := by decide +kernel
private def nibO_8_5 : List Nat := [196613,196613,196613,196613,196613,196613,131333,131333,131333,131333,131333,131333,66053,66053,66053,66053,66053,66053,773,773,773,773,773,773]
private theorem nibA_8_5 : nibA 8 5 7 16 0 = (18, 0, 163, nibO_8_5) := by decide +kernel
private theorem nibAOk_8_5 : nibAOk 8 5 7 16 0 = true := by decide +kernel
private def nibO_8_6 : List Nat := [131078,131078,131078,131078,131078,131078,65798,65798,65798,65798,65798,65798,518,518,518,518,518,518]
private theorem nibA_8_6 : nibA 8 6 7 18 0 = (20, 6, 132, nibO_8_6) := by decide +kernel
private theorem nibAOk_8_6 : nibAOk 8 6 7 18 0 = true := by decide +kernel
private def nibO_8_7 : List Nat := [65543,65543,65543,65543,65543,65543,263,263,263,263,263,263]
private theorem nibA_8_7 : nibA 8 7 7 20 6 = (21, 8, 99, nibO_8_7) := by decide +kernel
private theorem nibAOk_8_7 : nibAOk 8 7 7 20 6 = true := by decide +kernel
private def nibO_8_8 : List Nat := [8,8,8,8,8,8,8,8]
private theorem nibA_8_8 : nibA 8 8 7 21 8 = (21, 0, 74, nibO_8_8) := by decide +kernel
private theorem nibAOk_8_8 : nibAOk 8 8 7 21 8 = true := by decide +kernel
private def nibO_9_0 : List Nat := [393984,393984,393984,393984,393984,393984,328704,328704,328704,328704,328704,328704,263424,263424,263424,263424,263424,263424,198144,198144,198144,198144,198144,198144,198144,132864,132864,132864,132864,132864,132864,132864,132864,67584,67584,67584,67584,67584,67584,67584,67584,67584,67584]
private theorem nibA_9_0 : nibA 9 0 7 21 0 = (24, 0, 255, nibO_9_0) := by decide +kernel
private theorem nibAOk_9_0 : nibAOk 9 0 7 21 0 = true := by decide +kernel
private def nibO_9_1 : List Nat := [393729,393729,393729,393729,393729,393729,328449,328449,328449,328449,328449,263169,263169,263169,263169,263169,197889,197889,197889,197889,197889,132609,132609,132609,132609,132609,67329,67329,67329,67329,67329,67329,67329,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049]
private theorem nibA_9_1 : nibA 9 1 7 24 0 = (28, 6, 264, nibO_9_1) := by decide +kernel
private theorem nibAOk_9_1 : nibAOk 9 1 7 24 0 = true := by decide +kernel
private def nibO_9_2 : List Nat := [393474,393474,393474,393474,393474,393474,328194,328194,328194,328194,262914,262914,262914,262914,197634,197634,197634,197634,132354,132354,132354,132354,67074,67074,67074,67074,67074,1794,1794,1794,1794,1794,1794,1794]
private theorem nibA_9_2 : nibA 9 2 7 28 6 = (31, 0, 226, nibO_9_2) := by decide +kernel
private theorem nibAOk_9_2 : nibAOk 9 2 7 28 6 = true := by decide +kernel
private def nibO_9_3 : List Nat := [393219,393219,393219,393219,393219,393219,393219,327939,327939,327939,327939,327939,262659,262659,262659,262659,197379,197379,197379,197379,132099,132099,132099,132099,66819,66819,66819,66819,1539,1539,1539,1539,1539,1539]
private theorem nibA_9_3 : nibA 9 3 7 31 0 = (35, 6, 228, nibO_9_3) := by decide +kernel
private theorem nibAOk_9_3 : nibAOk 9 3 7 31 0 = true := by decide +kernel
private def nibO_9_4 : List Nat := [327684,327684,327684,327684,327684,327684,262404,262404,262404,262404,197124,197124,197124,197124,131844,131844,131844,131844,66564,66564,66564,66564,1284,1284,1284,1284,1284]
private theorem nibA_9_4 : nibA 9 4 7 35 6 = (38, 6, 191, nibO_9_4) := by decide +kernel
private theorem nibAOk_9_4 : nibAOk 9 4 7 35 6 = true := by decide +kernel
private def nibO_9_5 : List Nat := [262149,262149,262149,262149,262149,262149,196869,196869,196869,196869,131589,131589,131589,131589,66309,66309,66309,66309,1029,1029,1029,1029,1029]
private theorem nibA_9_5 : nibA 9 5 7 38 6 = (40, 0, 166, nibO_9_5) := by decide +kernel
private theorem nibAOk_9_5 : nibAOk 9 5 7 38 6 = true := by decide +kernel
private def nibO_9_6 : List Nat := [196614,196614,196614,196614,196614,196614,131334,131334,131334,131334,66054,66054,66054,66054,774,774,774,774,774,774]
private theorem nibA_9_6 : nibA 9 6 7 40 0 = (42, 0, 147, nibO_9_6) := by decide +kernel
private theorem nibAOk_9_6 : nibAOk 9 6 7 40 0 = true := by decide +kernel
private def nibO_9_7 : List Nat := [131079,131079,131079,131079,131079,131079,131079,65799,65799,65799,65799,65799,519,519,519,519,519,519]
private theorem nibA_9_7 : nibA 9 7 7 42 0 = (44, 7, 132, nibO_9_7) := by decide +kernel
private theorem nibAOk_9_7 : nibAOk 9 7 7 42 0 = true := by decide +kernel
private def nibO_9_8 : List Nat := [65544,65544,65544,65544,65544,65544,65544,264,264,264,264,264,264,264]
private theorem nibA_9_8 : nibA 9 8 7 44 7 = (45, 0, 107, nibO_9_8) := by decide +kernel
private theorem nibAOk_9_8 : nibAOk 9 8 7 44 7 = true := by decide +kernel
private theorem nibC_8_eq : nibC 8 9 0 0 = (21, 0, 1702, nibO_8_0 ++ nibO_8_1 ++ nibO_8_2 ++ nibO_8_3 ++ nibO_8_4 ++ nibO_8_5 ++ nibO_8_6 ++ nibO_8_7 ++ nibO_8_8) := by
  simp only [nibC, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_8_0, nibA_8_1, nibA_8_2, nibA_8_3, nibA_8_4, nibA_8_5, nibA_8_6, nibA_8_7, nibA_8_8, Nat.add_zero, List.append_nil, List.append_assoc]
private theorem nibCOk_8_eq : nibCOk 8 9 0 0 = true := by
  simp only [nibCOk, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_8_0, nibA_8_1, nibA_8_2, nibA_8_3, nibA_8_4, nibA_8_5, nibA_8_6, nibA_8_7, nibA_8_8, nibAOk_8_0, nibAOk_8_1, nibAOk_8_2, nibAOk_8_3, nibAOk_8_4, nibAOk_8_5, nibAOk_8_6, nibAOk_8_7, nibAOk_8_8, Bool.true_and]; decide
private theorem nibC_9_eq : nibC 9 9 21 0 = (45, 0, 1743, nibO_9_0 ++ nibO_9_1 ++ nibO_9_2 ++ nibO_9_3 ++ nibO_9_4 ++ nibO_9_5 ++ nibO_9_6 ++ nibO_9_7 ++ nibO_9_8) := by
  simp only [nibC, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_9_0, nibA_9_1, nibA_9_2, nibA_9_3, nibA_9_4, nibA_9_5, nibA_9_6, nibA_9_7, nibA_9_8, Nat.add_zero, List.append_nil, List.append_assoc]
private theorem nibCOk_9_eq : nibCOk 9 9 21 0 = true := by
  simp only [nibCOk, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_9_0, nibA_9_1, nibA_9_2, nibA_9_3, nibA_9_4, nibA_9_5, nibA_9_6, nibA_9_7, nibA_9_8, nibAOk_9_0, nibAOk_9_1, nibAOk_9_2, nibAOk_9_3, nibAOk_9_4, nibAOk_9_5, nibAOk_9_6, nibAOk_9_7, nibAOk_9_8, Bool.true_and]; decide
private theorem nib_out_all :
    (nibO_8_0 ++ nibO_8_1 ++ nibO_8_2 ++ nibO_8_3 ++ nibO_8_4 ++ nibO_8_5 ++ nibO_8_6 ++ nibO_8_7 ++ nibO_8_8) ++
    (nibO_9_0 ++ nibO_9_1 ++ nibO_9_2 ++ nibO_9_3 ++ nibO_9_4 ++ nibO_9_5 ++ nibO_9_6 ++ nibO_9_7 ++ nibO_9_8) =
    rleExpand poolRleHws := by decide +kernel

private theorem nib_spec_eq :
    let r1 := nibC 8 9 0 0
    let r2 := nibC 9 9 r1.1 r1.2.1
    r1.2.2.2 ++ r2.2.2.2 = rleExpand poolRleHws ∧
    2 + (1 + r1.2.2.1 + 2) + (1 + r2.2.2.1 + 2) + 1 = 3454 ∧
    nibCOk 8 9 0 0 = true ∧ nibCOk 9 9 r1.1 r1.2.1 = true := by
  dsimp only
  rw [nibC_8_eq, nibC_9_eq]
  exact ⟨by simpa only [List.append_assoc] using nib_out_all, rfl, nibCOk_8_eq, nibCOk_9_eq⟩

private theorem nibA_succ_valid {S c m ptr buf : Nat} (h : m + c ≤ S ∧ S - c - m < 9) :
    nibA S c (m + 1) ptr buf =
      let ptr1 := if buf = 0 then ptr + 1 else ptr
      let buf1 := if buf = 0 then (poolNibBytes.getD ptr 0#8).toNat else buf
      let lc := if buf = 0 then 2 else 0
      let r := nibA S c m ptr1 (buf1 / 16)
      (r.1, r.2.1, 3 + 5 + lc + 2 + 4 * (buf1 % 16) + 2 + r.2.2.1,
        List.replicate (buf1 % 16) (m * 65536 + (S - c - m) * 256 + c) ++ r.2.2.2) := by
  conv_lhs => unfold nibA
  rw [if_pos h]
  by_cases hb : buf = 0 <;> simp [hb]

private theorem nibA_succ_invalid {S c m ptr buf : Nat} (h : ¬(m + c ≤ S ∧ S - c - m < 9)) :
    nibA S c (m + 1) ptr buf =
      let r := nibA S c m ptr buf
      (r.1, r.2.1, 3 + 2 + r.2.2.1, r.2.2.2) := by
  conv_lhs => unfold nibA
  rw [if_neg h]

private theorem nibC_succ (S m ptr buf : Nat) :
    nibC S (m + 1) ptr buf =
      let r1 := nibA S (8 - m) 7 ptr buf
      let r2 := nibC S m r1.1 r1.2.1
      (r2.1, r2.2.1, 1 + r1.2.2.1 + 2 + r2.2.2.1, r1.2.2.2 ++ r2.2.2.2) := by
  conv_lhs => unfold nibC

private theorem nibCOk_succ (S m ptr buf : Nat) :
    nibCOk S (m + 1) ptr buf =
      (nibAOk S (8 - m) 7 ptr buf &&
       nibCOk S m (nibA S (8 - m) 7 ptr buf).1 (nibA S (8 - m) 7 ptr buf).2.1) := by
  conv_lhs => unfold nibCOk

private theorem wrote_congr_src {s s' t : MachineState} {base : Nat} {cs : List Nat}
    (w : FoldGen.Wrote s t base cs) (hm : ∀ q, s.getMem q = s'.getMem q) :
    FoldGen.Wrote s' t base cs :=
  ⟨w.cells,
   fun a ha haz ho => (w.out a ha haz ho).trans (FoldGen.w32_congr hm a),
   fun q hq => (w.keys q hq).trans (hm q)⟩

private theorem nib_val_arith (a b c : Nat) (ha : a < 7) (hb : b < 9) (hc : c < 9) :
    ((W a <<< ((16#64 : Word).toNat % 64)) ||| (W b <<< ((8#64 : Word).toNat % 64))) ||| W c =
      W (a * 65536 + b * 256 + c) := by
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 64 a <<< 16).toNat ||| (BitVec.ofNat 64 b <<< 8).toNat) ||| (BitVec.ofNat 64 c).toNat) =
    (BitVec.ofNat 64 (a * 65536 + b * 256 + c)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : b < 2^64),
    Nat.mod_eq_of_lt (by omega : c < 2^64), Nat.mod_eq_of_lt (by omega : a * 65536 + b * 256 + c < 2^64),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2^16 < 2^64), Nat.mod_eq_of_lt (by omega : b * 2^8 < 2^64)]
  have h1 := (Nat.shiftLeft_add_eq_or_of_lt (a := a) (b := b * 256) (i := 16) (by omega)).symm
  have h2 := (Nat.shiftLeft_add_eq_or_of_lt (a := a * 256 + b) (b := c) (i := 8) (by omega)).symm
  rw [Nat.shiftLeft_eq] at h1 h2
  have h1' : a * 2^16 ||| b * 2^8 = a * 65536 + b * 256 := by omega
  have h2' : (a * 65536 + b * 256) ||| c = a * 65536 + b * 256 + c := by
    have : (a * 256 + b) * 2^8 = a * 65536 + b * 256 := by omega
    rw [← this]; omega
  rw [h1', h2']

private theorem byte_of_dataAt {bs : List Byte} {base : Nat} {s : MachineState}
    (h : DataAt bs base s) (hb8 : base % 8 = 0) (hbnd : base + bs.length ≤ MEMORY_BYTES)
    (i : Nat) (hi : i < bs.length) :
    s.getByte (W (base + i)) = extractByte (bytesToWordLE ((bs.drop (8 * (i / 8))).take 8)) (i % 8) := by
  have hmem := mem24
  have hal : alignToDword (W (base + i)) = W (base + 8 * (i / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [FoldGen.align_toNat (by omega), W, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : base + 8 * (i / 8) < 2^64)]
    omega
  have hmod : byteOffset (W (base + i)) = i % 8 := by
    unfold byteOffset W
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : base + i < 2^64), show 7 % 2^64 = 2^3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold MachineState.getByte
  rw [hal, hmod, h (i / 8) (by omega)]

private def sgPoolNibByteOk (i : Nat) : Bool :=
  extractByte (bytesToWordLE ((descAndNibBytes.drop (8 * ((36 + i) / 8))).take 8)) ((36 + i) % 8) ==
    poolNibBytes.getD i 0#8
private theorem sgPoolNibByteOk_all : (List.range 45).all sgPoolNibByteOk = true := rfl
private theorem sgPoolNib_bytes : ∀ i < 45,
    (extractByte (bytesToWordLE ((descAndNibBytes.drop (8 * ((36 + i) / 8))).take 8)) ((36 + i) % 8)) =
      poolNibBytes.getD i 0#8 := fun i hi => by
  have h := List.all_eq_true.mp sgPoolNibByteOk_all i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp h

private abbrev pnInitCode   : List (BitVec 32) := sgPoolNibPart1.take 2
private abbrev pnSLoopCode  : List (BitVec 32) := (sgPoolNibPart1.drop 2).take 1
private abbrev pnCLoopCode  : List (BitVec 32) := (sgPoolNibPart1.drop 3).take 1
private abbrev pnAChkCode   : List (BitVec 32) := (sgPoolNibPart1.drop 4).take 3
private abbrev pnValCode    : List (BitVec 32) := (sgPoolNibPart1.drop 7).take 5
private abbrev pnPopCode    : List (BitVec 32) := (sgPoolNibPart1.drop 14).take 2
private abbrev pnInStepCode : List (BitVec 32) := (sgPoolNibPart2.drop 1).take 3
private abbrev pnANextCode  : List (BitVec 32) := (sgPoolNibPart2.drop 4).take 2
private abbrev pnCNextCode  : List (BitVec 32) := (sgPoolNibPart2.drop 6).take 2
private abbrev pnSNextCode  : List (BitVec 32) := (sgPoolNibPart2.drop 8).take 2
shrincs_block pnInitB   := symRun {} pnInitCode   0x23e4#64 2
shrincs_block pnSLoopB  := symRun {} pnSLoopCode  0x23ec#64 1
shrincs_block pnCLoopB  := symRun {} pnCLoopCode  0x23f0#64 1
shrincs_block pnAChkB   := symRun {} pnAChkCode   0x23f4#64 3
shrincs_block pnValB    := symRun {} pnValCode    0x2400#64 5
shrincs_block pnPopB    := symRun {} pnPopCode    0x241c#64 2
shrincs_block pnInStepB := symRun {} pnInStepCode 0x2428#64 3
shrincs_block pnANextB  := symRun {} pnANextCode  0x2434#64 2
shrincs_block pnCNextB  := symRun {} pnCNextCode  0x243c#64 2
shrincs_block pnSNextB  := symRun {} pnSNextCode  0x2444#64 2

private theorem pn_inner_run {im : Image} (hc2 : CodeAt im 0x2424#64 sgPoolNibPart2) :
    ∀ (cnt dst v : Nat) (s : MachineState), 1 ≤ cnt → cnt < 16 → v < 2 ^ 32 →
      s.pc = 0x2424#64 →
      s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x7 = W cnt →
      dst % 4 = 0 → dst + 4 * cnt ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * cnt) (4 * cnt) t ∧ t.pc = 0x2434#64 ∧
        RegsPreserved [.x7, .x11] s t ∧ t.getReg .x11 = W (dst + 4 * cnt) ∧
        FoldGen.Wrote s t dst (List.replicate cnt v) := by
  have hm := mem24
  intro cnt
  induction cnt with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro dst v s _ hlt hv hpc h11 h6 h7 hd4 hdz
    have hfW : fetch im s = some (.base (.SW .x11 .x6 0#12)) := by
      rw [CodeAt.fetch_at hc2 0 0x0065a023#32 rfl s hpc]; rfl
    have hrW := FoldGen.step_sw hfW (p := dst) (v := v) (by rw [h11]; exact BitVec.add_zero _) h6 hd4 (by omega)
    let u := (s.setWord32 (W dst) (BitVec.ofNat 32 v)).setPC (s.pc + 4)
    have hupc : u.pc = 0x2428#64 := by show s.pc + 4 = _; rw [hpc]; rfl
    have huw : FoldGen.Wrote s u dst [v] :=
      (FoldGen.Wrote.one s hd4 (by omega) hv).congr (fun _ => MachineState.getMem_setPC)
    have hcS : CodeAt im 0x2428#64 pnInStepCode :=
      code_slice hc2 1 3 (by decide) (by decide) (by decide)
    let v1 := pnInStepB.res.toState u
    have hrS : Steps im u 3 3 v1 := symRun_sound pnInStepB hcS u hupc trivial
    have hv1_mem : ∀ q, v1.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
    have hv1_pres : RegsPreserved [.x7, .x11] s v1 := SymState.regsPreserved rfl u _
    have hv1_11 : v1.getReg .x11 = W (dst + 4) := by
      simp only [v1, Result.toState_getReg, pnInStepB.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h11]; exact W_add dst 4
    have hv1_7 : v1.getReg .x7 = W k := by
      simp only [v1, Result.toState_getReg, pnInStepB.res, RegFile.get, E.eval, BinOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h7]
      exact W_sub1 (by omega) (by omega)
    have hv1_pc : v1.pc = if k = 0 then 0x2434#64 else 0x2424#64 := by
      dsimp only [v1, Result.toState_pc]
      simp only [pnInStepB.res, E.eval, BinOp.eval, CmpOp.eval, u,
        MachineState.getReg_setPC, FoldGen.getReg_setWord32, h7]
      rw [W_sub1 (by omega) (by omega), show k + 1 - 1 = k by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
      by_cases hk0 : k = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hk0]
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hk0]
    cases k with
    | zero =>
      rw [if_pos rfl] at hv1_pc
      exact ⟨v1, Steps.of_eq (hrW.trans hrS) (by omega) (by omega), hv1_pc, hv1_pres, hv1_11, huw.congr hv1_mem⟩
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hv1_pc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw⟩ :=
        ih (dst + 4) v v1 (by omega) (by omega) hv hv1_pc hv1_11
          ((hv1_pres .x6 (by decide)).trans h6) hv1_7 (by omega) (by omega)
      refine ⟨t, Steps.of_eq ((hrW.trans hrS).trans hrt) (by omega) (by omega), htpc,
        hv1_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_⟩
      have htw' : FoldGen.Wrote v1 t (dst + 4 * [v].length) (List.replicate (k' + 1) v) := htw
      exact (huw.congr hv1_mem).append htw' hd4 (by simp [List.length_replicate]; omega)

private def pnAClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x17, .x28, .x30]
private def pnCClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x15, .x17, .x28, .x30]
private def pnAllClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x17, .x28, .x29, .x30]

private theorem pn_a_loop {im : Image} (hc1 : CodeAt im 0x23e4#64 sgPoolNibPart1) (hc2 : CodeAt im 0x2424#64 sgPoolNibPart2)
    (src : Nat) (hsrc_hi : src + 45 ≤ MEMORY_BYTES) :
    ∀ (S c k ptr buf dst : Nat) (s : MachineState),
      S ≤ 9 → c < 9 → k ≤ 7 → 1 ≤ k →
      nibAOk S c k ptr buf = true →
      s.pc = 0x23f4#64 →
      s.getReg .x14 = W S → s.getReg .x29 = W 9 → s.getReg .x15 = W c →
      s.getReg .x17 = W (k - 1) → s.getReg .x10 = W (src + ptr) →
      s.getReg .x30 = W buf → s.getReg .x11 = W dst →
      dst % 4 = 0 → dst + 4 * (nibA S c k ptr buf).2.2.2.length ≤ src - src % 8 →
      (∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) →
      let r := nibA S c k ptr buf
      ∃ t, Steps im s r.2.2.1 r.2.2.1 t ∧ t.pc = 0x243c#64 ∧
        RegsPreserved pnAClob s t ∧
        t.getReg .x10 = W (src + r.1) ∧ t.getReg .x30 = W r.2.1 ∧
        t.getReg .x11 = W (dst + 4 * r.2.2.2.length) ∧
        FoldGen.Wrote s t dst r.2.2.2 := by
  have hm := mem24
  intro S c k
  induction k with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ m ih =>
    intro ptr buf dst s hS hc hml _ hok hpc h14 h29 h15 h17 h10 h30 h11 hd4 hsep hread
    have h17' : s.getReg .x17 = W m := by simpa using h17
    have hcAChk : CodeAt im 0x23f4#64 pnAChkCode := code_slice hc1 4 3 (by decide) (by decide) (by decide)
    have hcANext : CodeAt im 0x2434#64 pnANextCode := code_slice hc2 4 2 (by decide) (by decide) (by decide)
    let u1 := pnAChkB.res.toState s
    have hr1 : Steps im s 3 3 u1 := symRun_sound pnAChkB hcAChk s hpc trivial
    have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_p : RegsPreserved [.x28] s u1 := SymState.regsPreserved rfl s _
    have h28_eval : u1.getReg .x28 = (W S - W c) - W m := by
      simp only [u1, Result.toState_getReg, pnAChkB.res, RegFile.get, E.eval, BinOp.eval, h14, h15, h17']
    by_cases hvalid : m + c ≤ S ∧ S - c - m < 9
    · have hok_eq : nibAOk S c (m + 1) ptr buf =
          (if buf = 0 then
            let b1 := (poolNibBytes.getD ptr 0#8).toNat
            decide (ptr < 45 ∧ 1 ≤ b1 % 16 ∧ b1 < 256) && nibAOk S c m (ptr + 1) (b1 / 16)
          else
            decide (1 ≤ buf % 16 ∧ buf < 256) && nibAOk S c m ptr (buf / 16)) := by
        simp only [nibAOk, if_pos hvalid]
      rw [hok_eq] at hok
      have h28_nat : u1.getReg .x28 = W (S - c - m) := by
        rw [h28_eval, W_sub (by omega), W_sub (by omega)]
      have hu1_pc : u1.pc = 0x2400#64 := by
        dsimp only [u1, Result.toState_pc]
        simp only [pnAChkB.res, E.eval, BinOp.eval, CmpOp.eval, h14, h15, h17', h29]
        rw [W_sub (by omega), W_sub (by omega), W_ult_iff (by omega) (by decide), decide_eq_true (by omega)]; rfl
      have hcVal : CodeAt im 0x2400#64 pnValCode := code_slice hc1 7 5 (by decide) (by decide) (by decide)
      let u2 := pnValB.res.toState u1
      have hr2 : Steps im u1 5 5 u2 := symRun_sound pnValB hcVal u1 hu1_pc trivial
      have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 _ q).trans (hu1_m q)
      have hu2_p : RegsPreserved [.x5, .x6, .x28] s u2 :=
        hu1_p.trans (SymState.regsPreserved (clob := [.x5, .x6]) rfl u1 _) (by decide) (by decide)
      have hu2_6 : u2.getReg .x6 = W (m * 65536 + (S - c - m) * 256 + c) := by
        simp only [u2, Result.toState_getReg, pnValB.res, RegFile.get, E.eval, BinOp.eval,
          (hu1_p .x17 (by decide)).trans h17', h28_nat, (hu1_p .x15 (by decide)).trans h15]
        exact nib_val_arith m (S - c - m) c (by omega) (by omega) (by omega)
      have hu2_10 : u2.getReg .x10 = W (src + ptr) := (hu2_p .x10 (by decide)).trans h10
      have hu2_30 : u2.getReg .x30 = W buf := (hu2_p .x30 (by decide)).trans h30
      set ptr1 := if buf = 0 then ptr + 1 else ptr
      set buf1 := if buf = 0 then (poolNibBytes.getD ptr 0#8).toNat else buf
      set lc   := if buf = 0 then 2 else 0
      have hbuf_step :
          ∃ u3, Steps im u2 lc lc u3 ∧ u3.pc = 0x241c#64 ∧
            RegsPreserved [.x5, .x6, .x10, .x28, .x30] s u3 ∧
            u3.getReg .x6 = W (m * 65536 + (S - c - m) * 256 + c) ∧
            u3.getReg .x10 = W (src + ptr1) ∧ u3.getReg .x30 = W buf1 ∧
            (∀ q, u3.getMem q = s.getMem q) ∧ 1 ≤ buf1 % 16 ∧ buf1 < 256 ∧ nibAOk S c m ptr1 (buf1 / 16) = true := by
        by_cases hbuf0 : buf = 0
        · simp only [ptr1, buf1, lc, if_pos hbuf0] at hok ⊢
          rw [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hptr_lt, hcnt_pos, hb1_lt⟩, hok_next⟩ := hok
          have hu2_pc : u2.pc = 0x2414#64 := by
            dsimp only [u2, Result.toState_pc]
            simp only [pnValB.res, E.eval, CmpOp.eval, (hu1_p .x30 (by decide)).trans h30, hbuf0]
            rfl
          have hfL : fetch im u2 = some (.base (.LBU .x30 .x10 0#12)) := by
            rw [CodeAt.fetch_at hc1 12 0x00054f03#32 rfl u2 hu2_pc]; rfl
          have hvL : accessValid (u2.getReg .x10 + signExtend12 0#12) 1 = true := by
            rw [hu2_10, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
            exact accessValid_of_nat (W (src + ptr)) 1 (by
              unfold W; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega)
          have hrL := Steps.of_lbu hfL hvL
          let u2a := (u2.setReg .x30 ((u2.getByte (u2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (u2.pc + 4#64)
          have hu2a_pc : u2a.pc = 0x2418#64 := by show u2.pc + 4#64 = _; rw [hu2_pc]; rfl
          have hu2a_30 : u2a.getReg .x30 = W (poolNibBytes.getD ptr 0#8).toNat := by
            simp only [u2a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x30 ≠ .x0),
              hu2_10, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
            have hgb : u2.getByte (W (src + ptr)) = poolNibBytes.getD ptr 0#8 := by
              unfold MachineState.getByte; rw [hu2_m]; exact hread ptr hptr_lt
            rw [hgb]; apply BitVec.eq_of_toNat_eq; simp [W]
          have hu2a_10 : u2a.getReg .x10 = W (src + ptr) := by
            rw [show u2a.getReg .x10 = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x10), hu2_10]
          have hfA : fetch im u2a = some (.base (.ADDI .x10 .x10 1#12)) := by
            rw [CodeAt.fetch_at hc1 13 0x00150513#32 rfl u2a hu2a_pc]; rfl
          let u3 := (u2a.setReg .x10 (u2a.getReg .x10 + 1#64)).setPC (u2a.pc + 4#64)
          have hrA : Steps im u2a 1 1 u3 := by
            have hs : ordinaryStep u2a (.base (.ADDI .x10 .x10 1#12)) = some u3 := by
              simp [u3, ordinaryStep, execInstrBr, signExtend12, memoryArgumentsValid, memAccess]
            exact Steps.step hfA hs (Steps.refl _)
          refine ⟨u3, Steps.of_eq (hrL.trans hrA) rfl rfl, by show u2a.pc + 4#64 = _; rw [hu2a_pc]; rfl, ?_, ?_, ?_, ?_, ?_, hcnt_pos, hb1_lt, hok_next⟩
          · intro r hr
            have hne10 : Reg.x10 ≠ r := fun h => hr (by simp [← h])
            have hne30 : Reg.x30 ≠ r := fun h => hr (by simp [← h])
            rw [show u3.getReg r = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ hne10,
              show u2a.getReg r = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ hne30]
            exact hu2_p r (fun h => hr (by simp at h ⊢; tauto))
          · rw [show u3.getReg .x6 = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x6),
              show u2a.getReg .x6 = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x6), hu2_6]
          · rw [show u3.getReg .x10 = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0), hu2a_10,
              show (1#64 : Word) = W 1 from rfl, W_add]
            exact congrArg W (by omega)
          · rw [show u3.getReg .x30 = _ from rfl, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x30), hu2a_30]
          · intro q; simp only [u3, u2a, MachineState.getMem_setPC, MachineState.getMem_setReg, hu2_m]
        · simp only [ptr1, buf1, lc, if_neg hbuf0] at hok ⊢
          rw [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hcnt_pos, hbuf_lt⟩, hok_next⟩ := hok
          have hu2_pc : u2.pc = 0x241c#64 := by
            dsimp only [u2, Result.toState_pc]
            simp only [pnValB.res, E.eval, CmpOp.eval, (hu1_p .x30 (by decide)).trans h30]
            rw [show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide), decide_eq_true hbuf0]; rfl
          exact ⟨u2, Steps.refl u2, hu2_pc, hu2_p.mono (by decide), hu2_6, hu2_10, hu2_30, hu2_m, hcnt_pos, hbuf_lt, hok_next⟩
      obtain ⟨u3, hr3, hu3_pc, hu3_p, hu3_6, hu3_10, hu3_30, hu3_m, hcnt_pos, hbuf1_lt, hok_next⟩ := hbuf_step
      have hcPop : CodeAt im 0x241c#64 pnPopCode := code_slice hc1 14 2 (by decide) (by decide) (by decide)
      let u4 := pnPopB.res.toState u3
      have hr4 : Steps im u3 2 2 u4 := symRun_sound pnPopB hcPop u3 hu3_pc trivial
      have hu4_m : ∀ q, u4.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u3 _ q).trans (hu3_m q)
      have hu4_p : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x30] s u4 :=
        hu3_p.trans (SymState.regsPreserved (clob := [.x7, .x30]) rfl u3 _) (by decide) (by decide)
      have hu4_7 : u4.getReg .x7 = W (buf1 % 16) := by
        simp only [u4, Result.toState_getReg, pnPopB.res, RegFile.get, E.eval, BinOp.eval, hu3_30]
        apply BitVec.eq_of_toNat_eq
        simp only [W, BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : buf1 < 2^64), Nat.mod_eq_of_lt (by omega : buf1 % 16 < 2^64)]
        rw [show 15 % 2^64 = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hu4_30 : u4.getReg .x30 = W (buf1 / 16) := by
        simp only [u4, Result.toState_getReg, pnPopB.res, RegFile.get, E.eval, BinOp.eval, hu3_30]
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 64 buf1 >>> 4).toNat = (BitVec.ofNat 64 (buf1 / 16)).toNat
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : buf1 < 2^64), Nat.mod_eq_of_lt (by omega : buf1 / 16 < 2^64),
          Nat.shiftRight_eq_div_pow]
      have hA_unfold := nibA_succ_valid (S := S) (c := c) (m := m) (ptr := ptr) (buf := buf) hvalid
      change nibA S c (m + 1) ptr buf =
        let r := nibA S c m ptr1 (buf1 / 16)
        (r.1, r.2.1, 3 + 5 + lc + 2 + 4 * (buf1 % 16) + 2 + r.2.2.1,
          List.replicate (buf1 % 16) (m * 65536 + (S - c - m) * 256 + c) ++ r.2.2.2) at hA_unfold
      rw [hA_unfold] at hsep ⊢
      dsimp only at hsep ⊢
      rw [List.length_append, List.length_replicate] at hsep
      obtain ⟨u5, hr5, hu5_pc, hu5_p, hu5_11, hu5_w⟩ :=
        pn_inner_run hc2 (buf1 % 16) dst (m * 65536 + (S - c - m) * 256 + c) u4 hcnt_pos (by omega) (by omega)
          rfl ((hu4_p .x11 (by decide)).trans h11) ((SymState.regsPreserved (clob := [.x7, .x30]) rfl u3 _ .x6 (by decide)).trans hu3_6)
          hu4_7 hd4 (by omega)
      have hu5_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x30] s u5 :=
        hu4_p.trans hu5_p (by decide) (by decide)
      let u6 := pnANextB.res.toState u5
      have hr6 : Steps im u5 2 2 u6 := symRun_sound pnANextB hcANext u5 hu5_pc trivial
      have hu6_m : ∀ q, u6.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
      have hu6_pres : RegsPreserved pnAClob s u6 :=
        hu5_pres.trans (SymState.regsPreserved (clob := [.x17]) rfl u5 _) (by unfold pnAClob; decide) (by unfold pnAClob; decide)
      have hu6_w : FoldGen.Wrote s u6 dst (List.replicate (buf1 % 16) (m * 65536 + (S - c - m) * 256 + c)) :=
        (wrote_congr_src hu5_w hu4_m).congr hu6_m
      have hu6_10 : u6.getReg .x10 = W (src + ptr1) :=
        ((SymState.regsPreserved (clob := [.x17]) rfl u5 _ .x10 (by decide)).trans (hu5_p .x10 (by decide))).trans
          ((SymState.regsPreserved (clob := [.x7, .x30]) rfl u3 _ .x10 (by decide)).trans hu3_10)
      have hu6_30 : u6.getReg .x30 = W (buf1 / 16) :=
        ((SymState.regsPreserved (clob := [.x17]) rfl u5 _ .x30 (by decide)).trans (hu5_p .x30 (by decide))).trans hu4_30
      have hu6_11 : u6.getReg .x11 = W (dst + 4 * (buf1 % 16)) :=
        (SymState.regsPreserved (clob := [.x17]) rfl u5 _ .x11 (by decide)).trans hu5_11
      have hu6_17_raw : u5.getReg .x17 = W m := (hu5_pres .x17 (by decide)).trans h17'
      have hst_one : Steps im s (3 + 5 + lc + 2 + 4 * (buf1 % 16) + 2) (3 + 5 + lc + 2 + 4 * (buf1 % 16) + 2) u6 :=
        Steps.of_eq (((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans hr6) (by omega) (by omega)
      cases m with
      | zero =>
        have hu6_pc : u6.pc = 0x243c#64 := by
          dsimp only [u6, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu6_17_raw]; rfl
        simp only [nibA, Nat.add_zero, List.append_nil, List.length_replicate]
        exact ⟨u6, hst_one, hu6_pc, hu6_pres, hu6_10, hu6_30, hu6_11, hu6_w⟩
      | succ m' =>
        have hu6_pc : u6.pc = 0x23f4#64 := by
          dsimp only [u6, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu6_17_raw]
          rw [W_sub1 (by omega) (by omega), show m' + 1 - 1 = m' by omega,
            show (0#64 : Word) = W 0 from rfl, W_slt_iff (by omega) (by decide), decide_eq_false (by omega)]
          rfl
        have hu6_17 : u6.getReg .x17 = W m' := by
          simp only [u6, Result.toState_getReg, pnANextB.res, RegFile.get, E.eval, BinOp.eval, hu6_17_raw]
          exact W_sub1 (by omega) (by omega)
        have hread6 : ∀ i < 45, u6.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
          unfold MachineState.getByte
          have ha : src - src % 8 ≤ (alignToDword (W (src + i))).toNat := by
            rw [FoldGen.align_toNat (by omega)]; omega
          rw [hu6_w.keys _ (Or.inr (by rw [List.length_replicate]; omega))]; exact hread i hi
        obtain ⟨t, hrt, htpc, htp, ht10, ht30, ht11, htw⟩ :=
          ih ptr1 (buf1 / 16) (dst + 4 * (buf1 % 16)) u6 hS hc (by omega) (by omega) hok_next hu6_pc
            ((hu6_pres .x14 (by unfold pnAClob; decide)).trans h14) ((hu6_pres .x29 (by unfold pnAClob; decide)).trans h29)
            ((hu6_pres .x15 (by unfold pnAClob; decide)).trans h15) hu6_17 hu6_10 hu6_30 hu6_11
            (by omega) (by omega) hread6
        refine ⟨t, hst_one.trans hrt, htpc, hu6_pres.trans htp (fun _ h => h) (fun _ h => h),
          ht10, ht30, ?_, ?_⟩
        · rw [List.length_append, List.length_replicate, ht11]; exact congrArg W (by omega)
        · have htw' : FoldGen.Wrote u6 t (dst + 4 * (List.replicate (buf1 % 16) ((m' + 1) * 65536 + (S - c - (m' + 1)) * 256 + c)).length) (nibA S c (m' + 1) ptr1 (buf1 / 16)).2.2.2 := by
            rw [List.length_replicate]; exact htw
          exact hu6_w.append htw' hd4 (by rw [List.length_replicate]; omega)
    · have hok_eq : nibAOk S c (m + 1) ptr buf = nibAOk S c m ptr buf := by simp only [nibAOk, if_neg hvalid]
      rw [hok_eq] at hok
      have hu1_pc : u1.pc = 0x2434#64 := by
        dsimp only [u1, Result.toState_pc]
        simp only [pnAChkB.res, E.eval, BinOp.eval, CmpOp.eval, h14, h15, h17', h29]
        by_cases hle : m + c ≤ S
        · have hge9 : 9 ≤ S - c - m := by omega
          rw [W_sub (by omega), W_sub (by omega), W_ult_iff (by omega) (by decide), decide_eq_false (by omega)]; rfl
        · have h1 : (W S - W c - W m) = W (2 ^ 64 + S - c - m) := by
            apply BitVec.eq_of_toNat_eq
            simp only [W, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          rw [h1, W_ult_iff (by omega) (by decide), decide_eq_false (by omega)]; rfl
      have hA_unfold := nibA_succ_invalid (S := S) (c := c) (m := m) (ptr := ptr) (buf := buf) hvalid
      rw [hA_unfold] at hsep ⊢
      dsimp only at hsep ⊢
      let u2 := pnANextB.res.toState u1
      have hr2 : Steps im u1 2 2 u2 := symRun_sound pnANextB hcANext u1 hu1_pc trivial
      have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 _ q).trans (hu1_m q)
      have hu2_ps : RegsPreserved [.x17, .x28] s u2 :=
        hu1_p.trans (SymState.regsPreserved (clob := [.x17]) rfl u1 _) (by decide) (by decide)
      have hu2_pres : RegsPreserved pnAClob s u2 := hu2_ps.mono (by unfold pnAClob; decide)
      have hu1_17 : u1.getReg .x17 = W m := (hu1_p .x17 (by decide)).trans h17'
      cases m with
      | zero =>
        have hu2_pc : u2.pc = 0x243c#64 := by
          dsimp only [u2, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu1_17]; rfl
        simp only [nibA, Nat.add_zero, List.length_nil, Nat.mul_zero]
        exact ⟨u2, hr1.trans hr2, hu2_pc, hu2_pres,
          (hu2_ps .x10 (by decide)).trans h10, (hu2_ps .x30 (by decide)).trans h30,
          (hu2_ps .x11 (by decide)).trans h11, (FoldGen.Wrote.nil s dst).congr hu2_m⟩
      | succ m' =>
        have hu2_pc : u2.pc = 0x23f4#64 := by
          dsimp only [u2, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu1_17]
          rw [W_sub1 (by omega) (by omega), show m' + 1 - 1 = m' by omega,
            show (0#64 : Word) = W 0 from rfl, W_slt_iff (by omega) (by decide), decide_eq_false (by omega)]
          rfl
        have hu2_17 : u2.getReg .x17 = W m' := by
          simp only [u2, Result.toState_getReg, pnANextB.res, RegFile.get, E.eval, BinOp.eval, hu1_17]
          exact W_sub1 (by omega) (by omega)
        have hread2 : ∀ i < 45, u2.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
          unfold MachineState.getByte; rw [hu2_m]; exact hread i hi
        obtain ⟨t, hrt, htpc, htp, ht10, ht30, ht11, htw⟩ :=
          ih ptr buf dst u2 hS hc (by omega) (by omega) hok hu2_pc
            ((hu2_ps .x14 (by decide)).trans h14) ((hu2_ps .x29 (by decide)).trans h29)
            ((hu2_ps .x15 (by decide)).trans h15) hu2_17
            ((hu2_ps .x10 (by decide)).trans h10) ((hu2_ps .x30 (by decide)).trans h30)
            ((hu2_ps .x11 (by decide)).trans h11) hd4 hsep hread2
        exact ⟨t, Steps.of_eq ((hr1.trans hr2).trans hrt) (by omega) (by omega), htpc,
          hu2_pres.trans htp (fun _ h => h) (fun _ h => h), ht10, ht30, ht11, wrote_congr_src htw hu2_m⟩

private theorem pn_c_loop {im : Image} (hc1 : CodeAt im 0x23e4#64 sgPoolNibPart1) (hc2 : CodeAt im 0x2424#64 sgPoolNibPart2)
    (src : Nat) (hsrc_hi : src + 45 ≤ MEMORY_BYTES) :
    ∀ (S k ptr buf dst : Nat) (s : MachineState),
      S ≤ 9 → k ≤ 9 → 1 ≤ k →
      nibCOk S k ptr buf = true →
      s.pc = 0x23f0#64 →
      s.getReg .x14 = W S → s.getReg .x29 = W 9 → s.getReg .x15 = W (9 - k) →
      s.getReg .x10 = W (src + ptr) → s.getReg .x30 = W buf → s.getReg .x11 = W dst →
      dst % 4 = 0 → dst + 4 * (nibC S k ptr buf).2.2.2.length ≤ src - src % 8 →
      (∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) →
      let r := nibC S k ptr buf
      ∃ t, Steps im s r.2.2.1 r.2.2.1 t ∧ t.pc = 0x2444#64 ∧
        RegsPreserved pnCClob s t ∧
        t.getReg .x10 = W (src + r.1) ∧ t.getReg .x30 = W r.2.1 ∧
        t.getReg .x11 = W (dst + 4 * r.2.2.2.length) ∧
        FoldGen.Wrote s t dst r.2.2.2 := by
  have hm := mem24
  intro S k
  induction k with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ m ih =>
    intro ptr buf dst s hS hml _ hok hpc h14 h29 h15 h10 h30 h11 hd4 hsep hread
    rw [nibCOk_succ, Bool.and_eq_true] at hok
    rw [nibC_succ] at hsep ⊢
    dsimp only at hsep ⊢
    obtain ⟨hokA, hokNext⟩ := hok
    have hcCL : CodeAt im 0x23f0#64 pnCLoopCode := code_slice hc1 3 1 (by decide) (by decide) (by decide)
    have hcCN : CodeAt im 0x243c#64 pnCNextCode := code_slice hc2 6 2 (by decide) (by decide) (by decide)
    let u1 := pnCLoopB.res.toState s
    have hr1 : Steps im s 1 1 u1 := symRun_sound pnCLoopB hcCL s hpc trivial
    have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_p : RegsPreserved [.x17] s u1 := SymState.regsPreserved rfl s _
    have hread1 : ∀ i < 45, u1.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
      unfold MachineState.getByte; rw [hu1_m]; exact hread i hi
    rw [List.length_append] at hsep
    obtain ⟨u2, hr2, hu2_pc, hu2_p, hu2_10, hu2_30, hu2_11, hu2_w⟩ :=
      pn_a_loop hc1 hc2 src hsrc_hi S (8 - m) 7 ptr buf dst u1 hS (by omega) (by decide) (by decide)
        hokA rfl ((hu1_p .x14 (by decide)).trans h14) ((hu1_p .x29 (by decide)).trans h29)
        (by rw [hu1_p .x15 (by decide), h15]; congr 1; omega) rfl
        ((hu1_p .x10 (by decide)).trans h10) ((hu1_p .x30 (by decide)).trans h30)
        ((hu1_p .x11 (by decide)).trans h11) hd4 (by omega) hread1
    generalize hA : nibA S (8 - m) 7 ptr buf = rA at hokNext hsep hr2 hu2_10 hu2_30 hu2_11 hu2_w ⊢
    have hu2_pres : RegsPreserved pnAClob s u2 := hu1_p.trans hu2_p (by unfold pnAClob; decide) (fun _ h => h)
    have hu2_15 : u2.getReg .x15 = W (8 - m) := by
      rw [hu2_pres .x15 (by unfold pnAClob; decide), h15]; congr 1; omega
    have hu2_29 : u2.getReg .x29 = W 9 := (hu2_pres .x29 (by unfold pnAClob; decide)).trans h29
    let u3 := pnCNextB.res.toState u2
    have hr3 : Steps im u2 2 2 u3 := symRun_sound pnCNextB hcCN u2 hu2_pc trivial
    have hu3_m : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
    have hu3_pres : RegsPreserved pnCClob s u3 :=
      hu2_pres.trans (SymState.regsPreserved (clob := [.x15]) rfl u2 _) (by unfold pnAClob pnCClob; decide) (by unfold pnCClob; decide)
    have hu3_w : FoldGen.Wrote s u3 dst rA.2.2.2 := (wrote_congr_src hu2_w hu1_m).congr hu3_m
    have hu3_10 : u3.getReg .x10 = W (src + rA.1) :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2 _ .x10 (by decide)).trans hu2_10
    have hu3_30 : u3.getReg .x30 = W rA.2.1 :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2 _ .x30 (by decide)).trans hu2_30
    have hu3_11 : u3.getReg .x11 = W (dst + 4 * rA.2.2.2.length) :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2 _ .x11 (by decide)).trans hu2_11
    cases m with
    | zero =>
      have hu3_pc : u3.pc = 0x2444#64 := by
        dsimp only [u3, Result.toState_pc]
        simp only [pnCNextB.res, E.eval, BinOp.eval, CmpOp.eval, hu2_15, hu2_29]; rfl
      simp only [nibC, Nat.add_zero, List.append_nil]
      exact ⟨u3, Steps.of_eq ((hr1.trans hr2).trans hr3) (by omega) (by omega),
        hu3_pc, hu3_pres, hu3_10, hu3_30, hu3_11, hu3_w⟩
    | succ m' =>
      have hu3_pc : u3.pc = 0x23f0#64 := by
        dsimp only [u3, Result.toState_pc]
        simp only [pnCNextB.res, E.eval, BinOp.eval, CmpOp.eval, hu2_15, hu2_29]
        rw [show (1#64 : Word) = W 1 from rfl, W_add, W_bne_iff (by omega) (by decide), decide_eq_true (by omega)]; rfl
      have hu3_15 : u3.getReg .x15 = W (9 - (m' + 1)) := by
        simp only [u3, Result.toState_getReg, pnCNextB.res, RegFile.get, E.eval, BinOp.eval, hu2_15]
        rw [show (1#64 : Word) = W 1 from rfl, W_add]; congr 1; omega
      have hread3 : ∀ i < 45, u3.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
        unfold MachineState.getByte
        have ha : src - src % 8 ≤ (alignToDword (W (src + i))).toNat := by
          rw [FoldGen.align_toNat (by omega)]; omega
        rw [hu3_w.keys _ (Or.inr (by omega))]; exact hread i hi
      obtain ⟨t, hrt, htpc, htp, ht10, ht30, ht11, htw⟩ :=
        ih rA.1 rA.2.1 (dst + 4 * rA.2.2.2.length) u3 hS (by omega) (by omega) hokNext hu3_pc
          ((hu3_pres .x14 (by unfold pnCClob; decide)).trans h14) ((hu3_pres .x29 (by unfold pnCClob; decide)).trans h29) hu3_15
          hu3_10 hu3_30 hu3_11 (by omega) (by omega) hread3
      refine ⟨t, Steps.of_eq (((hr1.trans hr2).trans hr3).trans hrt) (by omega) (by omega),
        htpc, hu3_pres.trans htp (fun _ h => h) (fun _ h => h), ht10, ht30, ?_, hu3_w.append htw hd4 (by omega)⟩
      rw [List.length_append, ht11]; exact congrArg W (by omega)

theorem sgPoolNib_run {im : Image} (hc1 : CodeAt im 0x23e4#64 sgPoolNibPart1) (hc2 : CodeAt im 0x2424#64 sgPoolNibPart2)
    {src dst : Nat} {s : MachineState} (hp : s.pc = 0x23e4#64)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst) (h30 : s.getReg .x30 = 0#64)
    (hd8 : dst % 8 = 0)
    (hsep : dst + 2048 ≤ src - src % 8 ∧ src + 45 ≤ MEMORY_BYTES)
    (hread : ∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) :
    ∃ t, Steps im s 3454 3454 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved pnAllClob s t ∧ t.getReg .x11 = W (dst + 2048) ∧
      DataAt PairedDisk.dataBytes dst t ∧ MemEqOutside [(dst, dst + 2048)] s t := by
  have hm := mem24
  obtain ⟨hspec_out, hspec_st, hok8, hok9⟩ := nib_spec_eq
  let u0 := pnInitB.res.toState s
  have hr0 : Steps im s 2 2 u0 := symRun_sound pnInitB (code_slice (sub := pnInitCode) hc1 0 2 (by decide) (by decide) (by decide)) s hp trivial
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_p : RegsPreserved [.x14, .x29] s u0 := SymState.regsPreserved rfl s _
  let u1 := pnSLoopB.res.toState u0
  have hr1 : Steps im u0 1 1 u1 := symRun_sound pnSLoopB (code_slice (sub := pnSLoopCode) hc1 2 1 (by decide) (by decide) (by decide)) u0 rfl trivial
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_p : RegsPreserved [.x14, .x15, .x29] s u1 := hu0_p.trans (SymState.regsPreserved (clob := [.x15]) rfl u0 _) (by decide) (by decide)
  have hread1 : ∀ i < 45, u1.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
    unfold MachineState.getByte; rw [hu1_m]; exact hread i hi
  have hlen8 : (nibC 8 9 0 0).2.2.2.length + (nibC 9 9 (nibC 8 9 0 0).1 (nibC 8 9 0 0).2.1).2.2.2.length = 512 := by
    rw [← List.length_append, hspec_out]; exact rleExpand_len
  obtain ⟨u2, hr2, hu2_pc, hu2_p, hu2_10, hu2_30, hu2_11, hu2_w⟩ :=
    pn_c_loop hc1 hc2 src hsep.2 8 9 0 0 dst u1 (by decide) (by decide) (by decide) hok8 rfl
      rfl rfl rfl (by rw [hu1_p .x10 (by decide), h10]; simp) ((hu1_p .x30 (by decide)).trans h30)
      ((hu1_p .x11 (by decide)).trans h11) (by omega) (by omega) hread1
  generalize hC8 : nibC 8 9 0 0 = r8 at hspec_out hspec_st hok9 hlen8 hr2 hu2_10 hu2_30 hu2_11 hu2_w
  have hu2_pres : RegsPreserved pnAllClob s u2 :=
    hu1_p.trans hu2_p (by unfold pnAllClob; decide) (by unfold pnCClob pnAllClob; decide)
  have hu2_14 : u2.getReg .x14 = W 8 := hu2_p .x14 (by unfold pnCClob; decide)
  have hu2_29 : u2.getReg .x29 = W 9 := hu2_p .x29 (by unfold pnCClob; decide)
  let u3 := pnSNextB.res.toState u2
  have hr3 : Steps im u2 2 2 u3 := symRun_sound pnSNextB (code_slice (sub := pnSNextCode) hc2 8 2 (by decide) (by decide) (by decide)) u2 hu2_pc trivial
  have hu3_m : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
  have hu3_pc : u3.pc = 0x23ec#64 := by
    dsimp only [u3, Result.toState_pc]; simp only [pnSNextB.res, E.eval, BinOp.eval, CmpOp.eval, hu2_14, hu2_29]; rfl
  have hu3_14 : u3.getReg .x14 = W 9 := by
    simp only [u3, Result.toState_getReg, pnSNextB.res, RegFile.get, E.eval, BinOp.eval, hu2_14]; rfl
  have hu3_29 : u3.getReg .x29 = W 9 := (SymState.regsPreserved (clob := [.x14]) rfl u2 _ .x29 (by decide)).trans hu2_29
  have hu3_pres : RegsPreserved pnAllClob s u3 :=
    hu2_pres.trans (SymState.regsPreserved (clob := [.x14]) rfl u2 _) (fun _ h => h) (by unfold pnAllClob; decide)
  have hu3_w : FoldGen.Wrote s u3 dst r8.2.2.2 := (wrote_congr_src hu2_w hu1_m).congr hu3_m
  let u4 := pnSLoopB.res.toState u3
  have hr4 : Steps im u3 1 1 u4 := symRun_sound pnSLoopB (code_slice (sub := pnSLoopCode) hc1 2 1 (by decide) (by decide) (by decide)) u3 hu3_pc trivial
  have hu4_m : ∀ q, u4.getMem q = u3.getMem q := SymState.memEq_of_nil rfl u3 _
  have hu4_pres : RegsPreserved pnAllClob s u4 :=
    hu3_pres.trans (SymState.regsPreserved (clob := [.x15]) rfl u3 _) (fun _ h => h) (by unfold pnAllClob; decide)
  have hu4_w : FoldGen.Wrote s u4 dst r8.2.2.2 := hu3_w.congr hu4_m
  have hread4 : ∀ i < 45, u4.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
    unfold MachineState.getByte
    have ha : src - src % 8 ≤ (alignToDword (W (src + i))).toNat := by rw [FoldGen.align_toNat (by omega)]; omega
    rw [hu4_w.keys _ (Or.inr (by omega))]; exact hread i hi
  obtain ⟨u5, hr5, hu5_pc, hu5_p, _, _, hu5_11, hu5_w⟩ :=
    pn_c_loop hc1 hc2 src hsep.2 9 9 r8.1 r8.2.1
      (dst + 4 * r8.2.2.2.length) u4 (by decide) (by decide) (by decide) hok9 rfl
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x14 (by decide)).trans hu3_14)
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x29 (by decide)).trans hu3_29) rfl
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x10 (by decide)).trans ((SymState.regsPreserved (clob := [.x14]) rfl u2 _ .x10 (by decide)).trans hu2_10))
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x30 (by decide)).trans ((SymState.regsPreserved (clob := [.x14]) rfl u2 _ .x30 (by decide)).trans hu2_30))
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x11 (by decide)).trans ((SymState.regsPreserved (clob := [.x14]) rfl u2 _ .x11 (by decide)).trans hu2_11))
      (by omega) (by omega) hread4
  generalize hC9 : nibC 9 9 r8.1 r8.2.1 = r9 at hspec_out hspec_st hlen8 hr5 hu5_11 hu5_w
  have hu5_pres : RegsPreserved pnAllClob s u5 :=
    hu4_pres.trans hu5_p (fun _ h => h) (by unfold pnCClob pnAllClob; decide)
  have hu5_14 : u5.getReg .x14 = W 9 := (hu5_p .x14 (by unfold pnCClob; decide)).trans ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x14 (by decide)).trans hu3_14)
  have hu5_29 : u5.getReg .x29 = W 9 := (hu5_p .x29 (by unfold pnCClob; decide)).trans ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x29 (by decide)).trans hu3_29)
  let u6 := pnSNextB.res.toState u5
  have hr6 : Steps im u5 2 2 u6 := symRun_sound pnSNextB (code_slice (sub := pnSNextCode) hc2 8 2 (by decide) (by decide) (by decide)) u5 hu5_pc trivial
  have hu6_m : ∀ q, u6.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  have hu6_pc : u6.pc = 0x244c#64 := by
    dsimp only [u6, Result.toState_pc]; simp only [pnSNextB.res, E.eval, BinOp.eval, CmpOp.eval, hu5_14, hu5_29]; rfl
  have hu6_pres : RegsPreserved pnAllClob s u6 :=
    hu5_pres.trans (SymState.regsPreserved (clob := [.x14]) rfl u5 _) (fun _ h => h) (by unfold pnAllClob; decide)
  have hu6_w : FoldGen.Wrote s u6 dst (rleExpand poolRleHws) := by
    rw [← hspec_out]; exact (hu4_w.append hu5_w (by omega) (by omega)).congr hu6_m
  have hfJ : fetch im u6 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc2 10 0x00008067#32 rfl u6 hu6_pc]; rfl
  have hrJ := step_jalr0 hfJ
  have hu6_1 : u6.getReg .x1 = s.getReg .x1 := hu6_pres .x1 (by unfold pnAllClob; decide)
  have hu6_11 : u6.getReg .x11 = W (dst + 2048) := by
    have h1 : u6.getReg .x11 = u5.getReg .x11 := SymState.regsPreserved (clob := [.x14]) rfl u5 _ .x11 (by decide)
    rw [h1, hu5_11]; exact congrArg W (by omega)
  refine ⟨u6.setPC (u6.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5).trans hr6 |>.trans hrJ)
      (by omega) (by omega),
    by rw [hu6_1]; rfl, hu6_pres, by rw [MachineState.getReg_setPC]; exact hu6_11, ?_, ?_⟩
  · rw [← rleExpand_bytes]
    exact FoldGen.dataAt_of_cells (t := u6.setPC _) (fun g hg => hu6_w.cells g hg) hd8 (by rw [rleExpand_len]; omega)
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact hu6_w.keys q (by rw [rleExpand_len]; omega)

private abbrev scatInitCode : List (BitVec 32) := scatterCode.take 2
private abbrev scatAddCode  : List (BitVec 32) := (scatterCode.drop 3).take 1
private abbrev scatTailCode : List (BitVec 32) := (scatterCode.drop 6).take 2
shrincs_block scatInitBlk := symRun {} scatInitCode 0x3180#64 2
shrincs_block scatAddBlk  := symRun {} scatAddCode  0x318c#64 1
shrincs_block scatTailBlk := symRun {} scatTailCode 0x3198#64 2

private theorem scatter_loop {im : Image} (hc : CodeAt im 0x3180#64 scatterCode) :
    ∀ (rem M pos k Mf : Nat) (s : MachineState), k + rem = 310 → 0 < rem → pos < 4896 →
      scatterRun rem M pos k = some Mf →
      s.pc = 0x3188#64 → s.getReg .x5 = W (0xff2970 + 1680 + pos) →
      s.getReg .x10 = W 0xfffcc5 → s.getReg .x11 = W (0xff2970 + 5430 + k) →
      s.getReg .x12 = W (0xff2970 + 5740) → Lz.BytesAt s 0xff2970 54928 M →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧ t.pc = 0x31a0#64 ∧
        t.getReg .x10 = W 0xfffcc5 ∧ Lz.BytesAt t 0xff2970 54928 Mf ∧
        MemEqOutside [(0xff2970, 0x1000000)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro M pos k Mf s hsum _ hpos hrun hpc hx5 hx10 hx11 hx12 hb
    rw [scatterRun] at hrun
    split at hrun
    · rename_i hpos'
      set delta := Lz.byteOf M (5120 + k)
      set pos' := pos + delta
      set val := Lz.byteOf M (5430 + k)
      have ha1 : s.getReg .x11 + signExtend12 3786#12 = W (0xff2970 + (5120 + k)) := by
        rw [hx11, W, W, show 0xff2970 + 5430 + k = (0xff2970 + (5120 + k)) + 310 by omega,
          ← bv_ofNat_add, BitVec.add_assoc, show (310#64 : Word) + signExtend12 3786#12 = 0#64 from rfl, BitVec.add_zero]
      have hv1 : accessValid (s.getReg .x11 + signExtend12 3786#12) 1 = true := by
        rw [ha1]; exact accessValid_of_nat _ 1 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
      have hd1 : decodeInstruction 0xeca5c303#32 = some (.base (.LBU .x6 .x11 3786#12)) := rfl
      have hst1 := Steps.of_lbu ((CodeAt.fetch_at hc 2 0xeca5c303#32 rfl s (hpc.trans (by decide))).trans hd1) hv1
      rw [ha1, hb (5120 + k) (by omega), Lz.zext8 (Lz.byteOf_lt M _)] at hst1
      let u1 := (s.setReg .x6 (W delta)).setPC (s.pc + 4#64)
      have hu1_pc : u1.pc = 0x318c#64 := by change s.pc + 4#64 = 0x318c#64; rw [hpc]; decide
      have hu1_5 : u1.getReg .x5 = W (0xff2970 + 1680 + pos) := hx5
      have hu1_6 : u1.getReg .x6 = W delta := rfl
      have hu1_10 : u1.getReg .x10 = W 0xfffcc5 := hx10
      have hu1_11 : u1.getReg .x11 = W (0xff2970 + 5430 + k) := hx11
      have hu1_12 : u1.getReg .x12 = W (0xff2970 + 5740) := hx12
      have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun _ => rfl
      let u2 := scatAddBlk.res.toState u1
      have hst2 : Steps im u1 1 1 u2 := symRun_sound scatAddBlk (code_slice hc 3 1 (by decide) (by decide) (by decide)) u1 hu1_pc trivial
      have hu2_pc : u2.pc = 0x3190#64 := rfl
      have hu2_5 : u2.getReg .x5 = W (0xff2970 + 1680 + pos') := by
        simp only [u2, Result.toState_getReg, scatAddBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_6]
        rw [W, W, W, bv_ofNat_add, show 0xff2970 + 1680 + pos + delta = 0xff2970 + 1680 + pos' by omega]
      have ru2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
      have hu2_m : ∀ q, u2.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1 _ q).trans (hu1_m q)
      have hu2_11 : u2.getReg .x11 = W (0xff2970 + (5430 + k)) := by
        rw [(ru2 .x11 (by decide)).trans hu1_11, Nat.add_assoc]
      have hst3 := Lz.lbu_step hc 4 (w := 0x0005c303#32) (rd := .x6) (rs := .x11) rfl rfl (hu2_pc.trans (by decide)) (B := 0xff2970) (n := 54928) (M := M) (i := 5430 + k) (by decide) (hb.congr hu2_m) (by omega) hu2_11
      let u3 := (u2.setReg .x6 (W val)).setPC (u2.pc + 4#64)
      have hu3_pc : u3.pc = 0x3194#64 := by change u2.pc + 4#64 = 0x3194#64; rw [hu2_pc]; decide
      have hu3_5 : u3.getReg .x5 = W (0xff2970 + 1680 + pos') := hu2_5
      have hu3_6 : u3.getReg .x6 = W val := rfl
      have hu3_10 : u3.getReg .x10 = W 0xfffcc5 := (ru2 .x10 (by decide)).trans hu1_10
      have hu3_11 : u3.getReg .x11 = W (0xff2970 + 5430 + k) := (ru2 .x11 (by decide)).trans hu1_11
      have hu3_12 : u3.getReg .x12 = W (0xff2970 + 5740) := (ru2 .x12 (by decide)).trans hu1_12
      have hu3_m : ∀ q, u3.getMem q = s.getMem q := fun q => hu2_m q
      have ha4 : u3.getReg .x5 + signExtend12 2416#12 = W (0xff2970 + pos') := by
        rw [hu3_5, W, W, show 0xff2970 + 1680 + pos' = (0xff2970 + pos') + 1680 by omega,
          ← bv_ofNat_add, BitVec.add_assoc, show (1680#64 : Word) + signExtend12 2416#12 = 0#64 from rfl, BitVec.add_zero]
      have hv4 : accessValid (u3.getReg .x5 + signExtend12 2416#12) 1 = true := by
        rw [ha4]; exact accessValid_of_nat _ 1 (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
      have hd4 : decodeInstruction 0x96628823#32 = some (.base (.SB .x5 .x6 2416#12)) := rfl
      have hst4 := Steps.of_sb ((CodeAt.fetch_at hc 5 0x96628823#32 rfl u3 (hu3_pc.trans (by decide))).trans hd4) hv4
      rw [ha4, hu3_6, Lz.trunc8] at hst4
      let u4 := (u3.setByte (W (0xff2970 + pos')) (BitVec.ofNat 8 val)).setPC (u3.pc + 4#64)
      have hu4_pc : u4.pc = 0x3198#64 := by change u3.pc + 4#64 = 0x3198#64; rw [hu3_pc]; decide
      have hu4_5 : u4.getReg .x5 = W (0xff2970 + 1680 + pos') := hu3_5
      have hu4_10 : u4.getReg .x10 = W 0xfffcc5 := hu3_10
      have hu4_11 : u4.getReg .x11 = W (0xff2970 + 5430 + k) := hu3_11
      have hu4_12 : u4.getReg .x12 = W (0xff2970 + 5740) := hu3_12
      have hu4_b : Lz.BytesAt u4 0xff2970 54928 (Lz.setB M pos' val) :=
        ((hb.congr hu3_m).store (by decide) (by omega) (Lz.byteOf_lt M _)).congr (fun _ => MachineState.getMem_setPC)
      have hu4_out : MemEqOutside [(0xff2970, 0x1000000)] s u4 := fun q hq => by
        have hq' : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_singleton.mpr rfl)
        exact (MachineState.getMem_setPC).trans ((Lz.setByte_outside u3 (B := 0xff2970) (n := 54928) (by decide) (by decide) (by omega) _ q (by omega)).trans (hu3_m q))
      let u5 := scatTailBlk.res.toState u4
      have hst5 : Steps im u4 2 2 u5 := symRun_sound scatTailBlk (code_slice hc 6 2 (by decide) (by decide) (by decide)) u4 hu4_pc trivial
      have ru5 : RegsPreserved [.x11] u4 u5 := SymState.regsPreserved rfl u4 _
      have hu5_m : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 _
      have hu5_11 : u5.getReg .x11 = W (0xff2970 + 5430 + (k + 1)) := by
        simp only [u5, Result.toState_getReg, scatTailBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_11]
        rw [W, W, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show 0xff2970 + 5430 + k + 1 = 0xff2970 + 5430 + (k + 1) by omega]
      have hst15 : Steps im s 6 6 u5 := ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
      have hu5_b : Lz.BytesAt u5 0xff2970 54928 (Lz.setB M pos' val) := hu4_b.congr hu5_m
      have hu5_out : MemEqOutside [(0xff2970, 0x1000000)] s u5 := fun q hq => (hu5_m q).trans (hu4_out q hq)
      cases rem' with
      | zero =>
        rw [scatterRun] at hrun; cases hrun
        have hk309 : k = 309 := by omega
        have hu5_pc : u5.pc = 0x31a0#64 := by
          simp only [u5, Result.toState_pc, scatTailBlk.res, E.eval, CmpOp.eval, BinOp.eval, hu4_11, hu4_12, hk309]; decide
        exact ⟨u5, hst15, hu5_pc, (ru5 .x10 (by decide)).trans hu4_10, hu5_b, hu5_out⟩
      | succ rem'' =>
        have hu5_pc : u5.pc = 0x3188#64 := by
          simp only [u5, Result.toState_pc, scatTailBlk.res, E.eval, CmpOp.eval, BinOp.eval, hu4_11, hu4_12]
          have hne : (W (0xff2970 + 5430 + k) + 1#64 != W (0xff2970 + 5740)) = true := by
            change (!(W (0xff2970 + 5430 + k) + 1#64 == W (0xff2970 + 5740))) = true
            rw [Bool.not_eq_true', beq_eq_false_iff_ne, W, W, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            intro heq; have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
          rw [if_pos hne]
        obtain ⟨t, hstR, ht_pc, ht_10, ht_b, ht_out⟩ :=
          ih (Lz.setB M pos' val) pos' (k + 1) Mf u5 (by omega) (by omega) hpos' hrun hu5_pc
            ((ru5 .x5 (by decide)).trans hu4_5) ((ru5 .x10 (by decide)).trans hu4_10)
            hu5_11 ((ru5 .x12 (by decide)).trans hu4_12) hu5_b
        exact ⟨t, Steps.of_eq (hst15.trans hstR) (by omega) (by omega), ht_pc, ht_10, ht_b,
          fun q hq => (ht_out q hq).trans (hu5_out q hq)⟩
    · cases hrun

private theorem scatter_run {im : Image} (hc : CodeAt im 0x3180#64 scatterCode) (s : MachineState)
    (hpc : s.pc = 0x3180#64) (hx10 : s.getReg .x10 = W 0xfffcc5)
    (hx11 : s.getReg .x11 = W 0xff3fdc) (hx12 : s.getReg .x12 = W 0xff3fdc)
    (hb : Lz.BytesAt s 0xff2970 54928 signMid0Nat) :
    ∃ t, Steps im s 1863 1863 t ∧ t.pc = 0x1ff4#64 ∧ t.getReg .x10 = W 0xfffcc5 ∧
      Lz.BytesAt t 0xff2970 54928 signMid1Nat ∧ MemEqOutside [(0xff2970, 0x1000000)] s t := by
  let u0 := scatInitBlk.res.toState s
  have hst0 : Steps im s 2 2 u0 := symRun_sound scatInitBlk (code_slice hc 0 2 (by decide) (by decide) (by decide)) s hpc trivial
  have hu0_pc : u0.pc = 0x3188#64 := rfl
  have hu0_5 : u0.getReg .x5 = W (0xff2970 + 1680 + 0) := rfl
  have hu0_11 : u0.getReg .x11 = W (0xff2970 + 5430 + 0) := by
    simp only [u0, Result.toState_getReg, scatInitBlk.res, RegFile.get, E.eval, BinOp.eval, hx11]; decide
  have ru0 : RegsPreserved [.x5, .x11] s u0 := SymState.regsPreserved rfl s _
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, hst1, hu1_pc, hu1_10, hu1_b, hu1_out⟩ :=
    scatter_loop hc 310 signMid0Nat 0 0 signMid1Nat u0 rfl (by decide) (by decide) signScatter_run
      hu0_pc hu0_5 ((ru0 .x10 (by decide)).trans hx10) hu0_11 ((ru0 .x12 (by decide)).trans hx12) (hb.congr hu0_m)
  have hfJ : fetch im u1 = some (.base (.JAL .x0 2092628#21)) := by
    rw [CodeAt.fetch_at hc 8 0xe55fe06f#32 rfl u1 hu1_pc]; rfl
  have hj := step_jal hfJ
  refine ⟨_, Steps.of_eq ((hst0.trans hst1).trans hj) (by decide) (by decide),
    jal_pc_eq 0x31a0#64 hu1_pc (by decide), (jal_getReg_ne (by decide)).trans hu1_10,
    hu1_b.congr (fun _ => jal_getMem), fun q hq => (jal_getMem).trans ((hu1_out q hq).trans (hu0_m q))⟩

private abbrev sgEntryCode : List (BitVec 32) := [signBootEntry]
private abbrev slz1aCode   : List (BitVec 32) := signLzGlue1PartA.take 3
private abbrev slz1bCode   : List (BitVec 32) := signLzGlue1PartB.take 2
private abbrev slz2Code    : List (BitVec 32) := signLzGlue2Code.take 2
private abbrev srt0Code    : List (BitVec 32) := signRtGlueCode.take 4
private abbrev srt1Code    : List (BitVec 32) := (signRtGlueCode.drop 5).take 2
private abbrev sfg0Code    : List (BitVec 32) := signFoldGlue1Code.take 8
private abbrev sfg1Code    : List (BitVec 32) := signFoldGlue2Code.take 2
private abbrev sm0Code     : List (BitVec 32) := signMainCode.take 4
private abbrev sm1Code     : List (BitVec 32) := (signMainCode.drop 5).take 2
private abbrev sm2Code     : List (BitVec 32) := (signMainCode.drop 9).take 1
shrincs_block sgEntryBlk := symRun {} sgEntryCode  0x1000#64 1
shrincs_block slz1aBlk   := symRun {} slz1aCode    0x2450#64 3
shrincs_block slz1bBlk   := symRun {} slz1bCode    0x2548#64 2
shrincs_block slz2Blk    := symRun {} slz2Code     0x5074#64 2
shrincs_block srt0Blk    := symRun {} srt0Code     0x5080#64 4
shrincs_block srt1Blk    := symRun {} srt1Code     0x5094#64 2
shrincs_block sfg0Blk    := symRun {} sfg0Code     0x15dc#64 8
shrincs_block sfg1Blk    := symRun {} sfg1Code     0x24e0#64 2
shrincs_block sm0Blk     := symRun {} sm0Code      0x4ecc#64 4
shrincs_block sm1Blk     := symRun {} sm1Code      0x4ee0#64 2
shrincs_block sm2Blk     := symRun {} sm2Code      0x4ef0#64 1
shrincs_block sgExitBlk  := symRun {} signExitCode 0x4c84#64 3
theorem signBoot_core {im : Image}
    (hcE : CodeAt im 0x1000#64 sgEntryCode)
    (hcFold : CodeAt im 0x156c#64 FoldGen.tabCode)
    (hcS3 : CodeAt im 0x15dc#64 signFoldGlue1Code)
    (hcS2 : CodeAt im 0x4e68#64 s2SlotCode)
    (hcLz : CodeAt im 0x50a4#64 (Lz.SgC.lzLoopCode ++ LzSg.retCode))
    (hcRowExt : CodeAt im 0x1f90#64 hole2DpExtCode)
    (hcCopy : CodeAt im 0x20d0#64 copyWordsCode)
    (hcChain : CodeAt im 0x24f0#64 dpChainCode)
    (hcLZ1B : CodeAt im 0x2548#64 signLzGlue1PartB)
    (hcBuild : CodeAt im 0x1b50#64 buildAllDpCode)
    (hcFG2 : CodeAt im 0x24e0#64 signFoldGlue2Code)
    (hcRTCode : CodeAt im 0x2288#64 rtCode)
    (hcPN : CodeAt im 0x23e4#64 pnExitCode)
    (hcEX : CodeAt im 0x4c84#64 signExitCode)
    (hcRBExt : RbCodeAt im)
    (hcScat : CodeAt im 0x3180#64 scatterCode)
    {pre : List Byte} (hpre_len : pre.length = 4896)
    (hpre_match : Lz.bytesMatch pre signPreNat 0 = true)
    {s : MachineState} (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = W signDiskBase)
    (hdisk : DataAt signDisk signDiskBase s)
    (hzero : ∀ a : Word, 0xfd6000 ≤ a.toNat → (a.toNat < signDiskBase ∨ signDiskBase + 1314 ≤ a.toNat) → s.getMem a = 0#64) :
    ∃ t m y, m ≤ 282000 ∧ y ≤ 325000 ∧ Steps im s m y t ∧
      t.pc = 0x1604#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DataAt ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t ∧
      (∀ i < 154, t.getMem (W (0xfd6000 + 8 * i)) = rtw i) ∧
      MemEqOutside [(0xfd6000, 0x1000000)] s t := by
  have hm := mem24
  have hcLoop : CodeAt im 0x50a4#64 Lz.SgC.lzLoopCode := code_slice hcLz 0 26 (by decide) (by decide) (by decide)
  have hcRet : CodeAt im 0x510c#64 LzSg.retCode := code_slice hcLz 26 1 (by decide) (by decide) (by decide)
  have hcRow : CodeAt im 0x1f90#64 dpRow25 := code_slice hcRowExt 0 25 (by decide) (by decide) (by decide)
  have hcRF : CodeAt im 0x1ff4#64 rfCode := code_slice hcRowExt 25 30 (by decide) (by decide) (by decide)
  have hcRbI : CodeAt im 0x206c#64 rbInitCode := code_slice hcRowExt 55 2 (by decide) (by decide) (by decide)
  have hcRfJ : CodeAt im 0x2074#64 [0x19c0206f#32] := code_slice hcRowExt 57 1 (by decide) (by decide) (by decide)
  have hcRKT : CodeAt im 0x2078#64 RankBoot.vsgTail := code_slice hcRowExt 58 21 (by decide) (by decide) (by decide)
  have hcRKJ : CodeAt im 0x20cc#64 [0x3b90206f#32] := code_slice hcRowExt 79 1 (by decide) (by decide) (by decide)
  have hcRB : CodeAt im 0x4210#64 rbCode := hcRBExt.ext
  have hcRbJ : CodeAt im 0x4ba0#64 [0x4d40006f#32] := code_slice hcRBExt.holes.holeB1 9 1 (by decide) (by decide) (by decide)
  have hcPN1 : CodeAt im 0x23e4#64 sgPoolNibPart1 := code_slice hcPN 0 16 (by decide) (by decide) (by decide)
  have hcPN2 : CodeAt im 0x2424#64 sgPoolNibPart2 := code_slice hcPN 16 11 (by decide) (by decide) (by decide)
  have hcLZ1A : CodeAt im 0x2450#64 signLzGlue1PartA := code_slice hcPN 27 4 (by decide) (by decide) (by decide)
  have hcSM : CodeAt im 0x4ecc#64 signMainCode := code_slice hcS2 25 11 (by decide) (by decide) (by decide)
  have hcRKH : CodeAt im 0x4ef8#64 RankBoot.vsgHead := code_slice hcS2 36 94 (by decide) (by decide) (by decide)
  have hcRKB : CodeAt im 0x5070#64 [0x808fd06f#32] := code_slice hcS2 130 1 (by decide) (by decide) (by decide)
  have hcLZ2 : CodeAt im 0x5074#64 signLzGlue2Code := code_slice hcS2 131 3 (by decide) (by decide) (by decide)
  have hcRTG : CodeAt im 0x5080#64 signRtGlueCode := code_slice hcS2 134 9 (by decide) (by decide) (by decide)
  let u0 := sgEntryBlk.res.toState s
  have hrE : Steps im s 1 1 u0 := symRun_sound sgEntryBlk hcE s hpc trivial
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_2 : u0.getReg .x2 = W signDiskBase := (SymState.regsPreserved (clob := []) rfl s _ .x2 (by simp)).trans hsp
  let u1a := slz1aBlk.res.toState u0
  have hrL1a : Steps im u0 3 3 u1a := symRun_sound slz1aBlk (code_slice hcLZ1A 0 3 (by decide) (by decide) (by decide)) u0 rfl trivial
  have hu1a_m : ∀ q, u1a.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1a_10 : u1a.getReg .x10 = W 0xfffad0 := by
    simp only [u1a, Result.toState_getReg, slz1aBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_2]
  have hu1a_11 : u1a.getReg .x11 = W 0xff3c90 := rfl
  have hfL1a : fetch im u1a = some (.base (.JAL .x0 236#21)) := by
    rw [CodeAt.fetch_at hcLZ1A 3 0x0ec0006f#32 rfl u1a rfl]; rfl
  have hjL1a := step_jal hfL1a
  let u1b := (u1a.setReg .x0 (u1a.pc + 4#64)).setPC (u1a.pc + signExtend21 236#21)
  have hu1b_pc : u1b.pc = 0x2548#64 := jal_pc_eq 0x245c#64 rfl (by decide)
  let u1 := slz1bBlk.res.toState u1b
  have hrL1b : Steps im u1b 2 2 u1 := symRun_sound slz1bBlk (code_slice hcLZ1B 0 2 (by decide) (by decide) (by decide)) u1b hu1b_pc trivial
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u1b _ q).trans ((jal_getMem).trans (hu1a_m q))
  have hu1_10 : u1.getReg .x10 = W 0xfffad0 := (SymState.regsPreserved (clob := [.x12]) rfl u1b _ .x10 (by decide)).trans ((jal_getReg_ne (by decide)).trans hu1a_10)
  have hu1_11 : u1.getReg .x11 = W 0xff3c90 := (SymState.regsPreserved (clob := [.x12]) rfl u1b _ .x11 (by decide)).trans ((jal_getReg_ne (by decide)).trans hu1a_11)
  have hfL1 : fetch im u1 = some (.base (.JAL .x2 11092#21)) := by
    rw [CodeAt.fetch_at hcLZ1B 2 0x3550216f#32 rfl u1 rfl]; rfl
  have hjL1 := step_jal hfL1
  let v1 := (u1.setReg .x2 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 11092#21)
  have hdisk_pad : DataAt (Lz.natBytes 1328 signDiskNat) signDiskBase s := by
    have hweq : ∀ i < 165, bytesToWordLE (((Lz.natBytes 1328 signDiskNat).drop (8 * i)).take 8) =
        bytesToWordLE (((Lz.natBytes 1314 signDiskNat).drop (8 * i)).take 8) := by decide +kernel
    have hw165 : bytesToWordLE (((Lz.natBytes 1328 signDiskNat).drop (8 * 165)).take 8) = 0#64 := by decide +kernel
    intro i hi
    have hi166 : i < 166 := by rw [Lz.natBytes_length] at hi; omega
    by_cases h165 : i < 165
    · rw [hweq i h165]; exact hdisk i (by rw [signDisk_len]; omega)
    · have hi_eq : i = 165 := by omega
      subst hi_eq; rw [hw165]
      exact hzero _ (by decide) (Or.inr (by decide))
  have hb0 : Lz.BytesAt v1 0xff2970 54928 (signDiskNat <<< (8 * 53600)) :=
    Lz.BytesAt.init (B := 0xff2970) (n := 54928) (k := 53600) (c := 1328) (N := signDiskNat)
      (by decide) (by decide) (by decide) (lt_trans signDiskNat_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
      (fun i hi => (jal_getMem).trans ((hu1_m _).trans (hdisk_pad i hi)))
      (fun a lo hi hor => (jal_getMem).trans ((hu1_m a).trans (hzero a (by omega) (Or.inl (by rcases hor with h | h <;> [exact h; omega])))))
  obtain ⟨t1, j1, hj1, hrL1, ht1_pc, ht1_2, ht1_10, ht1_11, ht1_12, ht1_b, ht1_m⟩ :=
    Lz.SgC.loop_runER hcLoop (B := 0xff2970) (n := 54928) (e := 5740) (by decide) (by decide) (by decide)
      5740 _ 53600 4896 _ _ v1 (by decide) (by decide) signLz1_runR
      (jal_pc_eq 0x2550#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hu1_10)
      (by rw [jal_getReg_ne (by decide)]; exact hu1_11) (by rw [jal_getReg_ne (by decide)]; rfl) hb0
  obtain ⟨r1, hrR1, hr1_pc, hr1_10, hr1_11, hr1_12, hr1_m⟩ := signLz_ret hcRet t1 ht1_pc (a := 0x2554#64)
    (ht1_2.trans (by rw [jal_getReg_eq (by decide), show u1.pc = 0x2550#64 from rfl]; decide)) (by decide)
  have hr1_10' : r1.getReg .x10 = W 0xfffcc5 := hr1_10.trans ht1_10
  have hfL1J : fetch im r1 = some (.base (.JAL .x0 3116#21)) := by
    rw [CodeAt.fetch_at hcLZ1B 3 0x42d0006f#32 rfl r1 hr1_pc]; rfl
  have hjL1J := step_jal hfL1J
  let r1s := (r1.setReg .x0 (r1.pc + 4#64)).setPC (r1.pc + signExtend21 3116#21)
  obtain ⟨r1', hrScat, hr1'_pc, hr1'_10, hr1'_b, hr1'_m⟩ :=
    scatter_run hcScat r1s (jal_pc_eq 0x2554#64 hr1_pc (by decide))
      ((jal_getReg_ne (by decide)).trans hr1_10')
      ((jal_getReg_ne (by decide)).trans (hr1_11.trans ht1_11))
      ((jal_getReg_ne (by decide)).trans (hr1_12.trans ht1_12))
      (ht1_b.congr (fun q => (jal_getMem).trans (hr1_m q)))
  obtain ⟨tRf, kRf, cRf, hrRf, hkRf, hcRf, htRf_pc, htRf_10, htRf_b, htRf_m⟩ :=
    rf_run hcRF r1' hr1'_pc hr1'_b signMid1_fSparse
  have hrRbI : Steps im tRf 2 2 (rbInitBlk.res.toState tRf) := symRun_sound rbInitBlk hcRbI tRf htRf_pc trivial
  let tRfI := rbInitBlk.res.toState tRf
  have htRfI_m : ∀ q, tRfI.getMem q = tRf.getMem q := SymState.memEq_of_nil rfl tRf _
  have htRfI_10 : tRfI.getReg .x10 = tRf.getReg .x10 := SymState.regsPreserved (clob := [.x5]) rfl tRf _ .x10 (by decide)
  have htRfI_5 : tRfI.getReg .x5 = W 0xff2970 := rfl
  have hfRfJ : fetch im tRfI = some (.base (.JAL .x0 8604#21)) := by
    rw [CodeAt.fetch_at hcRfJ 0 0x19c0206f#32 rfl tRfI rfl]; rfl
  have hjRfJ := step_jal hfRfJ
  let tRf' := (tRfI.setReg .x0 (tRfI.pc + 4#64)).setPC (tRfI.pc + signExtend21 8604#21)
  have htRf'_pc : tRf'.pc = 0x4210#64 := jal_pc_eq 0x2074#64 rfl (by decide)
  have htRf'_5 : tRf'.getReg .x5 = W 0xff2970 := (jal_getReg_ne (by decide)).trans htRfI_5
  have htRf_b' : Lz.BytesAt tRf' 0xff2970 54928 signMid2Nat := htRf_b.congr (fun q => (jal_getMem).trans (htRfI_m q))
  obtain ⟨tRb, kRb, cRb, hrRb, hkRb, hcRb, htRb_pc, htRb_10, htRb_b, htRb_m⟩ :=
    rb_run hcRB hcRBExt.holes tRf' htRf'_pc htRf'_5 htRf_b' signMid2_bSparse
  have htRb_10' : tRb.getReg .x10 = W 0xfffcc5 := htRb_10.trans ((jal_getReg_ne (by decide)).trans (htRfI_10.trans (htRf_10.trans hr1'_10)))
  have htRb_b' : Lz.BytesAt tRb 0xff2970 54928 signMid3Nat := htRb_b
  have hfRbJ : fetch im tRb = some (.base (.JAL .x0 1236#21)) := by
    rw [CodeAt.fetch_at hcRbJ 0 0x4d40006f#32 rfl tRb htRb_pc]; rfl
  have hjRbJ := step_jal hfRbJ
  let tRb' := (tRb.setReg .x0 (tRb.pc + 4#64)).setPC (tRb.pc + signExtend21 1236#21)
  have htRb'_pc : tRb'.pc = 0x5074#64 := jal_pc_eq 0x4ba0#64 htRb_pc (by decide)
  have htRb'_10 : tRb'.getReg .x10 = W 0xfffcc5 := (jal_getReg_ne (by decide)).trans htRb_10'
  let u2 := slz2Blk.res.toState tRb'
  have hrL2p : Steps im tRb' 2 2 u2 := symRun_sound slz2Blk (code_slice hcLZ2 0 2 (by decide) (by decide) (by decide)) tRb' htRb'_pc trivial
  have hu2_m : ∀ q, u2.getMem q = tRb.getMem q := fun q => (SymState.memEq_of_nil rfl tRb' _ q).trans jal_getMem
  have hu2_10 : u2.getReg .x10 = W 0xfffcc5 := (SymState.regsPreserved (clob := [.x11, .x12]) rfl tRb' _ .x10 (by decide)).trans htRb'_10
  have hu2_11 : u2.getReg .x11 = W 0xfffc70 := by
    simp only [u2, Result.toState_getReg, slz2Blk.res, RegFile.get, E.eval, BinOp.eval, htRb'_10]; decide
  have hu2_12 : u2.getReg .x12 = W 0xfffff0 := by
    simp only [u2, Result.toState_getReg, slz2Blk.res, RegFile.get, E.eval, BinOp.eval, htRb'_10]; decide
  have hfL2 : fetch im u2 = some (.base (.JAL .x2 40#21)) := by
    rw [CodeAt.fetch_at hcLZ2 2 0x0280016f#32 rfl u2 rfl]; rfl
  have hjL2 := step_jal hfL2
  let v2 := (u2.setReg .x2 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 40#21)
  obtain ⟨t2, j2, hj2, hrL2, ht2_pc, ht2_2, _, ht2_b, ht2_m⟩ :=
    Lz.SgC.loop_runE hcLoop (B := 0xff2970) (n := 54928) (e := 54912) (by decide) (by decide) (by decide)
      54912 _ 54101 54016 _ v2 (by decide) (by decide) signLz2_run
      (jal_pc_eq 0x507c#64 rfl (by decide)) (by rw [jal_getReg_ne (by decide)]; exact hu2_10)
      (by rw [jal_getReg_ne (by decide)]; exact hu2_11) (by rw [jal_getReg_ne (by decide)]; exact hu2_12)
      (htRb_b'.congr (fun q => (jal_getMem).trans (hu2_m q)))
  obtain ⟨r2, hrR2, hr2_pc, _, _, _, hr2_m⟩ := signLz_ret hcRet t2 ht2_pc (a := 0x5080#64)
    (ht2_2.trans (by rw [jal_getReg_eq (by decide), show u2.pc = 0x507c#64 from rfl]; decide)) (by decide)
  have hr2_raw_m_s : MemEqOutside [(0xff2970, 0x1000000)] s r2 := fun q hq => by
    have hq' : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_singleton.mpr rfl)
    exact (hr2_m q).trans ((ht2_m q hq).trans ((jal_getMem).trans ((hu2_m q).trans
      ((htRb_m q (by simp; omega)).trans ((jal_getMem).trans ((htRfI_m q).trans ((htRf_m q (by simp; omega)).trans ((hr1'_m q hq).trans ((jal_getMem).trans
        ((hr1_m q).trans ((ht1_m q hq).trans ((jal_getMem).trans (hu1_m q)))))))))))))
  let uRt := srt0Blk.res.toState r2
  have hrRTp : Steps im r2 4 4 uRt := symRun_sound srt0Blk (code_slice hcRTG 0 4 (by decide) (by decide) (by decide)) r2 hr2_pc trivial
  have huRt_m : ∀ q, uRt.getMem q = r2.getMem q := SymState.memEq_of_nil rfl r2 _
  have hfRT : fetch im uRt = some (.base (.JAL .x2 2085368#21)) := by
    rw [CodeAt.fetch_at hcRTG 4 0x9f8fd16f#32 rfl uRt rfl]; rfl
  have hjRT := step_jal hfRT
  let vRt := (uRt.setReg .x2 (uRt.pc + 4#64)).setPC (uRt.pc + signExtend21 2085368#21)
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
      (Or.inl (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold signDiskBase; omega))
  obtain ⟨rRt, hrRT, hrRt_pc, hrRt_10, hrRt_11, hrRt_rt, hrRt_m⟩ :=
    rt_run hcRTCode vRt (jal_pc_eq 0x5090#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_eq (by decide), show uRt.pc = 0x5090#64 from rfl]; decide)
      hvRt_win hvRt_hz
  let uCp := srt1Blk.res.toState rRt
  have hrCPp : Steps im rRt 2 2 uCp := symRun_sound srt1Blk (code_slice hcRTG 5 2 (by decide) (by decide) (by decide)) rRt hrRt_pc trivial
  have huCp_m : ∀ q, uCp.getMem q = rRt.getMem q := SymState.memEq_of_nil rfl rRt _
  have huCp_10 : uCp.getReg .x10 = W 0xff3d40 := by
    simp only [uCp, Result.toState_getReg, srt1Blk.res, RegFile.get, E.eval, BinOp.eval, hrRt_10]; decide
  have huCp_11 : uCp.getReg .x11 = W 0xfd64a0 := by
    simp only [uCp, Result.toState_getReg, srt1Blk.res, RegFile.get, E.eval, BinOp.eval, hrRt_11]
  have huCp_5 : uCp.getReg .x5 = W 6 := rfl
  have hfCP : fetch im uCp = some (.base (.JAL .x1 2084916#21)) := by
    rw [CodeAt.fetch_at hcRTG 7 0x834fd0ef#32 rfl uCp rfl]; rfl
  have hjCP := step_jal hfCP
  let vCp := (uCp.setReg .x1 (uCp.pc + 4#64)).setPC (uCp.pc + signExtend21 2084916#21)
  obtain ⟨rCp, hrCP, hrCp_pc, _, _, hrCp_cp, hrCp_m⟩ :=
    copyWords_run hcCopy (src := 0xff3d40) (dst := 0xfd64a0) (n := 6) (s := vCp)
      (jal_pc_eq 0x509c#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact huCp_10)
      (by rw [jal_getReg_ne (by decide)]; exact huCp_11)
      (by rw [jal_getReg_ne (by decide)]; exact huCp_5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hrCp_pc' : rCp.pc = 0x50a0#64 := jal_ret_eq hrCp_pc (by decide) 0x509c#64 rfl (by decide)
  have hfL2J : fetch im rCp = some (.base (.JAL .x0 2082108#21)) := by
    rw [CodeAt.fetch_at hcRTG 8 0xd3cfc06f#32 rfl rCp hrCp_pc']; rfl
  have hjL2J := step_jal hfL2J
  let r2' := (rCp.setReg .x0 (rCp.pc + 4#64)).setPC (rCp.pc + signExtend21 2082108#21)
  have hr2'_pc : r2'.pc = 0x15dc#64 := jal_pc_eq 0x50a0#64 hrCp_pc' (by decide)
  have hr2'_m_r2 : MemEqOutside [(0xfd6000, 0xfd64d0)] r2 r2' := fun q hq => by
    have hq' : q.toNat < 0xfd6000 ∨ 0xfd64d0 ≤ q.toNat := hq _ (List.mem_singleton.mpr rfl)
    exact (jal_getMem).trans ((hrCp_m q (by simp; omega)).trans ((jal_getMem).trans
      ((huCp_m q).trans ((hrRt_m q (by simp; omega)).trans (hvRt_m q)))))
  have hr2_b : Lz.BytesAt r2' 0xff2970 54928 signEndNat := by
    intro i hi
    have hq : r2'.getMem (W (0xff2970 + 8 * (i / 8))) = t2.getMem (W (0xff2970 + 8 * (i / 8))) := by
      have ha : (W (0xff2970 + 8 * (i / 8))).toNat = 0xff2970 + 8 * (i / 8) := bv_ofNat_toNat_of_lt (by omega)
      exact (hr2'_m_r2 _ (by simp [ha]; omega)).trans (hr2_m _)
    rw [Lz.getByte_of_word _ (by decide) i (by omega), hq, ← Lz.getByte_of_word _ (by decide) i (by omega)]
    exact ht2_b i hi
  have hr2_m_s : MemEqOutside [(0xfd6000, 0xfd64d0), (0xff2970, 0x1000000)] s r2' := fun q hq => by
    have hq1 : q.toNat < 0xfd6000 ∨ 0xfd64d0 ≤ q.toNat := hq (0xfd6000, 0xfd64d0) (by simp)
    have hq2 : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat := hq (0xff2970, 0x1000000) (by simp)
    exact (hr2'_m_r2 q (by simp [hq1])).trans (hr2_raw_m_s q (by simp [hq2]))
  have hr2'_rt : ∀ i < 154, r2'.getMem (W (0xfd6000 + 8 * i)) = rtw i := fun i hi => by
    have ha : (W (0xfd6000 + 8 * i)).toNat = 0xfd6000 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    by_cases h148 : i < 148
    · rw [jal_getMem, hrCp_m _ (by simp [ha]; omega), jal_getMem, huCp_m]
      exact hrRt_rt i h148
    · have hge : 148 ≤ i := by omega
      have hidx : i - 148 < 6 := by omega
      rw [jal_getMem, show 0xfd6000 + 8 * i = 0xfd64a0 + 8 * (i - 148) by omega,
        hrCp_cp (i - 148) hidx, jal_getMem, huCp_m,
        hrRt_m _ (by simp only [W, List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hvRt_m, hr2_m,
        show 0xff3d40 + 8 * (i - 148) = 0xff2970 + (5072 + 8 * (i - 148)) by omega,
        bword_of_bytes ht2_b (by decide) (5072 + 8 * (i - 148)) (by omega) (by omega) (by decide)]
      simpa only [show 148 + (i - 148) = i by omega] using signEnd_rad48 (i - 148) hidx
  have hr2_pre : DataAt pre 0xff2970 r2' := by
    have hm_end : Lz.bytesMatch pre signEndNat 0 = true := by
      rw [← bytesMatch_mod_eq (k := 4896) 0 (by omega), signEnd_pre_eq]; exact hpre_match
    exact hr2_b.dataAt_le (by decide) (by decide) (by decide) (by decide) hpre_len hm_end
  have hr2_vf : DataAt vfDiskPackedNib 0xfffc70 r2' := by
    have hsuf := hr2_b.suffix 54016 (by decide)
    exact hsuf.dataAt_le (by decide) (by decide) (by decide) (by decide) vfDiskPackedNib_len
      (by rw [← bytesMatch_mod_eq (k := 896) 0 (by rw [vfDiskPackedNib_len]), signEnd_vfdisk]; exact vfDiskNib_match)
  have hr2_z4a38 : r2'.getMem (W 0xff4a38) = 0#64 := by
    have hsuf := hr2_b.suffix 8392 (by decide)
    have hd : DataAt (List.replicate 8 (0#8)) 0xff4a38 r2' :=
      hsuf.dataAt_le (by decide) (by decide) (by decide) (by decide) List.length_replicate signEnd_zero_4a38
    simpa [bytesToWordLE] using hd 0 (by decide)
  obtain ⟨hmeta, hlc, hdr, hsg⟩ := vfDiskNib_slices hr2_vf
  let f0 := sfg0Blk.res.toState r2'
  have hrFG0 : Steps im r2' 8 8 f0 := symRun_sound sfg0Blk (code_slice hcS3 0 8 (by decide) (by decide) (by decide)) r2' hr2'_pc trivial
  have hf0_m : ∀ q, f0.getMem q = r2'.getMem q := SymState.memEq_of_nil rfl r2' _
  have hfF1 : fetch im f0 = some (.base (.JAL .x1 2097008#21)) := by
    rw [CodeAt.fetch_at hcS3 8 0xf71ff0ef#32 rfl f0 rfl]; rfl
  have hjF1 := step_jal hfF1
  let vF1 := (f0.setReg .x1 (f0.pc + 4#64)).setPC (f0.pc + signExtend21 2097008#21)
  have hdesc1 : ∀ i < 9, (vF1.getHalfword (W (0xfffcc0 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have h1 : vF1.getHalfword (W (0xfffcc0 + 2 * i)) = r2'.getHalfword (W (0xfffcc0 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hf0_m]
    rw [h1, half_of_dataAt hdr (by decide) (by rw [descAndNibBytes_len]; decide) i (by rw [descAndNibBytes_len]; omega),
      descOdd_halves i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGen.tab_run hcFold (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffcc0) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF1 (jal_pc_eq 0x15fc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x1600#64 := jal_ret_eq hsF1_pc (by decide) 0x15fc#64 rfl (by decide)
  have hfF1J : fetch im sF1 = some (.base (.JAL .x0 3808#21)) := by
    rw [CodeAt.fetch_at hcS3 9 0x6e10006f#32 rfl sF1 hsF1_pc']; rfl
  have hjF1J := step_jal hfF1J
  let sF1' := (sF1.setReg .x0 (sF1.pc + 4#64)).setPC (sF1.pc + signExtend21 3808#21)
  have hsF1'_pc : sF1'.pc = 0x24e0#64 := jal_pc_eq 0x1600#64 hsF1_pc' (by decide)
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
  have hfF2 : fetch im f1 = some (.base (.JAL .x1 2093188#21)) := by
    rw [CodeAt.fetch_at hcFG2 2 0x884ff0ef#32 rfl f1 rfl]; rfl
  have hjF2 := step_jal hfF2
  let vF2 := (f1.setReg .x1 (f1.pc + 4#64)).setPC (f1.pc + signExtend21 2093188#21)
  have hdesc2 : ∀ i < 9, (vF2.getHalfword (W (0xfffcd2 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have h2 : vF2.getHalfword (W (0xfffcd2 + 2 * i)) = r2'.getHalfword (W (0xfffcd2 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hf1_m, hsF1_m _ (by simp; rw [align_toNat (by omega)]; omega)]
    rw [h2, show 0xfffcd2 + 2 * i = 0xfffcc0 + 2 * (9 + i) by omega,
      half_of_dataAt hdr (by decide) (by rw [descAndNibBytes_len]; decide) (9 + i) (by rw [descAndNibBytes_len]; omega),
      descEven_halves i hi]
  have hf1_2 : f1.getReg .x2 = sF1'.getReg .x2 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  have hf1_10 : f1.getReg .x10 = sF1'.getReg .x10 := by
    simp only [f1, SymState.toState_getReg, sfg1Blk.res, RegFile.get, E.eval]; rfl
  obtain ⟨sF, hrF2, hsF_pc, hsF2_w, _, hsF2_2, _⟩ :=
    FoldGen.tab_run hcFold (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffcd2) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      vF2 (jal_pc_eq 0x24e8#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide), hf1_2, jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide), hf1_10, jal_getReg_ne (by decide)]; exact hsF1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF_pc' : sF.pc = 0x24ec#64 := jal_ret_eq hsF_pc (by decide) 0x24e8#64 rfl (by decide)
  have hfF2J : fetch im sF = some (.base (.JAL .x0 10720#21)) := by
    rw [CodeAt.fetch_at hcFG2 3 0x1e10206f#32 rfl sF hsF_pc']; rfl
  have hjF2J := step_jal hfF2J
  let sF' := (sF.setReg .x0 (sF.pc + 4#64)).setPC (sF.pc + signExtend21 10720#21)
  have hsF'_pc : sF'.pc = 0x4ecc#64 := jal_pc_eq 0x24ec#64 hsF_pc' (by decide)
  have hsF'_2 : sF'.getReg .x2 = W 0xfffce4 := (jal_getReg_ne (by decide)).trans hsF2_2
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
  have hrM0 : Steps im sF' 4 4 m0 := symRun_sound sm0Blk (code_slice hcSM 0 4 (by decide) (by decide) (by decide)) sF' hsF'_pc trivial
  have hm0_m : ∀ q, m0.getMem q = sF'.getMem q := SymState.memEq_of_nil rfl sF' _
  have hm0_2 : m0.getReg .x2 = W 0xfffce4 := (SymState.regsPreserved (clob := [.x10, .x11, .x30]) rfl sF' _ .x2 (by decide)).trans hsF'_2
  have hm0_10 : m0.getReg .x10 = W 0xfffce4 := by
    simp only [m0, Result.toState_getReg, sm0Blk.res, RegFile.get, E.eval, BinOp.eval, hsF'_2]
  have hm0_30 : m0.getReg .x30 = W 0 := rfl
  have hfM0 : fetch im m0 = some (.base (.JAL .x1 2086152#21)) := by
    rw [CodeAt.fetch_at hcSM 4 0xd08fd0ef#32 rfl m0 rfl]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (m0.setReg .x1 (m0.pc + 4#64)).setPC (m0.pc + signExtend21 2086152#21)
  have hnib_bs : ∀ i < 45, vM0.getByte (W (0xfffce4 + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
    have hm_eq : vM0.getByte (W (0xfffce4 + i)) = r2'.getByte (W (0xfffce4 + i)) := by
      unfold MachineState.getByte
      have ha_lo : 0xfffce0 ≤ (alignToDword (W (0xfffce4 + i))).toNat := by
        rw [align_toNat (by omega)]; omega
      rw [jal_getMem, hm0_m, hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xfffce4 + i = 0xfffcc0 + (36 + i) by omega,
      byte_of_dataAt hdr (by decide) (by rw [descAndNibBytes_len]; decide) (36 + i) (by rw [descAndNibBytes_len]; omega),
      sgPoolNib_bytes i hi]
  obtain ⟨sM1, hrM1, hsM1_pc, hsM1_pres, hsM1_11, hsM1_data, hsM1_m⟩ :=
    sgPoolNib_run hcPN1 hcPN2 (src := 0xfffce4) (dst := 0xfe9cc0) (s := vM0)
      (jal_pc_eq 0x4edc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm0_10)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact hm0_30)
      (by decide) (by decide) hnib_bs
  have hsM1_pc' : sM1.pc = 0x4ee0#64 := jal_ret_eq hsM1_pc (by decide) 0x4edc#64 rfl (by decide)
  have hsM1_2 : sM1.getReg .x2 = W 0xfffce4 := (hsM1_pres .x2 (by unfold pnAllClob; decide)).trans ((jal_getReg_ne (by decide)).trans hm0_2)
  let m1 := sm1Blk.res.toState sM1
  have hrM1a : Steps im sM1 2 2 m1 := symRun_sound sm1Blk (code_slice hcSM 5 2 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hm1_2 : m1.getReg .x2 = W 0xfffce4 := (SymState.regsPreserved (clob := [.x5, .x10]) rfl sM1 _ .x2 (by decide)).trans hsM1_2
  have hm1_10 : m1.getReg .x10 = W 0xfffc70 := by
    simp only [m1, Result.toState_getReg, sm1Blk.res, RegFile.get, E.eval, BinOp.eval, hsM1_2]; decide
  have hm1_11 : m1.getReg .x11 = W 0xfea4c0 := (SymState.regsPreserved (clob := [.x5, .x10]) rfl sM1 _ .x11 (by decide)).trans hsM1_11
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 2085352#21)) := by
    rw [CodeAt.fetch_at hcSM 7 0x9e8fd0ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 2085352#21)
  obtain ⟨sM2, hrM2, hsM2_pc, hsM2_pres, _, hsM2_cp, hsM2_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc70) (dst := 0xfea4c0) (n := 4) (s := vM1)
      (jal_pc_eq 0x4ee8#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm1_10)
      (by rw [jal_getReg_ne (by decide)]; exact hm1_11)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM2_pc' : sM2.pc = 0x4eec#64 := jal_ret_eq hsM2_pc (by decide) 0x4ee8#64 rfl (by decide)
  have hsM2_2 : sM2.getReg .x2 = W 0xfffce4 := (hsM2_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hm1_2)
  have hsM2_meta : DataAt PairedDisk.metadata 0xfea4c0 sM2 :=
    dataAt_copy_eq (s := r2') hmeta rfl (fun i hi =>
      (hsM2_cp i hi).trans ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega))))))))
  have hfM2 : fetch im sM2 = some (.base (.JAL .x0 2083940#21)) := by
    rw [CodeAt.fetch_at hcSM 8 0xc65fc06f#32 rfl sM2 hsM2_pc']; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (sM2.setReg .x0 (sM2.pc + 4#64)).setPC (sM2.pc + signExtend21 2083940#21)
  obtain ⟨sM3, hrM3, hsM3_pc, hsM3_2, hsM3_10, hsM3_11, hsM3_tabs, hsM3_blk, hsM3_m⟩ :=
    buildAllDp_run hcRow hcCopy hcChain hcBuild (s := vM2)
      (jal_pc_eq 0x4eec#64 hsM2_pc' (by decide)) ((jal_getReg_ne (by decide)).trans hsM2_2)
  let m2 := sm2Blk.res.toState sM3
  have hrM3a : Steps im sM3 1 1 m2 := symRun_sound sm2Blk (code_slice hcSM 9 1 (by decide) (by decide) (by decide)) sM3 hsM3_pc trivial
  have hm2_m : ∀ q, m2.getMem q = sM3.getMem q := SymState.memEq_of_nil rfl sM3 _
  have hm2_2 : m2.getReg .x2 = W 0xfffce4 := (SymState.regsPreserved (clob := [.x5]) rfl sM3 _ .x2 (by decide)).trans hsM3_2
  have hm2_10 : m2.getReg .x10 = W 0xfffc90 := (SymState.regsPreserved (clob := [.x5]) rfl sM3 _ .x10 (by decide)).trans hsM3_10
  have hm2_11 : m2.getReg .x11 = W 0xff2568 := (SymState.regsPreserved (clob := [.x5]) rfl sM3 _ .x11 (by decide)).trans hsM3_11
  have hfM3 : fetch im m2 = some (.base (.JAL .x1 2085340#21)) := by
    rw [CodeAt.fetch_at hcSM 10 0x9dcfd0ef#32 rfl m2 rfl]; rfl
  have hjM3 := step_jal hfM3
  let vM3 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 2085340#21)
  obtain ⟨sM4, hrM4, hsM4_pc, hsM4_pres, _, hsM4_cp, hsM4_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc90) (dst := 0xff2568) (n := 6) (s := vM3)
      (jal_pc_eq 0x4ef4#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hm2_10)
      (by rw [jal_getReg_ne (by decide)]; exact hm2_11)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM4_pc' : sM4.pc = 0x4ef8#64 := jal_ret_eq hsM4_pc (by decide) 0x4ef4#64 rfl (by decide)
  have hsM4_2 : sM4.getReg .x2 = W 0xfffce4 := (hsM4_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hm2_2)
  have hsM4_m_r2 : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] r2' sM4 := by
    intro q hq
    have hq1 : q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat := hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2 : q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat := hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM4_m q (by simp; omega)).trans ((jal_getMem).trans ((hm2_m q).trans
      ((hsM3_m q (by simp; omega)).trans ((jal_getMem).trans ((hsM2_m q (by simp; omega)).trans
        ((jal_getMem).trans ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans
          ((jal_getMem).trans ((hm0_m q).trans (hsF_m q (by simp; omega))))))))))))
  have hsM4_pool : DataAt PairedDisk.pool 0xfe9cc0 sM4 := by
    have hdB : DataAt PairedDisk.dataBytes 0xfe9cc0 sM4 :=
      keep_data hsM1_data (fun a _ hi =>
        (hsM4_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
          ((hsM3_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans ((jal_getMem).trans
            ((hsM2_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans ((jal_getMem).trans (hm1_m a))))))))
        (by rw [PairedDisk.dataBytes_length]; decide)
    have hmt : DataAt PairedDisk.metadata 0xfea4c0 sM4 :=
      keep_data hsM2_meta (fun a _ hi =>
        (hsM4_m a (by rw [pd_meta_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
          ((hsM3_m a (by rw [pd_meta_len] at hi; simp; omega)).trans (jal_getMem))))) (by decide)
    have hblk : DataAt PairedDisk.block 0xfea4e0 sM4 :=
      keep_data hsM3_blk (fun a _ hi =>
        (hsM4_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans ((jal_getMem).trans (hm2_m a)))
        (by rw [PairedDisk.block_len]; decide)
    have htabs : DataAt PairedDisk.tables 0xfea4c0 sM4 := joinData hmt hblk (by decide) (by decide)
    have hlc4 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM4 :=
      dataAt_copy_eq (s := r2') hlc rfl (fun i hi =>
        (hsM4_cp i hi).trans ((jal_getMem).trans ((hm2_m _).trans ((hsM3_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
          ((jal_getMem).trans ((hsM2_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans ((jal_getMem).trans
            ((hm1_m _).trans ((hsM1_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans
              ((jal_getMem).trans ((hm0_m _).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega)))))))))))))
    have hz984 : DataAt (List.replicate 984 (0#8)) 0xff2598 sM4 :=
      dataAt_zeros (by decide) (fun i hi =>
        (hsM4_m_r2 _ (by simp; omega)).trans
          ((hr2_m_s _ (by simp; omega)).trans
            (hzero _ (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (Or.inl (by rw [W, bv_ofNat_toNat_of_lt (by omega)]; unfold signDiskBase; omega)))))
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
    keep_data hsF_folds (fun a _ hi =>
      (hsM4_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
        ((hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
          ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
            ((hm1_m a).trans ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans
              ((jal_getMem).trans (hm0_m a)))))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM4_tabs : DataAt DpBoot.tables 0xff4a40 sM4 :=
    keep_data hsM3_tabs (fun a _ hi => (hsM4_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans ((jal_getMem).trans (hm2_m a)))
      (by rw [DpBoot.table_bytes]; decide)
  have hsM4_sg : DataAt RankBoot.vsgCompactPad 0xfffd18 sM4 :=
    keep_data hsg (fun a lo _ => hsM4_m_r2 a (by simp; omega)) (by rw [RankBoot.vsgCompactPad_len]; decide)
  have hsM4_zero : ∀ a : Word, a.toNat % 8 = 0 → 0xffcf80 ≤ a.toNat → a.toNat < 0xfff7c0 → sM4.getMem a = 0#64 := fun a ha8 hlo hhi => by
    rw [hsM4_m_r2 a (by simp; omega)]
    have ha_eq : a = W (0xff2970 + (a.toNat - 0xff2970)) := BitVec.eq_of_toNat_eq (by
      rw [W, bv_ofNat_toNat_of_lt (by omega)]; omega)
    rw [ha_eq, bword_of_bytes hr2_b (by decide) (a.toNat - 0xff2970) (by omega) (by omega) (by decide),
      show a.toNat - 0xff2970 = 42512 + (a.toNat - 0xffcf80) by omega,
      Nat.mul_add, Nat.shiftRight_add, bshift_mod (signEndNat >>> (8 * 42512)) 10304 (a.toNat - 0xffcf80) (by omega),
      show (2 ^ (8 * 10304) : Nat) = 1 <<< (8 * 10304) from by rw [Nat.shiftLeft_eq, Nat.one_mul],
      signEnd_zero_rank, Nat.zero_shiftRight]; rfl
  have hJ_sg : ∀ u : MachineState, u.pc = 0x4ef8#64 + 376#64 → Steps im u 1 1 (u.setPC 0x2078#64) := by
    intro u hu
    have hu' : u.pc = 0x5070#64 := hu.trans (by decide)
    have hf : fetch im u = some (.base (.JAL .x0 2084872#21)) := by
      rw [CodeAt.fetch_at hcRKB 0 0x808fd06f#32 rfl u hu']; rfl
    have hst := step_jal hf
    rwa [show u.setReg .x0 (u.pc + 4#64) = u from rfl, hu',
      show (0x5070#64 : Word) + signExtend21 2084872#21 = 0x2078#64 by decide] at hst
  obtain ⟨sR, stR, hstR_le, hrR, hsR_pc, hsR_tail, hsR_m⟩ :=
    RankBoot.vsg_install_split hcRKH hJ_sg hcRKT hsM4_pc' hsM4_2 hsM4_zero hsM4_sg
  have hsR_pc' : sR.pc = 0x20cc#64 := by rw [hsR_pc]; decide
  have hfRJ : fetch im sR = some (.base (.JAL .x0 11192#21)) := by
    rw [CodeAt.fetch_at hcRKJ 0 0x3b90206f#32 rfl sR hsR_pc']; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 11192#21)
  have hsR'_pc : sR'.pc = 0x4c84#64 := jal_pc_eq 0x20cc#64 hsR_pc' (by decide)
  let t := sgExitBlk.res.toState sR'
  have hrEX : Steps im sR' 3 3 t := symRun_sound sgExitBlk hcEX sR' hsR'_pc trivial
  have ht_m : ∀ q, t.getMem q = sR.getMem q := fun q => (SymState.memEq_of_nil rfl sR' _ q).trans jal_getMem
  have ht_m_sM4 : MemEqOutside [(0xffcf70, 0x1000000)] sM4 t := fun q hq => (ht_m q).trans (hsR_m q hq)
  have ht_rt : ∀ i < 154, t.getMem (W (0xfd6000 + 8 * i)) = rtw i := fun i hi => by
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
  have hchain := hrE |>.trans hrL1a |>.trans hjL1a |>.trans hrL1b |>.trans hjL1 |>.trans hrL1 |>.trans hrR1 |>.trans hjL1J |>.trans hrScat
    |>.trans hrRf |>.trans hrRbI |>.trans hjRfJ |>.trans hrRb |>.trans hjRbJ |>.trans hrL2p |>.trans hjL2 |>.trans hrL2 |>.trans hrR2 |>.trans hrRTp |>.trans hjRT |>.trans hrRT |>.trans hrCPp |>.trans hjCP |>.trans hrCP |>.trans hjL2J |>.trans hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hjF1J
    |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2 |>.trans hjF2J |>.trans hrM0 |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
    |>.trans hjM1 |>.trans hrM2 |>.trans hjM2 |>.trans hrM3 |>.trans hrM3a |>.trans hjM3 |>.trans hrM4
    |>.trans hrR |>.trans hjRJ |>.trans hrEX
  have hfs1 : FoldGen.tabSteps 43 = 5386 := by decide
  have hfs2 : FoldGen.tabSteps 54 = 6772 := by decide
  have hfc1 : FoldGen.tabCycles 43 = 7654 := by decide
  have hfc2 : FoldGen.tabCycles 54 = 9634 := by decide
  have ht_pad : t.getMem (W 0xfe9cb8) = 0#64 :=
    (ht_m_sM4 (W 0xfe9cb8) (by decide)).trans ((hsM4_m_r2 (W 0xfe9cb8) (by decide)).trans
      ((hr2_m_s (W 0xfe9cb8) (by decide)).trans (hzero (W 0xfe9cb8) (by decide) (by decide))))
  refine ⟨t, _, _, ?_, ?_, hchain, rfl, rfl, ht_pad, ht_suf, ht_rt, ht_m_s⟩
  · rw [hfs1, hfs2]; omega
  · rw [hfc1, hfc2]; omega
end ShrincsGolfCandidate.S2769.Machine.BootPack
