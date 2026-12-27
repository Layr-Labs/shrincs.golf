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

def vfFoldGlueCode2 : List (BitVec 32) := [0x32210113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0x4b4000ef#32, 0x00450513#32, 0x03500613#32, 0x00600693#32, 0x4a4000ef#32, 0xa98ff06f#32]
def vfMainCode2 : List (BitVec 32) := [0xc30ff0ef#32, 0xfdf10513#32, 0x00fea5b7#32, 0xcc058593#32, 0x00000f13#32, 0xa25ff0ef#32, 0xcba10513#32, 0x00400293#32, 0xc10ff0ef#32]
def vfExitCode2 : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x919ff06f#32]
def dpRowVf : List (BitVec 32) := [0x00058813#32, 0x00050293#32, 0x00050313#32, 0x00000393#32, 0x00361893#32, 0x01158e33#32, 0x0002be83#32, 0x01d383b3#32, 0x0075b023#32, 0x00828293#32, 0x00858593#32, 0xffc596e3#32, 0x00369e13#32, 0x01c80e33#32, 0x05c58663#32, 0x0002be83#32, 0x00033f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0x00858593#32, 0x03c58663#32, 0x0082be83#32, 0x00833f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0x01028293#32, 0x01030313#32, 0x00858593#32, 0xfdc592e3#32, 0x0080006f#32, 0x00830313#32, 0x04f6f863#32, 0x40d702b3#32, 0x00329293#32, 0x005502b3#32, 0x01158fb3#32, 0x00379e13#32, 0x01c80e33#32, 0x00800513#32, 0x01f59663#32, 0x01128333#32, 0xff800513#32, 0x0002be83#32, 0x00033f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0xff828293#32, 0x00a30333#32, 0x00858593#32, 0xfdc59ae3#32, 0x00080513#32, 0x00078693#32, 0x00c70733#32, 0xfff70713#32, 0x00008067#32]
def dpChainCode2 : List (BitVec 32) := [
  0x00008993#32, 0x00360293#32, 0x0012d293#32, 0x00100a13#32, 0x0145b023#32, 0x00858593#32, 0xfff28293#32, 0xfe029ae3#32,
  0x00058513#32, 0x0145b023#32, 0x00858593#32, 0x001a0a13#32, 0xff467ae3#32, 0x00060693#32, 0xfff60713#32, 0x00171713#32,
  0x014707b3#32, 0x0017d793#32, 0x21c000ef#32, 0xfff90913#32, 0xfe0918e3#32, 0x00098067#32]
def bdpH0 : List (BitVec 32) := [0x00850593#32, 0x02b00613#32, 0x00800913#32, 0x0780006f#32]
def bdpH1 : List (BitVec 32) := [0x220010ef#32, 0x18f00793#32, 0x47c010ef#32, 0x3600006f#32]
def bdpH2 : List (BitVec 32) := [0x00ff6537#32, 0x22850513#32, 0x02a00613#32, 0x7110006f#32]
def bdpEnd3 : List (BitVec 32) := [0x0be00693#32, 0x17a00713#32, 0x0d200793#32]
def buildAllDpTailBlock : List (BitVec 32) := [0x00ff9537#32, 0xe3050513#32, 0x3c100293#32, 0x8adfe06f#32]
def buildAllDpMid : List (BitVec 32) := [0x1f0000ef#32, 0x18f00793#32, 0x1e8000ef#32, 0x03600613#32, 0x00700913#32, 0xf79ff0ef#32, 0xbf9ff06f#32]
def buildAllDpH1 : List (BitVec 32) := [
  0x1bc00793#32, 0x5dc000ef#32, 0x03500613#32, 0x5d4000ef#32, 0x00fea5b7#32, 0x4e058593#32, 0x00700913#32, 0x360000ef#32,
  0x1b700793#32, 0x5bc000ef#32, 0xe61ff06f#32]
def buildAllDpH4 : List (BitVec 32) := [
  0x1c100793#32, 0x754000ef#32, 0x5440006f#32]
def buildAllDpH2 : List (BitVec 32) := [0x3b1000ef#32, 0x95858513#32, 0x0d500693#32, 0x1a800713#32, 0x18c00793#32, 0x141010ef#32, 0x0ef00293#32, 0x3a80106f#32]
def buildAllDpTail2 : List (BitVec 32) := [0xfecff0ef#32, 0x1c100793#32, 0x588000ef#32, 0xcda10513#32, 0x00600293#32, 0x3a80006f#32]

def poolNibBytes : List Byte := [
  0x57#8, 0x44#8, 0x55#8, 0x98#8, 0x66#8, 0x66#8, 0x66#8, 0x78#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x86#8, 0x66#8, 0x76#8, 0xa8#8, 0x56#8, 0x55#8, 0x75#8, 0x6a#8, 0x44#8, 0x44#8, 0x75#8, 0x57#8, 0x44#8, 0x44#8, 0x66#8, 0x44#8, 0x44#8, 0x65#8, 0x44#8, 0x54#8, 0x46#8, 0x64#8, 0x57#8, 0x76#8, 0x07#8]
theorem poolNibBytes_len : poolNibBytes.length = 45 := rfl
def poolNibPart1 : List (BitVec 32) := [0x00800713#32, 0x00900e93#32, 0x00000793#32, 0x00600893#32, 0x40f70e33#32, 0x411e0e33#32, 0x07de7ee3#32, 0x01089313#32, 0x008e1293#32, 0x00536333#32, 0x00f36333#32, 0x000f1663#32, 0x00054f03#32, 0x00150513#32, 0x00ff7393#32, 0x004f5f13#32, 0x0450006f#32]
def poolNibTail7 : List (BitVec 32) := [0x0065a023#32, 0x00458593#32, 0xfff38393#32, 0xfe039ae3#32, 0xfff88893#32, 0xf608dc63#32, 0xe75ff06f#32]
def poolNibMid4 : List (BitVec 32) := [0x00178793#32, 0x8fd79ce3#32, 0x00170713#32, 0x3380006f#32]
def poolNibEnd2 : List (BitVec 32) := [0xdbd70a63#32, 0x00008067#32]
def tailBytes2 : List Byte := poolNibBytes ++ foldDescBytes
theorem tailBytes2_len : tailBytes2.length = 81 := by
  rw [tailBytes2, List.length_append, poolNibBytes_len, foldDescBytes_len]

def vsgAndTail2 : List Byte := RankVf.vsgCompact ++ tailBytes2
theorem vsgAndTail2_len : vsgAndTail2.length = 806 := by
  rw [vsgAndTail2, List.length_append, RankVf.vsgCompact_len, tailBytes2_len]

def vfDiskPacked2 : List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++ vsgAndTail2

theorem vfDiskPacked2_len : vfDiskPacked2.length = 886 := by
  rw [vfDiskPacked2, List.length_append, List.length_append, List.length_append,
    vsgAndTail2_len]; rfl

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

private abbrev dpVfInitCode    : List (BitVec 32) := dpRowVf.take 6
private abbrev dpVfP1Code      : List (BitVec 32) := (dpRowVf.drop 6).take 6
private abbrev dpVfM2Code      : List (BitVec 32) := (dpRowVf.drop 12).take 3
private abbrev dpVfP2H1Code    : List (BitVec 32) := (dpRowVf.drop 15).take 7
private abbrev dpVfP2H2Code    : List (BitVec 32) := (dpRowVf.drop 22).take 9
private abbrev dpVfP2EvenCode  : List (BitVec 32) := (dpRowVf.drop 31).take 1
private abbrev dpVfP2OddCode   : List (BitVec 32) := (dpRowVf.drop 32).take 1
private abbrev dpVfEndChkCode  : List (BitVec 32) := (dpRowVf.drop 33).take 1
private abbrev dpVfP34InitCode : List (BitVec 32) := (dpRowVf.drop 34).take 7
private abbrev dpVfFlipChkCode : List (BitVec 32) := (dpRowVf.drop 41).take 1
private abbrev dpVfFlipCode    : List (BitVec 32) := (dpRowVf.drop 42).take 2
private abbrev dpVfP34BodyCode : List (BitVec 32) := (dpRowVf.drop 44).take 9
private abbrev dpVfRetCode     : List (BitVec 32) := (dpRowVf.drop 53).take 4
shrincs_block dpVfInitBlk    := symRun {} dpVfInitCode    0x1000#64 6
shrincs_block dpVfP1Blk      := symRun {} dpVfP1Code      0x1000#64 6
shrincs_block dpVfM2Blk      := symRun {} dpVfM2Code      0x1000#64 3
shrincs_block dpVfP2H1Blk    := symRun {} dpVfP2H1Code    0x1000#64 7
shrincs_block dpVfP2H2Blk    := symRun {} dpVfP2H2Code    0x1000#64 9
shrincs_block dpVfP2EvenBlk  := symRun {} dpVfP2EvenCode  0x1000#64 1
shrincs_block dpVfP2OddBlk   := symRun {} dpVfP2OddCode   0x1000#64 1
shrincs_block dpVfEndChkBlk  := symRun {} dpVfEndChkCode  0x1000#64 1
shrincs_block dpVfP34InitBlk := symRun {} dpVfP34InitCode 0x1000#64 7
shrincs_block dpVfFlipChkBlk := symRun {} dpVfFlipChkCode 0x1000#64 1
shrincs_block dpVfFlipBlk    := symRun {} dpVfFlipCode    0x1000#64 2
shrincs_block dpVfP34BodyBlk := symRun {} dpVfP34BodyCode 0x1000#64 9
shrincs_block dpVfRetBlk     := symRun {} dpVfRetCode     0x1000#64 4

private def dpVfBodyClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x16, .x17, .x28, .x29, .x30, .x31]
def dpVfP2Cost (n : Nat) : Nat :=
  if n = 0 then 0 else 16 * (n / 2) + if n % 2 = 0 then 1 else 8
def dpRowVfCost (W L S : Nat) : Nat :=
  let n2 := L - W
  let c2 := 3 + dpVfP2Cost n2 + 1
  let c34 := if S ≤ L then 0 else 7 + 10 * (S - L) + (if W + L < S then 2 else 0)
  6 + 6 * W + c2 + c34 + 5

private theorem dpVf_p1_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 24) dpVfP1Code)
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
    let p1 := dpVfP1Blk.res.pc.eval s + ((pc + W 24) - 0x1000#64)
    let u := dpVfP1Blk.res.st.toState s p1
    have hrun : Steps im s 6 6 u := symRun_reloc dpVfP1Blk rfl hc s hpc (by
      simp only [Result.obligs, dpVfP1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : s.getReg .x7 + s.getMem (W (src + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr x (by omega)]
      cases x with
      | zero => rw [if_pos rfl, BitVec.zero_add, WDp.count_zero w p k hw]
      | succ x' => rw [if_neg (Nat.succ_ne_zero x')]; exact dp_step_add (by omega)
    have hu5 : u.getReg .x5 = W (src + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_add]; exact congrArg W (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5, BitVec.add_zero]
      exact hacc
    have hu_pres : RegsPreserved [.x5, .x7, .x11, .x29] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpVfP1Blk.res, memEval, Addr.eval, E.eval,
        h5, h11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u := by
        apply region s p1 .x11 h11 (len := 8) (by omega)
        intro kv hk
        simp only [dpVfP1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact h1
    have hupc : u.pc = if r = 0 then pc + W 48 else pc + W 24 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpVfP1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (6 + 6) = 48 from rfl] using rel_pc pc 6 6
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (6 + 0) = 24 from rfl] using rel_pc pc 6 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres,
        by rw [hu5]; exact congrArg W (by omega), by rw [hu11]; exact congrArg W (by omega),
        by rw [hu7]; exact congrArg (fun n => W (WDp.count w p (k + 1) n)) (by omega), ?_,
        by simpa only [show x + 1 = widthAt w p k by omega] using humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) hupc hu5 hu11
          (by rw [if_neg (by omega)]; simpa using hu7) ((hu_pres .x28 (by decide)).trans h28)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht5, ht11, ht7, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)

private theorem dpVf_p2_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpRowVf)
    {w p k src dst L : Nat} (hw : 1 < w) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → widthAt w p k ≤ x → x + rem = L →
      s.pc = pc + W 60 →
      s.getReg .x5 = W (src + 8 * x) → s.getReg .x6 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) → s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x28 = W (dst + 8 * L) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * L ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * L ≤ src) →
      ∃ t, Steps im s (dpVfP2Cost rem) (dpVfP2Cost rem) t ∧ t.pc = pc + W 132 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x6 = W (src + 8 * (L - widthAt w p k)) ∧
        t.getReg .x11 = W (dst + 8 * L) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * L)] s t := by
  have hm := mem24
  have hcH1 : CodeAt im (pc + W 60) dpVfP2H1Code := CodeAt.sub hc 15 7 (by decide)
  have hcH2 : CodeAt im (pc + W 88) dpVfP2H2Code := CodeAt.sub hc 22 9 (by decide)
  have hcEv : CodeAt im (pc + W 124) dpVfP2EvenCode := CodeAt.sub hc 31 1 (by decide)
  have hcOd : CodeAt im (pc + W 128) dpVfP2OddCode := CodeAt.sub hc 32 1 (by decide)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro x s hrem1 hxW hxL hpc h5 h6 h11 h7 h28 hhr hs8 hd8 hsz hdz hsep
    have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
    -- First half (7w @ pc+60)
    let p1 := dpVfP2H1Blk.res.pc.eval s + ((pc + W 60) - 0x1000#64)
    let u1 := dpVfP2H1Blk.res.st.toState s p1
    have hr1 : Steps im s 7 7 u1 := symRun_reloc dpVfP2H1Blk rfl hcH1 s hpc (by
      simp only [Result.obligs, dpVfP2H1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6, h11, W]
      exact ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega),
             safeWord (by omega) (by decide) (by omega)⟩)
    have hacc1 : s.getReg .x7 + s.getMem (W (src + 8 * x)) -
        s.getMem (W (src + 8 * (x - widthAt w p k))) = W (WDp.count w p (k + 1) x) := by
      rw [h7, hhr x (by omega), hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hu1_p : RegsPreserved [.x7, .x11, .x29, .x30] s u1 := SymState.regsPreserved rfl s p1
    have hu1_5 : u1.getReg .x5 = W (src + 8 * x) := (hu1_p .x5 (by decide)).trans h5
    have hu1_6 : u1.getReg .x6 = W (src + 8 * (x - widthAt w p k)) := (hu1_p .x6 (by decide)).trans h6
    have hu1_28 : u1.getReg .x28 = W (dst + 8 * L) := (hu1_p .x28 (by decide)).trans h28
    have hu1_11 : u1.getReg .x11 = W (dst + 8 * (x + 1)) := by
      rw [SymState.toState_getReg]
      simp only [dpVfP2H1Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu1_7 : u1.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      rw [SymState.toState_getReg]
      simp only [dpVfP2H1Blk.res, RegFile.get, E.eval, BinOp.eval, h5, h6, BitVec.add_zero]
      exact hacc1
    have hu1_w : u1.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      rw [SymState.toState_getMem]
      simp only [dpVfP2H1Blk.res, memEval, Addr.eval, E.eval, h5, h6, h11, BitVec.add_zero, if_true]
      exact hacc1
    have hu1_m : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u1 := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u1 := by
        apply region s p1 .x11 h11 (len := 8) (by omega)
        intro kv hk
        simp only [dpVfP2H1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1; exact h1
    have hu1_pc : u1.pc = if rem = 1 then pc + W 128 else pc + W 88 := by
      dsimp only [u1, SymState.toState_pc, p1]
      simp only [dpVfP2H1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega, W_beq_iff (by omega) (by omega)]
      by_cases h1 : rem = 1
      · rw [decide_eq_true (by omega), if_pos rfl, if_pos h1]
        simpa only [show 4 * (15 + 17) = 128 from rfl] using rel_pc pc 15 17
      · rw [decide_eq_false (by omega), if_neg (by decide), if_neg h1]
        simpa only [show 4 * (15 + 7) = 88 from rfl] using rel_pc pc 15 7
    by_cases h1 : rem = 1
    · rw [if_pos h1] at hu1_pc
      let pO := dpVfP2OddBlk.res.pc.eval u1 + ((pc + W 128) - 0x1000#64)
      let u2 := dpVfP2OddBlk.res.st.toState u1 pO
      have hrO : Steps im u1 1 1 u2 := symRun_reloc dpVfP2OddBlk rfl hcOd u1 hu1_pc trivial
      have hu2_p : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved rfl u1 pO
      have hu2_m : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl u1 pO
      have hu2_6 : u2.getReg .x6 = W (src + 8 * (L - widthAt w p k)) := by
        rw [SymState.toState_getReg]
        simp only [dpVfP2OddBlk.res, RegFile.get, E.eval, BinOp.eval, hu1_6]
        rw [W_add]; exact congrArg W (by omega)
      have hcost : dpVfP2Cost rem = 7 + 1 := by subst h1; decide
      refine ⟨u2, Steps.of_eq (hr1.trans hrO) (by omega) (by omega), rel_pc pc 32 1,
        hu1_p.trans hu2_p (by decide) (by decide), hu2_6,
        by rw [hu2_p .x11 (by decide), hu1_11, show x + 1 = L by omega],
        by rw [hu2_p .x7 (by decide), hu1_7, show L - 1 = x by omega],
        fun i hi => by obtain rfl : i = 0 := (by omega); rw [hu2_m, Nat.add_zero]; exact hu1_w,
        fun q hq => (hu2_m q).trans (hu1_m q (by simp only [List.forall_mem_singleton] at hq ⊢; omega))⟩
    · rw [if_neg h1] at hu1_pc
      -- Second half (9w @ pc+88)
      have hhr1 : HalfRow u1 w p k src L := hhr.keep hu1_m hsz (by rcases hsep with h | h <;> omega)
      let p2 := dpVfP2H2Blk.res.pc.eval u1 + ((pc + W 88) - 0x1000#64)
      let u2 := dpVfP2H2Blk.res.st.toState u1 p2
      have h5p8 : W (src + 8 * x) + 8#64 = W (src + 8 * (x + 1)) := by rw [W_add]; exact congrArg W (by omega)
      have h6p8 : W (src + 8 * (x - widthAt w p k)) + 8#64 = W (src + 8 * (x + 1 - widthAt w p k)) := by
        rw [W_add]; exact congrArg W (by omega)
      have hr2 : Steps im u1 9 9 u2 := symRun_reloc dpVfP2H2Blk rfl hcH2 u1 hu1_pc (by
        simp only [Result.obligs, dpVfP2H2Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hu1_5, hu1_6, hu1_11, W]
        exact ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega),
               safeWord (by omega) (by decide) (by omega)⟩)
      have hacc2 : u1.getReg .x7 + u1.getMem (W (src + 8 * (x + 1))) -
          u1.getMem (W (src + 8 * (x + 1 - widthAt w p k))) = W (WDp.count w p (k + 1) (x + 1)) := by
        rw [hu1_7, hhr1 (x + 1) (by omega), hhr1 (x + 1 - widthAt w p k) (by omega)]
        exact dp_step_sub (w := w) (p := p) (k := k) (x := x) (by omega)
      have hu2_p : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u1 u2 := SymState.regsPreserved rfl u1 p2
      have hu2_ps : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s u2 := hu1_p.trans hu2_p (by decide) (fun _ h => h)
      have hu2_5 : u2.getReg .x5 = W (src + 8 * (x + 2)) := by
        rw [SymState.toState_getReg]
        simp only [dpVfP2H2Blk.res, RegFile.get, E.eval, BinOp.eval, hu1_5]
        rw [W_add]; exact congrArg W (by omega)
      have hu2_6 : u2.getReg .x6 = W (src + 8 * (x + 2 - widthAt w p k)) := by
        rw [SymState.toState_getReg]
        simp only [dpVfP2H2Blk.res, RegFile.get, E.eval, BinOp.eval, hu1_6]
        rw [W_add]; exact congrArg W (by omega)
      have hu2_11 : u2.getReg .x11 = W (dst + 8 * (x + 2)) := by
        rw [SymState.toState_getReg]
        simp only [dpVfP2H2Blk.res, RegFile.get, E.eval, BinOp.eval, hu1_11]
        rw [W_add]; exact congrArg W (by omega)
      have hu2_7 : u2.getReg .x7 = W (WDp.count w p (k + 1) (x + 1)) := by
        rw [SymState.toState_getReg]
        simp only [dpVfP2H2Blk.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_6, h5p8, h6p8]
        exact hacc2
      have hu2_w2 : u2.getMem (W (dst + 8 * (x + 1))) = W (WDp.count w p (k + 1) (x + 1)) := by
        rw [SymState.toState_getMem]
        simp only [dpVfP2H2Blk.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_5, hu1_6, hu1_11, h5p8, h6p8, BitVec.add_zero, if_true]
        exact hacc2
      have hu2_m : MemEqOutside [(dst + 8 * (x + 1), dst + 8 * (x + 2))] u1 u2 := by
        have h2 : MemEqOutside [(dst + 8 * (x + 1), dst + 8 * (x + 1) + 8)] u1 u2 := by
          apply region u1 p2 .x11 hu1_11 (len := 8) (by omega)
          intro kv hk
          simp only [dpVfP2H2Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
          exact ⟨0, by decide, hk ▸ rfl⟩
        rw [show dst + 8 * (x + 1) + 8 = dst + 8 * (x + 2) by omega] at h2; exact h2
      have hu2_ms : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 2))] s u2 :=
        mem_trans_single hu1_m hu2_m (by omega) (by omega)
      have hu2_w1 : u2.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) :=
        (read_away hu2_m (by omega) (.inl (by omega))).trans hu1_w
      have hu2_pc : u2.pc = if rem = 2 then pc + W 124 else pc + W 60 := by
        dsimp only [u2, SymState.toState_pc, p2]
        simp only [dpVfP2H2Blk.res, E.eval, BinOp.eval, CmpOp.eval, hu1_11, hu1_28, W_add]
        rw [show dst + 8 * (x + 1) + 8 = dst + 8 * (x + 2) by omega, W_bne_iff (by omega) (by omega)]
        by_cases h2 : rem = 2
        · rw [decide_eq_false (by omega), if_neg (by decide), if_pos h2]
          simpa only [show 4 * (22 + 9) = 124 from rfl] using rel_pc pc 22 9
        · rw [decide_eq_true (by omega), if_pos rfl, if_neg h2]
          have hrel : (4096#64 : Word) + (18446744073709551588#64 : Word) + (pc + W 88 - 0x1000#64) = pc + W 60 := by
            rw [W, W]; bv_omega
          exact hrel
      by_cases h2 : rem = 2
      · rw [if_pos h2] at hu2_pc
        let pE := dpVfP2EvenBlk.res.pc.eval u2 + ((pc + W 124) - 0x1000#64)
        let u3 := dpVfP2EvenBlk.res.st.toState u2 pE
        have hrE : Steps im u2 1 1 u3 := symRun_reloc dpVfP2EvenBlk rfl hcEv u2 hu2_pc trivial
        have hu3_p : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 pE
        have hu3_m : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pE
        have hcost : dpVfP2Cost rem = 7 + 9 + 1 := by subst h2; decide
        refine ⟨u3, Steps.of_eq ((hr1.trans hr2).trans hrE) (by omega) (by omega),
          by dsimp only [u3, SymState.toState_pc, pE, dpVfP2EvenBlk.res, E.eval]; simpa only [show 4 * (31 + 2) = 132 from rfl] using rel_pc pc 31 2,
          hu2_ps.trans hu3_p (fun _ h => h) (by decide),
          by rw [hu3_p .x6 (by decide), hu2_6, show x + 2 = L by omega],
          by rw [hu3_p .x11 (by decide), hu2_11, show x + 2 = L by omega],
          by rw [hu3_p .x7 (by decide), hu2_7, show L - 1 = x + 1 by omega],
          fun i hi => by
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
            · rw [hu3_m, Nat.add_zero]; exact hu2_w1
            · rw [hu3_m]; exact hu2_w2,
          fun q hq => (hu3_m q).trans (hu2_ms q (by simp only [List.forall_mem_singleton] at hq ⊢; omega))⟩
      · rw [if_neg h2] at hu2_pc
        have hhr2 : HalfRow u2 w p k src L := hhr.keep hu2_ms hsz (by rcases hsep with h | h <;> omega)
        obtain ⟨t, hrRest, htpc, htpres, ht6, ht11, ht7, htw, htmem⟩ :=
          ih (rem - 2) (by omega) (x + 2) u2 (by omega) (by omega) (by omega) hu2_pc
            hu2_5 hu2_6 hu2_11 (by simpa only [show x + 2 - 1 = x + 1 by omega] using hu2_7)
            ((hu2_p .x28 (by decide)).trans hu1_28) hhr2 hs8 hd8 hsz hdz hsep
        have hcost : dpVfP2Cost rem = 7 + 9 + dpVfP2Cost (rem - 2) := by
          unfold dpVfP2Cost
          have hr0 : rem ≠ 0 := by omega
          have hr2 : rem - 2 ≠ 0 := by omega
          have hdiv : (rem - 2) / 2 + 1 = rem / 2 := by omega
          have hmod : (rem - 2) % 2 = rem % 2 := by omega
          simp only [hr0, hr2, hmod, ↓reduceIte]
          split_ifs <;> omega
        refine ⟨t, Steps.of_eq ((hr1.trans hr2).trans hrRest) (by omega) (by omega), htpc,
          hu2_ps.trans htpres (fun _ h => h) (fun _ h => h), ht6, ht11, ht7, ?_,
          mem_trans_single hu2_ms htmem (by omega) (by omega)⟩
        intro i hi
        match i with
        | 0 => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans hu2_w1
        | 1 => exact (read_away htmem (by omega) (.inl (by omega))).trans hu2_w2
        | j + 2 => simpa only [show x + 2 + j = x + (j + 2) by omega] using htw j (by omega)

private theorem dpVf_p3_loop {im : Image} {pc : Word}
    (hcChk : CodeAt im (pc + W 164) dpVfFlipChkCode)
    (hcBody : CodeAt im (pc + W 176) dpVfP34BodyCode)
    {w p k src dst L S : Nat} (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hSD : S ≤ dpDegree w p k) :
    let m3 := min S (widthAt w p k + L)
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → L ≤ x → x + rem = m3 →
      s.pc = pc + W 164 →
      s.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x10 = 8#64 →
      s.getReg .x28 = W (dst + 8 * S) →
      s.getReg .x31 = W (dst + 8 * (widthAt w p k + L)) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * S ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) →
      ∃ t, Steps im s (10 * rem) (10 * rem) t ∧
        t.pc = (if S ≤ widthAt w p k + L then pc + W 212 else pc + W 164) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x5 = W (src + 8 * (dpDegree w p k - m3)) ∧
        t.getReg .x11 = W (dst + 8 * m3) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (m3 - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * m3)] s t := by
  have hm := mem24
  intro m3 rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxL hxr hpc h5 h6 h11 h7 h17 h28 h31 hhr hs8 hd8 hsz hdz hsep
    have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
    have hx_lt_WL : x < widthAt w p k + L := by unfold m3 at hxr; omega
    have hx_le_D : x ≤ dpDegree w p k := by unfold m3 at hxr; omega
    -- Step 1: FlipChk at pc + 196 -> jumps to pc + 212 since x < W + L
    let pC := dpVfFlipChkBlk.res.pc.eval s + ((pc + W 164) - 0x1000#64)
    let u0 := dpVfFlipChkBlk.res.st.toState s pC
    have hrC : Steps im s 1 1 u0 := symRun_reloc dpVfFlipChkBlk rfl hcChk s hpc trivial
    have hu0_pc : u0.pc = pc + W 176 := by
      dsimp only [u0, SymState.toState_pc, pC]
      simp only [dpVfFlipChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h31]
      rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega), if_pos rfl]
      simpa only [show 4 * (41 + 3) = 176 from rfl] using rel_pc pc 41 3
    have hu0_reg : ∀ reg, u0.getReg reg = s.getReg reg := fun reg => SymState.regsPreserved (clob := []) rfl s pC reg (by simp)
    have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pC
    -- Step 2: Body at pc + 212
    let pB := dpVfP34BodyBlk.res.pc.eval u0 + ((pc + W 176) - 0x1000#64)
    let u := dpVfP34BodyBlk.res.st.toState u0 pB
    have hu0_5 : u0.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) := (hu0_reg .x5).trans h5
    have hu0_6 : u0.getReg .x6 = W (src + 8 * (x - widthAt w p k)) := (hu0_reg .x6).trans h6
    have hu0_11 : u0.getReg .x11 = W (dst + 8 * x) := (hu0_reg .x11).trans h11
    have hu0_7 : u0.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) := (hu0_reg .x7).trans h7
    have hu0_17 : u0.getReg .x10 = 8#64 := (hu0_reg .x10).trans h17
    have hu0_28 : u0.getReg .x28 = W (dst + 8 * S) := (hu0_reg .x28).trans h28
    have hrB : Steps im u0 9 9 u := symRun_reloc dpVfP34BodyBlk rfl hcBody u0 hu0_pc (by
      simp only [Result.obligs, dpVfP34BodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu0_5, hu0_6, hu0_11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : u0.getReg .x7 + u0.getMem (W (src + 8 * (dpDegree w p k - x))) -
        u0.getMem (W (src + 8 * (x - widthAt w p k))) = W (WDp.count w p (k + 1) x) := by
      rw [hu0_7, hu0_mem, hu0_mem, hhr.read_reflect hw hl hxL hx_le_D, hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hu5 : u.getReg .x5 = W (src + 8 * (dpDegree w p k - (x + 1))) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_5]
      rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
    have hu6 : u.getReg .x6 = W (src + 8 * (x + 1 - widthAt w p k)) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_6, hu0_17]
      rw [show (8#64 : Word) = W 8 from rfl, W_add]; exact congrArg W (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
        hu0_5, hu0_6, BitVec.add_zero]
      exact hacc
    have hu_pres_u0 : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u0 u := SymState.regsPreserved rfl u0 pB
    have hu_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s u := fun reg hreg => (hu_pres_u0 reg hreg).trans (hu0_reg reg)
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpVfP34BodyBlk.res, memEval, Addr.eval, E.eval,
        hu0_5, hu0_6, hu0_11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] u0 u := by
        apply region u0 pB .x11 hu0_11 (len := 8) (by omega)
        intro kv hk
        simp only [dpVfP34BodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact fun q hq => (h1 q hq).trans (hu0_mem q)
    have hupc : u.pc = if x + 1 = S then pc + W 212 else pc + W 164 := by
      dsimp only [u, SymState.toState_pc, pB]
      simp only [dpVfP34BodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu0_11, hu0_28, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hdone : x + 1 = S
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hdone]
        simpa only [show 4 * (44 + 9) = 212 from rfl] using rel_pc pc 44 9
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hdone]
        simpa only [show 4 * (44 - 3) = 164 from rfl] using rel_pc_back pc 44 3 (by decide) (by decide)
    cases r with
    | zero =>
      have hxm3 : x + 1 = m3 := by omega
      have hpc' : u.pc = if S ≤ widthAt w p k + L then pc + W 212 else pc + W 164 := by
        rw [hupc]
        by_cases hSWL : S ≤ widthAt w p k + L
        · have : x + 1 = S := by unfold m3 at hxm3; omega
          rw [if_pos this, if_pos hSWL]
        · have : x + 1 ≠ S := by unfold m3 at hxm3; omega
          rw [if_neg this, if_neg hSWL]
      refine ⟨u, Steps.of_eq (hrC.trans hrB) (by omega) (by omega), hpc', hu_pres,
        by rw [hu5, hxm3], by rw [hu11, hxm3], by rw [hu7, show x = m3 - 1 by omega], ?_,
        by simpa only [hxm3] using humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      have hneS : x + 1 ≠ S := by unfold m3 at hxr; omega
      rw [if_neg hneS] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu5 hu6 hu11
          (by simpa using hu7) ((hu_pres .x10 (by decide)).trans h17)
          ((hu_pres .x28 (by decide)).trans h28) ((hu_pres .x31 (by decide)).trans h31)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq ((hrC.trans hrB).trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht5, ht11, ht7, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)

private theorem dpVf_p4_loop {im : Image} {pc : Word}
    (hcChk : CodeAt im (pc + W 164) dpVfFlipChkCode)
    (hcBody : CodeAt im (pc + W 176) dpVfP34BodyCode)
    {w p k src dst L S : Nat} (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hSD : S ≤ dpDegree w p k) :
    ∀ (rem x : Nat) (s : MachineState), 1 ≤ rem → widthAt w p k + L < x → x + rem = S →
      s.pc = pc + W 164 →
      s.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 = W (src + 8 * (dpDegree w p k - (x - widthAt w p k))) →
      s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x10 = 18446744073709551608#64 →
      s.getReg .x28 = W (dst + 8 * S) →
      s.getReg .x31 = W (dst + 8 * (widthAt w p k + L)) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * S ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) →
      ∃ t, Steps im s (10 * rem) (10 * rem) t ∧ t.pc = pc + W 212 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x11 = W (dst + 8 * S) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * S)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxWL hxr hpc h5 h6 h11 h7 h17 h28 h31 hhr hs8 hd8 hsz hdz hsep
    have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
    -- Step 1: FlipChk at pc + 196 -> jumps to pc + 212 since x > W + L
    let pC := dpVfFlipChkBlk.res.pc.eval s + ((pc + W 164) - 0x1000#64)
    let u0 := dpVfFlipChkBlk.res.st.toState s pC
    have hrC : Steps im s 1 1 u0 := symRun_reloc dpVfFlipChkBlk rfl hcChk s hpc trivial
    have hu0_pc : u0.pc = pc + W 176 := by
      dsimp only [u0, SymState.toState_pc, pC]
      simp only [dpVfFlipChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h31]
      rw [W_bne_iff (by omega) (by omega), decide_eq_true (by omega), if_pos rfl]
      simpa only [show 4 * (41 + 3) = 176 from rfl] using rel_pc pc 41 3
    have hu0_reg : ∀ reg, u0.getReg reg = s.getReg reg := fun reg => SymState.regsPreserved (clob := []) rfl s pC reg (by simp)
    have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pC
    -- Step 2: Body at pc + 212
    let pB := dpVfP34BodyBlk.res.pc.eval u0 + ((pc + W 176) - 0x1000#64)
    let u := dpVfP34BodyBlk.res.st.toState u0 pB
    have hu0_5 : u0.getReg .x5 = W (src + 8 * (dpDegree w p k - x)) := (hu0_reg .x5).trans h5
    have hu0_6 : u0.getReg .x6 = W (src + 8 * (dpDegree w p k - (x - widthAt w p k))) := (hu0_reg .x6).trans h6
    have hu0_11 : u0.getReg .x11 = W (dst + 8 * x) := (hu0_reg .x11).trans h11
    have hu0_7 : u0.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) := (hu0_reg .x7).trans h7
    have hu0_17 : u0.getReg .x10 = 18446744073709551608#64 := (hu0_reg .x10).trans h17
    have hu0_28 : u0.getReg .x28 = W (dst + 8 * S) := (hu0_reg .x28).trans h28
    have hrB : Steps im u0 9 9 u := symRun_reloc dpVfP34BodyBlk rfl hcBody u0 hu0_pc (by
      simp only [Result.obligs, dpVfP34BodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu0_5, hu0_6, hu0_11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega),
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc : u0.getReg .x7 + u0.getMem (W (src + 8 * (dpDegree w p k - x))) -
        u0.getMem (W (src + 8 * (dpDegree w p k - (x - widthAt w p k)))) = W (WDp.count w p (k + 1) x) := by
      rw [hu0_7, hu0_mem, hu0_mem,
        hhr.read_reflect hw hl (by omega) (by omega),
        hhr.read_reflect hw hl (by omega) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w := w) (p := p) (k := k) (x := x - 1) (by omega)
    have hu11 : u.getReg .x11 = W (dst + 8 * (x + 1)) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7 : u.getReg .x7 = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
        hu0_5, hu0_6, BitVec.add_zero]
      exact hacc
    have hu_pres_u0 : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u0 u := SymState.regsPreserved rfl u0 pB
    have hu_pres : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] s u := fun reg hreg => (hu_pres_u0 reg hreg).trans (hu0_reg reg)
    have huw : u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
      simp only [u, SymState.toState_getMem, dpVfP34BodyBlk.res, memEval, Addr.eval, E.eval,
        hu0_5, hu0_6, hu0_11, BitVec.add_zero, if_true]
      exact hacc
    have humem : MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u := by
      have h1 : MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] u0 u := by
        apply region u0 pB .x11 hu0_11 (len := 8) (by omega)
        intro kv hk
        simp only [dpVfP34BodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact fun q hq => (h1 q hq).trans (hu0_mem q)
    have hupc : u.pc = if r = 0 then pc + W 212 else pc + W 164 := by
      dsimp only [u, SymState.toState_pc, pB]
      simp only [dpVfP34BodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu0_11, hu0_28, W_add]
      rw [W_bne_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (44 + 9) = 212 from rfl] using rel_pc pc 44 9
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (44 - 3) = 164 from rfl] using rel_pc_back pc 44 3 (by decide) (by decide)
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, Steps.of_eq (hrC.trans hrB) (by omega) (by omega), hupc, hu_pres,
        by rw [hu11]; exact congrArg W (by omega), ?_,
        by simpa only [show x + 1 = S by omega] using humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      have hu5 : u.getReg .x5 = W (src + 8 * (dpDegree w p k - (x + 1))) := by
        simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_5]
        rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
      have hu6 : u.getReg .x6 = W (src + 8 * (dpDegree w p k - (x + 1 - widthAt w p k))) := by
        simp only [u, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu0_6, hu0_17]
        rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu5 hu6 hu11
          (by simpa using hu7) ((hu_pres .x10 (by decide)).trans h17)
          ((hu_pres .x28 (by decide)).trans h28) ((hu_pres .x31 (by decide)).trans h31)
          (hhr.keep humem hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq ((hrC.trans hrB).trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht11, ?_,
        mem_trans_single humem htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)

private theorem dpRowVf_finish {im : Image} {pc : Word} (hc : CodeAt im pc dpRowVf)
    {w p k dst S : Nat} {s v : MachineState} {st_c : Nat}
    (hw : 1 < w) (hD_lt : dpDegree w p k + widthAt w p k < 2 ^ 64)
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h14 : s.getReg .x14 = W (dpDegree w p k))
    (h15 : s.getReg .x15 = W S)
    (hsv : Steps im s st_c st_c v) (hvpc : v.pc = pc + W 212)
    (hvpres : RegsPreserved dpVfBodyClob s v)
    (hv16 : v.getReg .x16 = W dst) (hv11 : v.getReg .x11 = W (dst + 8 * S))
    (hvhr : HalfRow v w p (k + 1) dst S) (hvmem : MemEqOutside [(dst, dst + 8 * S)] s v) :
    ∃ t, Steps im s (st_c + 5) (st_c + 5) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowClob s t ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k) ∧ t.getReg .x13 = W S ∧
      t.getReg .x14 = W (dpDegree w p (k + 1)) ∧ t.getReg .x15 = W S ∧
      HalfRow t w p (k + 1) dst S ∧ MemEqOutside [(dst, dst + 8 * S)] s t := by
  have hWw1 : 1 ≤ widthAt w p k := by unfold widthAt; split <;> omega
  have hcRet : CodeAt im (pc + W 212) dpVfRetCode := CodeAt.sub hc 53 4 (by decide)
  let pR := dpVfRetBlk.res.pc.eval v + ((pc + W 212) - 0x1000#64)
  let w1 := dpVfRetBlk.res.st.toState v pR
  have hrRet : Steps im v 4 4 w1 := symRun_reloc dpVfRetBlk rfl hcRet v hvpc trivial
  have hw1_pc : w1.pc = pc + W 228 := rel_pc pc 53 4
  have hw1_mem : ∀ q, w1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v pR
  have hw1_pres : RegsPreserved [.x10, .x13, .x14] v w1 := SymState.regsPreserved rfl v pR
  have hfJ : fetch im w1 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 57 0x00008067#32 rfl w1 hw1_pc]; rfl
  have hrJ := step_jalr0 hfJ
  have hv12 : v.getReg .x12 = W (widthAt w p k) := (hvpres .x12 (by decide)).trans h12
  have hv14 : v.getReg .x14 = W (dpDegree w p k) := (hvpres .x14 (by decide)).trans h14
  have hv15 : v.getReg .x15 = W S := (hvpres .x15 (by decide)).trans h15
  have hw1_1 : w1.getReg .x1 = s.getReg .x1 := (hw1_pres .x1 (by decide)).trans (hvpres .x1 (by decide))
  have hw1_10 : w1.getReg .x10 = W dst := by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, hv16]
  have hw1_13 : w1.getReg .x13 = W S := by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, hv15]
  have hw1_14 : w1.getReg .x14 = W (dpDegree w p (k + 1)) := by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, BinOp.eval, hv14, hv12,
      WDp.degree_succ hw p k]
    rw [W_add, W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
  refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hsv.trans hrRet).trans hrJ) (by omega) (by omega), by change w1.getReg .x1 &&& ~~~1#64 = _; rw [hw1_1],
    (hvpres.mono (by decide)).trans (hw1_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hw1_10, (hw1_pres .x11 (by decide)).trans hv11, (hw1_pres .x12 (by decide)).trans hv12,
    hw1_13, hw1_14, (hw1_pres .x15 (by decide)).trans hv15,
    fun i hi => (hw1_mem _).trans (hvhr i hi), fun q hq => (hw1_mem q).trans (hvmem q hq)⟩

theorem dpRowVf_run {im : Image} {pc : Word} (hc : CodeAt im pc dpRowVf)
    {w p k src dst L S : Nat} {s : MachineState}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hLS : L ≤ S) (hWS : widthAt w p k < S) (hSD : S ≤ dpDegree w p k)
    (hpc : s.pc = pc)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h13 : s.getReg .x13 = W L)
    (h14 : s.getReg .x14 = W (dpDegree w p k)) (h15 : s.getReg .x15 = W S)
    (hhr : HalfRow s w p k src L)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∃ t, Steps im s (dpRowVfCost (widthAt w p k) L S) (dpRowVfCost (widthAt w p k) L S) t ∧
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
  -- Init (6w)
  have hcI : CodeAt im pc dpVfInitCode := by simpa [dpVfInitCode] using CodeAt.sub hc 0 6 (by decide)
  let pI := dpVfInitBlk.res.pc.eval s + (pc - 0x1000#64)
  let u1 := dpVfInitBlk.res.st.toState s pI
  have hrI : Steps im s 6 6 u1 := symRun_reloc dpVfInitBlk rfl hcI s hpc trivial
  have hu1_pc : u1.pc = pc + W 24 := bv_reloc_pc0 pc 24
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s pI
  have hu1_p0 : RegsPreserved [.x5, .x6, .x7, .x16, .x17, .x28] s u1 := SymState.regsPreserved rfl s pI
  have hu1_pres : RegsPreserved dpVfBodyClob s u1 := hu1_p0.mono (by decide)
  have hu1_16 : u1.getReg .x16 = W dst := by simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, h11]
  have hu1_17 : u1.getReg .x17 = W (8 * Ww) := by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_shl3 (by omega)]
  have hu1_5 : u1.getReg .x5 = W (src + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, h10, Nat.mul_zero, Nat.add_zero]
  have hu1_6 : u1.getReg .x6 = W src := by simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, h10]
  have hu1_7 : u1.getReg .x7 = 0#64 := rfl
  have hu1_28 : u1.getReg .x28 = W (dst + 8 * Ww) := by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval, h11, h12]
    rw [W_shl3 (by omega), W_add]
  -- Phase 1 loop (6 * Ww)
  obtain ⟨u2, hrP1, hu2_pc, hu2_p1, hu2_5, hu2_11, hu2_7, hu2_w1, hu2_m1⟩ :=
    dpVf_p1_loop (CodeAt.sub hc 6 6 (by decide)) hw hWL Ww 0 u1 hWw1 (Nat.zero_add Ww) hu1_pc
      hu1_5 (by simpa using (hu1_p0 .x11 (by decide)).trans h11) (by rw [if_pos rfl]; exact hu1_7)
      hu1_28 (fun i hi => (hu1_mem _).trans (hhr i hi)) hs8 hd8 hsz (by omega) (by omega)
  have hu2_pres : RegsPreserved dpVfBodyClob s u2 := hu1_pres.trans (hu2_p1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu2_m : MemEqOutside [(dst, dst + 8 * Ww)] s u2 := fun q hq => (hu2_m1 q (by simpa using hq)).trans (hu1_mem q)
  have hu2_6 : u2.getReg .x6 = W src := (hu2_p1 .x6 (by decide)).trans hu1_6
  have hu2_16 : u2.getReg .x16 = W dst := (hu2_p1 .x16 (by decide)).trans hu1_16
  have hu2_17 : u2.getReg .x17 = W (8 * Ww) := (hu2_p1 .x17 (by decide)).trans hu1_17
  have hu2_hr : HalfRow u2 w p k src L := hhr.keep hu2_m hsz (by omega)
  have hu2_13 : u2.getReg .x13 = W L := (hu2_pres .x13 (by decide)).trans h13
  -- Phase 2 setup (4w): x28 = dst + 8*L, x31 = dst + 8*L - 8, bgeu x11, x31 -> pc + 120
  have hcM2 : CodeAt im (pc + W 48) dpVfM2Code := CodeAt.sub hc 12 3 (by decide)
  let pM2 := dpVfM2Blk.res.pc.eval u2 + ((pc + W 48) - 0x1000#64)
  let u4 := dpVfM2Blk.res.st.toState u2 pM2
  have hrM2 : Steps im u2 3 3 u4 := symRun_reloc dpVfM2Blk rfl hcM2 u2 hu2_pc trivial
  have hu4_mem : ∀ q, u4.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pM2
  have hu4_pres : RegsPreserved [.x28] u2 u4 := SymState.regsPreserved rfl u2 pM2
  have hu4_28 : u4.getReg .x28 = W (dst + 8 * L) := by
    rw [SymState.toState_getReg]
    simp only [dpVfM2Blk.res, RegFile.get, E.eval, BinOp.eval, hu2_16, hu2_13]
    rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, W_shl3 (by omega), W_add]
  have hu4_5 : u4.getReg .x5 = W (src + 8 * Ww) := (hu4_pres .x5 (by decide)).trans hu2_5
  have hu4_6 : u4.getReg .x6 = W src := (hu4_pres .x6 (by decide)).trans hu2_6
  have hu4_11 : u4.getReg .x11 = W (dst + 8 * Ww) := (hu4_pres .x11 (by decide)).trans hu2_11
  have hu4_7 : u4.getReg .x7 = W (WDp.count w p (k + 1) (Ww - 1)) := (hu4_pres .x7 (by decide)).trans hu2_7
  set n2 := L - Ww
  have hu4_pc : u4.pc = if n2 = 0 then pc + W 132 else pc + W 60 := by
    dsimp only [u4, SymState.toState_pc, pM2]
    simp only [dpVfM2Blk.res, E.eval, BinOp.eval, CmpOp.eval, hu2_11, hu2_16, hu2_13]
    rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, W_shl3 (by omega), W_add,
      W_beq_iff (by omega) (by omega)]
    by_cases h0 : n2 = 0
    · rw [decide_eq_true (by omega), if_pos rfl, if_pos h0]
      simpa only [show 4 * (12 + 21) = 132 from rfl] using rel_pc pc 12 21
    · rw [decide_eq_false (by omega), if_neg (by decide), if_neg h0]
      simpa only [show 4 * (12 + 3) = 60 from rfl] using rel_pc pc 12 3
  -- Phase 2 middle-exit loop
  have hhr_u4 : HalfRow u4 w p k src L := fun i hi => (hu4_mem _).trans (hu2_hr i hi)
  obtain ⟨u7, hrP2, hu7_pc, hu7_pres, hu7_6, hu7_11, hu7_7, hu7_w2, hu7_m2⟩ :
      ∃ u7, Steps im u4 (dpVfP2Cost n2) (dpVfP2Cost n2) u7 ∧ u7.pc = pc + W 132 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u4 u7 ∧
        u7.getReg .x6 = W (src + 8 * (L - Ww)) ∧
        u7.getReg .x11 = W (dst + 8 * L) ∧
        u7.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) ∧
        (∀ i < n2, u7.getMem (W (dst + 8 * (Ww + i))) = W (WDp.count w p (k + 1) (Ww + i))) ∧
        MemEqOutside [(dst + 8 * Ww, dst + 8 * L)] u4 u7 := by
    by_cases h0 : n2 = 0
    · rw [if_pos h0] at hu4_pc
      have hWL_eq : L = Ww := by omega
      refine ⟨u4, by rw [show dpVfP2Cost n2 = 0 by rw [h0]; rfl]; exact Steps.refl u4, hu4_pc,
        fun _ _ => rfl, by rw [hu4_6, show L - Ww = 0 by omega, Nat.mul_zero, Nat.add_zero],
        by rw [hu4_11, hWL_eq], by rw [hu4_7, hWL_eq], fun i hi => by omega, fun _ _ => rfl⟩
    · rw [if_neg h0] at hu4_pc
      exact dpVf_p2_loop hc hw n2 Ww u4 (by omega) le_rfl (by omega) hu4_pc
        hu4_5 (by simpa only [Ww, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hu4_6)
        hu4_11 hu4_7 hu4_28 hhr_u4 hs8 hd8 hsz (by omega) (by rcases hsep with h | h <;> omega)
  have hu7_pres_s : RegsPreserved dpVfBodyClob s u7 :=
    hu2_pres.trans ((hu4_pres.mono (by decide)).trans (hu7_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hu7_mem_s : MemEqOutside [(dst, dst + 8 * L)] s u7 :=
    mem_trans_single hu2_m (fun q hq => (hu7_m2 q hq).trans (hu4_mem q)) (by omega) (by omega)
  have hu7_hr_out : HalfRow u7 w p (k + 1) dst L := by
    intro i hi
    by_cases hiw : i < Ww
    · exact (read_away hu7_m2 (by omega) (.inl (by omega))).trans ((hu4_mem _).trans (by simpa using hu2_w1 i hiw))
    · simpa only [show Ww + (i - Ww) = i by omega] using hu7_w2 (i - Ww) (by omega)
  have hu7_16 : u7.getReg .x16 = W dst :=
    (hu7_pres .x16 (by decide)).trans ((hu4_pres .x16 (by decide)).trans hu2_16)
  have hst7 : Steps im s (6 + 6 * Ww + 3 + dpVfP2Cost n2)
      (6 + 6 * Ww + 3 + dpVfP2Cost n2) u7 :=
    Steps.of_eq (((hrI.trans hrP1).trans hrM2).trans hrP2) (by omega) (by omega)
  -- End check (1w): bgeu x13, x15 -> pc + 248 if S ≤ L, else pc + 160
  have hcEC : CodeAt im (pc + W 132) dpVfEndChkCode := CodeAt.sub hc 33 1 (by decide)
  let pEC := dpVfEndChkBlk.res.pc.eval u7 + ((pc + W 132) - 0x1000#64)
  let u8 := dpVfEndChkBlk.res.st.toState u7 pEC
  have hrEC : Steps im u7 1 1 u8 := symRun_reloc dpVfEndChkBlk rfl hcEC u7 hu7_pc trivial
  have hu8_mem : ∀ q, u8.getMem q = u7.getMem q := SymState.memEq_of_nil rfl u7 pEC
  have hu8_reg : ∀ r, u8.getReg r = u7.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u7 pEC r (by simp)
  have hu8_pres_s : RegsPreserved dpVfBodyClob s u8 := fun r hr => (hu8_reg r).trans (hu7_pres_s r hr)
  have hu8_pc : u8.pc = if S ≤ L then pc + W 212 else pc + W 136 := by
    dsimp only [u8, SymState.toState_pc, pEC]
    simp only [dpVfEndChkBlk.res, E.eval, BinOp.eval, CmpOp.eval,
      (hu7_pres_s .x13 (by decide)).trans h13, (hu7_pres_s .x15 (by decide)).trans h15]
    rw [W_ult_iff (by omega) (by omega)]
    by_cases hSL : S ≤ L
    · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_pos hSL]
      simpa only [show 4 * (33 + 20) = 212 from rfl] using rel_pc pc 33 20
    · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_neg hSL]
      simpa only [show 4 * (33 + 1) = 136 from rfl] using rel_pc pc 33 1
  by_cases hSL : S ≤ L
  · rw [if_pos hSL] at hu8_pc
    have hEqSL : L = S := by omega
    have hcost : dpRowVfCost Ww L S = (6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + 5 := by
      dsimp only [dpRowVfCost, n2]; simp only [hSL, if_true]; omega
    rw [hcost]
    exact dpRowVf_finish hc hw (by omega) h12 h14 h15 (hst7.trans hrEC) hu8_pc hu8_pres_s
      ((hu8_reg .x16).trans hu7_16)
      (by rw [hu8_reg .x11, hu7_11, hEqSL])
      (by rw [hEqSL] at hu7_hr_out; exact fun i hi => (hu8_mem _).trans (hu7_hr_out i hi))
      (by rw [hEqSL] at hu7_mem_s; exact fun q hq => (hu8_mem q).trans (hu7_mem_s q hq))
  · -- Phase 3/4 (L < S)
    rw [if_neg hSL] at hu8_pc
    have hu8_17 : u8.getReg .x17 = W (8 * Ww) :=
      (hu8_reg .x17).trans ((hu7_pres .x17 (by decide)).trans ((hu4_pres .x17 (by decide)).trans hu2_17))
    have hc34I : CodeAt im (pc + W 136) dpVfP34InitCode := CodeAt.sub hc 34 7 (by decide)
    let p34I := dpVfP34InitBlk.res.pc.eval u8 + ((pc + W 136) - 0x1000#64)
    let u9 := dpVfP34InitBlk.res.st.toState u8 p34I
    have hr34I : Steps im u8 7 7 u9 := symRun_reloc dpVfP34InitBlk rfl hc34I u8 hu8_pc trivial
    have hu9_pc : u9.pc = pc + W 164 := rel_pc pc 34 7
    have hu9_mem : ∀ q, u9.getMem q = u8.getMem q := SymState.memEq_of_nil rfl u8 p34I
    have hu9_p : RegsPreserved [.x5, .x10, .x28, .x31] u8 u9 := SymState.regsPreserved rfl u8 p34I
    have hu8_10 : u8.getReg .x10 = W src :=
      (hu8_reg .x10).trans ((hu7_pres .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans
          ((hu2_p1 .x10 (by decide)).trans ((hu1_p0 .x10 (by decide)).trans h10))))
    have hu8_12 : u8.getReg .x12 = W Ww := (hu8_pres_s .x12 (by decide)).trans h12
    have hu8_13 : u8.getReg .x13 = W L := (hu8_pres_s .x13 (by decide)).trans h13
    have hu8_14 : u8.getReg .x14 = W D := (hu8_pres_s .x14 (by decide)).trans h14
    have hu8_15 : u8.getReg .x15 = W S := (hu8_pres_s .x15 (by decide)).trans h15
    have hu8_16 : u8.getReg .x16 = W dst := (hu8_reg .x16).trans hu7_16
    have hu9_5 : u9.getReg .x5 = W (src + 8 * (D - L)) := by
      simp only [u9, SymState.toState_getReg, dpVfP34InitBlk.res, RegFile.get, E.eval, BinOp.eval,
        hu8_10, hu8_13, hu8_14]
      rw [W_sub (by omega : L ≤ D), W_shl3 (by omega), W_add]
    have hu8_11 : u8.getReg .x11 = W (dst + 8 * L) := (hu8_reg .x11).trans hu7_11
    have hu9_31 : u9.getReg .x31 = W (dst + 8 * (Ww + L)) := by
      simp only [u9, SymState.toState_getReg, dpVfP34InitBlk.res, RegFile.get, E.eval, BinOp.eval,
        hu8_11, hu8_17]
      rw [W_add]; exact congrArg W (by omega)
    have hu9_28 : u9.getReg .x28 = W (dst + 8 * S) := by
      simp only [u9, SymState.toState_getReg, dpVfP34InitBlk.res, RegFile.get, E.eval, BinOp.eval,
        hu8_15, hu8_16]
      rw [W_shl3 (by omega), W_add]
    have hu9_10 : u9.getReg .x10 = 8#64 := rfl
    have hu9_17 : u9.getReg .x17 = W (8 * Ww) := (hu9_p .x17 (by decide)).trans hu8_17
    have hu9_pres_s : RegsPreserved dpVfBodyClob s u9 :=
      hu8_pres_s.trans (hu9_p.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu9_mem_s : MemEqOutside [(dst, dst + 8 * L)] s u9 := fun q hq =>
      (hu9_mem q).trans ((hu8_mem q).trans (hu7_mem_s q hq))
    set m3 := min S (Ww + L)
    obtain ⟨u10, hrP3, hu10_pc, hu10_p3, hu10_5, hu10_11, hu10_7, hu10_w3, hu10_m3⟩ :=
      dpVf_p3_loop (CodeAt.sub hc 41 1 (by decide)) (CodeAt.sub hc 44 9 (by decide)) hw hl hWL hSD
        (m3 - L) L u9 (by unfold m3; omega) le_rfl (by unfold m3; omega) hu9_pc
        hu9_5 ((hu9_p .x6 (by decide)).trans ((hu8_reg .x6).trans hu7_6))
        ((hu9_p .x11 (by decide)).trans ((hu8_reg .x11).trans hu7_11))
        ((hu9_p .x7 (by decide)).trans ((hu8_reg .x7).trans hu7_7))
        hu9_10 hu9_28 hu9_31 (hhr.keep hu9_mem_s hsz (by omega)) hs8 hd8 hsz hdz hsep
    have hu10_pres_s : RegsPreserved dpVfBodyClob s u10 :=
      hu9_pres_s.trans (hu10_p3.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu10_mem_s : MemEqOutside [(dst, dst + 8 * m3)] s u10 :=
      mem_trans_single hu9_mem_s hu10_m3 (by omega) (by unfold m3; omega)
    have hu10_hr_out : HalfRow u10 w p (k + 1) dst m3 := by
      intro i hi
      by_cases hiL : i < L
      · exact (read_away hu10_m3 (by omega) (.inl (by omega))).trans
          ((hu9_mem _).trans ((hu8_mem _).trans (hu7_hr_out i hiL)))
      · simpa only [show L + (i - L) = i by omega] using hu10_w3 (i - L) (by omega)
    have hu10_16 : u10.getReg .x16 = W dst := (hu10_p3 .x16 (by decide)).trans ((hu9_p .x16 (by decide)).trans hu8_16)
    have hu10_17 : u10.getReg .x17 = W (8 * Ww) := (hu10_p3 .x17 (by decide)).trans hu9_17
    have hst10 : Steps im s ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * (m3 - L)))
        ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * (m3 - L))) u10 :=
      Steps.of_eq (((hst7.trans hrEC).trans hr34I).trans hrP3) (by omega) (by omega)
    by_cases hSWL : S ≤ Ww + L
    · rw [if_pos hSWL] at hu10_pc
      have hm3S : m3 = S := Nat.min_eq_left hSWL
      have hcost : dpRowVfCost Ww L S =
          ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * (m3 - L))) + 5 := by
        dsimp only [dpRowVfCost, n2]; simp only [hSL, if_false, show ¬(Ww + L < S) by omega, hm3S]; omega
      rw [hcost]
      exact dpRowVf_finish hc hw (by omega) h12 h14 h15 hst10 hu10_pc hu10_pres_s hu10_16
        (by rw [hu10_11]; exact congrArg W (by unfold m3 at hm3S; omega))
        (by rw [hm3S] at hu10_hr_out; exact hu10_hr_out)
        (by rw [hm3S] at hu10_mem_s; exact hu10_mem_s)
    · -- Transition at x = Ww + L (1 + 2 + 9 = 12 steps) + Phase 4 loop (10 * (S - (Ww + L) - 1))
      rw [if_neg hSWL] at hu10_pc
      have hm3W : m3 = Ww + L := Nat.min_eq_right (by omega)
      have hu10_28 : u10.getReg .x28 = W (dst + 8 * S) := (hu10_p3 .x28 (by decide)).trans hu9_28
      have hu10_31 : u10.getReg .x31 = W (dst + 8 * (Ww + L)) := (hu10_p3 .x31 (by decide)).trans hu9_31
      -- FlipChk at x = Ww + L -> fall through to pc + 188
      let pFC := dpVfFlipChkBlk.res.pc.eval u10 + ((pc + W 164) - 0x1000#64)
      let u11 := dpVfFlipChkBlk.res.st.toState u10 pFC
      have hrFC : Steps im u10 1 1 u11 := symRun_reloc dpVfFlipChkBlk rfl (CodeAt.sub hc 41 1 (by decide)) u10 hu10_pc trivial
      have hu11_pc : u11.pc = pc + W 168 := by
        dsimp only [u11, SymState.toState_pc, pFC]
        simp only [dpVfFlipChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu10_11, hu10_31, hm3W]
        rw [W_bne_iff (by omega) (by omega), decide_eq_false (by omega), if_neg (by decide)]
        simpa only [show 4 * (41 + 1) = 168 from rfl] using rel_pc pc 41 1
      have hu11_reg : ∀ r, u11.getReg r = u10.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u10 pFC r (by simp)
      have hu11_mem : ∀ q, u11.getMem q = u10.getMem q := SymState.memEq_of_nil rfl u10 pFC
      -- Flip (2w) at pc + 188 -> pc + 196
      let pFl := dpVfFlipBlk.res.pc.eval u11 + ((pc + W 168) - 0x1000#64)
      let u12 := dpVfFlipBlk.res.st.toState u11 pFl
      have hrFl : Steps im u11 2 2 u12 := symRun_reloc dpVfFlipBlk rfl (CodeAt.sub hc 42 2 (by decide)) u11 hu11_pc trivial
      have hu12_pc : u12.pc = pc + W 176 := rel_pc pc 42 2
      have hu12_mem : ∀ q, u12.getMem q = u10.getMem q := fun q => (SymState.memEq_of_nil rfl u11 pFl q).trans (hu11_mem q)
      have hu12_p : RegsPreserved [.x6, .x10] u11 u12 := SymState.regsPreserved rfl u11 pFl
      have hminW : min S (widthAt w p k + L) = Ww + L := hm3W
      have hu12_5 : u12.getReg .x5 = W (src + 8 * (D - (Ww + L))) := by
        rw [hu12_p .x5 (by decide), hu11_reg .x5, hu10_5, hminW]
      have hu12_6 : u12.getReg .x6 = W (src + 8 * (D - L)) := by
        simp only [u12, SymState.toState_getReg, dpVfFlipBlk.res, RegFile.get, E.eval, BinOp.eval,
          hu11_reg .x5, hu10_5, hminW, hu11_reg .x17, hu10_17]
        rw [W_add]; exact congrArg W (by omega)
      have hu12_11 : u12.getReg .x11 = W (dst + 8 * (Ww + L)) := by
        rw [hu12_p .x11 (by decide), hu11_reg .x11, hu10_11, hminW]
      have hu12_7 : u12.getReg .x7 = W (WDp.count w p (k + 1) (Ww + L - 1)) := by
        rw [hu12_p .x7 (by decide), hu11_reg .x7, hu10_7, hminW]
      have hu12_10 : u12.getReg .x10 = 0xfffffffffffffff8#64 := rfl
      have hu12_28 : u12.getReg .x28 = W (dst + 8 * S) := (hu12_p .x28 (by decide)).trans ((hu11_reg .x28).trans hu10_28)
      have hu12_hr : HalfRow u12 w p k src L :=
        hhr.keep (by rw [hm3W] at hu10_mem_s; exact fun q hq => (hu12_mem q).trans (hu10_mem_s q hq)) hsz (by omega)
      -- First Phase 4 body step at x = Ww + L
      let pB0 := dpVfP34BodyBlk.res.pc.eval u12 + ((pc + W 176) - 0x1000#64)
      let u13 := dpVfP34BodyBlk.res.st.toState u12 pB0
      have hrB0 : Steps im u12 9 9 u13 := symRun_reloc dpVfP34BodyBlk rfl (CodeAt.sub hc 44 9 (by decide)) u12 hu12_pc (by
        simp only [Result.obligs, dpVfP34BodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hu12_5, hu12_6, hu12_11, W]
        refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega),
                safeWord (by omega) (by decide) (by omega)⟩)
      have hacc0 : u12.getReg .x7 + u12.getMem (W (src + 8 * (D - (Ww + L)))) -
          u12.getMem (W (src + 8 * (D - L))) = W (WDp.count w p (k + 1) (Ww + L)) := by
        rw [hu12_7, hu12_hr.read_reflect hw hl (by omega) (by omega), hu12_hr.read_reflect hw hl le_rfl (by omega)]
        simpa only [show Ww + L - 1 + 1 = Ww + L by omega, show Ww + L - widthAt w p k = L by omega] using
          dp_step_sub (w := w) (p := p) (k := k) (x := Ww + L - 1) (by omega)
      have hu13_p : RegsPreserved [.x5, .x6, .x7, .x11, .x29, .x30] u12 u13 := SymState.regsPreserved rfl u12 pB0
      have hu13_pres_s : RegsPreserved dpVfBodyClob s u13 :=
        hu10_pres_s.trans (RegsPreserved.trans (fun r _ => hu11_reg r)
          ((hu12_p.mono (by decide)).trans (hu13_p.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      have hu13_11 : u13.getReg .x11 = W (dst + 8 * (Ww + L + 1)) := by
        simp only [u13, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu12_11]
        rw [W_add]; exact congrArg W (by omega)
      have hu13_7 : u13.getReg .x7 = W (WDp.count w p (k + 1) (Ww + L)) := by
        simp only [u13, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval,
          hu12_5, hu12_6, BitVec.add_zero]
        exact hacc0
      have hu13_w : u13.getMem (W (dst + 8 * (Ww + L))) = W (WDp.count w p (k + 1) (Ww + L)) := by
        simp only [u13, SymState.toState_getMem, dpVfP34BodyBlk.res, memEval, Addr.eval, E.eval,
          hu12_5, hu12_6, hu12_11, BitVec.add_zero, if_true]
        exact hacc0
      have hu13_m0 : MemEqOutside [(dst + 8 * (Ww + L), dst + 8 * (Ww + L + 1))] u12 u13 := by
        have h1 : MemEqOutside [(dst + 8 * (Ww + L), dst + 8 * (Ww + L) + 8)] u12 u13 := by
          apply region u12 pB0 .x11 hu12_11 (len := 8) (by omega)
          intro kv hk
          simp only [dpVfP34BodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
          exact ⟨0, by decide, hk ▸ rfl⟩
        rw [show dst + 8 * (Ww + L) + 8 = dst + 8 * (Ww + L + 1) by omega] at h1
        exact h1
      have hu13_mem_s : MemEqOutside [(dst, dst + 8 * (Ww + L + 1))] s u13 :=
        mem_trans_single (by rw [hm3W] at hu10_mem_s; exact fun q hq => (hu12_mem q).trans (hu10_mem_s q hq))
          hu13_m0 (by omega) (by omega)
      have hu13_hr_out : HalfRow u13 w p (k + 1) dst (Ww + L + 1) := by
        intro i hi
        by_cases hilt : i < Ww + L
        · exact (read_away hu13_m0 (by omega) (.inl (by omega))).trans
            ((hu12_mem _).trans (by rw [hm3W] at hu10_hr_out; exact hu10_hr_out i hilt))
        · obtain rfl : i = Ww + L := by omega
          exact hu13_w
      have hu13_16 : u13.getReg .x16 = W dst :=
        (hu13_p .x16 (by decide)).trans ((hu12_p .x16 (by decide)).trans ((hu11_reg .x16).trans hu10_16))
      have hu13_pc : u13.pc = if Ww + L + 1 = S then pc + W 212 else pc + W 164 := by
        dsimp only [u13, SymState.toState_pc, pB0]
        simp only [dpVfP34BodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu12_11, hu12_28, W_add]
        rw [W_bne_iff (by omega) (by omega)]
        by_cases hdone : Ww + L + 1 = S
        · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hdone]
          simpa only [show 4 * (44 + 9) = 212 from rfl] using rel_pc pc 44 9
        · rw [decide_eq_true (by omega), if_pos rfl, if_neg hdone]
          simpa only [show 4 * (44 - 3) = 164 from rfl] using rel_pc_back pc 44 3 (by decide) (by decide)
      have hst13 : Steps im s ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * Ww + 12))
          ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * Ww + 12)) u13 :=
        Steps.of_eq (((hst10.trans hrFC).trans hrFl).trans hrB0) (by omega) (by omega)
      by_cases h1 : Ww + L + 1 = S
      · rw [if_pos h1] at hu13_pc
        have hcost : dpRowVfCost Ww L S =
            ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * Ww + 12)) + 5 := by
          dsimp only [dpRowVfCost, n2]; simp only [hSL, if_false, show Ww + L < S by omega, if_true]; omega
        rw [hcost]
        exact dpRowVf_finish hc hw (by omega) h12 h14 h15 hst13 hu13_pc hu13_pres_s hu13_16
          (by rw [hu13_11, h1]) (by rw [← h1]; exact hu13_hr_out) (by rw [← h1]; exact hu13_mem_s)
      · rw [if_neg h1] at hu13_pc
        have hu13_5 : u13.getReg .x5 = W (src + 8 * (D - (Ww + L + 1))) := by
          simp only [u13, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu12_5]
          rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
        have hu13_6 : u13.getReg .x6 = W (src + 8 * (D - (Ww + L + 1 - Ww))) := by
          simp only [u13, SymState.toState_getReg, dpVfP34BodyBlk.res, RegFile.get, E.eval, BinOp.eval, hu12_6, hu12_10]
          rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
        obtain ⟨u14, hrP4, hu14_pc, hu14_p4, hu14_11, hu14_w4, hu14_m4⟩ :=
          dpVf_p4_loop (CodeAt.sub hc 41 1 (by decide)) (CodeAt.sub hc 44 9 (by decide)) hw hl hSD
            (S - (Ww + L + 1)) (Ww + L + 1) u13 (by omega) (by omega) (by omega) hu13_pc
            hu13_5 hu13_6 hu13_11 (by simpa using hu13_7)
            ((hu13_p .x10 (by decide)).trans hu12_10)
            ((hu13_p .x28 (by decide)).trans hu12_28)
            ((hu13_p .x31 (by decide)).trans ((hu12_p .x31 (by decide)).trans ((hu11_reg .x31).trans hu10_31)))
            (hhr.keep hu13_mem_s hsz (by omega)) hs8 hd8 hsz hdz hsep
        have hcost : dpRowVfCost Ww L S =
            ((6 + 6 * Ww + 3 + dpVfP2Cost n2 + 1) + (7 + 10 * Ww + 12) +
              10 * (S - (Ww + L + 1))) + 5 := by
          dsimp only [dpRowVfCost, n2]; simp only [hSL, if_false, show Ww + L < S by omega, if_true]; omega
        rw [hcost]
        refine dpRowVf_finish hc hw (by omega) h12 h14 h15
          (Steps.of_eq (hst13.trans hrP4) (by omega) (by omega)) hu14_pc
          (hu13_pres_s.trans (hu14_p4.mono (by decide)) (fun _ h => h) (fun _ h => h))
          ((hu14_p4 .x16 (by decide)).trans hu13_16) hu14_11 ?_
          (mem_trans_single hu13_mem_s hu14_m4 (by omega) (by omega))
        intro i hi
        by_cases hiW : i < Ww + L + 1
        · exact (read_away hu14_m4 (by omega) (.inl (by omega))).trans (hu13_hr_out i hiW)
        · simpa only [show Ww + L + 1 + (i - (Ww + L + 1)) = i by omega] using hu14_w4 (i - (Ww + L + 1)) (by omega)

private theorem chainSpan_ge2 (W n : Nat) (hn : 2 ≤ n) :
    chainSpan W n = (n * (W - 1)) / 2 + 1 := by
  match n with
  | 0 | 1 => omega
  | k + 2 => rfl
private theorem chainStart_add_succ (W a b : Nat) :
    chainStart W ((a + 1) + b) = chainStart W (a + b) + chainSpan W (a + b) := by
  rw [show (a + 1) + b = (a + b) + 1 by omega]; rfl
def dpChainCost (W : Nat) : Nat → Nat
  | 0 => 4 + 4 * ((W - 1) / 2 + 2) + 1 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dpChainCost W cnt + 2 + 1 + dpRowVfCost W (chainSpan W k) (chainSpan W (k + 1)) + 2
private abbrev chHeadCode  : List (BitVec 32) := dpChainCode2.take 4
private abbrev chFill1Code : List (BitVec 32) := (dpChainCode2.drop 4).take 4
private abbrev chMidCode   : List (BitVec 32) := (dpChainCode2.drop 8).take 1
private abbrev chRampCode  : List (BitVec 32) := (dpChainCode2.drop 9).take 4
private abbrev chSetupCode : List (BitVec 32) := (dpChainCode2.drop 13).take 3
private abbrev chIterPre   : List (BitVec 32) := (dpChainCode2.drop 16).take 2
private abbrev chIterPost  : List (BitVec 32) := (dpChainCode2.drop 19).take 2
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
    intro dst s _ hpc h11 h5 h6 hd8 hdz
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
      simp only [u, SymState.toState_getMem, chFill1Blk.res, memEval, Addr.eval, E.eval, h11, h6,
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
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]; simpa only [show 4 * (4 + 4) = 32 from rfl] using rel_pc pc 4 4
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]; simpa only [show 4 * (4 + 0) = 16 from rfl] using rel_pc pc 4 0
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
        ih (dst + 8) u (by omega) hupc hu11 hu5 ((hu_pres .x20 (by decide)).trans h6) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] using htw j (by omega)
private theorem ch_ramp_loop {im : Image} {pc : Word} (hc : CodeAt im (pc + W 36) chRampCode)
    {W0 : Nat} (hW0 : W0 < 2 ^ 20) :
    ∀ (rem v dst : Nat) (s : MachineState), 1 ≤ rem → v + rem = W0 + 1 →
      s.pc = pc + W 36 → s.getReg .x11 = W dst → s.getReg .x20 = W v → s.getReg .x12 = W W0 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 52 ∧
        RegsPreserved [.x20, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧ t.getReg .x20 = W (v + rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = W (v + i)) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro v dst s _ hvW hpc h11 h6 h12 hd8 hdz
    let p1 := chRampBlk.res.pc.eval s + ((pc + W 36) - 0x1000#64)
    let u := chRampBlk.res.st.toState s p1
    have hrun : Steps im s 4 4 u := symRun_reloc chRampBlk rfl hc s hpc (by
      simp only [Result.obligs, chRampBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu6 : u.getReg .x20 = W (v + 1) := by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h6, W_add]
    have hu_pres : RegsPreserved [.x20, .x11] s u := SymState.regsPreserved rfl s p1
    have huw : u.getMem (W dst) = W v := by
      simp only [u, SymState.toState_getMem, chRampBlk.res, memEval, Addr.eval, E.eval, h11, h6,
        BitVec.add_zero, if_true]
    have humem : MemEqOutside [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) (by omega)
      intro kv hk
      simp only [chRampBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 52 else pc + W 36 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chRampBlk.res, E.eval, BinOp.eval, CmpOp.eval, h12, h6, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0 : r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (9 + 4) = 52 from rfl] using rel_pc pc 9 4
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (9 + 0) = 36 from rfl] using rel_pc pc 9 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, hu6, ?_, humem⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, ht20, htw, htmem⟩ :=
        ih (v + 1) (dst + 8) u (by omega) (by omega) hupc hu11 hu6 ((hu_pres .x12 (by decide)).trans h12)
          (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h),
        by rw [ht11]; exact congrArg W (by omega),
        by rw [ht20]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega, show v + 1 + j = v + (j + 1) by omega] using htw j (by omega)

theorem dpChain2_run {im : Image}
    (hcR : CodeAt im 0x2d44#64 dpRowVf) (hcC : CodeAt im 0x2ae0#64 dpChainCode2)
    {w p W0 cnt dst : Nat} {s : MachineState}
    (hw : 1 < w) (hW0 : 4 ≤ W0) (hW_le : W0 ≤ 54) (hcnt : 1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc : s.pc = 0x2ae0#64)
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
  set pcC : Word := 0x2ae0#64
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
  have hu1_pres : RegsPreserved [.x5, .x20, .x19] s u1 := SymState.regsPreserved rfl s pH
  have hu1_19 : u1.getReg .x19 = s.getReg .x1 := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval]
  have hu1_5 : u1.getReg .x5 = W ((W0 - 1) / 2 + 2) := by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_add, W_shr1 (by omega)]; exact congrArg W (by omega)
  have hu1_6 : u1.getReg .x20 = 1#64 := rfl
  obtain ⟨u2, hrF1, hu2_pc, hu2_pres, hu2_11, hu2_w, hu2_m⟩ :=
    ch_fill1_loop (CodeAt.sub hcC 4 4 (by decide)) ((W0 - 1) / 2 + 2) dst u1 (by omega) hu1_pc
      ((hu1_pres .x11 (by decide)).trans h11) hu1_5 hu1_6 hd8 (by have := hmono 2 (3 + cnt) (by omega); rw [hst2] at this; omega)
  let pM := chMidBlk.res.pc.eval u2 + ((pcC + W 32) - 0x1000#64)
  let u3 := chMidBlk.res.st.toState u2 pM
  have hrM : Steps im u2 1 1 u3 := symRun_reloc chMidBlk rfl (CodeAt.sub hcC 8 1 (by decide)) u2 hu2_pc trivial
  have hu3_pc : u3.pc = pcC + W 36 := by
    exact rel_pc pcC 8 1
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 pM
  have hu3_pres : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved rfl u2 pM
  have hu3_10 : u3.getReg .x10 = W (dst + 8 * chainStart W0 2) := by
    simp only [u3, SymState.toState_getReg, chMidBlk.res, RegFile.get, E.eval, hu2_11, hst2]
  obtain ⟨u4, hrRm, hu4_pc, hu4_pres, hu4_11, hu4_20, hu4_w, hu4_m⟩ :=
    ch_ramp_loop (CodeAt.sub hcC 9 4 (by decide)) (by omega) W0 1 (dst + 8 * chainStart W0 2) u3
      (by omega) (by omega) hu3_pc (by rw [hu3_pres .x11 (by decide), hu2_11, hst2])
      ((hu3_pres .x20 (by decide)).trans ((hu2_pres .x20 (by decide)).trans hu1_6))
      ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12)))
      (by omega) (by have := hmono 3 (3 + cnt) (by omega); rw [hst3] at this; rw [hst2]; omega)
  let pS := chSetupBlk.res.pc.eval u4 + ((pcC + W 52) - 0x1000#64)
  let u5 := chSetupBlk.res.st.toState u4 pS
  have hrS : Steps im u4 3 3 u5 := symRun_reloc chSetupBlk rfl (CodeAt.sub hcC 13 3 (by decide)) u4 hu4_pc trivial
  have hu5_pc : u5.pc = pcC + W 64 := by
    exact rel_pc pcC 13 3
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
  have hu5_20 : u5.getReg .x20 = W (W0 + 1) := by
    rw [hu5_pres .x20 (by decide), hu4_20]; exact congrArg W (by omega)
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
      v.pc = pcC + W 64 →
      v.getReg .x10 = W (dst + 8 * chainStart W0 (2 + j)) →
      v.getReg .x11 = W (dst + 8 * chainStart W0 (3 + j)) →
      v.getReg .x12 = W W0 →
      v.getReg .x13 = W (chainSpan W0 (2 + j)) →
      v.getReg .x14 = W (dpDegree w p (2 + j)) →
      v.getReg .x18 = W rem →
      v.getReg .x20 = W (W0 + 1) →
      (∀ r ≤ 2 + j, HalfRow v w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) →
      ∃ t, Steps im v (dpChainCost W0 cnt - dpChainCost W0 j)
          (dpChainCost W0 cnt - dpChainCost W0 j) t ∧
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
      have hw1_pc : w1.pc = pcC + W 72 := by
        exact rel_pc pcC 16 2
      have hw1_mem : ∀ q, w1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v pP
      have hw1_pres : RegsPreserved [.x15] v w1 := SymState.regsPreserved rfl v pP
      have hsp_le : chainSpan W0 (3 + j) ≤ chainStart W0 (3 + cnt) := by
        have hm4 := hmono (4 + j) (3 + cnt) (by omega)
        have hst4 : chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) :=
          chainStart_add_succ W0 3 j
        omega
      have hdeg_lt : (2 + j) * (W0 - 1) + W0 + 1 < 2 ^ 64 := by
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
      have hfCall : fetch im w1 = some (.base (.JAL .x1 540#21)) := by
        rw [CodeAt.fetch_at hcC 18 0x21c000ef#32 rfl w1 hw1_pc]; rfl
      have hrCall := step_jal hfCall
      let w2 := (w1.setReg .x1 (w1.pc + 4#64)).setPC (w1.pc + signExtend21 540#21)
      have hw2_pc : w2.pc = 0x2d44#64 := by
        change w1.pc + signExtend21 540#21 = 0x2d44#64
        rw [hw1_pc]; decide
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
        dpRowVf_run hcR (w := w) (p := p) (k := 2 + j) (src := dst + 8 * chainStart W0 (2 + j))
          (dst := dst + 8 * chainStart W0 (3 + j)) (L := chainSpan W0 (2 + j))
          (S := chainSpan W0 (3 + j)) hw hhl (by rw [hW_eq]; exact hspan_ge)
          (by rw [chainSpan_ge2 W0 (2 + j) (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]; have := Nat.mul_le_mul_right (W0 - 1) (show 2 + j ≤ 3 + j by omega); omega)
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
        exact bv_and_not1_of_mod4 (pc_add_mod4 (by decide) 76 (by decide))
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
      have hstep_cost : dpChainCost W0 (j + 1) = dpChainCost W0 j + 2 + 1 + dpRowVfCost W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2 := by
        change dpChainCost W0 j + 2 + 1 + dpRowVfCost W0 (chainSpan W0 (j + 2)) (chainSpan W0 (j + 2 + 1)) + 2 = _
        rw [show j + 2 = 2 + j by omega, show (2 + j) + 1 = 3 + j by omega]
      have hcost_mono : ∀ a b, a ≤ b → dpChainCost W0 a ≤ dpChainCost W0 b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => change dpChainCost W0 a ≤ dpChainCost W0 _ + 2 + 1 + _ + 2; omega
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
            hw4_18 ((hw4_pres_v .x20 (by decide)).trans v20) (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw4_rows)
        refine ⟨t, Steps.of_eq ((((hrP.trans hrCall).trans hrRow).trans hrPo).trans hrt)
          (by have := hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega)
          (by have := hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega),
          htpc, hw4_pres_v.trans htpres (fun _ h => h) (fun _ h => h),
          ht10, ht11, ht12, ht13, ht14, htrows,
          mem_trans_single hw4_m (by simpa only [show 3 + (j + 1) = 4 + j by omega] using htm)
            (by have := hmono (3 + j) (4 + j) (by omega); omega)
            (by have := hmono (4 + j) (3 + cnt) (by omega); omega)⟩
  obtain ⟨u6, hrL, hu6_pc, hu6_pres, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows, hu6_m⟩ :=
    hloop cnt 0 u5 hcnt (Nat.zero_add cnt) hu5_pc hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_18 hu5_20 hu5_rows
  have hfRet : fetch im u6 = some (.base (.JALR .x0 .x19 0#12)) := by
    rw [CodeAt.fetch_at hcC 21 0x00098067#32 rfl u6 hu6_pc]; rfl
  have hrRet := step_jalr0 hfRet
  have hu6_19 : u6.getReg .x19 = s.getReg .x1 :=
    (hu6_pres .x19 (by decide)).trans hu5_19
  have hbase_cost : 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + (dpChainCost W0 cnt - dpChainCost W0 0) + 1 = dpChainCost W0 cnt := by
    have h0 : ∀ n, dpChainCost W0 0 ≤ dpChainCost W0 n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ c ih => change dpChainCost W0 0 ≤ dpChainCost W0 c + 2 + 1 + _ + 2; omega
    have h0c := h0 cnt
    have hdef0 : dpChainCost W0 0 = 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1 := rfl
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
private abbrev ba0Code   : List (BitVec 32) := bdpH0.take 3
private abbrev ba1Code   : List (BitVec 32) := (bdpH1.drop 1).take 1
private abbrev ba2aCode  : List (BitVec 32) := bdpH2.take 3
private abbrev ba2bCode  : List (BitVec 32) := bdpEnd3
private abbrev ba3Code   : List (BitVec 32) := (buildAllDpMid.drop 1).take 1
private abbrev ba4Code   : List (BitVec 32) := (buildAllDpMid.drop 3).take 2
private abbrev ba5Code   : List (BitVec 32) := buildAllDpH1.take 1
private abbrev ba6Code   : List (BitVec 32) := (buildAllDpH1.drop 2).take 1
private abbrev ba7Code   : List (BitVec 32) := (buildAllDpH1.drop 4).take 3
private abbrev ba8Code   : List (BitVec 32) := (buildAllDpH1.drop 8).take 1
private abbrev ba9Code   : List (BitVec 32) := buildAllDpH4.take 1
private abbrev ba10Code  : List (BitVec 32) := buildAllDpTailBlock.take 3
private abbrev ba11Code  : List (BitVec 32) := (buildAllDpH2.drop 1).take 4
private abbrev ba12Code  : List (BitVec 32) := (buildAllDpH2.drop 6).take 1
private abbrev ba13Code  : List (BitVec 32) := (buildAllDpTail2.drop 1).take 1
private abbrev ba14Code  : List (BitVec 32) := (buildAllDpTail2.drop 3).take 2
shrincs_block ba0Blk   := symRun {} ba0Code   0x1000#64 3
shrincs_block ba1Blk   := symRun {} ba1Code   0x1000#64 1
shrincs_block ba2aBlk  := symRun {} ba2aCode  0x1000#64 3
shrincs_block ba2bBlk  := symRun {} ba2bCode  0x1000#64 3
shrincs_block ba3Blk   := symRun {} ba3Code   0x1000#64 1
shrincs_block ba4Blk   := symRun {} ba4Code   0x1000#64 2
shrincs_block ba5Blk   := symRun {} ba5Code   0x1000#64 1
shrincs_block ba6Blk   := symRun {} ba6Code   0x1000#64 1
shrincs_block ba7Blk   := symRun {} ba7Code   0x1000#64 3
shrincs_block ba8Blk   := symRun {} ba8Code   0x1000#64 1
shrincs_block ba9Blk   := symRun {} ba9Code   0x1000#64 1
shrincs_block ba10Blk  := symRun {} ba10Code  0x1000#64 3
shrincs_block ba11Blk  := symRun {} ba11Code  0x1000#64 4
shrincs_block ba12Blk  := symRun {} ba12Code  0x1000#64 1
shrincs_block ba13Blk  := symRun {} ba13Code  0x1000#64 1
shrincs_block ba14Blk  := symRun {} ba14Code  0x1000#64 2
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

private theorem step_j {im : Image} {s : MachineState} {imm : BitVec 21} {dst : Word}
    (hf : fetch im s = some (.base (.JAL .x0 imm))) (hd : s.pc + signExtend21 imm = dst) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = dst ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ q, t.getMem q = s.getMem q) :=
  ⟨_, step_jal hf, by change s.pc + signExtend21 imm = dst; exact hd,
    fun r => if h0 : r = .x0 then by subst h0; rfl else jal_getReg_ne h0, fun _ => jal_getMem⟩

theorem buildAllDp2_run {im : Image}
    (hcCopy : CodeAt im 0x1fa0#64 copyWordsCode)
    (hcRow : CodeAt im 0x2d44#64 dpRowVf)
    (hcChain : CodeAt im 0x2ae0#64 dpChainCode2)
    (hcTB : CodeAt im 0x2b38#64 buildAllDpTailBlock)
    (hcEnd3 : CodeAt im 0x2b48#64 bdpEnd3)
    (hcMid : CodeAt im 0x2b54#64 buildAllDpMid)
    (hcH0 : CodeAt im 0x183c#64 bdpH0)
    (hcH1b : CodeAt im 0x18c0#64 bdpH1)
    (hcH2b : CodeAt im 0x1c2c#64 bdpH2)
    (hcH1 : CodeAt im 0x2764#64 buildAllDpH1)
    (hcH4 : CodeAt im 0x25ec#64 buildAllDpH4)
    (hcH2 : CodeAt im 0x13f0#64 buildAllDpH2)
    (hcT : CodeAt im 0x27b4#64 buildAllDpTail2)
    {s : MachineState} (hpc : s.pc = 0x183c#64) (h2 : s.getReg .x2 = W 0xffffc6) (h10 : s.getReg .x10 = W 0xff4a38) :
    ∃ t, Steps im s 63482 63482 t ∧ t.pc = 0x2b70#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = W 0xfffca0 ∧
      t.getReg .x11 = W 0xff2568 ∧ t.getReg .x5 = W 6 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  set pcH0 : Word := 0x183c#64
  set pcH1b : Word := 0x18c0#64
  set pcH2b : Word := 0x1c2c#64
  set pcEnd3 : Word := 0x2b48#64
  set pcTB : Word := 0x2b38#64
  set pcMid : Word := 0x2b54#64
  set pcH1 : Word := 0x2764#64
  set pcH4 : Word := 0x25ec#64
  set pcH2 : Word := 0x13f0#64
  -- Step 0: ba0 (3w @ H0[0..3)) + j H1b @ H0[3] + jal dpChain @ H1b[0] (DP43 rows 0..10)
  have hr0 := symRun_reloc ba0Blk rfl (by simpa [ba0Code] using CodeAt.sub hcH0 0 3 (by decide)) s hpc trivial
  let u0a := ba0Blk.res.st.toState s (ba0Blk.res.pc.eval s + (pcH0 - 0x1000#64))
  have hu0a_pc : u0a.pc = pcH0 + W 12 := bv_reloc_pc0 pcH0 12
  have hu0a_m : ∀ q, u0a.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0a_pres : RegsPreserved [.x11, .x12, .x18] s u0a := SymState.regsPreserved rfl s _
  have hu0a_11 : u0a.getReg .x11 = W 0xff4a40 := by
    simp only [u0a, SymState.toState_getReg, ba0Blk.res, RegFile.get, E.eval, BinOp.eval, h10]; decide
  obtain ⟨u0, hj0j, hu0_pc, hu0_r, hu0_m'⟩ := step_j (imm := 120#21) (dst := pcH1b)
    (by rw [CodeAt.fetch_at hcH0 3 0x0780006f#32 rfl u0a hu0a_pc]; rfl)
    (by rw [hu0a_pc]; decide)
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := fun q => (hu0_m' q).trans (hu0a_m q)
  have hu0_pres : RegsPreserved [.x11, .x12, .x18] s u0 := fun r hr => (hu0_r r).trans (hu0a_pres r hr)
  have hf0 : fetch im u0 = some (.base (.JAL .x1 4640#21)) := by
    rw [CodeAt.fetch_at hcH1b 0 0x220010ef#32 rfl u0 hu0_pc]; rfl
  have hj0 := step_jal hf0
  let v0 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 4640#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain2_run hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 4640#21 = 0x2ae0#64; rw [hu0_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x11).trans hu0a_11))
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x12).trans rfl))
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x18).trans rfl)) (by decide) (by decide)
  have hs1_pc' : s1.pc = pcH1b + W 4 := jal_ret_eq hs1_pc (by decide) pcH1b hu0_pc (by decide)
  have hs1_2 : s1.getReg .x2 = s.getReg .x2 :=
    (hs1_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans (hu0_pres .x2 (by decide)))
  -- Step 1: ba1 (1w @ H1b[1]) + jal dpRow @ H1b[2] (DP43 row 11, S = 399) + j H2b @ H1b[3]
  have hr1a := symRun_reloc ba1Blk rfl (CodeAt.sub hcH1b 1 1 (by decide)) s1 hs1_pc' trivial
  let u1 := ba1Blk.res.st.toState s1 (ba1Blk.res.pc.eval s1 + ((pcH1b + W 4) - 0x1000#64))
  have hu1_pc : u1.pc = pcH1b + W 8 := rel_pc pcH1b 1 1
  have hu1_m : ∀ q, u1.getMem q = s1.getMem q := SymState.memEq_of_nil rfl s1 _
  have hu1_pres : RegsPreserved [.x15] s1 u1 := SymState.regsPreserved rfl s1 _
  have hf1 : fetch im u1 = some (.base (.JAL .x1 5244#21)) := by
    rw [CodeAt.fetch_at hcH1b 2 0x47c010ef#32 rfl u1 hu1_pc]; rfl
  have hj1 := step_jal hf1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 5244#21)
  obtain ⟨s2a, hr2, hs2a_pc, hs2a_pres, _, hs2a_11, _, _, _, _, hs2a_row, hs2a_m⟩ :=
    dpRowVf_run hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 5244#21 = 0x2d44#64; rw [hu1_pc]; decide)
      ((hu1_pres .x10 (by decide)).trans hs1_10)
      ((hu1_pres .x11 (by decide)).trans hs1_11)
      ((hu1_pres .x12 (by decide)).trans hs1_12)
      ((hu1_pres .x13 (by decide)).trans hs1_13)
      ((hu1_pres .x14 (by decide)).trans hs1_14) rfl
      (fun i hi => (hu1_m _).trans (hs1_rows 10 (by decide) i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs2a_pc' : s2a.pc = pcH1b + W 12 := jal_ret_eq hs2a_pc (by decide) (pcH1b + W 8) hu1_pc (by decide)
  obtain ⟨s2, hj1j, hs2_pc', hs2_r, hs2_m'⟩ := step_j (imm := 864#21) (dst := pcH2b)
    (by rw [CodeAt.fetch_at hcH1b 3 0x3600006f#32 rfl s2a hs2a_pc']; rfl)
    (by rw [hs2a_pc']; decide)
  have hs2_11 : s2.getReg .x11 = W (0xff4a40 + 8 * 1166 + 8 * 399) := (hs2_r .x11).trans hs2a_11
  have hs2_2 : s2.getReg .x2 = s.getReg .x2 :=
    (hs2_r .x2).trans ((hs2a_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu1_pres .x2 (by decide)).trans hs1_2)))
  have hs2_m_s : MemEqOutside [(0xff4a40, 0xff7b28)] s s2 :=
    mem_trans_single (fun q hq => (hs1_m q hq).trans (hu0_m q))
      (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q))) (by decide) (by decide)
  have hs2_dp43 : DataAt (dpBytes 43 0 11) 0xff4a40 s2 :=
    dpPack_43_data
      (fun r hr => (hs1_rows r hr).keep (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q)))
        (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (fun i hi => (hs2_m' _).trans (hs2a_row i hi))
  have hs2_row9 : HalfRow s2 43 9 9 0xff6228 190 :=
    (hs1_rows 9 (by decide)).keep (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q))) (by decide) (.inl (by decide))
  -- Step 2: ba2a (3w @ H2b[0..3)) + j pcEnd3 @ H2b[3] + ba2b (3w @ pcEnd3 -> falls into pcMid) + jal dpRow (DP43_TAIL row 10)
  have hr2a := symRun_reloc ba2aBlk rfl (by simpa [ba2aCode] using CodeAt.sub hcH2b 0 3 (by decide)) s2 hs2_pc' trivial
  let u2a := ba2aBlk.res.st.toState s2 (ba2aBlk.res.pc.eval s2 + (pcH2b - 0x1000#64))
  have hu2a_pc : u2a.pc = pcH2b + W 12 := bv_reloc_pc0 pcH2b 12
  have hu2a_m : ∀ q, u2a.getMem q = s2.getMem q := SymState.memEq_of_nil rfl s2 _
  have hu2a_pres : RegsPreserved [.x10, .x12] s2 u2a := SymState.regsPreserved rfl s2 _
  obtain ⟨u2b, hj2j, hu2b_pc, hu2b_r, hu2b_m'⟩ := step_j (imm := 3856#21) (dst := pcEnd3)
    (by rw [CodeAt.fetch_at hcH2b 3 0x7110006f#32 rfl u2a hu2a_pc]; rfl)
    (by rw [hu2a_pc]; decide)
  have hr2b := symRun_reloc ba2bBlk rfl hcEnd3 u2b hu2b_pc trivial
  let u2 := ba2bBlk.res.st.toState u2b (ba2bBlk.res.pc.eval u2b + (pcEnd3 - 0x1000#64))
  have hu2_pc : u2.pc = pcMid := by
    change (0x1000#64 + 12#64) + (pcEnd3 - 0x1000#64) = pcMid; decide
  have hu2_m : ∀ q, u2.getMem q = s2.getMem q := fun q => (SymState.memEq_of_nil rfl u2b _ q).trans ((hu2b_m' q).trans (hu2a_m q))
  have hu2_p2b : RegsPreserved [.x13, .x14, .x15] u2b u2 := SymState.regsPreserved rfl u2b _
  have hu2_pres : RegsPreserved [.x10, .x12, .x13, .x14, .x15] s2 u2 :=
    fun r hr => (hu2_p2b r (by intro h; apply hr; simp at h ⊢; tauto)).trans
      ((hu2b_r r).trans (hu2a_pres r (by intro h; apply hr; simp at h ⊢; tauto)))
  have hf2 : fetch im u2 = some (.base (.JAL .x1 496#21)) := by
    rw [CodeAt.fetch_at hcMid 0 0x1f0000ef#32 rfl u2 hu2_pc]; rfl
  have hj2 := step_jal hf2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 496#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRowVf_run hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 496#21 = 0x2d44#64; rw [hu2_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu2_p2b .x10 (by decide)).trans ((hu2b_r .x10).trans rfl)))
      ((jal_getReg_ne (by decide)).trans ((hu2_pres .x11 (by decide)).trans hs2_11))
      ((jal_getReg_ne (by decide)).trans ((hu2_p2b .x12 (by decide)).trans ((hu2b_r .x12).trans rfl)))
      ((jal_getReg_ne (by decide)).trans rfl)
      ((jal_getReg_ne (by decide)).trans rfl)
      ((jal_getReg_ne (by decide)).trans rfl)
      (fun i hi => (hu2_m _).trans (hs2_row9 i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs3_pc' : s3.pc = pcMid + W 4 := jal_ret_eq hs3_pc (by decide) pcMid hu2_pc (by decide)
  have hs3_2 : s3.getReg .x2 = s.getReg .x2 :=
    (hs3_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu2_pres .x2 (by decide)).trans hs2_2))
  -- Step 3: ba3 (1w @ pcMid[1]) + jal dpRow (DP43_TAIL row 11)
  have hr3a := symRun_reloc ba3Blk rfl (CodeAt.sub hcMid 1 1 (by decide)) s3 hs3_pc' trivial
  let u3 := ba3Blk.res.st.toState s3 (ba3Blk.res.pc.eval s3 + ((pcMid + W 4) - 0x1000#64))
  have hu3_pc : u3.pc = pcMid + W 8 := rel_pc pcMid 1 1
  have hu3_m : ∀ q, u3.getMem q = s3.getMem q := SymState.memEq_of_nil rfl s3 _
  have hu3_pres : RegsPreserved [.x15] s3 u3 := SymState.regsPreserved rfl s3 _
  have hf3 : fetch im u3 = some (.base (.JAL .x1 488#21)) := by
    rw [CodeAt.fetch_at hcMid 2 0x1e8000ef#32 rfl u3 hu3_pc]; rfl
  have hj3 := step_jal hf3
  let v3 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 488#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRowVf_run hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 488#21 = 0x2d44#64; rw [hu3_pc]; decide)
      ((hu3_pres .x10 (by decide)).trans hs3_10)
      ((hu3_pres .x11 (by decide)).trans hs3_11)
      ((hu3_pres .x12 (by decide)).trans hs3_12)
      ((hu3_pres .x13 (by decide)).trans hs3_13)
      ((hu3_pres .x14 (by decide)).trans hs3_14) rfl
      (fun i hi => (hu3_m _).trans (hs3_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs4_pc' : s4.pc = pcMid + W 12 := jal_ret_eq hs4_pc (by decide) (pcMid + W 8) hu3_pc (by decide)
  have hs4_2 : s4.getReg .x2 = s.getReg .x2 :=
    (hs4_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu3_pres .x2 (by decide)).trans hs3_2))
  have hs4_m_s2 : MemEqOutside [(0xff7b28, 0xff8e30)] s2 s4 :=
    mem_trans_single (fun q hq => (hu3_m q).trans ((hs3_m q hq).trans (hu2_m q))) hs4_m (by decide) (by decide)
  have hs4_mid : DataAt DpBoot.middle 0xff7b28 s4 :=
    middle_data (hs3_row.keep (fun q hq => (hs4_m q hq).trans (hu3_m q)) (by decide) (.inl (by decide))) hs4_row
  -- Step 4: ba4 (2w @ pcMid[3..5)) + jal dpChain (DP54_CUT1 rows 0..9)
  have hr4a := symRun_reloc ba4Blk rfl (CodeAt.sub hcMid 3 2 (by decide)) s4 hs4_pc' trivial
  let u4 := ba4Blk.res.st.toState s4 (ba4Blk.res.pc.eval s4 + ((pcMid + W 12) - 0x1000#64))
  have hu4_pc : u4.pc = pcMid + W 20 := rel_pc pcMid 3 2
  have hu4_m : ∀ q, u4.getMem q = s4.getMem q := SymState.memEq_of_nil rfl s4 _
  have hu4_pres : RegsPreserved [.x12, .x18] s4 u4 := SymState.regsPreserved rfl s4 _
  have hf4 : fetch im u4 = some (.base (.JAL .x1 2097016#21)) := by
    rw [CodeAt.fetch_at hcMid 5 0xf79ff0ef#32 rfl u4 hu4_pc]; rfl
  have hj4 := step_jal hf4
  let v4 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2097016#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain2_run hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2097016#21 = 0x2ae0#64; rw [hu4_pc]; decide)
      ((hu4_pres .x11 (by decide)).trans hs4_11) rfl rfl (by decide) (by decide)
  have hs5_pc' : s5.pc = pcMid + W 24 := jal_ret_eq hs5_pc (by decide) (pcMid + W 20) hu4_pc (by decide)
  have hs5_2 : s5.getReg .x2 = s.getReg .x2 :=
    (hs5_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu4_pres .x2 (by decide)).trans hs4_2))
  -- Bridge pcMid[6] @ 0x2b6c -> H1 @ 0x2764
  obtain ⟨s5j, hj4j, hs5j_pc, hs5j_r, hs5j_m⟩ := step_j (imm := 2096120#21) (dst := pcH1)
    (by rw [CodeAt.fetch_at hcMid 6 0xbf9ff06f#32 rfl s5 hs5_pc']; rfl)
    (by rw [hs5_pc']; decide)
  -- Step 5: ba5 (1w @ H1[0]) + jal dpRow (DP54_CUT1 row 10)
  have hr5a := symRun_reloc ba5Blk rfl (by simpa [ba5Code] using CodeAt.sub hcH1 0 1 (by decide)) s5j hs5j_pc trivial
  let u5 := ba5Blk.res.st.toState s5j (ba5Blk.res.pc.eval s5j + (pcH1 - 0x1000#64))
  have hu5_pc : u5.pc = pcH1 + W 4 := bv_reloc_pc0 pcH1 4
  have hu5_m : ∀ q, u5.getMem q = s5.getMem q := fun q => (SymState.memEq_of_nil rfl s5j _ q).trans (hs5j_m q)
  have hu5_pres : RegsPreserved [.x15] s5 u5 := fun r hr => (SymState.regsPreserved rfl s5j _ r hr).trans (hs5j_r r)
  have hf5 : fetch im u5 = some (.base (.JAL .x1 1500#21)) := by
    rw [CodeAt.fetch_at hcH1 1 0x5dc000ef#32 rfl u5 hu5_pc]; rfl
  have hj5 := step_jal hf5
  let v5 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 1500#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 1500#21 = 0x2d44#64; rw [hu5_pc]; decide)
      ((hu5_pres .x10 (by decide)).trans hs5_10)
      ((hu5_pres .x11 (by decide)).trans hs5_11)
      ((hu5_pres .x12 (by decide)).trans hs5_12)
      ((hu5_pres .x13 (by decide)).trans hs5_13)
      ((hu5_pres .x14 (by decide)).trans hs5_14) rfl
      (fun i hi => (hu5_m _).trans (hs5_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs6_pc' : s6.pc = pcH1 + W 8 := jal_ret_eq hs6_pc (by decide) (pcH1 + W 4) hu5_pc (by decide)
  have hs6_2 : s6.getReg .x2 = s.getReg .x2 :=
    (hs6_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu5_pres .x2 (by decide)).trans hs5_2))
  -- Step 6: ba6 (1w @ H1[2]) + jal dpRow (DP54_CUT1 row 11)
  have hr6a := symRun_reloc ba6Blk rfl (CodeAt.sub hcH1 2 1 (by decide)) s6 hs6_pc' trivial
  let u6 := ba6Blk.res.st.toState s6 (ba6Blk.res.pc.eval s6 + ((pcH1 + W 8) - 0x1000#64))
  have hu6_pc : u6.pc = pcH1 + W 12 := rel_pc pcH1 2 1
  have hu6_m : ∀ q, u6.getMem q = s6.getMem q := SymState.memEq_of_nil rfl s6 _
  have hu6_pres : RegsPreserved [.x12] s6 u6 := SymState.regsPreserved rfl s6 _
  have hf6 : fetch im u6 = some (.base (.JAL .x1 1492#21)) := by
    rw [CodeAt.fetch_at hcH1 3 0x5d4000ef#32 rfl u6 hu6_pc]; rfl
  have hj6 := step_jal hf6
  let v6 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 1492#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, hs7_12, _, _, _, hs7_row, hs7_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 1492#21 = 0x2d44#64; rw [hu6_pc]; decide)
      ((hu6_pres .x10 (by decide)).trans hs6_10)
      ((hu6_pres .x11 (by decide)).trans hs6_11)
      rfl ((hu6_pres .x13 (by decide)).trans hs6_13)
      ((hu6_pres .x14 (by decide)).trans hs6_14)
      ((hu6_pres .x15 (by decide)).trans hs6_15)
      (fun i hi => (hu6_m _).trans (hs6_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs7_pc' : s7.pc = pcH1 + W 16 := jal_ret_eq hs7_pc (by decide) (pcH1 + W 12) hu6_pc (by decide)
  have hs7_2 : s7.getReg .x2 = s.getReg .x2 :=
    (hs7_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu6_pres .x2 (by decide)).trans hs6_2))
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
  -- Step 7: ba7 (3w @ H1[4..7)) + jal dpChain (PD p=0 rows 0..9)
  have hr7a := symRun_reloc ba7Blk rfl (CodeAt.sub hcH1 4 3 (by decide)) s7 hs7_pc' trivial
  let u7 := ba7Blk.res.st.toState s7 (ba7Blk.res.pc.eval s7 + ((pcH1 + W 16) - 0x1000#64))
  have hu7_pc : u7.pc = pcH1 + W 28 := rel_pc pcH1 4 3
  have hu7_m : ∀ q, u7.getMem q = s7.getMem q := SymState.memEq_of_nil rfl s7 _
  have hu7_pres : RegsPreserved [.x11, .x18] s7 u7 := SymState.regsPreserved rfl s7 _
  have hf7 : fetch im u7 = some (.base (.JAL .x1 864#21)) := by
    rw [CodeAt.fetch_at hcH1 7 0x360000ef#32 rfl u7 hu7_pc]; rfl
  have hj7 := step_jal hf7
  let v7 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 864#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain2_run hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      (by decide) (by decide) (by decide) (by decide) (fun j _ => by unfold widthAt; rfl)
      (by change u7.pc + signExtend21 864#21 = 0x2ae0#64; rw [hu7_pc]; decide)
      rfl ((hu7_pres .x12 (by decide)).trans hs7_12) rfl (by decide) (by decide)
  have hs8_pc' : s8.pc = pcH1 + W 32 := jal_ret_eq hs8_pc (by decide) (pcH1 + W 28) hu7_pc (by decide)
  have hs8_2 : s8.getReg .x2 = s.getReg .x2 :=
    (hs8_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu7_pres .x2 (by decide)).trans hs7_2))
  -- Step 8: ba8 (1w @ H1[8]) + jal dpRow (PD p=0 row 10: S = 439)
  have hr8a := symRun_reloc ba8Blk rfl (CodeAt.sub hcH1 8 1 (by decide)) s8 hs8_pc' trivial
  let u8 := ba8Blk.res.st.toState s8 (ba8Blk.res.pc.eval s8 + ((pcH1 + W 32) - 0x1000#64))
  have hu8_pc : u8.pc = pcH1 + W 36 := rel_pc pcH1 8 1
  have hu8_m : ∀ q, u8.getMem q = s8.getMem q := SymState.memEq_of_nil rfl s8 _
  have hu8_pres : RegsPreserved [.x15] s8 u8 := SymState.regsPreserved rfl s8 _
  have hf8 : fetch im u8 = some (.base (.JAL .x1 1468#21)) := by
    rw [CodeAt.fetch_at hcH1 9 0x5bc000ef#32 rfl u8 hu8_pc]; rfl
  have hj8 := step_jal hf8
  let v8 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 1468#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 1468#21 = 0x2d44#64; rw [hu8_pc]; decide)
      ((hu8_pres .x10 (by decide)).trans hs8_10)
      ((hu8_pres .x11 (by decide)).trans hs8_11)
      ((hu8_pres .x12 (by decide)).trans hs8_12)
      ((hu8_pres .x13 (by decide)).trans hs8_13)
      ((hu8_pres .x14 (by decide)).trans hs8_14) rfl
      (fun i hi => (hu8_m _).trans (hs8_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs9_pc' : s9.pc = pcH1 + W 40 := jal_ret_eq hs9_pc (by decide) (pcH1 + W 36) hu8_pc (by decide)
  have hs9_2 : s9.getReg .x2 = s.getReg .x2 :=
    (hs9_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu8_pres .x2 (by decide)).trans hs8_2))
  -- Bridge H1[10] @ 0x278c -> H4 @ 0x25ec
  obtain ⟨s9j, hj8j, hs9j_pc, hs9j_r, hs9j_m⟩ := step_j (imm := 2096736#21) (dst := pcH4)
    (by rw [CodeAt.fetch_at hcH1 10 0xe61ff06f#32 rfl s9 hs9_pc']; rfl)
    (by rw [hs9_pc']; decide)
  -- Step 9: ba9 (1w @ H4[0]) + jal dpRow (PD p=0 row 11: S = 449)
  have hr9a := symRun_reloc ba9Blk rfl (by simpa [ba9Code] using CodeAt.sub hcH4 0 1 (by decide)) s9j hs9j_pc trivial
  let u9 := ba9Blk.res.st.toState s9j (ba9Blk.res.pc.eval s9j + (pcH4 - 0x1000#64))
  have hu9_pc : u9.pc = pcH4 + W 4 := bv_reloc_pc0 pcH4 4
  have hu9_m : ∀ q, u9.getMem q = s9.getMem q := fun q => (SymState.memEq_of_nil rfl s9j _ q).trans (hs9j_m q)
  have hu9_pres : RegsPreserved [.x15] s9 u9 := fun r hr => (SymState.regsPreserved rfl s9j _ r hr).trans (hs9j_r r)
  have hf9 : fetch im u9 = some (.base (.JAL .x1 1876#21)) := by
    rw [CodeAt.fetch_at hcH4 1 0x754000ef#32 rfl u9 hu9_pc]; rfl
  have hj9 := step_jal hf9
  let v9 := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 1876#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, hs10_11, hs10_12, _, _, _, hs10_row, hs10_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 1876#21 = 0x2d44#64; rw [hu9_pc]; decide)
      ((hu9_pres .x10 (by decide)).trans hs9_10)
      ((hu9_pres .x11 (by decide)).trans hs9_11)
      ((hu9_pres .x12 (by decide)).trans hs9_12)
      ((hu9_pres .x13 (by decide)).trans hs9_13)
      ((hu9_pres .x14 (by decide)).trans hs9_14) rfl
      (fun i hi => (hu9_m _).trans (hs9_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs10_pc' : s10.pc = pcH4 + W 8 := jal_ret_eq hs10_pc (by decide) (pcH4 + W 4) hu9_pc (by decide)
  have hs10_2 : s10.getReg .x2 = s.getReg .x2 :=
    (hs10_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu9_pres .x2 (by decide)).trans hs9_2))
  have hs10_m_s7 : MemEqOutside [(0xfea4e0, 0xfee580)] s7 s10 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu8_m q).trans ((hs8_m q hq).trans (hu7_m q)))
      (fun q hq => (hu9_m q).trans (hs9_m q hq)) (by decide) (by decide)) hs10_m (by decide) (by decide)
  have hs10_m_s8 : MemEqOutside [(0xfec9c0, 0xfee580)] s8 s10 :=
    mem_trans_single (fun q hq => (hu9_m q).trans ((hs9_m q hq).trans (hu8_m q))) hs10_m (by decide) (by decide)
  have hs10_spec0 : DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 s10 :=
    dataAt_pd_spec0
      (fun r hr => (hs8_rows r hr).keep hs10_m_s8 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs9_row.keep (fun q hq => (hs10_m q hq).trans (hu9_m q)) (by decide) (.inl (by decide))) hs10_row
  -- Bridge H4[2] @ 0x25f4 -> pcTB @ 0x2b38
  obtain ⟨s10j, hj9j, hs10j_pc, hs10j_r, hs10j_m⟩ := step_j (imm := 1348#21) (dst := pcTB)
    (by rw [CodeAt.fetch_at hcH4 2 0x5440006f#32 rfl s10 hs10_pc']; rfl)
    (by rw [hs10_pc']; decide)
  -- Step 10: ba10 (3w @ pcTB[0..3)) + j pcH2 @ pcTB[3] + jal copyWords @ H2[0] (copy 961 words 0xff8e30 -> 0xfee580)
  have hr10a := symRun_reloc ba10Blk rfl (by simpa [ba10Code] using CodeAt.sub hcTB 0 3 (by decide)) s10j hs10j_pc trivial
  let u10a := ba10Blk.res.st.toState s10j (ba10Blk.res.pc.eval s10j + (pcTB - 0x1000#64))
  have hu10a_pc : u10a.pc = pcTB + W 12 := bv_reloc_pc0 pcTB 12
  have hu10a_m : ∀ q, u10a.getMem q = s10.getMem q := fun q => (SymState.memEq_of_nil rfl s10j _ q).trans (hs10j_m q)
  have hu10a_pres : RegsPreserved [.x5, .x10] s10 u10a := fun r hr => (SymState.regsPreserved rfl s10j _ r hr).trans (hs10j_r r)
  obtain ⟨u10, hj10j, hu10_pc, hu10_r, hu10_m'⟩ := step_j (imm := 2091180#21) (dst := pcH2)
    (by rw [CodeAt.fetch_at hcTB 3 0x8adfe06f#32 rfl u10a hu10a_pc]; rfl)
    (by rw [hu10a_pc]; decide)
  have hu10_m : ∀ q, u10.getMem q = s10.getMem q := fun q => (hu10_m' q).trans (hu10a_m q)
  have hu10_pres : RegsPreserved [.x5, .x10] s10 u10 := fun r hr => (hu10_r r).trans (hu10a_pres r hr)
  have hf10 : fetch im u10 = some (.base (.JAL .x1 2992#21)) := by
    rw [CodeAt.fetch_at hcH2 0 0x3b1000ef#32 rfl u10 hu10_pc]; rfl
  have hj10 := step_jal hf10
  let v10 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2992#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (by change u10.pc + signExtend21 2992#21 = 0x1fa0#64; rw [hu10_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu10_r .x10).trans rfl))
      ((jal_getReg_ne (by decide)).trans ((hu10_pres .x11 (by decide)).trans hs10_11))
      ((jal_getReg_ne (by decide)).trans ((hu10_r .x5).trans rfl)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hs11_pc' : s11.pc = pcH2 + W 4 := jal_ret_eq hs11_pc (by decide) pcH2 hu10_pc (by decide)
  have hs11_2 : s11.getReg .x2 = s.getReg .x2 :=
    (hs11_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu10_pres .x2 (by decide)).trans hs10_2))
  have hs11_12 : s11.getReg .x12 = W (widthAt 54 8 8) :=
    (hs11_pres .x12 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu10_pres .x12 (by decide)).trans hs10_12))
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
  -- Step 11: ba11 (4w @ H2[1..5)) + jal dpRow @ H2[5] (PD p=8 row 9, S=396; a2=53 preserved by copyWords!)
  have hr11a := symRun_reloc ba11Blk rfl (CodeAt.sub hcH2 1 4 (by decide)) s11 hs11_pc' trivial
  let u11 := ba11Blk.res.st.toState s11 (ba11Blk.res.pc.eval s11 + ((pcH2 + W 4) - 0x1000#64))
  have hu11_pc : u11.pc = pcH2 + W 20 := rel_pc pcH2 1 4
  have hu11_m : ∀ q, u11.getMem q = s11.getMem q := SymState.memEq_of_nil rfl s11 _
  have hu11_pres : RegsPreserved [.x10, .x13, .x14, .x15] s11 u11 := SymState.regsPreserved rfl s11 _
  have hu11_10 : u11.getReg .x10 = W 0xfefce0 := by
    simp only [u11, SymState.toState_getReg, ba11Blk.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hf11 : fetch im u11 = some (.base (.JAL .x1 6464#21)) := by
    rw [CodeAt.fetch_at hcH2 5 0x141010ef#32 rfl u11 hu11_pc]; rfl
  have hj11 := step_jal hf11
  let v11 := (u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 6464#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, hs12_10, hs12_11, hs12_12, hs12_13, hs12_14, _, hs12_row, hs12_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 6464#21 = 0x2d44#64; rw [hu11_pc]; decide)
      hu11_10 ((hu11_pres .x11 (by decide)).trans hs11_11)
      ((hu11_pres .x12 (by decide)).trans hs11_12) rfl rfl rfl
      (fun i hi => (hu11_m _).trans (hs11_p8_rows 8 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs12_pc' : s12.pc = pcH2 + W 24 := jal_ret_eq hs12_pc (by decide) (pcH2 + W 20) hu11_pc (by decide)
  have hs12_2 : s12.getReg .x2 = s.getReg .x2 :=
    (hs12_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu11_pres .x2 (by decide)).trans hs11_2))
  -- Step 12: ba12 (1w @ H2[6]: t0=239) + j 0x27b4 + jal copyWords (preserves a0=0xff0388 and a2=53!)
  have hr12a := symRun_reloc ba12Blk rfl (CodeAt.sub hcH2 6 1 (by decide)) s12 hs12_pc' trivial
  let u12a := ba12Blk.res.st.toState s12 (ba12Blk.res.pc.eval s12 + ((pcH2 + W 24) - 0x1000#64))
  have hu12a_pc : u12a.pc = pcH2 + W 28 := rel_pc pcH2 6 1
  have hu12a_m : ∀ q, u12a.getMem q = s12.getMem q := SymState.memEq_of_nil rfl s12 _
  have hu12a_pres : RegsPreserved [.x5] s12 u12a := SymState.regsPreserved rfl s12 _
  have hf12j : fetch im u12a = some (.base (.JAL .x0 5032#21)) := by
    rw [CodeAt.fetch_at hcH2 7 0x3a80106f#32 rfl u12a hu12a_pc]; rfl
  have hj12j := step_jal hf12j
  let u12 := (u12a.setReg .x0 (u12a.pc + 4#64)).setPC (u12a.pc + signExtend21 5032#21)
  have hu12_pc : u12.pc = 0x27b4#64 := by
    change u12a.pc + signExtend21 5032#21 = 0x27b4#64; rw [hu12a_pc]; decide
  have hu12_m : ∀ q, u12.getMem q = s12.getMem q := fun q => jal_getMem.trans (hu12a_m q)
  have hu12_pres : RegsPreserved [.x5] s12 u12 := fun r hr => by
    by_cases h0 : r = .x0
    · subst h0; simp [MachineState.getReg, MachineState.setPC, MachineState.setReg]
    · exact (jal_getReg_ne h0).trans (hu12a_pres r hr)
  have hu12_5 : u12.getReg .x5 = W 239 :=
    (jal_getReg_ne (by decide)).trans (by simp [u12a, ba12Blk.res, SymState.toState_getReg, RegFile.get, E.eval])
  have hf12 : fetch im u12 = some (.base (.JAL .x1 2095084#21)) := by
    rw [CodeAt.fetch_at hcT 0 0xfecff0ef#32 rfl u12 (hu12_pc.trans (by decide))]; rfl
  have hj12 := step_jal hf12
  let v12 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2095084#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (by change u12.pc + signExtend21 2095084#21 = 0x1fa0#64; rw [hu12_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu12_pres .x10 (by decide)).trans hs12_10))
      ((jal_getReg_ne (by decide)).trans ((hu12_pres .x11 (by decide)).trans hs12_11))
      ((jal_getReg_ne (by decide)).trans hu12_5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs13_pc' : s13.pc = 0x27b4#64 + W 4 :=
    by rw [hs13_pc, jal_getReg_eq (by decide), hu12_pc]; decide
  have hs13_2 : s13.getReg .x2 = s.getReg .x2 :=
    (hs13_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x2 (by decide)).trans hs12_2))
  have hs13_10 : s13.getReg .x10 = W 0xff0388 :=
    (hs13_pres .x10 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x10 (by decide)).trans hs12_10))
  have hs13_12 : s13.getReg .x12 = W (widthAt 54 8 9) :=
    (hs13_pres .x12 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x12 (by decide)).trans hs12_12))
  have hs13_13 : s13.getReg .x13 = W 396 :=
    (hs13_pres .x13 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x13 (by decide)).trans hs12_13))
  have hs13_14 : s13.getReg .x14 = W 476 :=
    (hs13_pres .x14 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x14 (by decide)).trans hs12_14))
  have hs13_row9b : HalfRow s13 54 8 9 0xff0fe8 239 := fun i hi =>
    (hs13_cp i hi).trans (jal_getMem.trans ((hu12_m _).trans (hs12_row i (by omega))))
  -- Step 13: ba13 (1w @ 0x27b8: a5=449) + jal dpRow @ 0x27bc (PD p=8 row 10, S=449)
  have hr13a := symRun_reloc ba13Blk rfl (CodeAt.sub hcT 1 1 (by decide)) s13 hs13_pc' trivial
  let u13 := ba13Blk.res.st.toState s13 (ba13Blk.res.pc.eval s13 + ((0x27b4#64 + W 4) - 0x1000#64))
  have hu13_pc : u13.pc = 0x27b4#64 + W 8 := rel_pc 0x27b4#64 1 1
  have hu13_m : ∀ q, u13.getMem q = s13.getMem q := SymState.memEq_of_nil rfl s13 _
  have hu13_pres : RegsPreserved [.x15] s13 u13 := SymState.regsPreserved rfl s13 _
  have hu13_15 : u13.getReg .x15 = W 449 := rfl
  have hf13 : fetch im u13 = some (.base (.JAL .x1 1416#21)) := by
    rw [CodeAt.fetch_at hcT 2 0x588000ef#32 rfl u13 hu13_pc]; rfl
  have hj13 := step_jal hf13
  let v13 := (u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 1416#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, hs14_11, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRowVf_run hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 1416#21 = 0x2d44#64; rw [hu13_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x10 (by decide)).trans hs13_10))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x11 (by decide)).trans hs13_11))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x12 (by decide)).trans hs13_12))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x13 (by decide)).trans hs13_13))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x14 (by decide)).trans hs13_14))
      ((jal_getReg_ne (by decide)).trans hu13_15)
      (fun i hi => jal_getMem.trans ((hu13_m _).trans ((read_away hs13_m (by omega) (.inl (by omega))).trans (jal_getMem.trans ((hu12_m _).trans (hs12_row i hi))))))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs14_pc' : s14.pc = 0x27b4#64 + W 12 :=
    by rw [hs14_pc, jal_getReg_eq (by decide), hu13_pc]; decide
  have hs14_2 : s14.getReg .x2 = s.getReg .x2 :=
    (hs14_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu13_pres .x2 (by decide)).trans hs13_2))
  -- Step 14: ba14 (2w @ 0x27c0: a0=sp-806, t0=6) + j 0x2b70 (word 5 of tail -> vfMainCode2!)
  have hr14a := symRun_reloc ba14Blk rfl (CodeAt.sub hcT 3 2 (by decide)) s14 hs14_pc' trivial
  let u14 := ba14Blk.res.st.toState s14 (ba14Blk.res.pc.eval s14 + ((0x27b4#64 + W 12) - 0x1000#64))
  have hu14_pc : u14.pc = 0x27b4#64 + W 20 := rel_pc 0x27b4#64 3 2
  have hu14_m : ∀ q, u14.getMem q = s14.getMem q := SymState.memEq_of_nil rfl s14 _
  have hu14_pres : RegsPreserved [.x5, .x10] s14 u14 := SymState.regsPreserved rfl s14 _
  have hu14_10 : u14.getReg .x10 = W 0xfffca0 := by
    simp only [u14, SymState.toState_getReg, ba14Blk.res, RegFile.get, E.eval, BinOp.eval, hs14_2, h2]; decide
  have hu14_5 : u14.getReg .x5 = W 6 := rfl
  obtain ⟨t, hrRet, ht_pc, ht_r, ht_m⟩ := step_j (imm := 936#21) (dst := 0x2b70#64)
    (by rw [CodeAt.fetch_at hcT 5 0x3a80006f#32 rfl u14 hu14_pc]; rfl)
    (by rw [hu14_pc]; decide)
  have hs13_m' : MemEqOutside [(0xff0fe8, 0xff0fe8 + 8 * 239)] s12 s13 :=
    fun q hq => (hs13_m q hq).trans (jal_getMem.trans (hu12_m q))
  have hs14_m' : MemEqOutside [(0xff1760, 0xff1760 + 8 * 449)] s13 t :=
    fun q hq => (ht_m q).trans ((hu14_m q).trans ((hs14_m q hq).trans (jal_getMem.trans (hu13_m q))))
  have hm_pd : MemEqOutside [(0xfea4e0, 0xff2568)] s7 t := by
    have m1 : MemEqOutside [(0xfea4e0, 0xff0388)] s7 s11 :=
      mem_trans_single hs10_m_s7 (fun q hq => (hs11_m q hq).trans (hu10_m q)) (by decide) (by decide)
    have m2 : MemEqOutside [(0xff0388, 0xff1760)] s11 s13 :=
      mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide)
    exact mem_trans_single (mem_trans_single m1 m2 (by decide) (by decide)) hs14_m' (by decide) (by decide)
  have hm_s10_t : MemEqOutside [(0xfee580, 0xff2568)] s10 t :=
    mem_trans_single (fun q hq => (hs11_m q hq).trans (hu10_m q))
      (mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide))
        hs14_m' (by decide) (by decide)) (by decide) (by decide)
  have hm_s11_t : MemEqOutside [(0xff0388, 0xff2568)] s11 t :=
    mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide))
      hs14_m' (by decide) (by decide)
  have hm_s12_t : MemEqOutside [(0xff0fe8, 0xff2568)] s12 t :=
    mem_trans_single hs13_m' hs14_m' (by decide) (by decide)
  have ht_tables : DataAt DpBoot.tables 0xff4a40 t :=
    keep_data hs7_tables (fun a _ hi => hm_pd a (by rw [DpBoot.table_bytes] at hi; simp; omega)) (by rw [DpBoot.table_bytes]; decide)
  have ht_block : DataAt PairedDisk.block 0xfea4e0 t := by
    rw [pd_spec_split]
    have hlen0 : ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk).length = 16544 := by rw [PairedDisk.chunk_len]; decide
    have hlen1a : (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk).length = 7688 := by rw [PairedDisk.chunk_len]; decide
    have hlen9a : (PairedDisk.chunk (8, 9, 396)).length = 3168 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have hlen9b : (PairedDisk.chunk (8, 9, 239)).length = 1912 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have h0 : DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t :=
      keep_data hs10_spec0 (fun a _ hi => hm_s10_t a (by simp; rw [hlen0] at hi; omega))
        (by rw [hlen0]; decide)
    have h1a : DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t :=
      keep_data hs11_spec1a (fun a _ hi => hm_s11_t a (by simp; rw [hlen1a] at hi; omega))
        (by rw [hlen1a]; decide)
    have h9a : DataAt (PairedDisk.chunk (8, 9, 396)) 0xff0388 t :=
      dataAt_pd_chunk (hs12_row.keep hm_s12_t (by decide) (.inl (by decide))) (by intro x hx h4; omega) (by intro x hx; change x ≤ 476; omega)
    have h9b : DataAt (PairedDisk.chunk (8, 9, 239)) 0xff0fe8 t :=
      dataAt_pd_chunk (hs13_row9b.keep hs14_m' (by decide) (.inl (by decide))) (by intro x hx h4; omega) (by intro x hx; change x ≤ 476; omega)
    have h10 : DataAt (PairedDisk.chunk (8, 10, 449)) 0xff1760 t :=
      dataAt_pd_chunk (fun i hi => (ht_m _).trans ((hu14_m _).trans (hs14_row i hi)))
        (by intro x hx h4; change 528 - x < 444; omega) (by intro x hx; change x ≤ 528; omega)
    have j1 := joinData h0 h1a (by rw [hlen0]) (by rw [hlen0])
    have j2 := joinData j1 h9a (by rw [List.length_append, hlen0, hlen1a]) (by rw [List.length_append, hlen0, hlen1a])
    have j3 := joinData j2 h9b (by rw [List.length_append, List.length_append, hlen0, hlen1a, hlen9a])
      (by rw [List.length_append, List.length_append, hlen0, hlen1a, hlen9a])
    exact joinData j3 h10 (by rw [List.length_append, List.length_append, List.length_append, hlen0, hlen1a, hlen9a, hlen9b])
      (by rw [List.length_append, List.length_append, List.length_append, hlen0, hlen1a, hlen9a, hlen9b])
  have hsteps : Steps im s 63482 63482 t := by
    have hchain := hr0 |>.trans hj0j |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2 |>.trans hj1j
      |>.trans hr2a |>.trans hj2j |>.trans hr2b |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
      |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hj4j |>.trans hr5a |>.trans hj5 |>.trans hr6
      |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hr7a |>.trans hj7 |>.trans hr8 |>.trans hr8a
      |>.trans hj8 |>.trans hr9 |>.trans hj8j |>.trans hr9a |>.trans hj9 |>.trans hr10 |>.trans hj9j
      |>.trans hr10a |>.trans hj10j |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12
      |>.trans hr12a |>.trans hj12j |>.trans hj12 |>.trans hr13 |>.trans hr13a |>.trans hj13 |>.trans hr14
      |>.trans hr14a |>.trans hrRet
    exact Steps.of_eq hchain
      (by unfold dpChainCost dpRowVfCost chainSpan; decide)
      (by unfold dpChainCost dpRowVfCost chainSpan; decide)
  exact ⟨t, hsteps, ht_pc, (ht_r .x2).trans ((hu14_pres .x2 (by decide)).trans hs14_2),
    (ht_r .x10).trans hu14_10,
    (ht_r .x11).trans ((hu14_pres .x11 (by decide)).trans hs14_11),
    (ht_r .x5).trans hu14_5,
    ht_tables, ht_block, mem_trans_two hs7_m_s hm_pd⟩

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
    (extractHalfword (bytesToWordLE ((vsgAndTail2.drop (8 * ((385 + i) / 4))).take 8)) ((385 + i) % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by decide +kernel
private theorem descEven_halves2 : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((vsgAndTail2.drop (8 * ((394 + i) / 4))).take 8)) ((394 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by decide +kernel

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
          (p', b', 3 + 5 + lc + 3 + 4 * cnt + 2 + s', List.replicate cnt val ++ o')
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
private theorem nibA_8_0 : nibA 8 0 7 0 0 = (4, 9, 251, nibO_8_0) := by decide +kernel
private theorem nibAOk_8_0 : nibAOk 8 0 7 0 0 = true := by decide +kernel
private def nibO_8_1 : List Nat := [393473,393473,393473,393473,393473,393473,393473,393473,393473,328193,328193,328193,328193,328193,328193,262913,262913,262913,262913,262913,262913,197633,197633,197633,197633,197633,197633,132353,132353,132353,132353,132353,132353,67073,67073,67073,67073,67073,67073,1793,1793,1793,1793,1793,1793]
private theorem nibA_8_1 : nibA 8 1 7 4 9 = (7, 0, 277, nibO_8_1) := by decide +kernel
private theorem nibAOk_8_1 : nibAOk 8 1 7 4 9 = true := by decide +kernel
private def nibO_8_2 : List Nat := [393218,393218,393218,393218,393218,393218,393218,393218,327938,327938,327938,327938,327938,327938,327938,262658,262658,262658,262658,262658,262658,197378,197378,197378,197378,197378,197378,132098,132098,132098,132098,132098,132098,66818,66818,66818,66818,66818,66818,1538,1538,1538,1538,1538,1538]
private theorem nibA_8_2 : nibA 8 2 7 7 0 = (11, 6, 279, nibO_8_2) := by decide +kernel
private theorem nibAOk_8_2 : nibAOk 8 2 7 7 0 = true := by decide +kernel
private def nibO_8_3 : List Nat := [327683,327683,327683,327683,327683,327683,262403,262403,262403,262403,262403,262403,197123,197123,197123,197123,197123,197123,131843,131843,131843,131843,131843,131843,66563,66563,66563,66563,66563,66563,1283,1283,1283,1283,1283,1283]
private theorem nibA_8_3 : nibA 8 3 7 11 6 = (14, 6, 233, nibO_8_3) := by decide +kernel
private theorem nibAOk_8_3 : nibAOk 8 3 7 11 6 = true := by decide +kernel
private def nibO_8_4 : List Nat := [262148,262148,262148,262148,262148,262148,196868,196868,196868,196868,196868,196868,131588,131588,131588,131588,131588,131588,66308,66308,66308,66308,66308,66308,1028,1028,1028,1028,1028,1028]
private theorem nibA_8_4 : nibA 8 4 7 14 6 = (16, 0, 199, nibO_8_4) := by decide +kernel
private theorem nibAOk_8_4 : nibAOk 8 4 7 14 6 = true := by decide +kernel
private def nibO_8_5 : List Nat := [196613,196613,196613,196613,196613,196613,131333,131333,131333,131333,131333,131333,66053,66053,66053,66053,66053,66053,773,773,773,773,773,773]
private theorem nibA_8_5 : nibA 8 5 7 16 0 = (18, 0, 167, nibO_8_5) := by decide +kernel
private theorem nibAOk_8_5 : nibAOk 8 5 7 16 0 = true := by decide +kernel
private def nibO_8_6 : List Nat := [131078,131078,131078,131078,131078,131078,65798,65798,65798,65798,65798,65798,518,518,518,518,518,518]
private theorem nibA_8_6 : nibA 8 6 7 18 0 = (20, 6, 135, nibO_8_6) := by decide +kernel
private theorem nibAOk_8_6 : nibAOk 8 6 7 18 0 = true := by decide +kernel
private def nibO_8_7 : List Nat := [65543,65543,65543,65543,65543,65543,263,263,263,263,263,263]
private theorem nibA_8_7 : nibA 8 7 7 20 6 = (21, 8, 101, nibO_8_7) := by decide +kernel
private theorem nibAOk_8_7 : nibAOk 8 7 7 20 6 = true := by decide +kernel
private def nibO_8_8 : List Nat := [8,8,8,8,8,8,8,8]
private theorem nibA_8_8 : nibA 8 8 7 21 8 = (21, 0, 75, nibO_8_8) := by decide +kernel
private theorem nibAOk_8_8 : nibAOk 8 8 7 21 8 = true := by decide +kernel
private def nibO_9_0 : List Nat := [393984,393984,393984,393984,393984,393984,328704,328704,328704,328704,328704,328704,263424,263424,263424,263424,263424,263424,198144,198144,198144,198144,198144,198144,198144,132864,132864,132864,132864,132864,132864,132864,132864,67584,67584,67584,67584,67584,67584,67584,67584,67584,67584]
private theorem nibA_9_0 : nibA 9 0 7 21 0 = (24, 0, 261, nibO_9_0) := by decide +kernel
private theorem nibAOk_9_0 : nibAOk 9 0 7 21 0 = true := by decide +kernel
private def nibO_9_1 : List Nat := [393729,393729,393729,393729,393729,393729,328449,328449,328449,328449,328449,263169,263169,263169,263169,263169,197889,197889,197889,197889,197889,132609,132609,132609,132609,132609,67329,67329,67329,67329,67329,67329,67329,2049,2049,2049,2049,2049,2049,2049,2049,2049,2049]
private theorem nibA_9_1 : nibA 9 1 7 24 0 = (28, 6, 271, nibO_9_1) := by decide +kernel
private theorem nibAOk_9_1 : nibAOk 9 1 7 24 0 = true := by decide +kernel
private def nibO_9_2 : List Nat := [393474,393474,393474,393474,393474,393474,328194,328194,328194,328194,262914,262914,262914,262914,197634,197634,197634,197634,132354,132354,132354,132354,67074,67074,67074,67074,67074,1794,1794,1794,1794,1794,1794,1794]
private theorem nibA_9_2 : nibA 9 2 7 28 6 = (31, 0, 233, nibO_9_2) := by decide +kernel
private theorem nibAOk_9_2 : nibAOk 9 2 7 28 6 = true := by decide +kernel
private def nibO_9_3 : List Nat := [393219,393219,393219,393219,393219,393219,393219,327939,327939,327939,327939,327939,262659,262659,262659,262659,197379,197379,197379,197379,132099,132099,132099,132099,66819,66819,66819,66819,1539,1539,1539,1539,1539,1539]
private theorem nibA_9_3 : nibA 9 3 7 31 0 = (35, 6, 235, nibO_9_3) := by decide +kernel
private theorem nibAOk_9_3 : nibAOk 9 3 7 31 0 = true := by decide +kernel
private def nibO_9_4 : List Nat := [327684,327684,327684,327684,327684,327684,262404,262404,262404,262404,197124,197124,197124,197124,131844,131844,131844,131844,66564,66564,66564,66564,1284,1284,1284,1284,1284]
private theorem nibA_9_4 : nibA 9 4 7 35 6 = (38, 6, 197, nibO_9_4) := by decide +kernel
private theorem nibAOk_9_4 : nibAOk 9 4 7 35 6 = true := by decide +kernel
private def nibO_9_5 : List Nat := [262149,262149,262149,262149,262149,262149,196869,196869,196869,196869,131589,131589,131589,131589,66309,66309,66309,66309,1029,1029,1029,1029,1029]
private theorem nibA_9_5 : nibA 9 5 7 38 6 = (40, 0, 171, nibO_9_5) := by decide +kernel
private theorem nibAOk_9_5 : nibAOk 9 5 7 38 6 = true := by decide +kernel
private def nibO_9_6 : List Nat := [196614,196614,196614,196614,196614,196614,131334,131334,131334,131334,66054,66054,66054,66054,774,774,774,774,774,774]
private theorem nibA_9_6 : nibA 9 6 7 40 0 = (42, 0, 151, nibO_9_6) := by decide +kernel
private theorem nibAOk_9_6 : nibAOk 9 6 7 40 0 = true := by decide +kernel
private def nibO_9_7 : List Nat := [131079,131079,131079,131079,131079,131079,131079,65799,65799,65799,65799,65799,519,519,519,519,519,519]
private theorem nibA_9_7 : nibA 9 7 7 42 0 = (44, 7, 135, nibO_9_7) := by decide +kernel
private theorem nibAOk_9_7 : nibAOk 9 7 7 42 0 = true := by decide +kernel
private def nibO_9_8 : List Nat := [65544,65544,65544,65544,65544,65544,65544,264,264,264,264,264,264,264]
private theorem nibA_9_8 : nibA 9 8 7 44 7 = (45, 0, 109, nibO_9_8) := by decide +kernel
private theorem nibAOk_9_8 : nibAOk 9 8 7 44 7 = true := by decide +kernel
private theorem nibC_8_eq : nibC 8 9 0 0 = (21, 0, 1744, nibO_8_0 ++ nibO_8_1 ++ nibO_8_2 ++ nibO_8_3 ++ nibO_8_4 ++ nibO_8_5 ++ nibO_8_6 ++ nibO_8_7 ++ nibO_8_8) := by
  simp only [nibC, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_8_0, nibA_8_1, nibA_8_2, nibA_8_3, nibA_8_4, nibA_8_5, nibA_8_6, nibA_8_7, nibA_8_8, Nat.add_zero, List.append_nil, List.append_assoc]
private theorem nibCOk_8_eq : nibCOk 8 9 0 0 = true := by
  simp only [nibCOk, show 8 - 0 = 8 from rfl, show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl, show 8 - 7 = 1 from rfl, show 8 - 8 = 0 from rfl, nibA_8_0, nibA_8_1, nibA_8_2, nibA_8_3, nibA_8_4, nibA_8_5, nibA_8_6, nibA_8_7, nibA_8_8, nibAOk_8_0, nibAOk_8_1, nibAOk_8_2, nibAOk_8_3, nibAOk_8_4, nibAOk_8_5, nibAOk_8_6, nibAOk_8_7, nibAOk_8_8, Bool.true_and]; decide
private theorem nibC_9_eq : nibC 9 9 21 0 = (45, 0, 1790, nibO_9_0 ++ nibO_9_1 ++ nibO_9_2 ++ nibO_9_3 ++ nibO_9_4 ++ nibO_9_5 ++ nibO_9_6 ++ nibO_9_7 ++ nibO_9_8) := by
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
    2 + (1 + r1.2.2.1 + 2) + (1 + r2.2.2.1 + 2) + 1 = 3543 ∧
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
      (r.1, r.2.1, 3 + 5 + lc + 3 + 4 * (buf1 % 16) + 2 + r.2.2.1,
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

private def poolNibByteOk (i : Nat) : Bool :=
  extractByte (bytesToWordLE ((vsgAndTail2.drop (8 * ((725 + i) / 8))).take 8)) ((725 + i) % 8) ==
    poolNibBytes.getD i 0#8
private theorem poolNibByteOk_all : (List.range 45).all poolNibByteOk = true := by decide +kernel
private theorem poolNib_bytes2 : ∀ i < 45,
    (extractByte (bytesToWordLE ((vsgAndTail2.drop (8 * ((725 + i) / 8))).take 8)) ((725 + i) % 8)) =
      poolNibBytes.getD i 0#8 := fun i hi => by
  have h := List.all_eq_true.mp poolNibByteOk_all i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp h

private abbrev pnInitCode   : List (BitVec 32) := poolNibPart1.take 2
private abbrev pnSLoopCode  : List (BitVec 32) := (poolNibPart1.drop 2).take 1
private abbrev pnCLoopCode  : List (BitVec 32) := (poolNibPart1.drop 3).take 1
private abbrev pnAChkCode   : List (BitVec 32) := (poolNibPart1.drop 4).take 3
private abbrev pnValCode    : List (BitVec 32) := (poolNibPart1.drop 7).take 5
private abbrev pnPopCode    : List (BitVec 32) := (poolNibPart1.drop 14).take 3
private abbrev pnInStepCode : List (BitVec 32) := (poolNibTail7.drop 1).take 3
private abbrev pnANextCode  : List (BitVec 32) := (poolNibTail7.drop 4).take 2
private abbrev pnCNextCode  : List (BitVec 32) := poolNibMid4.take 2
private abbrev pnSNext1Code : List (BitVec 32) := poolNibMid4.drop 2
private abbrev pnSNext2Code : List (BitVec 32) := poolNibEnd2.take 1
shrincs_block pnInitB    := symRun {} pnInitCode   0x25a8#64 2
shrincs_block pnSLoopB   := symRun {} pnSLoopCode  0x25b0#64 1
shrincs_block pnCLoopB   := symRun {} pnCLoopCode  0x25b4#64 1
shrincs_block pnAChkB    := symRun {} pnAChkCode   0x25b8#64 3
shrincs_block pnValB     := symRun {} pnValCode    0x25c4#64 5
shrincs_block pnPopB     := symRun {} pnPopCode    0x25e0#64 3
shrincs_block pnInStepB  := symRun {} pnInStepCode 0x2e30#64 3
shrincs_block pnANextB   := symRun {} pnANextCode  0x2e3c#64 2
shrincs_block pnCNextB   := symRun {} pnCNextCode  0x2cb8#64 2
shrincs_block pnSNext1B  := symRun {} pnSNext1Code 0x2cc0#64 2
shrincs_block pnSNext2B  := symRun {} pnSNext2Code 0x2ffc#64 1

private theorem pn_inner_run {im : Image} (hc2 : CodeAt im 0x2e2c#64 poolNibTail7) :
    ∀ (cnt dst v : Nat) (s : MachineState), 1 ≤ cnt → cnt < 16 → v < 2 ^ 32 →
      s.pc = 0x2e2c#64 →
      s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x7 = W cnt →
      dst % 4 = 0 → dst + 4 * cnt ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * cnt) (4 * cnt) t ∧ t.pc = 0x2e3c#64 ∧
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
    have hupc : u.pc = 0x2e30#64 := by show s.pc + 4 = _; rw [hpc]; rfl
    have huw : FoldGen.Wrote s u dst [v] :=
      (FoldGen.Wrote.one s hd4 (by omega) hv).congr (fun _ => MachineState.getMem_setPC)
    have hcS : CodeAt im 0x2e30#64 pnInStepCode :=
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
    have hv1_pc : v1.pc = if k = 0 then 0x2e3c#64 else 0x2e2c#64 := by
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

private theorem pn_a_loop {im : Image} (hc1 : CodeAt im 0x25a8#64 poolNibPart1) (hc2 : CodeAt im 0x2e2c#64 poolNibTail7)
    (src : Nat) (hsrc_hi : src + 45 ≤ MEMORY_BYTES) :
    ∀ (S c k ptr buf dst : Nat) (s : MachineState),
      S ≤ 9 → c < 9 → k ≤ 7 → 1 ≤ k →
      nibAOk S c k ptr buf = true →
      s.pc = 0x25b8#64 →
      s.getReg .x14 = W S → s.getReg .x29 = W 9 → s.getReg .x15 = W c →
      s.getReg .x17 = W (k - 1) → s.getReg .x10 = W (src + ptr) →
      s.getReg .x30 = W buf → s.getReg .x11 = W dst →
      dst % 4 = 0 → dst + 4 * (nibA S c k ptr buf).2.2.2.length ≤ src - src % 8 →
      (∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) →
      let r := nibA S c k ptr buf
      ∃ t, Steps im s r.2.2.1 r.2.2.1 t ∧ t.pc = 0x2e44#64 ∧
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
    have hcAChk : CodeAt im 0x25b8#64 pnAChkCode := code_slice hc1 4 3 (by decide) (by decide) (by decide)
    have hcANext : CodeAt im 0x2e3c#64 pnANextCode := code_slice hc2 4 2 (by decide) (by decide) (by decide)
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
      have hu1_pc : u1.pc = 0x25c4#64 := by
        dsimp only [u1, Result.toState_pc]
        simp only [pnAChkB.res, E.eval, BinOp.eval, CmpOp.eval, h14, h15, h17', h29]
        rw [W_sub (by omega), W_sub (by omega), W_ult_iff (by omega) (by decide), decide_eq_true (by omega)]; rfl
      have hcVal : CodeAt im 0x25c4#64 pnValCode := code_slice hc1 7 5 (by decide) (by decide) (by decide)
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
          ∃ u3, Steps im u2 lc lc u3 ∧ u3.pc = 0x25e0#64 ∧
            RegsPreserved [.x5, .x6, .x10, .x28, .x30] s u3 ∧
            u3.getReg .x6 = W (m * 65536 + (S - c - m) * 256 + c) ∧
            u3.getReg .x10 = W (src + ptr1) ∧ u3.getReg .x30 = W buf1 ∧
            (∀ q, u3.getMem q = s.getMem q) ∧ 1 ≤ buf1 % 16 ∧ buf1 < 256 ∧ nibAOk S c m ptr1 (buf1 / 16) = true := by
        by_cases hbuf0 : buf = 0
        · simp only [ptr1, buf1, lc, if_pos hbuf0] at hok ⊢
          rw [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hptr_lt, hcnt_pos, hb1_lt⟩, hok_next⟩ := hok
          have hu2_pc : u2.pc = 0x25d8#64 := by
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
          have hu2a_pc : u2a.pc = 0x25dc#64 := by show u2.pc + 4#64 = _; rw [hu2_pc]; rfl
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
          have hu2_pc : u2.pc = 0x25e0#64 := by
            dsimp only [u2, Result.toState_pc]
            simp only [pnValB.res, E.eval, CmpOp.eval, (hu1_p .x30 (by decide)).trans h30]
            rw [show (0#64 : Word) = W 0 from rfl, W_bne_iff (by omega) (by decide), decide_eq_true hbuf0]; rfl
          exact ⟨u2, Steps.refl u2, hu2_pc, hu2_p.mono (by decide), hu2_6, hu2_10, hu2_30, hu2_m, hcnt_pos, hbuf_lt, hok_next⟩
      obtain ⟨u3, hr3, hu3_pc, hu3_p, hu3_6, hu3_10, hu3_30, hu3_m, hcnt_pos, hbuf1_lt, hok_next⟩ := hbuf_step
      have hcPop : CodeAt im 0x25e0#64 pnPopCode := code_slice hc1 14 3 (by decide) (by decide) (by decide)
      let u4 := pnPopB.res.toState u3
      have hr4 : Steps im u3 3 3 u4 := symRun_sound pnPopB hcPop u3 hu3_pc trivial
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
        (r.1, r.2.1, 3 + 5 + lc + 3 + 4 * (buf1 % 16) + 2 + r.2.2.1,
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
      have hst_one : Steps im s (3 + 5 + lc + 3 + 4 * (buf1 % 16) + 2) (3 + 5 + lc + 3 + 4 * (buf1 % 16) + 2) u6 :=
        Steps.of_eq (((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans hr6) (by omega) (by omega)
      cases m with
      | zero =>
        have hu6_pc : u6.pc = 0x2e44#64 := by
          dsimp only [u6, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu6_17_raw]; rfl
        simp only [nibA, Nat.add_zero, List.append_nil, List.length_replicate]
        exact ⟨u6, hst_one, hu6_pc, hu6_pres, hu6_10, hu6_30, hu6_11, hu6_w⟩
      | succ m' =>
        have hu6_pc : u6.pc = 0x25b8#64 := by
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
      have hu1_pc : u1.pc = 0x2e3c#64 := by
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
        have hu2_pc : u2.pc = 0x2e44#64 := by
          dsimp only [u2, Result.toState_pc]
          simp only [pnANextB.res, E.eval, BinOp.eval, CmpOp.eval, hu1_17]; rfl
        simp only [nibA, Nat.add_zero, List.length_nil, Nat.mul_zero]
        exact ⟨u2, hr1.trans hr2, hu2_pc, hu2_pres,
          (hu2_ps .x10 (by decide)).trans h10, (hu2_ps .x30 (by decide)).trans h30,
          (hu2_ps .x11 (by decide)).trans h11, (FoldGen.Wrote.nil s dst).congr hu2_m⟩
      | succ m' =>
        have hu2_pc : u2.pc = 0x25b8#64 := by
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

private theorem pn_c_loop {im : Image} (hc1 : CodeAt im 0x25a8#64 poolNibPart1)
    (hcT7 : CodeAt im 0x2e2c#64 poolNibTail7) (hcM4 : CodeAt im 0x2cb8#64 poolNibMid4)
    (src : Nat) (hsrc_hi : src + 45 ≤ MEMORY_BYTES) :
    ∀ (S k ptr buf dst : Nat) (s : MachineState),
      S ≤ 9 → k ≤ 9 → 1 ≤ k →
      nibCOk S k ptr buf = true →
      s.pc = 0x25b4#64 →
      s.getReg .x14 = W S → s.getReg .x29 = W 9 → s.getReg .x15 = W (9 - k) →
      s.getReg .x10 = W (src + ptr) → s.getReg .x30 = W buf → s.getReg .x11 = W dst →
      dst % 4 = 0 → dst + 4 * (nibC S k ptr buf).2.2.2.length ≤ src - src % 8 →
      (∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) →
      let r := nibC S k ptr buf
      ∃ t, Steps im s (r.2.2.1 + k) (r.2.2.1 + k) t ∧ t.pc = 0x2cc0#64 ∧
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
    have hcCL : CodeAt im 0x25b4#64 pnCLoopCode := code_slice hc1 3 1 (by decide) (by decide) (by decide)
    have hcCN : CodeAt im 0x2cb8#64 pnCNextCode := code_slice hcM4 0 2 (by decide) (by decide) (by decide)
    let u1 := pnCLoopB.res.toState s
    have hr1 : Steps im s 1 1 u1 := symRun_sound pnCLoopB hcCL s hpc trivial
    have hu1_m : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_p : RegsPreserved [.x17] s u1 := SymState.regsPreserved rfl s _
    have hread1 : ∀ i < 45, u1.getByte (W (src + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
      unfold MachineState.getByte; rw [hu1_m]; exact hread i hi
    rw [List.length_append] at hsep
    obtain ⟨u2, hr2, hu2_pc, hu2_p, hu2_10, hu2_30, hu2_11, hu2_w⟩ :=
      pn_a_loop hc1 hcT7 src hsrc_hi S (8 - m) 7 ptr buf dst u1 hS (by omega) (by decide) (by decide)
        hokA rfl ((hu1_p .x14 (by decide)).trans h14) ((hu1_p .x29 (by decide)).trans h29)
        (by rw [hu1_p .x15 (by decide), h15]; congr 1; omega) rfl
        ((hu1_p .x10 (by decide)).trans h10) ((hu1_p .x30 (by decide)).trans h30)
        ((hu1_p .x11 (by decide)).trans h11) hd4 (by omega) hread1
    generalize hA : nibA S (8 - m) 7 ptr buf = rA at hokNext hsep hr2 hu2_10 hu2_30 hu2_11 hu2_w ⊢
    obtain ⟨u2j, hr2j, hu2j_pc, hu2j_r, hu2j_m⟩ := step_j (imm := 2096756#21) (dst := 0x2cb8#64)
      (by rw [CodeAt.fetch_at hcT7 6 0xe75ff06f#32 rfl u2 hu2_pc]; rfl)
      (by rw [hu2_pc]; decide)
    have hu2_pres : RegsPreserved pnAClob s u2j :=
      fun r hr => (hu2j_r r).trans ((hu1_p.trans hu2_p (by unfold pnAClob; decide) (fun _ h => h)) r hr)
    have hu2_15 : u2j.getReg .x15 = W (8 - m) := by
      rw [hu2_pres .x15 (by unfold pnAClob; decide), h15]; congr 1; omega
    have hu2_29 : u2j.getReg .x29 = W 9 := (hu2_pres .x29 (by unfold pnAClob; decide)).trans h29
    let u3 := pnCNextB.res.toState u2j
    have hr3 : Steps im u2j 2 2 u3 := symRun_sound pnCNextB hcCN u2j hu2j_pc trivial
    have hu3_m : ∀ q, u3.getMem q = u2.getMem q := fun q => (SymState.memEq_of_nil rfl u2j _ q).trans (hu2j_m q)
    have hu3_pres : RegsPreserved pnCClob s u3 :=
      hu2_pres.trans (SymState.regsPreserved (clob := [.x15]) rfl u2j _) (by unfold pnAClob pnCClob; decide) (by unfold pnCClob; decide)
    have hu3_w : FoldGen.Wrote s u3 dst rA.2.2.2 := (wrote_congr_src hu2_w hu1_m).congr hu3_m
    have hu3_10 : u3.getReg .x10 = W (src + rA.1) :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2j _ .x10 (by decide)).trans ((hu2j_r .x10).trans hu2_10)
    have hu3_30 : u3.getReg .x30 = W rA.2.1 :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2j _ .x30 (by decide)).trans ((hu2j_r .x30).trans hu2_30)
    have hu3_11 : u3.getReg .x11 = W (dst + 4 * rA.2.2.2.length) :=
      (SymState.regsPreserved (clob := [.x15]) rfl u2j _ .x11 (by decide)).trans ((hu2j_r .x11).trans hu2_11)
    cases m with
    | zero =>
      have hu3_pc : u3.pc = 0x2cc0#64 := by
        dsimp only [u3, Result.toState_pc]
        simp only [pnCNextB.res, E.eval, BinOp.eval, CmpOp.eval, hu2_15, hu2_29]; rfl
      simp only [nibC, Nat.add_zero, List.append_nil]
      exact ⟨u3, Steps.of_eq (((hr1.trans hr2).trans hr2j).trans hr3) (by omega) (by omega),
        hu3_pc, hu3_pres, hu3_10, hu3_30, hu3_11, hu3_w⟩
    | succ m' =>
      have hu3_pc : u3.pc = 0x25b4#64 := by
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
      refine ⟨t, Steps.of_eq ((((hr1.trans hr2).trans hr2j).trans hr3).trans hrt) (by omega) (by omega),
        htpc, hu3_pres.trans htp (fun _ h => h) (fun _ h => h), ht10, ht30, ?_, hu3_w.append htw hd4 (by omega)⟩
      rw [List.length_append, ht11]; exact congrArg W (by omega)

theorem poolNib_run {im : Image} (hc1 : CodeAt im 0x25a8#64 poolNibPart1)
    (hcT7 : CodeAt im 0x2e2c#64 poolNibTail7) (hcM4 : CodeAt im 0x2cb8#64 poolNibMid4)
    (hcE2 : CodeAt im 0x2ffc#64 poolNibEnd2)
    {src dst : Nat} {s : MachineState} (hp : s.pc = 0x25a8#64)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst) (h30 : s.getReg .x30 = 0#64)
    (hd8 : dst % 8 = 0)
    (hsep : dst + 2048 ≤ src - src % 8 ∧ src + 45 ≤ MEMORY_BYTES)
    (hread : ∀ i < 45, s.getByte (W (src + i)) = poolNibBytes.getD i 0#8) :
    ∃ t, Steps im s 3563 3563 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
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
    pn_c_loop hc1 hcT7 hcM4 src hsep.2 8 9 0 0 dst u1 (by decide) (by decide) (by decide) hok8 rfl
      rfl rfl rfl (by rw [hu1_p .x10 (by decide), h10]; simp) ((hu1_p .x30 (by decide)).trans h30)
      ((hu1_p .x11 (by decide)).trans h11) (by omega) (by omega) hread1
  generalize hC8 : nibC 8 9 0 0 = r8 at hspec_out hspec_st hok9 hlen8 hr2 hu2_10 hu2_30 hu2_11 hu2_w
  have hu2_pres : RegsPreserved pnAllClob s u2 :=
    hu1_p.trans hu2_p (by unfold pnAllClob; decide) (by unfold pnCClob pnAllClob; decide)
  have hu2_14 : u2.getReg .x14 = W 8 := hu2_p .x14 (by unfold pnCClob; decide)
  have hu2_29 : u2.getReg .x29 = W 9 := hu2_p .x29 (by unfold pnCClob; decide)
  let u3a := pnSNext1B.res.toState u2
  have hr3a : Steps im u2 2 2 u3a := symRun_sound pnSNext1B (code_slice (sub := pnSNext1Code) hcM4 2 2 (by decide) (by decide) (by decide)) u2 hu2_pc trivial
  have hu3a_14 : u3a.getReg .x14 = W 9 := by
    simp only [u3a, Result.toState_getReg, pnSNext1B.res, RegFile.get, E.eval, BinOp.eval, hu2_14]; rfl
  have hu3a_29 : u3a.getReg .x29 = W 9 := (SymState.regsPreserved (clob := [.x14]) rfl u2 _ .x29 (by decide)).trans hu2_29
  let u3 := pnSNext2B.res.toState u3a
  have hr3b : Steps im u3a 1 1 u3 := symRun_sound pnSNext2B (code_slice (sub := pnSNext2Code) hcE2 0 1 (by decide) (by decide) (by decide)) u3a rfl trivial
  have hr3 : Steps im u2 3 3 u3 := hr3a.trans hr3b
  have hu3_m : ∀ q, u3.getMem q = u2.getMem q := fun q => (SymState.memEq_of_nil rfl u3a _ q).trans (SymState.memEq_of_nil rfl u2 _ q)
  have hu3_pc : u3.pc = 0x25b0#64 := by
    dsimp only [u3, Result.toState_pc]; simp only [pnSNext2B.res, E.eval, BinOp.eval, CmpOp.eval, hu3a_14, hu3a_29]; rfl
  have hu3_14 : u3.getReg .x14 = W 9 := (SymState.regsPreserved (clob := []) rfl u3a _ .x14 (by decide)).trans hu3a_14
  have hu3_29 : u3.getReg .x29 = W 9 := (SymState.regsPreserved (clob := []) rfl u3a _ .x29 (by decide)).trans hu3a_29
  have hu3_p2 : RegsPreserved [.x14] u2 u3 :=
    (SymState.regsPreserved (clob := [.x14]) rfl u2 _).trans (SymState.regsPreserved (clob := []) rfl u3a _) (fun _ h => h) (by decide)
  have hu3_pres : RegsPreserved pnAllClob s u3 :=
    hu2_pres.trans hu3_p2 (fun _ h => h) (by unfold pnAllClob; decide)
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
    pn_c_loop hc1 hcT7 hcM4 src hsep.2 9 9 r8.1 r8.2.1
      (dst + 4 * r8.2.2.2.length) u4 (by decide) (by decide) (by decide) hok9 rfl
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x14 (by decide)).trans hu3_14)
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x29 (by decide)).trans hu3_29) rfl
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x10 (by decide)).trans ((hu3_p2 .x10 (by decide)).trans hu2_10))
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x30 (by decide)).trans ((hu3_p2 .x30 (by decide)).trans hu2_30))
      ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x11 (by decide)).trans ((hu3_p2 .x11 (by decide)).trans hu2_11))
      (by omega) (by omega) hread4
  generalize hC9 : nibC 9 9 r8.1 r8.2.1 = r9 at hspec_out hspec_st hlen8 hr5 hu5_11 hu5_w
  have hu5_pres : RegsPreserved pnAllClob s u5 :=
    hu4_pres.trans hu5_p (fun _ h => h) (by unfold pnCClob pnAllClob; decide)
  have hu5_14 : u5.getReg .x14 = W 9 := (hu5_p .x14 (by unfold pnCClob; decide)).trans ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x14 (by decide)).trans hu3_14)
  have hu5_29 : u5.getReg .x29 = W 9 := (hu5_p .x29 (by unfold pnCClob; decide)).trans ((SymState.regsPreserved (clob := [.x15]) rfl u3 _ .x29 (by decide)).trans hu3_29)
  let u6a := pnSNext1B.res.toState u5
  have hr6a : Steps im u5 2 2 u6a := symRun_sound pnSNext1B (code_slice (sub := pnSNext1Code) hcM4 2 2 (by decide) (by decide) (by decide)) u5 hu5_pc trivial
  have hu6a_14 : u6a.getReg .x14 = W 10 := by
    simp only [u6a, Result.toState_getReg, pnSNext1B.res, RegFile.get, E.eval, BinOp.eval, hu5_14]; rfl
  have hu6a_29 : u6a.getReg .x29 = W 9 := (SymState.regsPreserved (clob := [.x14]) rfl u5 _ .x29 (by decide)).trans hu5_29
  let u6 := pnSNext2B.res.toState u6a
  have hr6b : Steps im u6a 1 1 u6 := symRun_sound pnSNext2B (code_slice (sub := pnSNext2Code) hcE2 0 1 (by decide) (by decide) (by decide)) u6a rfl trivial
  have hr6 : Steps im u5 3 3 u6 := hr6a.trans hr6b
  have hu6_m : ∀ q, u6.getMem q = u5.getMem q := fun q => (SymState.memEq_of_nil rfl u6a _ q).trans (SymState.memEq_of_nil rfl u5 _ q)
  have hu6_pc : u6.pc = 0x3000#64 := by
    dsimp only [u6, Result.toState_pc]; simp only [pnSNext2B.res, E.eval, BinOp.eval, CmpOp.eval, hu6a_14, hu6a_29]; rfl
  have hu6_p5 : RegsPreserved [.x14] u5 u6 :=
    (SymState.regsPreserved (clob := [.x14]) rfl u5 _).trans (SymState.regsPreserved (clob := []) rfl u6a _) (fun _ h => h) (by decide)
  have hu6_pres : RegsPreserved pnAllClob s u6 :=
    hu5_pres.trans hu6_p5 (fun _ h => h) (by unfold pnAllClob; decide)
  have hu6_w : FoldGen.Wrote s u6 dst (rleExpand poolRleHws) := by
    rw [← hspec_out]; exact (hu4_w.append hu5_w (by omega) (by omega)).congr hu6_m
  have hfJ : fetch im u6 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcE2 1 0x00008067#32 rfl u6 hu6_pc]; rfl
  have hrJ := step_jalr0 hfJ
  have hu6_1 : u6.getReg .x1 = s.getReg .x1 := hu6_pres .x1 (by unfold pnAllClob; decide)
  refine ⟨u6.setPC (u6.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5).trans hr6 |>.trans hrJ)
      (by omega) (by omega),
    by rw [hu6_1]; rfl, hu6_pres,
    by rw [MachineState.getReg_setPC]; rw [hu6_p5 .x11 (by decide), hu5_11]; exact congrArg W (by omega), ?_, ?_⟩
  · rw [← rleExpand_bytes]
    exact FoldGen.dataAt_of_cells (t := u6.setPC _) (fun g hg => hu6_w.cells g hg) hd8 (by rw [rleExpand_len]; omega)
  · intro q hq
    simp only [List.forall_mem_singleton] at hq
    exact hu6_w.keys q (by rw [rleExpand_len]; omega)

private theorem vfDisk_slices2 {s : MachineState} (h : DataAt vfDiskPacked2 0xfffc80 s) :
    DataAt PairedDisk.metadata 0xfffc80 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffca0 s ∧
    DataAt vsgAndTail2 0xfffcd0 s := by
  have lmeta : PairedDisk.metadata.length = 32 := rfl
  have llit  : PairedDisk.literals.length = 32 := rfl
  have lcon  : PairedDisk.constants.length = 16 := rfl
  have h1 : vfDiskPacked2 = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      vsgAndTail2) := by
    simp only [vfDiskPacked2, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩ := DpBoot.split_data (b := 0xfffca0) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, hsg⟩ := DpBoot.split_data (b := 0xfffcd0) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  exact ⟨hmeta, hlc, hsg⟩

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
private abbrev vm1Code2 : List (BitVec 32) := (vfMainCode2.drop 1).take 4
private abbrev vm2Code2 : List (BitVec 32) := (vfMainCode2.drop 6).take 2
shrincs_block fg0Blk2    := symRun {} fg0Code2    0x2574#64 7
shrincs_block fg1Blk2    := symRun {} fg1Code2    0x2594#64 3
shrincs_block vm1Blk2    := symRun {} vm1Code2    0x2b74#64 4
shrincs_block vm2Blk2    := symRun {} vm2Code2    0x2b88#64 2
shrincs_block vfExitBlk2 := symRun {} vfExitCode2 0x27a4#64 4

theorem verifyBoot_core2 {im : Image}
    (hcFG : CodeAt im 0x2574#64 vfFoldGlueCode2)
    (hcFT : CodeAt im 0x2a44#64 FoldGenVf.tabCodeV)
    (hcPN1 : CodeAt im 0x25a8#64 poolNibPart1)
    (hcPNT7 : CodeAt im 0x2e2c#64 poolNibTail7)
    (hcPNM4 : CodeAt im 0x2cb8#64 poolNibMid4)
    (hcPNE2 : CodeAt im 0x2ffc#64 poolNibEnd2)
    (hcVM : CodeAt im 0x2b70#64 vfMainCode2)
    (hcCopy : CodeAt im 0x1fa0#64 copyWordsCode)
    (hcRow : CodeAt im 0x2d44#64 dpRowVf)
    (hcChain : CodeAt im 0x2ae0#64 dpChainCode2)
    (hcTB : CodeAt im 0x2b38#64 buildAllDpTailBlock)
    (hcEnd3 : CodeAt im 0x2b48#64 bdpEnd3)
    (hcMid : CodeAt im 0x2b54#64 buildAllDpMid)
    (hcH0 : CodeAt im 0x183c#64 bdpH0)
    (hcH1b : CodeAt im 0x18c0#64 bdpH1)
    (hcH2b : CodeAt im 0x1c2c#64 bdpH2)
    (hcH1 : CodeAt im 0x2764#64 buildAllDpH1)
    (hcH4 : CodeAt im 0x25ec#64 buildAllDpH4)
    (hcH2 : CodeAt im 0x13f0#64 buildAllDpH2)
    (hcT : CodeAt im 0x27b4#64 buildAllDpTail2)
    (hcVsg : CodeAt im 0x2b94#64 RankVf.vsgCode)
    (hcM : CodeAt im 0x1e94#64 RankVf.Tail.vmidCode)
    (hcE : CodeAt im 0x20a8#64 RankVf.Tail.vendCode)
    (hcEa : CodeAt im 0x2838#64 RankVf.Tail.vearlyCode)
    (hcLa : CodeAt im 0x2aa8#64 RankVf.Tail.vlateCode)
    (hcH : CodeAt im 0x1078#64 RankVf.Tail.headH)
    (hcA : CodeAt im 0x1b98#64 RankVf.Tail.patchA)
    (hcB' : CodeAt im 0x1410#64 RankVf.Tail.patchB)
    (hcRJ : CodeAt im 0x20c4#64 [0x6e00006f#32])
    (hcEX : CodeAt im 0x27a4#64 vfExitCode2)
    {s : MachineState} (hpc : s.pc = 0x2574#64) (hsp : s.getReg .x2 = W 0xfffc80)
    (hdisk : DataAt vfDiskPacked2 0xfffc80 s)
    (hzero : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffc40 → s.getMem a = 0#64) :
    ∃ t, Steps im s 104577 109707 t ∧ t.pc = 0x20c8#64 ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = W 0xfa0000 ∧
      DataAt verifyData 0xff3c90 t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t := by
  have hm := mem24
  obtain ⟨hmeta, hlc, hsg⟩ := vfDisk_slices2 hdisk
  let u0 := s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q := fun _ => rfl
  have hu0_2 : u0.getReg .x2 = W 0xfffc80 := hsp
  -- Phase 1: FoldGenVf (odd @ 0xff3c90, even @ 0xff42a0)
  have hrFG0 := symRun_sound fg0Blk2 (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 hpc trivial
  let u1 := fg0Blk2.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2 : u1.getReg .x2 + 48#64 = W 0xffffd2 := by
    simp only [u1, Result.toState_getReg, fg0Blk2.res, RegFile.get, E.eval, BinOp.eval, hu0_2]; decide
  have hfF1 : fetch im u1 = some (.base (.JAL .x1 1204#21)) := by
    rw [CodeAt.fetch_at hcFG 7 0x4b4000ef#32 rfl u1 rfl]; rfl
  have hjF1 := step_jal hfF1
  let v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1204#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xffffd2 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := fun i hi => by
    have hm1 : v1.getHalfword (W (0xffffd2 + 2 * i)) = s.getHalfword (W (0xffffd2 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, show 0xffffd2 + 2 * i = 0xfffcd0 + 2 * (385 + i) by omega,
      FoldGen.half_of_dataAt hsg (by decide) (by rw [vsgAndTail2_len]; decide) (385 + i) (by rw [vsgAndTail2_len]; omega),
      descOdd_halves2 i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGenVf.tab_runV hcFT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xffffd2) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v1 (jal_pc_eq 0x2590#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hu1_2)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc' : sF1.pc = 0x2594#64 := jal_ret_eq hsF1_pc (by decide) 0x2590#64 rfl (by decide)
  have hsF1_m : MemEqOutside [(0xff3c90, 0xff42a0)] s sF1 := by
    have h := wrote_mem_outside hsF1_w (by decide)
    rw [FoldGenVf.rows_length 7 43 _ (by decide), show FoldGen.descOdd.length = 9 from rfl] at h
    exact fun q hq => (h q (by simp at hq ⊢; omega)).trans ((jal_getMem).trans (hu1_m q))
  have hsF1_odd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1 :=
    fold_odd_dataV hsF1_w ((jal_getMem).trans ((hu1_m _).trans (hzero _ (by decide) (by decide))))
  have hrFG1 := symRun_sound fg1Blk2 (code_slice hcFG 8 3 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  let u2 := fg1Blk2.res.toState sF1
  have hu2_m : ∀ q, u2.getMem q = sF1.getMem q := SymState.memEq_of_nil rfl sF1 _
  have hu2_10 : u2.getReg .x10 = W 0xff42a0 := by
    simp only [u2, Result.toState_getReg, fg1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsF1_10]; decide
  have hfF2 : fetch im u2 = some (.base (.JAL .x1 1188#21)) := by
    rw [CodeAt.fetch_at hcFG 11 0x4a4000ef#32 rfl u2 rfl]; rfl
  have hjF2 := step_jal hfF2
  let v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 1188#21)
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xffffe4 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := fun i hi => by
    have hm2 : v2.getHalfword (W (0xffffe4 + 2 * i)) = s.getHalfword (W (0xffffe4 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [FoldGen.align_toNat (by omega)]; omega)]
    rw [hm2, show 0xffffe4 + 2 * i = 0xfffcd0 + 2 * (394 + i) by omega,
      FoldGen.half_of_dataAt hsg (by decide) (by rw [vsgAndTail2_len]; decide) (394 + i) (by rw [vsgAndTail2_len]; omega),
      descEven_halves2 i hi]
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, hsF2_10, hsF2_2, _⟩ :=
    FoldGenVf.tab_runV hcFT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xffffe4) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x25a0#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hu2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc' : sF2.pc = 0x25a4#64 := jal_ret_eq hsF2_pc (by decide) 0x25a0#64 rfl (by decide)
  have hsF2_sp : sF2.getReg .x2 = W 0xffffc6 := by
    have : sF2.getReg .x2 + 48#64 = W 0xfffff6 := hsF2_2
    bv_omega
  have hfFJ : fetch im sF2 = some (.base (.JAL .x0 2093720#21)) := by
    rw [CodeAt.fetch_at hcFG 12 0xa98ff06f#32 rfl sF2 hsF2_pc']; rfl
  have hjFJ := step_jal hfFJ
  let sF := (sF2.setReg .x0 (sF2.pc + 4#64)).setPC (sF2.pc + signExtend21 2093720#21)
  have hsF_pc : sF.pc = 0x183c#64 := jal_pc_eq 0x25a4#64 hsF2_pc' (by decide)
  have hsF_sp : sF.getReg .x2 = W 0xffffc6 := (jal_getReg_ne (by decide)).trans hsF2_sp
  have hsF_10 : sF.getReg .x10 = W 0xff4a38 := (jal_getReg_ne (by decide)).trans hsF2_10
  have hsF_m2 : MemEqOutside [(0xff42a0, 0xff4a40)] sF1 sF := by
    have h := wrote_mem_outside hsF2_w (by decide)
    rw [FoldGenVf.rows_length 6 54 _ (by decide), show FoldGen.descEven.length = 9 from rfl] at h
    exact fun q hq => (jal_getMem).trans ((h q (by simp at hq ⊢; omega)).trans ((jal_getMem).trans (hu2_m q)))
  have hsF_m : MemEqOutside [(0xff3c90, 0xff4a40)] s sF := mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds : DataAt DpBoot.folds 0xff3c90 sF := by
    rw [fold_bytes_eq]
    have hodd : DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega)) (by rw [fold_odd_len]; decide)
    have hsF2_even : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF2 :=
      fold_even_dataV hsF2_w ((jal_getMem).trans ((hu2_m _).trans ((hsF1_m _ (by decide)).trans (hzero _ (by decide) (by decide)))))
    have heven : DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF :=
      fun i hi => (jal_getMem).trans (hsF2_even i hi)
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  -- Phase 2: buildAllDp2_run (0x183c -> 0x2b70, sp=0xffffc6, a0=0xfffca0, a1=0xff2568, t0=6!)
  obtain ⟨sDP, hrDP, hsDP_pc, hsDP_sp', hsDP_10, hsDP_11, hsDP_5, hsDP_tabs, hsDP_blk, hsDP_m⟩ :=
    buildAllDp2_run hcCopy hcRow hcChain hcTB hcEnd3 hcMid hcH0 hcH1b hcH2b hcH1 hcH4 hcH2 hcT (s := sF) hsF_pc hsF_sp hsF_10
  have hsDP_sp : sDP.getReg .x2 = W 0xffffc6 := hsDP_sp'.trans hsF_sp
  -- Phase 3a: jal copyWords @ 0x2b70 -> 0xff2568 (a0=0xfffca0, a1=0xff2568, t0=6 already set!)
  have hfM0 : fetch im sDP = some (.base (.JAL .x1 2094128#21)) := by
    rw [CodeAt.fetch_at hcVM 0 0xc30ff0ef#32 rfl sDP hsDP_pc]; rfl
  have hjM0 := step_jal hfM0
  let vM0 := (sDP.setReg .x1 (sDP.pc + 4#64)).setPC (sDP.pc + signExtend21 2094128#21)
  obtain ⟨sM1, hrM1, hsM1_pc, hsM1_pres, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src := 0xfffca0) (dst := 0xff2568) (n := 6) (s := vM0)
      (jal_pc_eq 0x2b70#64 hsDP_pc (by decide))
      ((jal_getReg_ne (by decide)).trans hsDP_10)
      ((jal_getReg_ne (by decide)).trans hsDP_11)
      ((jal_getReg_ne (by decide)).trans hsDP_5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc' : sM1.pc = 0x2b74#64 := jal_ret_eq hsM1_pc (by decide) 0x2b70#64 hsDP_pc (by decide)
  have hsM1_sp : sM1.getReg .x2 = W 0xffffc6 :=
    (hsM1_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hsDP_sp)
  have hsM1_lc : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM1 :=
    dataAt_copy_eq (s := s) hlc rfl (fun i hi =>
      (hsM1_cp i hi).trans ((jal_getMem).trans
        ((hsDP_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega)))))
  -- Phase 3b: vm1 (4w @ 0x2b74: a0=0xffffa5, a1=0xfe9cc0, t5=0) + jal poolNib (exits with a1=0xfea4c0!)
  have hrM1a := symRun_sound vm1Blk2 (code_slice hcVM 1 4 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1 := vm1Blk2.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q := SymState.memEq_of_nil rfl sM1 _
  have hm1_sp : m1.getReg .x2 = W 0xffffc6 := (SymState.regsPreserved (clob := [.x10, .x11, .x30]) rfl sM1 _ .x2 (by decide)).trans hsM1_sp
  have hm1_10 : m1.getReg .x10 = W 0xffffa5 := by
    simp only [m1, Result.toState_getReg, vm1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM1_sp]; decide
  have hfM1 : fetch im m1 = some (.base (.JAL .x1 2095652#21)) := by
    rw [CodeAt.fetch_at hcVM 5 0xa25ff0ef#32 rfl m1 rfl]; rfl
  have hjM1 := step_jal hfM1
  let vM1 := (m1.setReg .x1 (m1.pc + 4#64)).setPC (m1.pc + signExtend21 2095652#21)
  have hnib_bs : ∀ i < 45, vM1.getByte (W (0xffffa5 + i)) = poolNibBytes.getD i 0#8 := fun i hi => by
    have hm_eq : vM1.getByte (W (0xffffa5 + i)) = s.getByte (W (0xffffa5 + i)) := by
      unfold MachineState.getByte
      have ha_lo : 0xffffa0 ≤ (alignToDword (W (0xffffa5 + i))).toNat := by
        rw [FoldGen.align_toNat (by omega)]; omega
      rw [jal_getMem, hm1_m, hsM1_m _ (by simp; omega), jal_getMem,
        hsDP_m _ (by simp; omega), hsF_m _ (by simp; omega)]
    rw [hm_eq, show 0xffffa5 + i = 0xfffcd0 + (725 + i) by omega,
      byte_of_dataAt hsg (by decide) (by rw [vsgAndTail2_len]; decide) (725 + i) (by rw [vsgAndTail2_len]; omega),
      poolNib_bytes2 i hi]
  obtain ⟨sM2, hrM2, hsM2_pc, hsM2_pres, hsM2_11, hsM2_data, hsM2_m⟩ :=
    poolNib_run hcPN1 hcPNT7 hcPNM4 hcPNE2 (src := 0xffffa5) (dst := 0xfe9cc0) (s := vM1)
      (jal_pc_eq 0x2b84#64 rfl (by decide))
      ((jal_getReg_ne (by decide)).trans hm1_10)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) hnib_bs
  have hsM2_pc' : sM2.pc = 0x2b88#64 := jal_ret_eq hsM2_pc (by decide) 0x2b84#64 rfl (by decide)
  have hsM2_sp : sM2.getReg .x2 = W 0xffffc6 :=
    (hsM2_pres .x2 (by unfold pnAllClob; decide)).trans ((jal_getReg_ne (by decide)).trans hm1_sp)
  -- Phase 3c: vm2 (2w @ 0x2b88: a0=0xfffc80, t0=4) + jal copyWords -> 0xfea4c0 (falls straight into 0x2b94 vsgCode!)
  have hrM2a := symRun_sound vm2Blk2 (code_slice hcVM 6 2 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  let m2 := vm2Blk2.res.toState sM2
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q := SymState.memEq_of_nil rfl sM2 _
  have hm2_sp : m2.getReg .x2 = W 0xffffc6 := (SymState.regsPreserved (clob := [.x5, .x10]) rfl sM2 _ .x2 (by decide)).trans hsM2_sp
  have hm2_10 : m2.getReg .x10 = W 0xfffc80 := by
    simp only [m2, Result.toState_getReg, vm2Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM2_sp]; decide
  have hm2_11 : m2.getReg .x11 = W 0xfea4c0 := (SymState.regsPreserved (clob := [.x5, .x10]) rfl sM2 _ .x11 (by decide)).trans hsM2_11
  have hfM2 : fetch im m2 = some (.base (.JAL .x1 2094096#21)) := by
    rw [CodeAt.fetch_at hcVM 8 0xc10ff0ef#32 rfl m2 rfl]; rfl
  have hjM2 := step_jal hfM2
  let vM2 := (m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 2094096#21)
  obtain ⟨sM3, hrM3, hsM3_pc, hsM3_pres, _, hsM3_cp, hsM3_m⟩ :=
    copyWords_run hcCopy (src := 0xfffc80) (dst := 0xfea4c0) (n := 4) (s := vM2)
      (jal_pc_eq 0x2b90#64 rfl (by decide))
      ((jal_getReg_ne (by decide)).trans hm2_10)
      ((jal_getReg_ne (by decide)).trans hm2_11)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM3_pc' : sM3.pc = 0x2b94#64 := jal_ret_eq hsM3_pc (by decide) 0x2b90#64 rfl (by decide)
  have hsM3_sp : sM3.getReg .x2 = W 0xffffc6 :=
    (hsM3_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hm2_sp)
  have hsM3_meta : DataAt PairedDisk.metadata 0xfea4c0 sM3 :=
    dataAt_copy_eq (s := s) hmeta rfl (fun i hi =>
      (hsM3_cp i hi).trans ((jal_getMem).trans ((hm2_m _).trans ((hsM2_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm1_m _).trans ((hsM1_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
          ((jal_getMem).trans ((hsDP_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
            (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega)))))))))))
  have hsM3_m_s : MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] s sM3 := by
    intro q hq
    have hq1 : q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat := hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2 : q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat := hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM3_m q (by simp; omega)).trans ((jal_getMem).trans ((hm2_m q).trans ((hsM2_m q (by simp; omega)).trans
      ((jal_getMem).trans ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hsDP_m q (by simp; omega)).trans (hsF_m q (by simp; omega))))))))))
  have hsM3_pool : DataAt PairedDisk.pool 0xfe9cc0 sM3 := by
    have hdata : DataAt PairedDisk.dataBytes 0xfe9cc0 sM3 :=
      keep_data hsM2_data (fun a _ hi => (hsM3_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans
        ((jal_getMem).trans (hm2_m a))) (by rw [PairedDisk.dataBytes_length]; decide)
    have hblk' : DataAt PairedDisk.block 0xfea4e0 sM3 :=
      keep_data hsDP_blk (fun a _ hi => (hsM3_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm2_m a).trans ((hsM2_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
          ((jal_getMem).trans ((hm1_m a).trans ((hsM1_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
            jal_getMem))))))) (by rw [PairedDisk.block_len]; decide)
    have hlc' : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM3 :=
      keep_data hsM1_lc (fun a _ hi => (hsM3_m a (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm2_m a).trans ((hsM2_m a (by rw [pd_lc_len] at hi; simp; omega)).trans
          ((jal_getMem).trans (hm1_m a)))))) (by rw [pd_lc_len]; decide)
    have hpad : DataAt (List.replicate 984 (0#8)) 0xff2598 sM3 := by
      apply dataAt_zeros (by decide)
      intro i hi
      exact (hsM3_m_s (W (0xff2598 + 8 * i)) (by simp [W]; omega)).trans
        (hzero (W (0xff2598 + 8 * i)) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmt : DataAt (PairedDisk.metadata ++ PairedDisk.block) 0xfea4c0 sM3 :=
      joinData hsM3_meta hblk' (by rw [pd_meta_len]) (by rw [pd_meta_len])
    have hlc_pad : DataAt ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)) 0xff2568 sM3 :=
      joinData hlc' hpad (by rw [pd_lc_len]) (by rw [pd_lc_len])
    have h12 : DataAt (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) 0xfe9cc0 sM3 :=
      joinData hdata hmt (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hlen12 : (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)).length = 34984 := by
      rw [List.length_append, List.length_append, PairedDisk.dataBytes_length, pd_meta_len, PairedDisk.block_len]
    have hall := joinData h12 hlc_pad (by rw [hlen12]) (by rw [hlen12])
    have hpeq : PairedDisk.pool = (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) ++
        ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)) := by
      simp only [PairedDisk.pool, PairedDisk.tables, List.append_assoc]
    rwa [hpeq]
  have hsM3_folds : DataAt DpBoot.folds 0xff3c90 sM3 :=
    keep_data hsF_folds (fun a _ hi =>
      (hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
        ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm1_m a).trans
          ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
            (hsDP_m a (by rw [DpBoot.folds_len] at hi; simp; omega))))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM3_tabs : DataAt DpBoot.tables 0xff4a40 sM3 :=
    keep_data hsDP_tabs (fun a _ hi =>
      (hsM3_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
        ((hsM2_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans ((jal_getMem).trans ((hm1_m a).trans
          ((hsM1_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans jal_getMem)))))))
      (by rw [DpBoot.table_bytes]; decide)
  have hsM3_sg : DataAt (RankVf.vsgCompact ++ tailBytes2) 0xfffcd0 sM3 :=
    fun i hi => (hsM3_m_s _ (by
      rw [List.length_append, RankVf.vsgCompact_len, tailBytes2_len] at hi; simp; omega)).trans (hsg i hi)
  have hclean : RankBoot.CwGen.Clean sM3 0xffcf80 := by
    intro i _ lo hi
    unfold RankBoot.read MachineState.getWord32
    have hma : (alignToDword (W i)).toNat ≥ 0xffcf80 ∧ (alignToDword (W i)).toNat < 0xfffc40 := by
      rw [FoldGen.align_toNat (by omega)]; omega
    rw [hsM3_m_s _ (by simp; omega), hzero _ (by omega) hma.2]
    simp [extractWord32]
  obtain ⟨sR, hrR, hsR_pc, hsR_tail, hsR_m⟩ :=
    RankVf.vsg_install hcVsg hcM hcE hcEa hcLa hcH hcA hcB' rfl hsM3_pc' hsM3_sp
      hclean (by rw [tailBytes2_len]; decide) hsM3_sg
  have hfRJ : fetch im sR = some (.base (.JAL .x0 1760#21)) := by
    rw [CodeAt.fetch_at hcRJ 0 0x6e00006f#32 rfl sR hsR_pc]; rfl
  have hjRJ := step_jal hfRJ
  let sR' := (sR.setReg .x0 (sR.pc + 4#64)).setPC (sR.pc + signExtend21 1760#21)
  have hsR'_pc : sR'.pc = 0x27a4#64 := jal_pc_eq 0x20c4#64 hsR_pc (by decide)
  have hrEX := symRun_sound vfExitBlk2 hcEX sR' hsR'_pc trivial
  let t := vfExitBlk2.res.toState sR'
  have ht_m : ∀ q, t.getMem q = sR.getMem q := fun q => (SymState.memEq_of_nil rfl sR' _ q).trans jal_getMem
  have ht_m_sM3 : MemEqOutside [(0xffcf70, 0x1000000)] sM3 t := fun q hq =>
    (ht_m q).trans (hsR_m q hq)
  have ht_m_s : MemEqOutside [(0xfe9cc0, 0x1000000)] s t := fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m_sM3 q (by simp; omega)).trans (hsM3_m_s q (by simp; omega))
  have ht_pool : DataAt PairedDisk.pool 0xfe9cc0 t :=
    keep_data hsM3_pool (fun a _ hi => ht_m_sM3 a (by rw [PairedDisk.pool_len] at hi; simp; omega))
      (by rw [PairedDisk.pool_len]; decide)
  have ht_ro : DataAt verifyData 0xff3c90 t := by
    rw [DpBoot.original]
    have hf : DataAt DpBoot.folds 0xff3c90 t :=
      keep_data hsM3_folds (fun a _ hi => ht_m_sM3 a (by rw [DpBoot.folds_len] at hi; simp; omega))
        (by rw [DpBoot.folds_len]; decide)
    have htb : DataAt DpBoot.tables 0xff4a40 t :=
      keep_data hsM3_tabs (fun a _ hi => ht_m_sM3 a (by rw [DpBoot.table_bytes] at hi; simp; omega))
        (by rw [DpBoot.table_bytes]; decide)
    have hft : DataAt DpBoot.fixedTail 0xffcf70 t := fun i hi => (ht_m _).trans (hsR_tail i hi)
    exact joinData (joinData hf htb (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len]))
      hft (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
  have hsteps : Steps im s 104577 109707 t := by
    have hchain := hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2
      |>.trans hjFJ |>.trans hrDP |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
      |>.trans hjM1 |>.trans hrM2 |>.trans hrM2a |>.trans hjM2 |>.trans hrM3
      |>.trans hrR |>.trans hjRJ |>.trans hrEX
    exact Steps.of_eq hchain
      (by unfold FoldGenVf.tabStepsV; decide)
      (by unfold FoldGenVf.tabCyclesV; decide)
  exact ⟨t, hsteps, rfl, rfl, rfl, ht_ro, ht_pool, ht_m_s⟩

end ShrincsGolfCandidate.S2769.Machine.BootPackVf
