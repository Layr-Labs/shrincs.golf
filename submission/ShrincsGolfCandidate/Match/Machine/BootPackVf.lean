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
def vfFoldGlueCode2:List (BitVec 32):=[0x2f010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0xf3dff0ef#32, 0x00450513#32, 0x03500613#32, 0x00600693#32, 0xf2dff0ef#32]
def vfMainCode2:List (BitVec 32):=[0xee1ff0ef#32, 0xd3c10413#32, 0x00fea4b7#32, 0xcc048493#32, 0x01040513#32, 0x01040593#32, 0x0280006f#32, 0x00048593#32, 0xcec10513#32, 0x00400293#32, 0xeb9ff0ef#32]
def vfExitCode2:List (BitVec 32):=[0x01018093#32, 0x00fa0137#32]
def dpRowVf:List (BitVec 32):=[0x00058813#32, 0x40d702b3#32, 0x00329293#32, 0x005502b3#32, 0xff850313#32, 0x00000393#32, 0x00361893#32, 0x01158e33#32, 0x00053e83#32, 0x01d383b3#32, 0x0075b023#32, 0x00850513#32, 0x00858593#32, 0xfebe76e3#32, 0x00369e13#32, 0x01c80e33#32, 0x00379693#32, 0x00d806b3#32, 0x00800f93#32, 0x00800213#32, 0x02be6463#32, 0x00053e83#32, 0x00833f03#32, 0x01d383b3#32, 0x41e383b3#32, 0x0075b023#32, 0x01f50533#32, 0x00430333#32, 0x00858593#32, 0xfebe70e3#32, 0x02b6e663#32, 0x000fce63#32, 0x00828513#32, 0xff800f93#32, 0x01158e33#32, 0xfcde64e3#32, 0x00068e13#32, 0xfc1ff06f#32, 0x01150333#32, 0xff800213#32, 0xff1ff06f#32, 0x00080513#32, 0x00078693#32, 0x00c70733#32, 0x00008067#32]
def dpChainCode2:List (BitVec 32):=[0x00260693#32, 0x0016d293#32, 0x00100a13#32, 0x0145b023#32, 0x00858593#32, 0xfff28293#32, 0xfe02dae3#32, 0x00058513#32, 0x0145b023#32, 0x00858593#32, 0x001a0a13#32, 0xfeda6ae3#32, 0x00060693#32, 0xfff60713#32, 0x00171713#32, 0x014707b3#32, 0x0017d793#32, 0x7a1000ef#32, 0xfff90913#32, 0xfe0918e3#32, 0x00098067#32]
def bdpH0:List (BitVec 32):=[0x00850593#32, 0x02a00613#32, 0x00800913#32]
def bdpH1:List (BitVec 32):=[0xdb0ff9ef#32, 0x18e00793#32, 0x58c000ef#32]
def bdpH2:List (BitVec 32):=[0x81830513#32, 0x02900613#32]
def bdpEnd3:List (BitVec 32):=[0x0bd00693#32, 0x17800713#32, 0x0d100793#32]
def buildAllDpTailBlock:List (BitVec 32):=[0x00ff9537#32, 0xe3050513#32, 0x3c100293#32]
def buildAllDpMid:List (BitVec 32):=[0x574000ef#32, 0x18e00793#32, 0x56c000ef#32, 0x03500613#32, 0x00700913#32, 0xd7cff9ef#32]
def buildAllDpH1:List (BitVec 32):=[0x1bb00793#32, 0x558000ef#32, 0x03400613#32, 0x550000ef#32, 0x00fea5b7#32, 0x4e058593#32, 0x00700913#32, 0xd5cff9ef#32, 0x1b600793#32, 0x538000ef#32]
def buildAllDpH4:List (BitVec 32):=[0x1c000793#32, 0x530000ef#32]
def buildAllDpH2:List (BitVec 32):=[0xf11ff0ef#32, 0x95858513#32, 0x0d400693#32, 0x1a600713#32, 0x18b00793#32, 0x50c000ef#32, 0x0ef00293#32]
def buildAllDpTail2:List (BitVec 32):=[0xef5ff0ef#32, 0x1c000793#32, 0x4fc000ef#32, 0xd0c10513#32, 0x00600293#32]
def tailBytes2:List Byte:=[0#8] ++ foldDescBytes ++ (RankBoot.masks.drop 1).take 13
theorem tailBytes2_len:tailBytes2.length = 50:=by decide +kernel
def vsgAndTail2:List Byte:=RankBoot.CwGen.pairPacket ++ (RankVf.vsgCompact ++ tailBytes2)
theorem vsgAndTail2_len:vsgAndTail2.length = 753:=by
  rw [vsgAndTail2, List.length_append, List.length_append, RankVf.vsgCompact_len, tailBytes2_len]
  decide +kernel
def vfDiskPacked2:List Byte :=
  PairedDisk.metadata ++ PairedDisk.literals ++ PairedDisk.constants ++ vsgAndTail2
theorem vfDiskPacked2_len:vfDiskPacked2.length = 833:=by
  rw [vfDiskPacked2, List.length_append, List.length_append, List.length_append,
    vsgAndTail2_len]; rfl
theorem vfDisk_match2:Lz.bytesMatch vfDiskPacked2 Survive.vfDiskNat 0 = true:=by decide +kernel
private theorem mem24:MEMORY_BYTES = 2 ^ 24:=rfl
private theorem W_add (a b:Nat):W a + W b = W (a + b):=(BitVec.ofNat_add a b).symm
private theorem W_sub {a b:Nat} (h:b ≤ a):W a - W b = W (a - b):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, W, W, W]
  have e:a = (a - b) + b:=by omega
  conv_lhs => rw [e]
  simp only [BitVec.toNat_ofNat]
  omega
private theorem W_add_neg {a k:Nat} (hk:k ≤ a) (ha:a < 2 ^ 64) (hk1:1 ≤ k) :
    W a + W (2 ^ 64 - k) = W (a - k) :=
  Lz.W_add_neg hk ha hk1
private theorem W_sub1 {a:Nat} (ha1:1 ≤ a) (ha:a < 2 ^ 64) :
    W a + 18446744073709551615#64 = W (a - 1):=by
  rw [show (18446744073709551615#64:Word) = W (2 ^ 64 - 1) from by decide]
  exact W_add_neg ha1 ha (by decide)
private theorem W_sub8 {a:Nat} (ha8:8 ≤ a) (ha:a < 2 ^ 64) :
    W a + 18446744073709551608#64 = W (a - 8):=by
  rw [show (18446744073709551608#64:Word) = W (2 ^ 64 - 8) from by decide]
  exact W_add_neg ha8 ha (by decide)
private theorem W_eq_iff {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64):W a = W b ↔ a = b:=by
  constructor
  · exact Lz.W_inj ha hb
  · intro h; rw [h]
private theorem W_beq_iff {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    (W a == W b) = decide (a = b):=by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact W_eq_iff ha hb
private theorem W_bne_iff {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    (W a != W b) = decide (a ≠ b):=by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  exact not_congr (W_eq_iff ha hb)
private theorem W_shl3 {n:Nat} (hn:8 * n < 2 ^ 64) :
    W n <<< ((3#64:Word).toNat % 64) = W (8 * n):=by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n <<< 3).toNat = (BitVec.ofNat 64 (8 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring
private theorem W_shl1 {n:Nat} (hn:2 * n < 2 ^ 64) :
    W n <<< ((1#64:Word).toNat % 64) = W (2 * n):=by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n <<< 1).toNat = (BitVec.ofNat 64 (2 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring
private theorem W_shr1 {n:Nat} (hn:n < 2 ^ 64) :
    W n >>> ((1#64:Word).toNat % 64) = W (n / 2):=by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n >>> 1).toNat = (BitVec.ofNat 64 (n / 2)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
private theorem W_slt_iff {a b:Nat} (ha:a < 2 ^ 63) (hb:b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b):=by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    if_pos (by omega), if_pos (by omega)]
  simp only [Int.ofNat_lt]
private theorem W_ult_iff {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    (W a).ult (W b) = decide (a < b) :=
  WDp.ofNat_ult ha hb
private theorem W_ule_iff {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    (W a).ule (W b) = decide (a ≤ b):=by
  rw [BitVec.ule, W, W, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
private theorem rel_pc (base:Word) (off1 off2:Nat) :
    W (0x1000 + 4 * off2) + ((base + W (4 * off1)) - 0x1000#64) =
      base + W (4 * (off1 + off2)):=by
  have h1:W (0x1000 + 4 * off2) = 0x1000#64 + W (4 * off2):=by rw [W_add]
  rw [h1]; simp only [W, BitVec.ofNat_add, Nat.mul_add]; bv_omega
private theorem rel_pc_back (base:Word) (off1 k:Nat) (hk:k ≤ off1) (hk4:4 * k ≤ 0x1000) :
    W (0x1000 - 4 * k) + ((base + W (4 * off1)) - 0x1000#64) =
      base + W (4 * (off1 - k)):=by
  have h1:4 * (off1 - k) + 4 * k = 4 * off1:=by omega
  have h2:(0x1000 - 4 * k) + 4 * k = 0x1000:=by omega
  have h3:W (4 * (off1 - k)) + W (4 * k) = W (4 * off1):=by rw [W_add, h1]
  have h4:W (0x1000 - 4 * k) + W (4 * k) = 0x1000#64:=by rw [W_add, h2]
  bv_omega
private theorem jal_rel (base:Word) (off1 off2:Nat) (imm:BitVec 21) (tgt:Word)
    (h:W off1 + W off2 + signExtend21 imm = tgt) :
    (base + W off1) + W off2 + signExtend21 imm = base + tgt:=by
  rw [BitVec.add_assoc base, BitVec.add_assoc base, h]
private theorem jal_rel0 (base:Word) (off1 off2:Nat) (imm:BitVec 21)
    (h:W off1 + W off2 + signExtend21 imm = 0#64) :
    (base + W off1) + W off2 + signExtend21 imm = base:=by
  rw [jal_rel base off1 off2 imm 0#64 h, BitVec.add_zero]
private theorem step_jal {im:Image} {s:MachineState} {rd:Reg} {off:BitVec 21}
    (hf:fetch im s = some (.base (.JAL rd off))) :
    Steps im s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  FoldGen.BootNtt.Steps.of_jal_reg hf
private theorem step_jalr0 {im:Image} {s:MachineState} {rs:Reg}
    (hf:fetch im s = some (.base (.JALR .x0 rs 0#12))) :
    Steps im s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) :=
  FoldGen.BootNtt.Steps.of_jalr_reg hf
private theorem mem_trans_single {s u t:MachineState} {a b c:Nat}
    (h1:MemEqOutside [(a, b)] s u) (h2:MemEqOutside [(b, c)] u t)
    (hab:a ≤ b) (hbc:b ≤ c):MemEqOutside [(a, c)] s t :=
  RankBoot.Tail.merge h1 h2 hab hbc
private theorem mem_mono_single {s t:MachineState} {a b a' b':Nat}
    (h:MemEqOutside [(a, b)] s t) (ha:a' ≤ a) (hb:b ≤ b') :
    MemEqOutside [(a', b')] s t:=by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact h q (by simp; omega)
private theorem code_sub_w {im:Image} {pc:Word} {ws:List (BitVec 32)}
    (hc:CodeAt im pc ws) (i n:Nat) (h:i + n ≤ ws.length) :
    CodeAt im (pc + W (4 * i)) ((ws.drop i).take n) :=
  CodeAt.sub hc i n h
private theorem code_slice {im:Image} {pc pc':Word} {ws sub:List (BitVec 32)}
    (hc:CodeAt im pc ws) (i n:Nat) (h:i + n ≤ ws.length)
    (hpc:pc + W (4 * i) = pc') (heq:(ws.drop i).take n = sub) :
    CodeAt im pc' sub :=
  hpc ▸ heq ▸ CodeAt.sub hc i n h
private theorem jal_getReg_ne {s:MachineState} {rd r:Reg} {a b:Word} (h:r ≠ rd) :
    ((s.setReg rd a).setPC b).getReg r = s.getReg r:=by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h.symm]
private theorem jal_getReg_eq {s:MachineState} {rd:Reg} {a b:Word} (h:rd ≠ .x0) :
    ((s.setReg rd a).setPC b).getReg rd = a:=by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]
private theorem jal_getMem {s:MachineState} {rd:Reg} {a b q:Word} :
    ((s.setReg rd a).setPC b).getMem q = s.getMem q:=by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
private theorem jal_pc_eq {s:MachineState} {rd:Reg} {a off tgt:Word}
    (pc0:Word) (hp:s.pc = pc0) (h:pc0 + off = tgt) :
    ((s.setReg rd a).setPC (s.pc + off)).pc = tgt:=by
  change s.pc + off = tgt; rw [hp, h]
private theorem jal_ret_eq {s t:MachineState} {rd:Reg} {off tgt:Word}
    (hret:t.pc = ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + off)).getReg rd &&& ~~~1#64)
    (hrd:rd ≠ .x0) (pc0:Word) (hp:s.pc = pc0) (h:(pc0 + 4#64) &&& ~~~1#64 = tgt) :
    t.pc = tgt:=by
  rw [hret, jal_getReg_eq hrd, hp, h]
private theorem RegsPreserved.mono {xs ys:List Reg} {s t:MachineState}
    (h:RegsPreserved xs s t) (hsub:xs.all (fun r => decide (r ∈ ys)) = true) :
    RegsPreserved ys s t:=fun r hr =>
  h r (fun hx => hr (of_decide_eq_true (List.all_eq_true.mp hsub r hx)))
private theorem bv_and_not1_of_mod4 {a:Word} (h4:a.toNat % 4 = 0):a &&& ~~~1#64 = a:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hn:(~~~(1#64:Word)).toNat = 2 ^ 64 - 2:=by decide
  rw [hn]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    have h0:a.toNat.testBit 0 = false:=by rw [Nat.testBit_zero]; simp; omega
    rw [h0, Bool.false_and]
  | succ k =>
    by_cases hk:k + 1 < 64
    · have h1 : ∀ k < 63, (2 ^ 64 - 2:Nat).testBit (k + 1) = true:=by decide
      rw [h1 k (by omega), Bool.and_true]
    · have ha:a.toNat < 2 ^ (k + 1) :=
        lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow ha, Bool.false_and]
private theorem pc_add_mod4 {pc:Word} (hpc:pc.toNat % 4 = 0) (k:Nat) (hk:k % 4 = 0) :
    (pc + W k).toNat % 4 = 0:=by
  rw [BitVec.toNat_add, W, BitVec.toNat_ofNat]
  omega
private theorem count_r0 (w p:Nat):WDp.count w p 0 0 = 1:=by
  simp [WDp.count, cntCut, S2795.cntW]
private theorem count_r1 {w p x:Nat} (hw:1 < w) (hx:x < widthAt w p 0) :
    WDp.count w p 1 x = 1:=by
  induction x with
  | zero => rw [WDp.count_zero w p 0 hw, count_r0]
  | succ x ih =>
    have h:=WDp.count_step w p 0 x
    rw [dc, if_neg (by omega), Nat.add_zero,
      WDp.count_outside hw p 0 (x + 1) (by simp [dpDegree]), Nat.add_zero] at h
    rw [h, ih (by omega)]
private theorem count_r2 {w p x:Nat} (hw:1 < w) (h01:widthAt w p 0 = widthAt w p 1)
    (hx:x < widthAt w p 1) :
    WDp.count w p 2 x = x + 1:=by
  induction x with
  | zero => rw [WDp.count_zero w p 1 hw, count_r1 hw (by omega)]
  | succ x ih =>
    have h:=WDp.count_step w p 1 x
    rw [dc, if_neg (by omega), Nat.add_zero, count_r1 hw (by omega)] at h
    rw [h, ih (by omega)]
private theorem dp_step_add {w p k x:Nat} (hx:x + 1 < widthAt w p k) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) =
      W (WDp.count w p (k + 1) (x + 1)):=by
  have h:=WDp.count_step w p k x
  rw [dc, if_neg (by omega), Nat.add_zero] at h
  rw [W_add, ← h]
private theorem dp_step_sub {w p k x:Nat} (hx:widthAt w p k ≤ x + 1) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) -
      W (WDp.count w p k (x + 1 - widthAt w p k)) =
      W (WDp.count w p (k + 1) (x + 1)):=by
  have h:=WDp.count_step w p k x
  rw [dc, if_pos hx] at h
  rw [W_add, ← h, W, W, BitVec.ofNat_add, BitVec.add_sub_cancel]
private abbrev dpVfInitCode    : List (BitVec 32):=dpRowVf.take 8
private abbrev dpVfP1Code      : List (BitVec 32):=(dpRowVf.drop 8).take 6
private abbrev dpVfSetupCode   : List (BitVec 32):=(dpRowVf.drop 14).take 7
private abbrev dpVfBodyCode    : List (BitVec 32):=(dpRowVf.drop 21).take 9
private abbrev dpVfEndChkCode  : List (BitVec 32):=(dpRowVf.drop 30).take 1
private abbrev dpVfFlipChkCode : List (BitVec 32):=(dpRowVf.drop 31).take 1
private abbrev dpVfP3SetupCode : List (BitVec 32):=(dpRowVf.drop 32).take 4
private abbrev dpVfFinalEndCode: List (BitVec 32):=(dpRowVf.drop 36).take 2
private abbrev dpVfP4SetupCode : List (BitVec 32):=(dpRowVf.drop 38).take 3
private abbrev dpVfRetCode     : List (BitVec 32):=(dpRowVf.drop 41).take 3
shrincs_block dpVfInitBlk    := symRun {} dpVfInitCode    0x1000#64 8
shrincs_block dpVfP1Blk      := symRun {} dpVfP1Code      0x1000#64 6
shrincs_block dpVfSetupBlk   := symRun {} dpVfSetupCode   0x1000#64 7
shrincs_block dpVfBodyBlk    := symRun {} dpVfBodyCode    0x1000#64 9
shrincs_block dpVfEndChkBlk  := symRun {} dpVfEndChkCode  0x1000#64 1
shrincs_block dpVfFlipChkBlk := symRun {} dpVfFlipChkCode 0x1000#64 1
shrincs_block dpVfP3SetupBlk := symRun {} dpVfP3SetupCode 0x1000#64 4
shrincs_block dpVfFinalEndBlk:= symRun {} dpVfFinalEndCode 0x1000#64 2
shrincs_block dpVfP4SetupBlk := symRun {} dpVfP4SetupCode 0x1000#64 3
shrincs_block dpVfRetBlk     := symRun {} dpVfRetCode     0x1000#64 3
private def dpVfBodyClob:List Reg:=[.x4, .x5, .x6, .x7, .x10, .x11, .x13, .x16, .x17, .x28, .x29, .x30, .x31]
private def dpRowVfClob:List Reg:=.x4 :: dpRowClob
def dpVfP2Cost (n:Nat):Nat:=9 * n
def dpRowVfCost (W L S:Nat):Nat :=
  let n2:=L - W
  let c2:=7 + dpVfP2Cost n2 + 1
  let c34:=if S ≤ L then 0 else 6 + 9 * (S - L) + (if W + L < S then 7 else 2)
  8 + 6 * W + c2 + c34 + 4
private theorem dpVf_p1_loop {im:Image} {pc:Word} (hc:CodeAt im (pc + W 32) dpVfP1Code)
    {w p k src dst L:Nat} (hw:1 < w) (hW:widthAt w p k ≤ L) :
    ∀ (rem x:Nat) (s:MachineState), 1 ≤ rem → x + rem = widthAt w p k →
      s.pc = pc + W 32 →
      s.getReg .x10 = W (src + 8 * x) → s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) →
      s.getReg .x28 = W (dst + 8 * (widthAt w p k - 1)) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * widthAt w p k ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * widthAt w p k ≤ src) →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧ t.pc = pc + W 56 ∧
        RegsPreserved [.x10, .x7, .x11, .x29] s t ∧
        t.getReg .x10 = W (src + 8 * widthAt w p k) ∧
        t.getReg .x11 = W (dst + 8 * widthAt w p k) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (widthAt w p k - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * widthAt w p k)] s t:=by
  have hm:=mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxr hpc h5 h11 h7 h28 hhr hs8 hd8 hsz hdz hsep
    let p1:=dpVfP1Blk.res.pc.eval s + ((pc + W 32) - 0x1000#64)
    let u:=dpVfP1Blk.res.st.toState s p1
    have hrun:Steps im s 6 6 u:=symRun_reloc dpVfP1Blk rfl hc s hpc (by
      simp only [Result.obligs, dpVfP1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), safeWord (by omega) (by decide) (by omega)⟩)
    have hacc:s.getReg .x7 + s.getMem (W (src + 8 * x)) = W (WDp.count w p (k + 1) x):=by
      rw [h7, hhr x (by omega)]
      cases x with
      | zero => rw [if_pos rfl, BitVec.zero_add, WDp.count_zero w p k hw]
      | succ x' => rw [if_neg (Nat.succ_ne_zero x')]; exact dp_step_add (by omega)
    have hu5:u.getReg .x10 = W (src + 8 * (x + 1)):=by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_add]; exact congrArg W (by omega)
    have hu11:u.getReg .x11 = W (dst + 8 * (x + 1)):=by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7:u.getReg .x7 = W (WDp.count w p (k + 1) x):=by
      simp only [u, SymState.toState_getReg, dpVfP1Blk.res, RegFile.get, E.eval, BinOp.eval, h5, BitVec.add_zero]
      exact hacc
    have hu_pres:RegsPreserved [.x10, .x7, .x11, .x29] s u:=SymState.regsPreserved rfl s p1
    have huw:u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x):=by
      simp only [u, SymState.toState_getMem, dpVfP1Blk.res, memEval, Addr.eval, E.eval,
        h5, h11, BitVec.add_zero, if_true]
      exact hacc
    have humem:MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u:=by
      have h1:MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u:=by
        apply region s p1 .x11 h11 (len:=8) (by omega)
        intro kv hk
        simp only [dpVfP1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
      exact h1
    have hupc:u.pc = if r = 0 then pc + W 56 else pc + W 32:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpVfP1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0:r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (8 + 6) = 56 from rfl] using rel_pc pc 8 6
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (8 + 0) = 32 from rfl] using rel_pc pc 8 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres,
        by rw [hu5]; exact congrArg W (by omega), by rw [hu11]; exact congrArg W (by omega),
        by rw [hu7]; exact congrArg (fun n => W (WDp.count w p (k + 1) n)) (by omega), ?_,
        by simpa only [show x + 1 = widthAt w p k by omega] using humem⟩
      intro i hi
      obtain rfl:i = 0:=by omega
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
private theorem dpVf_p2_loop {im:Image} {pc:Word} (hc:CodeAt im pc dpRowVf)
    {w p k src dst L:Nat} (hw:1 < w) :
    ∀ (rem x:Nat) (s:MachineState), 1 ≤ rem → widthAt w p k ≤ x → x + rem = L →
      s.pc = pc + W 84 →
      s.getReg .x10 = W (src + 8 * x) →
      s.getReg .x6 + 8#64 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) → s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x28 = W (dst + 8 * (L - 1)) →
      s.getReg .x31 = 8#64 → s.getReg .x4 = 8#64 →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * L ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * L ≤ src) →
      ∃ t, Steps im s (dpVfP2Cost rem) (dpVfP2Cost rem) t ∧ t.pc = pc + W 120 ∧
        RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x6 + 8#64 = W (src + 8 * (L - widthAt w p k)) ∧
        t.getReg .x11 = W (dst + 8 * L) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * L)] s t:=by
  have hm:=mem24
  have hcB:CodeAt im (pc + W 84) dpVfBodyCode:=CodeAt.sub hc 21 9 (by decide)
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxW hxL hpc h10 h6 h11 h7 h28 h31 h4 hhr hs8 hd8 hsz hdz hsep
    have hWw1:1 ≤ widthAt w p k:=by unfold widthAt; split <;> omega
    let p1:=dpVfBodyBlk.res.pc.eval s + ((pc + W 84) - 0x1000#64)
    let u:=dpVfBodyBlk.res.st.toState s p1
    have hsw2:=safeWord (a:=src + 8 * (x - widthAt w p k)) (off:=0)
      (by omega) (by decide) (by omega)
    have hrun:Steps im s 9 9 u:=symRun_reloc dpVfBodyBlk rfl hcB s hpc (by
      simp only [Result.obligs, dpVfBodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h6, h11, W]
      exact ⟨safeWord (by omega) (by decide) (by omega), by simpa using hsw2,
             safeWord (by omega) (by decide) (by omega)⟩)
    have hacc:s.getReg .x7 + s.getMem (W (src + 8 * x)) -
        s.getMem (W (src + 8 * (x - widthAt w p k))) = W (WDp.count w p (k + 1) x):=by
      rw [h7, hhr x (by omega), hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w:=w) (p:=p) (k:=k) (x:=x - 1) (by omega)
    have hup:RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s u:=SymState.regsPreserved rfl s p1
    have hu10:u.getReg .x10 = W (src + 8 * (x + 1)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h31]
      rw [W_add]; exact congrArg W (by omega)
    have hu6:u.getReg .x6 + 8#64 = W (src + 8 * (x + 1 - widthAt w p k)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h4]
      rw [h6, W_add]; exact congrArg W (by omega)
    have hu11:u.getReg .x11 = W (dst + 8 * (x + 1)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7:u.getReg .x7 = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h6, BitVec.add_zero]
      exact hacc
    have huw:u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getMem]
      simp only [dpVfBodyBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h6, h11, BitVec.add_zero, if_true]
      exact hacc
    have hum:MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u:=by
      have h1:MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u:=by
        apply region s p1 .x11 h11 (len:=8) (by omega)
        intro kv hk
        simp only [dpVfBodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1; exact h1
    have hupc:u.pc = if r = 0 then pc + W 120 else pc + W 84:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpVfBodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0:r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (21 + 9) = 120 from rfl] using rel_pc pc 21 9
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (21 + 0) = 84 from rfl] using rel_pc pc 21 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, Steps.of_eq hrun (by unfold dpVfP2Cost; omega) (by unfold dpVfP2Cost; omega), hupc, hup,
        by rw [hu6, show x + 1 = L by omega],
        by rw [hu11, show x + 1 = L by omega],
        by rw [hu7, show L - 1 = x by omega],
        (fun i hi => by
          obtain rfl:i = 0:=by omega
          rw [Nat.add_zero]; exact huw),
        by simpa only [show x + 1 = L by omega] using hum⟩
    | succ r' =>
      rw [if_neg (by omega)] at hupc
      have hhru:HalfRow u w p k src L:=hhr.keep hum hsz (by rcases hsep with h | h <;> omega)
      obtain ⟨t, hrest, htpc, htpres, ht6, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu10 hu6 hu11
          (by simpa only [Nat.add_sub_cancel] using hu7)
          ((hup .x28 (by decide)).trans h28) ((hup .x31 (by decide)).trans h31)
          ((hup .x4 (by decide)).trans h4) hhru hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrest) (by unfold dpVfP2Cost; omega) (by unfold dpVfP2Cost; omega), htpc,
        hup.trans htpres (fun _ h => h) (fun _ h => h), ht6, ht11, ht7, ?_,
        mem_trans_single hum htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)
private theorem dpVf_p3_loop {im:Image} {pc:Word} (hc:CodeAt im pc dpRowVf)
    {w p k src dst L S:Nat} (hw:1 < w) (hl:dpDegree w p k < 2 * L)
    (hWL:widthAt w p k ≤ L) (hSD:S ≤ dpDegree w p k) :
    let m3:=min S (widthAt w p k + L)
    ∀ (rem x:Nat) (s:MachineState), 1 ≤ rem → L ≤ x → x + rem = m3 →
      s.pc = pc + W 84 →
      s.getReg .x10 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 + 8#64 = W (src + 8 * (x - widthAt w p k)) →
      s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x31 = 18446744073709551608#64 → s.getReg .x4 = 8#64 →
      s.getReg .x28 = W (dst + 8 * (m3 - 1)) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * S ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) →
      ∃ t, Steps im s (9 * rem) (9 * rem) t ∧ t.pc = pc + W 120 ∧
        RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x10 = W (src + 8 * (dpDegree w p k - m3)) ∧
        t.getReg .x6 + 8#64 = W (src + 8 * (m3 - widthAt w p k)) ∧
        t.getReg .x11 = W (dst + 8 * m3) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (m3 - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * m3)] s t:=by
  have hm:=mem24
  have hcB:CodeAt im (pc + W 84) dpVfBodyCode:=CodeAt.sub hc 21 9 (by decide)
  intro m3 rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxL hxr hpc h10 h6 h11 h7 h31 h4 h28 hhr hs8 hd8 hsz hdz hsep
    have hWw1:1 ≤ widthAt w p k:=by unfold widthAt; split <;> omega
    have hx_le_D:x ≤ dpDegree w p k:=by unfold m3 at hxr; omega
    have hm3_le:m3 ≤ S:=by unfold m3; omega
    have hm3_le2:m3 ≤ widthAt w p k + L:=by unfold m3; omega
    let p1:=dpVfBodyBlk.res.pc.eval s + ((pc + W 84) - 0x1000#64)
    let u:=dpVfBodyBlk.res.st.toState s p1
    have hsw2:=safeWord (a:=src + 8 * (x - widthAt w p k)) (off:=0)
      (by omega) (by decide) (by omega)
    have hrun:Steps im s 9 9 u:=symRun_reloc dpVfBodyBlk rfl hcB s hpc (by
      simp only [Result.obligs, dpVfBodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h6, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), by simpa using hsw2,
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc:s.getReg .x7 + s.getMem (W (src + 8 * (dpDegree w p k - x))) -
        s.getMem (W (src + 8 * (x - widthAt w p k))) = W (WDp.count w p (k + 1) x):=by
      rw [h7, hhr.read_reflect hw hl hxL hx_le_D, hhr (x - widthAt w p k) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w:=w) (p:=p) (k:=k) (x:=x - 1) (by omega)
    have hup:RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s u:=SymState.regsPreserved rfl s p1
    have hu10:u.getReg .x10 = W (src + 8 * (dpDegree w p k - (x + 1))):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h31]
      rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
    have hu6:u.getReg .x6 + 8#64 = W (src + 8 * (x + 1 - widthAt w p k)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h4]
      rw [h6, W_add]; exact congrArg W (by omega)
    have hu11:u.getReg .x11 = W (dst + 8 * (x + 1)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7:u.getReg .x7 = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h6, BitVec.add_zero]
      exact hacc
    have huw:u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getMem]
      simp only [dpVfBodyBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h6, h11, BitVec.add_zero, if_true]
      exact hacc
    have hum:MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u:=by
      have h1:MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u:=by
        apply region s p1 .x11 h11 (len:=8) (by omega)
        intro kv hk
        simp only [dpVfBodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1; exact h1
    have hupc:u.pc = if r = 0 then pc + W 120 else pc + W 84:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpVfBodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0:r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (21 + 9) = 120 from rfl] using rel_pc pc 21 9
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (21 + 0) = 84 from rfl] using rel_pc pc 21 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, Steps.of_eq hrun (by omega) (by omega), hupc, hup,
        by rw [hu10, show x + 1 = m3 by omega],
        by rw [hu6, show x + 1 = m3 by omega],
        by rw [hu11, show x + 1 = m3 by omega],
        by rw [hu7, show m3 - 1 = x by omega],
        (fun i hi => by
          obtain rfl:i = 0:=by omega
          rw [Nat.add_zero]; exact huw),
        by simpa only [show x + 1 = m3 by omega] using hum⟩
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht10, ht6, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu10 hu6 hu11
          (by simpa only [Nat.add_sub_cancel] using hu7)
          ((hup .x31 (by decide)).trans h31) ((hup .x4 (by decide)).trans h4)
          ((hup .x28 (by decide)).trans h28)
          (hhr.keep hum hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hup.trans htpres (fun _ h => h) (fun _ h => h), ht10, ht6, ht11, ht7, ?_,
        mem_trans_single hum htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)
private theorem dpVf_p4_loop {im:Image} {pc:Word} (hc:CodeAt im pc dpRowVf)
    {w p k src dst L S:Nat} (hw:1 < w) (hl:dpDegree w p k < 2 * L)
    (hSD:S ≤ dpDegree w p k) :
    ∀ (rem x:Nat) (s:MachineState), 1 ≤ rem → widthAt w p k + L < x → x + rem = S →
      s.pc = pc + W 84 →
      s.getReg .x10 = W (src + 8 * (dpDegree w p k - x)) →
      s.getReg .x6 + 8#64 = W (src + 8 * (dpDegree w p k - (x - widthAt w p k))) →
      s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x7 = W (WDp.count w p (k + 1) (x - 1)) →
      s.getReg .x31 = 18446744073709551608#64 → s.getReg .x4 = 18446744073709551608#64 →
      s.getReg .x28 = W (dst + 8 * (S - 1)) →
      HalfRow s w p k src L →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * L ≤ MEMORY_BYTES → dst + 8 * S ≤ MEMORY_BYTES →
      (src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) →
      ∃ t, Steps im s (9 * rem) (9 * rem) t ∧ t.pc = pc + W 120 ∧
        RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s t ∧
        t.getReg .x10 = W (src + 8 * (dpDegree w p k - S)) ∧
        t.getReg .x6 + 8#64 = W (src + 8 * (dpDegree w p k - (S - widthAt w p k))) ∧
        t.getReg .x11 = W (dst + 8 * S) ∧
        t.getReg .x7 = W (WDp.count w p (k + 1) (S - 1)) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MemEqOutside [(dst + 8 * x, dst + 8 * S)] s t:=by
  have hm:=mem24
  have hcB:CodeAt im (pc + W 84) dpVfBodyCode:=CodeAt.sub hc 21 9 (by decide)
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxWL hxr hpc h10 h6 h11 h7 h31 h4 h28 hhr hs8 hd8 hsz hdz hsep
    have hWw1:1 ≤ widthAt w p k:=by unfold widthAt; split <;> omega
    let p1:=dpVfBodyBlk.res.pc.eval s + ((pc + W 84) - 0x1000#64)
    let u:=dpVfBodyBlk.res.st.toState s p1
    have hsw2:=safeWord (a:=src + 8 * (dpDegree w p k - (x - widthAt w p k))) (off:=0)
      (by omega) (by decide) (by omega)
    have hrun:Steps im s 9 9 u:=symRun_reloc dpVfBodyBlk rfl hcB s hpc (by
      simp only [Result.obligs, dpVfBodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h6, h11, W]
      refine ⟨safeWord (by omega) (by decide) (by omega), by simpa using hsw2,
              safeWord (by omega) (by decide) (by omega)⟩)
    have hacc:s.getReg .x7 + s.getMem (W (src + 8 * (dpDegree w p k - x))) -
        s.getMem (W (src + 8 * (dpDegree w p k - (x - widthAt w p k)))) =
        W (WDp.count w p (k + 1) x):=by
      rw [h7, hhr.read_reflect hw hl (by omega) (by omega),
        hhr.read_reflect hw hl (by omega) (by omega)]
      simpa only [show x - 1 + 1 = x by omega] using dp_step_sub (w:=w) (p:=p) (k:=k) (x:=x - 1) (by omega)
    have hup:RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] s u:=SymState.regsPreserved rfl s p1
    have hu10:u.getReg .x10 = W (src + 8 * (dpDegree w p k - (x + 1))):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h31]
      rw [W_sub8 (by omega) (by omega)]; exact congrArg W (by omega)
    have hu6:u.getReg .x6 + 8#64 =
        W (src + 8 * (dpDegree w p k - (x + 1 - widthAt w p k))):=by
      have hstep:u.getReg .x6 + 8#64 = s.getReg .x6:=by
        rw [SymState.toState_getReg]
        simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h4]
        bv_omega
      rw [hstep]
      have h6':s.getReg .x6 + 8#64 =
          W (src + 8 * (dpDegree w p k - (x + 1 - widthAt w p k))) + 8#64:=by
        rw [h6, W_add]; exact congrArg W (by omega)
      have h6'':=congrArg (fun y:Word => y - 8#64) h6'
      simpa only [BitVec.add_sub_cancel] using h6''
    have hu11:u.getReg .x11 = W (dst + 8 * (x + 1)):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h11]
      rw [W_add]; exact congrArg W (by omega)
    have hu7:u.getReg .x7 = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getReg]
      simp only [dpVfBodyBlk.res, RegFile.get, E.eval, BinOp.eval, h10, h6, BitVec.add_zero]
      exact hacc
    have huw:u.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x):=by
      rw [SymState.toState_getMem]
      simp only [dpVfBodyBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h6, h11, BitVec.add_zero, if_true]
      exact hacc
    have hum:MemEqOutside [(dst + 8 * x, dst + 8 * (x + 1))] s u:=by
      have h1:MemEqOutside [(dst + 8 * x, dst + 8 * x + 8)] s u:=by
        apply region s p1 .x11 h11 (len:=8) (by omega)
        intro kv hk
        simp only [dpVfBodyBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact ⟨0, by decide, hk ▸ rfl⟩
      rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1; exact h1
    have hupc:u.pc = if r = 0 then pc + W 120 else pc + W 84:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [dpVfBodyBlk.res, E.eval, BinOp.eval, CmpOp.eval, h11, h28, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0:r = 0
      · rw [decide_eq_true (by omega), Bool.not_true, if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (21 + 9) = 120 from rfl] using rel_pc pc 21 9
      · rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl, if_neg hr0]
        simpa only [show 4 * (21 + 0) = 84 from rfl] using rel_pc pc 21 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, Steps.of_eq hrun (by omega) (by omega), hupc, hup,
        by rw [hu10, show x + 1 = S by omega],
        by rw [hu6, show x + 1 = S by omega],
        by rw [hu11, show x + 1 = S by omega],
        by rw [hu7, show S - 1 = x by omega],
        (fun i hi => by
          obtain rfl:i = 0:=by omega
          rw [Nat.add_zero]; exact huw),
        by simpa only [show x + 1 = S by omega] using hum⟩
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht10, ht6, ht11, ht7, htw, htmem⟩ :=
        ih (x + 1) u (by omega) (by omega) (by omega) hupc hu10 hu6 hu11
          (by simpa only [Nat.add_sub_cancel] using hu7)
          ((hup .x31 (by decide)).trans h31) ((hup .x4 (by decide)).trans h4)
          ((hup .x28 (by decide)).trans h28)
          (hhr.keep hum hsz (by omega)) hs8 hd8 hsz hdz hsep
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hup.trans htpres (fun _ h => h) (fun _ h => h), ht10, ht6, ht11, ht7, ?_,
        mem_trans_single hum htmem (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show x + 1 + j = x + (j + 1) by omega] using htw j (by omega)
private theorem dpRowVf_finish {im:Image} {pc:Word} (hc:CodeAt im pc dpRowVf)
    {w p k src dst L S:Nat} {s v:MachineState} {st_c:Nat} {z:Word}
    (hw:1 < w) (hD2:2 ≤ dpDegree w p k) (hD_lt:dpDegree w p k + widthAt w p k < 2 ^ 64)
    (h12:s.getReg .x12 = W (widthAt w p k - 1)) (h14:s.getReg .x14 = W (dpDegree w p k - 2))
    (h15:s.getReg .x15 = W (S - 1))
    (hsv:Steps im s st_c st_c v) (hvpc:v.pc = pc + W 164)
    (hvpres:RegsPreserved dpVfBodyClob s v)
    (hv5:v.getReg .x5 = z)
    (hv6:widthAt w p k + L < S →
      v.getReg .x6 = W (src + 8 * (dpDegree w p k - (S - widthAt w p k)) - 8))
    (hv16:v.getReg .x16 = W dst) (hv11:v.getReg .x11 = W (dst + 8 * S))
    (hvhr:HalfRow v w p (k + 1) dst S) (hvmem:MemEqOutside [(dst, dst + 8 * S)] s v) :
    ∃ t, Steps im s (st_c + 4) (st_c + 4) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowVfClob s t ∧ t.getReg .x5 = z ∧
      (widthAt w p k + L < S →
        t.getReg .x6 = W (src + 8 * (dpDegree w p k - (S - widthAt w p k)) - 8)) ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k - 1) ∧ t.getReg .x13 = W (S - 1) ∧
      t.getReg .x14 = W (dpDegree w p (k + 1) - 2) ∧ t.getReg .x15 = W (S - 1) ∧
      HalfRow t w p (k + 1) dst S ∧ MemEqOutside [(dst, dst + 8 * S)] s t:=by
  have hWw1:1 ≤ widthAt w p k:=by unfold widthAt; split <;> omega
  have hcRet:CodeAt im (pc + W 164) dpVfRetCode:=CodeAt.sub hc 41 3 (by decide)
  let pR:=dpVfRetBlk.res.pc.eval v + ((pc + W 164) - 0x1000#64)
  let w1:=dpVfRetBlk.res.st.toState v pR
  have hrRet:Steps im v 3 3 w1:=symRun_reloc dpVfRetBlk rfl hcRet v hvpc trivial
  have hw1_pc:w1.pc = pc + W 176:=rel_pc pc 41 3
  have hw1_mem : ∀ q, w1.getMem q = v.getMem q:=SymState.memEq_of_nil rfl v pR
  have hw1_pres:RegsPreserved [.x10, .x13, .x14] v w1:=SymState.regsPreserved rfl v pR
  have hfJ:fetch im w1 = some (.base (.JALR .x0 .x1 0#12)):=by
    rw [CodeAt.fetch_at hc 44 0x00008067#32 rfl w1 hw1_pc]; rfl
  have hrJ:=step_jalr0 hfJ
  have hv12:v.getReg .x12 = W (widthAt w p k - 1):=(hvpres .x12 (by decide)).trans h12
  have hv14:v.getReg .x14 = W (dpDegree w p k - 2):=(hvpres .x14 (by decide)).trans h14
  have hv15:v.getReg .x15 = W (S - 1):=(hvpres .x15 (by decide)).trans h15
  have hw1_1:w1.getReg .x1 = s.getReg .x1:=(hw1_pres .x1 (by decide)).trans (hvpres .x1 (by decide))
  have hw1_10:w1.getReg .x10 = W dst:=by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, hv16]
  have hw1_13:w1.getReg .x13 = W (S - 1):=by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, hv15]
  have hw1_14:w1.getReg .x14 = W (dpDegree w p (k + 1) - 2):=by
    simp only [w1, SymState.toState_getReg, dpVfRetBlk.res, RegFile.get, E.eval, BinOp.eval, hv14, hv12,
      WDp.degree_succ hw p k]
    rw [W_add]; exact congrArg W (by omega)
  refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hsv.trans hrRet).trans hrJ) (by omega) (by omega),
    by change w1.getReg .x1 &&& ~~~1#64 = _; rw [hw1_1],
    (hvpres.mono (by decide)).trans (hw1_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
    (hw1_pres .x5 (by decide)).trans hv5,
    fun h => (hw1_pres .x6 (by decide)).trans (hv6 h),
    hw1_10, (hw1_pres .x11 (by decide)).trans hv11, (hw1_pres .x12 (by decide)).trans hv12,
    hw1_13, hw1_14, (hw1_pres .x15 (by decide)).trans hv15,
    fun i hi => (hw1_mem _).trans (hvhr i hi), fun q hq => (hw1_mem q).trans (hvmem q hq)⟩
theorem dpRowVf_run {im:Image} {pc:Word} (hc:CodeAt im pc dpRowVf)
    {w p k src dst L S:Nat} {s:MachineState}
    (hw:1 < w) (hl:dpDegree w p k < 2 * L)
    (hWL:widthAt w p k ≤ L) (hLS:L ≤ S) (hWS:widthAt w p k < S) (hSD:S ≤ dpDegree w p k)
    (hLD:L < dpDegree w p k)
    (hpc:s.pc = pc)
    (h10:s.getReg .x10 = W src) (h11:s.getReg .x11 = W dst)
    (h12:s.getReg .x12 = W (widthAt w p k - 1)) (h13:s.getReg .x13 = W (L - 1))
    (h14:s.getReg .x14 = W (dpDegree w p k - 2)) (h15:s.getReg .x15 = W (S - 1))
    (hhr:HalfRow s w p k src L)
    (hs8:src % 8 = 0) (hd8:dst % 8 = 0)
    (hsz:src + 8 * L ≤ MEMORY_BYTES) (hdz:dst + 8 * S ≤ MEMORY_BYTES)
    (hsep:src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∃ t, Steps im s (dpRowVfCost (widthAt w p k) L S) (dpRowVfCost (widthAt w p k) L S) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved dpRowVfClob s t ∧ t.getReg .x5 = W (src + 8 * (dpDegree w p k - L - 1)) ∧
      (widthAt w p k + L < S →
        t.getReg .x6 = W (src + 8 * (dpDegree w p k - (S - widthAt w p k)) - 8)) ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k - 1) ∧ t.getReg .x13 = W (S - 1) ∧
      t.getReg .x14 = W (dpDegree w p (k + 1) - 2) ∧ t.getReg .x15 = W (S - 1) ∧
      HalfRow t w p (k + 1) dst S ∧
      MemEqOutside [(dst, dst + 8 * S)] s t:=by
  have hm:=mem24
  set Ww:=widthAt w p k
  set D:=dpDegree w p k
  have hWw1:1 ≤ Ww:=by unfold Ww widthAt; split <;> omega
  have hcI:CodeAt im pc dpVfInitCode:=by simpa [dpVfInitCode] using CodeAt.sub hc 0 8 (by decide)
  let pI:=dpVfInitBlk.res.pc.eval s + (pc - 0x1000#64)
  let u1:=dpVfInitBlk.res.st.toState s pI
  have hrI:Steps im s 8 8 u1:=symRun_reloc dpVfInitBlk rfl hcI s hpc trivial
  have hu1_pc:u1.pc = pc + W 32:=bv_reloc_pc0 pc 32
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q:=SymState.memEq_of_nil rfl s pI
  have hu1_p0:RegsPreserved [.x5, .x6, .x7, .x16, .x17, .x28] s u1:=SymState.regsPreserved rfl s pI
  have hu1_pres:RegsPreserved dpVfBodyClob s u1:=hu1_p0.mono (by decide)
  have hu1_16:u1.getReg .x16 = W dst:=by simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, h11]
  have hu1_17:u1.getReg .x17 = W (8 * (Ww - 1)):=by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_shl3 (by omega)]
  have hu1_10:u1.getReg .x10 = W (src + 8 * 0):=by
    rw [(hu1_p0 .x10 (by decide)).trans h10]; exact congrArg W (by omega)
  have hu1_6:u1.getReg .x6 + 8#64 = W src:=by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval, h10]
    bv_omega
  have hu1_7:u1.getReg .x7 = 0#64:=rfl
  have hu1_28:u1.getReg .x28 = W (dst + 8 * (Ww - 1)):=by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval, h11, h12]
    rw [W_shl3 (by omega), W_add]
  have rev:u1.getReg .x5 = W (src + 8 * (D - L - 1)):=by
    simp only [u1, SymState.toState_getReg, dpVfInitBlk.res, RegFile.get, E.eval, BinOp.eval,
      h10, h13, h14]
    rw [W_sub (by omega), W_shl3 (by omega), W_add]; exact congrArg W (by omega)
  obtain ⟨u2, hrP1, hu2_pc, hu2_p1, hu2_10, hu2_11, hu2_7, hu2_w1, hu2_m1⟩ :=
    dpVf_p1_loop (CodeAt.sub hc 8 6 (by decide)) hw hWL Ww 0 u1 hWw1 (Nat.zero_add Ww) hu1_pc
      hu1_10 (by simpa using (hu1_p0 .x11 (by decide)).trans h11) (by rw [if_pos rfl]; exact hu1_7)
      hu1_28 (fun i hi => (hu1_mem _).trans (hhr i hi)) hs8 hd8 hsz (by omega) (by omega)
  have hu2_pres:RegsPreserved dpVfBodyClob s u2:=hu1_pres.trans (hu2_p1.mono (set_option maxRecDepth 8192 in (by decide))) (fun _ h => h) (fun _ h => h)
  have hu2_m:MemEqOutside [(dst, dst + 8 * Ww)] s u2:=fun q hq => (hu2_m1 q (by simpa using hq)).trans (hu1_mem q)
  have hu2_6:u2.getReg .x6 + 8#64 = W src:=(hu2_p1 .x6 (by decide)).trans hu1_6
  have hu2_16:u2.getReg .x16 = W dst:=(hu2_p1 .x16 (by decide)).trans hu1_16
  have hu2_17:u2.getReg .x17 = W (8 * (Ww - 1)):=(hu2_p1 .x17 (by decide)).trans hu1_17
  have hu2_5:u2.getReg .x5 = W (src + 8 * (D - L - 1)):=(hu2_p1 .x5 (by decide)).trans rev
  have hu2_hr:HalfRow u2 w p k src L:=hhr.keep hu2_m hsz (by omega)
  have hu2_13:u2.getReg .x13 = W (L - 1):=(hu2_pres .x13 (by decide)).trans h13
  have hu2_15:u2.getReg .x15 = W (S - 1):=(hu2_pres .x15 (by decide)).trans h15
  have hcSetup:CodeAt im (pc + W 56) dpVfSetupCode:=CodeAt.sub hc 14 7 (by decide)
  let pSetup:=dpVfSetupBlk.res.pc.eval u2 + ((pc + W 56) - 0x1000#64)
  let u4:=dpVfSetupBlk.res.st.toState u2 pSetup
  have hrSetup:Steps im u2 7 7 u4:=symRun_reloc dpVfSetupBlk rfl hcSetup u2 hu2_pc trivial
  have hu4_mem : ∀ q, u4.getMem q = u2.getMem q:=SymState.memEq_of_nil rfl u2 pSetup
  have hu4_pres:RegsPreserved [.x28, .x13, .x31, .x4] u2 u4:=SymState.regsPreserved rfl u2 pSetup
  have hu4_28:u4.getReg .x28 = W (dst + 8 * (L - 1)):=by
    rw [SymState.toState_getReg]
    simp only [dpVfSetupBlk.res, RegFile.get, E.eval, BinOp.eval, hu2_16, hu2_13]
    rw [W_shl3 (by omega), W_add]
  have hu4_13:u4.getReg .x13 = W (dst + 8 * (S - 1)):=by
    rw [SymState.toState_getReg]
    simp only [dpVfSetupBlk.res, RegFile.get, E.eval, BinOp.eval, hu2_16, hu2_15]
    rw [W_shl3 (by omega), W_add]
  have hu4_31:u4.getReg .x31 = 8#64:=rfl
  have hu4_4:u4.getReg .x4 = 8#64:=rfl
  have hu4_10:u4.getReg .x10 = W (src + 8 * Ww):=(hu4_pres .x10 (by decide)).trans hu2_10
  have hu4_6:u4.getReg .x6 + 8#64 = W src:=(hu4_pres .x6 (by decide)).trans hu2_6
  have hu4_11:u4.getReg .x11 = W (dst + 8 * Ww):=(hu4_pres .x11 (by decide)).trans hu2_11
  have hu4_7:u4.getReg .x7 = W (WDp.count w p (k + 1) (Ww - 1)):=(hu4_pres .x7 (by decide)).trans hu2_7
  set n2:=L - Ww
  have hu4_pc:u4.pc = if n2 = 0 then pc + W 120 else pc + W 84:=by
    dsimp only [u4, SymState.toState_pc, pSetup]
    simp only [dpVfSetupBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu2_11, hu2_16, hu2_13]
    rw [W_shl3 (by omega), W_add, W_ult_iff (by omega) (by omega)]
    by_cases h0:n2 = 0
    · rw [decide_eq_true (by omega), if_pos rfl, if_pos h0]
      simpa only [show 4 * (14 + 16) = 120 from rfl] using rel_pc pc 14 16
    · rw [decide_eq_false (by omega), if_neg (by decide), if_neg h0]
      simpa only [show 4 * (14 + 7) = 84 from rfl] using rel_pc pc 14 7
  have hhr_u4:HalfRow u4 w p k src L:=fun i hi => (hu4_mem _).trans (hu2_hr i hi)
  obtain ⟨u7, hrP2, hu7_pc, hu7_pres, hu7_6, hu7_11, hu7_7, hu7_w2, hu7_m2⟩ :
      ∃ u7, Steps im u4 (dpVfP2Cost n2) (dpVfP2Cost n2) u7 ∧ u7.pc = pc + W 120 ∧
        RegsPreserved [.x10, .x6, .x7, .x11, .x29, .x30] u4 u7 ∧
        u7.getReg .x6 + 8#64 = W (src + 8 * (L - Ww)) ∧
        u7.getReg .x11 = W (dst + 8 * L) ∧
        u7.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) ∧
        (∀ i < n2, u7.getMem (W (dst + 8 * (Ww + i))) = W (WDp.count w p (k + 1) (Ww + i))) ∧
        MemEqOutside [(dst + 8 * Ww, dst + 8 * L)] u4 u7:=by
    by_cases h0:n2 = 0
    · rw [if_pos h0] at hu4_pc
      have hWL_eq:L = Ww:=by omega
      refine ⟨u4, by rw [show dpVfP2Cost n2 = 0 by rw [h0]; rfl]; exact Steps.refl u4, hu4_pc,
        fun _ _ => rfl, by rw [hu4_6]; exact congrArg W (by omega),
        by rw [hu4_11, hWL_eq], by rw [hu4_7, hWL_eq], fun i hi => by omega, fun _ _ => rfl⟩
    · rw [if_neg h0] at hu4_pc
      exact dpVf_p2_loop hc hw n2 Ww u4 (by omega) le_rfl (by omega) hu4_pc
        hu4_10 (by rw [hu4_6]; exact congrArg W (by omega))
        hu4_11 hu4_7 hu4_28 hu4_31 hu4_4 hhr_u4 hs8 hd8 hsz (by omega) (by rcases hsep with h | h <;> omega)
  have hu7_pres_s:RegsPreserved dpVfBodyClob s u7 :=
    hu2_pres.trans ((hu4_pres.mono (by decide)).trans (hu7_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hu7_mem_s:MemEqOutside [(dst, dst + 8 * L)] s u7 :=
    mem_trans_single hu2_m (fun q hq => (hu7_m2 q hq).trans (hu4_mem q)) (by omega) (by omega)
  have hu7_hr_out:HalfRow u7 w p (k + 1) dst L:=by
    intro i hi
    by_cases hiw:i < Ww
    · exact (read_away hu7_m2 (by omega) (.inl (by omega))).trans ((hu4_mem _).trans (by simpa using hu2_w1 i hiw))
    · simpa only [show Ww + (i - Ww) = i by omega] using hu7_w2 (i - Ww) (by omega)
  have hu7_16:u7.getReg .x16 = W dst :=
    (hu7_pres .x16 (by decide)).trans ((hu4_pres .x16 (by decide)).trans hu2_16)
  have hu7_17:u7.getReg .x17 = W (8 * (Ww - 1)) :=
    (hu7_pres .x17 (by decide)).trans ((hu4_pres .x17 (by decide)).trans hu2_17)
  have hu7_31:u7.getReg .x31 = 8#64:=(hu7_pres .x31 (by decide)).trans hu4_31
  have hu7_4:u7.getReg .x4 = 8#64:=(hu7_pres .x4 (by decide)).trans hu4_4
  have hu7_13:u7.getReg .x13 = W (dst + 8 * (S - 1)):=(hu7_pres .x13 (by decide)).trans hu4_13
  have hu7_5:u7.getReg .x5 = W (src + 8 * (D - L - 1)) :=
    (hu7_pres .x5 (by decide)).trans ((hu4_pres .x5 (by decide)).trans hu2_5)
  have hst7:Steps im s (8 + 6 * Ww + 7 + dpVfP2Cost n2)
      (8 + 6 * Ww + 7 + dpVfP2Cost n2) u7 :=
    Steps.of_eq (((hrI.trans hrP1).trans hrSetup).trans hrP2) (by omega) (by omega)
  have hcEC:CodeAt im (pc + W 120) dpVfEndChkCode:=CodeAt.sub hc 30 1 (by decide)
  let pEC:=dpVfEndChkBlk.res.pc.eval u7 + ((pc + W 120) - 0x1000#64)
  let u8:=dpVfEndChkBlk.res.st.toState u7 pEC
  have hrEC:Steps im u7 1 1 u8:=symRun_reloc dpVfEndChkBlk rfl hcEC u7 hu7_pc trivial
  have hu8_mem : ∀ q, u8.getMem q = u7.getMem q:=SymState.memEq_of_nil rfl u7 pEC
  have hu8_reg : ∀ r, u8.getReg r = u7.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl u7 pEC r (by simp)
  have hu8_pres_s:RegsPreserved dpVfBodyClob s u8:=fun r hr => (hu8_reg r).trans (hu7_pres_s r hr)
  have hu8_pc:u8.pc = if S ≤ L then pc + W 164 else pc + W 124:=by
    dsimp only [u8, SymState.toState_pc, pEC]
    simp only [dpVfEndChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu7_13, hu7_11]
    rw [W_ult_iff (by omega) (by omega)]
    by_cases hSL:S ≤ L
    · rw [decide_eq_true (by omega), if_pos rfl, if_pos hSL]
      simpa only [show 4 * (30 + 11) = 164 from rfl] using rel_pc pc 30 11
    · rw [decide_eq_false (by omega), if_neg (by decide), if_neg hSL]
      simpa only [show 4 * (30 + 1) = 124 from rfl] using rel_pc pc 30 1
  by_cases hSL:S ≤ L
  · rw [if_pos hSL] at hu8_pc
    have hEqSL:L = S:=by omega
    have hcost:dpRowVfCost Ww L S = (8 + 6 * Ww + 7 + dpVfP2Cost n2 + 1) + 4:=by
      dsimp only [dpRowVfCost, n2]; simp only [hSL, if_true]; omega
    rw [hcost]
    exact dpRowVf_finish hc hw (by omega) (by omega) h12 h14 h15 (hst7.trans hrEC) hu8_pc hu8_pres_s
      ((hu8_reg .x5).trans hu7_5) (fun h => absurd h (by omega))
      ((hu8_reg .x16).trans hu7_16)
      (by rw [hu8_reg .x11, hu7_11, hEqSL])
      (by rw [hEqSL] at hu7_hr_out; exact fun i hi => (hu8_mem _).trans (hu7_hr_out i hi))
      (by rw [hEqSL] at hu7_mem_s; exact fun q hq => (hu8_mem q).trans (hu7_mem_s q hq))
  · rw [if_neg hSL] at hu8_pc
    have hcFC:CodeAt im (pc + W 124) dpVfFlipChkCode:=CodeAt.sub hc 31 1 (by decide)
    let pFC:=dpVfFlipChkBlk.res.pc.eval u8 + ((pc + W 124) - 0x1000#64)
    let u9a:=dpVfFlipChkBlk.res.st.toState u8 pFC
    have hrFC:Steps im u8 1 1 u9a:=symRun_reloc dpVfFlipChkBlk rfl hcFC u8 hu8_pc trivial
    have hu9a_mem : ∀ q, u9a.getMem q = u8.getMem q:=SymState.memEq_of_nil rfl u8 pFC
    have hu9a_reg : ∀ r, u9a.getReg r = u8.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl u8 pFC r (by simp)
    have hu9a_pc:u9a.pc = pc + W 128:=by
      dsimp only [u9a, SymState.toState_pc, pFC]
      simp only [dpVfFlipChkBlk.res, E.eval, BinOp.eval, CmpOp.eval,
        (hu8_reg .x31).trans hu7_31]
      rw [show BitVec.slt (8#64:Word) 0#64 = false by decide, if_neg (by decide)]
      simpa only [show 4 * (31 + 1) = 128 from rfl] using rel_pc pc 31 1
    have hcP3S:CodeAt im (pc + W 128) dpVfP3SetupCode:=CodeAt.sub hc 32 4 (by decide)
    let pP3S:=dpVfP3SetupBlk.res.pc.eval u9a + ((pc + W 128) - 0x1000#64)
    let u9:=dpVfP3SetupBlk.res.st.toState u9a pP3S
    have hrP3S:Steps im u9a 4 4 u9:=symRun_reloc dpVfP3SetupBlk rfl hcP3S u9a hu9a_pc trivial
    have hu9_mem : ∀ q, u9.getMem q = u7.getMem q:=fun q =>
      (SymState.memEq_of_nil rfl u9a pP3S q).trans ((hu9a_mem q).trans (hu8_mem q))
    have hu9_pres:RegsPreserved [.x10, .x31, .x28] u9a u9:=SymState.regsPreserved rfl u9a pP3S
    have hu9_pres_s:RegsPreserved dpVfBodyClob s u9 :=
      hu8_pres_s.trans ((RegsPreserved.mono (xs:=[]) (ys:=dpVfBodyClob)
        (fun r hr => hu9a_reg r) (by decide)).trans (hu9_pres.mono (by decide))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hu9_10:u9.getReg .x10 = W (src + 8 * (D - L)):=by
      simp only [u9, SymState.toState_getReg, dpVfP3SetupBlk.res, RegFile.get, E.eval, BinOp.eval,
        (hu9a_reg .x5).trans ((hu8_reg .x5).trans hu7_5)]
      rw [W_add]; exact congrArg W (by omega)
    have hu9_31:u9.getReg .x31 = 18446744073709551608#64:=rfl
    have hu9_28:u9.getReg .x28 = W (dst + 8 * (Ww + L - 1)):=by
      simp only [u9, SymState.toState_getReg, dpVfP3SetupBlk.res, RegFile.get, E.eval, BinOp.eval,
        (hu9a_reg .x11).trans ((hu8_reg .x11).trans hu7_11),
        (hu9a_reg .x17).trans ((hu8_reg .x17).trans hu7_17)]
      rw [W_add]; exact congrArg W (by omega)
    have hu9_pc:u9.pc = if Ww + L < S then pc + W 84 else pc + W 144:=by
      dsimp only [u9, SymState.toState_pc, pP3S]
      simp only [dpVfP3SetupBlk.res, E.eval, BinOp.eval, CmpOp.eval,
        (hu9a_reg .x11).trans ((hu8_reg .x11).trans hu7_11),
        (hu9a_reg .x17).trans ((hu8_reg .x17).trans hu7_17),
        (hu9a_reg .x13).trans ((hu8_reg .x13).trans hu7_13), W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hWLS:Ww + L < S
      · rw [decide_eq_true (by omega), if_pos rfl, if_pos hWLS]
        simpa only [show 4 * (32 - 11) = 84 from rfl] using rel_pc_back pc 32 11 (by decide) (by decide)
      · rw [decide_eq_false (by omega), if_neg (by decide), if_neg hWLS]
        simpa only [show 4 * (32 + 4) = 144 from rfl] using rel_pc pc 32 4
    set m3:=min S (Ww + L)
    set extra:=if Ww + L < S then 0 else 2
    obtain ⟨u9', hr9', hu9'_pc, hu9'_pres_s, hu9'_mem_s, hu9'_mem, hu9'_10, hu9'_31, hu9'_4,
        hu9'_6, hu9'_11, hu9'_7, hu9'_28, hu9'_16, hu9'_17, hu9'_13, hu9'_5⟩ :
        ∃ u9', Steps im u9 extra extra u9' ∧ u9'.pc = pc + W 84 ∧
          RegsPreserved dpVfBodyClob s u9' ∧
          MemEqOutside [(dst, dst + 8 * L)] s u9' ∧
          (∀ q, u9'.getMem q = u7.getMem q) ∧
          u9'.getReg .x10 = W (src + 8 * (D - L)) ∧
          u9'.getReg .x31 = 18446744073709551608#64 ∧ u9'.getReg .x4 = 8#64 ∧
          u9'.getReg .x6 + 8#64 = W (src + 8 * (L - Ww)) ∧
          u9'.getReg .x11 = W (dst + 8 * L) ∧
          u9'.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) ∧
          u9'.getReg .x28 = W (dst + 8 * (m3 - 1)) ∧
          u9'.getReg .x16 = W dst ∧ u9'.getReg .x17 = W (8 * (Ww - 1)) ∧
          u9'.getReg .x13 = W (dst + 8 * (S - 1)) ∧
          u9'.getReg .x5 = W (src + 8 * (D - L - 1)):=by
      have hu9_4:u9.getReg .x4 = 8#64 :=
        (hu9_pres .x4 (by decide)).trans ((hu9a_reg .x4).trans ((hu8_reg .x4).trans hu7_4))
      have hu9_6:u9.getReg .x6 + 8#64 = W (src + 8 * (L - Ww)) :=
        (hu9_pres .x6 (by decide)).trans ((hu9a_reg .x6).trans ((hu8_reg .x6).trans hu7_6))
      have hu9_11:u9.getReg .x11 = W (dst + 8 * L) :=
        (hu9_pres .x11 (by decide)).trans ((hu9a_reg .x11).trans ((hu8_reg .x11).trans hu7_11))
      have hu9_7:u9.getReg .x7 = W (WDp.count w p (k + 1) (L - 1)) :=
        (hu9_pres .x7 (by decide)).trans ((hu9a_reg .x7).trans ((hu8_reg .x7).trans hu7_7))
      have hu9_16:u9.getReg .x16 = W dst :=
        (hu9_pres .x16 (by decide)).trans ((hu9a_reg .x16).trans ((hu8_reg .x16).trans hu7_16))
      have hu9_17:u9.getReg .x17 = W (8 * (Ww - 1)) :=
        (hu9_pres .x17 (by decide)).trans ((hu9a_reg .x17).trans ((hu8_reg .x17).trans hu7_17))
      have hu9_13:u9.getReg .x13 = W (dst + 8 * (S - 1)) :=
        (hu9_pres .x13 (by decide)).trans ((hu9a_reg .x13).trans ((hu8_reg .x13).trans hu7_13))
      have hu9_5:u9.getReg .x5 = W (src + 8 * (D - L - 1)) :=
        (hu9_pres .x5 (by decide)).trans ((hu9a_reg .x5).trans ((hu8_reg .x5).trans hu7_5))
      have hu9_mem_s:MemEqOutside [(dst, dst + 8 * L)] s u9 :=
        fun q hq => (hu9_mem q).trans (hu7_mem_s q hq)
      by_cases hWLS:Ww + L < S
      · rw [if_pos hWLS] at hu9_pc
        refine ⟨u9, by rw [show extra = 0 by change (if Ww + L < S then 0 else 2) = 0; rw [if_pos hWLS]]; exact Steps.refl u9, hu9_pc,
          hu9_pres_s, hu9_mem_s, hu9_mem, hu9_10, hu9_31, hu9_4, hu9_6, hu9_11, hu9_7,
          by rw [hu9_28]; exact congrArg W (by unfold m3; omega),
          hu9_16, hu9_17, hu9_13, hu9_5⟩
      · rw [if_neg hWLS] at hu9_pc
        have hcFE:CodeAt im (pc + W 144) dpVfFinalEndCode:=CodeAt.sub hc 36 2 (by decide)
        let pFE:=dpVfFinalEndBlk.res.pc.eval u9 + ((pc + W 144) - 0x1000#64)
        let u9b:=dpVfFinalEndBlk.res.st.toState u9 pFE
        have hrFE:Steps im u9 2 2 u9b:=symRun_reloc dpVfFinalEndBlk rfl hcFE u9 hu9_pc trivial
        have hu9b_mem : ∀ q, u9b.getMem q = u9.getMem q:=SymState.memEq_of_nil rfl u9 pFE
        have hu9b_pres:RegsPreserved [.x28] u9 u9b:=SymState.regsPreserved rfl u9 pFE
        have hu9b_pc:u9b.pc = pc + W 84:=by
          dsimp only [u9b, SymState.toState_pc, pFE]
          simp only [dpVfFinalEndBlk.res, E.eval, BinOp.eval]
          simpa only [show 4 * (36 - 15) = 84 from rfl] using rel_pc_back pc 36 15 (by decide) (by decide)
        have hu9b_28:u9b.getReg .x28 = W (dst + 8 * (m3 - 1)):=by
          simp only [u9b, SymState.toState_getReg, dpVfFinalEndBlk.res, RegFile.get, E.eval, hu9_13]
          exact congrArg W (by unfold m3; omega)
        refine ⟨u9b, by rw [show extra = 2 by change (if Ww + L < S then 0 else 2) = 2; rw [if_neg hWLS]]; exact hrFE, hu9b_pc,
          hu9_pres_s.trans (hu9b_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun q hq => (hu9b_mem q).trans (hu9_mem_s q hq),
          fun q => (hu9b_mem q).trans (hu9_mem q),
          (hu9b_pres .x10 (by decide)).trans hu9_10, (hu9b_pres .x31 (by decide)).trans hu9_31,
          (hu9b_pres .x4 (by decide)).trans hu9_4, (hu9b_pres .x6 (by decide)).trans hu9_6,
          (hu9b_pres .x11 (by decide)).trans hu9_11, (hu9b_pres .x7 (by decide)).trans hu9_7,
          hu9b_28, (hu9b_pres .x16 (by decide)).trans hu9_16,
          (hu9b_pres .x17 (by decide)).trans hu9_17, (hu9b_pres .x13 (by decide)).trans hu9_13,
          (hu9b_pres .x5 (by decide)).trans hu9_5⟩
    obtain ⟨u10, hrP3, hu10_pc, hu10_p3, hu10_10, hu10_6, hu10_11, hu10_7, hu10_w3, hu10_m3⟩ :=
      dpVf_p3_loop hc hw hl hWL hSD (m3 - L) L u9' (by unfold m3; omega) le_rfl
        (by unfold m3; omega) hu9'_pc hu9'_10 hu9'_6 hu9'_11 hu9'_7 hu9'_31 hu9'_4 hu9'_28
        (hhr.keep hu9'_mem_s hsz (by omega)) hs8 hd8 hsz hdz hsep
    have hu10_pres_s:RegsPreserved dpVfBodyClob s u10 :=
      hu9'_pres_s.trans (hu10_p3.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu10_mem_s:MemEqOutside [(dst, dst + 8 * m3)] s u10 :=
      mem_trans_single hu9'_mem_s hu10_m3 (by omega) (by unfold m3; omega)
    have hu10_hr_out:HalfRow u10 w p (k + 1) dst m3:=by
      intro i hi
      by_cases hiL:i < L
      · exact (read_away hu10_m3 (by omega) (.inl (by omega))).trans
          ((hu9'_mem _).trans (hu7_hr_out i hiL))
      · simpa only [show L + (i - L) = i by omega] using hu10_w3 (i - L) (by omega)
    have hu10_16:u10.getReg .x16 = W dst:=(hu10_p3 .x16 (by decide)).trans hu9'_16
    have hu10_17:u10.getReg .x17 = W (8 * (Ww - 1)):=(hu10_p3 .x17 (by decide)).trans hu9'_17
    have hu10_31:u10.getReg .x31 = 18446744073709551608#64:=(hu10_p3 .x31 (by decide)).trans hu9'_31
    have hu10_13:u10.getReg .x13 = W (dst + 8 * (S - 1)):=(hu10_p3 .x13 (by decide)).trans hu9'_13
    have hu10_5:u10.getReg .x5 = W (src + 8 * (D - L - 1)):=(hu10_p3 .x5 (by decide)).trans hu9'_5
    have hst10:Steps im s ((8 + 6 * Ww + 7 + dpVfP2Cost n2 + 1 + 1 + 4 + extra) + 9 * (m3 - L))
        ((8 + 6 * Ww + 7 + dpVfP2Cost n2 + 1 + 1 + 4 + extra) + 9 * (m3 - L)) u10 :=
      Steps.of_eq ((((((hst7.trans hrEC).trans hrFC).trans hrP3S).trans hr9').trans hrP3))
        (by omega) (by omega)
    have hcEC2:CodeAt im (pc + W 120) dpVfEndChkCode:=CodeAt.sub hc 30 1 (by decide)
    let pEC2:=dpVfEndChkBlk.res.pc.eval u10 + ((pc + W 120) - 0x1000#64)
    let u10e:=dpVfEndChkBlk.res.st.toState u10 pEC2
    have hrEC2:Steps im u10 1 1 u10e:=symRun_reloc dpVfEndChkBlk rfl hcEC2 u10 hu10_pc trivial
    have hu10e_mem : ∀ q, u10e.getMem q = u10.getMem q:=SymState.memEq_of_nil rfl u10 pEC2
    have hu10e_reg : ∀ r, u10e.getReg r = u10.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl u10 pEC2 r (by simp)
    have hu10e_pres_s:RegsPreserved dpVfBodyClob s u10e:=fun r hr => (hu10e_reg r).trans (hu10_pres_s r hr)
    have hu10e_pc:u10e.pc = if m3 = S then pc + W 164 else pc + W 124:=by
      dsimp only [u10e, SymState.toState_pc, pEC2]
      simp only [dpVfEndChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu10_13, hu10_11]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hm3S:m3 = S
      · rw [decide_eq_true (by omega), if_pos rfl, if_pos hm3S]
        simpa only [show 4 * (30 + 11) = 164 from rfl] using rel_pc pc 30 11
      · rw [decide_eq_false (by unfold m3 at hm3S ⊢; omega), if_neg (by decide), if_neg hm3S]
        simpa only [show 4 * (30 + 1) = 124 from rfl] using rel_pc pc 30 1
    by_cases hm3S:m3 = S
    · rw [if_pos hm3S] at hu10e_pc
      have hnotWLS:¬(Ww + L < S):=by unfold m3 at hm3S; omega
      have hextra:extra = 2:=by change (if Ww + L < S then 0 else 2) = 2; rw [if_neg hnotWLS]
      have hcost:dpRowVfCost Ww L S =
          ((8 + 6 * Ww + 7 + dpVfP2Cost n2 + 1 + 1 + 4 + extra) + 9 * (m3 - L) + 1) + 4:=by
        dsimp only [dpRowVfCost, n2]
        simp only [hSL, if_false, hnotWLS, if_false, hextra, hm3S]; omega
      rw [hcost]
      exact dpRowVf_finish hc hw (by omega) (by omega) h12 h14 h15 (hst10.trans hrEC2) hu10e_pc hu10e_pres_s
        ((hu10e_reg .x5).trans hu10_5) (fun h => absurd h hnotWLS)
        ((hu10e_reg .x16).trans hu10_16)
        (by rw [hu10e_reg .x11, hu10_11, hm3S])
        (by rw [hm3S] at hu10_hr_out; exact fun i hi => (hu10e_mem _).trans (hu10_hr_out i hi))
        (by rw [hm3S] at hu10_mem_s; exact fun q hq => (hu10e_mem q).trans (hu10_mem_s q hq))
    · rw [if_neg hm3S] at hu10e_pc
      have hWLS:Ww + L < S:=by unfold m3 at hm3S; omega
      have hm3W:m3 = Ww + L:=by unfold m3; omega
      have hextra:extra = 0:=by change (if Ww + L < S then 0 else 2) = 0; rw [if_pos hWLS]
      have hcFC2:CodeAt im (pc + W 124) dpVfFlipChkCode:=CodeAt.sub hc 31 1 (by decide)
      let pFC2:=dpVfFlipChkBlk.res.pc.eval u10e + ((pc + W 124) - 0x1000#64)
      let u11:=dpVfFlipChkBlk.res.st.toState u10e pFC2
      have hrFC2:Steps im u10e 1 1 u11:=symRun_reloc dpVfFlipChkBlk rfl hcFC2 u10e hu10e_pc trivial
      have hu11_mem : ∀ q, u11.getMem q = u10e.getMem q:=SymState.memEq_of_nil rfl u10e pFC2
      have hu11_reg : ∀ r, u11.getReg r = u10e.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl u10e pFC2 r (by simp)
      have hu11_pc:u11.pc = pc + W 152:=by
        dsimp only [u11, SymState.toState_pc, pFC2]
        simp only [dpVfFlipChkBlk.res, E.eval, BinOp.eval, CmpOp.eval,
          (hu10e_reg .x31).trans hu10_31]
        rw [show BitVec.slt (18446744073709551608#64:Word) 0#64 = true by decide, if_pos rfl]
        simpa only [show 4 * (31 + 7) = 152 from rfl] using rel_pc pc 31 7
      have hcP4S:CodeAt im (pc + W 152) dpVfP4SetupCode:=CodeAt.sub hc 38 3 (by decide)
      let pP4S:=dpVfP4SetupBlk.res.pc.eval u11 + ((pc + W 152) - 0x1000#64)
      let u12:=dpVfP4SetupBlk.res.st.toState u11 pP4S
      have hrP4S:Steps im u11 3 3 u12:=symRun_reloc dpVfP4SetupBlk rfl hcP4S u11 hu11_pc trivial
      have hu12_mem : ∀ q, u12.getMem q = u10.getMem q:=fun q =>
        (SymState.memEq_of_nil rfl u11 pP4S q).trans ((hu11_mem q).trans (hu10e_mem q))
      have hu12_pres:RegsPreserved [.x6, .x4] u11 u12:=SymState.regsPreserved rfl u11 pP4S
      have hu12_pc:u12.pc = pc + W 144:=by
        dsimp only [u12, SymState.toState_pc, pP4S]
        simp only [dpVfP4SetupBlk.res, E.eval, BinOp.eval]
        simpa only [show 4 * (38 - 2) = 144 from rfl] using rel_pc_back pc 38 2 (by decide) (by decide)
      have hu12_6:u12.getReg .x6 + 8#64 = W (src + 8 * (D - (m3 - Ww))):=by
        have h6eq:u12.getReg .x6 = W (src + 8 * (D - m3) + 8 * (Ww - 1)):=by
          simp only [u12, SymState.toState_getReg, dpVfP4SetupBlk.res, RegFile.get, E.eval, BinOp.eval,
            (hu11_reg .x10).trans ((hu10e_reg .x10).trans hu10_10),
            (hu11_reg .x17).trans ((hu10e_reg .x17).trans hu10_17)]
          rw [W_add]
        rw [h6eq, W_add]; exact congrArg W (by omega)
      have hu12_4:u12.getReg .x4 = 18446744073709551608#64:=rfl
      have hcFE2:CodeAt im (pc + W 144) dpVfFinalEndCode:=CodeAt.sub hc 36 2 (by decide)
      let pFE2:=dpVfFinalEndBlk.res.pc.eval u12 + ((pc + W 144) - 0x1000#64)
      let u12b:=dpVfFinalEndBlk.res.st.toState u12 pFE2
      have hrFE2:Steps im u12 2 2 u12b:=symRun_reloc dpVfFinalEndBlk rfl hcFE2 u12 hu12_pc trivial
      have hu12b_mem : ∀ q, u12b.getMem q = u10.getMem q:=fun q =>
        (SymState.memEq_of_nil rfl u12 pFE2 q).trans (hu12_mem q)
      have hu12b_pres:RegsPreserved [.x28] u12 u12b:=SymState.regsPreserved rfl u12 pFE2
      have hu12b_pc:u12b.pc = pc + W 84:=by
        dsimp only [u12b, SymState.toState_pc, pFE2]
        simp only [dpVfFinalEndBlk.res, E.eval, BinOp.eval]
        simpa only [show 4 * (36 - 15) = 84 from rfl] using rel_pc_back pc 36 15 (by decide) (by decide)
      have hu12b_28:u12b.getReg .x28 = W (dst + 8 * (S - 1)):=by
        simp only [u12b, SymState.toState_getReg, dpVfFinalEndBlk.res, RegFile.get, E.eval,
          (hu12_pres .x13 (by decide)).trans ((hu11_reg .x13).trans ((hu10e_reg .x13).trans hu10_13))]
      have hu12b_pres_s:RegsPreserved dpVfBodyClob s u12b :=
        hu10e_pres_s.trans ((RegsPreserved.mono (xs:=[]) (ys:=dpVfBodyClob)
          (fun r hr => hu11_reg r) (by decide)).trans
          ((hu12_pres.mono (by decide)).trans (hu12b_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      have hu12b_mem_s:MemEqOutside [(dst, dst + 8 * m3)] s u12b :=
        fun q hq => (hu12b_mem q).trans (hu10_mem_s q hq)
      obtain ⟨u14, hrP4, hu14_pc, hu14_p4, hu14_10, hu14_6, hu14_11, hu14_7, hu14_w4, hu14_m4⟩ :=
        dpVf_p4_loop hc hw hl hSD (S - m3) m3 u12b (by omega) (by omega) (by omega) hu12b_pc
          ((hu12b_pres .x10 (by decide)).trans ((hu12_pres .x10 (by decide)).trans
            ((hu11_reg .x10).trans ((hu10e_reg .x10).trans hu10_10))))
          ((hu12b_pres .x6 (by decide)).trans hu12_6)
          ((hu12b_pres .x11 (by decide)).trans ((hu12_pres .x11 (by decide)).trans
            ((hu11_reg .x11).trans ((hu10e_reg .x11).trans hu10_11))))
          ((hu12b_pres .x7 (by decide)).trans ((hu12_pres .x7 (by decide)).trans
            ((hu11_reg .x7).trans ((hu10e_reg .x7).trans hu10_7))))
          ((hu12b_pres .x31 (by decide)).trans ((hu12_pres .x31 (by decide)).trans
            ((hu11_reg .x31).trans ((hu10e_reg .x31).trans hu10_31))))
          ((hu12b_pres .x4 (by decide)).trans hu12_4)
          hu12b_28 (hhr.keep hu12b_mem_s hsz (by omega)) hs8 hd8 hsz hdz hsep
      have hcEC3:CodeAt im (pc + W 120) dpVfEndChkCode:=CodeAt.sub hc 30 1 (by decide)
      let pEC3:=dpVfEndChkBlk.res.pc.eval u14 + ((pc + W 120) - 0x1000#64)
      let u14e:=dpVfEndChkBlk.res.st.toState u14 pEC3
      have hrEC3:Steps im u14 1 1 u14e:=symRun_reloc dpVfEndChkBlk rfl hcEC3 u14 hu14_pc trivial
      have hu14e_mem : ∀ q, u14e.getMem q = u14.getMem q:=SymState.memEq_of_nil rfl u14 pEC3
      have hu14e_reg : ∀ r, u14e.getReg r = u14.getReg r:=fun r => SymState.regsPreserved (clob:=[]) rfl u14 pEC3 r (by simp)
      have hu14e_pc:u14e.pc = pc + W 164:=by
        dsimp only [u14e, SymState.toState_pc, pEC3]
        simp only [dpVfEndChkBlk.res, E.eval, BinOp.eval, CmpOp.eval,
          (hu14_p4 .x13 (by decide)).trans ((hu12b_pres .x13 (by decide)).trans
            ((hu12_pres .x13 (by decide)).trans ((hu11_reg .x13).trans ((hu10e_reg .x13).trans hu10_13)))),
          hu14_11]
        rw [W_ult_iff (by omega) (by omega), decide_eq_true (by omega), if_pos rfl]
        simpa only [show 4 * (30 + 11) = 164 from rfl] using rel_pc pc 30 11
      have hcost:dpRowVfCost Ww L S =
          (((8 + 6 * Ww + 7 + dpVfP2Cost n2 + 1 + 1 + 4 + extra) + 9 * (m3 - L) + 1 +
            1 + 3 + 2 + 9 * (S - m3) + 1)) + 4:=by
        dsimp only [dpRowVfCost, n2]
        simp only [hSL, if_false, hWLS, if_true, hextra, hm3W]; omega
      rw [hcost]
      refine dpRowVf_finish hc hw (by omega) (by omega) h12 h14 h15
        (Steps.of_eq ((((((hst10.trans hrEC2).trans hrFC2).trans hrP4S).trans hrFE2).trans hrP4).trans hrEC3)
          (by omega) (by omega)) hu14e_pc
        (hu12b_pres_s.trans ((hu14_p4.mono (by decide)).trans
          (RegsPreserved.mono (xs:=[]) (ys:=dpVfBodyClob) (fun r hr => hu14e_reg r) (by decide))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
        ((hu14e_reg .x5).trans ((hu14_p4 .x5 (by decide)).trans
          ((hu12b_pres .x5 (by decide)).trans ((hu12_pres .x5 (by decide)).trans
            ((hu11_reg .x5).trans ((hu10e_reg .x5).trans hu10_5))))))
        (fun _ => by
          have h6:u14e.getReg .x6 + 8#64 = W (src + 8 * (D - (S - Ww))):=
            (hu14e_reg .x6).trans hu14_6
          have h6':=congrArg (fun y:Word => y - 8#64) h6
          rw [BitVec.add_sub_cancel] at h6'
          rw [h6', show (8#64:Word) = W 8 from rfl, W_sub (by omega)])
        ((hu14e_reg .x16).trans ((hu14_p4 .x16 (by decide)).trans
          ((hu12b_pres .x16 (by decide)).trans ((hu12_pres .x16 (by decide)).trans
            ((hu11_reg .x16).trans ((hu10e_reg .x16).trans hu10_16))))))
        ((hu14e_reg .x11).trans hu14_11) ?_
        (fun q hq => (hu14e_mem q).trans
          ((mem_trans_single hu12b_mem_s hu14_m4 (by omega) (by omega)) q hq))
      intro i hi
      by_cases him:i < m3
      · exact (hu14e_mem _).trans ((read_away hu14_m4 (by omega) (.inl (by omega))).trans
          ((hu12b_mem _).trans (hu10_hr_out i him)))
      · exact (hu14e_mem _).trans
          (by simpa only [show m3 + (i - m3) = i by omega] using hu14_w4 (i - m3) (by omega))
private theorem chainSpan_ge2 (W n:Nat) (hn:2 ≤ n) :
    chainSpan W n = (n * (W - 1)) / 2 + 1:=by
  match n with
  | 0 | 1 => omega
  | k + 2 => rfl
private theorem chainStart_add_succ (W a b:Nat) :
    chainStart W ((a + 1) + b) = chainStart W (a + b) + chainSpan W (a + b):=by
  rw [show (a + 1) + b = (a + b) + 1 by omega]; rfl
def dpChainCost (W:Nat):Nat → Nat
  | 0 => 3 + 4 * ((W - 1) / 2 + 2) + 1 + 4 * W + 3 + 1
  | cnt + 1 =>
    let k:=cnt + 2
    dpChainCost W cnt + 2 + 1 + dpRowVfCost W (chainSpan W k) (chainSpan W (k + 1)) + 2
private abbrev chHeadCode  : List (BitVec 32):=dpChainCode2.take 3
private abbrev chFill1Code:List (BitVec 32):=(dpChainCode2.drop 3).take 4
private abbrev chMidCode   : List (BitVec 32):=(dpChainCode2.drop 7).take 1
private abbrev chRampCode  : List (BitVec 32):=(dpChainCode2.drop 8).take 4
private abbrev chSetupCode:List (BitVec 32):=(dpChainCode2.drop 12).take 3
private abbrev chIterPre   : List (BitVec 32):=(dpChainCode2.drop 15).take 2
private abbrev chIterPost  : List (BitVec 32):=(dpChainCode2.drop 18).take 2
shrincs_block chHeadBlk  := symRun {} chHeadCode  0x1000#64 3
shrincs_block chFill1Blk:=symRun {} chFill1Code 0x1000#64 4
shrincs_block chMidBlk   := symRun {} chMidCode   0x1000#64 1
shrincs_block chRampBlk  := symRun {} chRampCode  0x1000#64 4
shrincs_block chSetupBlk:=symRun {} chSetupCode 0x1000#64 3
shrincs_block chPreBlk   := symRun {} chIterPre   0x1000#64 2
shrincs_block chPostBlk  := symRun {} chIterPost  0x1000#64 2
private def chLoopClob:List Reg := .x1 :: .x15 :: .x18 :: dpRowVfClob
private def chClob:List Reg := .x1 :: .x15 :: .x18 :: .x19 :: .x20 :: dpRowVfClob
private theorem ch_fill1_loop {im:Image} {pc:Word} (hc:CodeAt im (pc + W 16) chFill1Code) :
    ∀ (rem dst:Nat) (s:MachineState), 1 ≤ rem →
      s.pc = pc + W 16 → s.getReg .x11 = W dst → s.getReg .x5 = W (rem - 1) → s.getReg .x20 = 1#64 →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 32 ∧
        RegsPreserved [.x5, .x11] s t ∧ t.getReg .x5 = 18446744073709551615#64 ∧
        t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = 1#64) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t:=by
  have hm:=mem24
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro dst s _ hpc h11 h5 h6 hd8 hdz
    rw [show r + 1 - 1 = r by omega] at h5
    let p1:=chFill1Blk.res.pc.eval s + ((pc + W 16) - 0x1000#64)
    let u:=chFill1Blk.res.st.toState s p1
    have hrun:Steps im s 4 4 u:=symRun_reloc chFill1Blk rfl hc s hpc (by
      simp only [Result.obligs, chFill1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11:u.getReg .x11 = W (dst + 8):=by
      simp only [u, SymState.toState_getReg, chFill1Blk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu5:u.getReg .x5 = if r = 0 then 18446744073709551615#64 else W (r - 1):=by
      simp only [u, SymState.toState_getReg, chFill1Blk.res, RegFile.get, E.eval, BinOp.eval, h5]
      by_cases hr0:r = 0
      · rw [if_pos hr0, hr0]; decide
      · rw [if_neg hr0, W_sub1 (by omega) (by omega)]
    have hu_pres:RegsPreserved [.x5, .x11] s u:=SymState.regsPreserved rfl s p1
    have huw:u.getMem (W dst) = 1#64:=by
      simp only [u, SymState.toState_getMem, chFill1Blk.res, memEval, Addr.eval, E.eval, h11, h6,
        BitVec.add_zero, if_true]
    have humem:MemEqOutside [(dst, dst + 8)] s u:=by
      apply region s p1 .x11 h11 (len:=8) (by omega)
      intro kv hk
      simp only [chFill1Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc:u.pc = if r = 0 then pc + W 32 else pc + W 16:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chFill1Blk.res, E.eval, BinOp.eval, CmpOp.eval, h5]
      by_cases hr0:r = 0
      · rw [hr0, show BitVec.slt (W 0 + 18446744073709551615#64) (0#64:Word) = true by decide,
          Bool.not_true, if_neg (by decide), if_pos rfl]
        simpa only [show 4 * (4 + 4) = 32 from rfl] using rel_pc pc 4 4
      · rw [W_sub1 (by omega) (by omega), show (0#64:Word) = W 0 from rfl,
          W_slt_iff (by omega) (by decide), decide_eq_false (by omega), Bool.not_false,
          if_pos rfl, if_neg hr0]
        simpa only [show 4 * (4 + 0) = 16 from rfl] using rel_pc pc 4 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, by rw [hu5, if_pos rfl], hu11, ?_, humem⟩
      intro i hi
      obtain rfl:i = 0:=by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht5, ht11, htw, htmem⟩ :=
        ih (dst + 8) u (by omega) hupc hu11
          (by rw [hu5, if_neg (Nat.succ_ne_zero r')])
          ((hu_pres .x20 (by decide)).trans h6) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h), ht5,
        by rw [ht11]; exact congrArg W (by omega), ?_,
        mem_trans_single humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) (by omega) (by omega)⟩
      intro i hi
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem (by omega) (.inl (by omega))).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] using htw j (by omega)
private theorem ch_ramp_loop {im:Image} {pc:Word} (hc:CodeAt im (pc + W 36) chRampCode)
    {W0:Nat} (hW0:W0 < 2 ^ 20) :
    ∀ (rem v dst:Nat) (s:MachineState), 1 ≤ rem → v + rem = W0 + 1 →
      s.pc = pc + W 36 → s.getReg .x11 = W dst → s.getReg .x20 = W v → s.getReg .x13 = W (W0 + 1) →
      dst % 8 = 0 → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, Steps im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 52 ∧
        RegsPreserved [.x20, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧ t.getReg .x20 = W (v + rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = W (v + i)) ∧
        MemEqOutside [(dst, dst + 8 * rem)] s t:=by
  have hm:=mem24
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro v dst s _ hvW hpc h11 h6 h13 hd8 hdz
    let p1:=chRampBlk.res.pc.eval s + ((pc + W 36) - 0x1000#64)
    let u:=chRampBlk.res.st.toState s p1
    have hrun:Steps im s 4 4 u:=symRun_reloc chRampBlk rfl hc s hpc (by
      simp only [Result.obligs, chRampBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h11, W]
      exact safeWord hd8 (by decide) (by omega))
    have hu11:u.getReg .x11 = W (dst + 8):=by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu6:u.getReg .x20 = W (v + 1):=by
      simp only [u, SymState.toState_getReg, chRampBlk.res, RegFile.get, E.eval, BinOp.eval, h6, W_add]
    have hu_pres:RegsPreserved [.x20, .x11] s u:=SymState.regsPreserved rfl s p1
    have huw:u.getMem (W dst) = W v:=by
      simp only [u, SymState.toState_getMem, chRampBlk.res, memEval, Addr.eval, E.eval, h11, h6,
        BitVec.add_zero, if_true]
    have humem:MemEqOutside [(dst, dst + 8)] s u:=by
      apply region s p1 .x11 h11 (len:=8) (by omega)
      intro kv hk
      simp only [chRampBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc:u.pc = if r = 0 then pc + W 52 else pc + W 36:=by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [chRampBlk.res, E.eval, BinOp.eval, CmpOp.eval, h13, h6, W_add]
      rw [W_ult_iff (by omega) (by omega)]
      by_cases hr0:r = 0
      · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]
        simpa only [show 4 * (9 + 4) = 52 from rfl] using rel_pc pc 9 4
      · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]
        simpa only [show 4 * (9 + 0) = 36 from rfl] using rel_pc pc 9 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, hu6, ?_, humem⟩
      intro i hi
      obtain rfl:i = 0:=by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, ht20, htw, htmem⟩ :=
        ih (v + 1) (dst + 8) u (by omega) (by omega) hupc hu11 hu6 ((hu_pres .x13 (by decide)).trans h13)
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
theorem dpChain2_run {im:Image}
    (hcR:CodeAt im 0x27a0#64 dpRowVf) (hcC:CodeAt im 0x17bc#64 dpChainCode2)
    {w p W0 cnt dst:Nat} {s:MachineState}
    (hw:1 < w) (hW0:4 ≤ W0) (hW_le:W0 ≤ 54) (hcnt:1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc:s.pc = 0x17bc#64)
    (h11:s.getReg .x11 = W dst) (h12:s.getReg .x12 = W (W0 - 1)) (h18:s.getReg .x18 = W cnt)
    (hd8:dst % 8 = 0) (hdz:dst + 8 * chainStart W0 (3 + cnt) ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (dpChainCost W0 cnt) (dpChainCost W0 cnt) t ∧
      t.pc = s.getReg .x19 &&& ~~~1#64 ∧
      RegsPreserved chClob s t ∧
      t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
      t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
      t.getReg .x12 = W (W0 - 1) ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt) - 1) ∧
      t.getReg .x14 = W (dpDegree w p (2 + cnt) - 2) ∧
      (∀ r ≤ 2 + cnt, HalfRow t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
      MemEqOutside [(dst, dst + 8 * chainStart W0 (3 + cnt))] s t:=by
  have hm:=mem24
  set pcC:Word:=0x17b8#64
  have hdeg : ∀ r ≤ 2 + cnt, dpDegree w p r = r * (W0 - 1):=by
    intro r hr
    induction r with
    | zero => simp [dpDegree]
    | succ j ih =>
      rw [WDp.degree_succ hw p j, ih (by omega), hconst j (by omega)]
      ring
  have hspan1:chainSpan W0 1 = (W0 - 1) / 2 + 1:=rfl
  have hspan2:chainSpan W0 2 = W0:=by
    change (2 * (W0 - 1)) / 2 + 1 = W0; omega
  have hst0:chainStart W0 0 = 0:=rfl
  have hst1:chainStart W0 1 = 1:=rfl
  have hst2:chainStart W0 2 = (W0 - 1) / 2 + 2:=by
    simp only [chainStart, chainSpan]; omega
  have hst3:chainStart W0 3 = (W0 - 1) / 2 + 2 + W0:=by
    rw [chainStart, hst2, hspan2]
  have hmono : ∀ a b, a ≤ b → chainStart W0 a ≤ chainStart W0 b:=by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => simp only [chainStart]; omega
  have hcnt_lt:cnt < 2 ^ 24:=by
    have hge : ∀ n, n ≤ chainStart W0 n:=fun n => by
      induction n with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [chainStart]
        have hsp:1 ≤ chainSpan W0 k:=by
          cases k with
          | zero => simp [chainSpan]
          | succ k' => cases k' with
            | zero => simp [chainSpan]
            | succ k'' => simp [chainSpan]
        omega
    have:=hge (3 + cnt); omega
  let pH:=chHeadBlk.res.pc.eval s + (0x17bc#64 - 0x1000#64)
  let u1:=chHeadBlk.res.st.toState s pH
  have hrH:Steps im s 3 3 u1:=symRun_reloc chHeadBlk rfl (by simpa [chHeadCode] using CodeAt.sub hcC 0 3 (by decide)) s hpc trivial
  have hu1_pc:u1.pc = pcC + W 16:=rfl
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q:=SymState.memEq_of_nil rfl s pH
  have hu1_pres:RegsPreserved [.x5, .x13, .x20, .x19] s u1:=SymState.regsPreserved rfl s pH
  have hu1_19:u1.getReg .x19 = s.getReg .x19:=rfl
  have hu1_13:u1.getReg .x13 = W (W0 + 1):=by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_add]; exact congrArg W (by omega)
  have hu1_5:u1.getReg .x5 = W ((W0 + 1) / 2):=by
    simp only [u1, SymState.toState_getReg, chHeadBlk.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_add, W_shr1 (by omega)]; exact congrArg W (by omega)
  have hu1_6:u1.getReg .x20 = 1#64:=rfl
  obtain ⟨u2, hrF1, hu2_pc, hu2_pres, _, hu2_11, hu2_w, hu2_m⟩ :=
    ch_fill1_loop (pc:=pcC) (CodeAt.sub hcC 3 4 (by decide)) ((W0 + 1) / 2 + 1) dst u1 (by omega) hu1_pc
      ((hu1_pres .x11 (by decide)).trans h11)
      (by rw [hu1_5]; exact congrArg W (by omega)) hu1_6 hd8
      (by have:=hmono 2 (3 + cnt) (by omega); rw [hst2] at this; omega)
  have hrem:(W0 + 1) / 2 + 1 = chainStart W0 2:=by rw [hst2]; omega
  rw [hrem] at hu2_11 hu2_w hu2_m
  let pM:=chMidBlk.res.pc.eval u2 + ((pcC + W 32) - 0x1000#64)
  let u3:=chMidBlk.res.st.toState u2 pM
  have hrM:Steps im u2 1 1 u3:=symRun_reloc chMidBlk rfl (CodeAt.sub hcC 7 1 (by decide)) u2 hu2_pc trivial
  have hu3_pc:u3.pc = pcC + W 36:=by
    exact rel_pc pcC 8 1
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q:=SymState.memEq_of_nil rfl u2 pM
  have hu3_pres:RegsPreserved [.x10] u2 u3:=SymState.regsPreserved rfl u2 pM
  have hu3_10:u3.getReg .x10 = W (dst + 8 * chainStart W0 2):=by
    simp only [u3, SymState.toState_getReg, chMidBlk.res, RegFile.get, E.eval, hu2_11]
  obtain ⟨u4, hrRm, hu4_pc, hu4_pres, hu4_11, hu4_20, hu4_w, hu4_m⟩ :=
    ch_ramp_loop (pc:=pcC) (W0:=W0) (CodeAt.sub hcC 8 4 (by decide)) (by omega) W0 1 (dst + 8 * chainStart W0 2) u3
      (by omega) (by omega) hu3_pc (by rw [hu3_pres .x11 (by decide), hu2_11])
      ((hu3_pres .x20 (by decide)).trans ((hu2_pres .x20 (by decide)).trans hu1_6))
      ((hu3_pres .x13 (by decide)).trans ((hu2_pres .x13 (by decide)).trans hu1_13))
      (by omega) (by have:=hmono 3 (3 + cnt) (by omega); rw [hst3] at this; rw [hst2]; omega)
  let pS:=chSetupBlk.res.pc.eval u4 + ((pcC + W 52) - 0x1000#64)
  let u5:=chSetupBlk.res.st.toState u4 pS
  have hrS:Steps im u4 3 3 u5:=symRun_reloc chSetupBlk rfl (CodeAt.sub hcC 12 3 (by decide)) u4 hu4_pc trivial
  have hu5_pc:u5.pc = pcC + W 64:=by
    exact rel_pc pcC 13 3
  have hu5_mem : ∀ q, u5.getMem q = u4.getMem q:=SymState.memEq_of_nil rfl u4 pS
  have hu5_pres:RegsPreserved [.x13, .x14] u4 u5:=SymState.regsPreserved rfl u4 pS
  have hu5_pres_s:RegsPreserved chClob s u5 :=
    (hu1_pres.mono (by decide)).trans
      ((hu2_pres.mono (by decide)).trans
        ((hu3_pres.mono (by decide)).trans
          ((hu4_pres.mono (by decide)).trans (hu5_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu5_19:u5.getReg .x19 = s.getReg .x19 :=
    (hu5_pres .x19 (by decide)).trans ((hu4_pres .x19 (by decide)).trans ((hu3_pres .x19 (by decide)).trans
      ((hu2_pres .x19 (by decide)).trans hu1_19)))
  have hu5_20:u5.getReg .x20 = W (W0 + 1):=by
    rw [hu5_pres .x20 (by decide), hu4_20]; exact congrArg W (by omega)
  have hu5_18:u5.getReg .x18 = W cnt :=
    (hu5_pres .x18 (by decide)).trans ((hu4_pres .x18 (by decide)).trans ((hu3_pres .x18 (by decide)).trans
      ((hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18))))
  have hu5_12:u5.getReg .x12 = W (W0 - 1):=(hu5_pres_s .x12 (by decide)).trans h12
  have hu5_10:u5.getReg .x10 = W (dst + 8 * chainStart W0 2) :=
    (hu5_pres .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10)
  have hu5_11:u5.getReg .x11 = W (dst + 8 * chainStart W0 3):=by
    rw [hu5_pres .x11 (by decide), hu4_11, hst3, hst2]; exact congrArg W (by omega)
  have hu5_13:u5.getReg .x13 = W (chainSpan W0 2 - 1):=by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval,
      (hu4_pres .x12 (by decide)).trans ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12))),
      hspan2]
  have hu5_14:u5.getReg .x14 = W (dpDegree w p 2 - 2):=by
    simp only [u5, SymState.toState_getReg, chSetupBlk.res, RegFile.get, E.eval, BinOp.eval,
      (hu4_pres .x12 (by decide)).trans ((hu3_pres .x12 (by decide)).trans ((hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12))),
      hdeg 2 (by omega)]
    rw [W_sub1 (by omega) (by omega), W_shl1 (by omega)]; exact congrArg W (by omega)
  have hst3_le:chainStart W0 3 ≤ chainStart W0 (3 + cnt):=hmono 3 (3 + cnt) (by omega)
  have hu5_m:MemEqOutside [(dst, dst + 8 * chainStart W0 3)] s u5:=by
    have m1:MemEqOutside [(dst, dst + 8 * chainStart W0 2)] s u3:=fun q hq =>
      (hu3_mem q).trans ((hu2_m q hq).trans (hu1_mem q))
    have m2:MemEqOutside [(dst + 8 * chainStart W0 2, dst + 8 * chainStart W0 3)] u3 u5:=fun q hq =>
      (hu5_mem q).trans (hu4_m q (by simpa only [show dst + 8 * chainStart W0 2 + 8 * W0 = dst + 8 * chainStart W0 3 by rw [hst3, hst2]; omega] using hq))
    exact mem_trans_single m1 m2 (by omega) (by rw [hst3, hst2]; omega)
  have hu5_rows : ∀ r ≤ 2, HalfRow u5 w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r):=by
    intro r hr i hi
    rw [hu5_mem]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · obtain rfl:i = 0:=by simpa [chainSpan] using hi
      simp only [hst0, Nat.mul_zero, Nat.add_zero, count_r0]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega) (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (by simpa using hu2_w 0 (by omega)))
    · rw [hspan1] at hi
      rw [hst1, count_r1 hw (by rw [hconst 0 (by omega)]; omega)]
      have hidx:dst + 8 * 1 + 8 * i = dst + 8 * (1 + i):=by omega
      rw [hidx]
      exact (read_away hu4_m (by rw [hst3] at hst3_le; omega)
        (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (hu2_w (1 + i) (by omega)))
    · rw [hspan2] at hi
      rw [count_r2 hw (by rw [hconst 0 (by omega), hconst 1 (by omega)]) (by rw [hconst 1 (by omega)]; exact hi)]
      simpa only [show 1 + i = i + 1 by omega] using hu4_w i hi
  have hloop : ∀ (rem j:Nat) (v:MachineState), 1 ≤ rem → j + rem = cnt →
      v.pc = pcC + W 64 →
      v.getReg .x10 = W (dst + 8 * chainStart W0 (2 + j)) →
      v.getReg .x11 = W (dst + 8 * chainStart W0 (3 + j)) →
      v.getReg .x12 = W (W0 - 1) →
      v.getReg .x13 = W (chainSpan W0 (2 + j) - 1) →
      v.getReg .x14 = W (dpDegree w p (2 + j) - 2) →
      v.getReg .x18 = W rem →
      v.getReg .x20 = W (W0 + 1) →
      (∀ r ≤ 2 + j, HalfRow v w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) →
      ∃ t, Steps im v (dpChainCost W0 cnt - dpChainCost W0 j)
          (dpChainCost W0 cnt - dpChainCost W0 j) t ∧
        t.pc = pcC + W 84 ∧
        RegsPreserved chLoopClob v t ∧
        t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
        t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
        t.getReg .x12 = W (W0 - 1) ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt) - 1) ∧
        t.getReg .x14 = W (dpDegree w p (2 + cnt) - 2) ∧
        (∀ r ≤ 2 + cnt, HalfRow t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
        MemEqOutside [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (3 + cnt))] v t:=by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j v _ hjr vpc v10 v11 v12 v13 v14 v18 v20 vrows
      let pP:=chPreBlk.res.pc.eval v + ((pcC + W 64) - 0x1000#64)
      let w1:=chPreBlk.res.st.toState v pP
      have hrP:Steps im v 2 2 w1:=symRun_reloc chPreBlk rfl (CodeAt.sub hcC 15 2 (by decide)) v vpc trivial
      have hw1_pc:w1.pc = pcC + W 72:=by
        exact rel_pc pcC 16 2
      have hw1_mem : ∀ q, w1.getMem q = v.getMem q:=SymState.memEq_of_nil rfl v pP
      have hw1_pres:RegsPreserved [.x15] v w1:=SymState.regsPreserved rfl v pP
      have hsp_le:chainSpan W0 (3 + j) ≤ chainStart W0 (3 + cnt):=by
        have hm4:=hmono (4 + j) (3 + cnt) (by omega)
        have hst4:chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) :=
          chainStart_add_succ W0 3 j
        omega
      have hdeg_lt:(2 + j) * (W0 - 1) + W0 + 1 < 2 ^ 64:=by
        have hsp_def:=chainSpan_ge2 W0 (3 + j) (by omega)
        have heq:(3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1):=by ring
        omega
      have hw1_15:w1.getReg .x15 = W (chainSpan W0 (3 + j) - 1):=by
        simp only [w1, SymState.toState_getReg, chPreBlk.res, RegFile.get, E.eval, BinOp.eval,
          v14, v20, hdeg (2 + j) (by omega)]
        rw [W_add, W_shr1 (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]
        apply congrArg W
        have hge:6 ≤ (2 + j) * (W0 - 1):=Nat.mul_le_mul (show 2 ≤ 2 + j by omega) (show 3 ≤ W0 - 1 by omega)
        have hnum:(2 + j) * (W0 - 1) - 2 + (W0 + 1) = (3 + j) * (W0 - 1):=by
          have hmul:(3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1):=by ring
          omega
        rw [hnum]; omega
      have hfCall:fetch im w1 = some (.base (.JAL .x1 4000#21)):=by
        rw [CodeAt.fetch_at hcC 17 0x7a1000ef#32 rfl w1 hw1_pc]; rfl
      have hrCall:=step_jal hfCall
      let w2:=(w1.setReg .x1 (w1.pc + 4#64)).setPC (w1.pc + signExtend21 4000#21)
      have hw2_pc:w2.pc = 0x27a0#64:=by
        change w1.pc + signExtend21 4000#21 = 0x27a0#64
        rw [hw1_pc]; decide
      have hw2_ra:w2.getReg .x1 = pcC + W 76:=by
        rw [jal_getReg_eq (by decide), hw1_pc, BitVec.add_assoc]; rfl
      have hw2_reg : ∀ x, x ≠ .x1 → w2.getReg x = w1.getReg x:=fun x hx => jal_getReg_ne hx
      have hspan_ge:W0 ≤ chainSpan W0 (2 + j):=by
        rw [chainSpan_ge2 W0 (2 + j) (by omega)]
        have:2 * (W0 - 1) ≤ (2 + j) * (W0 - 1):=Nat.mul_le_mul_right _ (by omega)
        omega
      have hspan_lt:W0 < chainSpan W0 (3 + j):=by
        rw [chainSpan_ge2 W0 (3 + j) (by omega)]
        have:3 * (W0 - 1) ≤ (3 + j) * (W0 - 1):=Nat.mul_le_mul_right _ (by omega)
        omega
      have hspan_D:chainSpan W0 (3 + j) ≤ dpDegree w p (2 + j):=by
        rw [hdeg (2 + j) (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]
        have h1:(3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1):=by ring
        have h2:(W0 - 1) + 2 ≤ (2 + j) * (W0 - 1):=by
          have ha:2 * (W0 - 1) ≤ (2 + j) * (W0 - 1):=Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have hhl:dpDegree w p (2 + j) < 2 * chainSpan W0 (2 + j):=by
        rw [hdeg (2 + j) (by omega), chainSpan_ge2 W0 (2 + j) (by omega)]
        omega
      have hW_eq:widthAt w p (2 + j) = W0:=hconst (2 + j) (by omega)
      have hst_next:chainStart W0 (3 + j) + chainSpan W0 (3 + j) = chainStart W0 (4 + j) :=
        (chainStart_add_succ W0 3 j).symm
      have hst_prev:chainStart W0 (2 + j) + chainSpan W0 (2 + j) = chainStart W0 (3 + j) :=
        (chainStart_add_succ W0 2 j).symm
      have hspan_lt_D:chainSpan W0 (2 + j) < dpDegree w p (2 + j):=by
        rw [hdeg (2 + j) (by omega), chainSpan_ge2 W0 (2 + j) (by omega)]
        have h6:2 * 3 ≤ (2 + j) * (W0 - 1):=Nat.mul_le_mul (by omega) (by omega)
        omega
      obtain ⟨w3, hrRow, hw3_pc, hw3_pres, _, _, hw3_10, hw3_11, hw3_12, hw3_13, hw3_14, _, hw3_hr, hw3_m⟩ :=
        dpRowVf_run hcR (w:=w) (p:=p) (k:=2 + j) (src:=dst + 8 * chainStart W0 (2 + j))
          (dst:=dst + 8 * chainStart W0 (3 + j)) (L:=chainSpan W0 (2 + j))
          (S:=chainSpan W0 (3 + j)) hw hhl (by rw [hW_eq]; exact hspan_ge)
          (by rw [chainSpan_ge2 W0 (2 + j) (by omega), chainSpan_ge2 W0 (3 + j) (by omega)]; have:=Nat.mul_le_mul_right (W0 - 1) (show 2 + j ≤ 3 + j by omega); omega)
          (by rw [hW_eq]; exact hspan_lt) hspan_D hspan_lt_D hw2_pc
          ((hw2_reg .x10 (by decide)).trans ((hw1_pres .x10 (by decide)).trans v10))
          ((hw2_reg .x11 (by decide)).trans ((hw1_pres .x11 (by decide)).trans v11))
          (by rw [hW_eq]; exact (hw2_reg .x12 (by decide)).trans ((hw1_pres .x12 (by decide)).trans v12))
          ((hw2_reg .x13 (by decide)).trans ((hw1_pres .x13 (by decide)).trans v13))
          ((hw2_reg .x14 (by decide)).trans ((hw1_pres .x14 (by decide)).trans v14))
          ((hw2_reg .x15 (by decide)).trans hw1_15)
          (fun i hi => (hw1_mem _).trans (vrows (2 + j) le_rfl i hi))
          (by omega) (by omega) (by have:=hmono (3 + j) (3 + cnt) (by omega); omega)
          (by have:=hmono (4 + j) (3 + cnt) (by omega); omega)
          (Or.inl (by omega))
      have hw3_pc':w3.pc = pcC + W 76:=by
        rw [hw3_pc, hw2_ra]
        exact bv_and_not1_of_mod4 (pc_add_mod4 (by decide) 76 (by decide))
      let pPo:=chPostBlk.res.pc.eval w3 + ((pcC + W 76) - 0x1000#64)
      let w4:=chPostBlk.res.st.toState w3 pPo
      have hrPo:Steps im w3 2 2 w4:=symRun_reloc chPostBlk rfl (CodeAt.sub hcC 18 2 (by decide)) w3 hw3_pc' trivial
      have hw4_mem : ∀ q, w4.getMem q = w3.getMem q:=SymState.memEq_of_nil rfl w3 pPo
      have hw4_pres:RegsPreserved [.x18] w3 w4:=SymState.regsPreserved rfl w3 pPo
      have hw3_18:w3.getReg .x18 = W (r + 1) :=
        (hw3_pres .x18 (by decide)).trans ((hw2_reg .x18 (by decide)).trans ((hw1_pres .x18 (by decide)).trans v18))
      have hw4_18:w4.getReg .x18 = W r:=by
        simp only [w4, SymState.toState_getReg, chPostBlk.res, RegFile.get, E.eval, BinOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega)]; exact congrArg W (by omega)
      have hw4_pc:w4.pc = if r = 0 then pcC + W 84 else pcC + W 64:=by
        dsimp only [w4, SymState.toState_pc, pPo]
        simp only [chPostBlk.res, E.eval, BinOp.eval, CmpOp.eval, hw3_18]
        rw [W_sub1 (by omega) (by omega), show r + 1 - 1 = r by omega,
          show (0#64:Word) = W 0 from rfl, W_bne_iff (by omega) (by decide)]
        by_cases hr0:r = 0
        · rw [decide_eq_false (by omega), if_neg (by decide), if_pos hr0]; simpa only [show 4 * (19 + 2) = 84 from rfl] using rel_pc pcC 19 2
        · rw [decide_eq_true (by omega), if_pos rfl, if_neg hr0]; simpa only [show 4 * (19 - 3) = 64 from rfl] using rel_pc_back pcC 19 3 (by decide) (by decide)
      have hw4_m:MemEqOutside [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (4 + j))] v w4:=fun q hq =>
        (hw4_mem q).trans ((hw3_m q (by simpa only [show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (4 + j) by omega] using hq)).trans (hw1_mem q))
      have hw4_rows : ∀ q ≤ 3 + j, HalfRow w4 w p q (dst + 8 * chainStart W0 q) (chainSpan W0 q):=by
        intro q hq
        by_cases hqe:q = 3 + j
        · subst hqe; exact fun i hi => (hw4_mem _).trans (by simpa only [show 2 + j + 1 = 3 + j by omega] using hw3_hr i hi)
        · exact (vrows q (by omega)).keep hw4_m (by have:=hmono (q + 1) (3 + cnt) (by omega); simp only [chainStart] at this; omega)
            (Or.inl (by have:=hmono (q + 1) (3 + j) (by omega); simp only [chainStart] at this; omega))
      have hw4_pres_v:RegsPreserved chLoopClob v w4 :=
        (hw1_pres.mono (by decide)).trans
          ((RegsPreserved.mono (xs:=[.x1]) (ys:=chLoopClob)
              (fun x hx => hw2_reg x (fun h => hx (by simp [h]))) (by decide)).trans
            ((hw3_pres.mono (by decide)).trans (hw4_pres.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      have hstep_cost:dpChainCost W0 (j + 1) = dpChainCost W0 j + 2 + 1 + dpRowVfCost W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2:=by
        change dpChainCost W0 j + 2 + 1 + dpRowVfCost W0 (chainSpan W0 (j + 2)) (chainSpan W0 (j + 2 + 1)) + 2 = _
        rw [show j + 2 = 2 + j by omega, show (2 + j) + 1 = 3 + j by omega]
      have hcost_mono : ∀ a b, a ≤ b → dpChainCost W0 a ≤ dpChainCost W0 b:=by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => change dpChainCost W0 a ≤ dpChainCost W0 _ + 2 + 1 + _ + 2; omega
      cases r with
      | zero =>
        rw [if_pos rfl] at hw4_pc
        have hjc:j + 1 = cnt:=by omega
        refine ⟨w4, Steps.of_eq (((hrP.trans hrCall).trans hrRow).trans hrPo)
          (by rw [← hjc, hstep_cost, hW_eq]; omega) (by rw [← hjc, hstep_cost, hW_eq]; omega),
          hw4_pc, hw4_pres_v,
          by rw [hw4_pres .x10 (by decide), hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) (by omega),
          by rw [hw4_pres .x11 (by decide), hw3_11, show 3 + cnt = 4 + j by omega, ← hst_next]; exact congrArg W (by omega),
          by rw [hw4_pres .x12 (by decide), hw3_12, hW_eq],
          by rw [hw4_pres .x13 (by decide), hw3_13]; exact congrArg (fun n => W (chainSpan W0 n - 1)) (by omega),
          by rw [hw4_pres .x14 (by decide), hw3_14]; exact congrArg (fun n => W (dpDegree w p n - 2)) (by omega),
          by simpa only [show 2 + cnt = 3 + j by omega] using hw4_rows,
          by simpa only [show 3 + cnt = 4 + j by omega] using hw4_m⟩
      | succ r' =>
        rw [if_neg (Nat.succ_ne_zero r')] at hw4_pc
        obtain ⟨t, hrt, htpc, htpres, ht10, ht11, ht12, ht13, ht14, htrows, htm⟩ :=
          ih (j + 1) w4 (by omega) (by omega) hw4_pc
            (by rw [hw4_pres .x10 (by decide), hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) (by omega))
            (by rw [hw4_pres .x11 (by decide), hw3_11, show 3 + (j + 1) = 4 + j by omega, ← hst_next]; exact congrArg W (by omega))
            (by rw [hw4_pres .x12 (by decide), hw3_12, hW_eq])
            (by rw [hw4_pres .x13 (by decide), hw3_13]; exact congrArg (fun n => W (chainSpan W0 n - 1)) (by omega))
            (by rw [hw4_pres .x14 (by decide), hw3_14]; exact congrArg (fun n => W (dpDegree w p n - 2)) (by omega))
            hw4_18 ((hw4_pres_v .x20 (by decide)).trans v20) (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw4_rows)
        refine ⟨t, Steps.of_eq ((((hrP.trans hrCall).trans hrRow).trans hrPo).trans hrt)
          (by have:=hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega)
          (by have:=hcost_mono (j + 1) cnt (by omega); rw [hstep_cost, hW_eq]; omega),
          htpc, hw4_pres_v.trans htpres (fun _ h => h) (fun _ h => h),
          ht10, ht11, ht12, ht13, ht14, htrows,
          mem_trans_single hw4_m (by simpa only [show 3 + (j + 1) = 4 + j by omega] using htm)
            (by have:=hmono (3 + j) (4 + j) (by omega); omega)
            (by have:=hmono (4 + j) (3 + cnt) (by omega); omega)⟩
  obtain ⟨u6, hrL, hu6_pc, hu6_pres, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows, hu6_m⟩ :=
    hloop cnt 0 u5 hcnt (Nat.zero_add cnt) hu5_pc hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_18 hu5_20 hu5_rows
  have hfRet:fetch im u6 = some (.base (.JALR .x0 .x19 0#12)):=by
    rw [CodeAt.fetch_at hcC 20 0x00098067#32 rfl u6 hu6_pc]; rfl
  have hrRet:=step_jalr0 hfRet
  have hu6_19:u6.getReg .x19 = s.getReg .x19 :=
    (hu6_pres .x19 (by decide)).trans hu5_19
  have hbase_cost:3 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + (dpChainCost W0 cnt - dpChainCost W0 0) + 1 = dpChainCost W0 cnt:=by
    have h0 : ∀ n, dpChainCost W0 0 ≤ dpChainCost W0 n:=fun n => by
      induction n with
      | zero => exact le_rfl
      | succ c ih => change dpChainCost W0 0 ≤ dpChainCost W0 c + 2 + 1 + _ + 2; omega
    have h0c:=h0 cnt
    have hdef0:dpChainCost W0 0 = 3 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1:=rfl
    omega
  refine ⟨u6.setPC (u6.getReg .x19 &&& ~~~1#64),
    Steps.of_eq ((((((hrH.trans hrF1).trans hrM).trans hrRm).trans hrS).trans hrL).trans hrRet)
      (by omega) (by omega), by rw [hu6_19]; rfl,
    hu5_pres_s.trans (hu6_pres.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows,
    mem_trans_single hu5_m hu6_m (by omega) (by have:=hmono 3 (3 + cnt) (by omega); omega)⟩
private theorem mem_trans_two {s u t:MachineState} {a1 b1 a2 b2:Nat}
    (h1:MemEqOutside [(a1, b1)] s u) (h2:MemEqOutside [(a2, b2)] u t) :
    MemEqOutside [(a1, b1), (a2, b2)] s t:=by
  intro q hq
  have hq1:q.toNat < a1 ∨ b1 ≤ q.toNat:=hq (a1, b1) (by simp)
  have hq2:q.toNat < a2 ∨ b2 ≤ q.toNat:=hq (a2, b2) (by simp)
  exact (h2 q (by simp [hq2])).trans (h1 q (by simp [hq1]))
private theorem dpRows_last_cons (a:Nat) (ws:List Nat) :
    (dpRows (a :: ws)).getLastD [] = dpRow a ((dpRows ws).getLastD []):=by
  rw [dpRows, List.getLastD_concat]
private theorem dataAt_dpPack {t:MachineState} {w p N base:Nat} (hw:1 < w)
    (h : ∀ r ≤ N, HalfRow t w p r (base + 8 * dpStart w p r) (dpSpan w p r)) :
    DataAt (dpPack w p (WDp.widths w p N)) base t:=by
  induction N with
  | zero =>
    have hw0:WDp.widths w p 0 = []:=by simp [WDp.widths]
    rw [hw0]
    have h0:=DpBoot.emit_segment (s:=t) (w:=w) (p:=p) (k:=0) (a:=base) hw
      (fun i hi => by simpa [dpStart] using h 0 le_rfl i hi)
    simpa [DpBoot.segment, DpBoot.last, hw0, dpPack, dpRows] using h0
  | succ k ih =>
    rw [WDp.widths_succ, dpPack]
    have hprev:=ih (fun r hr => h r (by omega))
    have hseg:DataAt (DpBoot.segment w p (k + 1)) (base + 8 * dpStart w p (k + 1)) t :=
      DpBoot.emit_segment hw (h (k + 1) le_rfl)
    have hseg_eq:DpBoot.segment w p (k + 1) =
        wordsLE ((dpRow (widthAt w p k) ((dpRows (WDp.widths w p k)).getLastD [])).take
          (dpSpan w p ((WDp.widths w p k).length + 1))):=by
      simp only [DpBoot.segment, DpBoot.last, WDp.widths_succ, dpRows_last_cons, WDp.widths_length]
    rw [← hseg_eq]
    refine joinData hprev hseg ?_ ?_
    · rw [dpPack_length, WDp.widths_length]
    · rw [dpPack_length]; omega
private theorem dataAt_pd_chunk {t:MachineState} {p k n addr:Nat}
    (hhr:HalfRow t 54 p k addr n)
    (h444 : ∀ x < n, 444 ≤ x → dpDegree 54 p k - x < 444)
    (hdeg : ∀ x < n, x ≤ dpDegree 54 p k) :
    DataAt (PairedDisk.chunk (p, k, n)) addr t:=by
  unfold PairedDisk.chunk
  apply data_words
  intro i hi
  rw [PairedDisk.cells_length] at hi
  have hw54:1 < 54:=by decide
  have hlast:=WDp.last_row hw54 p k
  have hwd:PairedDisk.widths 54 p k = WDp.widths 54 p k:=rfl
  simp only [PairedDisk.cells, List.getElem_map, List.getElem_range, hwd]
  by_cases hlt:i < 444
  · rw [if_pos hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact hlt), hlast.2 i (by rw [hlast.1]; exact hlt)]
    exact hhr i hi
  · have hge:444 ≤ i:=Nat.le_of_not_lt hlt
    have href_lt:dpDegree 54 p k - i < 444:=h444 i hi hge
    rw [if_neg hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact href_lt),
      hlast.2 _ (by rw [hlast.1]; exact href_lt), ← WDp.count_reflect hw54 p k i (hdeg i hi)]
    exact hhr i hi
private theorem halfRow_keep_mem {s t:MachineState} {w p k addr n:Nat}
    (h:HalfRow s w p k addr n) (hm : ∀ i < n, t.getMem (W (addr + 8 * i)) = s.getMem (W (addr + 8 * i))) :
    HalfRow t w p k addr n:=fun i hi => (hm i hi).trans (h i hi)
private theorem count_54_eq {r:Nat} (hr:r ≤ 8) (x:Nat) :
    WDp.count 54 10 r x = WDp.count 54 8 r x:=by
  unfold WDp.count; rw [show r - 10 = 0 by omega, show r - 8 = 0 by omega]
private abbrev ba0Code   : List (BitVec 32):=bdpH0.take 3
private abbrev ba1Code   : List (BitVec 32):=(bdpH1.drop 1).take 1
private abbrev ba2aCode  : List (BitVec 32):=bdpH2.take 2
private abbrev ba2bCode  : List (BitVec 32):=bdpEnd3
private abbrev ba3Code   : List (BitVec 32):=(buildAllDpMid.drop 1).take 1
private abbrev ba4Code   : List (BitVec 32):=(buildAllDpMid.drop 3).take 2
private abbrev ba5Code   : List (BitVec 32):=buildAllDpH1.take 1
private abbrev ba6Code   : List (BitVec 32):=(buildAllDpH1.drop 2).take 1
private abbrev ba7Code   : List (BitVec 32):=(buildAllDpH1.drop 4).take 3
private abbrev ba8Code   : List (BitVec 32):=(buildAllDpH1.drop 8).take 1
private abbrev ba9Code   : List (BitVec 32):=buildAllDpH4.take 1
private abbrev ba10Code  : List (BitVec 32):=buildAllDpTailBlock.take 3
private abbrev ba11Code  : List (BitVec 32):=(buildAllDpH2.drop 1).take 4
private abbrev ba12Code  : List (BitVec 32):=(buildAllDpH2.drop 6).take 1
private abbrev ba13Code  : List (BitVec 32):=(buildAllDpTail2.drop 1).take 1
private abbrev ba14Code  : List (BitVec 32):=(buildAllDpTail2.drop 3).take 2
shrincs_block ba0Blk   := symRun {} ba0Code   0x1000#64 3
shrincs_block ba1Blk   := symRun {} ba1Code   0x1000#64 1
shrincs_block ba2aBlk  := symRun {} ba2aCode  0x1000#64 2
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
      PairedDisk.chunk (8, 10, 449):=by
  unfold PairedDisk.block PairedDisk.spec
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
private theorem dataAt_pd_spec0 {t:MachineState}
    (hch : ∀ r ≤ 9, HalfRow t 54 0 r (0xfea4e0 + 8 * chainStart 53 r) (chainSpan 53 r))
    (h10:HalfRow t 54 0 10 (0xfea4e0 + 8 * 1180) 439)
    (h11:HalfRow t 54 0 11 (0xfea4e0 + 8 * 1619) 449) :
    DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t:=by
  have hc : ∀ (r:Nat) (hr:r ≤ 9),
      DataAt (PairedDisk.chunk (0, r, chainSpan 53 r)) (0xfea4e0 + 8 * chainStart 53 r) t:=by
    intro r hr
    exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt:chainSpan 53 r ≤ 235:=by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hc10:DataAt (PairedDisk.chunk (0, 10, 439)) (0xfea4e0 + 8 * 1180) t :=
    dataAt_pd_chunk h10 (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
  have hc11:DataAt (PairedDisk.chunk (0, 11, 449)) (0xfea4e0 + 8 * 1619) t :=
    dataAt_pd_chunk h11 (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n:=fun p k n => by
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
private theorem dataAt_pd_spec1a {t:MachineState}
    (hch : ∀ r ≤ 8, HalfRow t 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r)) :
    DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t:=by
  have hc : ∀ (r:Nat) (hr:r ≤ 8),
      DataAt (PairedDisk.chunk (8, r, chainSpan 54 r)) (0xfee580 + 8 * chainStart 54 r) t:=by
    intro r hr
    exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt:chainSpan 54 r ≤ 213:=by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n:=fun p k n => by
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
private theorem dpPack_43_data {t:MachineState}
    (hch : ∀ r ≤ 10, HalfRow t 43 11 r (0xff4a40 + 8 * chainStart 43 r) (chainSpan 43 r))
    (h11:HalfRow t 43 11 11 (0xff4a40 + 8 * 1166) 399) :
    DataAt (dpBytes 43 0 11) 0xff4a40 t:=by
  have heq:dpBytes 43 0 11 = dpPack 43 11 (WDp.widths 43 11 11):=rfl
  rw [heq]
  apply dataAt_dpPack (by decide)
  intro r hr
  by_cases h10:r ≤ 10
  · have hs:dpStart 43 11 r = chainStart 43 r:=by interval_cases r <;> decide
    have hp:dpSpan 43 11 r = chainSpan 43 r:=by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h10
  · obtain rfl:r = 11:=by omega
    exact h11
private theorem middle_data {t:MachineState}
    (h10:HalfRow t 43 9 10 0xff7b28 210) (h11:HalfRow t 43 9 11 0xff81b8 399) :
    DataAt DpBoot.middle 0xff7b28 t:=by
  rw [DpBoot.tail_start]
  have hchk:DpBoot.chunks 43 9 9 2 = DpBoot.segment 43 9 10 ++ DpBoot.segment 43 9 11:=by
    simp [DpBoot.chunks]
  rw [hchk]
  refine joinData (DpBoot.emit_segment (by decide) h10) (DpBoot.emit_segment (by decide) h11) ?_ ?_
  · rw [DpBoot.segment_length (by decide)]; decide
  · rw [DpBoot.segment_length (by decide)]; decide
private theorem dpPack_54_data {t:MachineState}
    (hch : ∀ r ≤ 9, HalfRow t 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r))
    (h10:HalfRow t 54 10 10 (0xff8e30 + 8 * 1200) 444)
    (h11:HalfRow t 54 10 11 (0xff8e30 + 8 * 1644) 444) :
    DataAt (dpBytes 54 1 11) 0xff8e30 t:=by
  have heq:dpBytes 54 1 11 = dpPack 54 10 (WDp.widths 54 10 11):=rfl
  rw [heq]
  apply dataAt_dpPack (by decide)
  intro r hr
  by_cases h9:r ≤ 9
  · have hs:dpStart 54 10 r = chainStart 54 r:=by interval_cases r <;> decide
    have hp:dpSpan 54 10 r = chainSpan 54 r:=by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h9
  · rcases (show r = 10 ∨ r = 11 by omega) with rfl | rfl
    · exact h10
    · exact h11
private theorem fall (im:Image) (s:MachineState) (dst:Word) (h:s.pc = dst) :
    ∃ t, Steps im s 0 0 t ∧ t.pc = dst ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ q, t.getMem q = s.getMem q) :=
  ⟨s, Steps.refl s, h, fun _ => rfl, fun _ => rfl⟩
theorem buildAllDp2_run {im:Image}
    (hcCopy:CodeAt im 0x2190#64 copyWordsCode)
    (hcRow:CodeAt im 0x27a0#64 dpRowVf)
    (hcChain:CodeAt im 0x17bc#64 dpChainCode2)
    (hcTB:CodeAt im 0x2274#64 buildAllDpTailBlock)
    (hcEnd3:CodeAt im 0x2220#64 bdpEnd3)
    (hcMid:CodeAt im 0x222c#64 buildAllDpMid)
    (hcH0:CodeAt im 0x2200#64 bdpH0)
    (hcH1b:CodeAt im 0x220c#64 bdpH1)
    (hcH2b:CodeAt im 0x2218#64 bdpH2)
    (hcH1:CodeAt im 0x2244#64 buildAllDpH1)
    (hcH4:CodeAt im 0x226c#64 buildAllDpH4)
    (hcH2:CodeAt im 0x2280#64 buildAllDpH2)
    (hcT:CodeAt im 0x229c#64 buildAllDpTail2)
    {s:MachineState} (hpc:s.pc = 0x2200#64) (h2:s.getReg .x2 = W 0xffffc4) (h10:s.getReg .x10 = W 0xff4a38) :
    ∃ t, Steps im s 65884 65884 t ∧ t.pc = 0x22b0#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = W 0xfffcd0 ∧
      t.getReg .x11 = W 0xff2568 ∧ t.getReg .x5 = W 6 ∧
      DataAt DpBoot.tables 0xff4a40 t ∧ DataAt PairedDisk.block 0xfea4e0 t ∧
      MemEqOutside [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t:=by
  have hm:=mem24
  set pcH0:Word:=0x2200#64
  set pcH1b:Word:=0x220c#64
  set pcH2b:Word:=0x2218#64
  set pcEnd3:Word:=0x2220#64
  set pcTB:Word:=0x2274#64
  set pcMid:Word:=0x222c#64
  set pcH1:Word:=0x2244#64
  set pcH4:Word:=0x226c#64
  set pcH2:Word:=0x2280#64
  have hr0:=symRun_reloc ba0Blk rfl (by simpa [ba0Code] using CodeAt.sub hcH0 0 3 (by decide)) s hpc trivial
  let u0a:=ba0Blk.res.st.toState s (ba0Blk.res.pc.eval s + (pcH0 - 0x1000#64))
  have hu0a_pc:u0a.pc = pcH0 + W 12:=bv_reloc_pc0 pcH0 12
  have hu0a_m : ∀ q, u0a.getMem q = s.getMem q:=SymState.memEq_of_nil rfl s _
  have hu0a_pres:RegsPreserved [.x11, .x12, .x18] s u0a:=SymState.regsPreserved rfl s _
  have hu0a_11:u0a.getReg .x11 = W 0xff4a40:=by
    simp only [u0a, SymState.toState_getReg, ba0Blk.res, RegFile.get, E.eval, BinOp.eval, h10]; decide
  obtain ⟨u0, hj0j, hu0_pc, hu0_r, hu0_m'⟩:=fall im u0a pcH1b
    (by rw [hu0a_pc]; decide)
  have hu0_m : ∀ q, u0.getMem q = s.getMem q:=fun q => (hu0_m' q).trans (hu0a_m q)
  have hu0_pres:RegsPreserved [.x11, .x12, .x18] s u0:=fun r hr => (hu0_r r).trans (hu0a_pres r hr)
  have hf0:fetch im u0 = some (.base (.JAL .x19 2094512#21)):=by
    rw [CodeAt.fetch_at hcH1b 0 0xdb0ff9ef#32 rfl u0 hu0_pc]; rfl
  have hj0:=step_jal hf0
  let v0:=(u0.setReg .x19 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 2094512#21)
  obtain ⟨s1, hr1, hs1_pc, hs1_pres, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, hs1_rows, hs1_m⟩ :=
    dpChain2_run hcRow hcChain (w:=43) (p:=11) (W0:=43) (cnt:=8) (dst:=0xff4a40) (s:=v0)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u0.pc + signExtend21 2094512#21 = 0x17bc#64; rw [hu0_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x11).trans hu0a_11))
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x12).trans rfl))
      ((jal_getReg_ne (by decide)).trans ((hu0_r .x18).trans rfl)) (by decide) (by decide)
  have hs1_pc':s1.pc = pcH1b + W 4:=jal_ret_eq hs1_pc (by decide) pcH1b hu0_pc (by decide)
  have hs1_2:s1.getReg .x2 = s.getReg .x2 :=
    (hs1_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans (hu0_pres .x2 (by decide)))
  have hr1a:=symRun_reloc ba1Blk rfl (CodeAt.sub hcH1b 1 1 (by decide)) s1 hs1_pc' trivial
  let u1:=ba1Blk.res.st.toState s1 (ba1Blk.res.pc.eval s1 + ((pcH1b + W 4) - 0x1000#64))
  have hu1_pc:u1.pc = pcH1b + W 8:=rel_pc pcH1b 1 1
  have hu1_m : ∀ q, u1.getMem q = s1.getMem q:=SymState.memEq_of_nil rfl s1 _
  have hu1_pres:RegsPreserved [.x15] s1 u1:=SymState.regsPreserved rfl s1 _
  have hf1:fetch im u1 = some (.base (.JAL .x1 1420#21)):=by
    rw [CodeAt.fetch_at hcH1b 2 0x58c000ef#32 rfl u1 hu1_pc]; rfl
  have hj1:=step_jal hf1
  let v1:=(u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1420#21)
  obtain ⟨s2a, hr2, hs2a_pc, hs2a_pres, hs2a_5, hs2a_6, _, hs2a_11, _, _, _, _, hs2a_row, hs2a_m⟩ :=
    dpRowVf_run hcRow (w:=43) (p:=11) (k:=10) (src:=0xff4a40 + 8 * chainStart 43 10)
      (dst:=0xff4a40 + 8 * 1166) (L:=211) (S:=399) (s:=v1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u1.pc + signExtend21 1420#21 = 0x27a0#64; rw [hu1_pc]; decide)
      ((hu1_pres .x10 (by decide)).trans hs1_10)
      ((hu1_pres .x11 (by decide)).trans hs1_11)
      ((hu1_pres .x12 (by decide)).trans hs1_12)
      ((hu1_pres .x13 (by decide)).trans hs1_13)
      ((hu1_pres .x14 (by decide)).trans hs1_14) rfl
      (fun i hi => (hu1_m _).trans (hs1_rows 10 (by decide) i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs2a_pc':s2a.pc = pcH1b + W 12:=jal_ret_eq hs2a_pc (by decide) (pcH1b + W 8) hu1_pc (by decide)
  obtain ⟨s2, hj1j, hs2_pc', hs2_r, hs2_m'⟩:=fall im s2a pcH2b
    (by rw [hs2a_pc']; decide)
  have hs2_11:s2.getReg .x11 = W (0xff4a40 + 8 * 1166 + 8 * 399):=(hs2_r .x11).trans hs2a_11
  have hs2_2:s2.getReg .x2 = s.getReg .x2 :=
    (hs2_r .x2).trans ((hs2a_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu1_pres .x2 (by decide)).trans hs1_2)))
  have hs2_m_s:MemEqOutside [(0xff4a40, 0xff7b28)] s s2 :=
    mem_trans_single (fun q hq => (hs1_m q hq).trans (hu0_m q))
      (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q))) (by decide) (by decide)
  have hs2_dp43:DataAt (dpBytes 43 0 11) 0xff4a40 s2 :=
    dpPack_43_data
      (fun r hr => (hs1_rows r hr).keep (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q)))
        (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (fun i hi => (hs2_m' _).trans (hs2a_row i hi))
  have hs2_row9:HalfRow s2 43 9 9 0xff6228 190 :=
    (hs1_rows 9 (by decide)).keep (fun q hq => (hs2_m' q).trans ((hs2a_m q hq).trans (hu1_m q))) (by decide) (.inl (by decide))
  have hr2a:=symRun_reloc ba2aBlk rfl (by simpa [ba2aCode] using CodeAt.sub hcH2b 0 2 (by decide)) s2 hs2_pc' trivial
  let u2a:=ba2aBlk.res.st.toState s2 (ba2aBlk.res.pc.eval s2 + (pcH2b - 0x1000#64))
  have hu2a_pc:u2a.pc = pcH2b + W 8:=bv_reloc_pc0 pcH2b 8
  have hu2a_m : ∀ q, u2a.getMem q = s2.getMem q:=SymState.memEq_of_nil rfl s2 _
  have hu2a_pres:RegsPreserved [.x10, .x12] s2 u2a:=SymState.regsPreserved rfl s2 _
  obtain ⟨u2b, hj2j, hu2b_pc, hu2b_r, hu2b_m'⟩:=fall im u2a pcEnd3
    (by rw [hu2a_pc]; decide)
  have hr2b:=symRun_reloc ba2bBlk rfl hcEnd3 u2b hu2b_pc trivial
  let u2:=ba2bBlk.res.st.toState u2b (ba2bBlk.res.pc.eval u2b + (pcEnd3 - 0x1000#64))
  have hu2_pc:u2.pc = pcMid:=by
    change (0x1000#64 + 12#64) + (pcEnd3 - 0x1000#64) = pcMid; decide
  have hu2_m : ∀ q, u2.getMem q = s2.getMem q:=fun q => (SymState.memEq_of_nil rfl u2b _ q).trans ((hu2b_m' q).trans (hu2a_m q))
  have hu2_p2b:RegsPreserved [.x13, .x14, .x15] u2b u2:=SymState.regsPreserved rfl u2b _
  have hu2_pres:RegsPreserved [.x10, .x12, .x13, .x14, .x15] s2 u2 :=
    fun r hr => (hu2_p2b r (by intro h; apply hr; simp at h ⊢; tauto)).trans
      ((hu2b_r r).trans (hu2a_pres r (by intro h; apply hr; simp at h ⊢; tauto)))
  have source:u2a.getReg .x10 = W 0xff6228:=by
    change s2.getReg .x6 + 18446744073709549592#64 = _
    rw [hs2_r, hs2a_6 (by decide)]
    decide
  have hf2:fetch im u2 = some (.base (.JAL .x1 1396#21)):=by
    rw [CodeAt.fetch_at hcMid 0 0x574000ef#32 rfl u2 hu2_pc]; rfl
  have hj2:=step_jal hf2
  let v2:=(u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 1396#21)
  obtain ⟨s3, hr3, hs3_pc, hs3_pres, _, _, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, hs3_row, hs3_m⟩ :=
    dpRowVf_run hcRow (w:=43) (p:=9) (k:=9) (src:=0xff6228) (dst:=0xff7b28) (L:=190) (S:=210) (s:=v2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u2.pc + signExtend21 1396#21 = 0x27a0#64; rw [hu2_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu2_p2b .x10 (by decide)).trans ((hu2b_r .x10).trans source)))
      ((jal_getReg_ne (by decide)).trans ((hu2_pres .x11 (by decide)).trans hs2_11))
      ((jal_getReg_ne (by decide)).trans ((hu2_p2b .x12 (by decide)).trans ((hu2b_r .x12).trans rfl)))
      ((jal_getReg_ne (by decide)).trans rfl)
      ((jal_getReg_ne (by decide)).trans rfl)
      ((jal_getReg_ne (by decide)).trans rfl)
      (fun i hi => (hu2_m _).trans (hs2_row9 i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs3_pc':s3.pc = pcMid + W 4:=jal_ret_eq hs3_pc (by decide) pcMid hu2_pc (by decide)
  have hs3_2:s3.getReg .x2 = s.getReg .x2 :=
    (hs3_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu2_pres .x2 (by decide)).trans hs2_2))
  have hr3a:=symRun_reloc ba3Blk rfl (CodeAt.sub hcMid 1 1 (by decide)) s3 hs3_pc' trivial
  let u3:=ba3Blk.res.st.toState s3 (ba3Blk.res.pc.eval s3 + ((pcMid + W 4) - 0x1000#64))
  have hu3_pc:u3.pc = pcMid + W 8:=rel_pc pcMid 1 1
  have hu3_m : ∀ q, u3.getMem q = s3.getMem q:=SymState.memEq_of_nil rfl s3 _
  have hu3_pres:RegsPreserved [.x15] s3 u3:=SymState.regsPreserved rfl s3 _
  have hf3:fetch im u3 = some (.base (.JAL .x1 1388#21)):=by
    rw [CodeAt.fetch_at hcMid 2 0x56c000ef#32 rfl u3 hu3_pc]; rfl
  have hj3:=step_jal hf3
  let v3:=(u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 1388#21)
  obtain ⟨s4, hr4, hs4_pc, hs4_pres, _, _, _, hs4_11, _, _, _, _, hs4_row, hs4_m⟩ :=
    dpRowVf_run hcRow (w:=43) (p:=9) (k:=10) (src:=0xff7b28) (dst:=0xff81b8) (L:=210) (S:=399) (s:=v3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u3.pc + signExtend21 1388#21 = 0x27a0#64; rw [hu3_pc]; decide)
      ((hu3_pres .x10 (by decide)).trans hs3_10)
      ((hu3_pres .x11 (by decide)).trans hs3_11)
      ((hu3_pres .x12 (by decide)).trans hs3_12)
      ((hu3_pres .x13 (by decide)).trans hs3_13)
      ((hu3_pres .x14 (by decide)).trans hs3_14) rfl
      (fun i hi => (hu3_m _).trans (hs3_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs4_pc':s4.pc = pcMid + W 12:=jal_ret_eq hs4_pc (by decide) (pcMid + W 8) hu3_pc (by decide)
  have hs4_2:s4.getReg .x2 = s.getReg .x2 :=
    (hs4_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu3_pres .x2 (by decide)).trans hs3_2))
  have hs4_m_s2:MemEqOutside [(0xff7b28, 0xff8e30)] s2 s4 :=
    mem_trans_single (fun q hq => (hu3_m q).trans ((hs3_m q hq).trans (hu2_m q))) hs4_m (by decide) (by decide)
  have hs4_mid:DataAt DpBoot.middle 0xff7b28 s4 :=
    middle_data (hs3_row.keep (fun q hq => (hs4_m q hq).trans (hu3_m q)) (by decide) (.inl (by decide))) hs4_row
  have hr4a:=symRun_reloc ba4Blk rfl (CodeAt.sub hcMid 3 2 (by decide)) s4 hs4_pc' trivial
  let u4:=ba4Blk.res.st.toState s4 (ba4Blk.res.pc.eval s4 + ((pcMid + W 12) - 0x1000#64))
  have hu4_pc:u4.pc = pcMid + W 20:=rel_pc pcMid 3 2
  have hu4_m : ∀ q, u4.getMem q = s4.getMem q:=SymState.memEq_of_nil rfl s4 _
  have hu4_pres:RegsPreserved [.x12, .x18] s4 u4:=SymState.regsPreserved rfl s4 _
  have hf4:fetch im u4 = some (.base (.JAL .x19 2094460#21)):=by
    rw [CodeAt.fetch_at hcMid 5 0xd7cff9ef#32 rfl u4 hu4_pc]; rfl
  have hj4:=step_jal hf4
  let v4:=(u4.setReg .x19 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2094460#21)
  obtain ⟨s5, hr5, hs5_pc, hs5_pres, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_rows, hs5_m⟩ :=
    dpChain2_run hcRow hcChain (w:=54) (p:=10) (W0:=54) (cnt:=7) (dst:=0xff8e30) (s:=v4)
      (by decide) (by decide) (by decide) (by decide) (fun j hj => by unfold widthAt; rw [if_pos (by omega)])
      (by change u4.pc + signExtend21 2094460#21 = 0x17bc#64; rw [hu4_pc]; decide)
      ((hu4_pres .x11 (by decide)).trans hs4_11) rfl rfl (by decide) (by decide)
  have hs5_pc':s5.pc = pcMid + W 24:=jal_ret_eq hs5_pc (by decide) (pcMid + W 20) hu4_pc (by decide)
  have hs5_2:s5.getReg .x2 = s.getReg .x2 :=
    (hs5_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu4_pres .x2 (by decide)).trans hs4_2))
  obtain ⟨s5j, hj4j, hs5j_pc, hs5j_r, hs5j_m⟩:=fall im s5 pcH1
    (by rw [hs5_pc']; decide)
  have hr5a:=symRun_reloc ba5Blk rfl (by simpa [ba5Code] using CodeAt.sub hcH1 0 1 (by decide)) s5j hs5j_pc trivial
  let u5:=ba5Blk.res.st.toState s5j (ba5Blk.res.pc.eval s5j + (pcH1 - 0x1000#64))
  have hu5_pc:u5.pc = pcH1 + W 4:=bv_reloc_pc0 pcH1 4
  have hu5_m : ∀ q, u5.getMem q = s5.getMem q:=fun q => (SymState.memEq_of_nil rfl s5j _ q).trans (hs5j_m q)
  have hu5_pres:RegsPreserved [.x15] s5 u5:=fun r hr => (SymState.regsPreserved rfl s5j _ r hr).trans (hs5j_r r)
  have hf5:fetch im u5 = some (.base (.JAL .x1 1368#21)):=by
    rw [CodeAt.fetch_at hcH1 1 0x558000ef#32 rfl u5 hu5_pc]; rfl
  have hj5:=step_jal hf5
  let v5:=(u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 1368#21)
  obtain ⟨s6, hr6, hs6_pc, hs6_pres, _, _, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, hs6_row, hs6_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=10) (k:=9) (src:=0xff8e30 + 8 * 961)
      (dst:=0xff8e30 + 8 * 1200) (L:=239) (S:=444) (s:=v5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u5.pc + signExtend21 1368#21 = 0x27a0#64; rw [hu5_pc]; decide)
      ((hu5_pres .x10 (by decide)).trans hs5_10)
      ((hu5_pres .x11 (by decide)).trans hs5_11)
      ((hu5_pres .x12 (by decide)).trans hs5_12)
      ((hu5_pres .x13 (by decide)).trans hs5_13)
      ((hu5_pres .x14 (by decide)).trans hs5_14) rfl
      (fun i hi => (hu5_m _).trans (hs5_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs6_pc':s6.pc = pcH1 + W 8:=jal_ret_eq hs6_pc (by decide) (pcH1 + W 4) hu5_pc (by decide)
  have hs6_2:s6.getReg .x2 = s.getReg .x2 :=
    (hs6_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu5_pres .x2 (by decide)).trans hs5_2))
  have hr6a:=symRun_reloc ba6Blk rfl (CodeAt.sub hcH1 2 1 (by decide)) s6 hs6_pc' trivial
  let u6:=ba6Blk.res.st.toState s6 (ba6Blk.res.pc.eval s6 + ((pcH1 + W 8) - 0x1000#64))
  have hu6_pc:u6.pc = pcH1 + W 12:=rel_pc pcH1 2 1
  have hu6_m : ∀ q, u6.getMem q = s6.getMem q:=SymState.memEq_of_nil rfl s6 _
  have hu6_pres:RegsPreserved [.x12] s6 u6:=SymState.regsPreserved rfl s6 _
  have hf6:fetch im u6 = some (.base (.JAL .x1 1360#21)):=by
    rw [CodeAt.fetch_at hcH1 3 0x550000ef#32 rfl u6 hu6_pc]; rfl
  have hj6:=step_jal hf6
  let v6:=(u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 1360#21)
  obtain ⟨s7, hr7, hs7_pc, hs7_pres, _, _, _, _, hs7_12, _, _, _, hs7_row, hs7_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=10) (k:=10) (src:=0xff8e30 + 8 * 1200)
      (dst:=0xff8e30 + 8 * 1644) (L:=444) (S:=444) (s:=v6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u6.pc + signExtend21 1360#21 = 0x27a0#64; rw [hu6_pc]; decide)
      ((hu6_pres .x10 (by decide)).trans hs6_10)
      ((hu6_pres .x11 (by decide)).trans hs6_11)
      rfl ((hu6_pres .x13 (by decide)).trans hs6_13)
      ((hu6_pres .x14 (by decide)).trans hs6_14)
      ((hu6_pres .x15 (by decide)).trans hs6_15)
      (fun i hi => (hu6_m _).trans (hs6_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs7_pc':s7.pc = pcH1 + W 16:=jal_ret_eq hs7_pc (by decide) (pcH1 + W 12) hu6_pc (by decide)
  have hs7_2:s7.getReg .x2 = s.getReg .x2 :=
    (hs7_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu6_pres .x2 (by decide)).trans hs6_2))
  have hs7_m_s4:MemEqOutside [(0xff8e30, 0xffcf70)] s4 s7 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu5_m q).trans ((hs5_m q hq).trans (hu4_m q)))
      (fun q hq => (hu6_m q).trans (hs6_m q hq)) (by decide) (by decide)) hs7_m (by decide) (by decide)
  have hs7_m_s:MemEqOutside [(0xff4a40, 0xffcf70)] s s7 :=
    mem_trans_single (mem_trans_single hs2_m_s hs4_m_s2 (by decide) (by decide)) hs7_m_s4 (by decide) (by decide)
  have hs7_m_s5:MemEqOutside [(0xffb3b0, 0xffcf70)] s5 s7 :=
    mem_trans_single (fun q hq => (hu6_m q).trans ((hs6_m q hq).trans (hu5_m q))) hs7_m (by decide) (by decide)
  have hs7_dp54:DataAt (dpBytes 54 1 11) 0xff8e30 s7 :=
    dpPack_54_data
      (fun r hr => (hs5_rows r hr).keep hs7_m_s5 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs6_row.keep (fun q hq => (hs7_m q hq).trans (hu6_m q)) (by decide) (.inl (by decide))) hs7_row
  have hs7_tables:DataAt DpBoot.tables 0xff4a40 s7:=by
    unfold DpBoot.tables
    have h43:DataAt (dpBytes 43 0 11) 0xff4a40 s7 :=
      keep_data hs2_dp43 (fun a _ hi => (hs7_m_s4 a (by simp; rw [DpBoot.plain_bytes] at hi; omega)).trans
        (hs4_m_s2 a (by simp; rw [DpBoot.plain_bytes] at hi; omega))) (by rw [DpBoot.plain_bytes]; decide)
    have hmid:DataAt DpBoot.middle 0xff7b28 s7 :=
      keep_data hs4_mid (fun a _ hi => hs7_m_s4 a (by simp; rw [DpBoot.middle_bytes] at hi; omega))
        (by rw [DpBoot.middle_bytes]; decide)
    exact joinData (joinData h43 hmid (by rw [DpBoot.plain_bytes]) (by rw [DpBoot.plain_bytes]))
      hs7_dp54 (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
      (by rw [List.length_append, DpBoot.plain_bytes, DpBoot.middle_bytes])
  have hs7_dp54_r8 : ∀ r ≤ 8, HalfRow s7 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r) :=
    fun r hr => (hs5_rows r (by omega)).keep hs7_m_s5 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide))
  have hr7a:=symRun_reloc ba7Blk rfl (CodeAt.sub hcH1 4 3 (by decide)) s7 hs7_pc' trivial
  let u7:=ba7Blk.res.st.toState s7 (ba7Blk.res.pc.eval s7 + ((pcH1 + W 16) - 0x1000#64))
  have hu7_pc:u7.pc = pcH1 + W 28:=rel_pc pcH1 4 3
  have hu7_m : ∀ q, u7.getMem q = s7.getMem q:=SymState.memEq_of_nil rfl s7 _
  have hu7_pres:RegsPreserved [.x11, .x18] s7 u7:=SymState.regsPreserved rfl s7 _
  have hf7:fetch im u7 = some (.base (.JAL .x19 2094428#21)):=by
    rw [CodeAt.fetch_at hcH1 7 0xd5cff9ef#32 rfl u7 hu7_pc]; rfl
  have hj7:=step_jal hf7
  let v7:=(u7.setReg .x19 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 2094428#21)
  obtain ⟨s8, hr8, hs8_pc, hs8_pres, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, hs8_rows, hs8_m⟩ :=
    dpChain2_run hcRow hcChain (w:=54) (p:=0) (W0:=53) (cnt:=7) (dst:=0xfea4e0) (s:=v7)
      (by decide) (by decide) (by decide) (by decide) (fun j _ => by unfold widthAt; rfl)
      (by change u7.pc + signExtend21 2094428#21 = 0x17bc#64; rw [hu7_pc]; decide)
      rfl ((hu7_pres .x12 (by decide)).trans hs7_12) rfl (by decide) (by decide)
  have hs8_pc':s8.pc = pcH1 + W 32:=jal_ret_eq hs8_pc (by decide) (pcH1 + W 28) hu7_pc (by decide)
  have hs8_2:s8.getReg .x2 = s.getReg .x2 :=
    (hs8_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu7_pres .x2 (by decide)).trans hs7_2))
  have hr8a:=symRun_reloc ba8Blk rfl (CodeAt.sub hcH1 8 1 (by decide)) s8 hs8_pc' trivial
  let u8:=ba8Blk.res.st.toState s8 (ba8Blk.res.pc.eval s8 + ((pcH1 + W 32) - 0x1000#64))
  have hu8_pc:u8.pc = pcH1 + W 36:=rel_pc pcH1 8 1
  have hu8_m : ∀ q, u8.getMem q = s8.getMem q:=SymState.memEq_of_nil rfl s8 _
  have hu8_pres:RegsPreserved [.x15] s8 u8:=SymState.regsPreserved rfl s8 _
  have hf8:fetch im u8 = some (.base (.JAL .x1 1336#21)):=by
    rw [CodeAt.fetch_at hcH1 9 0x538000ef#32 rfl u8 hu8_pc]; rfl
  have hj8:=step_jal hf8
  let v8:=(u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 1336#21)
  obtain ⟨s9, hr9, hs9_pc, hs9_pres, _, _, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, hs9_row, hs9_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=0) (k:=9) (src:=0xfea4e0 + 8 * 945)
      (dst:=0xfea4e0 + 8 * 1180) (L:=235) (S:=439) (s:=v8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u8.pc + signExtend21 1336#21 = 0x27a0#64; rw [hu8_pc]; decide)
      ((hu8_pres .x10 (by decide)).trans hs8_10)
      ((hu8_pres .x11 (by decide)).trans hs8_11)
      ((hu8_pres .x12 (by decide)).trans hs8_12)
      ((hu8_pres .x13 (by decide)).trans hs8_13)
      ((hu8_pres .x14 (by decide)).trans hs8_14) rfl
      (fun i hi => (hu8_m _).trans (hs8_rows 9 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs9_pc':s9.pc = pcH1 + W 40:=jal_ret_eq hs9_pc (by decide) (pcH1 + W 36) hu8_pc (by decide)
  have hs9_2:s9.getReg .x2 = s.getReg .x2 :=
    (hs9_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu8_pres .x2 (by decide)).trans hs8_2))
  obtain ⟨s9j, hj8j, hs9j_pc, hs9j_r, hs9j_m⟩:=fall im s9 pcH4
    (by rw [hs9_pc']; decide)
  have hr9a:=symRun_reloc ba9Blk rfl (by simpa [ba9Code] using CodeAt.sub hcH4 0 1 (by decide)) s9j hs9j_pc trivial
  let u9:=ba9Blk.res.st.toState s9j (ba9Blk.res.pc.eval s9j + (pcH4 - 0x1000#64))
  have hu9_pc:u9.pc = pcH4 + W 4:=bv_reloc_pc0 pcH4 4
  have hu9_m : ∀ q, u9.getMem q = s9.getMem q:=fun q => (SymState.memEq_of_nil rfl s9j _ q).trans (hs9j_m q)
  have hu9_pres:RegsPreserved [.x15] s9 u9:=fun r hr => (SymState.regsPreserved rfl s9j _ r hr).trans (hs9j_r r)
  have hf9:fetch im u9 = some (.base (.JAL .x1 1328#21)):=by
    rw [CodeAt.fetch_at hcH4 1 0x530000ef#32 rfl u9 hu9_pc]; rfl
  have hj9:=step_jal hf9
  let v9:=(u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 1328#21)
  obtain ⟨s10, hr10, hs10_pc, hs10_pres, _, _, _, hs10_11, hs10_12, _, _, _, hs10_row, hs10_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=0) (k:=10) (src:=0xfea4e0 + 8 * 1180)
      (dst:=0xfea4e0 + 8 * 1619) (L:=439) (S:=449) (s:=v9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u9.pc + signExtend21 1328#21 = 0x27a0#64; rw [hu9_pc]; decide)
      ((hu9_pres .x10 (by decide)).trans hs9_10)
      ((hu9_pres .x11 (by decide)).trans hs9_11)
      ((hu9_pres .x12 (by decide)).trans hs9_12)
      ((hu9_pres .x13 (by decide)).trans hs9_13)
      ((hu9_pres .x14 (by decide)).trans hs9_14) rfl
      (fun i hi => (hu9_m _).trans (hs9_row i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs10_pc':s10.pc = pcH4 + W 8:=jal_ret_eq hs10_pc (by decide) (pcH4 + W 4) hu9_pc (by decide)
  have hs10_2:s10.getReg .x2 = s.getReg .x2 :=
    (hs10_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu9_pres .x2 (by decide)).trans hs9_2))
  have hs10_m_s7:MemEqOutside [(0xfea4e0, 0xfee580)] s7 s10 :=
    mem_trans_single (mem_trans_single (fun q hq => (hu8_m q).trans ((hs8_m q hq).trans (hu7_m q)))
      (fun q hq => (hu9_m q).trans (hs9_m q hq)) (by decide) (by decide)) hs10_m (by decide) (by decide)
  have hs10_m_s8:MemEqOutside [(0xfec9c0, 0xfee580)] s8 s10 :=
    mem_trans_single (fun q hq => (hu9_m q).trans ((hs9_m q hq).trans (hu8_m q))) hs10_m (by decide) (by decide)
  have hs10_spec0:DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 s10 :=
    dataAt_pd_spec0
      (fun r hr => (hs8_rows r hr).keep hs10_m_s8 (by interval_cases r <;> decide) (.inl (by interval_cases r <;> decide)))
      (hs9_row.keep (fun q hq => (hs10_m q hq).trans (hu9_m q)) (by decide) (.inl (by decide))) hs10_row
  obtain ⟨s10j, hj9j, hs10j_pc, hs10j_r, hs10j_m⟩:=fall im s10 pcTB
    (by rw [hs10_pc']; decide)
  have hr10a:=symRun_reloc ba10Blk rfl (by simpa [ba10Code] using CodeAt.sub hcTB 0 3 (by decide)) s10j hs10j_pc trivial
  let u10a:=ba10Blk.res.st.toState s10j (ba10Blk.res.pc.eval s10j + (pcTB - 0x1000#64))
  have hu10a_pc:u10a.pc = pcTB + W 12:=bv_reloc_pc0 pcTB 12
  have hu10a_m : ∀ q, u10a.getMem q = s10.getMem q:=fun q => (SymState.memEq_of_nil rfl s10j _ q).trans (hs10j_m q)
  have hu10a_pres:RegsPreserved [.x5, .x10] s10 u10a:=fun r hr => (SymState.regsPreserved rfl s10j _ r hr).trans (hs10j_r r)
  obtain ⟨u10, hj10j, hu10_pc, hu10_r, hu10_m'⟩:=fall im u10a pcH2
    (by rw [hu10a_pc]; decide)
  have hu10_m : ∀ q, u10.getMem q = s10.getMem q:=fun q => (hu10_m' q).trans (hu10a_m q)
  have hu10_pres:RegsPreserved [.x5, .x10] s10 u10:=fun r hr => (hu10_r r).trans (hu10a_pres r hr)
  have hf10:fetch im u10 = some (.base (.JAL .x1 2096912#21)):=by
    rw [CodeAt.fetch_at hcH2 0 0xf11ff0ef#32 rfl u10 hu10_pc]; rfl
  have hj10:=step_jal hf10
  let v10:=(u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 2096912#21)
  obtain ⟨s11, hr11, hs11_pc, hs11_pres, hs11_11, hs11_cp, hs11_m⟩ :=
    copyWords_run hcCopy (src:=0xff8e30) (dst:=0xfee580) (n:=961) (s:=v10)
      (by change u10.pc + signExtend21 2096912#21 = 0x2190#64; rw [hu10_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu10_r .x10).trans rfl))
      ((jal_getReg_ne (by decide)).trans ((hu10_pres .x11 (by decide)).trans hs10_11))
      ((jal_getReg_ne (by decide)).trans ((hu10_r .x5).trans rfl)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hs11_pc':s11.pc = pcH2 + W 4:=jal_ret_eq hs11_pc (by decide) pcH2 hu10_pc (by decide)
  have hs11_2:s11.getReg .x2 = s.getReg .x2 :=
    (hs11_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu10_pres .x2 (by decide)).trans hs10_2))
  have hs11_12:s11.getReg .x12 = W (widthAt 54 8 8 - 1) :=
    (hs11_pres .x12 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu10_pres .x12 (by decide)).trans hs10_12))
  have hs11_p8_rows : ∀ r ≤ 8, HalfRow s11 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r):=by
    intro r hr i hi
    have hidx:chainStart 54 r + i < 961:=by
      have:chainStart 54 r + chainSpan 54 r ≤ 961:=by interval_cases r <;> decide
      omega
    have hread:=hs11_cp (chainStart 54 r + i) hidx
    rw [show 0xfee580 + 8 * (chainStart 54 r + i) = 0xfee580 + 8 * chainStart 54 r + 8 * i by omega,
      show 0xff8e30 + 8 * (chainStart 54 r + i) = 0xff8e30 + 8 * chainStart 54 r + 8 * i by omega] at hread
    rw [hread, jal_getMem, hu10_m, read_away hs10_m_s7 (by omega) (.inr (by omega)), ← count_54_eq hr]
    exact hs7_dp54_r8 r hr i hi
  have hs11_spec1a:DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 s11 :=
    dataAt_pd_spec1a hs11_p8_rows
  have hr11a:=symRun_reloc ba11Blk rfl (CodeAt.sub hcH2 1 4 (by decide)) s11 hs11_pc' trivial
  let u11:=ba11Blk.res.st.toState s11 (ba11Blk.res.pc.eval s11 + ((pcH2 + W 4) - 0x1000#64))
  have hu11_pc:u11.pc = pcH2 + W 20:=rel_pc pcH2 1 4
  have hu11_m : ∀ q, u11.getMem q = s11.getMem q:=SymState.memEq_of_nil rfl s11 _
  have hu11_pres:RegsPreserved [.x10, .x13, .x14, .x15] s11 u11:=SymState.regsPreserved rfl s11 _
  have hu11_10:u11.getReg .x10 = W 0xfefce0:=by
    simp only [u11, SymState.toState_getReg, ba11Blk.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hf11:fetch im u11 = some (.base (.JAL .x1 1292#21)):=by
    rw [CodeAt.fetch_at hcH2 5 0x50c000ef#32 rfl u11 hu11_pc]; rfl
  have hj11:=step_jal hf11
  let v11:=(u11.setReg .x1 (u11.pc + 4#64)).setPC (u11.pc + signExtend21 1292#21)
  obtain ⟨s12, hr12, hs12_pc, hs12_pres, _, _, hs12_10, hs12_11, hs12_12, hs12_13, hs12_14, _, hs12_row, hs12_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=8) (k:=8) (src:=0xfefce0) (dst:=0xff0388) (L:=213) (S:=396) (s:=v11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u11.pc + signExtend21 1292#21 = 0x27a0#64; rw [hu11_pc]; decide)
      hu11_10 ((hu11_pres .x11 (by decide)).trans hs11_11)
      ((hu11_pres .x12 (by decide)).trans hs11_12) rfl rfl rfl
      (fun i hi => (hu11_m _).trans (hs11_p8_rows 8 le_rfl i hi))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs12_pc':s12.pc = pcH2 + W 24:=jal_ret_eq hs12_pc (by decide) (pcH2 + W 20) hu11_pc (by decide)
  have hs12_2:s12.getReg .x2 = s.getReg .x2 :=
    (hs12_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu11_pres .x2 (by decide)).trans hs11_2))
  have hr12a:=symRun_reloc ba12Blk rfl (CodeAt.sub hcH2 6 1 (by decide)) s12 hs12_pc' trivial
  let u12a:=ba12Blk.res.st.toState s12 (ba12Blk.res.pc.eval s12 + ((pcH2 + W 24) - 0x1000#64))
  have hu12a_pc:u12a.pc = pcH2 + W 28:=rel_pc pcH2 6 1
  have hu12a_m : ∀ q, u12a.getMem q = s12.getMem q:=SymState.memEq_of_nil rfl s12 _
  have hu12a_pres:RegsPreserved [.x5] s12 u12a:=SymState.regsPreserved rfl s12 _
  let u12:=u12a
  have hj12j:=Steps.refl (image:=im) u12a
  have hu12_pc:u12.pc = 0x229c#64:=hu12a_pc
  have hu12_m:=hu12a_m
  have hu12_pres:=hu12a_pres
  have hu12_5:u12.getReg .x5 = W 239:=rfl
  have hf12:fetch im u12 = some (.base (.JAL .x1 2096884#21)):=by
    rw [CodeAt.fetch_at hcT 0 0xef5ff0ef#32 rfl u12 (hu12_pc.trans (by decide))]; rfl
  have hj12:=step_jal hf12
  let v12:=(u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 2096884#21)
  obtain ⟨s13, hr13, hs13_pc, hs13_pres, hs13_11, hs13_cp, hs13_m⟩ :=
    copyWords_run hcCopy (src:=0xff0388) (dst:=0xff0fe8) (n:=239) (s:=v12)
      (by change u12.pc + signExtend21 2096884#21 = 0x2190#64; rw [hu12_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu12_pres .x10 (by decide)).trans hs12_10))
      ((jal_getReg_ne (by decide)).trans ((hu12_pres .x11 (by decide)).trans hs12_11))
      ((jal_getReg_ne (by decide)).trans hu12_5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs13_pc':s13.pc = 0x229c#64 + W 4 :=
    by rw [hs13_pc, jal_getReg_eq (by decide), hu12_pc]; decide
  have hs13_2:s13.getReg .x2 = s.getReg .x2 :=
    (hs13_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x2 (by decide)).trans hs12_2))
  have hs13_10:s13.getReg .x10 = W 0xff0388 :=
    (hs13_pres .x10 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x10 (by decide)).trans hs12_10))
  have hs13_12:s13.getReg .x12 = W (widthAt 54 8 9 - 1) :=
    (hs13_pres .x12 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x12 (by decide)).trans hs12_12))
  have hs13_13:s13.getReg .x13 = W 395 :=
    (hs13_pres .x13 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x13 (by decide)).trans hs12_13))
  have hs13_14:s13.getReg .x14 = W 474 :=
    (hs13_pres .x14 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu12_pres .x14 (by decide)).trans hs12_14))
  have hs13_row9b:HalfRow s13 54 8 9 0xff0fe8 239:=fun i hi =>
    (hs13_cp i hi).trans (jal_getMem.trans ((hu12_m _).trans (hs12_row i (by omega))))
  have hr13a:=symRun_reloc ba13Blk rfl (CodeAt.sub hcT 1 1 (by decide)) s13 hs13_pc' trivial
  let u13:=ba13Blk.res.st.toState s13 (ba13Blk.res.pc.eval s13 + ((0x229c#64 + W 4) - 0x1000#64))
  have hu13_pc:u13.pc = 0x229c#64 + W 8:=rel_pc 0x229c#64 1 1
  have hu13_m : ∀ q, u13.getMem q = s13.getMem q:=SymState.memEq_of_nil rfl s13 _
  have hu13_pres:RegsPreserved [.x15] s13 u13:=SymState.regsPreserved rfl s13 _
  have hu13_15:u13.getReg .x15 = W 448:=rfl
  have hf13:fetch im u13 = some (.base (.JAL .x1 1276#21)):=by
    rw [CodeAt.fetch_at hcT 2 0x4fc000ef#32 rfl u13 hu13_pc]; rfl
  have hj13:=step_jal hf13
  let v13:=(u13.setReg .x1 (u13.pc + 4#64)).setPC (u13.pc + signExtend21 1276#21)
  obtain ⟨s14, hr14, hs14_pc, hs14_pres, _, _, _, hs14_11, _, _, _, _, hs14_row, hs14_m⟩ :=
    dpRowVf_run hcRow (w:=54) (p:=8) (k:=9) (src:=0xff0388) (dst:=0xff1760) (L:=396) (S:=449) (s:=v13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change u13.pc + signExtend21 1276#21 = 0x27a0#64; rw [hu13_pc]; decide)
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x10 (by decide)).trans hs13_10))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x11 (by decide)).trans hs13_11))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x12 (by decide)).trans hs13_12))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x13 (by decide)).trans hs13_13))
      ((jal_getReg_ne (by decide)).trans ((hu13_pres .x14 (by decide)).trans hs13_14))
      ((jal_getReg_ne (by decide)).trans hu13_15)
      (fun i hi => jal_getMem.trans ((hu13_m _).trans ((read_away hs13_m (by omega) (.inl (by omega))).trans (jal_getMem.trans ((hu12_m _).trans (hs12_row i hi))))))
      (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  have hs14_pc':s14.pc = 0x229c#64 + W 12 :=
    by rw [hs14_pc, jal_getReg_eq (by decide), hu13_pc]; decide
  have hs14_2:s14.getReg .x2 = s.getReg .x2 :=
    (hs14_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans ((hu13_pres .x2 (by decide)).trans hs13_2))
  have hr14a:=symRun_reloc ba14Blk rfl (CodeAt.sub hcT 3 2 (by decide)) s14 hs14_pc' trivial
  let u14:=ba14Blk.res.st.toState s14 (ba14Blk.res.pc.eval s14 + ((0x229c#64 + W 12) - 0x1000#64))
  have hu14_pc:u14.pc = 0x229c#64 + W 20:=rel_pc 0x229c#64 3 2
  have hu14_m : ∀ q, u14.getMem q = s14.getMem q:=SymState.memEq_of_nil rfl s14 _
  have hu14_pres:RegsPreserved [.x5, .x10] s14 u14:=SymState.regsPreserved rfl s14 _
  have hu14_10:u14.getReg .x10 = W 0xfffcd0:=by
    simp only [u14, SymState.toState_getReg, ba14Blk.res, RegFile.get, E.eval, BinOp.eval, hs14_2, h2]; decide
  have hu14_5:u14.getReg .x5 = W 6:=rfl
  obtain ⟨t, hrRet, ht_pc, ht_r, ht_m⟩:=fall im u14 0x22b0#64
    (by rw [hu14_pc]; decide)
  have hs13_m':MemEqOutside [(0xff0fe8, 0xff0fe8 + 8 * 239)] s12 s13 :=
    fun q hq => (hs13_m q hq).trans (jal_getMem.trans (hu12_m q))
  have hs14_m':MemEqOutside [(0xff1760, 0xff1760 + 8 * 449)] s13 t :=
    fun q hq => (ht_m q).trans ((hu14_m q).trans ((hs14_m q hq).trans (jal_getMem.trans (hu13_m q))))
  have hm_pd:MemEqOutside [(0xfea4e0, 0xff2568)] s7 t:=by
    have m1:MemEqOutside [(0xfea4e0, 0xff0388)] s7 s11 :=
      mem_trans_single hs10_m_s7 (fun q hq => (hs11_m q hq).trans (hu10_m q)) (by decide) (by decide)
    have m2:MemEqOutside [(0xff0388, 0xff1760)] s11 s13 :=
      mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide)
    exact mem_trans_single (mem_trans_single m1 m2 (by decide) (by decide)) hs14_m' (by decide) (by decide)
  have hm_s10_t:MemEqOutside [(0xfee580, 0xff2568)] s10 t :=
    mem_trans_single (fun q hq => (hs11_m q hq).trans (hu10_m q))
      (mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide))
        hs14_m' (by decide) (by decide)) (by decide) (by decide)
  have hm_s11_t:MemEqOutside [(0xff0388, 0xff2568)] s11 t :=
    mem_trans_single (mem_trans_single (fun q hq => (hs12_m q hq).trans (hu11_m q)) hs13_m' (by decide) (by decide))
      hs14_m' (by decide) (by decide)
  have hm_s12_t:MemEqOutside [(0xff0fe8, 0xff2568)] s12 t :=
    mem_trans_single hs13_m' hs14_m' (by decide) (by decide)
  have ht_tables:DataAt DpBoot.tables 0xff4a40 t :=
    keep_data hs7_tables (fun a _ hi => hm_pd a (by rw [DpBoot.table_bytes] at hi; simp; omega)) (by rw [DpBoot.table_bytes]; decide)
  have ht_block:DataAt PairedDisk.block 0xfea4e0 t:=by
    rw [pd_spec_split]
    have hlen0:((PairedDisk.spec.take 12).flatMap PairedDisk.chunk).length = 16544:=by rw [PairedDisk.chunk_len]; decide
    have hlen1a:(((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk).length = 7688:=by rw [PairedDisk.chunk_len]; decide
    have hlen9a:(PairedDisk.chunk (8, 9, 396)).length = 3168:=by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have hlen9b:(PairedDisk.chunk (8, 9, 239)).length = 1912:=by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have h0:DataAt ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t :=
      keep_data hs10_spec0 (fun a _ hi => hm_s10_t a (by simp; rw [hlen0] at hi; omega))
        (by rw [hlen0]; decide)
    have h1a:DataAt (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t :=
      keep_data hs11_spec1a (fun a _ hi => hm_s11_t a (by simp; rw [hlen1a] at hi; omega))
        (by rw [hlen1a]; decide)
    have h9a:DataAt (PairedDisk.chunk (8, 9, 396)) 0xff0388 t :=
      dataAt_pd_chunk (hs12_row.keep hm_s12_t (by decide) (.inl (by decide))) (by intro x hx h4; omega) (by intro x hx; change x ≤ 476; omega)
    have h9b:DataAt (PairedDisk.chunk (8, 9, 239)) 0xff0fe8 t :=
      dataAt_pd_chunk (hs13_row9b.keep hs14_m' (by decide) (.inl (by decide))) (by intro x hx h4; omega) (by intro x hx; change x ≤ 476; omega)
    have h10:DataAt (PairedDisk.chunk (8, 10, 449)) 0xff1760 t :=
      dataAt_pd_chunk (fun i hi => (ht_m _).trans ((hu14_m _).trans (hs14_row i hi)))
        (by intro x hx h4; change 528 - x < 444; omega) (by intro x hx; change x ≤ 528; omega)
    have j1:=joinData h0 h1a (by rw [hlen0]) (by rw [hlen0])
    have j2:=joinData j1 h9a (by rw [List.length_append, hlen0, hlen1a]) (by rw [List.length_append, hlen0, hlen1a])
    have j3:=joinData j2 h9b (by rw [List.length_append, List.length_append, hlen0, hlen1a, hlen9a])
      (by rw [List.length_append, List.length_append, hlen0, hlen1a, hlen9a])
    exact joinData j3 h10 (by rw [List.length_append, List.length_append, List.length_append, hlen0, hlen1a, hlen9a, hlen9b])
      (by rw [List.length_append, List.length_append, List.length_append, hlen0, hlen1a, hlen9a, hlen9b])
  have hsteps:Steps im s 65884 65884 t:=by
    have hchain:=hr0 |>.trans hj0j |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2 |>.trans hj1j
      |>.trans hr2a |>.trans hj2j |>.trans hr2b |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
      |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hj4j |>.trans hr5a |>.trans hj5 |>.trans hr6
      |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hr7a |>.trans hj7 |>.trans hr8 |>.trans hr8a
      |>.trans hj8 |>.trans hr9 |>.trans hj8j |>.trans hr9a |>.trans hj9 |>.trans hr10 |>.trans hj9j
      |>.trans hr10a |>.trans hj10j |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12
      |>.trans hr12a |>.trans hj12j |>.trans hj12 |>.trans hr13 |>.trans hr13a |>.trans hj13 |>.trans hr14
      |>.trans hr14a |>.trans hrRet
    exact Steps.of_eq hchain
      (by unfold dpChainCost dpRowVfCost dpVfP2Cost chainSpan; decide)
      (by unfold dpChainCost dpRowVfCost dpVfP2Cost chainSpan; decide)
  exact ⟨t, hsteps, ht_pc, (ht_r .x2).trans ((hu14_pres .x2 (by decide)).trans hs14_2),
    (ht_r .x10).trans hu14_10,
    (ht_r .x11).trans ((hu14_pres .x11 (by decide)).trans hs14_11),
    (ht_r .x5).trans hu14_5,
    ht_tables, ht_block, mem_trans_two hs7_m_s hm_pd⟩
/-! ### 7. Shared `foldGlue` + `vfMain` + `verifyBoot_core` -/
private theorem fold_bytes_eq :
    DpBoot.folds = paddedFoldTable (Survive.Fold91.row91 1) ++ paddedFoldTable (Survive.Fold91.row91 0):=by
  have h0:dataSections.getD 0 (0, []) = (RO_FOLD_ODD, paddedFoldTable (Survive.Fold91.row91 1)) :=
    Survive.foldTable_link 1
  have h1:dataSections.getD 1 (0, []) = (RO_FOLD_EVEN, paddedFoldTable (Survive.Fold91.row91 0)) :=
    Survive.foldTable_link 0
  unfold DpBoot.folds
  have ht:dataSections.take 2 = [dataSections.getD 0 (0, []), dataSections.getD 1 (0, [])]:=rfl
  rw [ht, h0, h1]
  simp
private theorem descOdd_halves2 : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((vsgAndTail2.drop (8 * ((352 + i) / 4))).take 8)) ((352 + i) % 4)).toNat =
      FoldGen.descOdd.getD i 0:=by decide +kernel
private theorem descEven_halves2 : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((vsgAndTail2.drop (8 * ((361 + i) / 4))).take 8)) ((361 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0:=by decide +kernel
private theorem vfDisk_slices2 {s:MachineState} (h:DataAt vfDiskPacked2 0xfffcb0 s) :
    DataAt PairedDisk.metadata 0xfffcb0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfffcd0 s ∧
    DataAt vsgAndTail2 0xfffd00 s:=by
  have lmeta:PairedDisk.metadata.length = 32:=rfl
  have llit  : PairedDisk.literals.length = 32:=rfl
  have lcon  : PairedDisk.constants.length = 16:=rfl
  have h1:vfDiskPacked2 = PairedDisk.metadata ++ ((PairedDisk.literals ++ PairedDisk.constants) ++
      vsgAndTail2):=by
    simp only [vfDiskPacked2, List.append_assoc]
  rw [h1] at h
  obtain ⟨hmeta, r1⟩:=DpBoot.split_data (b:=0xfffcd0) h (by rw [lmeta]) (by rw [lmeta])
  obtain ⟨hlc, hsg⟩:=DpBoot.split_data (b:=0xfffd00) r1 (by rw [List.length_append, llit, lcon]) (by rw [List.length_append, llit, lcon])
  exact ⟨hmeta, hlc, hsg⟩
private theorem dataAt_zeros {s:MachineState} {base n:Nat}
    (h8:n % 8 = 0) (hz : ∀ i, 8 * i < n → s.getMem (W (base + 8 * i)) = 0#64) :
    DataAt (List.replicate n (0#8)) base s:=by
  intro i hi
  rw [List.length_replicate] at hi
  have htake:((List.replicate n (0#8)).drop (8 * i)).take 8 = List.replicate 8 (0#8):=by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  rw [htake, show bytesToWordLE (List.replicate 8 (0#8)) = 0#64 from rfl]
  exact hz i hi
private theorem dataAt_copy_eq {s t:MachineState} {xs:List Byte} {src dst:Nat}
    (hsrc:DataAt xs src s) (h8:xs.length % 8 = 0)
    (hcp : ∀ i < xs.length / 8, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) :
    DataAt xs dst t:=by
  intro i hi
  exact (hcp i (by omega)).trans (hsrc i hi)
private theorem wrote_mem_outside {s t:MachineState} {base:Nat} {cs:List Nat}
    (hw:FoldGen.Wrote s t base cs) (hb8:base % 8 = 0) :
    MemEqOutside [(base, base + 8 * ((4 * cs.length + 7) / 8))] s t:=by
  intro q hq
  simp only [List.forall_mem_singleton] at hq
  exact hw.keys q (by rcases hq with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
private theorem fold_odd_len:(paddedFoldTable (Survive.Fold91.row91 1)).length = 1552:=by
  rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length,
    FoldGen.tabCells_length _ _ _ (by decide)]; rfl
private theorem pd_meta_len:PairedDisk.metadata.length = 32:=rfl
private theorem pd_lc_len:(PairedDisk.literals ++ PairedDisk.constants).length = 48:=rfl
private theorem fold_odd_dataV {s t:MachineState}
    (hw:FoldGen.Wrote s t 0xff3c90 (FoldGen.descOdd.flatMap (FoldGen.rowCells 7 43)))
    (hz:s.getMem (W 0xff4298) = 0#64) :
    DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 t:=by
  rw [← FoldGen.tabWords_odd1]
  apply FoldGen.dataAt_of_cells (hb:=by decide)
    (hz:=by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  intro g hg
  have hlen:(FoldGen.descOdd.flatMap (FoldGen.rowCells 7 43)).length = 387:=by
    rw [FoldGenVf.rows_length 7 43 _ (by decide)]; rfl
  rw [FoldGen.tabCells, List.length_append, hlen, List.length_singleton] at hg
  by_cases hg387:g < 387
  · rw [FoldGen.tabCells, List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
      List.getElem_append_left (by rw [hlen]; exact hg387)]
    simpa only [List.getD_eq_getElem _ _ (by rw [hlen]; exact hg387)] using hw.cells g (by rw [hlen]; exact hg387)
  · obtain rfl:g = 387:=by omega
    have hrhs:(FoldGen.tabCells 7 43 FoldGen.descOdd).getD 387 0 = 0:=by
      rw [FoldGen.tabCells, List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; decide),
        List.getElem_append_right (by rw [hlen]; try decide)]
      simp [hlen]
    rw [hrhs]
    change FoldGen.w32 t 0xff429c = 0
    have hout:=hw.out 0xff429c (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))
    rw [hout]
    unfold FoldGen.w32 MachineState.getWord32
    have ha:alignToDword (W 0xff429c) = W 0xff4298:=by decide
    change (extractWord32 (s.getMem (alignToDword (W 0xff429c))) _).toNat = 0
    rw [ha, hz]; rfl
private theorem fold_even_dataV {s t:MachineState}
    (hw:FoldGen.Wrote s t 0xff42a0 (FoldGen.descEven.flatMap (FoldGen.rowCells 6 54)))
    (hz:s.getMem (W 0xff4a38) = 0#64) :
    DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 t:=by
  rw [← FoldGen.tabWords_even]
  apply FoldGen.dataAt_of_cells (hb:=by decide)
    (hz:=by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; decide)
  intro g hg
  have hlen:(FoldGen.descEven.flatMap (FoldGen.rowCells 6 54)).length = 486:=by
    rw [FoldGenVf.rows_length 6 54 _ (by decide)]; rfl
  have htc:(FoldGen.tabCells 6 54 FoldGen.descEven).length = 487:=by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  rw [List.length_append, htc, List.length_singleton] at hg
  by_cases hg486:g < 486
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; omega),
      List.getElem_append_left (by rw [htc]; omega)]
    simpa only [FoldGen.tabCells, List.getElem_append_left (by rw [hlen]; exact hg486),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hg486)] using hw.cells g (by rw [hlen]; exact hg486)
  · have hrhs:(FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD g 0 = 0:=by
      rcases (show g = 486 ∨ g = 487 by omega) with rfl | rfl
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; decide),
          List.getElem_append_left (by rw [htc]; decide)]
        simp only [FoldGen.tabCells, List.getElem_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem_singleton]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, htc]; decide),
          List.getElem_append_right (by rw [htc])]
        simp [htc]
    rw [hrhs]
    rcases (show g = 486 ∨ g = 487 by omega) with rfl | rfl
    · change FoldGen.w32 t 0xff4a38 = 0
      rw [hw.out 0xff4a38 (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))]
      unfold FoldGen.w32 MachineState.getWord32
      have ha:alignToDword (W 0xff4a38) = W 0xff4a38:=by decide
      change (extractWord32 (s.getMem (alignToDword (W 0xff4a38))) _).toNat = 0
      rw [ha, hz]; rfl
    · change FoldGen.w32 t 0xff4a3c = 0
      rw [hw.out 0xff4a3c (by decide) (by decide) (Or.inr (by rw [hlen]; try decide))]
      unfold FoldGen.w32 MachineState.getWord32
      have ha:alignToDword (W 0xff4a3c) = W 0xff4a38:=by decide
      change (extractWord32 (s.getMem (alignToDword (W 0xff4a3c))) _).toNat = 0
      rw [ha, hz]; rfl
private theorem vfLow_eq :
    verifyData.take 47904 =
      (DpBoot.folds ++ DpBoot.tables) ++ (RankBoot.masks ++ RankBoot.ranks):=by
  rw [DpBoot.original, RankBoot.orig]
  rw [← List.append_assoc RankBoot.masks RankBoot.ranks, ← List.append_assoc]
  have hl:((DpBoot.folds ++ DpBoot.tables) ++ (RankBoot.masks ++ RankBoot.ranks)).length = 47904:=by
    rw [List.length_append, List.length_append, List.length_append,
        DpBoot.folds_len, DpBoot.table_bytes, RankBoot.masks_len, RankBoot.ranks_len]
  rw [← hl, List.take_left]
private abbrev fg0Code2:List (BitVec 32):=vfFoldGlueCode2.take 7
private abbrev fg1Code2:List (BitVec 32):=(vfFoldGlueCode2.drop 8).take 3
private abbrev vm1Code2:List (BitVec 32):=(vfMainCode2.drop 1).take 6
private abbrev vm2Code2:List (BitVec 32):=(vfMainCode2.drop 7).take 3
shrincs_block fg0Blk2    := symRun {} fg0Code2    0x21d0#64 7
shrincs_block fg1Blk2    := symRun {} fg1Code2    0x21f0#64 3
shrincs_block vm1Blk2    := symRun {} vm1Code2    0x22b4#64 6
shrincs_block vm2Blk2    := symRun {} vm2Code2    0x22cc#64 3
shrincs_block vfExitBlk2:=symRun {} vfExitCode2 0x2448#64 2
theorem verifyBoot_core2 {im:Image} (safe:im.code.all (Survive.safeRegWord .x3 0x1000) = true)
    (hcFG:CodeAt im 0x21d0#64 vfFoldGlueCode2)
    (hcFT:CodeAt im 0x2128#64 FoldGenVf.tabCodeV)
    (hcVM:CodeAt im 0x22b0#64 vfMainCode2)
    (hcCopy:CodeAt im 0x2190#64 copyWordsCode)
    (hcRow:CodeAt im 0x27a0#64 dpRowVf)
    (hcChain:CodeAt im 0x17bc#64 dpChainCode2)
    (hcTB:CodeAt im 0x2274#64 buildAllDpTailBlock)
    (hcEnd3:CodeAt im 0x2220#64 bdpEnd3)
    (hcMid:CodeAt im 0x222c#64 buildAllDpMid)
    (hcH0:CodeAt im 0x2200#64 bdpH0)
    (hcH1b:CodeAt im 0x220c#64 bdpH1)
    (hcH2b:CodeAt im 0x2218#64 bdpH2)
    (hcH1:CodeAt im 0x2244#64 buildAllDpH1)
    (hcH4:CodeAt im 0x226c#64 buildAllDpH4)
    (hcH2:CodeAt im 0x2280#64 buildAllDpH2)
    (hcT:CodeAt im 0x229c#64 buildAllDpTail2)
    (hcVsg:CodeAt im 0x22dc#64 RankVf.vsgCode)
    (hcEa:CodeAt im 0x23dc#64 RankVf.CwGen.vend)
    (hcLa:CodeAt im 0x23f0#64 RankVf.Tail.vlateCode)
    (hcEX:CodeAt im 0x2448#64 vfExitCode2)
    {s:MachineState} (hpc:s.pc = 0x21d0#64) (hsp:s.getReg .x2 = W 0xfffcb0)
    (x3:s.getReg .x3 = 0x1000#64)
    (hdisk:DataAt vfDiskPacked2 0xfffcb0 s)
    (hzero : ∀ a:Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfffc40 → s.getMem a = 0#64) :
    ∃ t, Steps im s 106910 109475 t ∧ t.pc = 0x2450#64 ∧
      t.getReg .x1 = 0x1010#64 ∧ t.getReg .x2 = W 0xfa0000 ∧
      VfRodataAt t ∧ DataAt PairedDisk.pool 0xfe9cc0 t ∧
      MemEqOutside [(0xfe9cc0, 0x1000000)] s t:=by
  have hm:=mem24
  obtain ⟨hmeta, hlc, hsg⟩:=vfDisk_slices2 hdisk
  obtain ⟨hpairPkt, hvsgTail⟩:=DpBoot.split_data (b:=0xfffd40) hsg (by decide +kernel) (by decide +kernel)
  let u0:=s
  have hu0_m : ∀ q, u0.getMem q = s.getMem q:=fun _ => rfl
  have hu0_2:u0.getReg .x2 = W 0xfffcb0:=hsp
  have hrFG0:=symRun_sound fg0Blk2 (code_slice hcFG 0 7 (by decide) (by decide) (by decide)) u0 hpc trivial
  let u1:=fg0Blk2.res.toState u0
  have hu1_m : ∀ q, u1.getMem q = s.getMem q:=fun q => (SymState.memEq_of_nil rfl u0 _ q).trans (hu0_m q)
  have hu1_2:u1.getReg .x2 + 32#64 = W 0xffffc0:=by
    simp only [u1, Result.toState_getReg, fg0Blk2.res, RegFile.get, E.eval, BinOp.eval, hu0_2]; decide
  have hfF1:fetch im u1 = some (.base (.JAL .x1 2096956#21)):=by
    rw [CodeAt.fetch_at hcFG 7 0xf3dff0ef#32 rfl u1 rfl]; rfl
  have hjF1:=step_jal hfF1
  let v1:=(u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2096956#21)
  have hdesc1 : ∀ i < 9, (v1.getHalfword (W (0xffffc0 + 2 * i))).toNat = FoldGen.descOdd.getD i 0:=fun i hi => by
    have hm1:v1.getHalfword (W (0xffffc0 + 2 * i)) = s.getHalfword (W (0xffffc0 + 2 * i)):=by
      unfold MachineState.getHalfword; rw [jal_getMem, hu1_m]
    rw [hm1, show 0xffffc0 + 2 * i = 0xfffd00 + 2 * (352 + i) by omega,
      FoldGen.half_of_dataAt hsg (by decide) (by rw [vsgAndTail2_len]; decide) (352 + i) (by rw [vsgAndTail2_len]; omega),
      descOdd_halves2 i hi]
  obtain ⟨sF1, hrF1, hsF1_pc, hsF1_w, hsF1_10, hsF1_2, hsF1_pres⟩ :=
    FoldGenVf.tab_runV hcFT (m:=7) (w:=43) (base:=0xff3c90) (dp:=0xffffc0) (ds:=FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl FoldGenVf.odd_ok (by decide) (by decide) (by decide) (by decide) (by decide)
      v1 (jal_pc_eq 0x21ec#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hu1_2)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; rfl) hdesc1
  have hsF1_pc':sF1.pc = 0x21f0#64:=jal_ret_eq hsF1_pc (by decide) 0x21ec#64 rfl (by decide)
  have hsF1_m:MemEqOutside [(0xff3c90, 0xff42a0)] s sF1:=by
    have h:=wrote_mem_outside hsF1_w (by decide)
    rw [FoldGenVf.rows_length 7 43 _ (by decide), show FoldGen.descOdd.length = 9 from rfl] at h
    exact fun q hq => (h q (by simp at hq ⊢; omega)).trans ((jal_getMem).trans (hu1_m q))
  have hsF1_odd:DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF1 :=
    fold_odd_dataV hsF1_w ((jal_getMem).trans ((hu1_m _).trans (hzero _ (by decide) (by decide))))
  have hrFG1:=symRun_sound fg1Blk2 (code_slice hcFG 8 3 (by decide) (by decide) (by decide)) sF1 hsF1_pc' trivial
  let u2:=fg1Blk2.res.toState sF1
  have hu2_m : ∀ q, u2.getMem q = sF1.getMem q:=SymState.memEq_of_nil rfl sF1 _
  have hu2_10:u2.getReg .x10 = W 0xff42a0:=by
    simp only [u2, Result.toState_getReg, fg1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsF1_10]; decide
  have hfF2:fetch im u2 = some (.base (.JAL .x1 2096940#21)):=by
    rw [CodeAt.fetch_at hcFG 11 0xf2dff0ef#32 rfl u2 rfl]; rfl
  have hjF2:=step_jal hfF2
  let v2:=(u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 2096940#21)
  have hdesc2 : ∀ i < 9, (v2.getHalfword (W (0xffffd2 + 2 * i))).toNat = FoldGen.descEven.getD i 0:=fun i hi => by
    have hm2:v2.getHalfword (W (0xffffd2 + 2 * i)) = s.getHalfword (W (0xffffd2 + 2 * i)):=by
      unfold MachineState.getHalfword
      rw [jal_getMem, hu2_m, hsF1_m _ (by simp; rw [FoldGen.align_toNat (by omega)]; omega)]
    rw [hm2, show 0xffffd2 + 2 * i = 0xfffd00 + 2 * (361 + i) by omega,
      FoldGen.half_of_dataAt hsg (by decide) (by rw [vsgAndTail2_len]; decide) (361 + i) (by rw [vsgAndTail2_len]; omega),
      descEven_halves2 i hi]
  obtain ⟨sF2, hrF2, hsF2_pc, hsF2_w, hsF2_10, hsF2_2, _⟩ :=
    FoldGenVf.tab_runV hcFT (m:=6) (w:=54) (base:=0xff42a0) (dp:=0xffffd2) (ds:=FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl FoldGenVf.even_ok (by decide) (by decide) (by decide) (by decide) (by decide)
      v2 (jal_pc_eq 0x21fc#64 rfl (by decide))
      (by rw [jal_getReg_ne (by decide)]; exact hsF1_2)
      (by rw [jal_getReg_ne (by decide)]; exact hu2_10)
      (by rw [jal_getReg_ne (by decide)]; rfl) (by rw [jal_getReg_ne (by decide)]; rfl)
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x30 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      (by rw [jal_getReg_ne (by decide)]; exact (hsF1_pres .x31 (by decide)).trans (by rw [jal_getReg_ne (by decide)]; rfl))
      hdesc2
  have hsF2_pc':sF2.pc = 0x2200#64:=jal_ret_eq hsF2_pc (by decide) 0x21fc#64 rfl (by decide)
  have hsF2_sp:sF2.getReg .x2 = W 0xffffc4:=by
    have:sF2.getReg .x2 + 32#64 = W 0xffffe4:=hsF2_2
    bv_omega
  let sF:=sF2
  have hjFJ:=Steps.refl (image:=im) sF2
  have hsF_pc:sF.pc = 0x2200#64:=hsF2_pc'
  have hsF_sp:=hsF2_sp
  have hsF_10:=hsF2_10
  have hsF_m2:MemEqOutside [(0xff42a0, 0xff4a40)] sF1 sF:=by
    have h:=wrote_mem_outside hsF2_w (by decide)
    rw [FoldGenVf.rows_length 6 54 _ (by decide), show FoldGen.descEven.length = 9 from rfl] at h
    exact fun q hq => ((h q (by simp at hq ⊢; omega)).trans ((jal_getMem).trans (hu2_m q)))
  have hsF_m:MemEqOutside [(0xff3c90, 0xff4a40)] s sF:=mem_trans_single hsF1_m hsF_m2 (by decide) (by decide)
  have hsF_folds:DataAt DpBoot.folds 0xff3c90 sF:=by
    rw [fold_bytes_eq]
    have hodd:DataAt (paddedFoldTable (Survive.Fold91.row91 1)) 0xff3c90 sF :=
      keep_data hsF1_odd (fun a _ hi => hsF_m2 a (by rw [fold_odd_len] at hi; simp; omega)) (by rw [fold_odd_len]; decide)
    have hsF2_even:DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF2 :=
      fold_even_dataV hsF2_w ((jal_getMem).trans ((hu2_m _).trans ((hsF1_m _ (by decide)).trans (hzero _ (by decide) (by decide)))))
    have heven:DataAt (paddedFoldTable (Survive.Fold91.row91 0)) 0xff42a0 sF :=
      hsF2_even
    exact joinData hodd heven (by rw [fold_odd_len]) (by rw [fold_odd_len])
  obtain ⟨sDP, hrDP, hsDP_pc, hsDP_sp', hsDP_10, hsDP_11, hsDP_5, hsDP_tabs, hsDP_blk, hsDP_m⟩ :=
    buildAllDp2_run hcCopy hcRow hcChain hcTB hcEnd3 hcMid hcH0 hcH1b hcH2b hcH1 hcH4 hcH2 hcT (s:=sF) hsF_pc hsF_sp hsF_10
  have hsDP_sp:sDP.getReg .x2 = W 0xffffc4:=hsDP_sp'.trans hsF_sp
  have hfM0:fetch im sDP = some (.base (.JAL .x1 2096864#21)):=by
    rw [CodeAt.fetch_at hcVM 0 0xee1ff0ef#32 rfl sDP hsDP_pc]; rfl
  have hjM0:=step_jal hfM0
  let vM0:=(sDP.setReg .x1 (sDP.pc + 4#64)).setPC (sDP.pc + signExtend21 2096864#21)
  obtain ⟨sM1, hrM1, hsM1_pc, hsM1_pres, _, hsM1_cp, hsM1_m⟩ :=
    copyWords_run hcCopy (src:=0xfffcd0) (dst:=0xff2568) (n:=6) (s:=vM0)
      (jal_pc_eq 0x22b0#64 hsDP_pc (by decide))
      ((jal_getReg_ne (by decide)).trans hsDP_10)
      ((jal_getReg_ne (by decide)).trans hsDP_11)
      ((jal_getReg_ne (by decide)).trans hsDP_5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM1_pc':sM1.pc = 0x22b4#64:=jal_ret_eq hsM1_pc (by decide) 0x22b0#64 hsDP_pc (by decide)
  have hsM1_sp:sM1.getReg .x2 = W 0xffffc4 :=
    (hsM1_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hsDP_sp)
  have hsM1_lc:DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM1 :=
    dataAt_copy_eq (s:=s) hlc rfl (fun i hi =>
      (hsM1_cp i hi).trans ((jal_getMem).trans
        ((hsDP_m _ (by rw [pd_lc_len] at hi; simp; omega)).trans (hsF_m _ (by rw [pd_lc_len] at hi; simp; omega)))))
  have hrM1a:=symRun_sound vm1Blk2 (code_slice hcVM 1 6 (by decide) (by decide) (by decide)) sM1 hsM1_pc' trivial
  let m1:=vm1Blk2.res.toState sM1
  have hm1_m : ∀ q, m1.getMem q = sM1.getMem q:=SymState.memEq_of_nil rfl sM1 _
  have hm1_sp:m1.getReg .x2 = W 0xffffc4 :=
    (SymState.regsPreserved (clob:=[.x8, .x9, .x10, .x11]) rfl sM1 _ .x2 (by decide)).trans hsM1_sp
  have hm1_8:m1.getReg .x8 = W 0xfffd00:=by
    simp only [m1, Result.toState_getReg, vm1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM1_sp]; decide
  have hm1_9:m1.getReg .x9 = W 0xfe9cc0:=by
    simp only [m1, Result.toState_getReg, vm1Blk2.res, RegFile.get, E.eval]
  have hm1_10:m1.getReg .x10 = W 0xfffd10:=by
    simp only [m1, Result.toState_getReg, vm1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM1_sp]; decide
  have hm1_11:m1.getReg .x11 = W 0xfffd10:=by
    simp only [m1, Result.toState_getReg, vm1Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM1_sp]; decide
  have hm1_pkt:DataAt RankBoot.CwGen.pairPacket 0xfffd00 m1:=fun i hi =>
    (hm1_m _).trans ((hsM1_m _ (by rw [show RankBoot.CwGen.pairPacket.length = 64 by decide +kernel] at hi; simp; omega)).trans
      ((jal_getMem).trans ((hsDP_m _ (by rw [show RankBoot.CwGen.pairPacket.length = 64 by decide +kernel] at hi; simp; omega)).trans
        ((hsF_m _ (by rw [show RankBoot.CwGen.pairPacket.length = 64 by decide +kernel] at hi; simp; omega)).trans (hpairPkt i hi)))))
  obtain ⟨sM2, hrM2, hsM2_pc', hsM2_sp', hsM2_9, hsM2_data, hsM2_m⟩ :=
    RankVf.CwGen.pair_run hcVsg hcEa rfl hm1_8 hm1_9 hm1_10 hm1_11 hm1_pkt
  have hsM2_sp:sM2.getReg .x2 = W 0xffffc4:=hsM2_sp'.trans hm1_sp
  have hrM2a:=symRun_sound vm2Blk2 (code_slice hcVM 7 3 (by decide) (by decide) (by decide)) sM2 hsM2_pc' trivial
  let m2:=vm2Blk2.res.toState sM2
  have hm2_m : ∀ q, m2.getMem q = sM2.getMem q:=SymState.memEq_of_nil rfl sM2 _
  have hm2_sp:m2.getReg .x2 = W 0xffffc4 :=
    (SymState.regsPreserved (clob:=[.x5, .x10, .x11]) rfl sM2 _ .x2 (by decide)).trans hsM2_sp
  have hm2_10:m2.getReg .x10 = W 0xfffcb0:=by
    simp only [m2, Result.toState_getReg, vm2Blk2.res, RegFile.get, E.eval, BinOp.eval, hsM2_sp]; decide
  have hm2_11:m2.getReg .x11 = W 0xfea4c0:=by
    simp only [m2, Result.toState_getReg, vm2Blk2.res, RegFile.get, E.eval, hsM2_9]
  have hfM2:fetch im m2 = some (.base (.JAL .x1 2096824#21)):=by
    rw [CodeAt.fetch_at hcVM 10 0xeb9ff0ef#32 rfl m2 rfl]; rfl
  have hjM2:=step_jal hfM2
  let vM2:=(m2.setReg .x1 (m2.pc + 4#64)).setPC (m2.pc + signExtend21 2096824#21)
  obtain ⟨sM3, hrM3, hsM3_pc, hsM3_pres, _, hsM3_cp, hsM3_m⟩ :=
    copyWords_run hcCopy (src:=0xfffcb0) (dst:=0xfea4c0) (n:=4) (s:=vM2)
      (jal_pc_eq 0x22d8#64 rfl (by decide))
      ((jal_getReg_ne (by decide)).trans hm2_10)
      ((jal_getReg_ne (by decide)).trans hm2_11)
      (by rw [jal_getReg_ne (by decide)]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  have hsM3_pc':sM3.pc = 0x22dc#64:=jal_ret_eq hsM3_pc (by decide) 0x22d8#64 rfl (by decide)
  have hsM3_sp:sM3.getReg .x2 = W 0xffffc4 :=
    (hsM3_pres .x2 (by decide)).trans ((jal_getReg_ne (by decide)).trans hm2_sp)
  have hsM3_meta:DataAt PairedDisk.metadata 0xfea4c0 sM3 :=
    dataAt_copy_eq (s:=s) hmeta rfl (fun i hi =>
      (hsM3_cp i hi).trans ((jal_getMem).trans ((hm2_m _).trans ((hsM2_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
        ((hm1_m _).trans ((hsM1_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
          ((jal_getMem).trans ((hsDP_m _ (by rw [pd_meta_len] at hi; simp; omega)).trans
            (hsF_m _ (by rw [pd_meta_len] at hi; simp; omega))))))))))
  have hsM3_m_s:MemEqOutside [(0xfe9cc0, 0xff2598), (0xff3c90, 0xffcf70)] s sM3:=by
    intro q hq
    have hq1:q.toNat < 0xfe9cc0 ∨ 0xff2598 ≤ q.toNat:=hq (0xfe9cc0, 0xff2598) (by simp)
    have hq2:q.toNat < 0xff3c90 ∨ 0xffcf70 ≤ q.toNat:=hq (0xff3c90, 0xffcf70) (by simp)
    exact (hsM3_m q (by simp; omega)).trans ((jal_getMem).trans ((hm2_m q).trans ((hsM2_m q (by simp; omega)).trans
      ((hm1_m q).trans ((hsM1_m q (by simp; omega)).trans ((jal_getMem).trans
        ((hsDP_m q (by simp; omega)).trans (hsF_m q (by simp; omega)))))))))
  have hsM3_pool:DataAt PairedDisk.pool 0xfe9cc0 sM3:=by
    have hdata:DataAt PairedDisk.dataBytes 0xfe9cc0 sM3 :=
      keep_data hsM2_data (fun a _ hi => (hsM3_m a (by rw [PairedDisk.dataBytes_length] at hi; simp; omega)).trans
        ((jal_getMem).trans (hm2_m a))) (by rw [PairedDisk.dataBytes_length]; decide)
    have hblk':DataAt PairedDisk.block 0xfea4e0 sM3 :=
      keep_data hsDP_blk (fun a _ hi => (hsM3_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm2_m a).trans ((hsM2_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
          ((hm1_m a).trans ((hsM1_m a (by rw [PairedDisk.block_len] at hi; simp; omega)).trans
            jal_getMem)))))) (by rw [PairedDisk.block_len]; decide)
    have hlc':DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 sM3 :=
      keep_data hsM1_lc (fun a _ hi => (hsM3_m a (by rw [pd_lc_len] at hi; simp; omega)).trans
        ((jal_getMem).trans ((hm2_m a).trans ((hsM2_m a (by rw [pd_lc_len] at hi; simp; omega)).trans
          (hm1_m a))))) (by rw [pd_lc_len]; decide)
    have hpad:DataAt (List.replicate 984 (0#8)) 0xff2598 sM3:=by
      apply dataAt_zeros (by decide)
      intro i hi
      exact (hsM3_m_s (W (0xff2598 + 8 * i)) (by simp [W]; omega)).trans
        (hzero (W (0xff2598 + 8 * i)) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmt:DataAt (PairedDisk.metadata ++ PairedDisk.block) 0xfea4c0 sM3 :=
      joinData hsM3_meta hblk' (by rw [pd_meta_len]) (by rw [pd_meta_len])
    have hlc_pad:DataAt ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)) 0xff2568 sM3 :=
      joinData hlc' hpad (by rw [pd_lc_len]) (by rw [pd_lc_len])
    have h12:DataAt (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) 0xfe9cc0 sM3 :=
      joinData hdata hmt (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hlen12:(PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)).length = 34984:=by
      rw [List.length_append, List.length_append, PairedDisk.dataBytes_length, pd_meta_len, PairedDisk.block_len]
    have hall:=joinData h12 hlc_pad (by rw [hlen12]) (by rw [hlen12])
    have hpeq:PairedDisk.pool = (PairedDisk.dataBytes ++ (PairedDisk.metadata ++ PairedDisk.block)) ++
        ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8)):=by
      simp only [PairedDisk.pool, PairedDisk.tables, List.append_assoc]
    rwa [hpeq]
  have hsM3_folds:DataAt DpBoot.folds 0xff3c90 sM3 :=
    keep_data hsF_folds (fun a _ hi =>
      (hsM3_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
        ((hsM2_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((hm1_m a).trans
          ((hsM1_m a (by rw [DpBoot.folds_len] at hi; simp; omega)).trans ((jal_getMem).trans
            (hsDP_m a (by rw [DpBoot.folds_len] at hi; simp; omega)))))))))
      (by rw [DpBoot.folds_len]; decide)
  have hsM3_tabs:DataAt DpBoot.tables 0xff4a40 sM3 :=
    keep_data hsDP_tabs (fun a _ hi =>
      (hsM3_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans ((jal_getMem).trans ((hm2_m a).trans
        ((hsM2_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans ((hm1_m a).trans
          ((hsM1_m a (by rw [DpBoot.table_bytes] at hi; simp; omega)).trans jal_getMem))))))
      (by rw [DpBoot.table_bytes]; decide)
  have hsM3_sg:DataAt (RankVf.vsgCompact ++ tailBytes2) 0xfffd40 sM3 :=
    fun i hi => (hsM3_m_s _ (by
      rw [List.length_append, RankVf.vsgCompact_len, tailBytes2_len] at hi; simp; omega)).trans (hvsgTail i hi)
  have hclean:RankBoot.CwGen.Clean sM3 0xffcf80:=by
    intro i _ lo hi
    unfold RankBoot.read MachineState.getWord32
    have hma:(alignToDword (W i)).toNat ≥ 0xffcf80 ∧ (alignToDword (W i)).toNat < 0xfffc40:=by
      rw [FoldGen.align_toNat (by omega)]; omega
    rw [hsM3_m_s _ (by simp; omega), hzero _ (by omega) hma.2]
    simp [extractWord32]
  obtain ⟨sR, hrR, hsR_pc, hsR_mr, hsR_md, hsR_rnd, hsR_div, hsR_m⟩ :=
    RankVf.vsg_install hcVsg hcEa hcLa rfl hsM3_pc' hsM3_sp
      hclean (by rw [tailBytes2_len]) hsM3_sg
  have hrEX:=symRun_sound vfExitBlk2 hcEX sR hsR_pc trivial
  let t:=vfExitBlk2.res.toState sR
  have ht_m : ∀ q, t.getMem q = sR.getMem q:=SymState.memEq_of_nil rfl sR _
  have ht_m_sM3:MemEqOutside [(0xffcf70, 0xfffce8)] sM3 t:=fun q hq =>
    (ht_m q).trans (hsR_m q hq)
  have ht_m_s:MemEqOutside [(0xfe9cc0, 0x1000000)] s t:=fun q hq => by
    simp only [List.forall_mem_singleton] at hq
    exact (ht_m_sM3 q (by simp; omega)).trans (hsM3_m_s q (by simp; omega))
  have ht_pool:DataAt PairedDisk.pool 0xfe9cc0 t :=
    keep_data hsM3_pool (fun a _ hi => ht_m_sM3 a (by rw [PairedDisk.pool_len] at hi; simp; omega))
      (by rw [PairedDisk.pool_len]; decide)
  have msk0:t.getMem 0xffffe0#64 = 0xff3fd77f26381448#64:=by
    rw [ht_m_sM3 _ (by simp <;> decide), hsM3_m_s _ (by simp <;> decide)]
    exact (hsg 92 (by rw [vsgAndTail2_len]; decide)).trans (by decide +kernel)
  have msk1:t.getMem 0xffffe8#64 = 0xff3f17ffff3f17ff#64:=by
    rw [ht_m_sM3 _ (by simp <;> decide), hsM3_m_s _ (by simp <;> decide)]
    exact (hsg 93 (by rw [vsgAndTail2_len]; decide)).trans (by decide +kernel)
  have msk2:t.getMem 0xfffff0#64 = 0xff#64:=by
    rw [ht_m_sM3 _ (by simp <;> decide), hsM3_m_s _ (by simp <;> decide)]
    exact (hsg 94 (by rw [vsgAndTail2_len]; decide)).trans (by decide +kernel)
  have ht_ro:VfRodataAt t:=by
    refine ⟨?_, fun i hi => (ht_m _).trans (hsR_md i hi),
      fun i hi => (ht_m _).trans (hsR_rnd i hi),
      fun i hi => (ht_m _).trans (hsR_div i hi), msk0, msk1, msk2⟩
    rw [vfLow_eq]
    have hf:DataAt DpBoot.folds 0xff3c90 t :=
      keep_data hsM3_folds (fun a _ hi => ht_m_sM3 a (by rw [DpBoot.folds_len] at hi; simp; omega))
        (by rw [DpBoot.folds_len]; decide)
    have htb:DataAt DpBoot.tables 0xff4a40 t :=
      keep_data hsM3_tabs (fun a _ hi => ht_m_sM3 a (by rw [DpBoot.table_bytes] at hi; simp; omega))
        (by rw [DpBoot.table_bytes]; decide)
    have hmr:DataAt RankBoot.ranks 0xffcf80 t:=fun i hi => (ht_m _).trans (hsR_mr i hi)
    exact gapJoin (joinData hf htb (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len]))
      hmr (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      RankBoot.masks_len
  have pre:=hrFG0 |>.trans hjF1 |>.trans hrF1 |>.trans hrFG1 |>.trans hjF2 |>.trans hrF2
      |>.trans hjFJ |>.trans hrDP |>.trans hjM0 |>.trans hrM1 |>.trans hrM1a
      |>.trans hrM2 |>.trans hrM2a |>.trans hjM2 |>.trans hrM3
      |>.trans hrR
  have ra:t.getReg .x1 = 0x1010#64:=by
    change sR.getReg .x3 + 16#64 = _
    rw [Survive.stepReg safe pre x3]
    rfl
  have hsteps:Steps im s 106910 109475 t:=by
    have hchain:=pre.trans hrEX
    exact Steps.of_eq hchain
      (by rw [FoldGenVf.odd_hits, FoldGenVf.even_hits]; unfold FoldGenVf.tabStepsV; decide)
      (by rw [FoldGenVf.odd_hits, FoldGenVf.even_hits]; unfold FoldGenVf.tabCyclesV; decide)
  exact ⟨t, hsteps, rfl, ra, rfl, ht_ro, ht_pool, ht_m_s⟩
end ShrincsGolfCandidate.S2769.Machine.BootPackVf
