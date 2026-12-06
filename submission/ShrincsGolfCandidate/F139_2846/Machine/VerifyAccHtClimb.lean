import ShrincsGolfCandidate.F139_2846.Machine.VerifyMerge
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_and_mask_toNat)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (digitWord)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private w_extend from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead
open private merkleHigh fixed_remu from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

abbrev stack := VerifyStart.stack
abbrev answerSlot : Word := stack + 24#64
abbrev headerSlot : Word := stack + 32#64

private abbrev word := BitVec.ofNat 64

shrincs_block mergeArgs := symRun {} verify_block_1338 0x1338#64 12

private theorem index_word (lf k : Nat) (hlf : lf < 4096) (hk : k < 16) :
    BinOp.eval (.w .srl) (word lf) (word k) = word (lf / 2 ^ k) := by
  have hop : BinOp.eval (.w .srl) (word lf) (word k) =
      ((word lf).truncate 32 >>> k).signExtend 64 := by
    interval_cases k <;> rfl
  have he : ((word lf).truncate 32 >>> k) = BitVec.ofNat 32 (lf / 2 ^ k) := by
    have hb : lf / 2 ^ k < 2 ^ 32 := (Nat.div_le_self ..).trans_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (by omega : lf < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lf < 2 ^ 32), Nat.mod_eq_of_lt hb]
  rw [hop, he, w_extend _ ((Nat.div_le_self ..).trans_lt (by omega))]

private theorem merge_header (l : Fin 4) (k idx : Nat) (hk : k + 1 < 16) (hi : idx < 4096) :
    word (0x1020 + 256 * l.val + 4096 * k) ||| (word (idx / 2) <<< 16) =
      w0XmssNode l.val (k + 1) (idx / 2) := by
  have hl := l.isLt
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (by omega : idx / 2 < 4096)]
  congr 1
  omega

private theorem side_word (idx : Nat) (hi : idx < 4096) :
    word idx &&& 1#64 = if idx % 2 = 0 then 0#64 else 1#64 := by
  have hn : (word idx &&& 1#64).toNat = idx % 2 := by
    rw [show (1#64 : Word) = word (2 ^ 1 - 1) from rfl, bv_and_mask_toNat _ 1 (by decide),
        bv_ofNat_toNat_of_lt (by omega)]
    rfl
  split <;> apply BitVec.eq_of_toNat_eq <;> rw [hn] <;>
    simp only [BitVec.toNat_ofNat] <;> omega

abbrev stepRanges : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]
abbrev stepClobbers : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24]

/-- Hash one authentication sibling after loading its limbs. -/
theorem merge_step (s : MachineState) (l : Fin 4) (lf k : Nat) (tree : Word) (cur sib : NodeM)
    (hlf : lf < 4096) (hk : k + 1 < 16) (hpc : s.pc = 0x1338#64)
    (hkArg : s.getReg .x10 = word k) (h20 : s.getReg .x20 = word lf) (h21 : s.getReg .x21 = tree)
    (h22 : s.getReg .x22 = (packNodeM cur).1) (h23 : s.getReg .x23 = (packNodeM cur).2)
    (h24 : s.getReg .x24 = word k) (h26 : s.getReg .x26 = word (0x1020 + 256 * l.val + 4096 * k))
    (h14 : s.getReg .x14 = (packNodeM sib).1) (h15 : s.getReg .x15 = (packNodeM sib).2) :
    let i := lf / 2 ^ k
    let p := ordered i cur sib
    SimRun verifyImage s (qQuery (reqXmssNode l.val (k + 1) (i / 2) tree p.1 p.2)) 31
      (fun t ans c => t.pc = 0x1364#64 ∧ AnswerAt t ans ∧ t.getReg .x24 = word (k + 1) ∧
        RegsPreserved stepClobbers s t ∧ MemEqOutside stepRanges s t ∧ c.cycles ≤ 160) := by
  dsimp only
  let i := lf / 2 ^ k
  let u := mergeArgs.res.toState s
  have hs := symRun_sound mergeArgs codeAt_verify_block_1338 s hpc (by
    simp [mergeArgs.res, Result.obligs, Oblig.all])
  have hi : i < 4096 := (Nat.div_le_self ..).trans_lt hlf
  have hiWord : BinOp.eval (.w .srl) (s.getReg .x20) (s.getReg .x10) = word i := by
    rw [h20, hkArg]
    exact index_word _ _ hlf (by omega)
  have hu10 : u.getReg .x10 = w0XmssNode l.val (k + 1) (i / 2) := by
    change s.getReg .x26 ||| ((BinOp.eval (.w .srl) (s.getReg .x20) (s.getReg .x10) >>> 1) <<< 16) = _
    have he : word i >>> 1 = word (i / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
    rw [h26, hiWord, he]
    exact merge_header l k i hk hi
  have hu24 : u.getReg .x24 = word (k + 1) := by
    change s.getReg .x24 + 1#64 = _
    rw [h24]
    exact bv_ofNat_add _ 1
  have hu16 : u.getReg .x16 = if (decide (i % 2 ≠ 0)) then 1#64 else 0#64 := by
    change BinOp.eval (.w .srl) (s.getReg .x20) (s.getReg .x10) &&& 1#64 = _
    rw [hiWord, side_word i hi]
    by_cases h : i % 2 = 0 <;> simp [h]
  have hr := VerifyMerge.merge u (w0XmssNode l.val (k + 1) (i / 2)) tree cur sib
    (decide (i % 2 ≠ 0)) rfl hu10 h21 h22 h23 h14 h15 hu16
  have hIdeal :
      reqXmssNode l.val (k + 1) (i / 2) tree (ordered i cur sib).1 (ordered i cur sib).2 =
        VerifyMerge.mergeRequest (w0XmssNode l.val (k + 1) (i / 2)) tree
          (if (decide (i % 2 ≠ 0)) then sib else cur)
          (if (decide (i % 2 ≠ 0)) then cur else sib) := by
    by_cases h : i % 2 = 0 <;> simp [h, ordered, reqXmssNode, VerifyMerge.mergeRequest]
  change SimRun verifyImage s (qQuery (reqXmssNode l.val (k + 1) (i / 2) tree
    (ordered i cur sib).1 (ordered i cur sib).2)) _ _
  rw [hIdeal]
  refine (SimRun.steps_then hs hr).conseq (by decide) ?_
  rintro t a c ⟨_, ⟨hp, ha, hregs, hf, rfl⟩, _, rfl⟩ _
  have hLink : u.getReg .x1 = 0x1364#64 := rfl
  refine ⟨by rw [hp, hLink]; decide, ha, (hregs .x24 (by decide)).trans hu24, ?_, hf, ?_⟩
  · have hru : RegsPreserved stepClobbers s u :=
      SymState.regsPreserved (st := mergeArgs.res.st) rfl s _
    exact hru.trans hregs (fun _ x => x) (fun r hr => by simp [VerifyMerge.clobbers, stepClobbers] at hr ⊢; tauto)
  · split <;> decide

shrincs_block readAnswer := symRun {} verify_block_137c 0x137c#64 20

abbrev readClobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22, .x23]

/-- Recover the two node words while leaving the raw answer in memory. -/
theorem read_answer (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x137c#64) (hsp : s.getReg .x2 = stack)
    (hbuf : s.getMem answerSlot = 0x1180#64) (ha : AnswerAt s a) :
    ∃ t, Steps verifyImage s 19 28 t ∧ t.pc = 0x12e4#64 ∧
      t.getReg .x22 = (merkleWords a).1 ∧ t.getReg .x23 = (merkleWords a).2 ∧
      t.mem = s.mem ∧ RegsPreserved readClobbers s t := by
  let t := readAnswer.res.toState s
  have hb : s.getMem (s.getReg .x2 + 24#64) = 0x1180#64 := by rw [hsp]; exact hbuf
  have hb' : s.getMem (stack + 24#64) = 0x1180#64 := hbuf
  have ho : readAnswer.res.obligs s := by
    simp [readAnswer.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval, hsp, hb, hb'] <;> decide
  have hs := symRun_sound readAnswer codeAt_verify_block_137c s hpc ho
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨t, hs, rfl, ?_, ?_, rfl, SymState.regsPreserved (st := readAnswer.res.st) rfl s _⟩
  · change s.getMem (s.getMem (s.getReg .x2 + 24#64)) = _
    rw [hb]
    exact h0
  · simpa (config := {decide := true}) [t, readAnswer.res, RegFile.get, E.eval, BinOp.eval,
      hb, h1, h2, h3, fixed_remu, digitWord] using merkleHigh a

def cut (l : Fin 4) : Nat := htH l - if l = 3 then 1 else 0

def authOffset (l : Fin 4) : Nat :=
  match l with
  | 0 => 4
  | 1 => 13
  | 2 => 22
  | 3 => 30

abbrev offsetAddr (l : Fin 4) : Word := word (0xfdf080 + l.val)

shrincs_block initClimb := symRun {} verify_block_12c8 0x12c8#64 8
shrincs_block prepareClimb := symRun {} verify_block_12e4 0x12e4#64 5
shrincs_block checkCut := symRun {} verify_block_12f4 0x12f4#64 2
shrincs_block checkFirst := symRun {} verify_block_12f8 0x12f8#64 2
shrincs_block firstSibling := symRun {} verify_block_132c 0x132c#64 4
shrincs_block checkLastLayer := symRun {} verify_block_1364 0x1364#64 3
shrincs_block checkMore := symRun {} verify_block_136c 0x136c#64 5

abbrev initClobbers : List Reg := [.x18, .x22, .x23, .x24, .x25]

theorem init (s : MachineState) (l : Fin 4) (leaf : NodeM)
    (hpc : s.pc = 0x12c8#64) (h9 : s.getReg .x9 = word l.val)
    (h19 : s.getReg .x19 = word (cut l)) (h27 : s.getReg .x27 = 0xffffffff#64)
    (h10 : s.getReg .x10 = (packNodeM leaf).1) (h11 : s.getReg .x11 = (packNodeM leaf).2) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = 0x12e4#64 ∧
      t.getReg .x18 = offsetAddr l ∧ t.getReg .x22 = (packNodeM leaf).1 ∧
      t.getReg .x23 = (packNodeM leaf).2 ∧ t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = word (cut l) ∧ t.mem = s.mem ∧ RegsPreserved initClobbers s t := by
  let t := initClimb.res.toState s
  refine ⟨t, symRun_sound initClimb codeAt_verify_block_12c8 s hpc (by
    simp [initClimb.res, Result.obligs, Oblig.all]), rfl, ?_, h10, h11, rfl, ?_, rfl,
    SymState.regsPreserved (st := initClimb.res.st) rfl s _⟩
  · change s.getReg .x9 + 0xfdf080#64 = _
    rw [h9]
    fin_cases l <;> rfl
  · change s.getReg .x19 &&& s.getReg .x27 = _
    rw [h19, h27]
    fin_cases l <;> decide

abbrev prepareClobbers : List Reg := [.x10, .x19, .x26]

theorem prepare (s : MachineState) (l : Fin 4) (k : Nat)
    (hpc : s.pc = 0x12e4#64) (hsp : s.getReg .x2 = stack)
    (hk : k ≤ cut l) (h24 : s.getReg .x24 = word k) (h25 : s.getReg .x25 = word (cut l))
    (hheader : s.getMem headerSlot = word (0x1020 + 256 * l.val)) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = cut l then 0x13c8#64 else 0x12f8#64) ∧
      t.getReg .x19 = word k ∧ t.getReg .x26 = word (0x1020 + 256 * l.val + 4096 * k) ∧
      t.mem = s.mem ∧ RegsPreserved prepareClobbers s t := by
  let u := prepareClimb.res.toState s
  have ho : prepareClimb.res.obligs s := by
    simp [prepareClimb.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, hsp] <;> decide
  have hsu := symRun_sound prepareClimb codeAt_verify_block_12e4 s hpc ho
  have hur : RegsPreserved prepareClobbers s u :=
    SymState.regsPreserved (st := prepareClimb.res.st) rfl s _
  let t := checkCut.res.toState u
  have hut := symRun_sound checkCut codeAt_verify_block_12f4 u rfl (by
    simp [checkCut.res, Result.obligs, Oblig.all])
  have hkb : cut l < 16 := by fin_cases l <;> decide
  refine ⟨t, hsu.trans hut, ?_, h24, ?_, rfl,
    hur.trans (SymState.regsPreserved (st := checkCut.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
  · change (if u.getReg .x25 == u.getReg .x24 then 0x13c8#64 else 0x12f8#64) = _
    rw [hur .x24 (by decide), hur .x25 (by decide), h24, h25]
    have he : word (cut l) = word k ↔ k = cut l := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), eq_comm]
    simp only [beq_iff_eq, he]
  · change s.getMem (s.getReg .x2 + 32#64) + (s.getReg .x24 <<< 12) = _
    rw [hsp, h24, hheader]
    have hs : word k <<< 12 = word (4096 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_mul_mod]
      rw [Nat.mul_comm]
    rw [hs, bv_ofNat_add]

/-- Load the reconstructed first authentication node. -/
theorem first_sibling (s : MachineState) (node : NodeM)
    (hpc : s.pc = 0x12f8#64) (hsp : s.getReg .x2 = stack)
    (h24 : s.getReg .x24 = 0#64)
    (hlo : s.getMem (stack + 40#64) = (packNodeM node).1)
    (hhi : s.getReg .x8 = (packNodeM node).2) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = 0x1338#64 ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x14 = (packNodeM node).1 ∧
      t.getReg .x15 = (packNodeM node).2 ∧ t.mem = s.mem ∧ RegsPreserved [.x10, .x14, .x15] s t := by
  let u := checkFirst.res.toState s
  have hsu := symRun_sound checkFirst codeAt_verify_block_12f8 s hpc (by
    simp [checkFirst.res, Result.obligs, Oblig.all])
  have hup : u.pc = 0x132c#64 := by
    change (if s.getReg .x24 == 0#64 then 0x132c#64 else 0x12fc#64) = _
    rw [h24]
    rfl
  have huSp : u.getReg .x2 = stack := hsp
  let t := firstSibling.res.toState u
  have hv : firstSibling.res.obligs u := by
    simp [firstSibling.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, huSp] <;> decide
  have hru : RegsPreserved [.x10, .x14, .x15] s u :=
    SymState.regsPreserved (st := checkFirst.res.st) rfl s _
  refine ⟨t, hsu.trans (symRun_sound firstSibling codeAt_verify_block_132c u hup hv), rfl,
    rfl, ?_, hhi, rfl,
    hru.trans (SymState.regsPreserved (st := firstSibling.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
  change u.getMem (u.getReg .x2 + 40#64) = _
  rw [huSp]
  exact hlo

def siblingIndex (l : Fin 4) (k : Nat) (hk : k < cut l) : Fin N_MERKLE :=
  ⟨authOffset l + (k - 1), by
    have hb : authOffset l + cut l - 1 ≤ 36 := by fin_cases l <;> decide
    have hc : 1 < cut l := by fin_cases l <;> decide
    change authOffset l + (k - 1) < 36
    omega⟩

private theorem offsetByte (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (s.getByte (offsetAddr l)).zeroExtend 64 = word (authOffset l) := by
  have ha : alignToDword (offsetAddr l) = 0xfdf080#64 := by fin_cases l <;> decide
  unfold MachineState.getByte
  rw [ha, data_word s h 0xfdf080 (by decide) (by decide) (by decide)]
  fin_cases l <;> decide

private def siblingSeed (l : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x18 (.c (offsetAddr l)) }

shrincs_block sibling0 := symRunAux {} verify_block_12fc 0x12fc#64 13 (siblingSeed 0)
shrincs_block sibling1 := symRunAux {} verify_block_12fc 0x12fc#64 13 (siblingSeed 1)
shrincs_block sibling2 := symRunAux {} verify_block_12fc 0x12fc#64 13 (siblingSeed 2)
shrincs_block sibling3 := symRunAux {} verify_block_12fc 0x12fc#64 13 (siblingSeed 3)

private def siblingResult (l : Fin 4) : Result :=
  [sibling0.res, sibling1.res, sibling2.res, sibling3.res][l.val]

private theorem siblingRun (l : Fin 4) :
    symRunAux {} verify_block_12fc 0x12fc#64 13 (siblingSeed l) = some (siblingResult l) := by
  fin_cases l
  exacts [sibling0, sibling1, sibling2, sibling3]

private def siblingBase (s : MachineState) (l : Fin 4) : Word :=
  (((s.getReg .x24 + s.getReg .x27) + (s.getByte (offsetAddr l)).zeroExtend 64) &&&
    s.getReg .x27) <<< 4

private def siblingAddress (s : MachineState) (l : Fin 4) : Word :=
  siblingBase s l + 0x2cd8#64

private theorem sibling_high_address (s : MachineState) (l : Fin 4) :
    siblingBase s l + 0x2ce0#64 = siblingAddress s l + 8#64 := by
  rw [siblingAddress, BitVec.add_assoc]
  rfl

private theorem sibling_address (s : MachineState) (l : Fin 4) (k : Nat) (hk : k < cut l) (hk0 : 0 < k)
    (h24 : s.getReg .x24 = word k) (h27 : s.getReg .x27 = 0xffffffff#64) (hro : RodataAt verifyImage s) :
    siblingAddress s l = WireSlots.merkleAddr (siblingIndex l k hk) := by
  rw [siblingAddress, siblingBase, h24, h27, offsetByte s l hro]
  have hkb : k < 10 := hk.trans_le (by fin_cases l <;> decide)
  fin_cases l <;> interval_cases k <;> rfl

abbrev siblingClobbers : List Reg := [.x10, .x11, .x14, .x15]

/-- Load the next authentication sibling from the decoded signature slots. -/
theorem later_sibling (s : MachineState) (l : Fin 4) (k : Nat) (node : NodeM)
    (hk : k < cut l) (hk0 : 0 < k) (hpc : s.pc = 0x12f8#64)
    (h18 : s.getReg .x18 = offsetAddr l) (h19 : s.getReg .x19 = word k)
    (h24 : s.getReg .x24 = word k) (h27 : s.getReg .x27 = 0xffffffff#64)
    (hro : RodataAt verifyImage s)
    (hlo : s.getMem (WireSlots.merkleAddr (siblingIndex l k hk)) = (packNodeM node).1)
    (hhi : s.getMem (WireSlots.merkleAddr (siblingIndex l k hk) + 8#64) = (packNodeM node).2) :
    ∃ t, Steps verifyImage s 13 13 t ∧ t.pc = 0x1338#64 ∧
      t.getReg .x10 = word k ∧ t.getReg .x14 = (packNodeM node).1 ∧
      t.getReg .x15 = (packNodeM node).2 ∧ t.mem = s.mem ∧ RegsPreserved siblingClobbers s t := by
  let u := checkFirst.res.toState s
  have hsu := symRun_sound checkFirst codeAt_verify_block_12f8 s hpc (by
    simp [checkFirst.res, Result.obligs, Oblig.all])
  have hkb : k < 10 := hk.trans_le (by fin_cases l <;> decide)
  have hup : u.pc = 0x12fc#64 := by
    change (if s.getReg .x24 == 0#64 then 0x132c#64 else 0x12fc#64) = _
    have hn : word k ≠ 0#64 := by
      intro he
      have hh := congrArg BitVec.toNat he
      change (word k).toNat = 0 at hh
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    rw [h24]
    simp only [beq_iff_eq, if_neg hn]
  have huEq : (siblingSeed l).toState u 0x12fc#64 = u := by
    refine MachineState.ext' ?_ rfl rfl hup.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h18.symm
  let t := (siblingResult l).toState u
  have ha : siblingAddress u l = WireSlots.merkleAddr (siblingIndex l k hk) :=
    sibling_address s l k hk hk0 h24 h27 hro
  have hb (off : Nat) (hoff : off = 0 ∨ off = 8) :
      accessValid (siblingAddress u l + word off) 8 = true := by
    rw [ha]
    let j := siblingIndex l k hk
    have hj : j.val < 36 := j.isLt
    have he : WireSlots.merkleAddr j + word off = word (0x2cd8 + 16 * j.val + off) := by
      unfold WireSlots.merkleAddr
      rw [← show word 0x2cd8 = 0x2cd8#64 from rfl, bv_ofNat_add, bv_ofNat_add]
    change accessValid (WireSlots.merkleAddr j + word off) 8 = true
    rw [he]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]
      change _ ≤ 2 ^ 24
      omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
  have hb0 : accessValid (siblingAddress u l) 8 = true := by simpa using hb 0 (Or.inl rfl)
  have hb1 : accessValid (siblingBase u l + 0x2ce0#64) 8 = true := by
    rw [sibling_high_address]
    exact hb 8 (Or.inr rfl)
  have ho : ∀ o ∈ (siblingResult l).st.obl, o.holds u := by
    intro o hm
    fin_cases l
    all_goals
      first
      | change o ∈ sibling0.res.st.obl at hm
      | change o ∈ sibling1.res.st.obl at hm
      | change o ∈ sibling2.res.st.obl at hm
      | change o ∈ sibling3.res.st.obl at hm
      simp only [sibling0.res, sibling1.res, sibling2.res, sibling3.res,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hb1
      · exact hb0
  have hs := (symRunAux_sound {} verifyImage u verify_block_12fc 0x12fc#64 13 (siblingSeed l)
    (siblingResult l) (siblingRun l) codeAt_verify_block_12fc ho).1
  rw [huEq] at hs
  have hut : Steps verifyImage u 12 12 t := hs.of_eq (by fin_cases l <;> rfl) (by fin_cases l <;> rfl)
  have hr : RegsPreserved (.x18 :: siblingClobbers) u t := by
    apply SymState.regsPreserved (st := (siblingResult l).st)
    fin_cases l <;> rfl
  refine ⟨t, hsu.trans hut, by fin_cases l <;> rfl, ?_, ?_, ?_, by fin_cases l <;> rfl, ?_⟩
  · have he : t.getReg .x10 = s.getReg .x19 := by fin_cases l <;> rfl
    rw [he, h19]
  · have he : t.getReg .x14 = u.getMem (siblingAddress u l) := by fin_cases l <;> rfl
    rw [he, ha]
    exact hlo
  · have he : t.getReg .x15 = u.getMem (siblingBase u l + 0x2ce0#64) := by
      fin_cases l <;> rfl
    rw [he, sibling_high_address, ha]
    exact hhi
  · intro r hr'
    by_cases h : r = .x18
    · subst r
      rw [h18]
      fin_cases l <;> rfl
    · exact (hr r (by simp [h, hr'])).trans
        (SymState.regsPreserved (st := checkFirst.res.st) (clob := []) rfl s _ r (by simp))

private theorem cmp_cut (k m : Nat) (hk : k < 16) (hm : m < 16) :
    (word k).ult (word m) = decide (k < m) := by
  rw [CommonSub.bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]

/-- The non-top final merge keeps the full hash answer for the next digest.
    All other merges convert the answer to a Merkle node. -/
theorem after_merge (s : MachineState) (l : Fin 4) (k : Nat)
    (hpc : s.pc = 0x1364#64) (h9 : s.getReg .x9 = word l.val)
    (hk : k ≤ cut l) (h24 : s.getReg .x24 = word k) (h25 : s.getReg .x25 = word (cut l)) :
    ∃ n ≤ 7, ∃ t, Steps verifyImage s n n t ∧
      t.pc = (if l = 3 ∨ k < cut l then 0x137c#64 else 0x13c8#64) ∧
      t.mem = s.mem ∧ RegsPreserved [.x10, .x19, .x26] s t := by
  let u := checkLastLayer.res.toState s
  have hsu := symRun_sound checkLastLayer codeAt_verify_block_1364 s hpc (by
    simp [checkLastLayer.res, Result.obligs, Oblig.all])
  have hur : RegsPreserved [.x10, .x19, .x26] s u :=
    SymState.regsPreserved (st := checkLastLayer.res.st) rfl s _
  have hup : u.pc = if l = 3 then 0x137c#64 else 0x136c#64 := by
    change (if s.getReg .x9 == 3#64 then 0x137c#64 else 0x136c#64) = _
    rw [h9]
    fin_cases l <;> decide
  by_cases hl : l = 3
  · exact ⟨2, by decide, u, hsu, by simpa only [hl, if_true, true_or] using hup, rfl, hur⟩
  let v := checkMore.res.toState u
  have huv := symRun_sound checkMore codeAt_verify_block_136c u (hup.trans (if_neg hl)) (by
    simp [checkMore.res, Result.obligs, Oblig.all])
  have hkb : cut l < 16 := by fin_cases l <;> decide
  have hvp : v.pc = if k < cut l then 0x137c#64 else 0x12f4#64 := by
    change (if !(u.getReg .x24).ult (u.getReg .x25) then 0x12f4#64 else 0x137c#64) = _
    rw [hur .x24 (by decide), hur .x25 (by decide), h24, h25, cmp_cut _ _ (by omega) hkb]
    split <;> simp_all
  have hvr : RegsPreserved [.x10, .x19, .x26] s v := hur.trans (SymState.regsPreserved (st := checkMore.res.st) rfl u _)
    (fun _ x => x) (fun _ x => x)
  by_cases hc : k < cut l
  · exact ⟨6, by decide, v, hsu.trans huv, by simp only [hl, false_or, hc, if_true] at hvp ⊢; exact hvp,
      rfl, hvr⟩
  let t := checkCut.res.toState v
  have hvt := symRun_sound checkCut codeAt_verify_block_12f4 v (hvp.trans (if_neg hc)) (by
    simp [checkCut.res, Result.obligs, Oblig.all])
  have hp : t.pc = 0x13c8#64 := by
    change (if v.getReg .x25 == v.getReg .x24 then 0x13c8#64 else 0x12f8#64) = _
    rw [hvr .x24 (by decide), hvr .x25 (by decide), h24, h25, show k = cut l from by omega]
    simp
  exact ⟨7, le_rfl, t, (hsu.trans huv).trans hvt, by simpa only [hl, hc, or_false, if_false] using hp,
    rfl, hvr.trans (SymState.regsPreserved (st := checkCut.res.st) rfl v _) (fun _ x => x) (fun _ x => x)⟩

theorem cut_le_height (l : Fin 4) : cut l ≤ htH l := Nat.sub_le ..

structure Context (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (auth : Fin (htH l) → NodeM) : Prop where
  stackReg : s.getReg .x2 = stack
  index : s.getReg .x9 = word l.val
  table : s.getReg .x18 = offsetAddr l
  leaf : s.getReg .x20 = word lf
  treeReg : s.getReg .x21 = tree
  cutReg : s.getReg .x25 = word (cut l)
  mask : s.getReg .x27 = 0xffffffff#64
  answerPtr : s.getMem answerSlot = 0x1180#64
  header : s.getMem headerSlot = word (0x1020 + 256 * l.val)
  firstLo : s.getMem (stack + 40#64) = (packNodeM (auth ⟨0, htH_pos l⟩)).1
  firstHi : s.getReg .x8 = (packNodeM (auth ⟨0, htH_pos l⟩)).2
  siblings : ∀ k (hk : k < cut l), 0 < k →
    s.getMem (WireSlots.merkleAddr (siblingIndex l k hk)) =
      (packNodeM (auth ⟨k, hk.trans_le (cut_le_height l)⟩)).1 ∧
    s.getMem (WireSlots.merkleAddr (siblingIndex l k hk) + 8#64) =
      (packNodeM (auth ⟨k, hk.trans_le (cut_le_height l)⟩)).2
  data : RodataAt verifyImage s

structure Entry (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (auth : Fin (htH l) → NodeM) (k : Nat) (cur : NodeM) : Prop extends Context s l lf tree auth where
  pc : s.pc = 0x12e4#64
  height : s.getReg .x24 = word k
  curLo : s.getReg .x22 = (packNodeM cur).1
  curHi : s.getReg .x23 = (packNodeM cur).2

private theorem Context.transport {s t : MachineState} {l lf tree auth}
    (h : Context s l lf tree auth)
    (hr : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x20, .x21, .x25, .x27] : List Reg),
      t.getReg r = s.getReg r) (hf : MemEqOutside stepRanges s t) :
    Context t l lf tree auth := by
  have hd : RodataAt verifyImage t := by
    intro i hi
    have hlen : verifyImage.data.length = 135271 := by simpa only [verifyImage] using verifyRodataBytes_length
    have hi' : i < 135271 := hlen ▸ hi
    have ha : (word (dataBase verifyImage + i)).toNat = 0xfdef90 + i := by
      rw [dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
    have hal : ∀ r ∈ stepRanges, r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by
      intro r hr
      simp only [stepRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
    refine (hf.getByte hal _ ?_).trans (h.data i hi)
    intro r hr
    simp only [stepRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rw [ha] <;> right <;> omega
  refine ⟨(hr .x2 (by decide)).trans h.stackReg, (hr .x9 (by decide)).trans h.index,
    (hr .x18 (by decide)).trans h.table, (hr .x20 (by decide)).trans h.leaf,
    (hr .x21 (by decide)).trans h.treeReg, (hr .x25 (by decide)).trans h.cutReg,
    (hr .x27 (by decide)).trans h.mask, (hf _ (by decide)).trans h.answerPtr,
    (hf _ (by decide)).trans h.header, (hf _ (by decide)).trans h.firstLo,
    (hr .x8 (by decide)).trans h.firstHi, ?_, hd⟩
  intro k hk hk0
  obtain ⟨h0, h1⟩ := h.siblings k hk hk0
  have haddr (off : Nat) (hoff : off ≤ 8) :
      ∀ r ∈ stepRanges,
        (WireSlots.merkleAddr (siblingIndex l k hk) + word off).toNat < r.1 ∨
          r.2 ≤ (WireSlots.merkleAddr (siblingIndex l k hk) + word off).toNat := by
    intro r hr
    have hj : (siblingIndex l k hk).val < 36 := (siblingIndex l k hk).isLt
    simp only [WireSlots.merkleAddr, ← show word 0x2cd8 = 0x2cd8#64 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega : 0x2cd8 + 16 * (siblingIndex l k hk).val + off < 2 ^ 64)]
    simp only [stepRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> right <;> omega
  exact ⟨(hf _ (by simpa using haddr 0 (by decide))).trans h0, (hf _ (haddr 8 (by decide))).trans h1⟩

private theorem empty_frame {s t : MachineState} (h : t.mem = s.mem) : MemEqOutside stepRanges s t :=
  fun a _ => by simp only [MachineState.getMem, h]

private theorem round_query (s : MachineState) (l : Fin 4) (lf k : Nat) (tree : Word)
    (auth : Fin (htH l) → NodeM) (cur : NodeM) (hlf : lf < 4096) (hk : k < cut l)
    (h : Entry s l lf tree auth k cur) :
    let i := lf / 2 ^ k
    let sib := auth ⟨k, hk.trans_le (cut_le_height l)⟩
    let p := ordered i cur sib
    SimRun verifyImage s (qQuery (reqXmssNode l.val (k + 1) (i / 2) tree p.1 p.2)) 49
      (fun t ans c => t.pc = 0x1364#64 ∧ AnswerAt t ans ∧ t.getReg .x24 = word (k + 1) ∧
        Context t l lf tree auth ∧ MemEqOutside stepRanges s t ∧ c.cycles ≤ 178) := by
  dsimp only
  let sib := auth ⟨k, hk.trans_le (cut_le_height l)⟩
  obtain ⟨u, hsu, hup, hu19, hu26, hum, hur⟩ :=
    prepare s l k h.pc h.stackReg hk.le h.height h.cutReg h.header
  have huPc : u.pc = 0x12f8#64 := hup.trans (if_neg hk.ne)
  have hclob : ∃ n ≤ 13, ∃ v, Steps verifyImage u n n v ∧ v.pc = 0x1338#64 ∧
      v.getReg .x10 = word k ∧ v.getReg .x14 = (packNodeM sib).1 ∧ v.getReg .x15 = (packNodeM sib).2 ∧
      v.mem = u.mem ∧ RegsPreserved siblingClobbers u v := by
    have hu := h.toContext.transport (fun r hr => hur r (by
      simp [prepareClobbers] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (empty_frame hum)
    by_cases hz : k = 0
    · subst k
      obtain ⟨v, hst, hp, ha, hb, hc, hm, hr⟩ := first_sibling u sib huPc hu.stackReg
        ((hur .x24 (by decide)).trans h.height) hu.firstLo hu.firstHi
      exact ⟨4, by decide, v, hst, hp, ha, hb, hc, hm,
        fun r hn => hr r (by simp [siblingClobbers] at hn ⊢; tauto)⟩
    · obtain ⟨hlo, hhi⟩ := hu.siblings k hk (by omega)
      exact ⟨13, le_rfl, later_sibling u l k sib hk (by omega) huPc hu.table hu19
        ((hur .x24 (by decide)).trans h.height) hu.mask hu.data hlo hhi⟩
  obtain ⟨n, hn, v, huv, hvp, hv10, hv14, hv15, hvm, hvr⟩ := hclob
  have hvReg (r : Reg) (h₀ : r ∉ prepareClobbers) (h₁ : r ∉ siblingClobbers) :
      v.getReg r = s.getReg r := (hvr r h₁).trans (hur r h₀)
  have hkr : k + 1 < 16 := Nat.lt_of_le_of_lt (by omega : k + 1 ≤ cut l) (by fin_cases l <;> decide)
  have hr := merge_step v l lf k tree cur sib hlf hkr hvp hv10
    ((hvReg _ (by decide) (by decide)).trans h.leaf) ((hvReg _ (by decide) (by decide)).trans h.treeReg)
    ((hvReg _ (by decide) (by decide)).trans h.curLo) ((hvReg _ (by decide) (by decide)).trans h.curHi)
    ((hvReg _ (by decide) (by decide)).trans h.height) ((hvr _ (by decide)).trans hu26) hv14 hv15
  refine (SimRun.steps_then (hsu.trans huv) hr).conseq (by omega) ?_
  rintro t a c ⟨c', ⟨hp, ha, hc, hregs, hf, hcyc⟩, _, rfl⟩ _
  have hframe := (empty_frame (hvm.trans hum)).trans hf
  refine ⟨hp, ha, hc, h.toContext.transport ?_ hframe, hframe, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hregs _ (by decide)).trans (hvReg _ (by decide) (by decide))
  · simp only [ExecCost.add]
    omega

/-- Simulate all merges whose answers are reduced to Merkle nodes. -/
theorem run_prefix (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) (hlf : lf < 4096)
    (h : Entry s l lf tree auth 0 leaf) (n : Nat) (hn : n ≤ htH l - 1) :
    SimRun verifyImage s (VerifyHtIdeal.climb l lf tree auth leaf n (by omega)) (220 * n)
      (fun t cur c => Entry t l lf tree auth n cur ∧ MemEqOutside stepRanges s t ∧ c.cycles ≤ 220 * n) := by
  induction n with
  | zero =>
    exact (SimRun.of_steps_val leaf (Steps.refl s)).conseq le_rfl
      (by rintro t a c ⟨rfl, rfl, rfl⟩ _; exact ⟨h, MemEqOutside.refl _ _, le_rfl⟩)
  | succ n ih =>
    have hk : n < cut l := by unfold cut; split <;> omega
    unfold VerifyHtIdeal.climb
    have hr := (ih (by omega)).bind (m₂ := 75)
      (ideal₂ := fun cur =>
        let i := lf / 2 ^ n
        let p := ordered i cur (auth ⟨n, hk.trans_le (cut_le_height l)⟩)
        loNodeM <$> qQuery (reqXmssNode l.val (n + 1) (i / 2) tree p.1 p.2))
      (P₂ := fun u _ _ t cur c =>
      Entry t l lf tree auth (n + 1) cur ∧ MemEqOutside stepRanges u t ∧ c.cycles ≤ 220) (by
      rintro u cur c ⟨hu, huf, huc⟩ _
      have hq := round_query u l lf n tree auth cur hlf hk hu
      have ha := hq.then_steps_var (M := 26) (Q := fun t a cost =>
        Entry t l lf tree auth (n + 1) (loNodeM a) ∧ MemEqOutside stepRanges u t ∧ cost.cycles ≤ 220) (by
        rintro v a c ⟨hvp, hva, hvk, hv, hvf, hcyc⟩ _
        obtain ⟨k, hk7, w, hvw, hwp, hwm, hwr⟩ :=
          after_merge v l (n + 1) hvp hv.index hk hvk hv.cutReg
        have hread : l = 3 ∨ n + 1 < cut l := by
          by_cases h3 : l = 3
          · exact Or.inl h3
          · exact Or.inr (by simp [cut, h3]; omega)
        have hw : Context w l lf tree auth :=
          hv.transport (fun r hr => hwr r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (empty_frame hwm)
        have haW : AnswerAt w a := by
          simpa only [AnswerAt, MachineState.getMem, hwm] using hva
        obtain ⟨t, hwt, htp, ha0, ha1, htm, htr⟩ :=
          read_answer w a (hwp.trans (if_pos hread)) hw.stackReg hw.answerPtr haW
        have ht : Context t l lf tree auth :=
          hw.transport (fun r hr => htr r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (empty_frame htm)
        exact ⟨k + 19, k + 28, t, by omega, hvw.trans hwt,
          ⟨ht, htp, (htr .x24 (by decide)).trans ((hwr .x24 (by decide)).trans hvk), ha0, ha1⟩,
          (hvf.trans (empty_frame hwm)).trans (empty_frame htm),
          by simp only [ExecCost.add]; omega⟩)
      exact (ha.map loNodeM).conseq le_rfl (by rintro _ _ _ ⟨_, h, rfl⟩ _; exact h))
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hr
    refine hr.conseq (by omega) ?_
    rintro t cur c ⟨u, a, c₁, c₂, ⟨hu, hf, h₁⟩, _, ⟨ht, htf, h₂⟩, _, rfl⟩ _
    exact ⟨ht, hf.trans htf, by simp only [ExecCost.add]; omega⟩

/-- The non-top final merge returns the entire hash answer as the next child. -/
theorem last_merge (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (auth : Fin (htH l) → NodeM) (cur : NodeM) (hl : l ≠ 3)
    (hlf : lf < 2 ^ htH l) (h : Entry s l lf tree auth (htH l - 1) cur) :
    let k := htH l - 1
    let p := ordered (lf / 2 ^ k) cur (auth ⟨k, by have := htH_pos l; omega⟩)
    SimRun verifyImage s (qQuery (reqXmssNode l.val (htH l) 0 tree p.1 p.2)) 56
      (fun t ans c => t.pc = 0x13c8#64 ∧ AnswerAt t ans ∧ Context t l lf tree auth ∧
        MemEqOutside stepRanges s t ∧ c.cycles ≤ 185) := by
  dsimp only
  have hc : cut l = htH l := by simp [cut, hl]
  have hpos := htH_pos l
  have hl' : lf < 4096 := hlf.trans_le (by fin_cases l <;> decide)
  have hk : htH l - 1 < cut l := by omega
  have hheight : htH l - 1 + 1 = htH l := by omega
  have hidx : lf / 2 ^ (htH l - 1) / 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, hheight]
    exact Nat.div_eq_of_lt hlf
  have hr := round_query s l lf (htH l - 1) tree auth cur hl' hk h
  dsimp only at hr
  rw [hidx] at hr
  have hr' := hr.then_steps_var (M := 7) (Q := fun t a c =>
    t.pc = 0x13c8#64 ∧ AnswerAt t a ∧ Context t l lf tree auth ∧
      MemEqOutside stepRanges s t ∧ c.cycles ≤ 185) (by
    rintro u a c ⟨hup, hua, hu24, hu, huf, hcyc⟩ _
    rw [hheight] at hu24
    obtain ⟨n, hn, t, hut, htp, htm, htr⟩ :=
      after_merge u l (htH l) hup hu.index (by omega) hu24 hu.cutReg
    have hf := empty_frame htm
    refine ⟨n, n, t, hn, hut, ?_, ?_, hu.transport ?_ hf, huf.trans hf, ?_⟩
    · simpa only [hc, hl, false_or, lt_irrefl, if_false] using htp
    · simpa only [AnswerAt, MachineState.getMem, htm] using hua
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact htr _ (by decide)
    · simp only [ExecCost.add]
      omega)
  simpa only [hheight] using hr'

private def exitSeed : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block exitBlock := symRunAux {} verify_block_13c8 0x13c8#64 11 exitSeed

abbrev exitClobbers : List Reg := [.x9, .x10, .x11, .x12, .x13, .x15, .x18]
abbrev exitRanges : List (Nat × Nat) := [(headerSlot.toNat, headerSlot.toNat + 8)]

/-- Pass the four limbs to the next layer and advance the header template. -/
theorem advance (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hpc : s.pc = 0x13c8#64) (hsp : s.getReg .x2 = stack)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 l.val)
    (hbuf : s.getMem answerSlot = 0x1180#64)
    (hhead : s.getMem headerSlot = BitVec.ofNat 64 (0x1020 + 256 * l.val))
    (ha : AnswerAt s a) :
    ∃ t, Steps verifyImage s 10 10 t ∧ t.pc = 0x10f4#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 (l.val + 1) ∧ t.getReg .x18 = 0x1180#64 ∧
      t.getMem headerSlot = BitVec.ofNat 64 (0x1020 + 256 * (l.val + 1)) ∧
      t.getReg .x10 = a.extractLsb' 0 64 ∧ t.getReg .x11 = a.extractLsb' 64 64 ∧
      t.getReg .x13 = a.extractLsb' 128 64 ∧ t.getReg .x15 = a.extractLsb' 192 64 ∧
      MemEqOutside exitRanges s t ∧ RegsPreserved exitClobbers s t := by
  let t := exitBlock.res.toState s
  have hb : s.getMem (stack + 24#64) = 0x1180#64 := hbuf
  have hb' : s.getMem 0xfdee98#64 = 0x1180#64 := hbuf
  have ho : ∀ o ∈ exitBlock.res.st.obl, o.holds s := by
    simp [exitBlock.res, Oblig.holds, E.eval, Addr.eval, hb'] <;> decide
  have hs := (symRunAux_sound {} verifyImage s verify_block_13c8 0x13c8#64 11 exitSeed
    exitBlock.res exitBlock codeAt_verify_block_13c8 ho).1
  have hi : exitSeed.toState s 0x13c8#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  rw [hi] at hs
  have hf : MemEqOutside exitRanges s t := by
    apply SymState.memEqOutside s
    intro kv hk w hw
    have hr := hw (headerSlot.toNat, headerSlot.toNat + 8) (by simp)
    simp only [exitBlock.res, List.mem_singleton] at hk
    subst kv
    change w ≠ headerSlot
    intro he
    rw [he] at hr
    omega
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨t, hs, rfl, ?_, hb, ?_, ?_, ?_, ?_, ?_, hf, ?_⟩
  · change s.getReg .x9 + 1#64 = _
    rw [h9]
    exact bv_ofNat_add _ 1
  · change s.getMem headerSlot + 256#64 = _
    rw [hhead]
    fin_cases l <;> rfl
  · change s.getMem (s.getMem (stack + 24#64)) = _
    rw [hb]
    exact h0
  · change s.getMem (s.getMem (stack + 24#64) + 8#64) = _
    rw [hb]
    exact h1
  · change s.getMem (s.getMem (stack + 24#64) + 16#64) = _
    rw [hb]
    exact h2
  · change s.getMem (s.getMem (stack + 24#64) + 24#64) = _
    rw [hb]
    exact h3
  · have hr : RegsPreserved (.x2 :: exitClobbers) s t :=
      SymState.regsPreserved (st := exitBlock.res.st) rfl s _
    intro r h
    by_cases hsp' : r = .x2
    · subst r
      exact hsp.symm
    · exact hr r (by simp [hsp', h])

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtClimb
