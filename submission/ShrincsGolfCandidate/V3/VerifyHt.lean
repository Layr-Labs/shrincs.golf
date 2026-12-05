import ShrincsGolfCandidate.V3.VerifyClimb
import ShrincsGolfCandidate.V3.VerifyDigits

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb VerifyDigits

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block layerSetup0 := pathRun {} image 0x1abc 60 0x19b0 (pin hashBases .x8 0)
shrincs_block layerSetup1 := pathRun {} image 0x1abc 60 0x19b0 (pin hashBases .x8 1)
shrincs_block layerSetup2 := pathRun {} image 0x1abc 60 0x19b0 (pin hashBases .x8 2)
shrincs_block layerSetup3 := pathRun {} image 0x1abc 60 0x19b0 (pin hashBases .x8 3)
shrincs_block digestReq := pathRun {} image 0 25 0x1abc hashBases
shrincs_block digestAnswer := pathRun {} image 0x1b1c 6 0x1b14 (pin SymState.init .x3 0x2200)
shrincs_block wotsRetry := symRunAux {} (Images.verifyCode.drop 749) 0x1bb4 5 (pin SymState.init .x3 0x2200)
shrincs_block wotsRetryReject := pathRun {} image 0x1e64 2 0x1bc8 SymState.init

private def layerSetupResult : Fin 4 → Result
  | ⟨0, _⟩ => layerSetup0.res
  | ⟨1, _⟩ => layerSetup1.res
  | ⟨2, _⟩ => layerSetup2.res
  | ⟨3, _⟩ => layerSetup3.res

def htTritOff : Fin 4 → Nat
  | ⟨0, _⟩ => 55
  | ⟨1, _⟩ => 76
  | ⟨2, _⟩ => 98
  | ⟨3, _⟩ => 118

def tritBase (l : Fin 4) : Word := BitVec.ofNat 64 (0x2500 + 8 * htTritOff l)

def maskedNode (nd : Node) : Node := (nd.1, (nd.2 <<< (1 : Nat)) >>> (1 : Nat))

structure LayerHead (s : MachineState) (layer : Fin 4) (treeIdx grpHi : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x19b0
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift layer)
  ctrMem : s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) = BitVec.ofNat 64 grpHi
  root : nodeAt s 0x2240 = cur

/-- Layer registers preserved through `digest_search` and `chains_run`. -/
structure ChainRegs (s : MachineState) (layer : Fin 4) (treeIdx : Nat) : Prop where
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = htTreeAddr treeIdx layer
  heightReg : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  chainCount : s.getReg .x20 = BitVec.ofNat 64 (htL layer)
  leafReg : s.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx layer)
  signature : s.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOff layer)
  countMem : s.getMem 0x24e0 = BitVec.ofNat 64 (htN layer)
  tritPtrMem : s.getMem 0x24b0 = tritBase layer

structure DigestLoopHead (s : MachineState) (layer : Fin 4) (treeIdx ctr ctrEnd : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x1abc
  regs : ChainRegs s layer treeIdx
  lowCount : s.getReg .x21 = BitVec.ofNat 64 (htLLo layer)
  highCount : s.getReg .x22 = BitVec.ofNat 64 (htLHi layer)
  lowLimit : s.getReg .x23 = BitVec.ofNat 64 (htLimLo layer)
  highLimit : s.getReg .x24 = BitVec.ofNat 64 (htLimHi layer)
  sumLimit : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer)
  ctrMem : s.getMem 0x24b8 = BitVec.ofNat 64 ctr
  ctrEndMem : s.getMem 0x24c0 = BitVec.ofNat 64 ctrEnd
  root : nodeAt s 0x2240 = cur

private theorem leafIndex_lt (treeIdx : Nat) (layer : Fin 4) : htLeafIdx treeIdx layer < 1024 := by
  have ht : htH layer ≤ 10 := by fin_cases layer <;> decide
  unfold htLeafIdx
  exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) ht)

private theorem indexReg (s : MachineState) (layer : Fin 4) (treeIdx : Nat)
    (ht : s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift layer)) (bound : treeIdx < 2 ^ 37) :
    ((layerSetupResult layer).toState s).getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx layer) ∧
    ((layerSetupResult layer).toState s).getReg .x9 = htTreeAddr treeIdx layer := by
  have small : treeIdx / 2 ^ layerShift layer < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by omega)
  have l : ((layerSetupResult layer).toState s).getReg .x26 =
      (s.getReg .x9 &&& BitVec.ofNat 64 (2 ^ htH layer - 1)) := by fin_cases layer <;> rfl
  have t : ((layerSetupResult layer).toState s).getReg .x9 = s.getReg .x9 >>> htH layer := by fin_cases layer <;> rfl
  constructor
  · rw [l, ht]
    apply BitVec.eq_of_toNat_eq
    have maskSmall : 2 ^ htH layer - 1 < 2 ^ 64 := by fin_cases layer <;> decide
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt maskSmall,
      Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (by have := leafIndex_lt treeIdx layer; omega : htLeafIdx treeIdx layer < 2 ^ 64)]
    rfl
  · rw [t, ht]
    apply BitVec.eq_of_toNat_eq
    have taSmall : treeIdx / 2 ^ (layerShift layer + htH layer) < 2 ^ 64 :=
      (Nat.div_le_self _ _).trans_lt (by omega)
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, htTreeAddr]
    rw [← pow_add, Nat.mod_eq_of_lt taSmall]

private theorem layer_setup {s : MachineState} {layer : Fin 4} {treeIdx grpHi : Nat} {cur : Node}
    (st : LayerHead s layer treeIdx grpHi cur) (ht : treeIdx < 2 ^ 37) (_hg : grpHi < 2 ^ 20) :
    let t := (layerSetupResult layer).toState s
    ∃ k c, k ≤ 55 ∧ c ≤ 60 ∧ Steps image s k c t ∧
      DigestLoopHead t layer treeIdx (8 * grpHi) (8 * grpHi + 8) cur ∧
      ∀ a : Word, a ≠ 0x24b0 → a ≠ 0x24b8 → a ≠ 0x24c0 → a ≠ 0x24e0 → t.getMem a = s.getMem a := by
  intro t
  have entry := pin_entry (hashBases_entry s _ st.pc st.src st.dst) st.layerReg
  have hsteps : Steps image s (layerSetupResult layer).steps (layerSetupResult layer).cycles t := by
    fin_cases layer
    · exact path_steps layerSetup0 trivial entry
    · exact path_steps layerSetup1 trivial entry
    · exact path_steps layerSetup2 trivial entry
    · exact path_steps layerSetup3 trivial entry
  have hidx := indexReg s layer treeIdx st.treeReg ht
  have memFrame : ∀ a : Word, a ≠ 0x24b0 → a ≠ 0x24b8 → a ≠ 0x24c0 → a ≠ 0x24e0 →
      t.getMem a = s.getMem a := by
    intro a h0 h1 h2 h3
    fin_cases layer
    all_goals
      apply Result.toState_getMem_frame
      intro p hp he
      simp only [layerSetupResult, layerSetup0.res, layerSetup1.res, layerSetup2.res, layerSetup3.res,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [Addr.eval] at he <;> subst a <;> contradiction
  have hctr : t.getMem 0x24b8 = BitVec.ofNat 64 (8 * grpHi) := by
    have hread : t.getMem 0x24b8 = s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) <<< (3 : Nat) := by
      fin_cases layer <;> rfl
    rw [hread, st.ctrMem, wordShl, Nat.mul_comm grpHi]
    rfl
  have hctrEnd : t.getMem 0x24c0 = BitVec.ofNat 64 (8 * grpHi + 8) := by
    have hread : t.getMem 0x24c0 = (s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * layer.val)) <<< (3 : Nat)) + 8 := by
      fin_cases layer <;> rfl
    rw [hread, st.ctrMem, wordShl, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add, Nat.mul_comm grpHi]
    simp only [Nat.reducePow]
  have hroot : nodeAt t 0x2240 = cur :=
    (Prod.ext (memFrame 0x2240 (by decide) (by decide) (by decide) (by decide))
      (memFrame 0x2248 (by decide) (by decide) (by decide) (by decide))).trans st.root
  refine ⟨(layerSetupResult layer).steps, (layerSetupResult layer).cycles, by fin_cases layer <;> decide,
    by fin_cases layer <;> decide, hsteps,
    ⟨by fin_cases layer <;> rfl, ?_, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl,
      by fin_cases layer <;> rfl, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl,
      hctr, hctrEnd, hroot⟩, memFrame⟩
  refine ⟨by fin_cases layer <;> rfl, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl,
    hidx.2, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl,
    hidx.1, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl, by fin_cases layer <;> rfl⟩

private theorem digest_header (layer leaf ctr : Nat)
    (hl : layer < 4) (hf : leaf < 1024) (hc : ctr < 2 ^ 24) :
    (36 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 12) |||
        (BitVec.ofNat 64 ctr <<< 24) = w0WotsDigest layer leaf ctr := by
  change ((BitVec.ofNat 64 36 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt hc]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem digest_packet {s : MachineState} {layer : Fin 4} {treeIdx ctr ctrEnd : Nat} {cur : Node}
    (st : DigestLoopHead s layer treeIdx ctr ctrEnd cur) (hc : ctr < 2 ^ 24) :
    hashInput (digestReq.res.toState s) =
      reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur := by
  let t := digestReq.res.toState s
  rw [hashInput_block1 t rfl rfl]
  change qBlock1 ((s.getReg .x8 <<< 8) ||| (36 : Word) ||| (s.getReg .x26 <<< 12) |||
      (s.getMem 0x24b8 <<< 24)) (s.getReg .x9) (s.getMem 0x2240) (s.getMem 0x2248) 0 0 0 0 = _
  rw [BitVec.or_comm (s.getReg .x8 <<< 8) (36 : Word)]
  rw [st.regs.layerReg, st.regs.leafReg, st.ctrMem, st.regs.treeReg,
    show s.getMem 0x2240 = cur.1 from congrArg Prod.fst st.root,
    show s.getMem 0x2248 = cur.2 from congrArg Prod.snd st.root,
    digest_header _ _ _ layer.isLt (leafIndex_lt _ _) hc]
  rfl

private theorem ChainRegs.afterDigits {s t : MachineState} {layer : Fin 4} {treeIdx : Nat}
    (regs : ChainRegs s layer treeIdx) (frame : CheckFrame s t) : ChainRegs t layer treeIdx :=
  ⟨(frame.1 _ (by decide)).trans regs.src, (frame.1 _ (by decide)).trans regs.dst,
    (frame.1 _ (by decide)).trans regs.layerReg, (frame.1 _ (by decide)).trans regs.treeReg,
    (frame.1 _ (by decide)).trans regs.heightReg, (frame.1 _ (by decide)).trans regs.radix,
    (frame.1 _ (by decide)).trans regs.chainCount, (frame.1 _ (by decide)).trans regs.leafReg,
    (frame.1 _ (by decide)).trans regs.signature, (frame.2 _ (by decide)).trans regs.countMem,
    (frame.2 _ (by decide)).trans regs.tritPtrMem⟩

private theorem digest_step (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {treeIdx ctr ctrEnd : Nat} {cur : Node} (st : DigestLoopHead s layer treeIdx ctr ctrEnd cur)
    (hc : ctr < 2 ^ 24) (hce : ctrEnd < 2 ^ 24) (_hlt : ctr < ctrEnd) :
    let q := reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur
    let ans := answer i q
    let w0 := ans.extractLsb' 0 64
    let w1 := ans.extractLsb' 64 64
    let w2 := ans.extractLsb' 128 64
    let w3 := ans.extractLsb' 192 64
    ∃ k c t, k ≤ 235 ∧ c ≤ 510 ∧ Trace image answer i s k c 1 1 t ∧
      (if wotsAccept layer w0 w1 w2 w3 then
        t.pc = 0x1bcc ∧ ChainRegs t layer treeIdx ∧
        (∀ j : Fin (htL layer), t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit layer w0 w1 j)) ∧
        ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
          t.getMem a = s.getMem a
      else if ctr + 1 < ctrEnd then
        DigestLoopHead t layer treeIdx (ctr + 1) ctrEnd cur ∧
        ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
          a ≠ 0x24b8 → t.getMem a = s.getMem a
      else
        t.pc = 0x1e64 ∧
        ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
          a ≠ 0x24b8 → t.getMem a = s.getMem a) := by
  intro q ans w0 w1 w2 w3
  let call := digestReq.res.toState s
  let after := writeHash call ans
  let head := digestAnswer.res.toState after
  have req : Steps image s 21 21 call :=
    path_steps digestReq trivial (hashBases_entry s _ st.pc st.regs.src st.regs.dst)
  have hcall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall digestReq trivial rfl) rfl (hashArguments_fixed call rfl rfl rfl)
      (digest_packet st hc) (by change 0 < 6; decide)
  have loadStep : Steps image after 2 2 head :=
    path_steps digestAnswer trivial (pin_entry (init_entry after rfl) rfl)
  have preFrame : ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → head.getMem a = s.getMem a := by
    intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call ans a 0x2200 rfl (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
    exact result_frame_outside_constants digestReq.res s 0x2000 0x2040 a (by omega) (by decide)
  have ws (a : Word) := writeHash_words call ans 0x2200 rfl a
  have headChainRegs : ChainRegs head layer treeIdx :=
    ⟨rfl, rfl, st.regs.layerReg, st.regs.treeReg, st.regs.heightReg, st.regs.radix,
      st.regs.chainCount, st.regs.leafReg, st.regs.signature,
      (preFrame 0x24e0 (by decide)).trans st.regs.countMem,
      (preFrame 0x24b0 (by decide)).trans st.regs.tritPtrMem⟩
  have checkHead : DigitCheckHead head layer w0 w1 w2 w3 :=
    ⟨rfl, rfl, (by change after.getMem 0x2200 = _; rw [ws]; rfl),
      (by change after.getMem 0x2208 = _; rw [ws]; rfl),
      (by change after.getMem 0x2210 = _; rw [ws]; rfl),
      (by change after.getMem 0x2218 = _; rw [ws]; rfl),
      st.regs.radix, st.lowCount, st.highCount, st.lowLimit, st.highLimit, st.sumLimit⟩
  obtain ⟨kd, cd, checked, kdb, cdb, checkPath, checkPc, checkFrame, computed⟩ := digits_check checkHead
  have checkedRegs : ChainRegs checked layer treeIdx := headChainRegs.afterDigits checkFrame
  have checkedFrame : ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
      checked.getMem a = s.getMem a := by
    intro a ha
    exact (checkFrame.2 a (by omega)).trans (preFrame a (by omega))
  have before := Trace.ordinary req (hcall.trans (.ofSteps (loadStep.trans checkPath)))
  by_cases accept : wotsAccept layer w0 w1 w2 w3 = true
  · simp only [accept, ↓reduceIte]
    exact ⟨_, _, checked, by omega, by omega, before, checkPc.trans (if_pos accept),
      checkedRegs, computed accept, checkedFrame⟩
  · have hfalseAcc : wotsAccept layer w0 w1 w2 w3 = false := Bool.eq_false_iff.mpr accept
    simp only [hfalseAcc, Bool.false_eq_true, ↓reduceIte]
    let r := wotsRetry.res.toState checked
    have stepRetry : Steps image checked 5 5 r := block_steps wotsRetry
      (codeAt_drop image 0x1bb4 749 rfl (by decide)) trivial
      (pin_entry (init_entry checked (checkPc.trans (if_neg accept))) checkedRegs.dst)
    have rCtr : r.getMem 0x24b8 = BitVec.ofNat 64 (ctr + 1) := by
      change checked.getMem 0x24b8 + BitVec.ofNat 64 1 = _
      rw [checkedFrame 0x24b8 (by decide), st.ctrMem, ofNat64_add]
    have rCtrEnd : r.getMem 0x24c0 = BitVec.ofNat 64 ctrEnd := by
      change checked.getMem 0x24c0 = _
      rw [checkedFrame 0x24c0 (by decide), st.ctrEndMem]
    have rPc : r.pc = if ctr + 1 < ctrEnd then 0x1abc else 0x1bc8 := by
      change (if BitVec.ult (checked.getMem 0x24b8 + 1#64) (checked.getMem 0x24c0) then
        (0x1abc : Word) else 0x1bc8) = _
      rw [show checked.getMem 0x24b8 + 1#64 = BitVec.ofNat 64 (ctr + 1) from rCtr,
        show checked.getMem 0x24c0 = BitVec.ofNat 64 ctrEnd from rCtrEnd,
        wordUlt (by omega) (by omega)]
      by_cases h : ctr + 1 < ctrEnd <;> simp [h]
    have rFrame : ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
        a ≠ 0x24b8 → r.getMem a = s.getMem a := by
      intro a ha hne
      change (if a = 0x24b8 then _ else checked.getMem a) = s.getMem a
      rw [if_neg hne]
      exact checkedFrame a ha
    by_cases hmore : ctr + 1 < ctrEnd
    · simp only [hmore, ↓reduceIte]
      have rRegs : ChainRegs r layer treeIdx :=
        ⟨checkedRegs.src, rfl, checkedRegs.layerReg, checkedRegs.treeReg,
          checkedRegs.heightReg, checkedRegs.radix, checkedRegs.chainCount,
          checkedRegs.leafReg, checkedRegs.signature,
          (by change checked.getMem 0x24e0 = _; exact checkedRegs.countMem),
          (by change checked.getMem 0x24b0 = _; exact checkedRegs.tritPtrMem)⟩
      have rRoot : nodeAt r 0x2240 = cur :=
        (Prod.ext (rFrame 0x2240 (by decide) (by decide))
          (rFrame 0x2248 (by decide) (by decide))).trans st.root
      exact ⟨_, _, r, by omega, by omega, before.trans (.ofSteps stepRetry),
        ⟨rPc.trans (if_pos hmore), rRegs,
          (checkFrame.1 .x21 (by decide)).trans st.lowCount,
          (checkFrame.1 .x22 (by decide)).trans st.highCount,
          (checkFrame.1 .x23 (by decide)).trans st.lowLimit,
          (checkFrame.1 .x24 (by decide)).trans st.highLimit,
          (checkFrame.1 .x25 (by decide)).trans st.sumLimit,
          rCtr, rCtrEnd, rRoot⟩, rFrame⟩
    · simp only [hmore, ↓reduceIte]
      let rej := wotsRetryReject.res.toState r
      have stepRej : Steps image r 1 1 rej :=
        path_steps wotsRetryReject trivial (init_entry r (rPc.trans (if_neg hmore)))
      exact ⟨_, _, rej, by omega, by omega, before.trans (.ofSteps (stepRetry.trans stepRej)),
        rfl, rFrame⟩

def digestSearchOn (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word) (cur : Node) :
    (fuel ctr : Nat) → Option (Nat × BitVec 256) × Nat
  | 0, _ => (none, 0)
  | fuel + 1, ctr =>
    let ans := answer i (reqWotsDigest l.val leaf ctr tree cur)
    if wotsAcceptAns l ans then (some (ctr, ans), 1)
    else
      let tail := digestSearchOn answer (i + 1) l leaf tree cur fuel (ctr + 1)
      (tail.1, 1 + tail.2)

theorem digestSearchOn_const (h : Hash) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word) (cur : Node)
    (fuel ctr : Nat) :
    let out := digestSearchOn (fun _ => h) i l leaf tree cur fuel ctr
    out.1.map Prod.fst =
      findCtrAux (fun c => wotsAcceptAns l (h (reqWotsDigest l.val leaf c tree cur))) fuel ctr ∧
    out.2 =
      findCtrSteps (fun c => wotsAcceptAns l (h (reqWotsDigest l.val leaf c tree cur))) fuel ctr := by
  induction fuel generalizing i ctr with
  | zero => simp [digestSearchOn, findCtrAux, findCtrSteps]
  | succ fuel ih =>
    dsimp only
    rw [digestSearchOn, findCtrAux, findCtrSteps]
    dsimp only
    by_cases hacc : wotsAcceptAns l (h (reqWotsDigest l.val leaf ctr tree cur)) = true
    · simp [hacc]
    · have hf : wotsAcceptAns l (h (reqWotsDigest l.val leaf ctr tree cur)) = false :=
        Bool.eq_false_iff.mpr hacc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (i + 1) (ctr + 1)
      exact ⟨hih.1, congrArg (1 + ·) hih.2⟩

private theorem digest_search (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {treeIdx ctr ctrEnd : Nat} {cur : Node} (st : DigestLoopHead s layer treeIdx ctr ctrEnd cur)
    (fuel : Nat) (hpos : 0 < fuel) (hfit : ctr + fuel = ctrEnd) (hce : ctrEnd < 2 ^ 24) :
    let out := digestSearchOn answer i layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur fuel ctr
    ∃ k c t, k ≤ 235 * fuel ∧ c ≤ 510 * fuel ∧ Trace image answer i s k c out.2 out.2 t ∧
      (match out.1 with
      | none => t.pc = 0x1e64 ∧
        ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
          a ≠ 0x24b8 → t.getMem a = s.getMem a
      | some (_, ans) =>
        let w0 := ans.extractLsb' 0 64
        let w1 := ans.extractLsb' 64 64
        wotsAcceptAns layer ans = true ∧
        t.pc = 0x1bcc ∧ ChainRegs t layer treeIdx ∧
        (∀ j : Fin (htL layer), t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit layer w0 w1 j)) ∧
        ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x2320) ∨ 0x23d0 ≤ a.toNat →
          a ≠ 0x24b8 → t.getMem a = s.getMem a) := by
  induction fuel generalizing i ctr s with
  | zero => omega
  | succ fuel ih =>
    let q := reqWotsDigest layer.val (htLeafIdx treeIdx layer) ctr (htTreeAddr treeIdx layer) cur
    let ans := answer i q
    let w0 := ans.extractLsb' 0 64
    let w1 := ans.extractLsb' 64 64
    let w2 := ans.extractLsb' 128 64
    let w3 := ans.extractLsb' 192 64
    have hacc : wotsAcceptAns layer ans = wotsAccept layer w0 w1 w2 w3 := rfl
    obtain ⟨k, c, m, kb, cb, stepTrace, next⟩ := digest_step answer i st (by omega) hce (by omega)
    by_cases accept : wotsAccept layer w0 w1 w2 w3 = true
    · rw [if_pos accept] at next
      have outEq : digestSearchOn answer i layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur
          (fuel + 1) ctr = (some (ctr, ans), 1) := by
        rw [digestSearchOn]
        change (if wotsAcceptAns layer ans then (some (ctr, ans), 1) else _) = _
        rw [hacc, if_pos accept]
      dsimp only
      rw [outEq]
      refine ⟨k, c, m, by omega, by omega, stepTrace, hacc ▸ accept, next.1, next.2.1, next.2.2.1,
        fun a ha _ => next.2.2.2 a ha⟩
    · rw [if_neg accept] at next
      have outEq : digestSearchOn answer i layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur
          (fuel + 1) ctr =
          let tail := digestSearchOn answer (i + 1) layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur
            fuel (ctr + 1)
          (tail.1, 1 + tail.2) := by
        rw [digestSearchOn]
        change (if wotsAcceptAns layer ans then _ else _) = _
        rw [hacc, if_neg accept]
      dsimp only
      rw [outEq]
      cases fuel with
      | zero =>
        have hfalse : ¬ ctr + 1 < ctrEnd := by omega
        rw [if_neg hfalse] at next
        have tailEq : digestSearchOn answer (i + 1) layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur
            0 (ctr + 1) = (none, 0) := rfl
        rw [tailEq]
        exact ⟨k, c, m, by omega, by omega, stepTrace, next⟩
      | succ fuel' =>
        have hmore : ctr + 1 < ctrEnd := by omega
        rw [if_pos hmore] at next
        obtain ⟨kr, cr, t, krb, crb, rest, done⟩ := ih (i + 1) (ctr := ctr + 1) (s := m) next.1 (by omega) (by omega)
        have path := (stepTrace.trans rest).costs rfl rfl rfl rfl
        refine ⟨_, _, t, by omega, by omega, path, ?_⟩
        cases hres : (digestSearchOn answer (i + 1) layer (htLeafIdx treeIdx layer) (htTreeAddr treeIdx layer) cur
            (fuel' + 1) (ctr + 1)).1 with
        | none =>
          rw [hres] at done
          exact ⟨done.1, fun a ha hn => (done.2 a ha hn).trans (next.2 a ha hn)⟩
        | some p =>
          rw [hres] at done
          exact ⟨done.1, done.2.1, done.2.2.1, done.2.2.2.1,
            fun a ha hn => (done.2.2.2.2 a ha hn).trans (next.2 a ha hn)⟩

shrincs_block initChains := pathRun {} image 0x1bd8 6 0x1bcc (pin SymState.init .x3 0x2200)
shrincs_block chainBranch := symRunAux {} (Images.verifyCode.drop 758) 0x1bd8 1 SymState.init
shrincs_block readChain := pathRun {noAlias := true} image 0x1c1c 20 0x1bdc (pin SymState.init .x3 0x2200)
shrincs_block writeEnd := pathRun {noAlias := true} image 0x1bd8 18 0x1cb0 (pin SymState.init .x3 0x2200)

structure ChainsHead (s : MachineState) (layer : Fin 4) (treeIdx chain : Nat) : Prop where
  pc : s.pc = 0x1bd8
  regs : ChainRegs s layer treeIdx
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepLimit : s.getReg .x22 = BitVec.ofNat 64 (htW layer - 1)

private theorem wSmall (layer : Fin 4) : htW layer < 67 := by fin_cases layer <;> decide
private theorem lSmall (layer : Fin 4) : htL layer ≤ 22 := by fin_cases layer <;> decide
private theorem sigOff_small (layer : Fin 4) : 0x80 + htSigOff layer + 16 * htL layer ≤ 0x2000 := by
  fin_cases layer <;> decide
private theorem tritOff_small (layer : Fin 4) : 0x2500 + 8 * htTritOff layer + 8 * htL layer < 0x3800 := by
  fin_cases layer <;> decide

private theorem w_minus_one (layer : Fin 4) :
    BitVec.ofNat 64 (htW layer) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW layer - 1) := by
  fin_cases layer <;> decide

private def ChainFrameMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x3800) ∨ 0x3960 ≤ a.toNat →
    a ≠ 0x24c8 → a ≠ 0x24d8 → t.getMem a = s.getMem a

private theorem ChainFrameMem.trans {s t u : MachineState}
    (first : ChainFrameMem s t) (last : ChainFrameMem t u) : ChainFrameMem s u :=
  fun a ha hb hc => (last a ha hb hc).trans (first a ha hb hc)

private theorem init_chains (s : MachineState) (l : Fin 4) (treeIdx : Nat)
    (pc : s.pc = 0x1bcc) (st : ChainRegs s l treeIdx) :
    let t := initChains.res.toState s
    Steps image s 3 3 t ∧ ChainsHead t l treeIdx 0 ∧ t.getMem 0x24c8 = 0 ∧ ChainFrameMem s t := by
  let t := initChains.res.toState s
  have hlim : t.getReg .x22 = BitVec.ofNat 64 (htW l - 1) := by
    change s.getReg .x19 + 0xffffffffffffffff#64 = _
    rw [st.radix, w_minus_one]
  have tDst : t.getReg .x3 = 0x2200 := rfl
  have tCount : t.getMem 0x24e0 = BitVec.ofNat 64 (htN l) := by
    dsimp only [t, initChains.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
    rw [if_neg (by decide)]; exact st.countMem
  have tPtr : t.getMem 0x24b0 = tritBase l := by
    dsimp only [t, initChains.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
    rw [if_neg (by decide)]; exact st.tritPtrMem
  have tRegs : ChainRegs t l treeIdx :=
    ⟨st.src, tDst, st.layerReg, st.treeReg, st.heightReg, st.radix, st.chainCount,
      st.leafReg, st.signature, tCount, tPtr⟩
  exact ⟨path_steps initChains trivial (pin_entry (init_entry s pc) st.dst),
    ⟨rfl, tRegs, rfl, hlim⟩, rfl, fun _ _ h _ => if_neg h⟩

private theorem chainBranch_step (s : MachineState) {l : Fin 4} {treeIdx c : Nat}
    (st : ChainsHead s l treeIdx c) (hc : c ≤ htL l) :
    let t := chainBranch.res.toState s
    Steps image s 1 1 t ∧ t.pc = (if c < htL l then 0x1bdc else 0x1ce8) := by
  have hl := lSmall l
  refine ⟨block_steps chainBranch (codeAt_drop image 0x1bd8 758 rfl (by decide)) trivial (init_entry s st.pc), ?_⟩
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x20) then (0x1ce8 : Word) else 0x1bdc) = _
  rw [st.chainReg, st.regs.chainCount, wordUlt (by omega) (by omega)]
  by_cases h : c < htL l <;> simp [h]

def chainCalls (layer : Fin 4) (w0 w1 : Word) (c : Nat) : Nat :=
  if h : c < htL layer then htW layer - 1 - extractDigit layer w0 w1 ⟨c, h⟩ else 0

def chainStartIdx (layer : Fin 4) (w0 w1 : Word) (base : Nat) : Nat → Nat
  | 0 => base
  | k + 1 => chainStartIdx layer w0 w1 base k + chainCalls layer w0 w1 k

private theorem chainStartIdx_add (layer : Fin 4) (w0 w1 : Word) (base k : Nat) :
    chainStartIdx layer w0 w1 base k = base + ∑ j ∈ Finset.range k, chainCalls layer w0 w1 j := by
  induction k with
  | zero => simp [chainStartIdx]
  | succ k ih => rw [chainStartIdx, ih, Finset.sum_range_succ, Nat.add_assoc]

def wotsEndsOn (answer : Tape) (base : Nat) (layer : Fin 4) (treeIdx : Nat) (w0 w1 : Word)
    (sig : HtLayerSig layer) (c : Fin (htL layer)) : Node129 :=
  let d := extractDigit layer w0 w1 c
  wotsChainOn answer layer (htLeafIdx treeIdx layer) c.val (htTreeAddr treeIdx layer)
    (htW layer - 1 - d) (chainStartIdx layer w0 w1 base c.val) d (sig.wots c)

private theorem chain_step (answer : Tape) (base : Nat) (l : Fin 4) (treeIdx : Nat)
    (w0 w1 : Word) (sig : HtLayerSig l) (c : Nat) (hc : c < htL l)
    {s : MachineState} (st : ChainsHead s l treeIdx c)
    (digits : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l w0 w1 j))
    (wotsMem : ∀ j : Fin (htL l),
      maskedNode (nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 (sig.wots j))
    (tritMem : ∀ j : Fin (htL l),
      s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 (sig.wots j).2.2)
    (prevEnds : ∀ j : Fin c,
      nodeAt s (BitVec.ofNat 64 (0x3800 + 16 * j.val)) =
        node129To128 (wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩))
    (prevMask : s.getMem 0x24c8 =
      wotsTopMask (fun j : Fin c => wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩)) :
    let n := chainCalls l w0 w1 c
    let i := chainStartIdx l w0 w1 base c
    ∃ t, Trace image answer i s (32 + 37 * n) (32 + 175 * n) n n t ∧
      ChainsHead t l treeIdx (c + 1) ∧
      (∀ j : Fin (c + 1),
        nodeAt t (BitVec.ofNat 64 (0x3800 + 16 * j.val)) =
          node129To128 (wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩)) ∧
      t.getMem 0x24c8 =
        wotsTopMask (fun j : Fin (c + 1) => wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩) ∧
      ChainFrameMem s t := by
  intro n i
  have hl := lSmall l
  have hw := wSmall l
  have size : MEMORY_BYTES = 16777216 := rfl
  have hsigLim := sigOff_small l
  have hsigMod : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  have htritLim := tritOff_small l
  let cf : Fin (htL l) := ⟨c, hc⟩
  let d := extractDigit l w0 w1 cf
  have hd : d ≤ htW l - 1 := by
    have := extractDigit_lt_w l w0 w1 cf
    omega
  have hn : n = htW l - 1 - d := dif_pos hc
  let b := chainBranch.res.toState s
  have stepB := chainBranch_step s st hc.le
  have bPc : b.pc = 0x1bdc := stepB.2.trans (if_pos hc)
  have bRegs : ChainRegs b l treeIdx :=
    ⟨st.regs.src, st.regs.dst, st.regs.layerReg, st.regs.treeReg, st.regs.heightReg,
      st.regs.radix, st.regs.chainCount, st.regs.leafReg, st.regs.signature,
      st.regs.countMem, st.regs.tritPtrMem⟩
  have bChain : b.getReg .x21 = BitVec.ofNat 64 c := st.chainReg
  have bStepLim : b.getReg .x22 = BitVec.ofNat 64 (htW l - 1) := st.stepLimit
  let r := readChain.res.toState b
  have bReg (reg : Reg) : b.getReg reg = s.getReg reg := by cases reg <;> rfl
  have bMem (a : Word) : b.getMem a = s.getMem a := rfl
  have sll4 : (b.getReg .x21 <<< ((4#64).toNat % 64)) = BitVec.ofNat 64 (16 * c) := by
    change b.getReg .x21 <<< (4 : Nat) = _
    rw [bReg, st.chainReg, wordShl, Nat.mul_comm c, show 2 ^ 4 = 16 from rfl]
  have sll3 : (b.getReg .x21 <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (8 * c) := by
    change b.getReg .x21 <<< (3 : Nat) = _
    rw [bReg, st.chainReg, wordShl, Nat.mul_comm c, show 2 ^ 3 = 8 from rfl]
  have sigAddrEq : b.getReg .x27 + (b.getReg .x21 <<< ((4#64).toNat % 64)) =
      BitVec.ofNat 64 (0x80 + htSigOff l + 16 * c) := by
    rw [bReg, st.regs.signature, sll4, ofNat64_add]
  have tritAddrEq : b.getMem 0x24b0#64 + (b.getReg .x21 <<< ((3#64).toNat % 64)) =
      BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + c)) := by
    rw [bMem, show (0x24b0#64 : Word) = 0x24b0 from rfl, st.regs.tritPtrMem, sll3]
    unfold tritBase
    rw [ofNat64_add, show 0x2500 + 8 * htTritOff l + 8 * c = 0x2500 + 8 * (htTritOff l + c) by omega]
  have digitAddrEq : (b.getReg .x21 <<< ((3#64).toNat % 64)) + 0x2320#64 = Half.addr c := by
    rw [sll3, BitVec.add_comm, show (0x2320#64 : Word) = BitVec.ofNat 64 0x2320 from rfl, ofNat64_add]
    rfl
  have readObl : readChain.res.obligs b := by
    simp only [readChain.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [digitAddrEq, tritAddrEq, sigAddrEq,
      show BitVec.ofNat 64 (0x80 + htSigOff l + 16 * c) + 8#64 =
        BitVec.ofNat 64 (0x80 + htSigOff l + 16 * c + 8) from ofNat64_add _ _]
    simp only [BitVec.add_zero]
    refine ⟨?_, validDword (0x2320 + 8 * c) (by omega) (by omega),
      validDword (0x2500 + 8 * (htTritOff l + c)) (by omega) (by omega),
      validDword (0x80 + htSigOff l + 16 * c + 8) (by omega) (by omega),
      validDword (0x80 + htSigOff l + 16 * c) (by omega) (by omega)⟩
    intro eq
    have := congrArg BitVec.toNat eq
    rw [Half.addr_toNat _ (by omega)] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  have stepR : Steps image b 16 16 r :=
    path_steps readChain readObl (pin_entry (init_entry b bPc) bRegs.dst)
  have rFrame (a : Word) (hne : a ≠ 0x24d8) : r.getMem a = b.getMem a := by
    apply Result.toState_getMem_frame
    intro p hp he
    simp only [readChain.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    dsimp only [Addr.eval] at he
    exact hne (he.trans rfl)
  have rRegs : ChainRegs r l treeIdx :=
    ⟨bRegs.src, (rfl : r.getReg .x3 = 0x2200), bRegs.layerReg, bRegs.treeReg, bRegs.heightReg,
      bRegs.radix, bRegs.chainCount, bRegs.leafReg, bRegs.signature,
      (rFrame 0x24e0 (by decide)).trans bRegs.countMem,
      (rFrame 0x24b0 (by decide)).trans bRegs.tritPtrMem⟩
  have rwots := wotsMem cf
  have rLo : r.getReg .x23 = (sig.wots cf).1 := by
    change b.getMem (b.getReg .x27 + (b.getReg .x21 <<< ((4#64).toNat % 64))) = _
    rw [sigAddrEq, bMem]
    exact congrArg Prod.fst rwots
  have rHi : r.getReg .x24 = (sig.wots cf).2.1.zeroExtend 64 := by
    change (b.getMem (b.getReg .x27 + (b.getReg .x21 <<< ((4#64).toNat % 64)) + 8#64) <<< (1 : Nat)) >>> (1 : Nat) = _
    rw [sigAddrEq, bMem]
    exact congrArg Prod.snd rwots
  have rTop : r.getMem 0x24d8 = topBit64 (sig.wots cf).2.2 := by
    simp only [r, readChain.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      show (0x24d8 : Word) = 0x24d8#64 from rfl, if_pos rfl]
    rw [tritAddrEq, bMem]
    exact tritMem cf
  have rDigit : r.getReg .x25 = BitVec.ofNat 64 d := by
    change b.getMem ((b.getReg .x21 <<< ((3#64).toNat % 64)) + 0x2320#64) = _
    rw [digitAddrEq, bMem]
    exact digits cf
  have whead : WotsHead r l (htLeafIdx treeIdx l) c d (htTreeAddr treeIdx l) (sig.wots cf) :=
    ⟨rfl, rRegs.src, rRegs.dst, rRegs.layerReg, rRegs.leafReg, bChain, rDigit, bStepLim,
      rRegs.treeReg, rLo, rHi, rTop⟩
  obtain ⟨u, loopTrace, uPc, uSrc, uDst, uLayer, uLeaf, uChain, uStepLim, uTree, uNd, uTop, uFrame⟩ :=
    wots_loop answer l (htLeafIdx treeIdx l) c (htTreeAddr treeIdx l)
      (leafIndex_lt treeIdx l) (by omega) n i d (by omega) r (sig.wots cf) whead
  have rFrameS (a : Word) (hne : a ≠ 0x24d8) : r.getMem a = s.getMem a :=
    (rFrame a hne).trans (bMem a)
  have uOutFrame : ChainFrameMem s u := by
    intro a ha h24c8 h24d8
    have ha1 : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat := by omega
    have ha2 : a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat := by omega
    exact (uFrame.mem a ha1 ha2 h24d8).trans (rFrameS a h24d8)
  have uRegs : ChainRegs u l treeIdx :=
    ⟨uSrc, uDst, uLayer, uTree, (uFrame.regs .x18 (by decide)).trans rRegs.heightReg,
      (uFrame.regs .x19 (by decide)).trans rRegs.radix, (uFrame.regs .x20 (by decide)).trans rRegs.chainCount,
      uLeaf, (uFrame.regs .x27 (by decide)).trans rRegs.signature,
      (uFrame.mem 0x24e0 (by decide) (by decide) (by decide)).trans rRegs.countMem,
      (uFrame.mem 0x24b0 (by decide) (by decide) (by decide)).trans rRegs.tritPtrMem⟩
  let t := writeEnd.res.toState u
  have uSll4 : (u.getReg .x21 <<< ((4#64).toNat % 64)) = BitVec.ofNat 64 (16 * c) := by
    change u.getReg .x21 <<< (4 : Nat) = _
    rw [uChain, wordShl, Nat.mul_comm c, show 2 ^ 4 = 16 from rfl]
  have uOutAddr : (u.getReg .x21 <<< ((4#64).toNat % 64)) + 0x3800#64 = BitVec.ofNat 64 (0x3800 + 16 * c) := by
    rw [uSll4, BitVec.add_comm, show (0x3800#64 : Word) = BitVec.ofNat 64 0x3800 from rfl, ofNat64_add]
  have uOutHi : (u.getReg .x21 <<< ((4#64).toNat % 64)) + 0x3808#64 = BitVec.ofNat 64 (0x3800 + 16 * c + 8) := by
    rw [uSll4, BitVec.add_comm, show (0x3808#64 : Word) = BitVec.ofNat 64 0x3808 from rfl, ofNat64_add]
    congr 1; omega
  have writeObl : writeEnd.res.obligs u := by
    simp only [writeEnd.res, Result.obligs, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, BinOp.eval]
    rw [uOutAddr, uOutHi]
    refine ⟨show BitVec.ofNat 64 0x24c8 ≠ BitVec.ofNat 64 (0x3800 + 16 * c) from ofNat64_ne (by decide) (by omega) (by omega),
      show BitVec.ofNat 64 0x24c8 ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) from ofNat64_ne (by decide) (by omega) (by omega),
      show BitVec.ofNat 64 0x24d8 ≠ BitVec.ofNat 64 (0x3800 + 16 * c) from ofNat64_ne (by decide) (by omega) (by omega),
      show BitVec.ofNat 64 0x24d8 ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) from ofNat64_ne (by decide) (by omega) (by omega),
      validDword (0x3800 + 16 * c + 8) (by omega) (by omega),
      validDword (0x3800 + 16 * c) (by omega) (by omega)⟩
  have stepW : Steps image u 14 14 t :=
    path_steps writeEnd writeObl (pin_entry (init_entry u uPc) uDst)
  have all := Trace.ordinary (stepB.1.trans stepR) (loopTrace.trans (.ofSteps stepW))
  have tFrame (a : Word) (hc8 : a ≠ 0x24c8)
      (hlo : a ≠ BitVec.ofNat 64 (0x3800 + 16 * c))
      (hhi : a ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8)) :
      t.getMem a = u.getMem a := by
    apply Result.toState_getMem_frame
    intro p hp he
    simp only [writeEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [Addr.eval] at he; exact hc8 (he.trans rfl)
    · dsimp only [Addr.eval, BinOp.eval, E.eval] at he
      rw [uOutHi] at he
      exact hhi he
    · dsimp only [Addr.eval, BinOp.eval, E.eval] at he
      rw [uOutAddr] at he
      exact hlo he
  have h24e0Lo : (0x24e0 : Word) ≠ BitVec.ofNat 64 (0x3800 + 16 * c) :=
    show BitVec.ofNat 64 0x24e0 ≠ _ from ofNat64_ne (by decide) (by omega) (by omega)
  have h24e0Hi : (0x24e0 : Word) ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) :=
    show BitVec.ofNat 64 0x24e0 ≠ _ from ofNat64_ne (by decide) (by omega) (by omega)
  have h24b0Lo : (0x24b0 : Word) ≠ BitVec.ofNat 64 (0x3800 + 16 * c) :=
    show BitVec.ofNat 64 0x24b0 ≠ _ from ofNat64_ne (by decide) (by omega) (by omega)
  have h24b0Hi : (0x24b0 : Word) ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) :=
    show BitVec.ofNat 64 0x24b0 ≠ _ from ofNat64_ne (by decide) (by omega) (by omega)
  have tRegs : ChainRegs t l treeIdx :=
    ⟨uRegs.src, (rfl : t.getReg .x3 = 0x2200), uRegs.layerReg, uRegs.treeReg, uRegs.heightReg,
      uRegs.radix, uRegs.chainCount, uRegs.leafReg, uRegs.signature,
      (tFrame 0x24e0 (by decide) h24e0Lo h24e0Hi).trans uRegs.countMem,
      (tFrame 0x24b0 (by decide) h24b0Lo h24b0Hi).trans uRegs.tritPtrMem⟩
  have tMemFrame : ChainFrameMem s t := by
    intro a ha h24c8 h24d8
    have hlo : a ≠ BitVec.ofNat 64 (0x3800 + 16 * c) := by
      intro eq; rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hhi : a ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) := by
      intro eq; rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    exact (tFrame a h24c8 hlo hhi).trans (uOutFrame a ha h24c8 h24d8)
  have u24c8 : u.getMem 0x24c8 = s.getMem 0x24c8 :=
    (uFrame.mem 0x24c8 (by decide) (by decide) (by decide)).trans (rFrameS 0x24c8 (by decide))
  have uTop' : u.getMem 0x24d8 =
      topBit64 (wotsEndsOn answer base l treeIdx w0 w1 sig cf).2.2 := by
    rw [uTop]
    simp only [wotsEndsOn, n, i, d, cf, hn]
  have tMask : t.getMem 0x24c8 =
      wotsTopMask (fun j : Fin (c + 1) => wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩) := by
    have hcalc : t.getMem 0x24c8 = u.getMem 0x24c8 ||| (u.getMem 0x24d8 <<< ((u.getReg .x21 <<< ((1#64).toNat % 64)).toNat % 64)) := by
      simp only [t, writeEnd.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        show (0x24c8 : Word) = 0x24c8#64 from rfl, if_pos rfl]
      rfl
    have hshift : (u.getReg .x21 <<< ((1#64).toNat % 64)).toNat % 64 = 2 * c := by
      change (u.getReg .x21 <<< (1 : Nat)).toNat % 64 = _
      rw [uChain, wordShl, Nat.mul_comm c, show 2 ^ 1 = 2 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hcalc, u24c8, prevMask, uTop', hshift]
    have hsnoc := wotsTopMask_snoc (fun j : Fin (c + 1) => wotsEndsOn answer base l treeIdx w0 w1 sig ⟨j.val, by omega⟩)
      (by omega)
    exact hsnoc
  refine ⟨t, all.costs (by omega) (by omega) rfl rfl, ⟨rfl, tRegs, ?_, uStepLim⟩, ?_, tMask, tMemFrame⟩
  · change u.getReg .x21 + 1#64 = _
    rw [uChain, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat64_add]
  · intro j
    have hj := j.isLt
    by_cases hlast : j.val = c
    · have hlt2 : j.val < htL l := by omega
      have hsub : (⟨j.val, by omega⟩ : Fin (htL l)) = cf := Fin.ext hlast
      rw [hsub, hlast]
      have addrLo : BitVec.ofNat 64 (0x3800 + 16 * c) ≠ BitVec.ofNat 64 0x24c8 :=
        ofNat64_ne (by omega) (by decide) (by omega)
      have addrHi2 : BitVec.ofNat 64 (0x3800 + 16 * c + 8) ≠ BitVec.ofNat 64 0x24c8 :=
        ofNat64_ne (by omega) (by decide) (by omega)
      have addrNe2 : BitVec.ofNat 64 (0x3800 + 16 * c) ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) :=
        ofNat64_ne (by omega) (by omega) (by omega)
      have tLo : t.getMem (BitVec.ofNat 64 (0x3800 + 16 * c)) = u.getReg .x23 := by
        simp only [t, writeEnd.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval]
        rw [uOutHi, uOutAddr, if_neg addrLo, if_neg addrNe2, if_pos rfl]
      have tHi : t.getMem (BitVec.ofNat 64 (0x3800 + 16 * c) + 8#64) = u.getReg .x24 := by
        simp only [t, writeEnd.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval]
        rw [show BitVec.ofNat 64 (0x3800 + 16 * c) + 8#64 = BitVec.ofNat 64 (0x3800 + 16 * c + 8) from
          ofNat64_add _ _, uOutHi, if_neg addrHi2, if_pos rfl]
      change (t.getMem (BitVec.ofNat 64 (0x3800 + 16 * c)),
        t.getMem (BitVec.ofNat 64 (0x3800 + 16 * c) + 8#64)) = _
      rw [tLo, tHi, uNd]
      simp only [wotsEndsOn, n, i, d, cf, hn]
    · have hp : j.val < c := by omega
      have hjLim : j.val < 22 := by omega
      have keepAddr (off : Nat) (hoff : off ≤ 8) :
          t.getMem (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)) =
          s.getMem (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)) := by
        have hneC8 : BitVec.ofNat 64 (0x3800 + 16 * j.val + off) ≠ BitVec.ofNat 64 0x24c8 :=
          ofNat64_ne (by omega) (by decide) (by omega)
        have hneD8 : BitVec.ofNat 64 (0x3800 + 16 * j.val + off) ≠ BitVec.ofNat 64 0x24d8 :=
          ofNat64_ne (by omega) (by decide) (by omega)
        have hneLo : BitVec.ofNat 64 (0x3800 + 16 * j.val + off) ≠ BitVec.ofNat 64 (0x3800 + 16 * c) :=
          ofNat64_ne (by omega) (by omega) (by omega)
        have hneHi : BitVec.ofNat 64 (0x3800 + 16 * j.val + off) ≠ BitVec.ofNat 64 (0x3800 + 16 * c + 8) :=
          ofNat64_ne (by omega) (by omega) (by omega)
        have ha1 : (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)).toNat < 0x2000 ∨
            0x2040 ≤ (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have ha2 : (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)).toNat < 0x2200 ∨
            0x2220 ≤ (BitVec.ofNat 64 (0x3800 + 16 * j.val + off)).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        exact (tFrame _ hneC8 hneLo hneHi).trans ((uFrame.mem _ ha1 ha2 hneD8).trans (rFrameS _ hneD8))
      have tLo := keepAddr 0 (by omega)
      have tHi : t.getMem (BitVec.ofNat 64 (0x3800 + 16 * j.val) + 8#64) =
          s.getMem (BitVec.ofNat 64 (0x3800 + 16 * j.val) + 8#64) := by
        rw [ofNat64_add]; exact keepAddr 8 (by omega)
      exact (Prod.ext tLo tHi).trans (prevEnds ⟨j.val, hp⟩)

def acceptedCalls (l : Fin 4) : Nat := htL l * (htW l - 1) - htTargetSum l

private theorem acceptedCalls_eq (layer : Fin 4) (w0 w1 : Word)
    (hsum : digitSum layer w0 w1 = htTargetSum layer) :
    ∑ c : Fin (htL layer), chainCalls layer w0 w1 c.val = acceptedCalls layer := by
  have hadd : (∑ c : Fin (htL layer), chainCalls layer w0 w1 c.val) + digitSum layer w0 w1 =
      htL layer * (htW layer - 1) := by
    unfold digitSum
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ c : Fin (htL layer), (chainCalls layer w0 w1 c.val + extractDigit layer w0 w1 c) =
        ∑ _ : Fin (htL layer), (htW layer - 1) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [chainCalls, dif_pos c.isLt, Fin.eta]
      have := extractDigit_lt_w layer w0 w1 c
      omega
    rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hsum] at hadd
  unfold acceptedCalls
  omega

private theorem acceptedCalls_le (l : Fin 4) : acceptedCalls l ≤ 536 := by
  fin_cases l <;> decide

private theorem chains_run (answer : Tape) (base : Nat) (l : Fin 4) (treeIdx : Nat)
    (w0 w1 : Word) (sig : HtLayerSig l) (hsum : digitSum l w0 w1 = htTargetSum l)
    {s : MachineState} (pc : s.pc = 0x1bcc) (st : ChainRegs s l treeIdx)
    (digits : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l w0 w1 j))
    (wotsMem : ∀ j : Fin (htL l),
      maskedNode (nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 (sig.wots j))
    (tritMem : ∀ j : Fin (htL l),
      s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 (sig.wots j).2.2) :
    let ends := wotsEndsOn answer base l treeIdx w0 w1 sig
    let calls := acceptedCalls l
    ∃ t, Trace image answer base s (4 + 32 * htL l + 37 * calls) (4 + 32 * htL l + 175 * calls) calls calls t ∧
      t.pc = 0x1ce8 ∧ ChainRegs t l treeIdx ∧
      (∀ j : Fin (htL l), nodeAt t (BitVec.ofNat 64 (0x3800 + 16 * j.val)) = node129To128 (ends j)) ∧
      t.getMem 0x24c8 = wotsTopMask ends ∧ ChainFrameMem s t := by
  intro ends calls
  let s0 := initChains.res.toState s
  obtain ⟨stepI, head0, mask0, frame0⟩ := init_chains s l treeIdx pc st
  have h9416 : (0x24c8 : Word).toNat = 0x24c8 := rfl
  have h9432 : (0x24d8 : Word).toNat = 0x24d8 := rfl
  have loop (c : Nat) (hc : c ≤ htL l) :
      let n := chainStartIdx l w0 w1 base c - base
      ∃ t, Trace image answer base s (3 + 32 * c + 37 * n) (3 + 32 * c + 175 * n) n n t ∧
        ChainsHead t l treeIdx c ∧
        (∀ j : Fin c,
          nodeAt t (BitVec.ofNat 64 (0x3800 + 16 * j.val)) = node129To128 (ends ⟨j.val, by omega⟩)) ∧
        t.getMem 0x24c8 = wotsTopMask (fun j : Fin c => ends ⟨j.val, by omega⟩) ∧
        ChainFrameMem s t := by
    induction c with
    | zero =>
      simp only [chainStartIdx_add, Finset.sum_range_zero, Nat.add_zero, Nat.sub_self, Nat.mul_zero]
      refine ⟨s0, @Trace.ofSteps image answer base s s0 3 3 stepI, head0,
        fun j => absurd j.isLt (Nat.not_lt_zero _), ?_, frame0⟩
      rw [mask0]
      rfl
    | succ c ih =>
      obtain ⟨mid, prevTrace, prevHead, prevEnds, prevMask, prevFrame⟩ := ih (by omega)
      have digitsMid : ∀ j : Fin (htL l),
          mid.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l w0 w1 j) := by
        intro j
        have hj := lSmall l
        have hlt := j.isLt
        have haddr : (Half.addr j.val).toNat = 0x2320 + 8 * j.val := Half.addr_toNat _ (by omega)
        have hc8 : Half.addr j.val ≠ 0x24c8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [haddr, h9416] at this; omega
        have hd8 : Half.addr j.val ≠ 0x24d8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [haddr, h9432] at this; omega
        rw [prevFrame _ (Or.inr (Or.inl ⟨by omega, by omega⟩)) hc8 hd8]
        exact digits j
      have wotsMid : ∀ j : Fin (htL l),
          maskedNode (nodeAt mid (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 (sig.wots j) := by
        intro j
        have hj := j.isLt
        have hlim := sigOff_small l
        have hmul : 16 * j.val + 16 ≤ 16 * htL l := by omega
        have ha1 : (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)).toNat = 0x80 + htSigOff l + 16 * j.val :=
          Nat.mod_eq_of_lt (by omega)
        have ha2 : (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val + 8)).toNat = 0x80 + htSigOff l + 16 * j.val + 8 :=
          Nat.mod_eq_of_lt (by omega)
        have hc81 : BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) ≠ 0x24c8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha1, h9416] at this; omega
        have hd81 : BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) ≠ 0x24d8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha1, h9432] at this; omega
        have hc82 : BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val + 8) ≠ 0x24c8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha2, h9416] at this; omega
        have hd82 : BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val + 8) ≠ 0x24d8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha2, h9432] at this; omega
        have lo : mid.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) =
            s.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) :=
          prevFrame _ (Or.inl (by rw [ha1]; omega)) hc81 hd81
        have hi : mid.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) + 8) =
            s.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) + 8) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
          exact prevFrame _ (Or.inl (by rw [ha2]; omega)) hc82 hd82
        change maskedNode (mid.getMem _, mid.getMem _) = _
        rw [lo, hi]
        exact wotsMem j
      have tritMid : ∀ j : Fin (htL l),
          mid.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 (sig.wots j).2.2 := by
        intro j
        have hj := j.isLt
        have hlim := tritOff_small l
        have hmul : 8 * j.val + 8 ≤ 8 * htL l := by omega
        have ha : (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))).toNat =
            0x2500 + 8 * (htTritOff l + j.val) := Nat.mod_eq_of_lt (by omega)
        have hc8 : BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val)) ≠ 0x24c8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha, h9416] at this; omega
        have hd8 : BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val)) ≠ 0x24d8 := by
          intro eq; have := congrArg BitVec.toNat eq; rw [ha, h9432] at this; omega
        rw [prevFrame _ (Or.inr (Or.inl ⟨by rw [ha]; omega, by rw [ha]; omega⟩)) hc8 hd8]
        exact tritMem j
      obtain ⟨t, stepTrace, tHead, tEnds, tMask, tFrame⟩ :=
        chain_step answer base l treeIdx w0 w1 sig c (by omega) prevHead digitsMid wotsMid tritMid prevEnds prevMask
      have hidx : base + (chainStartIdx l w0 w1 base c - base) = chainStartIdx l w0 w1 base c := by
        rw [chainStartIdx_add]; omega
      have hrest := hidx ▸ stepTrace
      have htot := prevTrace.trans hrest
      have hstep : chainStartIdx l w0 w1 base (c + 1) - base =
          (chainStartIdx l w0 w1 base c - base) + chainCalls l w0 w1 c := by
        rw [chainStartIdx_add, chainStartIdx_add, Finset.sum_range_succ]
        omega
      refine ⟨t, htot.costs ?_ ?_ ?_ ?_, tHead, tEnds, tMask, prevFrame.trans tFrame⟩
      · rw [hstep]; omega
      · rw [hstep]; omega
      · rw [hstep]
      · rw [hstep]
  obtain ⟨u, loopTrace, uHead, uEnds, uMask, uFrame⟩ := loop (htL l) (Nat.le_refl _)
  have hcalls : chainStartIdx l w0 w1 base (htL l) - base = calls := by
    rw [chainStartIdx_add, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range (fun c => chainCalls l w0 w1 c)]
    exact acceptedCalls_eq l w0 w1 hsum
  have branchEnd := chainBranch_step u uHead (Nat.le_refl _)
  have branchPc : (chainBranch.res.toState u).pc = 0x1ce8 := branchEnd.2.trans (if_neg (Nat.lt_irrefl _))
  let t := chainBranch.res.toState u
  have finalTrace := loopTrace.trans (.ofSteps branchEnd.1)
  have tRegs : ChainRegs t l treeIdx :=
    ⟨uHead.regs.src, uHead.regs.dst, uHead.regs.layerReg, uHead.regs.treeReg, uHead.regs.heightReg,
      uHead.regs.radix, uHead.regs.chainCount, uHead.regs.leafReg, uHead.regs.signature,
      uHead.regs.countMem, uHead.regs.tritPtrMem⟩
  exact ⟨t, finalTrace.costs (by rw [hcalls]; omega) (by rw [hcalls]; omega) hcalls hcalls, branchPc,
    tRegs, uEnds, uMask, uFrame⟩

shrincs_block compressHead := pathRun {} image 0x1d08 12 0x1ce8 hashBases
shrincs_block zeroBranch := symRunAux {} (Images.verifyCode.drop 834) 0x1d08 1 SymState.init
shrincs_block zeroBody := pathRun {} image 0x1d08 5 0x1d0c SymState.init
shrincs_block copyInit := pathRun {} image 0x1d2c 6 0x1d1c SymState.init
shrincs_block copyBranch := symRunAux {} (Images.verifyCode.drop 843) 0x1d2c 1 SymState.init
shrincs_block copyBody := pathRun {noAlias := true} image 0x1d2c 8 0x1d30 SymState.init
shrincs_block compressReq := pathRun {} image 0 12 0x1d48 (pin SymState.init .x3 0x2200)
shrincs_block compressAnswer := pathRun {} image 0x1d7c 8 0x1d64 (pin SymState.init .x3 0x2200)

structure XmssHead (s : MachineState) (layer : Fin 4) (authPtr : Word)
    (leaf count ht : Nat) (tree : Word) (cur : Node) : Prop where
  pc : s.pc = 0x1d7c
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x18 = BitVec.ofNat 64 (htH layer)
  countReg : s.getReg .x19 = BitVec.ofNat 64 count
  authReg : s.getReg .x21 = authPtr
  heightIndex : s.getReg .x22 = BitVec.ofNat 64 ht
  nodeLo : s.getReg .x23 = cur.1
  nodeHi : s.getReg .x24 = cur.2
  leafReg : s.getReg .x26 = BitVec.ofNat 64 leaf

def authBase (l : Fin 4) : Nat := 0x80 + htSigOff l + 16 * htL l

private theorem compress_header (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 1024) :
    (BitVec.ofNat 64 layer <<< 8) ||| (28 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) =
      w0WotsCompress layer leaf := by
  rw [BitVec.or_comm (BitVec.ofNat 64 layer <<< 8) (28 : Word)]
  change (BitVec.ofNat 64 28 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem htL_pos (l : Fin 4) : 0 < htL l := by fin_cases l <;> decide

private theorem ofNat64_sub_one {n : Nat} (hn : 0 < n) (hn2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat64_add, show n - 1 + 1 = n by omega]
  rw [h1, BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from by decide,
    BitVec.add_zero]

private theorem compress_zero_loop {s0 : MachineState}
    (hpc : s0.pc = 0x1d08) (h7 : s0.getReg .x7 = 0x2010) (h28 : s0.getReg .x28 = 46)
    (m : Nat) (hm : m ≤ 46) :
    ∃ z, Steps image s0 (5 * m) (5 * m) z ∧
      z.pc = 0x1d08 ∧ (∀ r : Reg, r ≠ .x7 → r ≠ .x28 → z.getReg r = s0.getReg r) ∧
      z.getReg .x7 = BitVec.ofNat 64 (0x2010 + 8 * m) ∧ z.getReg .x28 = BitVec.ofNat 64 (46 - m) ∧
      (∀ j : Nat, j < m → z.getMem (BitVec.ofNat 64 (0x2010 + 8 * j)) = 0) ∧
      ∀ a : Word, a.toNat < 0x2010 ∨ 0x2010 + 8 * m ≤ a.toNat → z.getMem a = s0.getMem a := by
  have size : MEMORY_BYTES = 16777216 := rfl
  induction m with
  | zero =>
    refine ⟨s0, .refl _, hpc, fun _ _ _ => rfl, h7, h28, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨z, zSteps, zPc, zReg, z7, z28, zZero, zFrame⟩ := ih (by omega)
    let b := zeroBranch.res.toState z
    have stepB : Steps image z 1 1 b :=
      block_steps zeroBranch (codeAt_drop image 0x1d08 834 rfl (by decide)) trivial (init_entry z zPc)
    have bPc : b.pc = 0x1d0c := by
      change (if (z.getReg .x28 == 0#64) then (0x1d1c : Word) else 0x1d0c) = _
      rw [z28]
      have hne : BitVec.ofNat 64 (46 - m) ≠ 0#64 := ofNat64_ne (by omega) (by decide) (by omega)
      simp [hne]
    let z' := zeroBody.res.toState b
    have b7 : b.getReg .x7 = z.getReg .x7 := rfl
    have b28 : b.getReg .x28 = z.getReg .x28 := rfl
    have bMem (a : Word) : b.getMem a = z.getMem a := rfl
    have zObl : zeroBody.res.obligs b := by
      simp only [zeroBody.res, Result.obligs, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval]
      rw [b7, z7, BitVec.add_zero]
      exact validDword (0x2010 + 8 * m) (by omega) (by omega)
    have stepBody : Steps image b 4 4 z' := path_steps zeroBody zObl (init_entry b bPc)
    have z'Reg (r : Reg) (hr7 : r ≠ .x7) (hr28 : r ≠ .x28) : z'.getReg r = s0.getReg r := by
      have hb : z'.getReg r = z.getReg r := by
        cases r <;> first | exact absurd rfl hr7 | exact absurd rfl hr28 | rfl
      exact hb.trans (zReg r hr7 hr28)
    have z'7 : z'.getReg .x7 = BitVec.ofNat 64 (0x2010 + 8 * (m + 1)) := by
      change b.getReg .x7 + 8#64 = _
      rw [b7, z7, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add,
        show 0x2010 + 8 * m + 8 = 0x2010 + 8 * (m + 1) by omega]
    have z'28 : z'.getReg .x28 = BitVec.ofNat 64 (46 - (m + 1)) := by
      change b.getReg .x28 + 0xffffffffffffffff#64 = _
      rw [b28, z28, show 46 - (m + 1) = (46 - m) - 1 by omega]
      exact ofNat64_sub_one (by omega) (by omega)
    refine ⟨z', (zSteps.trans (stepB.trans stepBody)).of_eq (by omega) (by omega),
      rfl, z'Reg, z'7, z'28, ?_, ?_⟩
    · intro j hj
      simp only [z', zeroBody.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [BitVec.add_zero, b7, z7, bMem]
      by_cases hjLast : j = m
      · rw [hjLast, if_pos rfl]; rfl
      · rw [if_neg (ofNat64_ne (by omega) (by omega) (by omega))]
        exact zZero j (by omega)
    · intro a ha
      simp only [z', zeroBody.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [BitVec.add_zero, b7, z7, bMem, if_neg (fun eq => by
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact zFrame a (by omega)

private theorem compress_copy_loop (s c0 : MachineState) (l : Fin 4)
    (hpc : c0.pc = 0x1d2c) (h6 : c0.getReg .x6 = 0x3800) (h7 : c0.getReg .x7 = 0x2010)
    (h28 : c0.getReg .x28 = BitVec.ofNat 64 (2 * htL l))
    (hsrc : ∀ j : Nat, j < 2 * htL l →
      c0.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)))
    (m : Nat) (hm : m ≤ 2 * htL l) :
    ∃ u, Steps image c0 (7 * m) (7 * m) u ∧
      u.pc = 0x1d2c ∧ (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → u.getReg r = c0.getReg r) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0x3800 + 8 * m) ∧
      u.getReg .x7 = BitVec.ofNat 64 (0x2010 + 8 * m) ∧
      u.getReg .x28 = BitVec.ofNat 64 (2 * htL l - m) ∧
      (∀ j : Nat, j < m → u.getMem (BitVec.ofNat 64 (0x2010 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0x3800 + 8 * j))) ∧
      ∀ a : Word, a.toNat < 0x2010 ∨ 0x2010 + 8 * m ≤ a.toNat → u.getMem a = c0.getMem a := by
  have hl := lSmall l
  have size : MEMORY_BYTES = 16777216 := rfl
  induction m with
  | zero =>
    refine ⟨c0, .refl _, hpc, fun _ _ _ _ _ => rfl, h6, h7, h28,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨u, uSteps, uPc, uReg, u6, u7, u28, uCopy, uFrame⟩ := ih (by omega)
    let cb := copyBranch.res.toState u
    have stepCB : Steps image u 1 1 cb :=
      block_steps copyBranch (codeAt_drop image 0x1d2c 843 rfl (by decide)) trivial (init_entry u uPc)
    have cbPc : cb.pc = 0x1d30 := by
      change (if (u.getReg .x28 == 0#64) then (0x1d48 : Word) else 0x1d30) = _
      rw [u28]
      have hne : BitVec.ofNat 64 (2 * htL l - m) ≠ 0#64 := ofNat64_ne (by omega) (by decide) (by omega)
      simp [hne]
    let u' := copyBody.res.toState cb
    have cb6 : cb.getReg .x6 = u.getReg .x6 := rfl
    have cb7 : cb.getReg .x7 = u.getReg .x7 := rfl
    have cb28 : cb.getReg .x28 = u.getReg .x28 := rfl
    have cbMem (a : Word) : cb.getMem a = u.getMem a := rfl
    have uObl : copyBody.res.obligs cb := by
      simp only [copyBody.res, Result.obligs, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, BitVec.add_zero]
      rw [cb7, cb6, u7, u6]
      exact ⟨validDword (0x2010 + 8 * m) (by omega) (by omega),
        validDword (0x3800 + 8 * m) (by omega) (by omega)⟩
    have stepBody : Steps image cb 6 6 u' := path_steps copyBody uObl (init_entry cb cbPc)
    have u'Reg (r : Reg) (hr5 : r ≠ .x5) (hr6 : r ≠ .x6) (hr7 : r ≠ .x7) (hr28 : r ≠ .x28) :
        u'.getReg r = c0.getReg r := by
      have hb : u'.getReg r = u.getReg r := by
        cases r <;> first | exact absurd rfl hr5 | exact absurd rfl hr6 |
          exact absurd rfl hr7 | exact absurd rfl hr28 | rfl
      exact hb.trans (uReg r hr5 hr6 hr7 hr28)
    have u'6 : u'.getReg .x6 = BitVec.ofNat 64 (0x3800 + 8 * (m + 1)) := by
      change cb.getReg .x6 + 8#64 = _
      rw [cb6, u6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add,
        show 0x3800 + 8 * m + 8 = 0x3800 + 8 * (m + 1) by omega]
    have u'7 : u'.getReg .x7 = BitVec.ofNat 64 (0x2010 + 8 * (m + 1)) := by
      change cb.getReg .x7 + 8#64 = _
      rw [cb7, u7, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add,
        show 0x2010 + 8 * m + 8 = 0x2010 + 8 * (m + 1) by omega]
    have u'28 : u'.getReg .x28 = BitVec.ofNat 64 (2 * htL l - (m + 1)) := by
      change cb.getReg .x28 + 0xffffffffffffffff#64 = _
      rw [cb28, u28, show 2 * htL l - (m + 1) = (2 * htL l - m) - 1 by omega]
      exact ofNat64_sub_one (by omega) (by omega)
    refine ⟨u', (uSteps.trans (stepCB.trans stepBody)).of_eq (by omega) (by omega),
      rfl, u'Reg, u'6, u'7, u'28, ?_, ?_⟩
    · intro j hj
      simp only [u', copyBody.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [BitVec.add_zero, cb7, cb6, u7, u6, cbMem, cbMem]
      by_cases hjLast : j = m
      · rw [hjLast, if_pos rfl, uFrame _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
          hsrc m (by omega)]
      · rw [if_neg (ofNat64_ne (by omega) (by omega) (by omega))]
        exact uCopy j (by omega)
    · intro a ha
      simp only [u', copyBody.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [BitVec.add_zero, cb7, u7, cbMem, if_neg (fun eq => by
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact uFrame a (by omega)

private theorem compress_buf_word (l : Fin 4) (treeIdx : Nat) (ends : Fin (htL l) → Node129)
    (s u0 ub : MachineState)
    (hubMem : ∀ a, ub.getMem a = u0.getMem a)
    (hub31 : ub.getReg .x31 = 0x2000)
    (h2000 : u0.getMem 0x2000 = w0WotsCompress l.val (htLeafIdx treeIdx l))
    (h2008 : u0.getMem 0x2008 = htTreeAddr treeIdx l)
    (h24c8 : u0.getMem 0x24c8 = wotsTopMask ends)
    (u0Copy : ∀ j : Nat, j < 2 * htL l → u0.getMem (BitVec.ofNat 64 (0x2010 + 8 * j)) =
      s.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)))
    (u0Zero : ∀ j : Nat, j < 46 → 2 * htL l ≤ j → u0.getMem (BitVec.ofNat 64 (0x2010 + 8 * j)) = 0)
    (endMem : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x3800 + 16 * j.val)) = node129To128 (ends j))
    (idx : Fin 48) :
    (compressReq.res.toState ub).getMem (BitVec.ofNat 64 (0x2000 + 8 * idx.val)) =
      if _ : idx.val = 0 then w0WotsCompress l.val (htLeafIdx treeIdx l)
      else if _ : idx.val = 1 then htTreeAddr treeIdx l
      else if h : idx.val < 2 + 2 * htL l then
        let c : Fin (htL l) := ⟨(idx.val - 2) / 2, by have := htL_pos l; omega⟩
        if (idx.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1.zeroExtend 64
      else if idx.val = 46 then wotsTopMask ends
      else 0 := by
  let call := compressReq.res.toState ub
  have hidx := idx.isLt
  have h2170 : BitVec.ofNat 64 (0x2000 + 8 * idx.val) = 0x2170 ↔ idx.val = 46 := by
    constructor
    · intro eq; have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      change _ = 8560 at this; omega
    · intro h; rw [h]; decide
  by_cases h46 : idx.val = 46
  · have h46_0 : (46 : Nat) ≠ 0 := by decide
    have h46_1 : (46 : Nat) ≠ 1 := by decide
    have h46_L : ¬ (46 < 2 + 2 * htL l) := by have := lSmall l; omega
    simp only [h46, h46_0, h46_1, h46_L, ↓reduceIte, ↓reduceDIte]
    simp only [call, compressReq.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval]
    rw [hub31, show (0x2000 : Word) + 368#64 = 0x2170 from rfl, if_pos (by decide), hubMem,
      show (9416#64 : Word) = 0x24c8 from rfl, h24c8]
  · have hne2170 : BitVec.ofNat 64 (0x2000 + 8 * idx.val) ≠ ub.getReg .x31 + 368#64 := by
      rw [hub31, show (0x2000 : Word) + 368#64 = 0x2170 from rfl]
      exact fun eq => h46 (h2170.mp eq)
    have callSame : call.getMem (BitVec.ofNat 64 (0x2000 + 8 * idx.val)) =
        u0.getMem (BitVec.ofNat 64 (0x2000 + 8 * idx.val)) := by
      simp only [call, compressReq.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval]
      rw [if_neg hne2170, hubMem]
    rw [callSame]
    by_cases h0 : idx.val = 0
    · simp only [h0, ↓reduceDIte]
      exact h2000
    · by_cases h1 : idx.val = 1
      · simp only [h0, h1, ↓reduceDIte]
        exact h2008
      · by_cases hlt : idx.val < 2 + 2 * htL l
        · simp only [h0, h1, hlt, ↓reduceIte, ↓reduceDIte]
          let j := idx.val - 2
          have hj : j < 2 * htL l := by omega
          have haddr : BitVec.ofNat 64 (0x2000 + 8 * idx.val) = BitVec.ofNat 64 (0x2010 + 8 * j) := by
            congr 1; omega
          rw [haddr, u0Copy j hj]
          let c : Fin (htL l) := ⟨j / 2, by have := htL_pos l; omega⟩
          have hend := endMem c
          by_cases heven : j % 2 = 0
          · rw [if_pos heven]
            have haddr2 : BitVec.ofNat 64 (0x3800 + 8 * j) = BitVec.ofNat 64 (0x3800 + 16 * c.val) := by
              congr 1; change 0x3800 + 8 * j = 0x3800 + 16 * (j / 2); omega
            rw [haddr2]
            exact congrArg Prod.fst hend
          · rw [if_neg heven]
            have haddr2 : BitVec.ofNat 64 (0x3800 + 8 * j) =
                BitVec.ofNat 64 (0x3800 + 16 * c.val) + 8#64 := by
              rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
              congr 1; change 0x3800 + 8 * j = 0x3800 + 16 * (j / 2) + 8; omega
            rw [haddr2]
            exact congrArg Prod.snd hend
        · simp only [h0, h1, hlt, h46, ↓reduceIte, ↓reduceDIte]
          let j := idx.val - 2
          have hj : j < 46 := by omega
          have haddr : BitVec.ofNat 64 (0x2000 + 8 * idx.val) = BitVec.ofNat 64 (0x2010 + 8 * j) := by
            congr 1; omega
          rw [haddr]
          exact u0Zero j hj (by omega)

private theorem compress_run (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (ends : Fin (htL l) → Node129) {s : MachineState}
    (pc : s.pc = 0x1ce8) (regs : ChainRegs s l treeIdx)
    (endMem : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x3800 + 16 * j.val)) = node129To128 (ends j))
    (maskMem : s.getMem 0x24c8 = wotsTopMask ends) :
    let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
    let leafRoot := loNode (answer i q)
    ∃ k c t, k ≤ 570 ∧ c ≤ 1350 ∧ Trace image answer i s k c 6 1 t ∧
      XmssHead t l (BitVec.ofNat 64 (authBase l)) (htLeafIdx treeIdx l) (htN l) 1
        (htTreeAddr treeIdx l) leafRoot ∧
      (∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x3800) → t.getMem a = s.getMem a) := by
  intro q leafRoot
  have hl := lSmall l
  let s0 := compressHead.res.toState s
  have stepHead : Steps image s 8 8 s0 :=
    path_steps compressHead trivial (hashBases_entry s _ pc regs.src regs.dst)
  have s0Frame (a : Word) (ha : a ≠ 0x2000) (hb : a ≠ 0x2008) : s0.getMem a = s.getMem a :=
    Result.toState_getMem_frame compressHead.res s a fun p hp he => by
      simp only [compressHead.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> subst p
      · dsimp only [Addr.eval] at he; exact hb (he.trans rfl)
      · dsimp only [Addr.eval] at he; exact ha (he.trans rfl)
  obtain ⟨z0, z0Steps, z0Pc, z0Reg, _, z0_28, z0Zero, z0Frame⟩ :=
    compress_zero_loop (s0 := s0) rfl rfl rfl 46 (Nat.le_refl _)
  have z0_31 : z0.getReg .x31 = 0x2000 := z0Reg .x31 (by decide) (by decide)
  have z0_3 : z0.getReg .x3 = 0x2200 := z0Reg .x3 (by decide) (by decide)
  have z0_8 : z0.getReg .x8 = BitVec.ofNat 64 l.val := (z0Reg .x8 (by decide) (by decide)).trans regs.layerReg
  have z0_9 : z0.getReg .x9 = htTreeAddr treeIdx l := (z0Reg .x9 (by decide) (by decide)).trans regs.treeReg
  have z0_18 : z0.getReg .x18 = BitVec.ofNat 64 (htH l) := (z0Reg .x18 (by decide) (by decide)).trans regs.heightReg
  have z0_20 : z0.getReg .x20 = BitVec.ofNat 64 (htL l) := (z0Reg .x20 (by decide) (by decide)).trans regs.chainCount
  have z0_26 : z0.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx l) := (z0Reg .x26 (by decide) (by decide)).trans regs.leafReg
  have z0_27 : z0.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOff l) := (z0Reg .x27 (by decide) (by decide)).trans regs.signature
  let zb := zeroBranch.res.toState z0
  have stepZB : Steps image z0 1 1 zb :=
    block_steps zeroBranch (codeAt_drop image 0x1d08 834 rfl (by decide)) trivial (init_entry z0 z0Pc)
  have zbPc : zb.pc = 0x1d1c := by
    change (if (z0.getReg .x28 == 0#64) then (0x1d1c : Word) else 0x1d0c) = _
    rw [z0_28]
    rfl
  let c0 := copyInit.res.toState zb
  have stepCI : Steps image zb 4 4 c0 := path_steps copyInit trivial (init_entry zb zbPc)
  have c0Frame (a : Word) : c0.getMem a = z0.getMem a := rfl
  have c0_6 : c0.getReg .x6 = 0x3800 := rfl
  have c0_7 : c0.getReg .x7 = 0x2010 := by
    change z0.getReg .x31 + 16#64 = _
    rw [z0_31]; rfl
  have c0_28 : c0.getReg .x28 = BitVec.ofNat 64 (2 * htL l) := by
    change z0.getReg .x20 <<< (1 : Nat) = _
    rw [z0_20, wordShl, Nat.mul_comm (htL l), show 2 ^ 1 = 2 from rfl]
  have c0Src : ∀ j : Nat, j < 2 * htL l →
      c0.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)) := by
    intro j hj
    rw [c0Frame, z0Frame _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
      s0Frame _ (show BitVec.ofNat 64 (0x3800 + 8 * j) ≠ BitVec.ofNat 64 0x2000 from
          ofNat64_ne (by omega) (by decide) (by omega))
        (show BitVec.ofNat 64 (0x3800 + 8 * j) ≠ BitVec.ofNat 64 0x2008 from
          ofNat64_ne (by omega) (by decide) (by omega))]
  obtain ⟨u0, u0Steps, u0Pc, u0Reg, _, _, u0_28, u0Copy, u0Frame⟩ :=
    compress_copy_loop s c0 l rfl c0_6 c0_7 c0_28 c0Src (2 * htL l) (Nat.le_refl _)
  have u0_31 : u0.getReg .x31 = 0x2000 := (u0Reg .x31 (by decide) (by decide) (by decide) (by decide)).trans z0_31
  have u0_8 : u0.getReg .x8 = BitVec.ofNat 64 l.val := (u0Reg .x8 (by decide) (by decide) (by decide) (by decide)).trans z0_8
  have u0_9 : u0.getReg .x9 = htTreeAddr treeIdx l := (u0Reg .x9 (by decide) (by decide) (by decide) (by decide)).trans z0_9
  have u0_18 : u0.getReg .x18 = BitVec.ofNat 64 (htH l) := (u0Reg .x18 (by decide) (by decide) (by decide) (by decide)).trans z0_18
  have u0_20 : u0.getReg .x20 = BitVec.ofNat 64 (htL l) := (u0Reg .x20 (by decide) (by decide) (by decide) (by decide)).trans z0_20
  have u0_26 : u0.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx l) := (u0Reg .x26 (by decide) (by decide) (by decide) (by decide)).trans z0_26
  have u0_27 : u0.getReg .x27 = BitVec.ofNat 64 (0x80 + htSigOff l) := (u0Reg .x27 (by decide) (by decide) (by decide) (by decide)).trans z0_27
  let ub := copyBranch.res.toState u0
  have ub31 : ub.getReg .x31 = 0x2000 := u0_31
  have ub3 : ub.getReg .x3 = 0x2200 := (u0Reg .x3 (by decide) (by decide) (by decide) (by decide)).trans z0_3
  have ubMem (a : Word) : ub.getMem a = u0.getMem a := rfl
  have stepUB : Steps image u0 1 1 ub :=
    block_steps copyBranch (codeAt_drop image 0x1d2c 843 rfl (by decide)) trivial (init_entry u0 u0Pc)
  have ubPc : ub.pc = 0x1d48 := by
    change (if (u0.getReg .x28 == 0#64) then (0x1d48 : Word) else 0x1d30) = _
    rw [u0_28, Nat.sub_self]
    rfl
  let call := compressReq.res.toState ub
  have reqObl : compressReq.res.obligs ub := by
    dsimp only [compressReq.res, Result.obligs, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval]
    rw [ub31]
    decide
  have stepReq : Steps image ub 6 6 call :=
    path_steps compressReq reqObl (pin_entry (init_entry ub ubPc) ub3)
  have h2000 : u0.getMem 0x2000 = w0WotsCompress l.val (htLeafIdx treeIdx l) := by
    rw [u0Frame _ (Or.inl (by decide)), c0Frame, z0Frame _ (Or.inl (by decide))]
    simp only [s0, compressHead.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval]
    rw [if_neg (by decide)]
    simp only [↓reduceIte, regs.layerReg, regs.leafReg]
    exact compress_header _ _ l.isLt (leafIndex_lt treeIdx l)
  have h2008 : u0.getMem 0x2008 = htTreeAddr treeIdx l := by
    rw [u0Frame _ (Or.inl (by decide)), c0Frame, z0Frame _ (Or.inl (by decide))]
    simp only [s0, compressHead.res, Result.toState_getMem, memEval, Addr.eval, E.eval, ↓reduceIte]
    exact regs.treeReg
  have h24c8 : u0.getMem 0x24c8 = wotsTopMask ends := by
    have h9416 : (0x24c8 : Word).toNat = 0x24c8 := rfl
    rw [u0Frame 0x24c8 (Or.inr (by rw [h9416]; omega)), c0Frame,
      z0Frame 0x24c8 (Or.inr (by rw [h9416]; omega)),
      s0Frame 0x24c8 (by decide) (by decide), maskMem]
  have u0Zero : ∀ j : Nat, j < 46 → 2 * htL l ≤ j →
      u0.getMem (BitVec.ofNat 64 (0x2010 + 8 * j)) = 0 := fun j hj _ => by
    rw [u0Frame _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
      c0Frame, z0Zero j hj]
  have callX5 : call.getReg .x5 = 0 := rfl
  have callX10 : call.getReg .x10 = 0x2000 := ub31
  have callX11 : call.getReg .x11 = 384 := rfl
  have callX12 : call.getReg .x12 = 0x2200 := rfl
  have packet : hashInput call = q := by
    apply hashInput_block6 call (w0WotsCompress l.val (htLeafIdx treeIdx l)) (htTreeAddr treeIdx l)
      (htL l) (htL_le_22 l) ends callX10 callX11
    intro idx
    exact compress_buf_word l treeIdx ends s u0 ub ubMem ub31 h2000 h2008 h24c8 u0Copy u0Zero endMem idx
  let after := writeHash call (answer i q)
  have hcall : Trace image answer i call 1 780 6 1 after :=
    Trace.oneHash (path_ecall compressReq reqObl rfl) callX5
      (hashArguments_literal call 384 0x2200 callX10 callX11 callX12 (by decide)) packet (by change 5 < 6; decide)
  let t := compressAnswer.res.toState after
  have stepAns : Steps image after 6 6 t :=
    path_steps compressAnswer trivial (pin_entry (init_entry after rfl) rfl)
  have ws (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
  have allPre : Steps image s (8 + 5 * 46 + 1 + 4 + 7 * (2 * htL l) + 1 + 6)
      (8 + 5 * 46 + 1 + 4 + 7 * (2 * htL l) + 1 + 6) call :=
    ((((stepHead.trans z0Steps).trans stepZB).trans stepCI).trans u0Steps).trans (stepUB.trans stepReq)
  have all := Trace.ordinary allPre (hcall.trans (.ofSteps stepAns))
  have tAuth : t.getReg .x21 = BitVec.ofNat 64 (authBase l) := by
    change u0.getReg .x27 + (u0.getReg .x20 <<< (4 : Nat)) = _
    rw [u0_27, u0_20, wordShl, Nat.mul_comm (htL l), show 2 ^ 4 = 16 from rfl, ofNat64_add]
    rfl
  have tCount : t.getReg .x19 = BitVec.ofNat 64 (htN l) := by
    change after.getMem 0x24e0 = _
    rw [writeHash_frame_above call _ 0x24e0 0x2200 rfl (by decide)]
    have hcallE0 : call.getMem 0x24e0 = u0.getMem 0x24e0 := by
      simp only [call, compressReq.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [ub31, if_neg (by decide), ubMem]
    have h9440 : (0x24e0 : Word).toNat = 0x24e0 := rfl
    rw [hcallE0, u0Frame 0x24e0 (Or.inr (by rw [h9440]; omega)), c0Frame,
      z0Frame 0x24e0 (Or.inr (by rw [h9440]; omega)),
      s0Frame 0x24e0 (by decide) (by decide), regs.countMem]
  refine ⟨_, _, t, by omega, by omega, all, ⟨rfl, u0_31, rfl, u0_8, u0_9, u0_18, tCount, tAuth, rfl,
    (by change after.getMem 0x2200 = _; rw [ws]; rfl),
    (by change after.getMem 0x2208 = _; rw [ws]; rfl), u0_26⟩, ?_⟩
  intro a ha
  change after.getMem a = s.getMem a
  rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide) (by
    change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
  have hne2170 : a ≠ 0x2170 := by intro h; rw [h] at ha; revert ha; decide
  have hcallMem : call.getMem a = u0.getMem a := by
    simp only [call, compressReq.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
    rw [ub31, show (0x2000 : Word) + 368#64 = 0x2170 from rfl, if_neg hne2170, ubMem]
  have ha1 : a.toNat < 0x2010 ∨ 0x2010 + 8 * (2 * htL l) ≤ a.toNat := by
    rcases ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have ha2 : a.toNat < 0x2010 ∨ 0x2010 + 8 * 46 ≤ a.toNat := by
    rcases ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rw [hcallMem, u0Frame a ha1, c0Frame, z0Frame a ha2,
    s0Frame a (by intro h; rw [h] at ha; revert ha; decide)
      (by intro h; rw [h] at ha; revert ha; decide)]

shrincs_block xmssBranch := symRunAux {} (Images.verifyCode.drop 863) 0x1d7c 2 SymState.init
shrincs_block xmssCheck := symRunAux {} (Images.verifyCode.drop 865) 0x1d84 7 SymState.init
shrincs_block xmssMerge := symRunAux {} (Images.verifyCode.drop 872) 0x1da0 11 hashBases
shrincs_block xmssEvenReq := pathRun {} image 0 15 0x1dcc (pin SymState.init .x31 0x2000)
shrincs_block xmssOddReq := pathRun {} image 0 14 0x1de0 (pin SymState.init .x31 0x2000)
shrincs_block xmssAnswer := pathRun {} image 0x1d7c 10 0x1e0c (pin SymState.init .x3 0x2200)
shrincs_block xmssZero0 := symRunAux {} (Images.verifyCode.drop 869) 0x1d94 1 SymState.init
shrincs_block xmssZero1 := symRunAux {} (Images.verifyCode.drop 870) 0x1d98 1 SymState.init
shrincs_block xmssSkipAnswer := pathRun {} image 0x1d7c 8 0x1d9c SymState.init
shrincs_block xmssDoneCommit := pathRun {} image 0x19b0 6 0x1d80 (pin SymState.init .x3 0x2200)

private def XmssFrame (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → (a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) →
    t.getMem a = s.getMem a

private theorem XmssFrame.trans {s t u : MachineState}
    (first : XmssFrame s t) (last : XmssFrame t u) : XmssFrame s u :=
  fun a ha hb => (last a ha hb).trans (first a ha hb)

private theorem xmss_header (layer ht p : Nat) (hl : layer < 4) (hh : ht ≤ 10) (hp : p < 512) :
    (32 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 ht <<< 12) |||
        (BitVec.ofNat 64 p <<< 16) = w0XmssNode layer ht p := by
  change ((BitVec.ofNat 64 32 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : ht < 16),
    Nat.mod_eq_of_lt (by omega : p < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem xor_one_ofNat64 (n : Nat) (hn : n < 1024) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : n ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) hn (by decide)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (n ^^^ 1) < 2 ^ 64)]

private theorem xmss_skip_step {c : MachineState} {l : Fin 4}
    {authPtr : Word} {leaf count ht : Nat} {tree : Word} {cur sib : Node}
    (hcPc : c.pc = 0x1d94) (hc28 : c.getReg .x28 = sib.1) (hc29 : c.getReg .x29 = sib.2)
    (hsrc : c.getReg .x31 = 0x2000) (hdst : c.getReg .x3 = 0x2200)
    (hlr : c.getReg .x8 = BitVec.ofNat 64 l.val) (htr : c.getReg .x9 = tree)
    (hhr : c.getReg .x18 = BitVec.ofNat 64 (htH l))
    (hcnt : (c.getReg .x19 + 1#64) >>> (1 : Nat) = BitVec.ofNat 64 ((count + 1) / 2))
    (hauth : c.getReg .x21 = authPtr) (hht : c.getReg .x22 = BitVec.ofNat 64 ht)
    (hlo : c.getReg .x23 = cur.1) (hhi : c.getReg .x24 = cur.2)
    (hleaf : c.getReg .x26 >>> (1 : Nat) = BitVec.ofNat 64 (leaf / 2)) :
    ∃ k cyc t, k ≤ 10 ∧ cyc ≤ 10 ∧ Steps image c k cyc t ∧ (∀ a, t.getMem a = c.getMem a) ∧
      if sib = (0#64, 0#64) then
        XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree cur
      else
        t.pc = 0x1e64 := by
  let z0 := xmssZero0.res.toState c
  have stepZ0 : Steps image c xmssZero0.res.steps xmssZero0.res.cycles z0 :=
    block_steps xmssZero0 (codeAt_drop image 0x1d94 869 rfl (by decide)) trivial (init_entry c hcPc)
  have z0Pc : z0.pc = if sib.1 = 0#64 then 0x1d98 else 0x1e64 := by
    change (if (c.getReg .x28 != 0#64) then (0x1e64 : Word) else 0x1d98) = _
    rw [hc28]
    by_cases hs1 : sib.1 = 0#64 <;> simp [hs1]
  have z0_29 : z0.getReg .x29 = c.getReg .x29 := rfl
  have : xmssZero0.res.steps ≤ 1 := by decide
  have : xmssZero0.res.cycles ≤ 1 := by decide
  by_cases hs1 : sib.1 = 0#64
  · let z1 := xmssZero1.res.toState z0
    have stepZ1 : Steps image z0 xmssZero1.res.steps xmssZero1.res.cycles z1 :=
      block_steps xmssZero1 (codeAt_drop image 0x1d98 870 rfl (by decide)) trivial
        (init_entry z0 (z0Pc.trans (if_pos hs1)))
    have z1Pc : z1.pc = if sib.2 = 0#64 then 0x1d9c else 0x1e64 := by
      change (if (z0.getReg .x29 != 0#64) then (0x1e64 : Word) else 0x1d9c) = _
      rw [z0_29, hc29]
      by_cases hs2 : sib.2 = 0#64 <;> simp [hs2]
    have : xmssZero1.res.steps ≤ 1 := by decide
    have : xmssZero1.res.cycles ≤ 1 := by decide
    by_cases hs2 : sib.2 = 0#64
    · have hsib0 : sib = (0#64, 0#64) := Prod.ext hs1 hs2
      simp only [hsib0, ↓reduceIte]
      let t := xmssSkipAnswer.res.toState z1
      have stepSkip : Steps image z1 7 7 t :=
        path_steps xmssSkipAnswer trivial (init_entry z1 (z1Pc.trans (if_pos hs2)))
      have tHead : XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree cur :=
        ⟨rfl, hsrc, hdst, hlr, htr, hhr, hcnt,
          (by change c.getReg .x21 + 16#64 = _; rw [hauth]),
          (by change c.getReg .x22 + 1#64 = _; rw [hht, ofNat64_add]),
          hlo, hhi, hleaf⟩
      exact ⟨_, _, t, by omega, by omega, (stepZ0.trans stepZ1).trans stepSkip, fun _ => rfl, tHead⟩
    · have hsib0 : sib ≠ (0#64, 0#64) := fun h => hs2 (congrArg Prod.snd h)
      simp only [hsib0, ↓reduceIte]
      exact ⟨_, _, z1, by omega, by omega, stepZ0.trans stepZ1, fun _ => rfl, z1Pc.trans (if_neg hs2)⟩
  · have hsib0 : sib ≠ (0#64, 0#64) := fun h => hs1 (congrArg Prod.fst h)
    simp only [hsib0, ↓reduceIte]
    exact ⟨_, _, z0, by omega, by omega, stepZ0, fun _ => rfl, z0Pc.trans (if_neg hs1)⟩

private theorem xmss_step_one (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4}
    {authPtr : Word} {leaf count ht : Nat} {tree : Word} {cur sib : Node}
    (st : XmssHead s l authPtr leaf count ht tree cur)
    (hle : ht ≤ htH l) (hleaf : leaf < 1024) (hcnt : count ≤ 1024)
    (hsib : nodeAt s authPtr = sib) (hauth : authPtr.toNat + 16 ≤ 0x2000)
    (hauthAlign : authPtr.toNat % 8 = 0) :
    let sibIdx := leaf ^^^ 1
    ∃ k c q t, k ≤ 48 ∧ c ≤ 180 ∧ q ≤ 1 ∧
      Trace image answer i s k c q q t ∧ XmssFrame s t ∧
      if sibIdx < count then
        let left := if leaf % 2 = 0 then cur else sib
        let right := if leaf % 2 = 0 then sib else cur
        q = 1 ∧
        XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree
          (loNode (answer i (reqXmssNode l.val ht (leaf / 2) tree left right)))
      else
        q = 0 ∧
        if sib = (0#64, 0#64) then
          XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree cur
        else
          t.pc = 0x1e64 := by
  intro sibIdx
  have hHt : htH l ≤ 10 := by fin_cases l <;> decide
  have hsibBound : sibIdx < 1024 := Nat.xor_lt_two_pow (n := 10) hleaf (by decide)
  have size : MEMORY_BYTES = 16777216 := rfl
  let b := xmssBranch.res.toState s
  have bReg (r : Reg) : b.getReg r = s.getReg r := by cases r <;> rfl
  have bMem (a : Word) : b.getMem a = s.getMem a := rfl
  have stepB : Steps image s xmssBranch.res.steps xmssBranch.res.cycles b :=
    block_steps xmssBranch (codeAt_drop image 0x1d7c 863 rfl (by decide)) trivial (init_entry s st.pc)
  have bPc : b.pc = 0x1d84 := by
    change (if !BitVec.ult (s.getReg .x18) (s.getReg .x22) then (0x1d84 : Word) else 0x1d80) = _
    rw [st.heightReg, st.heightIndex, wordUlt (by omega) (by omega)]
    simp [hle]
  let c := xmssCheck.res.toState b
  have chkObl : xmssCheck.res.obligs b := by
    simp only [xmssCheck.res, Result.obligs, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval]
    have hap : authPtr = BitVec.ofNat 64 authPtr.toNat := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt authPtr.isLt])
    rw [bReg, st.authReg, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hap, ofNat64_add]
    exact ⟨validDword (authPtr.toNat + 8) (by omega) (by omega),
      validDword authPtr.toNat (by omega) hauthAlign⟩
  have stepC : Steps image b xmssCheck.res.steps xmssCheck.res.cycles c :=
    block_steps xmssCheck (codeAt_drop image 0x1d84 865 rfl (by decide)) chkObl (init_entry b bPc)
  have chkFrame : XmssFrame s c := fun _ _ _ => rfl
  have cReg (r : Reg) (hr5 : r ≠ .x5) (hr28 : r ≠ .x28) (hr29 : r ≠ .x29) : c.getReg r = s.getReg r := by
    have hc : c.getReg r = b.getReg r := by
      cases r <;> first | exact absurd rfl hr5 | exact absurd rfl hr28 | exact absurd rfl hr29 | rfl
    exact hc.trans (bReg r)
  have cSib : c.getReg .x28 = sib.1 ∧ c.getReg .x29 = sib.2 :=
    ⟨by change b.getMem (b.getReg .x21) = _; rw [bMem, bReg, st.authReg]; exact congrArg Prod.fst hsib,
     by change b.getMem (b.getReg .x21 + 8#64) = _; rw [bMem, bReg, st.authReg]; exact congrArg Prod.snd hsib⟩
  have cPc : c.pc = if sibIdx < count then 0x1da0 else 0x1d94 := by
    change (if BitVec.ult (b.getReg .x26 ^^^ 1#64) (b.getReg .x19) then (0x1da0 : Word) else 0x1d94) = _
    rw [bReg, bReg, st.leafReg, xor_one_ofNat64 leaf hleaf, st.countReg, wordUlt (by omega) (by omega)]
    by_cases hlt : sibIdx < count <;> simp [sibIdx, hlt]
  have shrLeaf : s.getReg .x26 >>> (1 : Nat) = BitVec.ofNat 64 (leaf / 2) := by
    rw [st.leafReg]; exact shr_one leaf (by omega)
  have advCount : (s.getReg .x19 + 1#64) >>> (1 : Nat) = BitVec.ofNat 64 ((count + 1) / 2) := by
    rw [st.countReg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat64_add]
    exact shr_one (count + 1) (by omega)
  by_cases hlt : sibIdx < count
  · simp only [hlt, ↓reduceIte]
    let m := xmssMerge.res.toState c
    have stepM : Steps image c xmssMerge.res.steps xmssMerge.res.cycles m :=
      block_steps xmssMerge (codeAt_drop image 0x1da0 872 rfl (by decide)) trivial
        (hashBases_entry c _ (cPc.trans (if_pos hlt)) st.src st.dst)
    have mPc : m.pc = if leaf % 2 = 0 then 0x1dcc else 0x1de0 := by
      change (if (s.getReg .x26 &&& 1#64) != 0#64 then (0x1de0 : Word) else 0x1dcc) = _
      rw [st.leafReg, mask_one leaf (by omega)]
      by_cases he : leaf % 2 = 0
      · simp [he]
      · have hone : leaf % 2 = 1 := by omega
        simp [he, hone]
    let left := if leaf % 2 = 0 then cur else sib
    let right := if leaf % 2 = 0 then sib else cur
    have hht10 : ht ≤ 10 := Nat.le_trans hle hHt
    have buildReq (call : MachineState) (hc0 : call.getMem 0x2000 = m.getMem 0x2000)
        (hc1 : call.getMem 0x2008 = m.getMem 0x2008)
        (hc2 : call.getMem 0x2010 = left.1) (hc3 : call.getMem 0x2018 = left.2)
        (hc4 : call.getMem 0x2020 = right.1) (hc5 : call.getMem 0x2028 = right.2)
        (hc6 : call.getMem 0x2030 = 0#64) (hc7 : call.getMem 0x2038 = 0#64)
        (hsr : call.getReg .x10 = 0x2000) (hle : call.getReg .x11 = 64) :
        hashInput call = reqXmssNode l.val ht (leaf / 2) tree left right := by
      rw [hashInput_block1 call hsr hle, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      have mh0 : m.getMem 0x2000 = w0XmssNode l.val ht (leaf / 2) := by
        change (s.getReg .x8 <<< (8 : Nat)) ||| (32 : Word) ||| (s.getReg .x22 <<< (12 : Nat)) |||
          ((s.getReg .x26 >>> (1 : Nat)) <<< (16 : Nat)) = _
        rw [BitVec.or_comm (s.getReg .x8 <<< (8 : Nat)) (32 : Word)]
        rw [st.layerReg, st.heightIndex, shrLeaf]
        exact xmss_header _ _ _ l.isLt hht10 (by omega)
      have mh1 : m.getMem 0x2008 = tree := st.treeReg
      rw [mh0, mh1]
      rfl
    by_cases heven : leaf % 2 = 0
    · let call := xmssEvenReq.res.toState m
      have stepReq : Steps image m 11 11 call :=
        path_steps xmssEvenReq trivial (pin_entry (init_entry m (mPc.trans (if_pos heven))) rfl)
      have pkt : hashInput call = reqXmssNode l.val ht (leaf / 2) tree left right := by
        apply buildReq call rfl rfl
        · change m.getReg .x23 = _; dsimp [left]; rw [if_pos heven]; exact st.nodeLo
        · change m.getReg .x24 = _; dsimp [left]; rw [if_pos heven]; exact st.nodeHi
        · change m.getReg .x28 = _; dsimp [right]; rw [if_pos heven]; exact cSib.1
        · change m.getReg .x29 = _; dsimp [right]; rw [if_pos heven]; exact cSib.2
        · rfl
        · rfl
        · rfl
        · rfl
      let q := reqXmssNode l.val ht (leaf / 2) tree left right
      let after := writeHash call (answer i q)
      have hcall : Trace image answer i call 1 130 1 1 after :=
        Trace.oneHash (path_ecall xmssEvenReq trivial rfl) rfl
          (hashArguments_fixed call rfl rfl rfl) pkt (by change 0 < 6; decide)
      let t := xmssAnswer.res.toState after
      have stepAns : Steps image after 8 8 t :=
        path_steps xmssAnswer trivial (pin_entry (init_entry after rfl) rfl)
      have ws (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
      have all := Trace.ordinary ((stepB.trans stepC).trans (stepM.trans stepReq)) (hcall.trans (.ofSteps stepAns))
      have tHead : XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree (loNode (answer i q)) :=
        ⟨rfl, rfl, rfl, st.layerReg, st.treeReg, st.heightReg, advCount,
          (by change s.getReg .x21 + 16#64 = _; rw [st.authReg]),
          (by change s.getReg .x22 + 1#64 = _; rw [st.heightIndex, ofNat64_add]),
          (by change after.getMem 0x2200 = _; rw [ws]; rfl),
          (by change after.getMem 0x2208 = _; rw [ws]; rfl),
          shrLeaf⟩
      have tFrame : XmssFrame s t := by
        intro a ha hb
        change after.getMem a = s.getMem a
        rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide) (by
          change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
        exact (result_frame_outside_constants xmssEvenReq.res m 0x2000 0x2040 a ha (by decide)).trans
          (result_frame_outside_constants xmssMerge.res c 0x2000 0x2040 a ha (by decide))
      refine ⟨_, _, 1, t, ?_, ?_, by omega, all.costs rfl rfl rfl rfl, tFrame, rfl, tHead⟩
      · have : xmssBranch.res.steps ≤ 2 := by decide
        have : xmssCheck.res.steps ≤ 7 := by decide
        have : xmssMerge.res.steps ≤ 12 := by decide
        omega
      · have : xmssBranch.res.cycles ≤ 2 := by decide
        have : xmssCheck.res.cycles ≤ 14 := by decide
        have : xmssMerge.res.cycles ≤ 14 := by decide
        omega
    · let call := xmssOddReq.res.toState m
      have stepReq : Steps image m 10 10 call :=
        path_steps xmssOddReq trivial (pin_entry (init_entry m (mPc.trans (if_neg heven))) rfl)
      have pkt : hashInput call = reqXmssNode l.val ht (leaf / 2) tree left right := by
        apply buildReq call rfl rfl
        · change m.getReg .x28 = _; dsimp [left]; rw [if_neg heven]; exact cSib.1
        · change m.getReg .x29 = _; dsimp [left]; rw [if_neg heven]; exact cSib.2
        · change m.getReg .x23 = _; dsimp [right]; rw [if_neg heven]; exact st.nodeLo
        · change m.getReg .x24 = _; dsimp [right]; rw [if_neg heven]; exact st.nodeHi
        · rfl
        · rfl
        · rfl
        · rfl
      let q := reqXmssNode l.val ht (leaf / 2) tree left right
      let after := writeHash call (answer i q)
      have hcall : Trace image answer i call 1 130 1 1 after :=
        Trace.oneHash (path_ecall xmssOddReq trivial rfl) rfl
          (hashArguments_fixed call rfl rfl rfl) pkt (by change 0 < 6; decide)
      let t := xmssAnswer.res.toState after
      have stepAns : Steps image after 8 8 t :=
        path_steps xmssAnswer trivial (pin_entry (init_entry after rfl) rfl)
      have ws (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
      have all := Trace.ordinary ((stepB.trans stepC).trans (stepM.trans stepReq)) (hcall.trans (.ofSteps stepAns))
      have tHead : XmssHead t l (authPtr + 16#64) (leaf / 2) ((count + 1) / 2) (ht + 1) tree (loNode (answer i q)) :=
        ⟨rfl, rfl, rfl, st.layerReg, st.treeReg, st.heightReg, advCount,
          (by change s.getReg .x21 + 16#64 = _; rw [st.authReg]),
          (by change s.getReg .x22 + 1#64 = _; rw [st.heightIndex, ofNat64_add]),
          (by change after.getMem 0x2200 = _; rw [ws]; rfl),
          (by change after.getMem 0x2208 = _; rw [ws]; rfl),
          shrLeaf⟩
      have tFrame : XmssFrame s t := by
        intro a ha hb
        change after.getMem a = s.getMem a
        rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide) (by
          change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
        exact (result_frame_outside_constants xmssOddReq.res m 0x2000 0x2040 a ha (by decide)).trans
          (result_frame_outside_constants xmssMerge.res c 0x2000 0x2040 a ha (by decide))
      refine ⟨_, _, 1, t, ?_, ?_, by omega, all.costs rfl rfl rfl rfl, tFrame, rfl, tHead⟩
      · have : xmssBranch.res.steps ≤ 2 := by decide
        have : xmssCheck.res.steps ≤ 7 := by decide
        have : xmssMerge.res.steps ≤ 12 := by decide
        omega
      · have : xmssBranch.res.cycles ≤ 2 := by decide
        have : xmssCheck.res.cycles ≤ 14 := by decide
        have : xmssMerge.res.cycles ≤ 14 := by decide
        omega
  · simp only [hlt, ↓reduceIte]
    obtain ⟨ks, cs, t, hks, hcs, stepRest, tMem, tDone⟩ :=
      xmss_skip_step (cPc.trans (if_neg hlt)) cSib.1 cSib.2
        ((cReg .x31 (by decide) (by decide) (by decide)).trans st.src)
        ((cReg .x3 (by decide) (by decide) (by decide)).trans st.dst)
        ((cReg .x8 (by decide) (by decide) (by decide)).trans st.layerReg)
        ((cReg .x9 (by decide) (by decide) (by decide)).trans st.treeReg)
        ((cReg .x18 (by decide) (by decide) (by decide)).trans st.heightReg)
        (by rw [cReg .x19 (by decide) (by decide) (by decide)]; exact advCount)
        ((cReg .x21 (by decide) (by decide) (by decide)).trans st.authReg)
        ((cReg .x22 (by decide) (by decide) (by decide)).trans st.heightIndex)
        ((cReg .x23 (by decide) (by decide) (by decide)).trans st.nodeLo)
        ((cReg .x24 (by decide) (by decide) (by decide)).trans st.nodeHi)
        (by rw [cReg .x26 (by decide) (by decide) (by decide)]; exact shrLeaf)
    have : xmssBranch.res.steps ≤ 2 := by decide
    have : xmssCheck.res.steps ≤ 7 := by decide
    have : xmssBranch.res.cycles ≤ 2 := by decide
    have : xmssCheck.res.cycles ≤ 14 := by decide
    exact ⟨_, _, 0, t, by omega, by omega, by omega,
      .ofSteps ((stepB.trans stepC).trans stepRest),
      fun a ha hb => (tMem a).trans (chkFrame a ha hb), rfl, tDone⟩

def xmssClimbOn (answer : Tape) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH layer) → Node) : (i k : Nat) → Option Node × Nat
  | _, 0 => (some leafVal, 0)
  | i, k + 1 =>
    let prev := xmssClimbOn answer layer htTree lf leafVal auth i k
    match prev.1 with
    | none => (none, prev.2)
    | some cur =>
      if hk : k < htH layer then
        let idx := lf / 2 ^ k
        let sibIdx := idx ^^^ 1
        let sib := auth ⟨k, hk⟩
        if sibIdx < xmssLevelCount (htN layer) k then
          let left := if idx % 2 = 0 then cur else sib
          let right := if idx % 2 = 0 then sib else cur
          (some (loNode (answer (i + prev.2) (reqXmssNode layer.val (k + 1) (idx / 2) htTree left right))), prev.2 + 1)
        else
          if sib = (0#64, 0#64) then (some cur, prev.2)
          else (none, prev.2)
      else (some cur, prev.2)

theorem xmssClimbOn_const (h : Hash) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH layer) → Node) (i k : Nat) :
    (xmssClimbOn (fun _ => h) layer htTree lf leafVal auth i k).1 =
      xmssClimbOptF h layer htTree lf leafVal auth k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssClimbOn, xmssClimbOptF]
    dsimp only
    cases hp : (xmssClimbOn (fun _ => h) layer htTree lf leafVal auth i k).1 with
    | none => rw [← ih, hp]; rfl
    | some cur =>
      rw [← ih, hp]
      dsimp only [bind, Option.bind]
      by_cases hk : k < htH layer
      · rw [dif_pos hk, dif_pos hk]
        split
        · rfl
        · split <;> rfl
      · rw [dif_neg hk, dif_neg hk]

private theorem xor_one_eq (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    by_cases h : x % 2 = 0
    · have h1 : (x + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : x % 2 = 1 := by omega
      have h1 : (x - 1) % 2 = 0 := by omega
      simp [h0, h1]
  | succ i =>
    have hbit1 : Nat.testBit 1 (i + 1) = false := by
      rw [Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit]
    rw [hbit1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1
    by_cases h : x % 2 = 0
    · have : (x + 1) / 2 = x / 2 := by omega
      rw [if_pos h, this]
    · have : (x - 1) / 2 = x / 2 := by omega
      rw [if_neg h, this]

private theorem xmssLevelCount_two_pow (h k : Nat) (hk : k ≤ h) :
    xmssLevelCount (2 ^ h) k = 2 ^ (h - k) := by
  induction k with
  | zero => simp [xmssLevelCount]
  | succ k ih =>
    rw [xmssLevelCount_succ_right, ih (by omega)]
    have hexp : h - k = (h - (k + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    omega

private theorem xmssClimbOn_calls (answer : Tape) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (hlf : lf < htN layer) (leafVal : Node) (auth : Fin (htH layer) → Node) (i : Nat) :
    let out := xmssClimbOn answer layer htTree lf leafVal auth i (htH layer)
    out.2 ≤ htH layer - (if layer.val = 3 ∧ 256 ≤ lf then 1 else 0) ∧
    (out.1.isSome → out.2 = htH layer - (if layer.val = 3 ∧ 256 ≤ lf then 1 else 0)) := by
  have powCase (h k : Nat) (hk : k < h) (hle : lf < 2 ^ h) :
      (lf / 2 ^ k) ^^^ 1 < xmssLevelCount (2 ^ h) k := by
    rw [xmssLevelCount_two_pow h k hk.le, show h - k = (h - (k + 1)) + 1 by omega, pow_succ']
    have hexp : 2 ^ h = 2 * 2 ^ (h - (k + 1)) * 2 ^ k := by
      rw [Nat.mul_assoc, ← pow_add, ← pow_succ', show h - (k + 1) + k + 1 = h by omega]
    have hdiv : lf / 2 ^ k < 2 ^ (h - (k + 1)) * 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm (2 ^ (h - (k + 1))) 2, ← hexp]
      exact hle
    have hpow : 0 < 2 ^ (h - (k + 1)) := Nat.two_pow_pos _
    rw [xor_one_eq]
    by_cases he : (lf / 2 ^ k) % 2 = 0
    · rw [if_pos he]; omega
    · rw [if_neg he, Nat.mul_comm]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hdiv
  have stepProp (k : Nat) (hk : k < htH layer) :
      if layer.val = 3 ∧ 256 ≤ lf ∧ k = 7 then ¬ (lf / 2 ^ k) ^^^ 1 < xmssLevelCount (htN layer) k
      else (lf / 2 ^ k) ^^^ 1 < xmssLevelCount (htN layer) k := by
    rcases layer with ⟨lval, hlval⟩
    interval_cases lval <;> dsimp only
    · rw [if_neg (by omega)]; exact powCase 9 k hk hlf
    · rw [if_neg (by omega)]; exact powCase 10 k hk hlf
    · rw [if_neg (by omega)]; exact powCase 9 k hk hlf
    · have hk9 : k < 9 := hk
      rw [xor_one_eq]
      interval_cases k <;> dsimp [htN, xmssLevelCount] at hlf ⊢ <;>
        simp only [Nat.div_one, true_and, and_true, false_and, and_false, Nat.reduceEqDiff, ↓reduceIte] <;>
        split_ifs <;> omega
  have aux (k : Nat) (hk : k ≤ htH layer) :
      let out := xmssClimbOn answer layer htTree lf leafVal auth i k
      out.2 ≤ k - (if layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k then 1 else 0) ∧
      (out.1.isSome → out.2 = k - (if layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k then 1 else 0)) := by
    induction k with
    | zero => simp [xmssClimbOn]
    | succ k ih =>
      obtain ⟨hb, heq⟩ := ih (by omega)
      rw [xmssClimbOn]
      dsimp only
      cases hp : (xmssClimbOn answer layer htTree lf leafVal auth i k).1 with
      | none =>
        have hnone : (xmssClimbOn answer layer htTree lf leafVal auth i k).2 ≤
            k - (if layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k then 1 else 0) := hb
        refine ⟨?_, fun h => by simp at h⟩
        by_cases hbase : layer.val = 3 ∧ 256 ≤ lf
        · by_cases hk7 : 7 < k
          · have hk8 : 7 < k + 1 := by omega
            simp only [hbase.1, hbase.2, hk7, hk8, and_self, ↓reduceIte] at hnone ⊢; omega
          · by_cases hk8 : 7 < k + 1 <;>
              simp only [hbase.1, hbase.2, hk7, hk8, and_self, and_false, ↓reduceIte] at hnone ⊢ <;> omega
        · have hf1 : ¬ (layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k) := fun h => hbase ⟨h.1, h.2.1⟩
          have hf2 : ¬ (layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k + 1) := fun h => hbase ⟨h.1, h.2.1⟩
          simp only [hf1, hf2, ↓reduceIte] at hnone ⊢; omega
      | some cur =>
        have heq' := heq (by simp [hp])
        have hstep := stepProp k (by omega)
        by_cases hcond : layer.val = 3 ∧ 256 ≤ lf ∧ k = 7
        · rw [if_pos hcond] at hstep
          simp only [show k < htH layer from by omega, hstep, ↓reduceDIte, ↓reduceIte]
          have hnot7 : ¬ (7 < k) := by omega
          have hk8 : 7 < k + 1 := by omega
          simp only [hcond.1, hcond.2.1, hnot7, hk8, and_true, and_false, ↓reduceIte] at heq' ⊢
          by_cases hz : auth ⟨k, by omega⟩ = (0#64, 0#64)
          · simp only [hz, ↓reduceIte]; exact ⟨by omega, fun _ => by omega⟩
          · simp only [hz, ↓reduceIte]; exact ⟨by omega, fun h => by simp at h⟩
        · rw [if_neg hcond] at hstep
          simp only [show k < htH layer from by omega, hstep, ↓reduceDIte, ↓reduceIte]
          by_cases hbase : layer.val = 3 ∧ 256 ≤ lf
          · have hneq : k ≠ 7 := fun h => hcond ⟨hbase.1, hbase.2, h⟩
            by_cases hk7 : 7 < k
            · have hk8 : 7 < k + 1 := by omega
              simp only [hbase.1, hbase.2, hk7, hk8, and_self, ↓reduceIte] at heq' ⊢
              exact ⟨by omega, fun _ => by omega⟩
            · have hk8 : ¬ (7 < k + 1) := by omega
              simp only [hbase.1, hbase.2, hk7, hk8, and_false, ↓reduceIte] at heq' ⊢
              exact ⟨by omega, fun _ => by omega⟩
          · have hf1 : ¬ (layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k) := fun h => hbase ⟨h.1, h.2.1⟩
            have hf2 : ¬ (layer.val = 3 ∧ 256 ≤ lf ∧ 7 < k + 1) := fun h => hbase ⟨h.1, h.2.1⟩
            simp only [hf1, hf2, ↓reduceIte] at heq' ⊢
            exact ⟨by omega, fun _ => by omega⟩
  have hfin := aux (htH layer) (Nat.le_refl _)
  have h8 : layer.val = 3 → 7 < htH layer := by
    intro h3; have : layer = 3 := Fin.ext h3; subst layer; decide
  have hcond : (layer.val = 3 ∧ 256 ≤ lf ∧ 7 < htH layer) ↔ (layer.val = 3 ∧ 256 ≤ lf) :=
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h8 h.1⟩⟩
  simpa only [hcond] using hfin

structure NextLayer (s : MachineState) (layer : Fin 4) (treeIdx : Nat) (root : Node) : Prop where
  pc : s.pc = 0x19b0
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 (layer.val + 1)
  treeReg : s.getReg .x9 = htTreeAddr treeIdx layer
  rootMem : nodeAt s 0x2240 = root

def HtFrame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x24b0) ∨
    (0x24f0 ≤ a.toNat ∧ a.toNat < 0x3800) → t.getMem a = s.getMem a

theorem HtFrame.trans {s t u : MachineState} (first : HtFrame s t) (last : HtFrame t u) : HtFrame s u :=
  fun a ha => (last a ha).trans (first a ha)

private theorem xmss_steps (answer : Tape) (base : Nat) (l : Fin 4) (treeIdx : Nat)
    (leafVal : Node) (auth : Fin (htH l) → Node)
    {s : MachineState}
    (st : XmssHead s l (BitVec.ofNat 64 (authBase l)) (htLeafIdx treeIdx l) (htN l) 1
      (htTreeAddr treeIdx l) leafVal)
    (authMem : ∀ j : Fin (htH l), nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = auth j) :
    let out := xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) leafVal auth base (htH l)
    ∃ k c t, k ≤ 48 * htH l + 6 ∧ c ≤ 180 * htH l + 6 ∧
      Trace image answer base s k c out.2 out.2 t ∧ HtFrame s t ∧
      match out.1 with
      | none => t.pc = 0x1e64
      | some root => NextLayer t l treeIdx root := by
  have hHt : htH l ≤ 10 := by fin_cases l <;> decide
  have hauthLim : authBase l + 16 * htH l ≤ 0x2000 := by
    unfold authBase
    fin_cases l <;> decide
  have hauthBaseMod : authBase l % 8 = 0 := by
    unfold authBase
    fin_cases l <;> decide
  have hleafLim : htLeafIdx treeIdx l < 1024 := leafIndex_lt treeIdx l
  have hnLim : htN l ≤ 1024 := by fin_cases l <;> decide
  have xmssCnt_le (k : Nat) : xmssLevelCount (htN l) k ≤ 1024 := by
    induction k with
    | zero => exact hnLim
    | succ k ih => rw [xmssLevelCount_succ_right]; omega
  have loop (k : Nat) (hk : k ≤ htH l) :
      let out := xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) leafVal auth base k
      ∃ steps cyc t, steps ≤ 48 * k ∧ cyc ≤ 180 * k ∧
        Trace image answer base s steps cyc out.2 out.2 t ∧ XmssFrame s t ∧
        match out.1 with
        | none => t.pc = 0x1e64
        | some cur =>
          XmssHead t l (BitVec.ofNat 64 (authBase l + 16 * k))
            (htLeafIdx treeIdx l / 2 ^ k) (xmssLevelCount (htN l) k) (k + 1) (htTreeAddr treeIdx l) cur := by
    induction k with
    | zero =>
      refine ⟨0, 0, s, Nat.le_refl 0, Nat.le_refl 0, .empty _ _, fun _ _ _ => rfl, ?_⟩
      dsimp only [xmssClimbOn, xmssLevelCount]
      simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one]
      exact st
    | succ k ih =>
      obtain ⟨kp, cp, mid, kpb, cpb, prevTrace, prevFrame, prevState⟩ := ih (by omega)
      let prevOut := xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) leafVal auth base k
      change Trace image answer base s kp cp prevOut.2 prevOut.2 mid at prevTrace
      change (match (generalizing := false) prevOut.1 with
        | none => mid.pc = 0x1e64
        | some cur => XmssHead mid l (BitVec.ofNat 64 (authBase l + 16 * k))
            (htLeafIdx treeIdx l / 2 ^ k) (xmssLevelCount (htN l) k) (k + 1)
            (htTreeAddr treeIdx l) cur) at prevState
      rw [xmssClimbOn]
      dsimp only
      cases hprev : prevOut.1 with
      | none =>
        rw [hprev] at prevState
        change ∃ steps cyc t, steps ≤ 48 * (k + 1) ∧ cyc ≤ 180 * (k + 1) ∧
          Trace image answer base s steps cyc prevOut.2 prevOut.2 t ∧ XmssFrame s t ∧ t.pc = 0x1e64
        exact ⟨kp, cp, mid, by omega, by omega, prevTrace, prevFrame, prevState⟩
      | some cur =>
        have midHead : XmssHead mid l (BitVec.ofNat 64 (authBase l + 16 * k))
            (htLeafIdx treeIdx l / 2 ^ k) (xmssLevelCount (htN l) k) (k + 1)
            (htTreeAddr treeIdx l) cur := by
          rw [hprev] at prevState; exact prevState
        let kf : Fin (htH l) := ⟨k, by omega⟩
        have midAuth : nodeAt mid (BitVec.ofNat 64 (authBase l + 16 * k)) = auth kf := by
          have lo := prevFrame (BitVec.ofNat 64 (authBase l + 16 * k))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
          have hi : mid.getMem (BitVec.ofNat 64 (authBase l + 16 * k) + 8#64) =
              s.getMem (BitVec.ofNat 64 (authBase l + 16 * k) + 8#64) := by
            rw [ofNat64_add]
            exact prevFrame _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
              (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
          exact (Prod.ext lo hi).trans (authMem kf)
        have haddrBound : (BitVec.ofNat 64 (authBase l + 16 * k)).toNat + 16 ≤ 0x2000 := by
          have hkLt : authBase l + 16 * k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]; omega
        have haddrAlign : (BitVec.ofNat 64 (authBase l + 16 * k)).toNat % 8 = 0 := by
          have hkLt : authBase l + 16 * k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]; omega
        obtain ⟨ks, cs, qs, u, ksb, csb, _, stepTrace, stepFrame, next⟩ :=
          xmss_step_one answer (base + prevOut.2) midHead (by omega)
            ((Nat.div_le_self _ _).trans_lt hleafLim) (xmssCnt_le k) midAuth haddrBound haddrAlign
        have totTrace := prevTrace.trans stepTrace
        have totFrame := prevFrame.trans stepFrame
        have hdiv : (htLeafIdx treeIdx l / 2 ^ k) / 2 = htLeafIdx treeIdx l / 2 ^ (k + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        have haddrNext : BitVec.ofNat 64 (authBase l + 16 * k) + 16#64 =
            BitVec.ofNat 64 (authBase l + 16 * (k + 1)) := by
          rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofNat64_add]
          congr 1
        have hcntNext : (xmssLevelCount (htN l) k + 1) / 2 = xmssLevelCount (htN l) (k + 1) :=
          (xmssLevelCount_succ_right (htN l) k).symm
        dsimp only
        rw [dif_pos (by omega)]
        by_cases hlt : (htLeafIdx treeIdx l / 2 ^ k) ^^^ 1 < xmssLevelCount (htN l) k
        · rw [if_pos hlt] at next ⊢
          obtain ⟨hqs, uHead⟩ := next
          rw [hdiv, haddrNext, hcntNext] at uHead
          rw [hqs] at stepTrace
          dsimp only [prevOut, kf] at stepTrace uHead ⊢
          refine ⟨kp + ks, cp + cs, u, by omega, by omega,
            (prevTrace.trans stepTrace).costs (by omega) (by omega) rfl rfl, totFrame, ?_⟩
          rw [hdiv]
          exact uHead
        · rw [if_neg hlt] at next ⊢
          obtain ⟨hqs, next'⟩ := next
          rw [hqs] at stepTrace
          dsimp only [prevOut, kf] at stepTrace next' ⊢
          by_cases hz : auth ⟨k, by omega⟩ = (0#64, 0#64)
          · rw [if_pos hz] at next' ⊢
            rw [hdiv, haddrNext, hcntNext] at next'
            exact ⟨kp + ks, cp + cs, u, by omega, by omega,
              (prevTrace.trans stepTrace).costs (by omega) (by omega) rfl rfl, totFrame, next'⟩
          · rw [if_neg hz] at next' ⊢
            exact ⟨kp + ks, cp + cs, u, by omega, by omega,
              (prevTrace.trans stepTrace).costs (by omega) (by omega) rfl rfl, totFrame, next'⟩
  obtain ⟨kp, cp, u, kpb, cpb, loopTrace, loopFrame, loopState⟩ := loop (htH l) (Nat.le_refl _)
  have loopHt : HtFrame s u := fun a ha => loopFrame a (by omega) (by omega)
  cases hout : (xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) leafVal auth base (htH l)).1 with
  | none =>
    rw [hout] at loopState
    exact ⟨kp, cp, u, by omega, by omega, loopTrace, loopHt, by rw [hout]; exact loopState⟩
  | some root =>
    rw [hout] at loopState
    let b := xmssBranch.res.toState u
    have bReg (r : Reg) : b.getReg r = u.getReg r := by cases r <;> rfl
    have stepB : Steps image u xmssBranch.res.steps xmssBranch.res.cycles b :=
      block_steps xmssBranch (codeAt_drop image 0x1d7c 863 rfl (by decide)) trivial (init_entry u loopState.pc)
    have bPc : b.pc = 0x1d80 := by
      change (if !BitVec.ult (u.getReg .x18) (u.getReg .x22) then (0x1d84 : Word) else 0x1d80) = _
      rw [loopState.heightReg, loopState.heightIndex, wordUlt (by omega) (by omega)]
      simp
    let t := xmssDoneCommit.res.toState b
    have stepC : Steps image b 5 5 t :=
      path_steps xmssDoneCommit trivial (pin_entry (init_entry b bPc) (by rw [bReg]; exact loopState.dst))
    have tFrame : HtFrame u t := by
      intro a ha
      simp only [t, xmssDoneCommit.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
      rw [if_neg (fun h => by rw [h] at ha; revert ha; decide),
        if_neg (fun h => by rw [h] at ha; revert ha; decide)]
      rfl
    have tLayer : t.getReg .x8 = BitVec.ofNat 64 (l.val + 1) := by
      change b.getReg .x8 + 1#64 = _
      rw [bReg, loopState.layerReg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat64_add]
    have tRoot : nodeAt t 0x2240 = root :=
      Prod.ext (by
        simp only [nodeAt, t, xmssDoneCommit.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
        rw [show (0x2240 : Word) = 0x2240#64 from rfl, if_neg (by decide), if_pos rfl, bReg, loopState.nodeLo])
        (by
        simp only [nodeAt, t, xmssDoneCommit.res, Result.toState_getMem, memEval, Addr.eval, E.eval]
        rw [show (0x2240 : Word) + 8 = 0x2248#64 from rfl, if_pos rfl, bReg, loopState.nodeHi])
    have : xmssBranch.res.steps ≤ 1 := by decide
    have : xmssBranch.res.cycles ≤ 1 := by decide
    dsimp only
    rw [hout]
    exact ⟨kp + xmssBranch.res.steps + 5, cp + xmssBranch.res.cycles + 5, t, by omega, by omega,
      (loopTrace.trans (.ofSteps (stepB.trans stepC))).costs (by omega) (by omega) rfl rfl,
      loopHt.trans tFrame, ⟨rfl, (by change b.getReg .x31 = _; rw [bReg]; exact loopState.src), rfl, tLayer,
        (by change b.getReg .x9 = _; rw [bReg]; exact loopState.treeReg), tRoot⟩⟩

structure LayerResult where
  node : Option Node
  calls : Nat
  comps : Nat

def layerOn (answer : Tape) (i treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : Node) : LayerResult :=
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let search := digestSearchOn answer i l lf ta cur 8 (8 * lsig.ctr.toNat)
  match search.1 with
  | none => ⟨none, search.2, search.2⟩
  | some (_, ans) =>
    let w0 := ans.extractLsb' 0 64
    let w1 := ans.extractLsb' 64 64
    let base := i + search.2
    let ends := wotsEndsOn answer base l treeIdx w0 w1 lsig
    let cCalls := acceptedCalls l
    let leafRoot := loNode (answer (base + cCalls) (reqWotsCompress (htL l) (htL_le_22 l) l.val lf ta ends))
    let climb := xmssClimbOn answer l ta lf leafRoot lsig.auth (base + cCalls + 1) (htH l)
    ⟨climb.1, search.2 + cCalls + 1 + climb.2, search.2 + cCalls + 6 + climb.2⟩

theorem layerOn_const (h : Hash) (i treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : Node) :
    (layerOn (fun _ => h) i treeIdx l lsig cur).node = v3VerifyHtLayerF h treeIdx l lsig cur := by
  unfold layerOn v3VerifyHtLayerF findGroupCtr
  dsimp only
  have hs := digestSearchOn_const h i l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur 8 (8 * lsig.ctr.toNat)
  cases hfind : (digestSearchOn (fun _ => h) i l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur 8 (8 * lsig.ctr.toNat)).1 with
  | none =>
    have hnone : findCtrAux (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx treeIdx l) c (htTreeAddr treeIdx l) cur)))
        8 (8 * lsig.ctr.toNat) = none := by
      simpa [hfind] using hs.1.symm
    rw [hnone]
    rfl
  | some p =>
    obtain ⟨ctr, ans⟩ := p
    have hctr : findCtrAux (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx treeIdx l) c (htTreeAddr treeIdx l) cur)))
        8 (8 * lsig.ctr.toNat) = some ctr := by
      simpa [hfind] using hs.1.symm
    have hans : ans = h (reqWotsDigest l.val (htLeafIdx treeIdx l) ctr (htTreeAddr treeIdx l) cur) := by
      -- extract from digestSearchOn definition
      clear hs hctr
      have gen (fuel start j : Nat)
          (hmatch : (digestSearchOn (fun _ => h) j l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur fuel start).1 = some (ctr, ans)) :
          ans = h (reqWotsDigest l.val (htLeafIdx treeIdx l) ctr (htTreeAddr treeIdx l) cur) := by
        induction fuel generalizing start j with
        | zero => simp [digestSearchOn] at hmatch
        | succ fuel ih =>
          rw [digestSearchOn] at hmatch
          dsimp only at hmatch
          split at hmatch
          · injection hmatch with hpair
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            rfl
          · exact ih (start + 1) (j + 1) hmatch
      exact gen 8 (8 * lsig.ctr.toNat) i hfind
    rw [hctr]
    dsimp only
    rw [hans]
    let w0 := (h (reqWotsDigest l.val (htLeafIdx treeIdx l) ctr (htTreeAddr treeIdx l) cur)).extractLsb' 0 64
    let w1 := (h (reqWotsDigest l.val (htLeafIdx treeIdx l) ctr (htTreeAddr treeIdx l) cur)).extractLsb' 64 64
    have hends : wotsEndsOn (fun _ => h) (i + (digestSearchOn (fun _ => h) i l (htLeafIdx treeIdx l)
        (htTreeAddr treeIdx l) cur 8 (8 * lsig.ctr.toNat)).2) l treeIdx w0 w1 lsig =
        fun c => let d := extractDigit l w0 w1 c; wotsChainF h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) (lsig.wots c) d (htW l - 1 - d) := by
      funext c
      exact wotsChainOn_const h l (htLeafIdx treeIdx l) c.val (htTreeAddr treeIdx l) _ _ _ _
    rw [hends]
    exact xmssClimbOn_const h l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) _ lsig.auth _ (htH l)

def successfulCalls (l : Fin 4) (treeIdx : Nat) : Nat :=
  acceptedCalls l + 1 + (htH l - if l.val = 3 ∧ 256 ≤ htLeafIdx treeIdx l then 1 else 0)

theorem layerOn_bounds (answer : Tape) (i : Nat) (treeIdx : Fin BgsCode.HT_TOTAL_TREES) (l : Fin 4)
    (lsig : HtLayerSig l) (cur : Node) :
    let out := layerOn answer i treeIdx.val l lsig cur
    1 ≤ out.calls ∧ out.comps ≤ successfulCalls l treeIdx.val + 13 ∧
    (out.node.isSome → out.calls = (digestSearchOn answer i l (htLeafIdx treeIdx.val l)
      (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2 + successfulCalls l treeIdx.val) := by
  intro out
  have hlf : htLeafIdx treeIdx.val l < htN l := htLeafIdx_lt_htN treeIdx l
  dsimp only [out, layerOn]
  have hdPos : 1 ≤ (digestSearchOn answer i l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2 := by
    rw [digestSearchOn]
    dsimp only
    split <;> omega
  have hdLe : (digestSearchOn answer i l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2 ≤ 8 := by
    have gen (fuel start j : Nat) :
        (digestSearchOn answer j l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur fuel start).2 ≤ fuel := by
      induction fuel generalizing start j with
      | zero => rfl
      | succ fuel ih =>
        rw [digestSearchOn]; dsimp only
        split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · change 1 + (digestSearchOn answer (j + 1) l (htLeafIdx treeIdx.val l)
            (htTreeAddr treeIdx.val l) cur fuel (start + 1)).2 ≤ fuel + 1
          have := ih (start + 1) (j + 1)
          omega
    exact gen 8 (8 * lsig.ctr.toNat) i
  cases hsearch : (digestSearchOn answer i l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).1 with
  | none =>
    refine ⟨hdPos, ?_, fun h => by simp at h⟩
    change (digestSearchOn answer i l _ _ cur 8 _).2 ≤ successfulCalls l treeIdx.val + 13
    unfold successfulCalls
    omega
  | some p =>
    obtain ⟨_, ans⟩ := p
    dsimp only
    have hc := xmssClimbOn_calls answer l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) hlf
      (loNode (answer (i + (digestSearchOn answer i l (htLeafIdx treeIdx.val l)
          (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2 + acceptedCalls l)
        (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
          (wotsEndsOn answer (i + (digestSearchOn answer i l (htLeafIdx treeIdx.val l)
            (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2) l treeIdx.val
            (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) lsig))))
      lsig.auth (i + (digestSearchOn answer i l (htLeafIdx treeIdx.val l)
        (htTreeAddr treeIdx.val l) cur 8 (8 * lsig.ctr.toNat)).2 + acceptedCalls l + 1)
    unfold successfulCalls
    refine ⟨by omega, by omega, fun hs => by have he := hc.2 hs; omega⟩

theorem layer_run (answer : Tape) (i treeIdx : Nat) (ht : treeIdx < 2 ^ 37) (l : Fin 4) (lsig : HtLayerSig l)
    {s : MachineState} {cur : Node} (st : LayerHead s l treeIdx lsig.ctr.toNat cur)
    (wotsMem : ∀ j : Fin (htL l),
      maskedNode (nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 (lsig.wots j))
    (tritMem : ∀ j : Fin (htL l),
      s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 (lsig.wots j).2.2)
    (authMem : ∀ j : Fin (htH l),
      nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = lsig.auth j) :
    let out := layerOn answer i treeIdx l lsig cur
    ∃ k c t, k ≤ 25000 ∧ c ≤ 105000 ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with
      | none => t.pc = 0x1e64
      | some root => NextLayer t l treeIdx root) ∧ HtFrame s t := by
  intro out
  have hctrBits : htCtrStoredBits l ≤ 20 := by fin_cases l <;> decide
  have hctrBound : lsig.ctr.toNat < 2 ^ 20 :=
    lsig.ctr.isLt.trans_le (Nat.pow_le_pow_right (by decide) hctrBits)
  have hctrEndBound : 8 * lsig.ctr.toNat + 8 < 2 ^ 24 := by omega
  obtain ⟨k0, c0, hk0, hc0, steps0, dHead, setupFrame⟩ := layer_setup st ht hctrBound
  have setupHt : HtFrame s ((layerSetupResult l).toState s) := by
    intro a ha
    apply setupFrame
    · intro h; rw [h] at ha; revert ha; decide
    · intro h; rw [h] at ha; revert ha; decide
    · intro h; rw [h] at ha; revert ha; decide
    · intro h; rw [h] at ha; revert ha; decide
  obtain ⟨k1, c1, s1, kb1, cb1, dTrace, dNext⟩ :=
    digest_search answer i dHead 8 (by decide) rfl hctrEndBound
  let dOut := digestSearchOn answer i l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur 8 (8 * lsig.ctr.toNat)
  have dHt : HtFrame ((layerSetupResult l).toState s) s1 := by
    cases hdo : dOut.1 with
    | none =>
      rw [hdo] at dNext
      intro a ha
      apply dNext.2 a (by omega)
      intro h; rw [h] at ha; revert ha; decide
    | some p =>
      rw [hdo] at dNext
      intro a ha
      apply dNext.2.2.2.2 a (by omega)
      intro h; rw [h] at ha; revert ha; decide
  have preTrace := Trace.ordinary steps0 dTrace
  have preHt := setupHt.trans dHt
  dsimp only [out]
  unfold layerOn
  dsimp only
  cases hdo : dOut.1 with
  | none =>
    dsimp only at dNext
    rw [hdo] at dNext
    refine ⟨_, _, s1, by omega, by omega, preTrace.costs rfl rfl rfl rfl, dNext.1, preHt⟩
  | some p =>
    obtain ⟨_, ans⟩ := p
    dsimp only at dNext
    rw [hdo] at dNext
    obtain ⟨hacc, s1Pc, s1Regs, s1Digits, _⟩ := dNext
    let w0 := ans.extractLsb' 0 64
    let w1 := ans.extractLsb' 64 64
    have hsum : digitSum l w0 w1 = htTargetSum l := by
      dsimp only [wotsAcceptAns, wotsAccept, wotsAccept4Pair] at hacc
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hacc
      exact hacc.1.2
    have hsigLim := sigOff_small l
    have htritLim := tritOff_small l
    have wots1 : ∀ j : Fin (htL l),
        maskedNode (nodeAt s1 (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 (lsig.wots j) := by
      intro j
      have hj := j.isLt
      have hmul : 16 * j.val + 16 ≤ 16 * htL l := by omega
      have lo : s1.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) =
          s.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) :=
        preHt _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      have hi : s1.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) + 8) =
          s.getMem (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val) + 8) := by
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
        exact preHt _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      change maskedNode (s1.getMem _, s1.getMem _) = _
      rw [lo, hi]
      exact wotsMem j
    have trit1 : ∀ j : Fin (htL l),
        s1.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 (lsig.wots j).2.2 := by
      intro j
      have hj := j.isLt
      have hmul : 8 * j.val + 8 ≤ 8 * htL l := by omega
      rw [preHt _ (Or.inr (Or.inr ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩))]
      exact tritMem j
    obtain ⟨s2, cTrace, s2Pc, s2Regs, s2Ends, s2Mask, cFrame⟩ :=
      chains_run answer (i + dOut.2) l treeIdx w0 w1 lsig hsum s1Pc s1Regs s1Digits wots1 trit1
    have cHt : HtFrame s1 s2 := fun a ha =>
      cFrame a (by omega) (by intro h; rw [h] at ha; revert ha; decide)
        (by intro h; rw [h] at ha; revert ha; decide)
    obtain ⟨k3, c3, s3, kb3, cb3, compTrace, s3Head, compFrame⟩ :=
      compress_run answer (i + dOut.2 + acceptedCalls l) l treeIdx
        (wotsEndsOn answer (i + dOut.2) l treeIdx w0 w1 lsig) s2Pc s2Regs s2Ends s2Mask
    have compHt : HtFrame s2 s3 := fun a ha => compFrame a (by omega)
    have hauthLim : authBase l + 16 * htH l ≤ 0x2000 := by unfold authBase; fin_cases l <;> decide
    have auth3 : ∀ j : Fin (htH l), nodeAt s3 (BitVec.ofNat 64 (authBase l + 16 * j.val)) = lsig.auth j := by
      intro j
      have hj := j.isLt
      have hmul : 16 * j.val + 16 ≤ 16 * htH l := by omega
      have hlt64 : authBase l + 16 * j.val + 8 < 2 ^ 64 := by omega
      have fr := preHt.trans (cHt.trans compHt)
      have lo : s3.getMem (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
          s.getMem (BitVec.ofNat 64 (authBase l + 16 * j.val)) :=
        fr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      have hi : s3.getMem (BitVec.ofNat 64 (authBase l + 16 * j.val) + 8) =
          s.getMem (BitVec.ofNat 64 (authBase l + 16 * j.val) + 8) := by
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
        exact fr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      exact (Prod.ext lo hi).trans (authMem j)
    obtain ⟨k4, c4, s4, kb4, cb4, xmssTrace, xmssHt, xmssDone⟩ :=
      xmss_steps answer (i + dOut.2 + acceptedCalls l + 1) l treeIdx
        (loNode (answer (i + dOut.2 + acceptedCalls l)
          (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
            (wotsEndsOn answer (i + dOut.2) l treeIdx w0 w1 lsig))))
        lsig.auth s3Head auth3
    have compTrace' : Trace image answer (i + (dOut.2 + acceptedCalls l)) s2 k3 c3 6 1 s3 :=
      Nat.add_assoc i dOut.2 (acceptedCalls l) ▸ compTrace
    let compLeaf := loNode (answer (i + dOut.2 + acceptedCalls l)
      (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (wotsEndsOn answer (i + dOut.2) l treeIdx w0 w1 lsig)))
    let xmssOut := xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
      compLeaf lsig.auth (i + dOut.2 + acceptedCalls l + 1) (htH l)
    have xmssTrace' : Trace image answer (i + (dOut.2 + acceptedCalls l + 1)) s3 k4 c4
        xmssOut.2 xmssOut.2 s4 := by
      change Trace image answer (i + (dOut.2 + acceptedCalls l + 1)) s3 k4 c4
        (xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
          compLeaf lsig.auth (i + dOut.2 + acceptedCalls l + 1) (htH l)).2
        (xmssClimbOn answer l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l)
          compLeaf lsig.auth (i + dOut.2 + acceptedCalls l + 1) (htH l)).2 s4
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact xmssTrace
    have allTrace := ((preTrace.trans cTrace).trans compTrace').trans xmssTrace'
    have hl22 := lSmall l
    have haccLe := acceptedCalls_le l
    have hHt10 : htH l ≤ 10 := by fin_cases l <;> decide
    refine ⟨_, _, s4, by omega, by omega, allTrace.costs rfl rfl rfl rfl,
      xmssDone, ((preHt.trans cHt).trans compHt).trans xmssHt⟩

end ShrincsGolfCandidate.V3.VerifyHt

