import ShrincsGolfCandidate.V3.VerifyHt
import ShrincsGolfCandidate.V3.Compact2942.VerifyDigits2942

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyHt2942
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec VerifyClimb VerifyDigits VerifyHt VerifyDigits2942

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := VerifyImage.image

def wotsMaxOff (l : Fin 4) : Nat := if l.val = 3 then 7 else 3
def wotsDiv (l : Fin 4) : Nat := wotsMaxOff l + 1

def ctrAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0x23e0 + 8 * l.val)

def HtFrame2942 (l : Fin 4) (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2430)) →
    a ≠ ctrAddr l → t.getMem a = s.getMem a

theorem HtFrame2942.trans {l : Fin 4} {s t u : MachineState}
    (h1 : HtFrame2942 l s t) (h2 : HtFrame2942 l t u) : HtFrame2942 l s u :=
  fun a ha hn => (h2 a ha hn).trans (h1 a ha hn)

theorem HtFrame2942.of_htFrame {l : Fin 4} {s t : MachineState} (h : HtFrame s t) :
    HtFrame2942 l s t := fun a ha _ => h a ha

shrincs_block retryHead0 := pathRun {} image 0x233c 10 0x2318 (pin SymState.init .x8 0)
shrincs_block retryHead1 := pathRun {} image 0x233c 10 0x2318 (pin SymState.init .x8 1)
shrincs_block retryHead2 := pathRun {} image 0x233c 10 0x2318 (pin SymState.init .x8 2)
shrincs_block retryHead3 := pathRun {} image 0x233c 10 0x2318 (pin SymState.init .x8 3)
shrincs_block retryBranch := symRunAux {} (VerifyImage.code.drop 1231) 0x233c 1 SymState.init
shrincs_block retryCont0 := pathRun {} image 0x1bb8 5 0x2340 (pin SymState.init .x5 0x23e0)
shrincs_block retryCont1 := pathRun {} image 0x1bb8 5 0x2340 (pin SymState.init .x5 0x23e8)
shrincs_block retryCont2 := pathRun {} image 0x1bb8 5 0x2340 (pin SymState.init .x5 0x23f0)
shrincs_block retryCont3 := pathRun {} image 0x1bb8 5 0x2340 (pin SymState.init .x5 0x23f8)
shrincs_block digestRetry := pathRun {} image 0 30 0x1bb8 hashBases
shrincs_block loadDigest2942 := pathRun {} image 0x1c20 3 0x1c18 (pin SymState.init .x3 0x2200)

private def retryHeadResult : Fin 4 → Result
  | ⟨0, _⟩ => retryHead0.res
  | ⟨1, _⟩ => retryHead1.res
  | ⟨2, _⟩ => retryHead2.res
  | ⟨3, _⟩ => retryHead3.res

private def retryContResult : Fin 4 → Result
  | ⟨0, _⟩ => retryCont0.res
  | ⟨1, _⟩ => retryCont1.res
  | ⟨2, _⟩ => retryCont2.res
  | ⟨3, _⟩ => retryCont3.res

open private leafIndex_lt digest_header xmssQuery xmss_promote htH_small xmssOn_congr xmssOn_counts authArea chainMax htInput_ne sigPtrValid endAddr from ShrincsGolfCandidate.V3.VerifyHt

structure WotsScanHead (s : MachineState) (l : Fin 4) (treeIdx ctr : Nat) (cur : Node) (lo hi : Word) : Prop where
  dig : DigitCheckHead s l lo hi
  regs : ChainRegs s l treeIdx
  ctrMem : s.getMem (ctrAddr l) = BitVec.ofNat 64 ctr
  root : nodeAt s 0x2240 = cur

private theorem chainRegs_afterDigits {s t : MachineState} {l : Fin 4} {treeIdx : Nat}
    (regs : ChainRegs s l treeIdx) (frame : CheckFrame s t) : ChainRegs t l treeIdx :=
  ⟨(frame.1 _ (by decide)).trans regs.src, (frame.1 _ (by decide)).trans regs.dst,
    (frame.1 _ (by decide)).trans regs.layerReg, (frame.1 _ (by decide)).trans regs.treeReg,
    (frame.1 _ (by decide)).trans regs.heightReg, (frame.1 _ (by decide)).trans regs.radix,
    (frame.1 _ (by decide)).trans regs.chainCount, (frame.1 _ (by decide)).trans regs.leafReg,
    (frame.2 _ (by decide)).trans regs.countMem, (frame.1 _ (by decide)).trans regs.signature⟩

private theorem and_mask_mod (baseCtr off : Nat) (l : Fin 4)
    (hdiv : baseCtr % wotsDiv l = 0) (hoff : off ≤ wotsMaxOff l) (hbound : baseCtr + wotsMaxOff l < 2 ^ 24) :
    (BitVec.ofNat 64 (baseCtr + off) &&& BitVec.ofNat 64 (wotsMaxOff l)) = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  have h1 : baseCtr + off < 2 ^ 64 := by omega
  have h2 : wotsMaxOff l < 2 ^ 64 := by fin_cases l <;> decide
  have h3 : off < 2 ^ 64 := by fin_cases l <;> simp [wotsMaxOff] at hoff ⊢ <;> omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  fin_cases l
  · change (baseCtr + off) &&& (2 ^ 2 - 1) = off
    rw [Nat.and_two_pow_sub_one_eq_mod]; simp [wotsDiv, wotsMaxOff] at hdiv hoff; omega
  · change (baseCtr + off) &&& (2 ^ 2 - 1) = off
    rw [Nat.and_two_pow_sub_one_eq_mod]; simp [wotsDiv, wotsMaxOff] at hdiv hoff; omega
  · change (baseCtr + off) &&& (2 ^ 2 - 1) = off
    rw [Nat.and_two_pow_sub_one_eq_mod]; simp [wotsDiv, wotsMaxOff] at hdiv hoff; omega
  · change (baseCtr + off) &&& (2 ^ 3 - 1) = off
    rw [Nat.and_two_pow_sub_one_eq_mod]; simp [wotsDiv, wotsMaxOff] at hdiv hoff; omega

private theorem retry_exhaust {s : MachineState} {l : Fin 4} {baseCtr : Nat}
    (hpc : s.pc = 0x2318) (hreg : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hctr : s.getMem (ctrAddr l) = BitVec.ofNat 64 (baseCtr + wotsMaxOff l))
    (hdiv : baseCtr % wotsDiv l = 0) (hbound : baseCtr + wotsMaxOff l < 2 ^ 24) :
    ∃ k t, k ≤ 10 ∧ Steps image s k k t ∧ t.pc = 0x1f60 ∧ ∀ a : Word, t.getMem a = s.getMem a := by
  let h := (retryHeadResult l).toState s
  let t := retryBranch.res.toState h
  have headSteps : Steps image s (retryHeadResult l).steps (retryHeadResult l).cycles h := by
    have ent := pin_entry (init_entry s hpc) hreg
    fin_cases l
    · exact path_steps retryHead0 trivial ent
    · exact path_steps retryHead1 trivial ent
    · exact path_steps retryHead2 trivial ent
    · exact path_steps retryHead3 trivial ent
  have hpc' : h.pc = 0x233c := by fin_cases l <;> rfl
  have brSteps : Steps image h 1 1 t := block_steps retryBranch
    (codeAt_drop image 0x233c 1231 rfl (by decide)) trivial (init_entry h hpc')
  have h28 : h.getReg .x28 = (s.getMem (ctrAddr l) &&& BitVec.ofNat 64 (wotsMaxOff l)) := by
    fin_cases l <;> rfl
  have h6 : h.getReg .x6 = BitVec.ofNat 64 (wotsMaxOff l) := by
    fin_cases l <;> rfl
  have htpc : t.pc = 0x1f60 := by
    change (if h.getReg .x28 == h.getReg .x6 then (0x1f60 : Word) else 0x2340) = 0x1f60
    rw [h28, h6, hctr, and_mask_mod baseCtr (wotsMaxOff l) l hdiv le_rfl hbound]
    simp
  have hmem : ∀ a : Word, t.getMem a = s.getMem a := by
    intro a; change h.getMem a = s.getMem a; fin_cases l <;> rfl
  refine ⟨(retryHeadResult l).steps + 1, t, ?_, ?_, htpc, hmem⟩
  · fin_cases l <;> decide
  · have hsc : (retryHeadResult l).steps = (retryHeadResult l).cycles := by fin_cases l <;> decide
    exact (headSteps.trans brSteps).of_eq rfl (by omega)

private theorem retry_step (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4}
    {treeIdx baseCtr off : Nat} {cur : Node}
    (hpc : s.pc = 0x2318) (regs : ChainRegs s l treeIdx)
    (hlo : s.getReg .x21 = BitVec.ofNat 64 (htLLo l))
    (hhi : s.getReg .x22 = BitVec.ofNat 64 (htLHi l))
    (hlimLo : s.getReg .x23 = BitVec.ofNat 64 (htLimLo l))
    (hlimHi : s.getReg .x24 = BitVec.ofNat 64 (htLimHi l))
    (hsum : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l))
    (hctr : s.getMem (ctrAddr l) = BitVec.ofNat 64 (baseCtr + off))
    (hroot : nodeAt s 0x2240 = cur)
    (ht : treeIdx < 2 ^ 37) (hdiv : baseCtr % wotsDiv l = 0)
    (hoff : off < wotsMaxOff l) (hbound : baseCtr + wotsMaxOff l < 2 ^ 24) :
    let q := reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off + 1) (htTreeAddr treeIdx l) cur
    let d := loNode (answer i q)
    ∃ k c t, k ≤ 40 ∧ c ≤ 170 ∧ Trace image answer i s k c 1 1 t ∧
      WotsScanHead t l treeIdx (baseCtr + off + 1) cur d.1 d.2 ∧
      HtFrame2942 l s t := by
  intro q d
  let h := (retryHeadResult l).toState s
  let b := retryBranch.res.toState h
  let u := (retryContResult l).toState b
  let call := digestRetry.res.toState u
  let after := writeHash call (answer i q)
  let t := loadDigest2942.res.toState after
  have headSteps : Steps image s (retryHeadResult l).steps (retryHeadResult l).cycles h := by
    have ent := pin_entry (init_entry s hpc) regs.layerReg
    fin_cases l
    · exact path_steps retryHead0 trivial ent
    · exact path_steps retryHead1 trivial ent
    · exact path_steps retryHead2 trivial ent
    · exact path_steps retryHead3 trivial ent
  have hpc' : h.pc = 0x233c := by fin_cases l <;> rfl
  have brSteps : Steps image h 1 1 b := block_steps retryBranch
    (codeAt_drop image 0x233c 1231 rfl (by decide)) trivial (init_entry h hpc')
  have h28 : h.getReg .x28 = (s.getMem (ctrAddr l) &&& BitVec.ofNat 64 (wotsMaxOff l)) := by
    fin_cases l <;> rfl
  have h6 : h.getReg .x6 = BitVec.ofNat 64 (wotsMaxOff l) := by
    fin_cases l <;> rfl
  have bpc : b.pc = 0x2340 := by
    change (if h.getReg .x28 == h.getReg .x6 then (0x1f60 : Word) else 0x2340) = 0x2340
    rw [h28, h6, hctr, and_mask_mod baseCtr off l hdiv hoff.le hbound]
    have hne : BitVec.ofNat 64 off ≠ BitVec.ofNat 64 (wotsMaxOff l) :=
      ofNat64_ne (by fin_cases l <;> simp [wotsMaxOff] at hoff ⊢ <;> omega)
        (by fin_cases l <;> decide) (by omega)
    simp [hne]
  have bx5 : b.getReg .x5 = ctrAddr l := by fin_cases l <;> rfl
  have contSteps : Steps image b 3 3 u := by
    have ent := pin_entry (init_entry b bpc) bx5
    fin_cases l
    · exact path_steps retryCont0 trivial ent
    · exact path_steps retryCont1 trivial ent
    · exact path_steps retryCont2 trivial ent
    · exact path_steps retryCont3 trivial ent
  have upc : u.pc = 0x1bb8 := by fin_cases l <;> rfl
  have usrc : u.getReg .x31 = 0x2000 := by fin_cases l <;> exact regs.src
  have udst : u.getReg .x3 = 0x2200 := by fin_cases l <;> exact regs.dst
  have digSteps : Steps image u 23 23 call :=
    path_steps digestRetry trivial (hashBases_entry u _ upc usrc udst)
  have ec : fetch image call = some (.base .ECALL) := path_ecall digestRetry trivial rfl
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (baseCtr + off + 1) := by
    have eq : u.getReg .x7 = s.getMem (ctrAddr l) + BitVec.ofNat 64 1 := by fin_cases l <;> rfl
    rw [eq, hctr, ofNat64_add]
  have u8 : u.getReg .x8 = BitVec.ofNat 64 l.val := by fin_cases l <;> rfl
  have u9 : u.getReg .x9 = htTreeAddr treeIdx l := by fin_cases l <;> exact regs.treeReg
  have u26 : u.getReg .x26 = BitVec.ofNat 64 (htLeafIdx treeIdx l) := by fin_cases l <;> exact regs.leafReg
  have uMem (a : Word) : u.getMem a = if a = ctrAddr l then BitVec.ofNat 64 (baseCtr + off + 1) else s.getMem a := by
    have eq : u.getMem a = if a = ctrAddr l then s.getMem (ctrAddr l) + BitVec.ofNat 64 1 else s.getMem a := by
      fin_cases l <;> rfl
    rw [eq, hctr, ofNat64_add]
  have uRootLo : u.getMem 0x2240 = cur.1 := by
    rw [uMem, if_neg (by fin_cases l <;> decide)]; exact congrArg Prod.fst hroot
  have uRootHi : u.getMem 0x2248 = cur.2 := by
    rw [uMem, if_neg (by fin_cases l <;> decide)]; exact congrArg Prod.snd hroot
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((36 : Word) ||| (u.getReg .x8 <<< 8) ||| (u.getReg .x26 <<< 12) ||| (u.getReg .x7 <<< 24))
      (u.getReg .x9) (u.getMem 0x2240) (u.getMem 0x2248) 0 0 0 0 = q
    rw [u8, u26, u7, u9, uRootLo, uRootHi,
      digest_header _ _ _ l.isLt (leafIndex_lt _ _) (by omega)]
    rfl
  have trHash : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash ec rfl (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have readSteps : Steps image after 2 2 t :=
    path_steps loadDigest2942 trivial (pin_entry (init_entry after rfl) rfl)
  have whole := Trace.ordinary (((headSteps.trans brSteps).trans contSteps).trans digSteps)
    (trHash.trans (.ofSteps readSteps))
  have words (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
  have tMem (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat) : t.getMem a = u.getMem a := by
    change after.getMem a = u.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 rfl (by decide)
      (by change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat; omega)]
    exact result_frame_outside_constants digestRetry.res u 0x2000 0x2040 a (by omega) (by decide)
  have callReg (r : Reg) (hr : r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨
      r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) :
      t.getReg r = s.getReg r := by
    have h1 : t.getReg r = after.getReg r := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h1, writeHash_reg]
    fin_cases l <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have tSrc : t.getReg .x31 = 0x2000 := by
    change after.getReg .x31 = 0x2000; rw [writeHash_reg]; rfl
  have tDst : t.getReg .x3 = 0x2200 := rfl
  have tLayer : t.getReg .x8 = BitVec.ofNat 64 l.val := by
    change after.getReg .x8 = _; rw [writeHash_reg]; fin_cases l <;> rfl
  refine ⟨_, _, t, ?_, ?_, whole, ?_, ?_⟩
  · fin_cases l <;> decide
  · fin_cases l <;> decide
  · refine ⟨⟨rfl, by change after.getMem 0x2200 = _; rw [words]; rfl,
        by change after.getMem 0x2208 = _; rw [words]; rfl,
        (callReg .x19 (by decide)).trans regs.radix,
        (callReg .x21 (by decide)).trans hlo, (callReg .x22 (by decide)).trans hhi,
        (callReg .x23 (by decide)).trans hlimLo, (callReg .x24 (by decide)).trans hlimHi,
        (callReg .x25 (by decide)).trans hsum⟩,
      ⟨tSrc, tDst, tLayer, (callReg .x9 (by decide)).trans regs.treeReg,
        (callReg .x18 (by decide)).trans regs.heightReg, (callReg .x19 (by decide)).trans regs.radix,
        (callReg .x20 (by decide)).trans regs.chainCount, (callReg .x26 (by decide)).trans regs.leafReg,
        by rw [tMem 0x24e0 (by decide), uMem, if_neg (by fin_cases l <;> decide)]; exact regs.countMem,
        (callReg .x27 (by decide)).trans regs.signature⟩,
      by rw [tMem (ctrAddr l) (by fin_cases l <;> decide), uMem, if_pos rfl],
      Prod.ext (by change t.getMem 0x2240 = cur.1; rw [tMem 0x2240 (by decide)]; exact uRootLo)
        (by change t.getMem 0x2248 = cur.2; rw [tMem 0x2248 (by decide)]; exact uRootHi)⟩
  · intro a ha hn
    rw [tMem a (by omega), uMem, if_neg hn]

structure WotsScanResult where
  found : Option (Nat × Node)
  calls : Nat

def wotsScanOn (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node) :
    Nat → Nat → WotsScanResult
  | 0, off =>
    let d := loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur))
    if wotsAccept l d.1 d.2 then ⟨some (off, d), 1⟩ else ⟨none, 1⟩
  | fuel + 1, off =>
    let d := loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur))
    if wotsAccept l d.1 d.2 then ⟨some (off, d), 1⟩
    else
      let rest := wotsScanOn answer (i + 1) l treeIdx baseCtr cur fuel (off + 1)
      ⟨rest.found, 1 + rest.calls⟩

theorem wotsScanOn_bounds (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node)
    (fuel off : Nat) :
    let r := wotsScanOn answer i l treeIdx baseCtr cur fuel off
    1 ≤ r.calls ∧ r.calls ≤ fuel + 1 ∧
      ∀ o d, r.found = some (o, d) →
        off ≤ o ∧ o ≤ off + fuel ∧ wotsAccept l d.1 d.2 = true ∧ r.calls = o - off + 1 ∧
        d = loNode (answer (i + (o - off)) (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + o) (htTreeAddr treeIdx l) cur)) := by
  induction fuel generalizing i off with
  | zero =>
    unfold wotsScanOn; dsimp only
    split
    · rename_i ha
      dsimp only
      refine ⟨le_rfl, le_rfl, ?_⟩
      intro o d heq; injection heq with h1; injection h1 with ho hd; subst o d
      exact ⟨le_rfl, le_rfl, ha, by omega, by simp⟩
    · dsimp only; exact ⟨le_rfl, le_rfl, fun _ _ h => by cases h⟩
  | succ fuel ih =>
    unfold wotsScanOn; dsimp only
    split
    · rename_i ha
      dsimp only
      refine ⟨le_rfl, by omega, ?_⟩
      intro o d heq; injection heq with h1; injection h1 with ho hd; subst o d
      exact ⟨le_rfl, by omega, ha, by omega, by simp⟩
    · dsimp only
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (off + 1)
      refine ⟨by omega, by omega, ?_⟩
      intro o d heq
      obtain ⟨ha, hb, hc, hd, he⟩ := h3 o d heq
      refine ⟨by omega, by omega, hc, by omega, ?_⟩
      rw [show i + (o - off) = i + 1 + (o - (off + 1)) by omega]
      exact he

private theorem wots_scan_loop (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx baseCtr : Nat) (cur : Node)
    (ht : treeIdx < 2 ^ 37) (hdiv : baseCtr % wotsDiv l = 0) (hbound : baseCtr + wotsMaxOff l < 2 ^ 24) :
    ∀ (fuel off : Nat), off + fuel = wotsMaxOff l →
    ∀ (s : MachineState),
      let d := loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + off) (htTreeAddr treeIdx l) cur))
      WotsScanHead s l treeIdx (baseCtr + off) cur d.1 d.2 →
      let r := wotsScanOn answer i l treeIdx baseCtr cur fuel off
      ∃ k c t, k ≤ 188 + 228 * fuel + 10 ∧ c ≤ 322 + 492 * fuel + 10 ∧
        Trace image answer (i + 1) s k c (r.calls - 1) (r.calls - 1) t ∧
        (match r.found with
          | none => t.pc = 0x1f60
          | some (_, df) => t.pc = 0x1c88 ∧ ChainRegs t l treeIdx ∧
              ∀ j : Fin (htL l), t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l df.1 df.2 j)) ∧
        HtFrame2942 l s t := by
  intro fuel
  induction fuel generalizing i with
  | zero =>
    intro off hoff s d head
    obtain ⟨kd, cd, chk, kdb, cdb, chkPath, chkPc, chkFrame, computed⟩ := digits_check_2942 head.dig
    have chkHt : HtFrame2942 l s chk := fun a ha _ => chkFrame.2 a (by omega)
    have hscan : wotsScanOn answer i l treeIdx baseCtr cur 0 off =
        if wotsAccept l d.1 d.2 then ⟨some (off, d), 1⟩ else ⟨none, 1⟩ := rfl
    rw [hscan]
    by_cases ha : wotsAccept l d.1 d.2 = true
    · rw [if_pos ha]
      exact ⟨kd, cd, chk, by omega, by omega, .ofSteps chkPath,
        ⟨chkPc.trans (if_pos ha), chainRegs_afterDigits head.regs chkFrame, computed ha⟩, chkHt⟩
    · rw [if_neg ha]
      have ho : off = wotsMaxOff l := by omega
      have cpc : chk.pc = 0x2318 := chkPc.trans (if_neg ha)
      have creg : chk.getReg .x8 = BitVec.ofNat 64 l.val := (chkFrame.1 .x8 (by decide)).trans head.regs.layerReg
      have cctr : chk.getMem (ctrAddr l) = BitVec.ofNat 64 (baseCtr + wotsMaxOff l) := by
        rw [chkFrame.2 (ctrAddr l) (by fin_cases l <;> decide), head.ctrMem, ho]
      obtain ⟨ke, t, keb, exhPath, exhPc, exhMem⟩ := retry_exhaust cpc creg cctr hdiv hbound
      exact ⟨kd + ke, cd + ke, t, by omega, by omega, .ofSteps (chkPath.trans exhPath),
        exhPc, fun a h hn => (exhMem a).trans (chkHt a h hn)⟩
  | succ fuel ih =>
    intro off hoff s d head
    obtain ⟨kd, cd, chk, kdb, cdb, chkPath, chkPc, chkFrame, computed⟩ := digits_check_2942 head.dig
    have chkHt : HtFrame2942 l s chk := fun a ha _ => chkFrame.2 a (by omega)
    have hscan : wotsScanOn answer i l treeIdx baseCtr cur (fuel + 1) off =
        if wotsAccept l d.1 d.2 then ⟨some (off, d), 1⟩
        else
          let rest := wotsScanOn answer (i + 1) l treeIdx baseCtr cur fuel (off + 1)
          ⟨rest.found, 1 + rest.calls⟩ := rfl
    rw [hscan]
    by_cases ha : wotsAccept l d.1 d.2 = true
    · rw [if_pos ha]
      exact ⟨kd, cd, chk, by omega, by omega, .ofSteps chkPath,
        ⟨chkPc.trans (if_pos ha), chainRegs_afterDigits head.regs chkFrame, computed ha⟩, chkHt⟩
    · rw [if_neg ha]
      have cpc : chk.pc = 0x2318 := chkPc.trans (if_neg ha)
      have cregs : ChainRegs chk l treeIdx := chainRegs_afterDigits head.regs chkFrame
      have clo : chk.getReg .x21 = BitVec.ofNat 64 (htLLo l) := (chkFrame.1 .x21 (by decide)).trans head.dig.lowCount
      have chi : chk.getReg .x22 = BitVec.ofNat 64 (htLHi l) := (chkFrame.1 .x22 (by decide)).trans head.dig.highCount
      have climLo : chk.getReg .x23 = BitVec.ofNat 64 (htLimLo l) := (chkFrame.1 .x23 (by decide)).trans head.dig.lowLimit
      have climHi : chk.getReg .x24 = BitVec.ofNat 64 (htLimHi l) := (chkFrame.1 .x24 (by decide)).trans head.dig.highLimit
      have csum : chk.getReg .x25 = BitVec.ofNat 64 (htTargetSum l) := (chkFrame.1 .x25 (by decide)).trans head.dig.sumLimit
      have cctr : chk.getMem (ctrAddr l) = BitVec.ofNat 64 (baseCtr + off) :=
        (chkFrame.2 (ctrAddr l) (by fin_cases l <;> decide)).trans head.ctrMem
      have croot : nodeAt chk 0x2240 = cur := Prod.ext
        ((chkFrame.2 0x2240 (by decide)).trans (congrArg Prod.fst head.root))
        ((chkFrame.2 0x2248 (by decide)).trans (congrArg Prod.snd head.root))
      obtain ⟨kr, cr, next, krb, crb, rPath, nextHead, rHt⟩ :=
        retry_step answer (i + 1) cpc cregs clo chi climLo climHi csum cctr croot ht hdiv (by omega) hbound
      have nextHead' : WotsScanHead next l treeIdx (baseCtr + (off + 1)) cur
          (loNode (answer (i + 1) (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + (off + 1)) (htTreeAddr treeIdx l) cur))).1
          (loNode (answer (i + 1) (reqWotsDigest l.val (htLeafIdx treeIdx l) (baseCtr + (off + 1)) (htTreeAddr treeIdx l) cur))).2 := by
        simpa only [Nat.add_assoc] using nextHead
      obtain ⟨kt, ct, t, ktb, ctb, restPath, done, restHt⟩ := ih (i + 1) (off + 1) (by omega) next nextHead'
      have hb := (wotsScanOn_bounds answer (i + 1) l treeIdx baseCtr cur fuel (off + 1)).1
      let rest := wotsScanOn answer (i + 1) l treeIdx baseCtr cur fuel (off + 1)
      have tr := Trace.ordinary chkPath (rPath.trans restPath)
      refine ⟨kd + kr + kt, cd + cr + ct, t, by omega, by omega,
        tr.costs (by omega) (by omega) (by dsimp only [rest] at hb ⊢; omega) (by dsimp only [rest] at hb ⊢; omega),
        done, chkHt.trans (rHt.trans restHt)⟩

theorem xmss_steps_2942 (answer : Tape) (i : Nat) (layer : Fin 4) (index ptr : Nat)
    (tree : Word) (node : Node) (s : MachineState) (head : XmssHead s layer 1 index ptr tree node)
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 * htH layer ≤ 0x2000)
    (n : Nat) (hn : n ≤ htH layer) :
    let res := xmssOn answer i layer index tree (fun j => nodeAt s (BitVec.ofNat 64 (ptr + 16 * j))) node n
    ∃ k c t, k ≤ 37 * n ∧ c ≤ 166 * n ∧ Trace image answer i s k c res.calls res.calls t ∧
      (match res.node with
        | none => t.pc = 0x1f60
        | some root => XmssHead t layer (n + 1) (index / 2 ^ n) (ptr + 16 * n) tree root) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n with
  | zero =>
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, by simpa only [pow_zero, Nat.div_one,
      Nat.mul_zero, Nat.add_zero, xmssOn] using head, fun _ _ => rfl⟩
  | succ n ih =>
    let auth := fun j => nodeAt s (BitVec.ofNat 64 (ptr + 16 * j))
    let prev := xmssOn answer i layer index tree auth node n
    obtain ⟨k, c, mid, hk, hc, part, last, keep⟩ := ih (by omega)
    change Trace image answer i s k c prev.calls prev.calls mid at part
    change (match prev.node with | none => _ | some _ => _) at last
    cases hv : prev.node with
    | none =>
      rw [hv] at last
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv, hv]
      exact ⟨k, c, mid, by omega, by omega, part, last, keep⟩
    | some root =>
      rw [hv] at last
      let idx := index / 2 ^ n
      let p := ptr + 16 * n
      let a := BitVec.ofNat 64 p
      have hptr : p + 16 ≤ 0x2000 := by dsimp [p]; omega
      have hidx : idx < 1024 := (Nat.div_le_self _ _).trans_lt hi
      have low : a.toNat < 0x2000 := by
        change (BitVec.ofNat 64 p).toNat < _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p < 0x2000) (by decide))]
        omega
      have high : (a + 8).toNat < 0x2000 := by
        change (BitVec.ofNat 64 p + BitVec.ofNat 64 8).toNat < _
        rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p + 8 < 0x2000) (by decide))]
        omega
      have same : nodeAt mid a = auth n := Prod.ext (keep _ (Or.inl low)) (keep _ (Or.inl high))
      have nextIdx : idx / 2 = index / 2 ^ (n + 1) := by dsimp [idx]; rw [Nat.div_div_eq_div_mul, pow_succ]
      have nextPtr : p + 16 = ptr + 16 * (n + 1) := by dsimp [p]; omega
      have resEq : xmssOn answer i layer index tree auth node (n + 1) =
          if (idx ^^^ 1) < xmssLevelCount (htN layer) n then
            ⟨some (loNode (answer (i + prev.calls) (xmssQuery layer (n + 1) idx tree root (auth n)))), prev.calls + 1⟩
          else if auth n = (0, 0) then prev else ⟨none, prev.calls⟩ := by
        rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv]
      dsimp only
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [resEq]
      by_cases paired : (idx ^^^ 1) < xmssLevelCount (htN layer) n
      · simp only [if_pos paired]
        obtain ⟨t, trace0, head', mem⟩ := xmss_step answer (i + prev.calls) last hn (by omega)
          (by simpa only [Nat.add_sub_cancel] using paired) hidx (by omega) hptr
        have trace := (VerifyTransfer.trace_nonreject trace0 (by rw [last.pc]; decide)
          (VerifyTransfer.not_trap_of_pc (by rw [head'.pc]; decide) (by rw [head'.pc]; decide) (by rw [head'.pc]; decide))).1
        rw [nextIdx, nextPtr, same] at head'
        have lim : (if index / 2 ^ n % 2 = 0 then 37 else 36) ≤ 37 := by split <;> decide
        refine ⟨_, _, t, by omega, by omega, part.trans trace, head', fun addr ha => (mem addr ha).trans (keep addr ha)⟩
      · rw [if_neg paired]
        obtain ⟨k', t, small, path0, mem, ready⟩ := xmss_promote last hn (by omega) hidx
          (by simpa only [Nat.add_sub_cancel] using paired) (by omega) hptr
        have path := (VerifyTransfer.steps_noDigits path0 (by rw [last.pc]; decide)).1
        rw [same] at ready
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero] at ready ⊢
          rw [nextIdx, nextPtr] at ready
          refine ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ?_, fun addr ha => (mem addr).trans (keep addr ha)⟩
          rwa [hv]
        · rw [if_neg zero] at ready ⊢
          exact ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ready, fun addr ha => (mem addr).trans (keep addr ha)⟩

structure LayerResult2942 where
  node : Option (Nat × Node)
  calls : Nat
  comps : Nat

def layerAfterDigits2942 (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4)
    (sig : HtLayerSig l) (off : Nat) (d : Node) (scanCalls : Nat) : LayerResult2942 :=
  let calls := chainCalls l d.1 d.2 (htL l)
  let ends := chainEndOn answer (i + scanCalls) l treeIdx d.1 d.2 sig
  let q := reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends
  let root := loNode (answer (i + scanCalls + calls) q)
  let climb := xmssOn answer (i + scanCalls + calls + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
    (authOn l sig) root (htH l)
  ⟨climb.node.map (fun r => (off, r)), scanCalls + calls + 1 + climb.calls, scanCalls + calls + 6 + climb.calls⟩

def layerOn2942 (answer : Tape) (i : Nat) (treeIdx : Nat) (l : Fin 4) (sig : HtLayerSig l)
    (cur : Node) : LayerResult2942 :=
  let scan := wotsScanOn answer i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  match scan.found with
  | none => ⟨none, scan.calls, scan.calls⟩
  | some (off, d) => layerAfterDigits2942 answer i treeIdx l sig off d scan.calls

theorem layerOn2942_comps (answer : Tape) (i : Nat) (treeIdx : Fin BgsCode.HT_TOTAL_TREES)
    (l : Fin 4) (sig : HtLayerSig l) (cur : Node) :
    (layerOn2942 answer i treeIdx.val l sig cur).comps ≤ acceptedCalls l + 5 + wotsMaxOff l := by
  unfold layerOn2942
  dsimp only
  let scan := wotsScanOn answer i l treeIdx.val sig.ctr.toNat cur (wotsMaxOff l) 0
  obtain ⟨_, hsc, hfd⟩ := wotsScanOn_bounds answer i l treeIdx.val sig.ctr.toNat cur (wotsMaxOff l) 0
  change scan.calls ≤ wotsMaxOff l + 1 at hsc
  rw [show wotsScanOn answer i l treeIdx.val sig.ctr.toNat cur (wotsMaxOff l) 0 = scan from rfl]
  cases hf : scan.found with
  | none =>
    change scan.calls ≤ acceptedCalls l + 5 + wotsMaxOff l
    unfold acceptedCalls; fin_cases l <;> simp [wotsMaxOff] at hsc ⊢ <;> omega
  | some p =>
    rcases p with ⟨off, d⟩
    obtain ⟨_, _, hacc, _, _⟩ := hfd off d hf
    unfold layerAfterDigits2942
    dsimp only
    have hch := chainCalls_full l d.1 d.2 hacc
    let ends := chainEndOn answer (i + scan.calls) l treeIdx.val d.1 d.2 sig
    let root := loNode (answer (i + scan.calls + chainCalls l d.1 d.2 (htL l))
      (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) ends))
    have hcl := (xmssOn_counts answer (i + scan.calls + chainCalls l d.1 d.2 (htL l) + 1) l
      (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) (authOn l sig) root (htH l)
      (Nat.le_refl _) (htLeafIdx_lt_htN treeIdx l)).1
    dsimp only [root, ends] at hcl
    unfold acceptedCalls; omega

private theorem htReadNode2942 {l : Fin 4} {s t : MachineState} (frame : HtFrame2942 l s t)
    (n : Nat) (h : n + 8 < 0x2000) :
    nodeAt t (BitVec.ofNat 64 n) = nodeAt s (BitVec.ofNat 64 n) := by
  have ne1 : BitVec.ofNat 64 n ≠ ctrAddr l := by
    intro eq; have h1 := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    fin_cases l <;> simp [ctrAddr] at h1 <;> omega
  have ne2 : BitVec.ofNat 64 n + BitVec.ofNat 64 8 ≠ ctrAddr l := by
    intro eq; rw [ofNat64_add] at eq; have h1 := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    fin_cases l <;> simp [ctrAddr] at h1 <;> omega
  apply Prod.ext
  · apply frame _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ne1
  · apply frame _ (Or.inl (by change (BitVec.ofNat 64 n + BitVec.ofNat 64 8).toNat < _; rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h)) ne2

theorem layer_run_2942 (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat} {cur : Node}
    (sig : HtLayerSig l) (head : LayerHead s l treeIdx sig.ctr.toNat cur) (ht : treeIdx < 2 ^ 37)
    (hdiv : sig.ctr.toNat % wotsDiv l = 0)
    (sigWots : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 (sig.wots j))
    (sigTop : ∀ j : Fin (htL l), (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2)
    (sigAuth : ∀ j : Fin (htH l), nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = sig.auth j) :
    let out := layerOn2942 answer i treeIdx l sig cur
    ∃ k c t, k ≤ 25000 ∧ c ≤ 109000 ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1f60 | some (_, root) => NextLayer t l treeIdx root) ∧
      HtFrame2942 l s t := by
  intro out
  have ctrBound : sig.ctr.toNat + wotsMaxOff l < 2 ^ 24 := by
    have hlt := sig.ctr.isLt
    fin_cases l <;> simp [htCtrBits, wotsMaxOff] at hlt ⊢ <;> omega
  obtain ⟨k0, c0, b, k0b, c0b, pre0, checkHead, regs, mem0⟩ := digest_run answer i head ht (by omega)
  have pre := (VerifyTransfer.trace_nonreject pre0 (by rw [head.pc]; decide)
    (VerifyTransfer.not_trap_of_pc (by rw [checkHead.pc]; decide) (by rw [checkHead.pc]; decide) (by rw [checkHead.pc]; decide))).1
  have bHt : HtFrame2942 l s b := fun a ha _ => mem0 a (by omega) (htInput_ne a ha _ (by decide))
  have bCtr : b.getMem (ctrAddr l) = BitVec.ofNat 64 (sig.ctr.toNat + 0) := by
    rw [mem0 (ctrAddr l) (by fin_cases l <;> decide) (by fin_cases l <;> decide)]
    unfold ctrAddr; rw [head.ctrMem, Nat.add_zero]
  have bRoot : nodeAt b 0x2240 = cur := Prod.ext
    ((mem0 0x2240 (by decide) (by decide)).trans (congrArg Prod.fst head.root))
    ((mem0 0x2248 (by decide) (by decide)).trans (congrArg Prod.snd head.root))
  have scanHead : WotsScanHead b l treeIdx (sig.ctr.toNat + 0) cur
      (loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx l) (sig.ctr.toNat + 0) (htTreeAddr treeIdx l) cur))).1
      (loNode (answer i (reqWotsDigest l.val (htLeafIdx treeIdx l) (sig.ctr.toNat + 0) (htTreeAddr treeIdx l) cur))).2 := by
    simpa only [Nat.add_zero] using WotsScanHead.mk checkHead regs bCtr bRoot
  obtain ⟨ks, cs, checked, ksb, csb, scanPath, scanDone, scanHt⟩ :=
    wots_scan_loop answer i l treeIdx sig.ctr.toNat cur ht hdiv ctrBound (wotsMaxOff l) 0 (by omega) b scanHead
  let scan := wotsScanOn answer i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  obtain ⟨hsc1, hsc2, hscF⟩ := wotsScanOn_bounds answer i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0
  change 1 ≤ scan.calls at hsc1
  change scan.calls ≤ wotsMaxOff l + 1 at hsc2
  have before := (pre.trans scanPath).costs rfl rfl (by change 1 + (scan.calls - 1) = scan.calls; omega)
    (by change 1 + (scan.calls - 1) = scan.calls; omega)
  have beforeHt : HtFrame2942 l s checked := bHt.trans scanHt
  have hmo : wotsMaxOff l ≤ 7 := by fin_cases l <;> decide
  cases hsf : scan.found with
  | none =>
    have outEq : out = ⟨none, scan.calls, scan.calls⟩ := by
      unfold out layerOn2942; dsimp only; rw [show wotsScanOn answer i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0 = scan from rfl, hsf]
    rw [outEq]
    exact ⟨ks + k0, c0 + cs, checked, by omega, by omega, before, by simpa only [scan, hsf] using scanDone, beforeHt⟩
  | some p =>
    rcases p with ⟨off, d⟩
    obtain ⟨_, _, accept, _, _⟩ := hscF off d hsf
    obtain ⟨chkPc, head', computed⟩ : checked.pc = 0x1c88 ∧ ChainRegs checked l treeIdx ∧
        ∀ j : Fin (htL l), checked.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l d.1 d.2 j) := by
      simpa only [scan, hsf] using scanDone
    let start := initChains.res.toState checked
    obtain ⟨init0, first, zero, initFrame⟩ := init_chains checked l treeIdx chkPc head'
    have init := (VerifyTransfer.steps_noDigits init0 (by rw [chkPc]; decide)).1
    have seqMem : HtFrame2942 l s start := beforeHt.trans (fun a h _ =>
      initFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    have digits (j : Fin (htL l)) : start.getMem (Half.addr j.val) =
        BitVec.ofNat 64 (extractDigit l d.1 d.2 j) := by
      have ad := Half.addr_toNat j.val (by have := j.isLt; have := htL_le_22 l; omega)
      have hn (a : Word) (ha : 0x23d0 ≤ a.toNat) : Half.addr j.val ≠ a := by
        intro h; rw [h] at ad; have := j.isLt; have := htL_le_22 l; omega
      rw [initFrame _ (by rw [ad]; have := j.isLt; have := htL_le_22 l; omega) (hn _ (by decide)) (hn _ (by decide))]
      exact computed j
    have wots (j : Fin (htL l)) : nodeAt start (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 (sig.wots j) :=
      (htReadNode2942 seqMem _ (by have := j.isLt; have := sigPtrValid l; omega)).trans (sigWots j)
    have tops (j : Fin (htL l)) : (start.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2 := by
      rw [seqMem _ (by fin_cases l <;> decide) (by fin_cases l <;> decide)]
      exact sigTop j
    let calls := chainCalls l d.1 d.2 (htL l)
    obtain ⟨ends, chains0, endsHead, endsFrame, endMask, endNodes⟩ :=
      chains_run answer (i + scan.calls) first d.1 d.2 sig digits wots tops zero (htL l) (Nat.le_refl _)
    have chains := (VerifyTransfer.trace_nonreject chains0 (by rw [first.pc]; decide)
      (VerifyTransfer.not_trap_of_pc (by rw [endsHead.pc]; decide) (by rw [endsHead.pc]; decide) (by rw [endsHead.pc]; decide))).1
    have afterEnds : HtFrame2942 l s ends := seqMem.trans (fun a h _ =>
      endsFrame a (by omega) (htInput_ne a h _ (by decide)) (htInput_ne a h _ (by decide)))
    let ic := i + scan.calls + calls
    let values := chainEndOn answer (i + scan.calls) l treeIdx d.1 d.2 sig
    have data (j : Fin (htL l)) : nodeAt ends (endAddr j.val) = node129To128 (values j) :=
      (endNodes j).trans (if_pos j.isLt)
    obtain ⟨kz, cz, leafState, zkb, zcb, comp0, leafHead, compMem⟩ := compress_run answer ic endsHead values data endMask
    have comp := (VerifyTransfer.trace_nonreject comp0 (by rw [endsHead.pc]; decide)
      (VerifyTransfer.not_trap_of_pc (by rw [leafHead.pc]; decide) (by rw [leafHead.pc]; decide) (by rw [leafHead.pc]; decide))).1
    let root := loNode (answer ic (reqWotsCompress (htL l) (htL_le_22 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) values))
    have aux : HtFrame2942 l s leafState := afterEnds.trans (fun a h _ => compMem a (by omega))
    obtain ⟨kx, cx, rootState, kxb, cxb, pathX, xmssHead, xmssMem⟩ :=
      xmss_steps_2942 answer (ic + 1) l (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l)
        root leafState leafHead (leafIndex_lt _ _) (authArea l).1 (authArea l).2 (htH l) (Nat.le_refl _)
    let climber := xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) (authOn l sig) root (htH l)
    have authAgree (j : Nat) (hj : j < htH l) :
        nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j)) = authOn l sig j := by
      rw [authOn, dif_pos hj]
      exact (htReadNode2942 aux _ (by have := (authArea l).2; omega)).trans (sigAuth ⟨j, hj⟩)
    have climbEq : xmssOn answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
        (fun j => nodeAt leafState (BitVec.ofNat 64 (authBase l + 16 * j))) root (htH l) = climber :=
      xmssOn_congr answer (ic + 1) l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) _ _ _ _ authAgree
    rw [climbEq] at pathX xmssHead
    have result : out = ⟨climber.node.map (fun r => (off, r)), scan.calls + calls + 1 + climber.calls,
        scan.calls + calls + 6 + climber.calls⟩ := by
      unfold out layerOn2942
      dsimp only
      rw [show wotsScanOn answer i l treeIdx sig.ctr.toNat cur (wotsMaxOff l) 0 = scan from rfl, hsf]; rfl
    have stepsMax : calls ≤ 554 := (chainCalls_full _ _ _ accept).trans_le (chainMax l)
    have hc := htH_small l
    have cL := htL_le_22 l
    have path := before.trans (Trace.ordinary init (chains.trans (comp.trans pathX)))
    have mem : HtFrame2942 l s rootState := aux.trans (fun a ha _ => xmssMem a (by omega))
    rw [result]
    cases eq : climber.node with
    | none =>
      refine ⟨_, _, rootState, by omega, by omega,
        path.costs rfl rfl (by dsimp only; omega) (by dsimp only; omega),
        by simpa only [eq, Option.map_none] using xmssHead, mem⟩
    | some nd =>
      rw [eq] at xmssHead
      obtain ⟨finish0, fpc, src, dst, layerReg, treeReg, nd', same⟩ := xmss_finish xmssHead
      have finish := (VerifyTransfer.steps_noDigits finish0 (by rw [xmssHead.pc]; decide)).1
      let m := xmssExit.res.toState (xmssBranch.res.toState rootState)
      let t := commitLayer.res.toState m
      have save0 : Steps Images.verifyImage m 6 6 t := path_steps commitLayer trivial (init_entry m fpc)
      have save := (VerifyTransfer.steps_noDigits save0 (by rw [fpc]; decide)).1
      have doneFrame : HtFrame2942 l s t := mem.trans (fun a ha _ =>
        (result_frame_outside_constants commitLayer.res m 0x2240 0x2250 a (by omega) (by decide)).trans (same a))
      refine ⟨_, _, t, by omega, by omega,
        (path.trans (.ofSteps (finish.trans save))).costs rfl rfl (by dsimp only; omega) (by dsimp only; omega),
        ⟨rfl, src, dst, by change m.getReg .x8 + BitVec.ofNat 64 1 = _; rw [layerReg, ofNat64_add], treeReg, nd'⟩,
        doneFrame⟩

end ShrincsGolfCandidate.V3.Compact2942.VerifyHt2942
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyHt2942.layer_run_2942
