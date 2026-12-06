import ShrincsGolfCandidate.F139_2846.Machine.SignDivideRun
import ShrincsGolfCandidate.F139_2846.Machine.SignMessageLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTargets

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignMessageCompare (targetAddr Targets)
open ShrincsGolfCandidate.F139_2846.Machine.SignStart (stack Inputs)
open OracleComp

set_option maxRecDepth 8000

/-- The up-front XMSS routine stores each packed node at its heap index. -/
def NodeAt (s : MachineState) (idx : Nat) (node : NodeM) : Prop :=
  s.getMem (BitVec.ofNat 64 (0x4000 + 16 * idx)) = (packNodeM node).1 ∧
  s.getMem (BitVec.ofNat 64 (0x4008 + 16 * idx)) = (packNodeM node).2

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block rightTarget := symRunAux {} sign_block_1104 0x1104#64 11 init
shrincs_block leftTarget := symRunAux {} sign_block_112c 0x112c#64 7 init
shrincs_block initSearch := symRun {} sign_block_1144 0x1144#64 4

private theorem init_eq (s : MachineState) (pc : Word) (hp : s.pc = pc)
    (hs : s.getReg .x2 = stack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hs.symm

private theorem callRight (s : MachineState) (right : NodeM) (hp : s.pc = 0x1104#64)
    (hs : s.getReg .x2 = stack) (hn : NodeAt s 3 right) :
    ∃ t, Steps signImage s 10 rightTarget.res.cycles t ∧ t.pc = sign_pc_divide_node ∧
      t.getReg .x1 = 0x112c#64 ∧ t.getReg .x10 = (packNodeM right).1 ∧
      t.getReg .x11 = (packNodeM right).2 ∧ t.getReg .x12 = BitVec.ofNat 64 BGS_T_MSG ∧
      t.getReg .x13 = targetAddr ∧ t.getReg .x18 = BitVec.ofNat 64 BGS_T_MSG ∧
      t.getReg .x22 = targetAddr ∧ t.getReg .x23 = 0x4000#64 ∧ t.getReg .x2 = stack ∧
      RegsPreserved [.x1, .x2, .x10, .x11, .x12, .x13, .x18, .x22, .x23] s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ rightTarget.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [rightTarget.res, Oblig.holds, Addr.eval]
  have h := (symRunAux_sound {} signImage s sign_block_1104 0x1104#64 11 init _
    rightTarget codeAt_sign_block_1104 ho).1
  rw [init_eq s _ hp hs] at h
  refine ⟨_, h, rfl, rfl, hn.1, hn.2, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact SymState.regsPreserved (st := rightTarget.res.st) rfl s _

private theorem callLeft (s : MachineState) (left : NodeM) (hp : s.pc = 0x112c#64)
    (hs : s.getReg .x2 = stack) (hTree : s.getReg .x23 = 0x4000#64)
    (hr : s.getReg .x18 = BitVec.ofNat 64 BGS_T_MSG) (hn : NodeAt s 2 left) :
    ∃ t, Steps signImage s 6 leftTarget.res.cycles t ∧ t.pc = sign_pc_divide_node ∧
      t.getReg .x1 = 0x1144#64 ∧ t.getReg .x10 = (packNodeM left).1 ∧
      t.getReg .x11 = (packNodeM left).2 ∧ t.getReg .x12 = BitVec.ofNat 64 BGS_T_MSG ∧
      t.getReg .x13 = targetAddr + 4#64 ∧ t.getReg .x2 = stack ∧
      RegsPreserved [.x1, .x2, .x10, .x11, .x12, .x13] s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ leftTarget.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [leftTarget.res, Oblig.holds, E.eval, Addr.eval, hTree]
  have h := (symRunAux_sound {} signImage s sign_block_112c 0x112c#64 7 init _
    leftTarget codeAt_sign_block_112c ho).1
  rw [init_eq s _ hp hs] at h
  refine ⟨_, h, rfl, rfl, ?_, ?_, hr, rfl, rfl, ?_, rfl⟩
  · change s.getMem (s.getReg .x23 + 32#64) = _
    rw [hTree]
    exact hn.1
  · change s.getMem (s.getReg .x23 + 40#64) = _
    rw [hTree]
    exact hn.2
  · exact SymState.regsPreserved (st := leftTarget.res.st) rfl s _

abbrev writes : List (Nat × Nat) := [(0xfff6b0, 0xfff6b8)]

private theorem storeFrame {s t : MachineState} {p : Word} {w : BitVec 32}
    (hm : t.mem = (s.setWord32 p w).mem) (hp : alignToDword p = targetAddr) :
    MemEqOutside writes s t := by
  intro a ha
  have hn : a ≠ targetAddr := by
    intro he
    subst a
    exact (by decide : ¬(targetAddr.toNat < 0xfff6b0 ∨ 0xfff6b8 ≤ targetAddr.toNat))
      (ha (0xfff6b0, 0xfff6b8) (by simp))
  simp only [MachineState.getMem, hm, MachineState.setWord32, MachineState.setMem, hp, hn, beq_iff_eq,
    if_false]

private theorem leftFromFrame {s t : MachineState} {left : NodeM}
    (hm : MemEqOutside writes s t) (hn : NodeAt s 2 left) : NodeAt t 2 left :=
  ⟨(hm _ (by decide)).trans hn.1, (hm _ (by decide)).trans hn.2⟩

open private word32_frame from ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory in
private theorem targetWords (s t u : MachineState) (x y : BitVec 32)
    (ht : t.mem = (s.setWord32 targetAddr x).mem)
    (hu : u.mem = (t.setWord32 (targetAddr + 4#64) y).mem) :
    u.getWord32 targetAddr = x ∧ u.getWord32 (targetAddr + 4#64) = y := by
  rw [word32_frame t u _ _ hu targetAddr,
    word32_frame t u _ _ hu (targetAddr + 4#64), if_neg (by decide), if_pos (by decide),
    word32_frame s t _ _ ht targetAddr, if_pos (by decide)]
  exact ⟨rfl, rfl⟩

/-- Use the two cached halves in the order selected by the folded-message
    predicate and initialize the counter loop. -/
theorem prepare (s : MachineState) (sk : SecretKey) (msg : Message) (salt : Salt)
    (left right : NodeM) (hp : s.pc = 0x1104#64) (hs : s.getReg .x2 = stack)
    (hl : NodeAt s 2 left) (hr : NodeAt s 3 right) (hin : Inputs s sk msg)
    (hlo : s.getReg .x19 = saltLo salt) (hhi : s.getReg .x20 = saltHi salt)
    (hbit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 salt)) (ha : s.getReg .x8 = 0x1180#64)
    (hf : s.getReg .x9 = 1#64) (hret : s.getMem 0xfff718#64 = 0x1008#64) :
    ∃ t, Steps signImage s 85 133 t ∧ t.pc = 0x1150#64 ∧
      SignMessageLoop.LoopState t sk msg salt (topTarget right) (topTarget left) 0 ∧
      t.getReg .x9 = 1#64 ∧ t.getMem 0xfff718#64 = 0x1008#64 ∧
      MemEqOutside writes s t := by
  obtain ⟨a, hsa, haPc, haRa, haLo, haHi, haD, haP, haR, haT, haTree, haSp, haReg, haMem⟩ :=
    callRight s right hp hs hr
  obtain ⟨b, hab, hbPc, _, hbMem, hbReg⟩ :=
    SignDivideRun.divide a (packNodeM right).1 (packNodeM right).2 targetAddr BGS_T_MSG
      (by decide) (by decide) haPc haLo haHi haP haD (by decide)
  rw [haRa] at hbPc
  have hbW : b.mem = (a.setWord32 targetAddr (BitVec.ofNat 32 (topTarget right).val)).mem := by
    rw [if_neg (by decide)] at hbMem
    simpa only [topTarget, SignDivideMath.packedNode_value] using hbMem
  have hbs : b.mem = (s.setWord32 targetAddr (BitVec.ofNat 32 (topTarget right).val)).mem := by
    rw [hbW]
    simp only [MachineState.setWord32, MachineState.setMem, MachineState.getMem, haMem]
  have hbm : MemEqOutside writes s b := storeFrame hbs rfl
  obtain ⟨c, hbc, hcPc, hcRa, hcLo, hcHi, hcD, hcP, hcSp, hcReg, hcMem⟩ :=
    callLeft b left hbPc ((hbReg _ (by decide)).trans haSp) ((hbReg _ (by decide)).trans haTree)
      ((hbReg _ (by decide)).trans haR) (leftFromFrame hbm hl)
  obtain ⟨d, hcd, hdPc, _, hdMem, hdReg⟩ :=
    SignDivideRun.divide c (packNodeM left).1 (packNodeM left).2 (targetAddr + 4#64) BGS_T_MSG
      (by decide) (by decide) hcPc hcLo hcHi hcP hcD (by decide)
  rw [hcRa] at hdPc
  have hdW : d.mem = (b.setWord32 (targetAddr + 4#64) (BitVec.ofNat 32 (topTarget left).val)).mem := by
    rw [if_neg (by decide)] at hdMem
    have hh : d.mem = (c.setWord32 (targetAddr + 4#64) (BitVec.ofNat 32 (topTarget left).val)).mem := by
      simpa only [topTarget, SignDivideMath.packedNode_value] using hdMem
    rw [hh]
    simp only [MachineState.setWord32, MachineState.setMem, MachineState.getMem, hcMem]
  have hdm : MemEqOutside writes s d := by
    intro w hw
    exact (storeFrame hdW rfl w hw).trans (hbm w hw)
  obtain ⟨hdLow, hdHigh⟩ := targetWords s b d _ _ hbs hdW
  let t := initSearch.res.toState d
  have hob : initSearch.res.obligs d := by simp [Result.obligs, initSearch.res, Oblig.all]
  have hdt := symRun_sound initSearch codeAt_sign_block_1144 d hdPc hob
  have htMem : t.mem = d.mem := rfl
  have htm : MemEqOutside writes s t := by
    intro w hw
    simpa only [MachineState.getMem, htMem] using hdm w hw
  have keep (r : Reg)
      (h₁ : r ∉ [.x1, .x2, .x10, .x11, .x12, .x13, .x18, .x22, .x23])
      (h₂ : r ∉ SignDivideRun.clobbers)
      (h₃ : r ∉ [.x1, .x2, .x10, .x11, .x12, .x13])
      (h₄ : r ∉ [.x23, .x24]) : t.getReg r = s.getReg r := by
    have htr : RegsPreserved [.x23, .x24] d t :=
      SymState.regsPreserved (st := initSearch.res.st) rfl d _
    rw [htr r h₄, hdReg r h₂, hcReg r h₃, hbReg r h₂, haReg r h₁]
  have hSp : t.getReg .x2 = stack := by
    change d.getReg .x2 = _
    rw [hdReg _ (by decide)]
    exact hcSp
  have ht₂₂ : t.getReg .x22 = targetAddr := by
    change d.getReg .x22 = _
    rw [hdReg _ (by decide), hcReg _ (by decide), hbReg _ (by decide), haT]
  have ht₁₈ : t.getReg .x18 = BitVec.ofNat 64 BGS_T_MSG := by
    change d.getReg .x18 = _
    rw [hdReg _ (by decide), hcReg _ (by decide), hbReg _ (by decide), haR]
  refine ⟨t, (hsa.trans (hab.trans (hbc.trans (hcd.trans hdt)))).of_eq (by decide) (by decide),
    rfl, ⟨⟨hSp, (keep .x19 (by decide) (by decide) (by decide) (by decide)).trans hlo,
      (keep .x20 (by decide) (by decide) (by decide) (by decide)).trans hhi,
      (keep .x21 (by decide) (by decide) (by decide) (by decide)).trans hbit, rfl,
      hin.of_frame htm (by decide) (by decide) (by decide)⟩,
      ⟨ht₂₂, ht₁₈, ?_, ?_⟩, (keep .x8 (by decide) (by decide) (by decide) (by decide)).trans ha, rfl⟩,
    (keep .x9 (by decide) (by decide) (by decide) (by decide)).trans hf, (htm _ (by decide)).trans hret,
    htm⟩
  · simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hdLow
  · simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hdHigh

/-- The transition from the cached top tree through the entire folded
    search preserves the inputs and the main function's saved return. -/
theorem search (s : MachineState) (sk : SecretKey) (msg : Message) (salt : Salt)
    (left right : NodeM) (hp : s.pc = 0x1104#64) (hs : s.getReg .x2 = stack)
    (hl : NodeAt s 2 left) (hr : NodeAt s 3 right) (hin : Inputs s sk msg)
    (hlo : s.getReg .x19 = saltLo salt) (hhi : s.getReg .x20 = saltHi salt)
    (hbit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 salt)) (ha : s.getReg .x8 = 0x1180#64)
    (hf : s.getReg .x9 = 1#64) (hret : s.getMem 0xfff718#64 = 0x1008#64) :
    SimRun signImage s
      (WotsSignIdeal.search salt msg (topTarget right) (topTarget left) SignMessageLoop.limit 0)
      (85 + (61 * SignMessageLoop.limit + 16))
      (fun t r c => c.cycles ≤ 133 + (193 * SignMessageLoop.limit + 16) ∧
        c.blocks = Spec.searchCalls SignMessageLoop.limit (r.map (·.1)) ∧ c.calls = c.blocks ∧
        Inputs t sk msg ∧ t.getMem 0xfff718#64 = 0x1008#64 ∧
        MemEqOutside (writes ++ SignMessageTrial.ranges) s t ∧
        (match r with
        | none => t.pc = 0x1008#64 ∧ t.getReg .x10 = 1#64
        | some (i, a) => i < SignMessageLoop.limit ∧ t.pc = 0x11a4#64 ∧
          KeygenMerkleAnswer.AnswerAt t a ∧ t.getReg .x25 = saltLo (foldSalt salt i) ∧
          t.getReg .x2 = stack ∧ t.getReg .x20 = saltHi salt ∧
          t.getReg .x21 = BitVec.ofNat 64 (saltTop1 salt))) := by
  obtain ⟨u, hsu, huPc, huState, huFail, huRet, huMem⟩ :=
    prepare s sk msg salt left right hp hs hl hr hin hlo hhi hbit ha hf hret
  refine (SimRun.steps_then hsu
    (SignMessageLoop.search_from_zero sk msg salt _ _ u huPc huState huFail huRet)).conseq le_rfl ?_
  rintro t r c ⟨d, ⟨hc, hb, hCalls, htMem, ht⟩, _, rfl⟩ _
  have hm := huMem.append htMem
  refine ⟨Nat.add_le_add_left hc _, ?_, ?_, hin.of_frame hm (by decide) (by decide) (by decide),
    (hm _ (by decide)).trans hret, hm, ?_⟩
  · simpa only [ExecCost.add, Nat.zero_add] using hb
  · simpa only [ExecCost.add, Nat.zero_add] using hCalls
  · cases r with
    | none => exact ht
    | some res =>
      obtain ⟨i, a⟩ := res
      obtain ⟨hi, htPc, htAns, htSalt, htReg⟩ := ht
      exact ⟨hi, htPc, htAns, htSalt, (htReg _ (by decide)).trans huState.trial.sp,
        (htReg _ (by decide)).trans huState.trial.saltHigh,
        (htReg _ (by decide)).trans huState.trial.saltBit⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignTargets
