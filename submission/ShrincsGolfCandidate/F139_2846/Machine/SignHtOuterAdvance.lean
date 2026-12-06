import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterCalls

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits Simplex Spec
open Rv Base Images AutoLayout SignGlue CommonSub
open SignStart (stack)
open KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

shrincs_block routeBlock := symRun {} sign_block_14bc 0x14bc#64 3
shrincs_block topBlock := symRun {} sign_block_14c4 0x14c4#64 12
shrincs_block lowerBlock := symRun {} sign_block_14f4 0x14f4#64 10
shrincs_block skipBlock := symRun {} sign_block_14f0 0x14f0#64 2

private def childInit : SymState := { SymState.init with regs := RegFile.init.set .x8 (.c 0x1180#64) }
shrincs_block childBlock := symRunAux {} sign_block_1518 0x1518#64 5 childInit

abbrev routeClobbers : List Reg := [.x24]
abbrev routeCallClobbers : List Reg := [.x1, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem route (s : MachineState) (l : Fin 4) (hp : s.pc = 0x14bc#64)
    (hl : s.getReg .x23 = word l.val) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if l = 3 then 0x14c4#64 else 0x14f4#64) ∧
      t.getReg .x24 = 3#64 ∧ RegsPreserved routeClobbers s t ∧ t.mem = s.mem := by
  let t := routeBlock.res.toState s
  refine ⟨t, symRun_sound routeBlock codeAt_sign_block_14bc s hp
    (by simp [Result.obligs, routeBlock.res, Oblig.all]), ?_, rfl,
    SymState.regsPreserved (st := routeBlock.res.st) rfl s _, rfl⟩
  change (if CmpOp.eval .ne (s.getReg .x23) 3#64 then _ else _) = _
  rw [hl]
  simp only [E.eval]
  fin_cases l <;> decide

theorem top_call (s : MachineState) (pos : Nat) (hp : s.pc = 0x14c4#64)
    (hsp : s.getReg .x2 = stack) (h22 : s.getReg .x22 = 0x3000#64)
    (hl : s.getReg .x23 = 3#64) (hf : s.getReg .x9 = leafWord pos 3)
    (hT : s.getReg .x19 = treeWord pos 3)
    (hn : s.getMem lengthSlot = word (htL 3)) (hw : s.getMem lastSlot = word (htW 3 - 1)) :
    ∃ t, Steps signImage s 11 11 t ∧ t.getReg .x1 = 0x14f0#64 ∧
      LeafArgs t 3 (htLeafIdx pos 3) (treeWord pos 3) digitsSlot (chainSlot 3 0) 1#64 ∧
      t.getReg .x9 = 3#64 ∧ RegsPreserved routeCallClobbers s t ∧ t.mem = s.mem := by
  let t := topBlock.res.toState s
  have ho : topBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, topBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hsp]
  have hSig : t.getReg .x16 = chainSlot 3 0 := by
    change s.getReg .x22 + 0xfffffffffffffae0#64 = _
    rw [h22]
    rfl
  have hDigit : t.getReg .x15 = digitsSlot := by
    change s.getReg .x2 + 85#64 = _
    rw [hsp]
    rfl
  have hLen : t.getReg .x13 = word (htL 3) := by
    change s.getMem (s.getReg .x2 + 56#64) = _
    rw [hsp]
    exact hn
  have hLast : t.getReg .x14 = word (htW 3 - 1) := by
    change s.getMem (s.getReg .x2 + 48#64) = _
    rw [hsp]
    exact hw
  exact ⟨t, symRun_sound topBlock codeAt_sign_block_14c4 s hp ho, rfl,
    ⟨rfl, hsp, rfl, hf, hT, hLen, hLast, hDigit, hSig, rfl⟩, hl,
    SymState.regsPreserved (st := topBlock.res.st) rfl s _, rfl⟩

theorem lower_call (s : MachineState) (l : Fin 4) (pos : Nat) (node : NodeM)
    (hp : s.pc = 0x14f4#64) (hsp : s.getReg .x2 = stack)
    (hl : s.getReg .x23 = word l.val) (hf : s.getReg .x9 = leafWord pos l)
    (ht : s.getReg .x19 = treeWord pos l)
    (hlo : s.getMem 0xfff608#64 = (packNodeM node).1)
    (hhi : s.getMem 0xfff600#64 = (packNodeM node).2) :
    ∃ t, Steps signImage s 9 9 t ∧ t.getReg .x1 = 0x1518#64 ∧ TreeArgs t pos l node ∧
      t.getReg .x9 = word l.val ∧ RegsPreserved routeCallClobbers s t ∧ t.mem = s.mem := by
  let t := lowerBlock.res.toState s
  have ho : lowerBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, lowerBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hsp]
  have hd : t.getReg .x13 = digitsSlot := by
    change s.getReg .x2 + 85#64 = _
    rw [hsp]
    rfl
  have ha₀ : t.getReg .x14 = (packNodeM node).1 := by
    change s.getMem (s.getReg .x2 + 40#64) = _
    rw [hsp]
    exact hlo
  have ha₁ : t.getReg .x15 = (packNodeM node).2 := by
    change s.getMem (s.getReg .x2 + 32#64) = _
    rw [hsp]
    exact hhi
  exact ⟨t, symRun_sound lowerBlock codeAt_sign_block_14f4 s hp ho, rfl,
    ⟨rfl, hsp, hl, hf, ht, hd, ha₀, ha₁⟩, hl,
    SymState.regsPreserved (st := lowerBlock.res.st) rfl s _, rfl⟩

theorem skip_root (s : MachineState) (hp : s.pc = 0x14f0#64) :
    Steps signImage s 1 1 (s.setPC 0x1528#64) := by
  have he : skipBlock.res.toState s = s.setPC 0x1528#64 := by
    apply MachineState.ext' <;> try rfl
    funext a
    cases a <;> rfl
  rw [← he]
  exact symRun_sound skipBlock codeAt_sign_block_14f0 s hp (by simp [Result.obligs, skipBlock.res, Oblig.all])

theorem load_root (s : MachineState) (root : BitVec 256) (hp : s.pc = 0x1518#64)
    (h8 : s.getReg .x8 = 0x1180#64) (h : AnswerAt s root) :
    let t := childBlock.res.toState s
    Steps signImage s 4 4 t ∧ t.pc = 0x1528#64 ∧ ChildAt t root ∧ t.mem = s.mem ∧
      RegsPreserved [.x8, .x18, .x25, .x26, .x27] s t := by
  have he : childInit.toState s 0x1518#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact h8.symm
  have hs := (symRunAux_sound {} signImage s sign_block_1518 0x1518#64 5 childInit
    _ childBlock codeAt_sign_block_1518 (by simp [childBlock.res])).1
  rw [he] at hs
  exact ⟨hs, rfl, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, rfl,
    SymState.regsPreserved (st := childBlock.res.st) rfl s _⟩

def nextLayer (l : Fin 4) : Fin 4 := ⟨(l.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
abbrev nextPc (l : Fin 4) : Word := if l = 3 then 0x1554#64 else 0x12c0#64

private def nextInit (l : Fin 4) : SymState := { SymState.init with regs :=
  { RegFile.init with
    r2 := .c stack
    r9 := .c (word l.val) } }

shrincs_block next0 := pathRun {} signImage (nextPc 0) 24 0x1528#64 (nextInit 0)
shrincs_block next1 := pathRun {} signImage (nextPc 1) 24 0x1528#64 (nextInit 1)
shrincs_block next2 := pathRun {} signImage (nextPc 2) 24 0x1528#64 (nextInit 2)
shrincs_block next3 := pathRun {} signImage (nextPc 3) 24 0x1528#64 (nextInit 3)

private def nextResult (l : Fin 4) : Result := ![next0.res, next1.res, next2.res, next3.res] l
private theorem next_cert (l : Fin 4) :
    pathRun {} signImage (nextPc l) 24 0x1528#64 (nextInit l) = some (nextResult l) := by
  fin_cases l
  · exact next0
  · exact next1
  · exact next2
  · exact next3

abbrev advanceClobbers := [Reg.x2, .x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x21, .x23]

theorem advance (s : MachineState) (l : Fin 4) (used j : Nat)
    (hp : s.pc = 0x1528#64) (hsp : s.getReg .x2 = stack)
    (hl : s.getReg .x9 = word l.val) (hctr : s.getReg .x21 = word j)
    (hs : s.getMem stepSlot = word (step l)) (hu : s.getMem usedAddr = word used) (hj : j < 2 ^ 64)
    (h20 : s.getReg .x20 = 0x1000#64) (h24 : s.getReg .x24 = 3#64)
    (hQ : s.getMem 0xfff620#64 = 0x2f20#64) :
    ∃ t, Steps signImage s 22 25 t ∧ t.pc = nextPc l ∧
      (l ≠ 3 → Head t (nextLayer l)) ∧ t.getReg .x2 = stack ∧
      t.getMem usedAddr = word (used + j / step l) ∧
      t.getReg .x21 = s.getMem savedAuthLow ∧ t.getReg .x23 = s.getMem savedAuthHigh ∧
      RegsPreserved advanceClobbers s t ∧ MemEqOutside [(0xfff628, 0xfff630)] s t := by
  let r := nextResult l
  let t := r.toState s
  have he : (nextInit l).toState s 0x1528#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact hsp.symm | exact hl.symm
  have hrun := (pathRun_sound {} signImage (nextPc l) s 24 0x1528#64 (nextInit l) r
    (next_cert l) (by fin_cases l <;> simp [r, nextResult, next0.res, next1.res, next2.res, next3.res])).1
  rw [he] at hrun
  have hc : r.steps = 22 ∧ r.cycles = 25 := by fin_cases l <;> decide
  rw [hc.1, hc.2] at hrun
  have hm := fixedStores s 0xfff628 0xfff630 (r := r) (by fin_cases l <;> decide)
  have hused : t.getMem usedAddr = word (used + j / step l) := by
    have hh : t.getMem usedAddr = s.getMem usedAddr + rv64_divu (s.getReg .x21) (s.getMem stepSlot) := by
      fin_cases l <;> rfl
    rw [hh, hu, hctr, hs, rv64_divu_ofNat _ _ hj (step_pos l) (by fin_cases l <;> decide), bv_ofNat_add]
  refine ⟨t, hrun, ?_, ?_, ?_, hused, ?_, ?_, SymState.regsPreserved (st := r.st)
    (by fin_cases l <;> decide) s _, hm⟩
  · fin_cases l <;> rfl
  · intro hn
    have hTop : t.getReg .x24 = 3#64 := (show t.getReg .x24 = s.getReg .x24 by fin_cases l <;> rfl).trans h24
    have hQuery : t.getReg .x20 = 0x1000#64 := (show t.getReg .x20 = s.getReg .x20 by fin_cases l <;> rfl).trans h20
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hm _ (by decide)).trans hQ⟩
    all_goals first | exact hQuery | exact hTop | (fin_cases l <;> first | contradiction | rfl)
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
