import ShrincsGolfCandidate.V3.Compact2942.VerifyImage
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev parent := Images.verifyImage

def goodPC (p : Word) : Prop := p ≠ 0x1000
def safePC (p : Word) : Prop := p ≠ 0x1000 ∧ p ≠ 0x1c20 ∧ p ≠ 0x1c24 ∧ p ≠ 0x1c84
def noDigits (p : Word) : Prop := p ≠ 0x1000 ∧ ¬ (0x1c18 ≤ p.toNat ∧ p.toNat ≤ 0x1c84)
def trapState (s : MachineState) : Prop :=
  s.pc = 0x1f60 ∨ (s.pc = 0x1f64 ∧ s.getReg .x5 = 1) ∨ (s.pc = 0x1f68 ∧ s.getReg .x5 = 1)

private instance (p : Word) : Decidable (goodPC p) := inferInstanceAs (Decidable (p ≠ _))
private instance (p : Word) : Decidable (noDigits p) := inferInstanceAs (Decidable (_ ∧ _))

private theorem keepWordPatched (w : BitVec 32) (i : Nat)
    (h0 : 0 < i) (h1 : i ≠ 776) (h2 : i ≠ 777) (h3 : i ≠ 801)
    (h : Images.verifyCode[i]? = some w) :
    VerifyImage.code[i]? = some w := by
  cases i with
  | zero => omega
  | succ j =>
    have htail : Images.verifyCode.tail[j]? = some w := by
      cases hc : Images.verifyCode with
      | nil => simp [hc] at h
      | cons hd tl => simpa [hc] using h
    have hlen : j < Images.verifyCode.tail.length := (List.getElem?_eq_some_iff.mp htail).choose
    have hplen : j < VerifyImage.patchedVerifyTail.length := by
      simpa [VerifyImage.patchedVerifyTail] using hlen
    have hp : VerifyImage.patchedVerifyTail[j]? = some w := by
      unfold VerifyImage.patchedVerifyTail
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
      exact htail
    change (VerifyImage.patchedVerifyTail ++ VerifyImage.suffix ++ VerifyImage.wotsRetry)[j]? = some w
    rw [List.getElem?_append_left (by simp [hplen]; omega), List.getElem?_append_left hplen]
    exact hp

theorem fetch_safe {s : MachineState} {ins : Instruction} (hp : safePC s.pc)
    (hf : fetch parent s = some ins) : fetch VerifyImage.image s = some ins := by
  unfold fetch at hf ⊢
  split at hf
  · rename_i aligned
    rw [if_pos aligned]
    split at hf
    · rename_i w found
      have hpc : s.pc.toNat = 4096 + 4 * ((s.pc.toNat - 4096) / 4) := by omega
      have h0 : 0 < (s.pc.toNat - 4096) / 4 := by
        have ne : s.pc.toNat ≠ 4096 := fun eq => hp.1 (BitVec.eq_of_toNat_eq eq)
        omega
      have h1 : (s.pc.toNat - 4096) / 4 ≠ 776 := by
        intro eq; exact hp.2.1 (BitVec.eq_of_toNat_eq (by rw [hpc, eq]; decide))
      have h2 : (s.pc.toNat - 4096) / 4 ≠ 777 := by
        intro eq; exact hp.2.2.1 (BitVec.eq_of_toNat_eq (by rw [hpc, eq]; decide))
      have h3 : (s.pc.toNat - 4096) / 4 ≠ 801 := by
        intro eq; exact hp.2.2.2 (BitVec.eq_of_toNat_eq (by rw [hpc, eq]; decide))
      have same : VerifyImage.image.code[(s.pc.toNat - 4096) / 4]? = some w :=
        keepWordPatched w _ h0 h1 h2 h3 found
      rw [same]
      exact hf
    · contradiction
  · contradiction

theorem noDigits_safe {p : Word} (h : noDigits p) : safePC p := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro eq; apply h.2; rw [eq]; decide
  · intro eq; apply h.2; rw [eq]; decide
  · intro eq; apply h.2; rw [eq]; decide

theorem fetch_noDigits {s : MachineState} {ins : Instruction} (hp : noDigits s.pc)
    (hf : fetch parent s = some ins) : fetch VerifyImage.image s = some ins :=
  fetch_safe (noDigits_safe hp) hf

private def checkMicroGood (pc : Word) : Micro → Bool
  | .jalr .. => false
  | .jal _ off => decide (goodPC (pc + off))
  | .branch _ _ _ off => decide (goodPC (pc + off) ∧ goodPC (pc + 4))
  | _ => decide (goodPC (pc + 4))

private def instructionCheckGood (pc : Word) (inst : Instruction) : Bool :=
  if isEcall inst then decide (goodPC (pc + 4))
  else (classify inst).elim false (checkMicroGood pc)

private def checkCodeGood (pc : Word) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => (decodeInstruction w).elim false (instructionCheckGood pc) &&
    checkCodeGood (pc + 4) ws

private def checkMicroNoDig (pc : Word) : Micro → Bool
  | .jalr .. => false
  | .jal _ off => decide (noDigits (pc + off))
  | .branch _ _ _ off => decide (noDigits (pc + off) ∧ noDigits (pc + 4))
  | _ => decide (noDigits (pc + 4))

private def instructionCheckNoDig (pc : Word) (inst : Instruction) : Bool :=
  if isEcall inst then true
  else (classify inst).elim false (checkMicroNoDig pc)

private def checkCodeNoDig (pc : Word) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws =>
    (if noDigits pc then (decodeInstruction w).elim false (instructionCheckNoDig pc) else true) &&
    checkCodeNoDig (pc + 4) ws

set_option maxHeartbeats 0 in
private theorem verifyCertGood : checkCodeGood 0x1000 Images.verifyCode = true := by decide

set_option maxHeartbeats 0 in
private theorem verifyCertNoDig : checkCodeNoDig 0x1000 Images.verifyCode = true := by decide

private theorem checkCodeGood_at {code : List (BitVec 32)} {pc : Word} {i : Nat} {w : BitVec 32}
    {inst : Instruction} (table : checkCodeGood pc code = true) (atIndex : code[i]? = some w)
    (decoded : decodeInstruction w = some inst) :
    instructionCheckGood (pc + BitVec.ofNat 64 (4 * i)) inst = true := by
  induction code generalizing pc i with
  | nil => simp at atIndex
  | cons head tail ih =>
    have hc := Bool.and_eq_true_iff.mp table
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst w; rw [decoded] at hc; simpa using hc.1
    | succ i =>
      have child := ih hc.2 (by simpa using atIndex)
      have step : (pc + 4) + BitVec.ofNat 64 (4 * i) = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [BitVec.add_assoc]
        change pc + (BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * i)) = _
        rw [ofNat64_add, Nat.mul_succ, Nat.add_comm 4]
      rwa [step] at child

private theorem checkCodeNoDig_at {code : List (BitVec 32)} {pc : Word} {i : Nat} {w : BitVec 32}
    {inst : Instruction} (table : checkCodeNoDig pc code = true) (atIndex : code[i]? = some w)
    (decoded : decodeInstruction w = some inst)
    (hnd : noDigits (pc + BitVec.ofNat 64 (4 * i))) :
    instructionCheckNoDig (pc + BitVec.ofNat 64 (4 * i)) inst = true := by
  induction code generalizing pc i with
  | nil => simp at atIndex
  | cons head tail ih =>
    have hc := Bool.and_eq_true_iff.mp table
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst w
      have hpc : noDigits pc := by simpa using hnd
      have h1 := hc.1
      rw [if_pos hpc, decoded] at h1
      simpa using h1
    | succ i =>
      have step : (pc + 4) + BitVec.ofNat 64 (4 * i) = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [BitVec.add_assoc]
        change pc + (BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * i)) = _
        rw [ofNat64_add, Nat.mul_succ, Nat.add_comm 4]
      have child := ih hc.2 (by simpa using atIndex) (step.symm ▸ hnd)
      rwa [step] at child

private theorem fetchCheckGood {s : MachineState} {inst : Instruction}
    (hf : fetch parent s = some inst) : instructionCheckGood s.pc inst = true := by
  unfold fetch at hf
  split at hf
  · rename_i h
    split at hf
    · rename_i w hw
      let i := (s.pc.toNat - 0x1000) / 4
      have pcEq : s.pc = (0x1000 : Word) + BitVec.ofNat 64 (4 * i) := by
        have hNat : s.pc.toNat = 0x1000 + 4 * i := by
          have := Nat.mod_add_div (s.pc.toNat - 0x1000) 4
          dsimp only [i]; omega
        change s.pc = BitVec.ofNat 64 0x1000 + BitVec.ofNat 64 (4 * i)
        rw [ofNat64_add, ← hNat]; simp
      rw [pcEq]
      exact checkCodeGood_at verifyCertGood hw hf
    · cases hf
  · cases hf

private theorem fetchCheckNoDig {s : MachineState} {inst : Instruction}
    (hnd : noDigits s.pc) (hf : fetch parent s = some inst) :
    instructionCheckNoDig s.pc inst = true := by
  unfold fetch at hf
  split at hf
  · rename_i h
    split at hf
    · rename_i w hw
      let i := (s.pc.toNat - 0x1000) / 4
      have pcEq : s.pc = (0x1000 : Word) + BitVec.ofNat 64 (4 * i) := by
        have hNat : s.pc.toNat = 0x1000 + 4 * i := by
          have := Nat.mod_add_div (s.pc.toNat - 0x1000) 4
          dsimp only [i]; omega
        change s.pc = BitVec.ofNat 64 0x1000 + BitVec.ofNat 64 (4 * i)
        rw [ofNat64_add, ← hNat]; simp
      rw [pcEq] at hnd ⊢
      exact checkCodeNoDig_at verifyCertNoDig hw hf hnd
    · cases hf
  · cases hf

private theorem step_good {s t : MachineState} {i : Instruction}
    (hf : fetch parent s = some i) (hs : ordinaryStep s i = some t) : goodPC t.pc := by
  have chk := fetchCheckGood hf
  unfold instructionCheckGood at chk
  split at chk
  · rename_i he; exact False.elim (ordinaryStep_ne_ecall hs (isEcall_eq he))
  · cases hm : classify i with
    | none => simp [hm] at chk
    | some m =>
      rw [hm] at chk; rw [classify_sound hm] at hs
      cases m with
      | alu => cases hs; exact of_decide_eq_true chk
      | load => simp only [Micro.exec] at hs; split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | store => simp only [Micro.exec] at hs; split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | jal => cases hs; exact of_decide_eq_true chk
      | jalr => cases chk
      | branch op a b off =>
        cases hs
        have h : goodPC (s.pc + off) ∧ goodPC (s.pc + 4) := of_decide_eq_true chk
        change goodPC (if op.eval _ _ then _ else _)
        split <;> first | exact h.1 | exact h.2

private theorem step_noDigits {s t : MachineState} {i : Instruction}
    (hnd : noDigits s.pc) (hf : fetch parent s = some i) (hs : ordinaryStep s i = some t) :
    noDigits t.pc := by
  have chk := fetchCheckNoDig hnd hf
  unfold instructionCheckNoDig at chk
  split at chk
  · rename_i he; exact False.elim (ordinaryStep_ne_ecall hs (isEcall_eq he))
  · cases hm : classify i with
    | none => simp [hm] at chk
    | some m =>
      rw [hm] at chk; rw [classify_sound hm] at hs
      cases m with
      | alu => cases hs; exact of_decide_eq_true chk
      | load => simp only [Micro.exec] at hs; split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | store => simp only [Micro.exec] at hs; split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | jal => cases hs; exact of_decide_eq_true chk
      | jalr => cases chk
      | branch op a b off =>
        cases hs
        have h : noDigits (s.pc + off) ∧ noDigits (s.pc + 4) := of_decide_eq_true chk
        change noDigits (if op.eval _ _ then _ else _)
        split <;> first | exact h.1 | exact h.2

theorem steps_noDigits {s t : MachineState} {k c : Nat} (p : Steps parent s k c t)
    (start : noDigits s.pc) : Steps VerifyImage.image s k c t ∧ noDigits t.pc := by
  induction p with
  | refl => exact ⟨.refl _, start⟩
  | step hf hs tail ih =>
    obtain ⟨tail', last⟩ := ih (step_noDigits start hf hs)
    exact ⟨.step (fetch_noDigits start hf) hs tail', last⟩

private theorem fetch_pc_eq (img : Image) (s : MachineState) (p : Word) (h : s.pc = p) :
    fetch img s = fetch img (initialMachine.setPC p) := by
  unfold fetch; rw [h]; rfl

private theorem classify_of_word {w : BitVec 32} {ins : Instruction} {m : Micro}
    (hd : decodeInstruction w = some ins)
    (hc : (decodeInstruction w).bind classify = some m) :
    classify ins = some m := by
  rw [hd] at hc; exact hc

private theorem cycles_of_word {w : BitVec 32} {ins : Instruction} {n : Nat}
    (hd : decodeInstruction w = some ins)
    (hc : (decodeInstruction w).map instructionCycles = some n) :
    instructionCycles ins = n := by
  rw [hd] at hc; exact Option.some.inj hc

private theorem not_ecall_of_word {w : BitVec 32}
    (hc : (decodeInstruction w).map isEcall = some false)
    (hf : decodeInstruction w = some (.base .ECALL)) : False := by
  rw [hf] at hc; cases hc

private theorem trap_step {s u : MachineState} {ins : Instruction}
    (ht : trapState s) (hf : fetch parent s = some ins) (hs : ordinaryStep s ins = some u) :
    trapState u := by
  rcases ht with h0 | ⟨h1, r1⟩ | ⟨h2, _⟩
  · rw [fetch_pc_eq parent s 0x1f60 h0] at hf
    change decodeInstruction 0x00100293#32 = some ins at hf
    have hc : classify ins = some (.alu .x5 .add (.reg .x0) (.imm 1#64)) :=
      classify_of_word hf rfl
    rw [classify_sound hc] at hs
    injection hs with hu; subst u
    right; left
    exact ⟨by simp [Micro.exec, MachineState.setPC, MachineState.setReg, h0],
      by simp [Micro.exec, Src.eval, BinOp.eval, MachineState.setPC, MachineState.setReg, MachineState.getReg]⟩
  · rw [fetch_pc_eq parent s 0x1f64 h1] at hf
    change decodeInstruction 0x00100513#32 = some ins at hf
    have hc : classify ins = some (.alu .x10 .add (.reg .x0) (.imm 1#64)) :=
      classify_of_word hf rfl
    rw [classify_sound hc] at hs
    injection hs with hu; subst u
    right; right
    exact ⟨by simp [Micro.exec, MachineState.setPC, MachineState.setReg, h1],
      by simpa [Micro.exec, Src.eval, BinOp.eval, MachineState.setPC, MachineState.setReg, MachineState.getReg] using r1⟩
  · rw [fetch_pc_eq parent s 0x1f68 h2] at hf
    have hdec : fetch parent (initialMachine.setPC 0x1f68) = some (.base .ECALL) := rfl
    rw [hdec] at hf
    injection hf with hi; subst ins
    exact False.elim (ordinaryStep_ne_ecall hs rfl)

private theorem trap_steps {s t : MachineState} {k c : Nat}
    (p : Steps parent s k c t) (ht : trapState s) : trapState t := by
  induction p with
  | refl => exact ht
  | step hf hs _ ih => exact ih (trap_step ht hf hs)

private theorem trap_trace {answer : Tape} {i s k c b q t}
    (p : Trace parent answer i s k c b q t) (ht : trapState s) : trapState t := by
  induction p with
  | empty => exact ht
  | ordinary st _ ih => exact ih (trap_steps st ht)
  | hash hf h5 _ _ _ =>
    rcases ht with h0 | ⟨h1, _⟩ | ⟨_, r2⟩
    · rw [fetch_pc_eq parent _ 0x1f60 h0] at hf
      exact False.elim (not_ecall_of_word (w := 0x00100293#32) rfl hf)
    · rw [fetch_pc_eq parent _ 0x1f64 h1] at hf
      exact False.elim (not_ecall_of_word (w := 0x00100513#32) rfl hf)
    · rw [r2] at h5; cases h5

private theorem branch_not_taken {s u : MachineState} {op : CmpOp} {a b : Reg}
    {offOld offNew : Word} {insOld insNew : Instruction}
    (hco : classify insOld = some (.branch op a b offOld))
    (hcn : classify insNew = some (.branch op a b offNew))
    (hcy : instructionCycles insNew = instructionCycles insOld)
    (htrap : s.pc + offOld = 0x1f60)
    (hnt : ¬ trapState u)
    (hs : ordinaryStep s insOld = some u) :
    ordinaryStep s insNew = some u ∧ instructionCycles insNew = instructionCycles insOld := by
  rw [classify_sound hco] at hs
  rw [classify_sound hcn]
  simp only [Micro.exec] at hs ⊢
  injection hs with hu
  by_cases hcond : op.eval (s.getReg a) (s.getReg b) = true
  · rw [if_pos hcond] at hu
    exfalso; apply hnt; left
    rw [← hu]; simp [MachineState.setPC, htrap]
  · rw [if_neg hcond] at hu ⊢
    exact ⟨congrArg some hu, hcy⟩

private theorem patched_branch_step {s u : MachineState} {ins : Instruction}
    {pc : Word} {wOld wNew : BitVec 32} {op : CmpOp} {a b : Reg} {offOld offNew : Word}
    (hpc : s.pc = pc)
    (hfOld : fetch parent (initialMachine.setPC pc) = decodeInstruction wOld)
    (hfNew : fetch VerifyImage.image (initialMachine.setPC pc) = decodeInstruction wNew)
    (hco : (decodeInstruction wOld).bind classify = some (.branch op a b offOld))
    (hcn : (decodeInstruction wNew).bind classify = some (.branch op a b offNew))
    (hcyo : (decodeInstruction wOld).map instructionCycles = some 1)
    (hcyn : (decodeInstruction wNew).map instructionCycles = some 1)
    (htrap : pc + offOld = 0x1f60)
    (hnt : ¬ trapState u)
    (hf : fetch parent s = some ins) (hs : ordinaryStep s ins = some u) :
    ∃ ins', fetch VerifyImage.image s = some ins' ∧ ordinaryStep s ins' = some u ∧
      instructionCycles ins' = instructionCycles ins := by
  rw [fetch_pc_eq parent s pc hpc, hfOld] at hf
  have hclsOld : classify ins = some (.branch op a b offOld) := classify_of_word hf hco
  have hcyOld : instructionCycles ins = 1 := cycles_of_word hf hcyo
  cases hdn : decodeInstruction wNew with
  | none => rw [hdn] at hcn; cases hcn
  | some ins' =>
    have hclsNew : classify ins' = some (.branch op a b offNew) := classify_of_word hdn hcn
    have hcyNew : instructionCycles ins' = 1 := cycles_of_word hdn hcyn
    obtain ⟨hs', hcy⟩ := branch_not_taken hclsOld hclsNew (hcyNew.trans hcyOld.symm)
      (by rw [hpc]; exact htrap) hnt hs
    refine ⟨ins', ?_, hs', hcy⟩
    rw [fetch_pc_eq VerifyImage.image s pc hpc, hfNew, hdn]

private theorem step_nonreject {s u : MachineState} {ins : Instruction}
    (hg : goodPC s.pc) (hnt : ¬ trapState u)
    (hf : fetch parent s = some ins) (hs : ordinaryStep s ins = some u) :
    ∃ ins', fetch VerifyImage.image s = some ins' ∧ ordinaryStep s ins' = some u ∧
      instructionCycles ins' = instructionCycles ins := by
  by_cases hsafe : safePC s.pc
  · exact ⟨ins, fetch_safe hsafe hf, hs, rfl⟩
  · have hcases : s.pc = 0x1c20 ∨ s.pc = 0x1c24 ∨ s.pc = 0x1c84 := by
      unfold safePC at hsafe; tauto
    rcases hcases with hpc | hpc | hpc
    · exact patched_branch_step (wOld := 0x35777063#32) (wNew := 0x6f777c63#32)
        (op := .geu) (a := .x14) (b := .x23) (offOld := 0x340#64) (offNew := 0x6f8#64)
        hpc rfl rfl rfl rfl rfl rfl (by decide) hnt hf hs
    · exact patched_branch_step (wOld := 0x3387fe63#32) (wNew := 0x6f87fa63#32)
        (op := .geu) (a := .x15) (b := .x24) (offOld := 0x33c#64) (offNew := 0x6f4#64)
        hpc rfl rfl rfl rfl rfl rfl (by decide) hnt hf hs
    · exact patched_branch_step (wOld := 0x2d9e9e63#32) (wNew := 0x699e9a63#32)
        (op := .ne) (a := .x29) (b := .x25) (offOld := 0x2dc#64) (offNew := 0x694#64)
        hpc rfl rfl rfl rfl rfl rfl (by decide) hnt hf hs

theorem steps_nonreject {s t : MachineState} {k c : Nat} (p : Steps parent s k c t)
    (start : goodPC s.pc) (endOk : ¬ trapState t) :
    Steps VerifyImage.image s k c t ∧ goodPC t.pc := by
  induction p with
  | refl => exact ⟨.refl _, start⟩
  | step hf hs tail ih =>
    have hnt : ¬ trapState _ := fun h => endOk (trap_steps tail h)
    obtain ⟨ins', hf', hs', hcy⟩ := step_nonreject start hnt hf hs
    obtain ⟨tail', last⟩ := ih (step_good hf hs) endOk
    exact ⟨(Steps.step hf' hs' tail').of_eq rfl (by rw [hcy]), last⟩

private theorem ecall_safe {s : MachineState} (hg : goodPC s.pc)
    (hf : fetch parent s = some (.base .ECALL)) : safePC s.pc := by
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro h; rw [fetch_pc_eq parent s 0x1c20 h] at hf
    exact not_ecall_of_word (w := 0x35777063#32) rfl hf
  · intro h; rw [fetch_pc_eq parent s 0x1c24 h] at hf
    exact not_ecall_of_word (w := 0x3387fe63#32) rfl hf
  · intro h; rw [fetch_pc_eq parent s 0x1c84 h] at hf
    exact not_ecall_of_word (w := 0x2d9e9e63#32) rfl hf

theorem trace_nonreject {answer : Tape} {i s k c b q t}
    (p : Trace parent answer i s k c b q t) (start : goodPC s.pc) (endOk : ¬ trapState t) :
    Trace VerifyImage.image answer i s k c b q t ∧ goodPC t.pc := by
  induction p with
  | empty => exact ⟨.empty _ _, start⟩
  | ordinary st tail ih =>
    have hnt : ¬ trapState _ := fun h => endOk (trap_trace tail h)
    obtain ⟨st', next⟩ := steps_nonreject st start hnt
    obtain ⟨tail', last⟩ := ih next endOk
    exact ⟨.ordinary st' tail', last⟩
  | hash hf hs hv hb tail ih =>
    have cert : goodPC (_ + 4) := of_decide_eq_true (fetchCheckGood hf)
    obtain ⟨tail', last⟩ := ih cert endOk
    exact ⟨.hash (fetch_safe (ecall_safe start hf) hf) hs hv hb tail', last⟩

theorem not_trap_of_pc {s : MachineState} (h0 : s.pc ≠ 0x1f60) (h1 : s.pc ≠ 0x1f64) (h2 : s.pc ≠ 0x1f68) :
    ¬ trapState s := by
  rintro (a | ⟨a, _⟩ | ⟨a, _⟩)
  · exact h0 a
  · exact h1 a
  · exact h2 a

end ShrincsGolfCandidate.V3.Compact2942.VerifyTransfer
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyTransfer.trace_nonreject
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyTransfer.steps_noDigits
