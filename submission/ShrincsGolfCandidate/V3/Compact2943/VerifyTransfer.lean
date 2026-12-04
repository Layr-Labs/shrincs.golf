import ShrincsGolfCandidate.V3.Compact2943.VerifyImage
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private abbrev parent := Images.verifyImage

private theorem keepWord {α : Type} (old suffix : List α) (first w : α) (i : Nat)
    (nonfirst : 0 < i) (h : old[i]? = some w) :
    (first :: (old.tail ++ suffix))[i]? = some w := by
  cases old with
  | nil => simp at h
  | cons o os =>
    cases i with
    | zero => omega
    | succ i =>
      change os[i]? = some w at h
      change (os ++ suffix)[i]? = some w
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h

theorem fetch_tail {s : MachineState} {ins : Instruction} (hp : s.pc ≠ 0x1000)
    (hf : fetch parent s = some ins) : fetch VerifyImage.image s = some ins := by
  unfold fetch at hf ⊢
  split at hf
  · rename_i aligned
    rw [if_pos aligned]
    split at hf
    · rename_i w found
      have pos : 0 < (s.pc.toNat - 4096)/4 := by
        have ne : s.pc.toNat ≠ 4096 := fun eq => hp (BitVec.eq_of_toNat_eq eq)
        omega
      have same : VerifyImage.image.code[(s.pc.toNat-4096)/4]? = some w :=
        keepWord Images.verifyCode VerifyImage.suffix 0x3290006f#32 w _ pos found
      rw [same]
      exact hf
    · contradiction
  · contradiction

def goodPC (p : Word) := p ≠ 0x1000

private instance (p : Word) : Decidable (goodPC p) := inferInstanceAs (Decidable (p ≠ _))

/-- A link register never holds a value that `jalr` would turn into the replaced entry word. -/
def goodLink (w : Word) := (w &&& ~~~1#64) ≠ 0x1000

private instance (w : Word) : Decidable (goodLink w) := inferInstanceAs (Decidable (_ ≠ _))

/-- Transfer invariant: the program counter avoids the replaced entry word and so do both link
registers used by the shared verifier routines (`ra`, `tp`). -/
def Good (s : MachineState) := goodPC s.pc ∧ goodLink (s.getReg .x1) ∧ goodLink (s.getReg .x4)

private def isLink (r : Reg) : Bool := decide (r = .x1) || decide (r = .x4)

private def checkMicro (pc : Word) : Micro → Bool
  | .jalr rd rs off => isLink rs && decide (off = 0) && !isLink rd
  | .jal rd off => decide (goodPC (pc+off)) && (!isLink rd || decide (goodLink (pc + 4)))
  | .branch _ _ _ off => decide (goodPC (pc+off) ∧ goodPC (pc+4))
  | .alu rd _ _ _ => decide (goodPC (pc+4)) && !isLink rd
  | .load _ rd _ _ => decide (goodPC (pc+4)) && !isLink rd
  | .store .. => decide (goodPC (pc+4))

private def instructionCheck (pc : Word) (inst : Instruction) : Bool :=
  if isEcall inst then decide (goodPC (pc+4))
  else (classify inst).elim false (checkMicro pc)
private def checkCode (pc : Word) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => (decodeInstruction w).elim false (instructionCheck pc) &&
    checkCode (pc + 4) ws

set_option maxHeartbeats 0 in
private theorem verifyCertificate : checkCode 0x1000 Images.verifyCode = true := by decide

private theorem checkCode_at {code : List (BitVec 32)} {pc : Word} {i : Nat} {w : BitVec 32}
    {inst : Instruction}
    (table : checkCode pc code = true) (atIndex : code[i]? = some w)
    (decoded : decodeInstruction w = some inst) :
    instructionCheck (pc + BitVec.ofNat 64 (4 * i)) inst = true := by
  induction code generalizing pc i with
  | nil => simp at atIndex
  | cons head tail ih =>
    have hc := Bool.and_eq_true_iff.mp table
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst w
      rw [decoded] at hc
      simpa using hc.1
    | succ i =>
      have child := ih hc.2 (by simpa using atIndex)
      have step : (pc + 4) + BitVec.ofNat 64 (4 * i) =
          pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [BitVec.add_assoc]
        change pc + (BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * i)) = _
        rw [ofNat64_add, Nat.mul_succ, Nat.add_comm 4]
      rwa [step] at child

private theorem fetchCheck {s : MachineState} {inst : Instruction}
    (hf : fetch parent s = some inst) : instructionCheck s.pc inst = true := by
  unfold fetch at hf
  split at hf
  · rename_i h
    split at hf
    · rename_i w hw
      let i := (s.pc.toNat - 0x1000) / 4
      have atIndex : Images.verifyCode[i]? = some w := hw
      have pcEq : s.pc = (0x1000 : Word) + BitVec.ofNat 64 (4 * i) := by
        have hNat : s.pc.toNat = 0x1000 + 4 * i := by
          have := Nat.mod_add_div (s.pc.toNat - 0x1000) 4
          dsimp only [i]
          omega
        change s.pc = BitVec.ofNat 64 0x1000 + BitVec.ofNat 64 (4 * i)
        rw [ofNat64_add, ← hNat]
        simp
      rw [pcEq]
      exact checkCode_at verifyCertificate atIndex hf
    · cases hf
  · cases hf

private theorem link_keep (s : MachineState) (rd : Reg) (v : Word) (h : isLink rd = false) (r : Reg)
    (hr : r = .x1 ∨ r = .x4) : (s.setReg rd v).getReg r = s.getReg r := by
  have ne : rd ≠ r := by
    rintro rfl
    rcases hr with rfl | rfl <;> simp [isLink] at h
  exact MachineState.getReg_setReg_ne s rd r v ne

private theorem link_set (s : MachineState) (rd : Reg) (v : Word) (gv : goodLink v)
    (g1 : goodLink (s.getReg .x1)) (g4 : goodLink (s.getReg .x4)) :
    goodLink ((s.setReg rd v).getReg .x1) ∧ goodLink ((s.setReg rd v).getReg .x4) := by
  constructor
  · by_cases e : rd = .x1
    · subst e; rw [MachineState.getReg_setReg_eq (by decide)]; exact gv
    · rw [MachineState.getReg_setReg_ne s rd .x1 v e]; exact g1
  · by_cases e : rd = .x4
    · subst e; rw [MachineState.getReg_setReg_eq (by decide)]; exact gv
    · rw [MachineState.getReg_setReg_ne s rd .x4 v e]; exact g4

private theorem keep_good {s : MachineState} {rd : Reg} {v p : Word} (nl : isLink rd = false)
    (gp : goodPC p) (g1 : goodLink (s.getReg .x1)) (g4 : goodLink (s.getReg .x4)) :
    Good ((s.setReg rd v).setPC p) :=
  ⟨gp, by rw [MachineState.getReg_setPC, link_keep s rd v nl .x1 (Or.inl rfl)]; exact g1,
    by rw [MachineState.getReg_setPC, link_keep s rd v nl .x4 (Or.inr rfl)]; exact g4⟩

private theorem step_good {s t : MachineState} {i : Instruction}
    (hf : fetch parent s = some i) (hs : ordinaryStep s i = some t) (g : Good s) : Good t := by
  have chk := fetchCheck hf
  unfold instructionCheck at chk
  split at chk
  · rename_i he
    exact False.elim (ordinaryStep_ne_ecall hs (isEcall_eq he))
  · cases hm : classify i with
    | none => simp [hm] at chk
    | some m =>
      rw [hm] at chk
      change checkMicro s.pc m = true at chk
      rw [classify_sound hm] at hs
      obtain ⟨_, g1, g4⟩ := g
      cases m with
      | alu rd op a b =>
        simp only [checkMicro, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at chk
        cases hs
        exact keep_good chk.2 chk.1 g1 g4
      | load k rd rs off =>
        simp only [checkMicro, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at chk
        simp only [Micro.exec] at hs
        split at hs
        · cases hs
          exact keep_good chk.2 chk.1 g1 g4
        · cases hs
      | store k r v off =>
        simp only [checkMicro, decide_eq_true_eq] at chk
        simp only [Micro.exec] at hs
        split at hs
        · cases hs
          refine ⟨chk, ?_, ?_⟩ <;> rw [MachineState.getReg_setPC] <;> cases k <;> assumption
        · cases hs
      | branch op a b off =>
        simp only [checkMicro, decide_eq_true_eq] at chk
        cases hs
        refine ⟨?_, by rw [MachineState.getReg_setPC]; exact g1,
          by rw [MachineState.getReg_setPC]; exact g4⟩
        change goodPC (if op.eval _ _ then _ else _)
        split
        · exact chk.1
        · exact chk.2
      | jal rd off =>
        simp only [checkMicro, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          Bool.not_eq_true'] at chk
        cases hs
        obtain ⟨gp, nl | gl⟩ := chk
        · exact keep_good nl gp g1 g4
        · obtain ⟨l1, l4⟩ := link_set s rd (s.pc + 4) gl g1 g4
          exact ⟨gp, by rw [MachineState.getReg_setPC]; exact l1,
            by rw [MachineState.getReg_setPC]; exact l4⟩
      | jalr rd rs off =>
        simp only [checkMicro, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at chk
        obtain ⟨⟨lk, h0⟩, nl⟩ := chk
        subst h0
        cases hs
        refine keep_good nl ?_ g1 g4
        change (s.getReg rs + 0) &&& ~~~1#64 ≠ 0x1000
        have e : s.getReg rs + 0 = s.getReg rs := BitVec.add_zero _
        rw [e]
        simp only [isLink, Bool.or_eq_true, decide_eq_true_eq] at lk
        rcases lk with rfl | rfl
        · exact g1
        · exact g4

theorem steps {s t : MachineState} {k c : Nat} (p : Steps parent s k c t)
    (start : Good s) : Steps VerifyImage.image s k c t ∧ Good t := by
  induction p with
  | refl => exact ⟨.refl _, start⟩
  | step hf hs tail ih =>
    obtain ⟨tail, last⟩ := ih (step_good hf hs start)
    exact ⟨.step (fetch_tail start.1 hf) hs tail, last⟩

theorem trace {answer : Tape} {i s k c b q t} (p : Trace parent answer i s k c b q t)
    (start : Good s) : Trace VerifyImage.image answer i s k c b q t ∧ Good t := by
  induction p with
  | empty => exact ⟨.empty _ _,start⟩
  | ordinary st tail ih =>
    obtain ⟨st, next⟩ := steps st start
    obtain ⟨tail, last⟩ := ih next
    exact ⟨.ordinary st tail,last⟩
  | @hash i s u k c b q hf hs hv hb tail ih =>
    have cert : goodPC (s.pc + 4) := of_decide_eq_true (fetchCheck hf)
    obtain ⟨sg, g1, g4⟩ := start
    obtain ⟨tail,last⟩ := ih ⟨cert, by rw [writeHash_reg]; exact g1, by rw [writeHash_reg]; exact g4⟩
    exact ⟨.hash (fetch_tail sg hf) hs hv hb tail,last⟩

end ShrincsGolfCandidate.V3.Compact2943.VerifyTransfer
