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
        keepWord Images.verifyCode VerifyImage.suffix 0x76d0006f#32 w _ pos found
      rw [same]
      exact hf
    · contradiction
  · contradiction

def goodPC (p : Word) := p ≠ 0x1000

private instance (p : Word) : Decidable (goodPC p) := inferInstanceAs (Decidable (p ≠ _))

private def checkMicro (pc : Word) : Micro → Bool
  | .jalr .. => false
  | .jal _ off => decide (goodPC (pc+off))
  | .branch _ _ _ off => decide (goodPC (pc+off) ∧ goodPC (pc+4))
  | _ => decide (goodPC (pc+4))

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

private theorem step_good {s t : MachineState} {i : Instruction}
    (hf : fetch parent s = some i) (hs : ordinaryStep s i = some t) : goodPC t.pc := by
  have chk := fetchCheck hf
  unfold instructionCheck at chk
  split at chk
  · rename_i he
    exact False.elim (ordinaryStep_ne_ecall hs (isEcall_eq he))
  · cases hm : classify i with
    | none => simp [hm] at chk
    | some m =>
      rw [hm] at chk
      rw [classify_sound hm] at hs
      cases m with
      | alu => cases hs; exact of_decide_eq_true chk
      | load =>
        simp only [Micro.exec] at hs
        split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | store =>
        simp only [Micro.exec] at hs
        split at hs <;> first | cases hs; exact of_decide_eq_true chk | contradiction
      | jal => cases hs; exact of_decide_eq_true chk
      | jalr => cases chk
      | branch op a b off =>
        cases hs
        have h : goodPC (s.pc+off) ∧ goodPC (s.pc+4) := of_decide_eq_true chk
        change goodPC (if op.eval _ _ then _ else _)
        split <;> first | exact h.1 | exact h.2

theorem steps {s t : MachineState} {k c : Nat} (p : Steps parent s k c t)
    (start : goodPC s.pc) : Steps VerifyImage.image s k c t ∧ goodPC t.pc := by
  induction p with
  | refl => exact ⟨.refl _, start⟩
  | step hf hs tail ih =>
    obtain ⟨tail, last⟩ := ih (step_good hf hs)
    exact ⟨.step (fetch_tail start hf) hs tail, last⟩

theorem trace {answer : Tape} {i s k c b q t} (p : Trace parent answer i s k c b q t)
    (start : goodPC s.pc) : Trace VerifyImage.image answer i s k c b q t ∧ goodPC t.pc := by
  induction p with
  | empty => exact ⟨.empty _ _,start⟩
  | ordinary st tail ih =>
    obtain ⟨st, next⟩ := steps st start
    obtain ⟨tail, last⟩ := ih next
    exact ⟨.ordinary st tail,last⟩
  | @hash i s u k c b q hf hs hv hb tail ih =>
    have cert : goodPC (s.pc + 4) := of_decide_eq_true (fetchCheck hf)
    obtain ⟨tail,last⟩ := ih cert
    exact ⟨.hash (fetch_tail start hf) hs hv hb tail,last⟩

end ShrincsGolfCandidate.V3.Compact2943.VerifyTransfer
