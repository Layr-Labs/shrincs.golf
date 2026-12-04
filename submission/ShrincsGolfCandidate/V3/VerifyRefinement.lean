import ShrincsGolfCandidate.V3.VerifyRun

namespace ShrincsGolfCandidate.V3.VerifyRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if Spec.v3VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none :=
  VerifyRun.output_eq h msg pk sig

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 588800 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.cycles_le h msg pk sig

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2406 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.compressions_le h msg pk sig

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    Spec.verifyCallsF h msg (Spec.decodeSig sig) ≤
      Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  VerifyRun.calls_le h msg pk sig

/-- Every write to `a1` stores an admissible HASH length (0, 64 or 384 bytes), so every
HASH request has at most six blocks. The check does not depend on the program counter, so
it also covers the shared HASH tail that is entered with `jal` and left with `jalr`. -/
private def lenOk (w : Word) : Bool := w == 0 || w == 64 || w == 384

private def Invariant (s : MachineState) : Prop := lenOk (s.getReg .x11) = true

private def knownSrc (pc : Word) : Src → Option Word
  | .imm v => some v
  | .pc => some pc
  | .reg .x0 => some 0
  | .reg _ => none

private theorem knownSrc_sound {s : MachineState} {op : Src} {v : Word}
    (h : knownSrc s.pc op = some v) : op.eval s = v := by
  cases op with
  | imm w => exact (Option.some.inj h)
  | pc => exact (Option.some.inj h)
  | reg r =>
    cases r <;> simp only [knownSrc, reduceCtorEq, Option.some.injEq] at h
    exact h

private theorem getReg_write (s : MachineState) (rd r : Reg) (v : Word)
    (h : ¬ (rd = r ∧ r ≠ .x0)) :
    (s.setReg rd v).getReg r = s.getReg r := by
  by_cases z : rd = .x0
  · subst rd
    rfl
  · have ne : r ≠ rd := fun he => h ⟨he.symm, he ▸ z⟩
    rw [setReg_of_ne s v z]
    cases r <;> simp_all [MachineState.getReg]

private def writeOk (rd : Reg) (value : Option Word) : Bool :=
  if rd = .x11 then value.elim false lenOk else true

private theorem setReg_x11 (s : MachineState) (v : Word) : (s.setReg .x11 v).getReg .x11 = v := by
  rw [setReg_of_ne s v (by decide)]
  simp [MachineState.getReg]

private theorem writeOk_sound {s : MachineState} {rd : Reg} {v : Word} {w : Option Word}
    (initial : Invariant s) (known : ∀ a, w = some a → v = a)
    (cert : writeOk rd w = true) : Invariant (s.setReg rd v) := by
  unfold writeOk at cert
  by_cases h : rd = .x11
  · subst h
    rw [if_pos rfl] at cert
    cases hw : w with
    | none => rw [hw] at cert; cases cert
    | some a =>
      rw [hw] at cert
      unfold Invariant
      rw [setReg_x11, known a hw]
      exact cert
  · unfold Invariant
    rw [getReg_write _ _ _ _ (fun hh => h hh.1)]
    exact initial

private theorem inv_pc (s : MachineState) (pc : Word) : Invariant (s.setPC pc) ↔ Invariant s :=
  Iff.rfl

private theorem inv_store (s : MachineState) (k : StoreKind) (addr val : Word) :
    Invariant (k.write s addr val) ↔ Invariant s := by
  cases k <;> exact Iff.rfl

private def aluValue (pc : Word) (op : BinOp) (a b : Src) : Option Word := do
  let x ← knownSrc pc a
  let y ← knownSrc pc b
  return op.eval x y

private theorem aluValue_sound {s : MachineState} {op : BinOp} {a b : Src} {v : Word}
    (h : aluValue s.pc op a b = some v) : op.eval (a.eval s) (b.eval s) = v := by
  unfold aluValue at h
  cases ha : knownSrc s.pc a <;> cases hb : knownSrc s.pc b <;>
    simp only [ha, hb, Option.bind, bind, pure, Pure.pure, reduceCtorEq, Option.some.injEq] at h
  rwa [knownSrc_sound ha, knownSrc_sound hb]

private def microCheck (pc : Word) (m : Micro) : Bool :=
  match m with
  | .alu r op a b => writeOk r (aluValue pc op a b)
  | .load _ r _ _ => writeOk r none
  | .store .. => true
  | .branch .. => true
  | .jal r _ => writeOk r (some (pc + 4))
  | .jalr r _ _ => writeOk r (some (pc + 4))

private theorem microCheck_sound {s t : MachineState} {m : Micro}
    (initial : Invariant s) (cert : microCheck s.pc m = true)
    (step : m.exec s = some t) : Invariant t := by
  cases m with
  | alu rd op a b =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    apply (inv_pc _ _).mpr
    exact writeOk_sound initial (fun _ => aluValue_sound) cert
  | load k rd rs off =>
    simp only [Micro.exec] at step
    split at step
    · simp only [Option.some.injEq] at step
      subst t
      apply (inv_pc _ _).mpr
      exact writeOk_sound initial (by simp) cert
    · cases step
  | store k r v off =>
    simp only [Micro.exec] at step
    split at step
    · simp only [Option.some.injEq] at step
      subst t
      apply (inv_pc _ _).mpr
      exact (inv_store _ _ _ _).mpr initial
    · cases step
  | branch op a b off =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    exact (inv_pc _ _).mpr initial
  | jal rd off =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    apply (inv_pc _ _).mpr
    exact writeOk_sound initial (fun _ => Option.some.inj) cert
  | jalr rd rs off =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    apply (inv_pc _ _).mpr
    exact writeOk_sound initial (fun _ => Option.some.inj) cert

private def instructionCheck (pc : Word) (inst : Instruction) : Bool :=
  if isEcall inst then true
  else (classify inst).elim false (microCheck pc)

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
    (hf : fetch image s = some inst) : instructionCheck s.pc inst = true := by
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

private theorem ordinary_preserves {s t : MachineState} {inst : Instruction}
    (before : Invariant s) (hf : fetch image s = some inst)
    (step : ordinaryStep s inst = some t) : Invariant t := by
  have check := fetchCheck hf
  unfold instructionCheck at check
  split at check
  · rename_i ec
    exact False.elim (ordinaryStep_ne_ecall step (isEcall_eq ec))
  · cases hm : classify inst with
    | none => simp [hm] at check
    | some m =>
      rw [hm] at check
      exact microCheck_sound before check ((classify_sound hm s).symm ▸ step)

private theorem ecall_bounded {s : MachineState} (invariant : Invariant s)
    (_hf : fetch image s = some (.base .ECALL)) (_service : s.getReg .x5 = 0) :
    (hashInput s).1 < 6 ∧ ∀ answer, Invariant (writeHash s answer) := by
  refine ⟨?_, fun answer => ?_⟩
  · change (s.getReg .x11).toNat / 64 - 1 < 6
    unfold Invariant lenOk at invariant
    simp only [Bool.or_eq_true, beq_iff_eq] at invariant
    rcases invariant with (h | h) | h <;> rw [h] <;> decide
  · unfold Invariant
    rw [writeHash_reg]
    exact invariant

private theorem bounded_execute (answer : Tape) (fuel i : Nat) (s : MachineState)
    (invariant : Invariant s) : boundedOn (execute image fuel s) answer i = true := by
  classical
  induction fuel generalizing i s with
  | zero => rfl
  | succ fuel ih =>
    cases hf : fetch image s with
    | none => simp only [execute, hf]; rfl
    | some inst =>
      by_cases he : isEcall inst = true
      · have eq := isEcall_eq he
        subst inst
        by_cases event : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
        · obtain ⟨bound, next⟩ := ecall_bounded invariant hf event.1
          rw [execute_hash fuel hf event.1 event.2]
          change (decide ((hashInput s).1 < 6) &&
            boundedOn (_ <$> execute image _ (writeHash s (answer i (hashInput s)))) answer (i + 1)) = true
          rw [boundedOn_map, ih _ _ (next _)]
          simp [bound]
        · have invalid : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = false := by
            apply Bool.eq_false_iff.mpr
            simpa using event
          simp only [execute, hf, invalid, Bool.false_eq_true, if_false]
          split <;> rfl
      · cases hs : ordinaryStep s inst with
        | some t =>
          rw [execute_ordinary fuel hf hs, boundedOn_map]
          exact ih i t (ordinary_preserves invariant hf hs)
        | none =>
          cases inst with
          | base b =>
            cases b <;> first | exact False.elim (he rfl) | (simp only [execute, hf, hs]; rfl)
          | word => simp only [execute, hf, hs]; rfl
          | sraiw => simp only [execute, hf, hs]; rfl

private theorem buffers_x11 (buffers : List (Nat × List Byte)) (s : MachineState) :
    (buffers.foldl (fun t (addr, data) =>
      t.writeBytesAsWords (BitVec.ofNat 64 addr) data) s).getReg .x11 = s.getReg .x11 := by
  induction buffers generalizing s with
  | nil => rfl
  | cons buffer buffers ih =>
      exact (ih _).trans MachineState.getReg_writeBytesAsWords

private theorem initial_x11 (input : Input Images.submission.sizes .verify) :
    (initialState Images.submission .verify input).getReg .x11 = 0 := by
  dsimp only [initialState]
  rw [getReg_write _ _ _ _ (by decide), buffers_x11, MachineState.getReg_writeBytesAsWords]
  rfl

theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    Spec.AllQueriesBounded (Images.submission.run .verify input) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  apply bounded_execute
  show lenOk ((initialState Images.submission .verify input).getReg .x11) = true
  rw [initial_x11]
  rfl

end ShrincsGolfCandidate.V3.VerifyRefinement
