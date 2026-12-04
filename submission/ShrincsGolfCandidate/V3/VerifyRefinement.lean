import ShrincsGolfCandidate.V3.VerifyRun

namespace ShrincsGolfCandidate.V3.VerifyRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if Spec.v3VerifyStructF h msg pk (Spec.decodeSig sig) then some () else none :=
  VerifyRun.output_eq h msg pk sig

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 587000 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.cycles_le h msg pk sig

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2407 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.compressions_le h msg pk sig

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    Spec.verifyCallsF h msg (Spec.decodeSig sig) ≤
      Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  VerifyRun.calls_le h msg pk sig

/-- At each hash call the byte count was set two instructions before the call.
The accepting HALT requires the service register to have been set to 1.
The predecessor entries carry each value through the intervening instruction. -/
private def requirement (pc : Word) : Option (Reg × Word) :=
  if pc == 0x1288 || pc == 0x128c || pc == 0x1638 || pc == 0x163c ||
      pc == 0x16c8 || pc == 0x16cc || pc == 0x17b8 || pc == 0x17bc ||
      pc == 0x18c4 || pc == 0x18c8 || pc == 0x1990 || pc == 0x1994 ||
      pc == 0x1a6c || pc == 0x1a70 || pc == 0x1d58 || pc == 0x1d5c ||
      pc == 0x1ec0 || pc == 0x1ec4 || pc == 0x205c || pc == 0x2060 then some (.x11, 64)
  else if pc == 0x1fb0 || pc == 0x1fb4 then some (.x11, 384)
  else if pc == 0x20b4 || pc == 0x20b8 then some (.x5, 1)
  else none

private def Holds (s : MachineState) : Option (Reg × Word) → Prop
  | none => True
  | some (r, value) => s.getReg r = value

private def Invariant (s : MachineState) : Prop := Holds s (requirement s.pc)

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

private def writeCheck (before after : Option (Reg × Word)) (rd : Reg)
    (value : Option Word) : Bool :=
  match after with
  | none => true
  | some (r, w) =>
    if rd = r ∧ r ≠ .x0 then value == some w else decide (before = after)

private theorem getReg_write (s : MachineState) (rd r : Reg) (v : Word)
    (h : ¬ (rd = r ∧ r ≠ .x0)) :
    (s.setReg rd v).getReg r = s.getReg r := by
  by_cases z : rd = .x0
  · subst rd
    rfl
  · have ne : r ≠ rd := fun he => h ⟨he.symm, he ▸ z⟩
    rw [setReg_of_ne s v z]
    cases r <;> simp_all [MachineState.getReg]

private theorem writeCheck_sound {s : MachineState} {before after : Option (Reg × Word)}
    {rd : Reg} {v : Word} {w : Option Word}
    (initial : Holds s before) (known : ∀ a, w = some a → v = a)
    (cert : writeCheck before after rd w = true) :
    Holds (s.setReg rd v) after := by
  rcases after with _ | ⟨r, expect⟩
  · trivial
  · unfold writeCheck at cert
    by_cases h : rd = r ∧ r ≠ .x0
    · have eq : w = some expect := by simpa [h] using cert
      change (s.setReg rd v).getReg r = expect
      rw [h.1, known _ eq, setReg_of_ne s expect h.2]
      cases r <;> simp_all [MachineState.getReg]
    · have eq : before = some (r, expect) := by simpa [h] using cert
      rw [eq] at initial
      change (s.setReg rd v).getReg r = expect
      rw [getReg_write _ _ _ _ h]
      exact initial

private theorem holds_pc (s : MachineState) (pc : Word) (req : Option (Reg × Word)) :
    Holds (s.setPC pc) req ↔ Holds s req := by
  rcases req with _ | ⟨r, w⟩ <;> rfl

private theorem holds_store (s : MachineState) (k : StoreKind) (addr val : Word)
    (req : Option (Reg × Word)) : Holds (k.write s addr val) req ↔ Holds s req := by
  rcases req with _ | ⟨r, w⟩
  · rfl
  · cases k <;> rfl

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
  let here := requirement pc
  let next := requirement (pc + 4)
  match m with
  | .alu r op a b => writeCheck here next r (aluValue pc op a b)
  | .load _ r _ _ => writeCheck here next r none
  | .store .. => decide (here = next ∨ next = none)
  | .branch _ _ _ off =>
    let jump := requirement (pc + off)
    decide ((here = next ∨ next = none) ∧ (here = jump ∨ jump = none))
  | .jal r off => writeCheck here (requirement (pc + off)) r (some (pc + 4))
  | .jalr .. => false

private theorem holds_forward {s : MachineState} {here next : Option (Reg × Word)}
    (initial : Holds s here) (h : here = next ∨ next = none) : Holds s next := by
  rcases h with h | h
  · rwa [← h]
  · rw [h]
    trivial

private theorem microCheck_sound {s t : MachineState} {m : Micro}
    (initial : Invariant s) (cert : microCheck s.pc m = true)
    (step : m.exec s = some t) : Invariant t := by
  cases m with
  | alu rd op a b =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    apply (holds_pc _ _ _).mpr
    exact writeCheck_sound initial (fun _ => aluValue_sound) cert
  | load k rd rs off =>
    simp only [Micro.exec] at step
    split at step
    · simp only [Option.some.injEq] at step
      subst t
      apply (holds_pc _ _ _).mpr
      exact writeCheck_sound initial (by simp) cert
    · cases step
  | store k r v off =>
    simp only [Micro.exec] at step
    split at step
    · simp only [Option.some.injEq] at step
      subst t
      apply (holds_pc _ _ _).mpr
      apply (holds_store _ _ _ _ _).mpr
      exact holds_forward initial (of_decide_eq_true cert)
    · cases step
  | branch op a b off =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    have hc : (requirement s.pc = requirement (s.pc + 4) ∨ requirement (s.pc + 4) = none) ∧
        (requirement s.pc = requirement (s.pc + off) ∨ requirement (s.pc + off) = none) :=
      of_decide_eq_true cert
    unfold Invariant
    rw [show (s.setPC _).pc = _ from rfl, holds_pc]
    split
    · exact holds_forward initial hc.2
    · exact holds_forward initial hc.1
  | jal rd off =>
    simp only [Micro.exec, Option.some.injEq] at step
    subst t
    apply (holds_pc _ _ _).mpr
    exact writeCheck_sound initial (fun _ => Option.some.inj) cert
  | jalr => cases cert

private def ecallCheck (pc : Word) : Bool :=
  decide (requirement pc = some (.x5, 1) ∨
    ((requirement pc = some (.x11, 64) ∨ requirement pc = some (.x11, 384)) ∧
      requirement (pc + 4) = none))

private def isEbreak : Instruction → Bool
  | .base .EBREAK => true
  | _ => false

private theorem isEbreak_eq {inst : Instruction} (h : isEbreak inst = true) :
    inst = .base .EBREAK := by
  cases inst with
  | base i => cases i <;> simp_all [isEbreak]
  | word => simp [isEbreak] at h
  | sraiw => simp [isEbreak] at h

private def instructionCheck (pc : Word) (inst : Instruction) : Bool :=
  if isEcall inst then ecallCheck pc
  else if isEbreak inst then true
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
  · split at check
    · rename_i eb
      rw [isEbreak_eq eb] at step
      cases step
    · cases hm : classify inst with
      | none => simp [hm] at check
      | some m =>
        rw [hm] at check
        exact microCheck_sound before check ((classify_sound hm s).symm ▸ step)

private theorem ecall_bounded {s : MachineState} (invariant : Invariant s)
    (hf : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0) :
    (hashInput s).1 < 6 ∧ ∀ answer, Invariant (writeHash s answer) := by
  have e : ecallCheck s.pc = true := fetchCheck hf
  have cert := of_decide_eq_true e
  rcases cert with halt | ⟨len, next⟩
  · unfold Invariant at invariant
    rw [halt] at invariant
    have impossible : (0 : Word) = 1 := service.symm.trans invariant
    exact False.elim ((by decide : (0 : Word) ≠ 1) impossible)
  · refine ⟨?_, ?_⟩
    · unfold Invariant at invariant
      rcases len with small | large
      · rw [small] at invariant
        change s.getReg .x11 = 64 at invariant
        change (s.getReg .x11).toNat / 64 - 1 < 6
        rw [invariant]
        decide
      · rw [large] at invariant
        change s.getReg .x11 = 384 at invariant
        change (s.getReg .x11).toNat / 64 - 1 < 6
        rw [invariant]
        decide
    · intro answer
      unfold Invariant
      rw [writeHash_pc, next]
      trivial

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

theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    Spec.AllQueriesBounded (Images.submission.run .verify input) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  let s := initialState Images.submission .verify input
  have entry : s.pc = 0x1000 := initialState_pc _ _ _
  apply bounded_execute
  show Holds s (requirement s.pc)
  rw [entry]
  trivial

end ShrincsGolfCandidate.V3.VerifyRefinement
