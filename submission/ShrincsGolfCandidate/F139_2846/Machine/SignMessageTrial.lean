import ShrincsGolfCandidate.F139_2846.Machine.SignStart
import ShrincsGolfCandidate.F139_2846.Machine.FoldedHash
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHMsgGate

namespace ShrincsGolfCandidate.F139_2846.Machine.SignMessageTrial

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignStart (Inputs stack)

set_option maxRecDepth 8000

abbrev saltSlot : Word := 0xfff650#64
abbrev saltRange : Nat × Nat := (0xfff650, 0xfff668)
abbrev ranges : List (Nat × Nat) := [saltRange, (0x1000, 0x1040), (0x1180, 0x11a0)]
abbrev clobbers : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25]

structure Trial (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt) (i : Nat) : Prop where
  sp : s.getReg .x2 = stack
  saltLow : s.getReg .x19 = saltLo base
  saltHigh : s.getReg .x20 = saltHi base
  saltBit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 base)
  counter : s.getReg .x23 = BitVec.ofNat 64 i
  inputs : Inputs s sk msg

theorem Trial.of_frame {s t : MachineState} {sk : SecretKey} {msg : Message}
    {base : Salt} {i : Nat} (h : Trial s sk msg base i)
    (hr : RegsPreserved clobbers s t) (hm : MemEqOutside ranges s t) :
    Trial t sk msg base i :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.saltLow,
    (hr _ (by decide)).trans h.saltHigh, (hr _ (by decide)).trans h.saltBit,
    (hr _ (by decide)).trans h.counter, h.inputs.of_frame hm (by decide) (by decide) (by decide)⟩

shrincs_block prepareBlock := symRun {} sign_block_1150 0x1150#64 8
shrincs_block gateCall := symRun {} sign_block_116c 0x116c#64 3

private theorem prepare (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt) (i : Nat)
    (hpc : s.pc = 0x1150#64) (h : Trial s sk msg base i) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = sign_pc_hash_message ∧
      t.getReg .x1 = 0x116c#64 ∧ t.getReg .x10 = saltSlot ∧
      t.getReg .x25 = saltLo (foldSalt base i) ∧
      t.getMem saltSlot = saltLo (foldSalt base i) ∧
      t.getMem (saltSlot + 8#64) = saltHi (foldSalt base i) ∧
      t.getMem (saltSlot + 16#64) = BitVec.ofNat 64 (saltTop1 (foldSalt base i)) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside [saltRange] s t := by
  let t := prepareBlock.res.toState s
  have ho : prepareBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, prepareBlock.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, h.sp, stack]
  have hx : t.getReg .x25 = saltLo (foldSalt base i) := by
    change s.getReg .x19 ^^^ s.getReg .x23 = _
    rw [h.saltLow, h.counter]
    rfl
  refine ⟨t, symRun_sound prepareBlock codeAt_sign_block_1150 s hpc ho, rfl, rfl, ?_, hx,
    ?_, ?_, ?_, SymState.regsPreserved (st := prepareBlock.res.st) rfl s _, ?_⟩
  · change s.getReg .x2 + 112#64 = saltSlot
    rw [h.sp]; rfl
  · change s.getReg .x19 ^^^ s.getReg .x23 = saltLo (foldSalt base i) at hx
    simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h.sp, stack, saltSlot] using hx
  · change t.getMem (saltSlot + 8#64) = saltHi base
    simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval,
      h.sp, stack, saltSlot] using h.saltHigh
  · change t.getMem (saltSlot + 16#64) = BitVec.ofNat 64 (saltTop1 base)
    simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval,
      h.sp, stack, saltSlot] using h.saltBit
  · apply SymState.memEqOutside
    simp only [prepareBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk a ha
    have hd := ha saltRange (by simp)
    rcases hk with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, h.sp]; intro he; rw [he] at hd; exact hd.elim (by decide) (by decide))

private theorem call_gate (s : MachineState) (hpc : s.pc = 0x116c#64) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = sign_pc_hmsg_valid ∧ t.getReg .x1 = 0x1174#64 ∧
      RegsPreserved [.x1] s t ∧ (∀ r, t.getMem r = s.getMem r) := by
  have ho : gateCall.res.obligs s := by simp [Result.obligs, gateCall.res, Oblig.all]
  exact ⟨gateCall.res.toState s, symRun_sound gateCall codeAt_sign_block_116c s hpc ho, rfl, rfl,
    SymState.regsPreserved (st := gateCall.res.st) rfl s _,
    SymState.memEq_of_nil (st := gateCall.res.st) rfl s _⟩

structure Checked (s t : MachineState) (salt : Salt) (a : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = 0x1174#64
  valid : t.getReg .x10 = if hmsgValid a then 1#64 else 0#64
  answer : AnswerAt t a
  saltLow : t.getReg .x25 = saltLo salt
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside ranges s t
  cycles : cost.cycles ≤ 178
  blocks : cost.blocks = 1
  calls : cost.calls = 1

/-- Write a folded salt, issue its HASH request, and run the signer's gate. -/
theorem checked (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt) (i : Nat)
    (hpc : s.pc = 0x1150#64) (h : Trial s sk msg base i) :
    SimRun signImage s (qQuery (reqHMsgFolded (foldSalt base i) msg)) 49
      (Checked s · (foldSalt base i) · ·) := by
  obtain ⟨u, hsteps, huPc, huRa, huSalt, hLow, h0, h1, h2, huReg, huMem⟩ := prepare s sk msg base i hpc h
  have hm (j : Fin 4) :
      u.getMem (48#64 + BitVec.ofNat 64 (8 * j.val)) = msg.extractLsb' (64 * j.val) 64 :=
    (huMem _ (by fin_cases j <;> decide)).trans (h.inputs.message j)
  have hv := FoldedHash.hash_message FoldedHash.sign_code u saltSlot (foldSalt base i) msg huPc huSalt
    (by decide) (by decide) (by decide) h0 h1 h2 (hm 0) (hm 1) (hm 2) (hm 3)
  refine (SimRun.steps_then hsteps hv).then_steps_var (M := 19) ?_
  rintro t a c ⟨_, ⟨htPc, ha0, ha1, ha2, ha3, htRegs, htMem, rfl⟩, _, rfl⟩ _
  have htRa := (htRegs .x1 (by decide)).trans huRa
  let v := t.setPC (t.getReg .x1 &&& ~~~1#64)
  have hret := Steps.of_ret codeAt_sign_block_17cc 0 rfl t htPc
  have hvPc : v.pc = 0x116c#64 := by
    change t.getReg .x1 &&& ~~~1#64 = _
    rw [htRa]; rfl
  obtain ⟨w, hvw, hwPc, hwRa, hwReg, hwMem⟩ := call_gate v hvPc
  have hsm : MemEqOutside ranges s w := by
    intro addr haddr
    rw [hwMem, show v.getMem addr = t.getMem addr from rfl, (huMem.append htMem) addr haddr]
  have hinputs := h.inputs.of_frame hsm (by decide) (by decide) (by decide)
  obtain ⟨k, out, hk, hst, hgate, hoPc, ha⟩ := VerifyHMsgGate.sign w a hwPc hinputs.rodata
    ((hwMem _).trans ha0) ((hwMem _).trans ha2) ((hwMem _).trans ha3)
  have hoFrame : MemEqOutside ranges s out := fun addr hj => (hgate.2 addr).trans (hsm addr hj)
  have hoA : AnswerAt out a := by
    have hword (addr : Word) : out.getMem addr = t.getMem addr := (hgate.2 addr).trans (hwMem addr)
    exact ⟨(hword _).trans ha0, (hword _).trans ha1, (hword _).trans ha2, (hword _).trans ha3⟩
  refine ⟨3 + k, 3 + k, out, by omega, (hret.trans hvw).trans hst, ⟨?_, ha, hoA, ?_, ?_,
    hoFrame, ?_, rfl, rfl⟩⟩
  · rw [hoPc, hwRa]; rfl
  · exact (hgate.1 _ (by decide)).trans ((hwReg _ (by decide)).trans
      ((htRegs _ (by decide)).trans hLow))
  · intro r hr
    have hg := hgate.1 r (fun hj => hr (reg_mem_of_subset (by decide) hj))
    have hw := hwReg r (fun hj => hr (reg_mem_of_subset (by decide) hj))
    have ht := htRegs r (fun hj => hr (reg_mem_of_subset (by decide) hj))
    exact hg.trans (hw.trans (ht.trans (huReg r hr)))
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.F139_2846.Machine.SignMessageTrial
