import ShrincsGolfCandidate.F139_2846.Machine.FoldedHash
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHMsgGate
import ShrincsGolfCandidate.F139_2846.Machine.VerifyFinish
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyMessage

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

private abbrev spill : Word := VerifyStart.stack + 72#64

private abbrev spillRange : Nat × Nat := (spill.toNat, spill.toNat + 24)

abbrev clobbers : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

abbrev workRanges : List (Nat × Nat) := [spillRange, (0x1000, 0x1040), (0x1180, 0x11a0)]

shrincs_block prepareBlock := symRun {} verify_block_1058 0x1058#64 11
shrincs_block gateCall := symRun {} verify_block_1080 0x1080#64 3

private theorem prepare (s : MachineState) (salt : Salt)
    (hpc : s.pc = 0x1058#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h0 : s.getMem 0x2cc0#64 = saltLo salt)
    (h1 : s.getMem 0x2cc8#64 = saltHi salt)
    (h2 : s.getMem 0x2cd0#64 = BitVec.ofNat 64 (saltTop1 salt)) :
    ∃ t, Steps verifyImage s 10 10 t ∧ t.pc = verify_pc_hash_message ∧
      t.getReg .x1 = 0x1080#64 ∧ t.getReg .x10 = spill ∧
      t.getMem spill = saltLo salt ∧ t.getMem (spill + 8#64) = saltHi salt ∧
      t.getMem (spill + 16#64) = BitVec.ofNat 64 (saltTop1 salt) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside [spillRange] s t := by
  let t := prepareBlock.res.toState s
  have ho : prepareBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, prepareBlock.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, hsp, VerifyStart.stack]
  refine ⟨t, symRun_sound prepareBlock codeAt_verify_block_1058 s hpc ho, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x2 + 72#64 = spill
    rw [hsp]
  · simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval, hsp,
      VerifyStart.stack, spill] using h0
  · simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval, hsp,
      VerifyStart.stack, spill] using h1
  · simpa (config := {decide := true}) [t, prepareBlock.res, memEval, Addr.eval, E.eval, hsp,
      VerifyStart.stack, spill] using h2
  · exact SymState.regsPreserved (st := prepareBlock.res.st) rfl s _
  · apply SymState.memEqOutside
    simp only [prepareBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk a ha
    have hd := ha spillRange (by simp)
    rcases hk with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsp]; intro he; rw [he] at hd; exact hd.elim (by decide) (by decide))

private theorem call_gate (s : MachineState) (hpc : s.pc = 0x1080#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = verify_pc_hmsg_valid ∧ t.getReg .x1 = 0x1088#64 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ho : gateCall.res.obligs s := by simp [Result.obligs, gateCall.res, Oblig.all]
  exact ⟨gateCall.res.toState s, symRun_sound gateCall codeAt_verify_block_1080 s hpc ho, rfl, rfl,
    SymState.regsPreserved (st := gateCall.res.st) rfl s _,
    SymState.memEq_of_nil (st := gateCall.res.st) rfl s _⟩

private theorem rodataFrame {s t : MachineState} (hr : RodataAt verifyImage s)
    (hm : MemEqOutside workRanges s t) : RodataAt verifyImage t := by
  intro i hi
  rw [← hr i hi]
  unfold MachineState.getByte
  rw [hm]
  intro range hRange
  have hil : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hi
  have haddr : (alignToDword (BitVec.ofNat 64 (dataBase verifyImage + i))).toNat =
      0xfdef90 + i - (0xfdef90 + i) % 8 := by
    rw [alignToDword_toNat, dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
  have hbottom : 0xfdef90 ≤ (alignToDword (BitVec.ofNat 64 (dataBase verifyImage + i))).toNat := by
    rw [haddr]; omega
  simp only [workRanges, List.mem_cons, List.not_mem_nil, or_false] at hRange
  rcases hRange with rfl | rfl | rfl <;> exact Or.inr (le_trans (by decide) hbottom)

/-- After successful decoding, hash the recovered salt and run the message gate. -/
theorem run (s : MachineState) (salt : Salt) (msg : Message) (hpc : s.pc = 0x1058#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) (hro : RodataAt verifyImage s)
    (hs0 : s.getMem 0x2cc0#64 = saltLo salt)
    (hs1 : s.getMem 0x2cc8#64 = saltHi salt)
    (hs2 : s.getMem 0x2cd0#64 = BitVec.ofNat 64 (saltTop1 salt))
    (hm0 : s.getMem 48#64 = msg.extractLsb' 0 64)
    (hm1 : s.getMem 56#64 = msg.extractLsb' 64 64)
    (hm2 : s.getMem 64#64 = msg.extractLsb' 128 64)
    (hm3 : s.getMem 72#64 = msg.extractLsb' 192 64) :
    SimRun verifyImage s (qQuery (reqHMsgFolded salt msg)) 52 (fun t a c =>
      t.pc = 0x1088#64 ∧ t.getReg .x10 = (if hmsgValid a then 1#64 else 0#64) ∧
      AnswerAt t a ∧ RegsPreserved clobbers s t ∧ MemEqOutside workRanges s t ∧
      c.cycles ≤ 181 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨u, hsteps, huPc, huRa, huSalt, h0, h1, h2, huReg, huMem⟩ := prepare s salt hpc hsp hs0 hs1 hs2
  have hv := FoldedHash.hash_message FoldedHash.verify_code u spill salt msg huPc huSalt
    (by decide) (by decide) (by decide) h0 h1 h2
    ((huMem _ (by decide)).trans hm0) ((huMem _ (by decide)).trans hm1)
    ((huMem _ (by decide)).trans hm2) ((huMem _ (by decide)).trans hm3)
  refine (SimRun.steps_then hsteps hv).then_steps_var (M := 19) ?_
  rintro t a c ⟨_, ⟨htPc, ha0, ha1, ha2, ha3, htRegs, htMem, rfl⟩, _, rfl⟩ _
  have htRa := (htRegs .x1 (by decide)).trans huRa
  let v := t.setPC (t.getReg .x1 &&& ~~~1#64)
  have hret := Steps.of_ret codeAt_verify_block_1abc 0 rfl t htPc
  have hvPc : v.pc = 0x1080#64 := by
    change t.getReg .x1 &&& ~~~1#64 = _
    rw [htRa]; rfl
  obtain ⟨w, hvw, hwPc, hwRa, hwReg, hwMem⟩ := call_gate v hvPc
  have hsm : MemEqOutside workRanges s w := by
    intro addr haddr
    rw [hwMem, show v.getMem addr = t.getMem addr from rfl, (huMem.append htMem) addr haddr]
  have hwAnswer (addr : Word) : w.getMem addr = t.getMem addr := hwMem addr
  obtain ⟨k, out, hk, hst, hgate, hoPc, ha⟩ := VerifyHMsgGate.verify w a hwPc (rodataFrame hro hsm)
    ((hwAnswer _).trans ha0) ((hwAnswer _).trans ha2) ((hwAnswer _).trans ha3)
  have hoFrame : MemEqOutside workRanges s out := fun addr hj => (hgate.2 addr).trans (hsm addr hj)
  have hoA : AnswerAt out a := by
    have hword (addr : Word) : out.getMem addr = t.getMem addr := (hgate.2 addr).trans (hwAnswer addr)
    exact ⟨(hword _).trans ha0, (hword _).trans ha1, (hword _).trans ha2, (hword _).trans ha3⟩
  refine ⟨3 + k, 3 + k, out, by omega, ?_, ?_, ha, hoA, ?_, hoFrame, ?_, rfl, rfl⟩
  · exact ((hret.trans hvw).trans hst).of_eq (by omega) (by omega)
  · rw [hoPc, hwRa]; rfl
  · intro r hr
    have hg := hgate.1 r (fun h => hr (ShrincsGolfCandidate.F139_2846.Machine.CommonSub.reg_mem_of_subset (by decide) h))
    have hw := hwReg r (fun h => hr (ShrincsGolfCandidate.F139_2846.Machine.CommonSub.reg_mem_of_subset (by decide) h))
    have ht := htRegs r (fun h => hr (ShrincsGolfCandidate.F139_2846.Machine.CommonSub.reg_mem_of_subset (by decide) h))
    exact hg.trans (hw.trans (ht.trans (huReg r hr)))
  · simp only [ExecCost.add]; omega

/-- Consume the message answer and either enter H_MSG decoding or reach
    the rejection HALT. -/
theorem checked (s : MachineState) (salt : Salt) (msg : Message) (hpc : s.pc = 0x1058#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) (hro : RodataAt verifyImage s)
    (hcode : s.getReg .x22 = 1#64) (hret : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hs0 : s.getMem 0x2cc0#64 = saltLo salt)
    (hs1 : s.getMem 0x2cc8#64 = saltHi salt)
    (hs2 : s.getMem 0x2cd0#64 = BitVec.ofNat 64 (saltTop1 salt))
    (hm0 : s.getMem 48#64 = msg.extractLsb' 0 64)
    (hm1 : s.getMem 56#64 = msg.extractLsb' 64 64)
    (hm2 : s.getMem 64#64 = msg.extractLsb' 128 64)
    (hm3 : s.getMem 72#64 = msg.extractLsb' 192 64) :
    SimRun verifyImage s (qQuery (reqHMsgFolded salt msg)) 70 (fun t a c =>
      c.cycles ≤ 199 ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      if hmsgValid a then
        t.pc = 0x108c#64 ∧ AnswerAt t a ∧ RegsPreserved clobbers s t ∧ MemEqOutside workRanges s t
      else
        fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64) := by
  refine (run s salt msg hpc hsp hro hs0 hs1 hs2 hm0 hm1 hm2 hm3).then_steps_var (M := 18) ?_
  rintro t a c ⟨htPc, htCode, htAns, htReg, htMem, htCyc, hb, hc⟩ _
  by_cases hv : hmsgValid a = true
  · have hn : t.getReg .x10 ≠ 0#64 := by rw [htCode, if_pos hv]; decide
    obtain ⟨u, htu, huPc, huReg, huMem⟩ := VerifyFinish.afterGate t htPc
    rw [if_neg hn] at huPc
    refine ⟨1, 1, u, by decide, htu, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add]; omega
    · simpa only [ExecCost.add, Nat.add_zero] using hb
    · simpa only [ExecCost.add, Nat.add_zero] using hc
    · rw [if_pos hv]
      exact ⟨huPc, by simpa only [AnswerAt, MachineState.getMem, huMem] using htAns,
        fun r hr => by simpa only [MachineState.getReg, huReg] using htReg r hr,
        fun addr haddr => by simpa only [MachineState.getMem, huMem] using htMem addr haddr⟩
  · have hz : t.getReg .x10 = 0#64 := by rw [htCode, if_neg hv]
    have htSp := (htReg .x2 (by decide)).trans hsp
    have htFlag := (htReg .x22 (by decide)).trans hcode
    have htSaved := (htMem (VerifyStart.stack + 264#64) (by decide)).trans hret
    obtain ⟨u, htu, huFetch, hu0, huCode⟩ := VerifyFinish.rejectGate t htPc hz htSp htFlag htSaved
    refine ⟨18, 18, u, le_rfl, htu, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add]; omega
    · simpa only [ExecCost.add, Nat.add_zero] using hb
    · simpa only [ExecCost.add, Nat.add_zero] using hc
    · rw [if_neg hv]
      exact ⟨huFetch, hu0, huCode⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyMessage
