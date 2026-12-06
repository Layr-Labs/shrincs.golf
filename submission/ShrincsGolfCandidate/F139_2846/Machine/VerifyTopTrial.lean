import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
import ShrincsGolfCandidate.F139_2846.Machine.VerifyMerge

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000

abbrev flag (b : Bool) : Word := if b then 1#64 else 0#64

def KeyAt (s : MachineState) (pk : PublicKey) : Prop :=
  s.getMem 32#64 = pk.extractLsb' 0 64 ∧ s.getMem 40#64 = pk.extractLsb' 64 64

abbrev queryRanges : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]

def sibling (n : Nat) : NodeM := nodeMOfNat (if n < M_A then n else 0)

def request (cur : NodeM) (n : Nat) (flip : Bool) : Query :=
  reqXmssNode 3 8 0 0#64 (if flip then sibling n else cur) (if flip then cur else sibling n)

def hit (n : Nat) (a : BitVec 256) (pk : PublicKey) : Bool :=
  decide (n < M_A) && decide (packNode16 (loNode a) = pk)

shrincs_block prepare := symRun {} verify_block_27a0 0x27a0#64 13
shrincs_block update := symRun {} verify_block_27d0 0x27d0#64 17

structure TrialAt (s : MachineState) (cur : NodeM) (n remaining : Nat)
    (flip accepted : Bool) : Prop where
  word0 : s.getReg .x24 = lo n
  word1 : s.getReg .x23 = hi n
  count : s.getReg .x22 = lo remaining
  acceptedReg : s.getReg .x18 = flag accepted
  cur0 : s.getReg .x9 = (packNodeM cur).1
  cur1 : s.getReg .x8 = (packNodeM cur).2
  side : s.getReg .x19 = flag flip
  header : s.getReg .x20 = w0XmssNode 3 8 0
  answerBase : s.getReg .x21 = 0x1000#64
  stride : s.getReg .x25 = lo BGS_T_MSG

private theorem maskSibling (n : Nat) (hn : n < 2 ^ 128) :
    let b := if (hi n >>> 56).ult 139#64 then 1#64 else 0#64
    b = flag (decide (n < M_A)) ∧
    (-b) &&& lo n = (packNodeM (sibling n)).1 ∧
    (-b) &&& hi n = (packNodeM (sibling n)).2 := by
  dsimp only
  rw [valid n hn]
  by_cases h : n < M_A
  · rw [sibling, if_pos h, node_words n h]
    simp only [h, decide_true, if_true, flag, BitVec.neg_one_eq_allOnes, BitVec.allOnes_and, and_self]
  · simp [sibling, h, show packNodeM (nodeMOfNat 0) = (0#64, 0#64) by rfl]

private theorem entered (s : MachineState) (cur : NodeM) (n remaining : Nat) (flip accepted : Bool)
    (hpc : s.pc = 0x27a0#64) (hn : n < 2 ^ 128) (hs : TrialAt s cur n remaining flip accepted) :
    let t := prepare.res.toState s
    Steps verifyImage s 12 12 t ∧ t.pc = verify_pc_merge_m ∧
      t.getReg .x1 = 0x27d0#64 ∧ t.getReg .x10 = w0XmssNode 3 8 0 ∧ t.getReg .x11 = 0#64 ∧
      t.getReg .x12 = (packNodeM cur).1 ∧ t.getReg .x13 = (packNodeM cur).2 ∧
      t.getReg .x14 = (packNodeM (sibling n)).1 ∧ t.getReg .x15 = (packNodeM (sibling n)).2 ∧
      t.getReg .x16 = flag flip ∧ t.getReg .x26 = flag (decide (n < M_A)) ∧
      TrialAt t cur n remaining flip accepted ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x26] s t ∧
      t.mem = s.mem := by
  obtain ⟨hb, h0, h1⟩ := maskSibling n hn
  let t := prepare.res.toState s
  refine ⟨symRun_sound prepare codeAt_verify_block_27a0 s hpc (by simp [prepare.res, Result.obligs, Oblig.all]),
    rfl, rfl, hs.header, rfl, hs.cur0, hs.cur1, ?_, ?_, hs.side, ?_, ?_, ?_, rfl⟩
  · change (0#64 - (if (s.getReg .x23 >>> 56).ult 139#64 then 1#64 else 0#64)) &&& s.getReg .x24 = _
    rw [hs.word1, hs.word0, BitVec.zero_sub]
    exact h0
  · change (0#64 - (if (s.getReg .x23 >>> 56).ult 139#64 then 1#64 else 0#64)) &&& s.getReg .x23 = _
    rw [hs.word1, BitVec.zero_sub]
    exact h1
  · change (if (s.getReg .x23 >>> 56).ult 139#64 then 1#64 else 0#64) = _
    rw [hs.word1]
    exact hb
  · exact ⟨hs.word0, hs.word1, hs.count, hs.acceptedReg, hs.cur0, hs.cur1, hs.side,
      hs.header, hs.answerBase, hs.stride⟩
  · exact SymState.regsPreserved (st := prepare.res.st) rfl s _

private theorem checked (s : MachineState) (cur : NodeM) (n remaining : Nat) (flip accepted : Bool)
    (a : BitVec 256) (pk : PublicKey)
    (hpc : s.pc = 0x27d0#64) (hanswer : AnswerAt s a) (hkey : KeyAt s pk)
    (hc : 0 < remaining) (hmax : remaining ≤ 12)
    (hs : TrialAt s cur n remaining flip accepted)
    (hv : s.getReg .x26 = flag (decide (n < M_A))) :
    let t := update.res.toState s
    Steps verifyImage s 16 16 t ∧
      t.pc = (if remaining = 1 then 0x2810#64 else 0x27a0#64) ∧
      TrialAt t cur (n + BGS_T_MSG) (remaining - 1) flip (accepted || hit n a pk) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x18, .x22, .x23, .x24] s t ∧ t.mem = s.mem := by
  let t := update.res.toState s
  have ho : update.res.obligs s := by
    simp [Result.obligs, update.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs.answerBase]
    decide
  obtain ⟨ha0, ha1, _, _⟩ := hanswer
  obtain ⟨hk0, hk1⟩ := hkey
  have hcnt : t.getReg .x22 = lo (remaining - 1) := by
    change BinOp.eval (.w .add) (s.getReg .x22) (-1#64) = _
    rw [hs.count]
    interval_cases remaining <;> rfl
  have hacc : t.getReg .x18 = flag (accepted || hit n a pk) := by
    change (update.res.toState s).getReg .x18 = _
    rw [Result.toState_getReg]
    simp only [update.res, RegFile.get, E.eval, BinOp.eval, hs.acceptedReg, hv, hs.answerBase]
    have hzero (x : Word) : x.ult 1#64 ↔ x = 0#64 := by
      rw [BitVec.ult_iff_toNat_lt]
      change x.toNat < 1 ↔ x = 0#64
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        change x.toNat = 0
        omega
      · rintro rfl
        decide
    simp only [hzero]
    change flag accepted ||| (flag (decide (n < M_A)) &&&
      (if ((s.getMem 0x1180#64 ^^^ s.getMem 32#64) |||
        (s.getMem 0x1188#64 ^^^ s.getMem 40#64)) = 0#64 then 1#64 else 0#64)) = _
    rw [ha0, ha1, hk0, hk1]
    simp only [compare_key]
    cases accepted <;> by_cases h1 : n < M_A <;>
      by_cases h2 : packNode16 (loNode a) = pk <;> simp [flag, hit, h1, h2]
  have hLo : t.getReg .x24 = lo (n + BGS_T_MSG) := by
    change s.getReg .x24 + s.getReg .x25 = _
    rw [hs.word0, hs.stride, lo_add]
  have hHi : t.getReg .x23 = hi (n + BGS_T_MSG) := by
    change s.getReg .x23 + lowCarry (s.getReg .x24) (s.getReg .x25) = _
    rw [hs.word1, hs.word0, hs.stride, hi_add _ _ (by decide)]
  refine ⟨symRun_sound update codeAt_verify_block_27d0 s hpc ho, ?_,
    ⟨hLo, hHi, hcnt, hacc, hs.cur0, hs.cur1, hs.side, hs.header, hs.answerBase, hs.stride⟩,
    SymState.regsPreserved (st := update.res.st) rfl s _, rfl⟩
  change (if t.getReg .x22 != 0#64 then 0x27a0#64 else 0x2810#64) = _
  rw [hcnt]
  interval_cases remaining <;> rfl

abbrev clobbers : List Reg :=
  [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x22, .x23, .x24, .x26]

theorem KeyAt.of_frame {s t : MachineState} {pk : PublicKey} (h : KeyAt s pk)
    (hf : MemEqOutside queryRanges s t) : KeyAt t pk :=
  ⟨(hf _ (by decide)).trans h.1, (hf _ (by decide)).trans h.2⟩

/-- A candidate always issues its merge query. Its range test selects the
    sibling representation and gates the acceptance bit after the query. -/
theorem run (s : MachineState) (cur : NodeM) (n remaining : Nat) (flip accepted : Bool)
    (pk : PublicKey) (hpc : s.pc = 0x27a0#64) (hn : n < 2 ^ 128)
    (hc : 0 < remaining) (hmax : remaining ≤ 12) (hs : TrialAt s cur n remaining flip accepted)
    (hkey : KeyAt s pk) :
    SimRun verifyImage s (qQuery (request cur n flip)) 48 (fun t a c =>
      t.pc = (if remaining = 1 then 0x2810#64 else 0x27a0#64) ∧
      TrialAt t cur (n + BGS_T_MSG) (remaining - 1) flip (accepted || hit n a pk) ∧
      KeyAt t pk ∧ RegsPreserved clobbers s t ∧ MemEqOutside queryRanges s t ∧ c.cycles ≤ 177) := by
  let u := prepare.res.toState s
  have hu := entered s cur n remaining flip accepted hpc hn hs
  change Steps verifyImage s 12 12 u ∧ _ at hu
  obtain ⟨hsu, huPc, huRa, huHeader, huTree, huC0, huC1, huS0, huS1, huSide, huValid, huTrial,
    huRegs, huMem⟩ := hu
  have hm := VerifyMerge.merge u (w0XmssNode 3 8 0) 0#64 cur (sibling n) flip huPc huHeader huTree
    huC0 huC1 huS0 huS1 huSide
  change SimRun verifyImage s (qQuery (VerifyMerge.mergeRequest (w0XmssNode 3 8 0) 0#64
    (if flip then sibling n else cur) (if flip then cur else sibling n))) _ _
  refine (SimRun.steps_then hsu hm).then_steps_var (M := 16) ?_
  rintro v a c ⟨c', ⟨hvPc, hvAns, hvRegs, hvFrame, rfl⟩, _, rfl⟩ _
  have huMemory : u.mem = s.mem := huMem
  have huKey : KeyAt u pk := by simpa only [KeyAt, MachineState.getMem, huMemory] using hkey
  have hvKey := huKey.of_frame hvFrame
  have hvTrial : TrialAt v cur n remaining flip accepted :=
    ⟨(hvRegs _ (by decide)).trans huTrial.word0, (hvRegs _ (by decide)).trans huTrial.word1,
      (hvRegs _ (by decide)).trans huTrial.count, (hvRegs _ (by decide)).trans huTrial.acceptedReg,
      (hvRegs _ (by decide)).trans huTrial.cur0, (hvRegs _ (by decide)).trans huTrial.cur1,
      (hvRegs _ (by decide)).trans huTrial.side, (hvRegs _ (by decide)).trans huTrial.header,
      (hvRegs _ (by decide)).trans huTrial.answerBase, (hvRegs _ (by decide)).trans huTrial.stride⟩
  have hvValid := (hvRegs .x26 (by decide)).trans huValid
  rw [huRa] at hvPc
  obtain ⟨hvt, htPc, htTrial, htRegs, htMem⟩ :=
    checked v cur n remaining flip accepted a pk hvPc hvAns hvKey hc hmax hvTrial hvValid
  refine ⟨16, 16, _, le_rfl, hvt, htPc, htTrial, ?_, ?_, ?_, ?_⟩
  · simpa only [KeyAt, MachineState.getMem, htMem] using hvKey
  · have hpre : RegsPreserved clobbers s v := huRegs.trans hvRegs
      (fun _ h => reg_mem_of_subset (by decide) h) (fun _ h => reg_mem_of_subset (by decide) h)
    exact hpre.trans htRegs (fun _ h => h) (fun _ h => reg_mem_of_subset (by decide) h)
  · intro p hp
    have he := hvFrame p hp
    simp only [MachineState.getMem, huMemory] at he
    simpa only [MachineState.getMem, htMem] using he
  · cases flip <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial
