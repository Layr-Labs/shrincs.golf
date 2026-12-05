import ShrincsGolfCandidate.Bgs4.Machine.SignMemo

/-!
# `S = 2,899 B` signer: the `H_msg` trial loop of `_start` (`SignHMsg.lean`)

`signCode[32..74)` (`0x1084..0x112c`):

- `sign_hmsg_setup` (word 33): `HBUF[24..64) ← msg, 0`, `s2 = HBUF`, `s4 = T_FTS = 2^27`, `bnez t3, next`;
- `sign_hmsg_loop` (word 45): `HBUF[0..24) ← 3, R_lo, R_hi`, `ecall` (`H_msg` → `DIG = 0x1240`), `call memo_hmsg`,
  `bnez a0, sign_hmsg_ok`;
- `sign_hmsg_next` (word 57): `R ← R + 1 mod 2^97` (`addModR`), `s3 ← s3 + 1`, `blt s3, s4, sign_hmsg_loop`;
- `sign_fail` (word 64): halt `1`;
- `sign_reject` (word 67): reload `R`, `i` from `RSTATE`, `t3 = 1`, `j sign_hmsg_setup`.

Everything here is independent of how the trial loop is bounded overall.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHMsg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 0. A `SimRun` continuation with a data-dependent number of steps -/

theorem SimRun.then_steps_var {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ Steps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s ideal (m + M) Q := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) hq (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

/-! ### 1. Code slices of `_start` -/

/-- `signCode[i, i + n)`. -/
def sb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block hSymLoop := symRun {} (sb 76 9) 0x1000#64 14
shrincs_block hSymBr := symRun {} (sb 87 1) 0x1000#64 4
shrincs_block hSymCnt := symRun {} (sb 93 2) 0x1000#64 6
shrincs_block hSymFail := symRun {} (sb 95 2) 0x1000#64 6
shrincs_block hSymRej := symRun {} (sb 98 8) 0x1000#64 12
shrincs_block hSymSetup := symRun {} (sb 64 12) 0x1000#64 16

theorem hIndepLoop : allPcIndep (sb 76 9) = true := rfl
theorem hIndepBr : allPcIndep (sb 87 1) = true := rfl
theorem hIndepCnt : allPcIndep (sb 93 2) = true := rfl
theorem hIndepFail : allPcIndep (sb 95 2) = true := rfl
theorem hIndepRej : allPcIndep (sb 98 8) = true := rfl
theorem hIndepSetup : allPcIndep (sb 64 12) = true := rfl

theorem hPresLoop : regFilePreserved [.x5, .x10, .x11, .x12] hSymLoop.res.st.regs = true := rfl
theorem hPresBr : regFilePreserved [] hSymBr.res.st.regs = true := rfl
theorem hPresCnt : regFilePreserved [.x19] hSymCnt.res.st.regs = true := rfl
theorem hPresFail : regFilePreserved [.x5, .x10] hSymFail.res.st.regs = true := rfl
theorem hPresRej : regFilePreserved [.x6, .x8, .x9, .x19, .x21, .x28] hSymRej.res.st.regs = true := rfl
theorem hPresSetup : regFilePreserved [.x7, .x18, .x20] hSymSetup.res.st.regs = true := rfl

theorem hMemNilBr : hSymBr.res.st.mem = [] := rfl
theorem hMemNilCnt : hSymCnt.res.st.mem = [] := rfl
theorem hMemNilFail : hSymFail.res.st.mem = [] := rfl
theorem hMemNilRej : hSymRej.res.st.mem = [] := rfl

theorem codeAt_loop : CodeAt signImage 0x1130#64 (sb 76 9) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_ecall : CodeAt signImage 0x1154#64 (sb 85 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_call : CodeAt signImage 0x1158#64 (sb 86 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_br : CodeAt signImage 0x115c#64 (sb 87 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_addModR : CodeAt signImage 0x1160#64 addModRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_cnt : CodeAt signImage 0x1174#64 (sb 93 2) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fail : CodeAt signImage 0x117c#64 (sb 95 2) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_halt : CodeAt signImage 0x1184#64 (sb 97 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_rej : CodeAt signImage 0x1188#64 (sb 98 8) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_setup : CodeAt signImage 0x1100#64 (sb 64 12) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_loop : AutoLayout.SG_PC_sign_hmsg_loop = 0x1130#64 := rfl
theorem pc_next : AutoLayout.SG_PC_sign_hmsg_next = 0x1160#64 := rfl
theorem pc_ok : AutoLayout.SG_PC_sign_hmsg_ok = 0x11a8#64 := rfl
theorem pc_fail : AutoLayout.SG_PC_sign_fail = 0x117c#64 := rfl
theorem pc_reject : AutoLayout.SG_PC_sign_reject = 0x1188#64 := rfl
theorem pc_setup : AutoLayout.SG_PC_sign_hmsg_setup = 0x1100#64 := rfl

/-! ### 2. Loop invariants -/

/-- `(s0, s1) = (x8, x9)` hold the 97-bit randomizer `r` as `lo + 2^64 hi`. -/
def RRegs (s : MachineState) (r : RVal) : Prop :=
  ∃ lo hi, lo < 2 ^ 64 ∧ hi < 2 ^ 30 ∧ rPair lo hi = r.toNat ∧
    s.getReg .x8 = BitVec.ofNat 64 lo ∧ s.getReg .x9 = BitVec.ofNat 64 hi

/-- `HBUF[24..64)` holds the message words and a zero word (`H_msg` words `w3..w7`). -/
def HBufMsg (s : MachineState) (msg : Message) : Prop :=
  s.getMem 0x1018#64 = msg.extractLsb' 0 64 ∧ s.getMem 0x1020#64 = msg.extractLsb' 64 64 ∧
  s.getMem 0x1028#64 = msg.extractLsb' 128 64 ∧ s.getMem 0x1030#64 = msg.extractLsb' 192 64 ∧
  s.getMem 0x1038#64 = 0#64

/-- The message input buffer (`LAYOUT_MSG = 48`). -/
def MsgAt (s : MachineState) (msg : Message) : Prop :=
  s.getMem 48#64 = msg.extractLsb' 0 64 ∧ s.getMem 56#64 = msg.extractLsb' 64 64 ∧
  s.getMem 64#64 = msg.extractLsb' 128 64 ∧ s.getMem 72#64 = msg.extractLsb' 192 64

/-- `RSTATE = 0x2b00` holds the trial's randomizer (`lo, hi, top = 0`) and index `i`. -/
def RStateAt (s : MachineState) (r : RVal) (i : Nat) : Prop :=
  ∃ lo hi, lo < 2 ^ 64 ∧ hi < 2 ^ 30 ∧ rPair lo hi = r.toNat ∧
    s.getMem 0x2b00#64 = BitVec.ofNat 64 lo ∧ s.getMem 0x2b08#64 = BitVec.ofNat 64 hi ∧
    s.getMem 0x2b18#64 = BitVec.ofNat 64 i

/-- The `H_msg` digest `ans` is at `DIG = 0x1240`. -/
def DigAt (s : MachineState) (ans : BitVec 256) : Prop :=
  s.getMem ADDR_DIG = hMsgW0 ans ∧ s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans ∧
  s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans ∧ s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans

/-- Accepted by `decodeHMsgTarget (l3CarryFn l3Cache)` and not memo-skipped. -/
def trialAccept (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) : Prop :=
  memoAccept l3Cache m ans

instance (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) : Decidable (trialAccept l3Cache m ans) := by
  unfold trialAccept; infer_instance

theorem trialAccept_iff (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) :
    trialAccept l3Cache m ans ↔
      ∃ gd, decodeHMsgTarget (l3CarryFn l3Cache) ans = some gd ∧ memoSkip m gd.pos.toNat = false :=
  memoAccept_iff l3Cache m ans

/-! ### 3. One `H_msg` trial (`sign_hmsg_loop` → `sign_hmsg_ok` / `sign_hmsg_next`) -/

def trialClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x29, .x30]
def trialMem : List (Nat × Nat) := [(0x1000, 0x1018), (0x1240, 0x1260), (0x1388, 0x1390)]

/-- Steps/cycles of one trial (`9` loop + `1` ecall + `1` call + `≤ 79/88` memo + `1` branch). -/
def TRIAL_STEPS : Nat := 91
def TRIAL_CYCLES : Nat := 100

theorem hmsgTrial_spec (r : RVal) (msg : Message) (l3Cache : MerkleTree) (m : MemoPR) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_loop) (hx18 : s.getReg .x18 = 0x1000#64)
    (hr : RRegs s r) (hbuf : HBufMsg s msg) (htc : TargetCarryAt s l3Cache) (hmemo : MemoAt s m)
    (hsp : s.getReg .x2 = SEL_BASE) (hsel : SelTableAt s) :
    SimRun signImage s (hQuery (wireHMsg r msg)) TRIAL_STEPS
      (fun t ans c =>
        (if trialAccept l3Cache m ans then t.pc = AutoLayout.SG_PC_sign_hmsg_ok
          else t.pc = AutoLayout.SG_PC_sign_hmsg_next) ∧
        DigAt t ans ∧
        (trialAccept l3Cache m ans → t.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat) ∧
        RegsPreserved trialClob s t ∧ MemEqOutside trialMem s t ∧
        c.steps ≤ TRIAL_STEPS ∧ c.cycles ≤ TRIAL_CYCLES + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨hr0, hr1⟩ := rPair_hmsg r lo hi hrp.symm hlo hhi
  obtain ⟨hb3, hb4, hb5, hb6, hb7⟩ := hbuf
  -- 1. loop block (9 steps): `HBUF[0..24) ← 3, lo, hi`, `a0..a2 = HBUF, 64, DIG`
  have hobl : hSymLoop.res.obligs s := by
    simp only [Result.obligs, hSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18]
    decide
  have hst1 := symRun_reloc hSymLoop hIndepLoop codeAt_loop s hpc hobl
  set s1 := hSymLoop.res.st.toState s (hSymLoop.res.pc.eval s + (0x1130#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1154#64 := by simp only [s1, SymState.toState_pc, hSymLoop.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved hPresLoop s _
  have hmem1 : MemEqOutside [(0x1000, 0x1018)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1018) (by simp)
    simp only [hSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hx18]; intro heq; rw [heq] at h0; simp at h0)
  have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, hSymLoop.res, RegFile.get, E.eval]
  have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, hSymLoop.res, RegFile.get, E.eval, hx18, ADDR_HBUF]
  have hs1_x11 : s1.getReg .x11 = 64#64 := by simp [s1, hSymLoop.res, RegFile.get, E.eval]
  have hs1_x12 : s1.getReg .x12 = ADDR_DIG := by simp [s1, hSymLoop.res, RegFile.get, E.eval, ADDR_DIG]
  have hfE : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_ecall 0 _ rfl s1 (by rw [hpc1]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_DIG 1 hs1_x10 hs1_x11 hs1_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s1 = wireHMsg r msg := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, TAG_H_MSG]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hx8, hr0]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hx9, hr1]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hb3]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hb4]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hb5]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hb6]
    · simp [s1, hSymLoop.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hx18, hb7]
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  have hLoopSt : hSymLoop.res.steps = 9 := rfl
  have hLoopCy : hSymLoop.res.cycles = 9 := rfl
  rw [hLoopSt, hLoopCy] at hPreHash
  refine (SimRun.then_steps_var (M := 81) hPreHash ?_).conseq (by unfold TRIAL_STEPS; omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  -- 2. after the hash: `DIG ← ans`, `pc = 0x115c`
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x1158#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  have hdig2 : DigAt s2 ans := ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  -- 3. `call memo_hmsg`
  have hjal : Steps signImage s2 1 1 ((s2.setReg .x1 0x115c#64).setPC AutoLayout.SG_PC_memo_hmsg) :=
    Steps.of_jal_ra_code codeAt_call 0 0x1b1010ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; decide)
  set s3 := (s2.setReg .x1 0x115c#64).setPC AutoLayout.SG_PC_memo_hmsg
  have hs3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have htc3 : TargetCarryAt s3 l3Cache := by
    refine ⟨?_, ?_⟩
    · rw [hs3_mem, writeHash_getMem_ne s1 ans ADDR_TC0 (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide)
        (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide),
        hmem1 ADDR_TC0 (by intro r hr; simp at hr; subst hr; decide)]; exact htc.1
    · rw [hs3_mem, writeHash_getMem_ne s1 ans ADDR_TC1 (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide)
        (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide),
        hmem1 ADDR_TC1 (by intro r hr; simp at hr; subst hr; decide)]; exact htc.2
  have hmemo3 : MemoAt s3 m := by
    refine hmemo.of_getMem_eq fun a ha1 ha2 => ?_
    rw [hs3_mem, writeHash_getMem_ne s1 ans a, hmem1 a (fun r hr => by simp at hr; subst hr; right; omega)]
    all_goals (rw [hs1_x12]; intro heq; rw [heq] at ha1; simp [ADDR_DIG] at ha1)
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4, hx10_4, hpos4, hregs4, hmem4⟩ :=
    memoHMsg_spec ans l3Cache m s3 rfl (by rw [hs3_mem]; exact hdig2.1) (by rw [hs3_mem]; exact hdig2.2.1)
      (by rw [hs3_mem]; exact hdig2.2.2.1) (by rw [hs3_mem]; exact hdig2.2.2.2) htc3 hmemo3
      (by simp only [s3, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)]
          simp only [s2, writeHash_getReg]; rw [hregs1 .x2 (by decide), hsp])
      (hsel.of_getMem_eq fun a ha => by
        rw [hs3_mem, writeHash_getMem_ne s1 ans a, hmem1 a (fun r hr => by simp at hr; subst hr; right; unfold SEL_LO at ha; omega)]
        all_goals (rw [hs1_x12]; intro heq; rw [heq] at ha; revert ha; unfold SEL_LO; decide))
  have hpc4' : s4.pc = 0x115c#64 := by
    rw [hpc4]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 4. `bnez a0, sign_hmsg_ok`
  have hst5 := symRun_reloc hSymBr hIndepBr codeAt_br s4 hpc4' trivial
  set s5 := hSymBr.res.st.toState s4 (hSymBr.res.pc.eval s4 + (0x115c#64 - 0x1000#64))
  have hregs5 : RegsPreserved [] s4 s5 := SymState.regsPreserved hPresBr s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hMemNilBr s4 _
  have hqb : (wireHMsg r msg).blocks = 1 := rfl
  have hsubM : ∀ x ∈ memoHMsgClob, x ∈ trialClob := by decide
  have hsub1 : ∀ x ∈ [Reg.x5, .x10, .x11, .x12], x ∈ trialClob := by decide
  have hdigNe : ∀ a : Word, (∀ rng ∈ trialMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      a ≠ ADDR_DIG ∧ a ≠ ADDR_DIG + 8#64 ∧ a ≠ ADDR_DIG + 16#64 ∧ a ≠ ADDR_DIG + 24#64 := by
    intro a ha
    have h := ha (0x1240, 0x1260) (by simp [trialMem])
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> rw [heq] at h <;> simp [ADDR_DIG] at h
  refine ⟨1 + k4 + 1, 1 + c4 + 1, s5, by omega, Steps.of_eq (hjal.trans (hst4.trans hst5)) rfl rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx10 : s4.getReg .x10 = if trialAccept l3Cache m ans then 1#64 else 0#64 := by
      rw [hx10_4]; rfl
    by_cases hacc : trialAccept l3Cache m ans
    · rw [if_pos hacc]
      simp only [s5, SymState.toState_pc, hSymBr.res, E.eval, CmpOp.eval, hx10, hacc, ↓reduceIte]; decide
    · rw [if_neg hacc]
      simp only [s5, SymState.toState_pc, hSymBr.res, E.eval, CmpOp.eval, hx10, hacc, ↓reduceIte]; decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmem5, hmem4 ADDR_DIG (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide), hs3_mem]; exact hdig2.1
    · rw [hmem5, hmem4 (ADDR_DIG + 8#64) (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide), hs3_mem]; exact hdig2.2.1
    · rw [hmem5, hmem4 (ADDR_DIG + 16#64) (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide), hs3_mem]; exact hdig2.2.2.1
    · rw [hmem5, hmem4 (ADDR_DIG + 24#64) (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide), hs3_mem]; exact hdig2.2.2.2
  · intro hacc; rw [hmem5]; exact hpos4 hacc.1
  · intro rg hrg
    rw [hregs5 rg (by simp), hregs4 rg (fun h => hrg (hsubM _ h))]
    simp only [s3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 rg _ (fun h => hrg (by subst h; simp [trialClob])),
      writeHash_getReg, hregs1 rg (fun h => hrg (hsub1 _ h))]
  · intro a ha
    obtain ⟨h0, h8, h16, h24⟩ := hdigNe a ha
    rw [hmem5, hmem4 a (fun r hr => by simp [bgsCheckHMsgMem] at hr; subst hr; exact ha (0x1388, 0x1390) (by simp [trialMem])),
      hs3_mem, writeHash_getMem_ne s1 ans a (by rwa [hs1_x12]) (by rwa [hs1_x12])
      (by rwa [hs1_x12]) (by rwa [hs1_x12]), hmem1 a (fun r hr => by
      simp at hr; subst hr; exact ha (0x1000, 0x1018) (by simp [trialMem]))]
  · simp only [ExecCost.add, hqb]
    unfold TRIAL_STEPS TRIAL_CYCLES ORACLE_QUERY_RISCV_CYCLES
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> trivial

/-! ### 4. `sign_hmsg_next`, `sign_fail`, `sign_reject` -/

theorem hmsgNext_spec (r0 : RVal) (i : Nat) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_next) (hr : RRegs s (rAt r0 i))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) (hx20 : s.getReg .x20 = BitVec.ofNat 64 M_FTS)
    (hi : i < M_FTS) :
    ∃ t, Steps signImage s 7 7 t ∧ RRegs t (rAt r0 (i + 1)) ∧
      t.getReg .x19 = BitVec.ofNat 64 (i + 1) ∧
      (if i + 1 < M_FTS then t.pc = AutoLayout.SG_PC_sign_hmsg_loop else t.pc = AutoLayout.SG_PC_sign_fail) ∧
      RegsPreserved [.x5, .x8, .x9, .x19] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨lo, hi', hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨t1, lo', hi'', hst1, hpc1, hx8', hx9', hlo', hhi', hrp', hregs1, hmem1⟩ :=
    addModR_spec codeAt_addModR s (by rw [hpc]; rfl) lo hi' hlo hhi hx8 hx9
  have hpc1' : t1.pc = 0x1174#64 := by rw [hpc1]; decide
  have hst2 := symRun_reloc hSymCnt hIndepCnt codeAt_cnt t1 hpc1' trivial
  set t2 := hSymCnt.res.st.toState t1 (hSymCnt.res.pc.eval t1 + (0x1174#64 - 0x1000#64))
  have hregs2 : RegsPreserved [.x19] t1 t2 := SymState.regsPreserved hPresCnt t1 _
  have hmem2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hMemNilCnt t1 _
  have ht1_x19 : t1.getReg .x19 = BitVec.ofNat 64 i := (hregs1 .x19 (by decide)).trans hx19
  have ht1_x20 : t1.getReg .x20 = BitVec.ofNat 64 M_FTS := (hregs1 .x20 (by decide)).trans hx20
  have hMF : M_FTS = 33554432 := rfl
  have hx19' : t2.getReg .x19 = BitVec.ofNat 64 (i + 1) := by
    simp [t2, hSymCnt.res, RegFile.get, E.eval, BinOp.eval, ht1_x19, bv_ofNat_add]
  refine ⟨t2, Steps.of_eq (hst1.trans hst2) rfl rfl,
    ⟨lo', hi'', hlo', hhi', addModR_rAt r0 i lo hi' lo' hi'' hrp hrp',
      (hregs2 .x8 (by decide)).trans hx8', (hregs2 .x9 (by decide)).trans hx9'⟩, hx19', ?_, ?_, ?_⟩
  · have hslt : BitVec.slt (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 M_FTS) = decide (i + 1 < M_FTS) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact bv_ofNat_slt (by rw [hMF] at hi; omega) (by rw [hMF]; decide)
    by_cases hlt : i + 1 < M_FTS
    · rw [if_pos hlt]
      simp only [t2, SymState.toState_pc, hSymCnt.res, E.eval, BinOp.eval, CmpOp.eval, ht1_x19, ht1_x20, hslt,
        hlt, decide_true, ↓reduceIte]
      decide
    · rw [if_neg hlt]
      simp only [t2, SymState.toState_pc, hSymCnt.res, E.eval, BinOp.eval, CmpOp.eval, ht1_x19, ht1_x20, hslt,
        hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      decide
  · exact hregs1.trans hregs2 (by decide) (by decide)
  · intro a; rw [hmem2, hmem1]

/-- `sign_fail`: `li t0, 1; li a0, 1; ecall` (halt with failure). -/
theorem signFail_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_sign_fail) :
    ∃ t, Steps signImage s 2 2 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  have hst := symRun_reloc hSymFail hIndepFail codeAt_fail s (by rw [hpc]; rfl) trivial
  refine ⟨_, hst, ?_, by simp [hSymFail.res, RegFile.get, E.eval], by simp [hSymFail.res, RegFile.get, E.eval]⟩
  rw [CodeAt.fetch_at codeAt_halt 0 _ rfl _ (by simp only [SymState.toState_pc, hSymFail.res, E.eval]; decide),
    decode_ecall]

/-- `sign_reject` + `sign_hmsg_setup` (`t3 = 1`): resume the trial loop at `sign_hmsg_next` with the stored
    randomizer and index, after rewriting the message words into `HBUF`. -/
theorem signReject_spec (r : RVal) (i : Nat) (msg : Message) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_sign_reject) (hrs : RStateAt s r i) (hmsg : MsgAt s msg) :
    ∃ t, Steps signImage s 20 20 t ∧ t.pc = AutoLayout.SG_PC_sign_hmsg_next ∧
      RRegs t r ∧ t.getReg .x19 = BitVec.ofNat 64 i ∧ t.getReg .x21 = s.getMem 0x2b10#64 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ HBufMsg t msg ∧
      RegsPreserved [.x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x28] s t ∧
      MemEqOutside [(0x1018, 0x1040)] s t := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hm0, hm8, hm24⟩ := hrs
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hmsg
  have hst1 := symRun_reloc hSymRej hIndepRej codeAt_rej s (by rw [hpc]; rfl) trivial
  set s1 := hSymRej.res.st.toState s (hSymRej.res.pc.eval s + (0x1188#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1100#64 := by simp only [s1, SymState.toState_pc, hSymRej.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x6, .x8, .x9, .x19, .x21, .x28] s s1 := SymState.regsPreserved hPresRej s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hMemNilRej s _
  have hs1_x8 : s1.getReg .x8 = BitVec.ofNat 64 lo := by simp [s1, hSymRej.res, RegFile.get, E.eval, hm0]
  have hs1_x9 : s1.getReg .x9 = BitVec.ofNat 64 hi := by simp [s1, hSymRej.res, RegFile.get, E.eval, hm8]
  have hs1_x19 : s1.getReg .x19 = BitVec.ofNat 64 i := by simp [s1, hSymRej.res, RegFile.get, E.eval, hm24]
  have hs1_x28 : s1.getReg .x28 = 1#64 := by simp [s1, hSymRej.res, RegFile.get, E.eval]
  have hst2 := symRun_reloc hSymSetup hIndepSetup codeAt_setup s1 hpc1 trivial
  set s2 := hSymSetup.res.st.toState s1 (hSymSetup.res.pc.eval s1 + (0x1100#64 - 0x1000#64))
  have hregs2 : RegsPreserved [.x7, .x18, .x20] s1 s2 := SymState.regsPreserved hPresSetup s1 _
  have hmem2 : MemEqOutside [(0x1018, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (0x1018, 0x1040) (by simp)
    simp only [hSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  refine ⟨s2, Steps.of_eq (hst1.trans hst2) rfl rfl, ?_, ⟨lo, hi, hlo, hhi, hrp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s2, SymState.toState_pc, hSymSetup.res, E.eval, CmpOp.eval, hs1_x28]; decide
  · rw [hregs2 .x8 (by decide), hs1_x8]
  · rw [hregs2 .x9 (by decide), hs1_x9]
  · rw [hregs2 .x19 (by decide), hs1_x19]
  · rw [hregs2 .x21 (by decide)]; simp [s1, hSymRej.res, RegFile.get, E.eval]
  · simp [s2, hSymSetup.res, RegFile.get, E.eval]
  · simp [s2, hSymSetup.res, RegFile.get, E.eval]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s2, hSymSetup.res, memEval, Addr.eval, E.eval, hmem1, hg0, hg1, hg2, hg3]
  · exact hregs1.trans hregs2 (by decide) (by decide)
  · intro a ha; rw [hmem2 a ha, hmem1]

end ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
