import ShrincsGolfCandidate.F139_2846.Machine.SignMessageCompare
import ShrincsGolfCandidate.F139_2846.Machine.SignFinish
import ShrincsGolfCandidate.F139_2846.Machine.WotsSignIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignMessageLoop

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
open ShrincsGolfCandidate.F139_2846.Machine.SignMessageTrial
open ShrincsGolfCandidate.F139_2846.Machine.SignMessageCompare

set_option maxRecDepth 8000

abbrev limit : Nat := FTS_MAX_CTR + 1
abbrev loopClobbers : List Reg := .x23 :: clobbers

structure LoopState (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt)
    (t₀ t₁ : Fin BGS_T_MSG) (i : Nat) : Prop where
  trial : Trial s sk msg base i
  targets : Targets s t₀ t₁
  pointer : s.getReg .x8 = 0x1180#64
  limitReg : s.getReg .x24 = BitVec.ofNat 64 limit

theorem LoopState.of_frame {s t : MachineState} {sk : SecretKey} {msg : Message} {base : Salt}
    {t₀ t₁ : Fin BGS_T_MSG} {i : Nat} (h : LoopState s sk msg base t₀ t₁ i)
    (hr : RegsPreserved clobbers s t) (hm : MemEqOutside ranges s t) :
    LoopState t sk msg base t₀ t₁ i :=
  ⟨h.trial.of_frame hr hm, h.targets.of_frame hr hm, (hr _ (by decide)).trans h.pointer,
    (hr _ (by decide)).trans h.limitReg⟩

shrincs_block countBlock := symRun {} sign_block_1198 0x1198#64 3
shrincs_block jumpBack := symRun {} sign_block_11a0 0x11a0#64 2

private theorem next (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt)
    (t₀ t₁ : Fin BGS_T_MSG) (i : Nat) (hi : i < limit) (hp : s.pc = 0x1198#64)
    (h : LoopState s sk msg base t₀ t₁ i) :
    ∃ k t, k ≤ 3 ∧ Steps signImage s k k t ∧
      t.pc = (if i + 1 = limit then 0x1568#64 else 0x1150#64) ∧
      LoopState t sk msg base t₀ t₁ (i + 1) ∧
      RegsPreserved loopClobbers s t ∧ t.mem = s.mem := by
  let u := countBlock.res.toState s
  have ho : countBlock.res.obligs s := by simp [Result.obligs, countBlock.res, Oblig.all]
  have hs := symRun_sound countBlock codeAt_sign_block_1198 s hp ho
  have hadd : s.getReg .x23 + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [h.trial.counter, bv_ofNat_add]
  have heq : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 limit ↔ i + 1 = limit := by
    have hlim : limit < 2 ^ 64 := by decide
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hlim] at hh
      exact hh
    · intro he; rw [he]
  have huPc : u.pc = if i + 1 = limit then 0x1568#64 else 0x11a0#64 := by
    simp only [u, countBlock.res, Result.toState, SymState.toState, E.eval, CmpOp.eval,
      BinOp.eval, beq_iff_eq, hadd, h.limitReg, heq]
  have huReg : RegsPreserved loopClobbers s u :=
    SymState.regsPreserved (st := countBlock.res.st) rfl s _
  have huSt : LoopState u sk msg base t₀ t₁ (i + 1) :=
    ⟨⟨h.trial.sp, h.trial.saltLow, h.trial.saltHigh, h.trial.saltBit, hadd,
        h.trial.inputs.of_mem rfl⟩,
      ⟨h.targets.address, h.targets.radix, h.targets.low, h.targets.high⟩, h.pointer, h.limitReg⟩
  by_cases hn : i + 1 = limit
  · rw [if_pos hn] at huPc ⊢
    exact ⟨2, u, by decide, hs, huPc, huSt, huReg, rfl⟩
  · rw [if_neg hn] at huPc ⊢
    have hoj : jumpBack.res.obligs u := by simp [Result.obligs, jumpBack.res, Oblig.all]
    let t := jumpBack.res.toState u
    have hj := symRun_sound jumpBack codeAt_sign_block_11a0 u huPc hoj
    have htReg : RegsPreserved loopClobbers u t :=
      SymState.regsPreserved (st := jumpBack.res.st) rfl u _
    have ht : LoopState t sk msg base t₀ t₁ (i + 1) :=
      ⟨⟨huSt.trial.sp, huSt.trial.saltLow, huSt.trial.saltHigh, huSt.trial.saltBit, huSt.trial.counter,
          huSt.trial.inputs.of_mem rfl⟩,
        ⟨huSt.targets.address, huSt.targets.radix, huSt.targets.low, huSt.targets.high⟩,
        huSt.pointer, huSt.limitReg⟩
    exact ⟨3, t, le_rfl, hs.trans hj, rfl, ht, huReg.trans htReg (fun _ x => x) (fun _ x => x), rfl⟩

structure Done (s t : MachineState) (base : Salt) (i n : Nat)
    (result : Option (Nat × BitVec 256)) (cost : ExecCost) : Prop where
  resultState : match result with
    | none => t.pc = 0x1568#64
    | some (j, a) => i ≤ j ∧ j < i + n ∧ t.pc = 0x11a4#64 ∧
        AnswerAt t a ∧ t.getReg .x25 = saltLo (foldSalt base j)
  regs : RegsPreserved loopClobbers s t
  mem : MemEqOutside ranges s t
  cycles : cost.cycles ≤ 193 * n
  blocks : cost.blocks = (result.map (fun x => x.1 + 1 - i)).getD n
  calls : cost.calls = cost.blocks

/-- Run the folded-message counter search with an exact query bill and a
    per-trial cycle bound, including the machine's exhaustion branch. -/
theorem search (sk : SecretKey) (msg : Message) (base : Salt) (t₀ t₁ : Fin BGS_T_MSG)
    (n i : Nat) (s : MachineState) (hlim : i + n = limit)
    (hpc : s.pc = (if n = 0 then 0x1568#64 else 0x1150#64))
    (hst : LoopState s sk msg base t₀ t₁ i) :
    SimRun signImage s (WotsSignIdeal.search base msg t₀ t₁ n i) (61 * n) (Done s · base i n · ·) := by
  induction n generalizing s i with
  | zero =>
    refine (SimRun.of_steps_val none (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by decide, rfl, rfl⟩
  | succ n ih =>
    have hp : s.pc = 0x1150#64 := hpc
    have hround := round s sk msg base i t₀ t₁ hp hst.trial hst.pointer hst.targets
    let tail := fun a : BitVec 256 =>
      if hmsgAcceptFor t₀ t₁ a then pure (some (i, a)) else WotsSignIdeal.search base msg t₀ t₁ n (i + 1)
    have hrun := hround.bind (ideal₂ := tail) (m₂ := 3 + 61 * n) (by
      intro t a c hc _
      by_cases good : hmsgAcceptFor t₀ t₁ a = true
      · rw [show tail a = pure (some (i, a)) by simp [tail, good]]
        refine (SimRun.of_steps_val (some (i, a)) (Steps.refl t)).conseq (by omega)
          (P₂ := fun u r cu => Done t u base i (n + 1) r (c.add cu)) ?_
        rintro u r cu ⟨rfl, rfl, rfl⟩ _
        exact ⟨⟨le_rfl, by omega, by simpa only [if_pos good] using hc.pc, hc.answer, hc.saltLow⟩,
          RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp only [ExecCost.add]; have := hc.cycles; omega,
          by simp [ExecCost.add, hc.blocks], by simp [ExecCost.add, hc.blocks, hc.calls]⟩
      · rw [show tail a = WotsSignIdeal.search base msg t₀ t₁ n (i + 1) by simp [tail, good]]
        have hreject : t.pc = 0x1198#64 := by simpa only [if_neg good] using hc.pc
        obtain ⟨k, u, hk, htu, huPc, huState, huReg, huMem⟩ :=
          next t sk msg base t₀ t₁ i (by omega) hreject (hst.of_frame hc.regs hc.mem)
        have hzero : (i + 1 = limit) ↔ n = 0 := by omega
        have hTail := ih (i + 1) u (by omega) (by simpa only [hzero] using huPc) huState
        refine (SimRun.steps_then htu hTail).conseq (by omega)
          (P₂ := fun out r cu => Done t out base i (n + 1) r (c.add cu)) ?_
        rintro out r cu ⟨c', hout, _, rfl⟩ _
        refine ⟨?_, huReg.trans hout.regs (fun _ x => x) (fun _ x => x),
          fun p hv => (hout.mem p hv).trans (by simp only [MachineState.getMem, huMem]),
          ?_, ?_, ?_⟩
        · cases r with
          | none => exact hout.resultState
          | some val =>
            obtain ⟨j, a⟩ := val
            obtain ⟨hj, hj', hpc, ha, hsalt⟩ := hout.resultState
            exact ⟨by omega, by omega, hpc, ha, hsalt⟩
        · simp only [ExecCost.add, Nat.zero_add]; have := hc.cycles; have := hout.cycles; omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hout.blocks]
          cases r with
          | none => simp [Nat.add_comm]
          | some val =>
            have hj := (show i + 1 ≤ val.1 from (by
              cases val
              exact hout.resultState.1))
            simp only [Option.map_some, Option.getD_some]
            omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hc.calls, hout.calls])
    refine hrun.conseq (by omega) ?_
    rintro t r c ⟨u, a, c₁, c₂, hc₁, _, hc₂, _, rfl⟩ _
    exact ⟨hc₂.resultState, (hc₁.regs.mono (by intro r h; exact List.mem_cons_of_mem _ h)).trans
      hc₂.regs (fun _ h => h) (fun _ h => h), hc₁.mem.trans hc₂.mem, hc₂.cycles, hc₂.blocks, hc₂.calls⟩


/-- Execute the whole folded-message search. Exhaustion reaches the HALT wrapper
    with failure code one. A hit stops at the instruction that saves the salt. -/
theorem search_from_zero (sk : SecretKey) (msg : Message) (base : Salt) (t₀ t₁ : Fin BGS_T_MSG)
    (s : MachineState) (hpc : s.pc = 0x1150#64)
    (hst : LoopState s sk msg base t₀ t₁ 0)
    (hfail : s.getReg .x9 = 1#64) (hret : s.getMem 0xfff718#64 = 0x1008#64) :
    SimRun signImage s (WotsSignIdeal.search base msg t₀ t₁ limit 0) (61 * limit + 16)
      (fun t r c => c.cycles ≤ 193 * limit + 16 ∧
        c.blocks = searchCalls limit (r.map (·.1)) ∧ c.calls = c.blocks ∧
        MemEqOutside ranges s t ∧
        match r with
        | none => t.pc = 0x1008#64 ∧ t.getReg .x10 = 1#64
        | some (i, a) => i < limit ∧ t.pc = 0x11a4#64 ∧ AnswerAt t a ∧
            t.getReg .x25 = saltLo (foldSalt base i) ∧ RegsPreserved loopClobbers s t) := by
  refine (search sk msg base t₀ t₁ limit 0 s (Nat.zero_add _) hpc hst).then_steps_var (M := 16) ?_
  intro t r c hc _
  cases r with
  | none =>
    have hsp := (hc.regs _ (by decide : Reg.x2 ∉ loopClobbers)).trans hst.trial.sp
    have huFail := (hc.regs _ (by decide : Reg.x9 ∉ loopClobbers)).trans hfail
    have huRet := (hc.mem 0xfff718#64 (by decide)).trans hret
    obtain ⟨u, hstep, hp, hcode, hmem⟩ := SignFinish.finish t 1#64 hc.resultState hsp huRet huFail
    refine ⟨16, 16, u, le_rfl, hstep, ⟨?_, ?_, ?_, ?_, hp, hcode⟩⟩
    · exact Nat.add_le_add_right hc.cycles _
    · simpa only [ExecCost.add, Nat.add_zero, searchCalls, Option.map_none, Option.getD_none] using hc.blocks
    · simpa only [ExecCost.add, Nat.add_zero] using hc.calls
    · intro a ha
      simpa only [MachineState.getMem, hmem] using hc.mem a ha
  | some val =>
    obtain ⟨i, a⟩ := val
    obtain ⟨_, hi, hp, hans, hsalt⟩ := hc.resultState
    refine ⟨0, 0, t, by decide, Steps.refl t, ⟨?_, ?_, ?_, hc.mem, ?_, hp, hans, hsalt, hc.regs⟩⟩
    · exact (Nat.le_of_eq (Nat.add_zero _)).trans (hc.cycles.trans (Nat.le_add_right ..))
    · simpa only [ExecCost.add, Nat.add_zero, searchCalls, Option.map_some, Option.getD_some,
        Nat.sub_zero] using hc.blocks
    · simpa only [ExecCost.add, Nat.add_zero] using hc.calls
    · simpa only [Nat.zero_add] using hi


shrincs_block saveSalt := symRun {} sign_block_11a4 0x11a4#64 8

/-- Save the accepted salt in its structured-signature slot, keeping the raw
    message answer available to the decoder. -/
theorem enter_decoder (s : MachineState) (salt : Salt) (a : BitVec 256)
    (hpc : s.pc = 0x11a4#64) (hsp : s.getReg .x2 = SignStart.stack)
    (hlo : s.getReg .x25 = saltLo salt) (hhi : s.getReg .x20 = saltHi salt)
    (hbit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 salt)) (ha : AnswerAt s a) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = sign_pc_decode_hmsg ∧ t.getReg .x1 = 0x11c0#64 ∧
      t.getReg .x10 = saltSlot ∧ AnswerAt t a ∧
      t.getMem 0x2cc0#64 = saltLo salt ∧ t.getMem 0x2cc8#64 = saltHi salt ∧
      t.getMem 0x2cd0#64 = BitVec.ofNat 64 (saltTop1 salt) ∧
      RegsPreserved [.x1, .x10, .x19] s t ∧ MemEqOutside [(0x2cc0, 0x2cd8)] s t := by
  let t := saveSalt.res.toState s
  have ho : saveSalt.res.obligs s := by simp [Result.obligs, saveSalt.res, Oblig.all]
  have frame : MemEqOutside [(0x2cc0, 0x2cd8)] s t := by
    apply SymState.memEqOutside
    simp only [saveSalt.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk p hp
    have hh := hp (0x2cc0, 0x2cd8) (by simp)
    rcases hk with rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro he; rw [he] at hh; exact hh.elim (by decide) (by decide))
  refine ⟨t, symRun_sound saveSalt codeAt_sign_block_11a4 s hpc ho, rfl, rfl, ?_, ?_, hlo, hhi, hbit,
    SymState.regsPreserved (st := saveSalt.res.st) rfl s _, frame⟩
  · change s.getReg .x2 + 112#64 = _
    rw [hsp]; rfl
  · exact ⟨(frame _ (by decide)).trans ha.1, (frame _ (by decide)).trans ha.2.1,
      (frame _ (by decide)).trans ha.2.2.1, (frame _ (by decide)).trans ha.2.2.2⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignMessageLoop
