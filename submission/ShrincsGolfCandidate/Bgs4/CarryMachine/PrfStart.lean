import ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PrfStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignHMsg
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree (Steps.of_jal_ra_code)

variable {cache : TopCache.Table}

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

open CarryMachine.SignStart
/-! ### 3. Entry prefix: `init_tables`, `bgs_build_dp`, `PRF_msg`, first `sign_hmsg_setup` -/

shrincs_block sSymPrf := symRun {} (sb 2 21) 0x1000#64 30
shrincs_block sSymPost := symRun {} (sb 24 9) 0x1000#64 14

theorem sIndepPrf : allPcIndep (sb 2 21) = true := rfl
theorem sIndepPost : allPcIndep (sb 24 9) = true := rfl
theorem sPresPrf : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sSymPrf.res.st.regs = true := rfl
theorem sPresPost : regFilePreserved [.x6, .x8, .x9, .x19, .x21, .x28] sSymPost.res.st.regs = true := rfl
theorem sMemNilPost : sSymPost.res.st.mem = [] := rfl

theorem codeAt_c0 : CodeAt signImage 0x1000#64 (sb 0 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c1 : CodeAt signImage 0x1004#64 (sb 1 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_prf : CodeAt signImage 0x1008#64 (sb 2 21) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_e23 : CodeAt signImage 0x105c#64 (sb 23 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_post : CodeAt signImage 0x1060#64 (sb 24 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem bv_ofNat_toNat_self (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem rAt_zero (r0 : RVal) : rAt r0 0 = r0 := by simp [rAt]

def PRF_STEPS : Nat := 43
def PRF_CYCLES : Nat := 42+ORACLE_QUERY_RISCV_CYCLES

theorem prf_spec (sk : SecretKey) (msg : Message) (s4 : MachineState)
    (hpc4' : s4.pc = 0x1008#64) (hstat4 : SignStatic cache sk msg s4)
    (hp0 : s4.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64)
    (hp8 : s4.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64)
    (hmemo4 : MemoAt s4 MemoPR.empty) (hcnt4 : s4.getMem 0x1D038#64 = 0#64) :
    SimRun signImage s4 (hQuery (wirePrfMsg (skPrfOf sk) msg)) PRF_STEPS
      (fun t ans c =>
        t.pc = Machine.AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic cache sk msg t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1D038#64 = 0#64 ∧ RRegs t (rAt (rOfAns ans) 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x18 = 0x1000#64 ∧
        t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
        c.steps ≤ PRF_STEPS ∧ c.cycles ≤ PRF_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  -- 3. `PRF_msg` block (21 steps) + `ecall`
  have hst5 := symRun_reloc sSymPrf sIndepPrf codeAt_prf s4 hpc4' trivial
  set s5 := sSymPrf.res.st.toState s4 (sSymPrf.res.pc.eval s4 + (0x1008#64 - 0x1000#64))
  have hpc5 : s5.pc = 0x105c#64 := by simp only [s5, SymState.toState_pc, sSymPrf.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s4 s5 := SymState.regsPreserved sPresPrf s4 _
  have hmem5 : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
    apply SymState.memEqOutside s4 _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1040) (by simp)
    simp only [sSymPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = 64#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfE : fetch signImage s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_e23 0 _ rfl s5 (by rw [hpc5]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 1 hs5_x10 hs5_x11 hs5_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hg0 := hstat4.msg.1
  have hg1 := hstat4.msg.2.1
  have hg2 := hstat4.msg.2.2.1
  have hg3 := hstat4.msg.2.2.2
  have hquery : hashInput s5 = wirePrfMsg (skPrfOf sk) msg := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 1 le_rfl hs5_x10 hs5_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG, hp0, hp8, hg0, hg1, hg2, hg3]
  have hPre : Steps signImage s4 21 21 s5 := hst5
  have hPreHash := SimRun.steps_then hPre (SimRun.of_hash hfE hs5_x5 hvalid hquery)
  refine (SimRun.then_steps_var (M := 21) hPreHash ?_).conseq (by unfold PRF_STEPS; omega)
    (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  -- 4. after the hash: `HOUT ← ans`; post block (9 steps) and `sign_hmsg_setup` (12 steps, `t3 = 0`)
  set s6 := writeHash s5 ans
  have hpc6 : s6.pc = 0x1060#64 := by rw [writeHash_pc, hpc5]; decide
  have hw := writeHash_getMem_words s5 ans
  rw [hs5_x12] at hw
  simp only [ADDR_HOUT] at hw
  have hst7 := symRun_reloc sSymPost sIndepPost codeAt_post s6 hpc6 trivial
  set s7 := sSymPost.res.st.toState s6 (sSymPost.res.pc.eval s6 + (0x1060#64 - 0x1000#64))
  have hpc7 : s7.pc = 0x1084#64 := by simp only [s7, SymState.toState_pc, sSymPost.res, E.eval]; decide
  have hregs7 : RegsPreserved [.x6, .x8, .x9, .x19, .x21, .x28] s6 s7 := SymState.regsPreserved sPresPost s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sMemNilPost s6 _
  have hs7_x8 : s7.getReg .x8 = ans.extractLsb' 0 64 := by
    have h0 : s6.getMem 4608#64 = ans.extractLsb' 0 64 := hw.1
    simp [s7, sSymPost.res, RegFile.get, E.eval, h0]
  have hs7_x9 : s7.getReg .x9 = (ans.extractLsb' 64 64 <<< 34) >>> 34 := by
    have h8 : s6.getMem 4616#64 = ans.extractLsb' 64 64 := hw.2.1
    simp [s7, sSymPost.res, RegFile.get, E.eval, BinOp.eval, h8]
  have hs7_x19 : s7.getReg .x19 = 0#64 := by simp [s7, sSymPost.res, RegFile.get, E.eval]
  have hs7_x28 : s7.getReg .x28 = 0#64 := by simp [s7, sSymPost.res, RegFile.get, E.eval]
  have hst8 := symRun_reloc hSymSetup hIndepSetup codeAt_setup s7 hpc7 trivial
  set s8 := hSymSetup.res.st.toState s7 (hSymSetup.res.pc.eval s7 + (0x1084#64 - 0x1000#64))
  have hregs8 : RegsPreserved [.x7, .x18, .x20] s7 s8 := SymState.regsPreserved hPresSetup s7 _
  have hmem8 : MemEqOutside [(0x1018, 0x1040)] s7 s8 := by
    apply SymState.memEqOutside s7 _
    intro kv hkv a ha
    have h0 := ha (0x1018, 0x1040) (by simp)
    simp only [hSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  -- memory from `s4` to `s8`
  have hm48 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s4 s8 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    have h2 := ha (0x1200, 0x1220) (by simp)
    rw [hmem8 a (fun r hr => by simp at hr; subst hr; simp at h1 ⊢; omega), hmem7,
      writeHash_getMem_ne s5 ans a, hmem5 a (fun r hr => by simp at hr; subst hr; exact h1)]
    all_goals (rw [hs5_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
  have hlow8 : ∀ a : Word, a.toNat < 0x1000 → s8.getMem a = s4.getMem a := fun a ha =>
    hm48 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; simp; omega))
  have hsp8 : s8.getReg .x2 = s4.getReg .x2 := by
    rw [hregs8 .x2 (by decide), hregs7 .x2 (by decide), writeHash_getReg, hregs5 .x2 (by decide)]
  obtain ⟨hrp, hhi⟩ := rPair_split ans
  refine ⟨21, 21, s8, le_rfl, Steps.of_eq (hst7.trans hst8) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s8, SymState.toState_pc, hSymSetup.res, E.eval, CmpOp.eval, hs7_x28]; decide
  · exact hstat4.of_memEqOutside hsp8 hm48 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  · exact hmemo4.of_getMem_eq fun a h1 h2 =>
      hm48 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; simp; omega))
  · rw [hm48 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide))]
    exact hcnt4
  · rw [rAt_zero]
    refine ⟨(ans.extractLsb' 0 64).toNat, ((ans.extractLsb' 64 64 <<< 34) >>> 34).toNat,
      (ans.extractLsb' 0 64).isLt, hhi, hrp.symm, ?_, ?_⟩
    · rw [hregs8 .x8 (by decide), hs7_x8, bv_ofNat_toNat_self]
    · rw [hregs8 .x9 (by decide), hs7_x9, bv_ofNat_toNat_self]
  · rw [hregs8 .x19 (by decide), hs7_x19]
  · simp [s8, hSymSetup.res, RegFile.get, E.eval]
  · (simp [s8, hSymSetup.res, RegFile.get, E.eval]) <;> rfl
  · rw [hregs8 .x21 (by decide)]; simp [s7, sSymPost.res, RegFile.get, E.eval]
  · have hm7 : ∀ a : Word, a.toNat < 0x1000 → s7.getMem a = s4.getMem a := fun a ha => by
      rw [hmem7, writeHash_getMem_ne s5 ans a, hmem5 a (fun r hr => by simp at hr; subst hr; left; simp; omega)]
      all_goals (rw [hs5_x12]; intro heq; rw [heq] at ha; simp [ADDR_HOUT] at ha)
    have e0 := (hm7 48#64 (by decide)).trans hg0
    have e1 := (hm7 56#64 (by decide)).trans hg1
    have e2 := (hm7 64#64 (by decide)).trans hg2
    have e3 := (hm7 72#64 (by decide)).trans hg3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s8, hSymSetup.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3]
  · have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
    simp only [ExecCost.add, hqb]
    unfold PRF_STEPS PRF_CYCLES ORACLE_QUERY_RISCV_CYCLES
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> trivial


end ShrincsGolfCandidate.Bgs4.CarryMachine.PrfStart
