import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0

/-!
# `M167_2832` Pack-Signature Regions 1–2 & Full Fields Composition (`SgPackSigFields.lean`)

Proves:
1. `ps_r1_loop_spec` (`pack_sig` insns `103..118`: 5 carry rems → bytes `2565..2630`).
2. `ps_r2_spec` (`pack_sig` insns `119..143`: `r` lo96 + `mid7` → `digs[9]` + `mid128` → bytes `2630..2658`).
3. `ps_fields_spec` (`pack_sig` insns `10..143`: combines `init_digs`, `r0c`, `r0m`, `r1`, `r2` into
   `SigBytesAt t p 2658` and `SmallDigsAt t p`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: `ps_r1_loop_spec` (`pack_sig` insns `103..118`, 5 iters)
    ============================================================================ -/

private def psR1Init : List (BitVec 32) := (CODE_pack_sig.drop 100).take 4
private def psR1Arg1 : List (BitVec 32) := (CODE_pack_sig.drop 104).take 3
private def psR1Arg2 : List (BitVec 32) := (CODE_pack_sig.drop 108).take 3
private def psR1Tail : List (BitVec 32) := (CODE_pack_sig.drop 112).take 4

shrincs_block psR1InitSym := symRun {} psR1Init 0x1000#64 6
shrincs_block psR1Arg1Sym := symRun {} psR1Arg1 0x1000#64 6
shrincs_block psR1Arg2Sym := symRun {} psR1Arg2 0x1000#64 6
shrincs_block psR1TailSym := symRun {} psR1Tail 0x1000#64 6

private theorem psIndepR1Init : allPcIndep psR1Init = true := rfl
private theorem psIndepR1Arg1 : allPcIndep psR1Arg1 = true := rfl
private theorem psIndepR1Arg2 : allPcIndep psR1Arg2 = true := rfl
private theorem psIndepR1Tail : allPcIndep psR1Tail = true := rfl

private theorem psPresR1Init : regFilePreserved [.x9, .x18, .x20] psR1InitSym.res.st.regs = true := rfl
private theorem psPresR1Arg1 : regFilePreserved [.x10, .x11, .x12] psR1Arg1Sym.res.st.regs = true := rfl
private theorem psPresR1Arg2 : regFilePreserved [.x10, .x11, .x12] psR1Arg2Sym.res.st.regs = true := rfl
private theorem psPresR1Tail : regFilePreserved [.x8, .x9, .x20] psR1TailSym.res.st.regs = true := rfl

private theorem psMemR1Init : psR1InitSym.res.st.mem = [] := rfl
private theorem psMemR1Arg1 : psR1Arg1Sym.res.st.mem = [] := rfl
private theorem psMemR1Arg2 : psR1Arg2Sym.res.st.mem = [] := rfl
private theorem psMemR1Tail : psR1TailSym.res.st.mem = [] := rfl

private theorem ps_r1_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (rem c : Nat), c + rem = 5 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x1a0#64 →
      ParsedSigInMem s p →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2565 + 13 * c) →
      s.getReg .x9 = BitVec.ofNat 64 c →
      s.getReg .x18 = 5#64 →
      s.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) →
      (Encodable p → SigBytesAt s p (2565 + 13 * c)) →
      ∃ st t, Steps image s st st t ∧ st ≤ 80 * rem ∧
        t.pc = SG_PC_pack_sig + 0x1d0#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2630 ∧
        t.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80 ∧
        RegsPreserved psR0mClob s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        (Encodable p → SigBytesAt t p 2630) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro c hcrem _ s hpc hpm h8 h9 h18 h20 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hcarN0 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)).toNat = 0x1090 + 16 * c := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
    have hcarN8 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) + 8#64).toNat = 0x1090 + 16 * c + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)).toNat = 0x50 + 2565 + 13 * c := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA1 := symRun_reloc psR1Arg1Sym psIndepR1Arg1 (CodeAt.sub hc.ps 104 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psR1Arg1Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h20, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hcarN0]; omega) (by rw [hcarN0]; omega))
    set s1 := psR1Arg1Sym.res.st.toState s (psR1Arg1Sym.res.pc.eval s + ((base + 0x1a0#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 107) := by
      rw [SymState.toState_pc]; dsimp only [psR1Arg1Sym.res, E.eval]; exact bv_reloc_off base 0x1a0#64 0x100c#64 0x1ac#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresR1Arg1 s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR1Arg1 s _
    obtain ⟨s2, hstS1, hs2pc, hs2pr1, hs2m1, hs2b1, hs2bo1⟩ :=
      ps_call_store_le_bytes hc 107 0x8e8ff0ef#32 0x1ff0e8#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)) (BitVec.ofNat 64 (p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64)) 8
        (by decide) (by decide) (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR1Arg1Sym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
        (by rw [SymState.toState_getReg]; dsimp only [psR1Arg1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]; exact (hpm.2.2.2.1 ⟨c, by unfold N_CARRY_TOTAL; omega⟩).1)
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2pm : ParsedSigInMem s2 p := hpm.of_memEqOutside hs2m
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    have hstA2 := symRun_reloc psR1Arg2Sym psIndepR1Arg2 (CodeAt.sub hc.ps 108 3 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, psR1Arg2Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [(hs2pr .x20 (by decide)).trans h20]; exact bgsAccessValid8 (by rw [hcarN8]; omega) (by rw [hcarN8]; omega))
    set s3 := psR1Arg2Sym.res.st.toState s2 (psR1Arg2Sym.res.pc.eval s2 + ((base + 0x1b0#64) - 0x1000#64))
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 111) := by
      rw [SymState.toState_pc]; dsimp only [psR1Arg2Sym.res, E.eval]; exact bv_reloc_off base 0x1b0#64 0x100c#64 0x1bc#64 (by decide)
    have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresR1Arg2 s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemR1Arg2 s2 _
    have hptr8 : 0x50#64 + BitVec.ofNat 64 (2565 + 13 * c) + 8#64 = 0x50#64 + BitVec.ofNat 64 (2565 + 13 * c + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptr8N : (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c + 8)).toNat = 0x50 + 2565 + 13 * c + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨s4, hstS2, hs4pc, hs4pr3, hs4m3, hs4b2, hs4bo2⟩ :=
      ps_call_store_le_bytes hc 111 0x8d8ff0ef#32 0x1ff0d8#21 rfl rfl (by decide) s3 hs3pc
        (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c + 8)) (BitVec.ofNat 64 (p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) 5
        (by decide) (by decide) (by rw [hptr8N]; omega) (by rw [hptr8N]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR1Arg2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs2pr .x8 (by decide)).trans h8, hptr8])
        (by rw [SymState.toState_getReg]; dsimp only [psR1Arg2Sym.res, RegFile.get, E.eval, Addr.eval]; rw [(hs2pr .x20 (by decide)).trans h20]; exact (hs2pm.2.2.2.1 ⟨c, by unfold N_CARRY_TOTAL; omega⟩).2)
        (by rw [SymState.toState_getReg]; rfl)
    have hs4pr : RegsPreserved callerClob s s4 := hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)))
    have hs4m : MemEqOutside [(0x50, 0xb60)] s s4 := hs2m.trans (fun a ha => (hs4m3 a ha).trans (hs3m2 a))
    have hs4sig : Encodable p → SigBytesAt s4 p (2565 + 13 * (c + 1)) := fun hp => by
      have hremLt : p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ < 2 ^ 128 := ps_carryRem_lt hp c (by omega)
      intro k hk
      by_cases hk1 : k < 2565 + 13 * c
      · rw [hs4bo2 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
          unfold MachineState.getByte; rw [hs3m2]
        rw [hs3b, hs2bo1 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig hp k hk1
      · by_cases hk2 : k < 2565 + 13 * c + 8
        · set b := k - (2565 + 13 * c)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hs4bo2 _ (fun b' hb' heq => by
            have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
          have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hs3m2]
          rw [hs3b, hkeq, hs2b1 b (by omega), show k = 2565 + 13 * c + b by omega]
          exact (encodeSig_byte_r1_lo p c b (by omega) (by omega)).symm
        · set b := k - (2565 + 13 * c + 8)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c + 8)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs4b2 b (by omega), show k = 2565 + 13 * c + 8 + b by omega]
          exact (encodeSig_byte_r1_hi p c b (by omega) (by omega) hremLt).symm
    have hstT := symRun_reloc psR1TailSym psIndepR1Tail (CodeAt.sub hc.ps 112 4 (by decide)) s4 hs4pc (by trivial)
    set s5 := psR1TailSym.res.st.toState s4 (psR1TailSym.res.pc.eval s4 + ((base + 0x1c0#64) - 0x1000#64))
    have hs5pr4 : RegsPreserved [.x8, .x9, .x20] s4 s5 := regsPreserved_of_sym psPresR1Tail s4 _
    have hs5pr : RegsPreserved psR0mClob s s5 := (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
    have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemR1Tail s4 _
    have hs5m : MemEqOutside [(0x50, 0xb60)] s s5 := fun a ha => (hs5m4 a).trans (hs4m a ha)
    have hs5_8 : s5.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2565 + 13 * (c + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psR1TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x8 (by decide)).trans h8, BitVec.add_assoc]
      exact congrArg (0x50#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 (c + 1) := by
      rw [SymState.toState_getReg]; dsimp only [psR1TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x9 (by decide)).trans h9]; exact bv_ofNat_add c 1
    have hs5_20 : s5.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (c + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psR1TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x20 (by decide)).trans h20, BitVec.add_assoc]
      exact congrArg (ADDR_CARRY_REM + ·) (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hs5sig : Encodable p → SigBytesAt s5 p (2565 + 13 * (c + 1)) := fun hp =>
      (hs4sig hp).of_memEqOutside (by omega) (rs := []) (fun a _ => hs5m4 a) (by simp)
    have hstStep := (((hstA1.trans hstS1).trans hstA2).trans hstS2).trans hstT
    cases rem' with
    | zero =>
      have hc4 : c = 4 := by omega
      have hs5pc : s5.pc = base + 0x1d0#64 := by
        rw [SymState.toState_pc]; dsimp only [psR1TailSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [(hs4pr .x9 (by decide)).trans h9, (hs4pr .x18 (by decide)).trans h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x1c0#64 0x1010#64 0x1d0#64 (by decide)
      exact ⟨_, s5, hstStep, by dsimp only [psR1Arg1Sym.res, psR1Arg2Sym.res, psR1TailSym.res]; omega,
        hs5pc, by rw [hs5_8, hc4], by rw [hs5_20, hc4], hs5pr, hs5m, fun hp => by simpa [hc4] using hs5sig hp⟩
    | succ rem'' =>
      have hs5pc : s5.pc = base + 0x1a0#64 := by
        rw [SymState.toState_pc]; dsimp only [psR1TailSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [(hs4pr .x9 (by decide)).trans h9, (hs4pr .x18 (by decide)).trans h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x1c0#64 0x0fe0#64 0x1a0#64 (by decide)
      have hs5pm : ParsedSigInMem s5 p := hpm.of_memEqOutside hs5m
        (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
        (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht20, htpr5, htm5, htsig⟩ :=
        ih (c + 1) (by omega) (by omega) s5 hs5pc hs5pm hs5_8 hs5_9
          ((hs5pr4 .x18 (by simp)).trans ((hs4pr .x18 (by decide)).trans h18)) hs5_20 hs5sig
      exact ⟨_, t, hstStep.trans hstR, by dsimp only [psR1Arg1Sym.res, psR1Arg2Sym.res, psR1TailSym.res]; omega,
        htpc, ht8, ht20, hs5pr.sgComp htpr5, hs5m.trans htm5, htsig⟩

theorem ps_r1_loop_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x190#64)
    (hpm : ParsedSigInMem s p)
    (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2565)
    (hsig : SigBytesAt s p 2565) :
    ∃ st t, Steps image s st st t ∧ st ≤ 420 ∧
      t.pc = SG_PC_pack_sig + 0x1d0#64 ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2630 ∧
      t.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80 ∧
      RegsPreserved psR0mClob s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (Encodable p → SigBytesAt t p 2630) := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psR1InitSym psIndepR1Init (CodeAt.sub hc.ps 100 4 (by decide)) s hpc (by trivial)
  set s1 := psR1InitSym.res.st.toState s (psR1InitSym.res.pc.eval s + ((base + 0x190#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x1a0#64 := by
    rw [SymState.toState_pc]; dsimp only [psR1InitSym.res, E.eval]; exact bv_reloc_off base 0x190#64 0x1010#64 0x1a0#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18, .x20] s s1 := regsPreserved_of_sym psPresR1Init s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR1Init s _
  obtain ⟨stL, t, hstL, hstLLe, htpc, ht8, ht20, htpr, htm, htsig⟩ :=
    ps_r1_loop hc p 5 0 rfl (by decide) s1 hs1pc
      (hpm.of_memEqOutside (rs := []) (fun a _ => hs1m a) (by simp) (by simp) (by simp) (by simp))
      ((hs1pr .x8 (by simp)).trans h8) rfl rfl rfl
      (fun _ => hsig.of_memEqOutside (by decide) (rs := []) (fun a _ => hs1m a) (by simp))
  exact ⟨_, t, hstI.trans hstL, by dsimp only [psR1InitSym.res]; omega, htpc, ht8, ht20,
    (hs1pr.sgWeaken (by decide)).sgComp htpr, fun a ha => (htm a ha).trans (hs1m a), htsig⟩

/-! ============================================================================
    SECTION 2: `ps_r2_spec` (`pack_sig` insns `119..143`)
    ============================================================================ -/

private def psR2A : List (BitVec 32) := (CODE_pack_sig.drop 116).take 3
private def psR2B : List (BitVec 32) := (CODE_pack_sig.drop 120).take 3
private def psR2C : List (BitVec 32) := (CODE_pack_sig.drop 124).take 9
private def psR2D : List (BitVec 32) := (CODE_pack_sig.drop 134).take 2
private def psR2E : List (BitVec 32) := (CODE_pack_sig.drop 137).take 1

shrincs_block psR2ASym := symRun {} psR2A 0x1000#64 8
shrincs_block psR2BSym := symRun {} psR2B 0x1000#64 6
shrincs_block psR2CSym := symRun {} psR2C 0x1000#64 12
shrincs_block psR2DSym := symRun {} psR2D 0x1000#64 6
shrincs_block psR2ESym := symRun {} psR2E 0x1000#64 4

private theorem psIndepR2A : allPcIndep psR2A = true := rfl
private theorem psIndepR2B : allPcIndep psR2B = true := rfl
private theorem psIndepR2C : allPcIndep psR2C = true := rfl
private theorem psIndepR2D : allPcIndep psR2D = true := rfl
private theorem psIndepR2E : allPcIndep psR2E = true := rfl

private theorem psPresR2A : regFilePreserved [.x10, .x11, .x12, .x20] psR2ASym.res.st.regs = true := rfl
private theorem psPresR2B : regFilePreserved [.x10, .x11, .x12] psR2BSym.res.st.regs = true := rfl
private theorem psPresR2C : regFilePreserved [.x5, .x10, .x11, .x12, .x21] psR2CSym.res.st.regs = true := rfl
private theorem psPresR2D : regFilePreserved [.x10, .x11, .x12] psR2DSym.res.st.regs = true := rfl
private theorem psPresR2E : regFilePreserved [.x8] psR2ESym.res.st.regs = true := rfl

private theorem psMemR2A : psR2ASym.res.st.mem = [] := rfl
private theorem psMemR2B : psR2BSym.res.st.mem = [] := rfl
private theorem psMemR2D : psR2DSym.res.st.mem = [] := rfl
private theorem psMemR2E : psR2ESym.res.st.mem = [] := rfl

theorem ps_r2_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x1d0#64)
    (hpm : ParsedSigInMem s p)
    (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2630)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS)
    (h20 : s.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80)
    (h22 : ∀ (k : Nat) (hk : k < 64), (s.getReg .x22).getLsbD k = (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120)
    (h23 : ∀ (k : Nat) (hk : k < 64), (s.getReg .x23).getLsbD k = (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120)
    (h21 : ∀ (k : Nat) (hk : k < 64), (s.getReg .x21).getLsbD k = if _ : k < 6 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false)
    (hsig : Encodable p → SigBytesAt s p 2630) :
    ∃ st t, Steps image s st st t ∧ st ≤ 160 ∧
      t.pc = SG_PC_pack_sig + 0x228#64 ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2657 ∧
      RegsPreserved (.x8 :: .x20 :: .x21 :: callerClob) s t ∧
      MemEqOutside [(0x50, 0xb60), (0x1a48, 0x1a58)] s t ∧
      (Encodable p → SigBytesAt t p 2657) ∧
      t.getMem (ADDR_SMALL_DIGS + 72#64) = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) ∧
      t.getMem (ADDR_SMALL_DIGS + 80#64) = BitVec.ofNat 64 ((smallDigitsOf p).getD 10 0) := by
  set base := SG_PC_pack_sig
  -- 1. r lo64 (8 B)
  have hstA := symRun_reloc psR2ASym psIndepR2A (CodeAt.sub hc.ps 116 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psR2ASym.res, Oblig.holds, Addr.eval, E.eval]; rw [h20]; decide)
  set s1 := psR2ASym.res.st.toState s (psR2ASym.res.pc.eval s + ((base + 0x1d0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 119) := by
    rw [SymState.toState_pc]; dsimp only [psR2ASym.res, E.eval]; exact bv_reloc_off base 0x1d0#64 0x100c#64 0x1dc#64 (by decide)
  have hs1pr : RegsPreserved [.x10, .x11, .x12, .x20] s s1 := regsPreserved_of_sym psPresR2A s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR2A s _
  have hs1_20 : s1.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80 := by rw [SymState.toState_getReg]; exact h20
  obtain ⟨s2, hstS1, hs2pc, hs2pr1, hs2m1, hs2b1, hs2bo1⟩ :=
    ps_call_store_le_bytes hc 119 0x8b8ff0ef#32 0x1ff0b8#21 rfl rfl (by decide) s1 hs1pc
      (0x50#64 + BitVec.ofNat 64 2630) (BitVec.ofNat 64 (p.r.toNat % 2 ^ 64)) 8 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2ASym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
      (by rw [SymState.toState_getReg]; dsimp only [psR2ASym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [h20, show (ADDR_CARRY_REM + BitVec.ofNat 64 80 + 18446744073709551488#64 : Word) = ADDR_R97 from by decide]; exact hpm.1)
      (by rw [SymState.toState_getReg]; rfl)
  have hs2pr : RegsPreserved (.x20 :: callerClob) s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hs2_20 : s2.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80 := (hs2pr1 .x20 (by decide)).trans hs1_20
  have hs2_rhi : s2.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) :=
    (hs2m _ (fun r hr => by simp at hr; subst hr; right; decide)).trans hpm.2.1
  -- 2. r hi24 (3 B)
  have hstB := symRun_reloc psR2BSym psIndepR2B (CodeAt.sub hc.ps 120 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psR2BSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_20]; decide)
  set s3 := psR2BSym.res.st.toState s2 (psR2BSym.res.pc.eval s2 + ((base + 0x1e0#64) - 0x1000#64))
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 123) := by
    rw [SymState.toState_pc]; dsimp only [psR2BSym.res, E.eval]; exact bv_reloc_off base 0x1e0#64 0x100c#64 0x1ec#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresR2B s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemR2B s2 _
  obtain ⟨s4, hstS2, hs4pc, hs4pr3, hs4m3, hs4b2, hs4bo2⟩ :=
    ps_call_store_le_bytes hc 123 0x8a8ff0ef#32 0x1ff0a8#21 rfl rfl (by decide) s3 hs3pc
      (0x50#64 + BitVec.ofNat 64 2638) (BitVec.ofNat 64 (p.r.toNat / 2 ^ 64)) 3 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2BSym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs2pr .x8 (by decide)).trans h8]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2BSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hs2_20, show (ADDR_CARRY_REM + BitVec.ofNat 64 80 + 18446744073709551496#64 : Word) = ADDR_R97 + 8#64 from by decide]; exact hs2_rhi)
      (by rw [SymState.toState_getReg]; rfl)
  have hs4pr : RegsPreserved (.x20 :: callerClob) s s4 := hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)))
  have hs4m : MemEqOutside [(0x50, 0xb60)] s s4 := hs2m.trans (fun a ha => (hs4m3 a ha).trans (hs3m2 a))
  have hs4_20 : s4.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 80 := (hs4pr3 .x20 (by decide)).trans ((hs3pr2 .x20 (by simp)).trans hs2_20)
  have hs4_rhi : s4.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) :=
    (hs4m _ (fun r hr => by simp at hr; subst hr; right; decide)).trans hpm.2.1
  -- 3. r_hi -> digs[10], mid_extra -> digs[9], mid128 lo (8 B)
  have hstC := symRun_reloc psR2CSym psIndepR2C (CodeAt.sub hc.ps 124 9 (by decide)) s4 hs4pc
    (by dsimp only [Result.obligs, Oblig.all, psR2CSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs4_20, (hs4pr .x19 (by decide)).trans h19]; decide)
  set s5 := psR2CSym.res.st.toState s4 (psR2CSym.res.pc.eval s4 + ((base + 0x1f0#64) - 0x1000#64))
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 133) := by
    rw [SymState.toState_pc]; dsimp only [psR2CSym.res, E.eval]; exact bv_reloc_off base 0x1f0#64 0x1024#64 0x214#64 (by decide)
  have hs5pr4 : RegsPreserved [.x5, .x10, .x11, .x12, .x21] s4 s5 := regsPreserved_of_sym psPresR2C s4 _
  have hs5m4 : MemEqOutside [(0x1a48, 0x1a58)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psR2CSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h))
  have hs5_dig9 : s5.getMem (ADDR_SMALL_DIGS + 72#64) = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
    rw [SymState.toState_getMem]; dsimp only [psR2CSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs4pr .x21 (by decide)]
    exact mid7_word_eq p (s.getReg .x21) h21
  have hs5_dig10 : s5.getMem (ADDR_SMALL_DIGS + 80#64) = BitVec.ofNat 64 ((smallDigitsOf p).getD 10 0) := by
    rw [SymState.toState_getMem]; dsimp only [psR2CSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19]; decide),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs4_20, show (ADDR_CARRY_REM + BitVec.ofNat 64 80 + 18446744073709551496#64 : Word) = ADDR_R97 + 8#64 from by decide, hs4_rhi, show (24#64 : Word).toNat % 64 = 24 from rfl]
    exact rHi_word_eq p
  obtain ⟨s6, hstS3, hs6pc, hs6pr5, hs6m5, hs6b3, hs6bo3⟩ :=
    ps_call_store_le_bytes hc 133 0x880ff0ef#32 0x1ff080#21 rfl rfl (by decide) s5 hs5pc
      (0x50#64 + BitVec.ofNat 64 2641) (s.getReg .x22) 8 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2CSym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs4pr .x8 (by decide)).trans h8]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2CSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs4pr .x22 (by decide))
      (by rw [SymState.toState_getReg]; rfl)
  -- 4. mid128 hi (8 B) + s0 += 27
  have hs6pr : RegsPreserved (.x20 :: .x21 :: callerClob) s s6 :=
    (hs4pr.sgWeaken (by decide)).sgComp ((hs5pr4.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide)))
  have hstD := symRun_reloc psR2DSym psIndepR2D (CodeAt.sub hc.ps 134 2 (by decide)) s6 hs6pc (by trivial)
  set s7 := psR2DSym.res.st.toState s6 (psR2DSym.res.pc.eval s6 + ((base + 0x218#64) - 0x1000#64))
  have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 136) := by
    rw [SymState.toState_pc]; dsimp only [psR2DSym.res, E.eval]; exact bv_reloc_off base 0x218#64 0x1008#64 0x220#64 (by decide)
  have hs7pr6 : RegsPreserved [.x10, .x11, .x12] s6 s7 := regsPreserved_of_sym psPresR2D s6 _
  have hs7m6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil psMemR2D s6 _
  obtain ⟨s8, hstS4, hs8pc, hs8pr7, hs8m7, hs8b4, hs8bo4⟩ :=
    ps_call_store_le_bytes hc 136 0x874ff0ef#32 0x1ff074#21 rfl rfl (by decide) s7 hs7pc
      (0x50#64 + BitVec.ofNat 64 2649) (s.getReg .x23) 8 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2DSym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs6pr .x8 (by decide)).trans h8]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [psR2DSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs6pr .x23 (by decide))
      (by rw [SymState.toState_getReg]; dsimp only [psR2DSym.res, RegFile.get, E.eval]
          rw [hs6pr5 .x12 (by decide), SymState.toState_getReg]; rfl)
  have hs8pr : RegsPreserved (.x20 :: .x21 :: callerClob) s s8 :=
    hs6pr.sgComp ((hs7pr6.sgWeaken (by decide)).sgComp (hs8pr7.sgWeaken (by decide)))
  have hstE := symRun_reloc psR2ESym psIndepR2E (CodeAt.sub hc.ps 137 1 (by decide)) s8 hs8pc (by trivial)
  set t := psR2ESym.res.st.toState s8 (psR2ESym.res.pc.eval s8 + ((base + 0x224#64) - 0x1000#64))
  have htpc : t.pc = base + 0x228#64 := by
    rw [SymState.toState_pc]; dsimp only [psR2ESym.res, E.eval]; exact bv_reloc_off base 0x224#64 0x1004#64 0x228#64 (by decide)
  have htpr8 : RegsPreserved [.x8] s8 t := regsPreserved_of_sym psPresR2E s8 _
  have htm8 : ∀ a, t.getMem a = s8.getMem a := SymState.memEq_of_nil psMemR2E s8 _
  have hsig4 : Encodable p → SigBytesAt s4 p 2641 := fun hp => by
    intro k hk
    by_cases hk1 : k < 2630
    · rw [hs4bo2 _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      have : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hs3m2]
      rw [this, hs2bo1 _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      unfold MachineState.getByte; rw [hs1m]; exact hsig hp k hk1
    · by_cases hk2 : k < 2638
      · set b := k - 2630
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2630) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2630 + b = k by omega])
        rw [hs4bo2 _ (fun b' hb' heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        have : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hs3m2]
        rw [this, hkeq, hs2b1 b (by omega), show k = 2630 + b by omega]; exact (encodeSig_byte_r2_rlo p b (by omega)).symm
      · set b := k - 2638
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2638) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2638 + b = k by omega])
        rw [hkeq, hs4b2 b (by omega), show k = 2638 + b by omega]; exact (encodeSig_byte_r2_rhi p b (by omega)).symm
  have hsig5 : Encodable p → SigBytesAt s5 p 2641 := fun hp => (hsig4 hp).of_memEqOutside (by decide) hs5m4 (fun r hr => by simp at hr; subst hr; left; decide)
  have hsig8 : Encodable p → SigBytesAt s8 p 2657 := fun hp => by
    intro k hk
    by_cases hk1 : k < 2641
    · rw [hs8bo4 _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      have : s7.getByte (0x50#64 + BitVec.ofNat 64 k) = s6.getByte (0x50#64 + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hs7m6]
      rw [this, hs6bo3 _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      exact hsig5 hp k hk1
    · by_cases hk2 : k < 2649
      · set b := k - 2641
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2641) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2641 + b = k by omega])
        rw [hs8bo4 _ (fun b' hb' heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        have : s7.getByte (0x50#64 + BitVec.ofNat 64 k) = s6.getByte (0x50#64 + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hs7m6]
        rw [this, hkeq, hs6b3 b (by omega), show k = 2641 + 8 * 0 + b by omega]
        exact (encodeSig_byte_r2_mid p (s.getReg .x22) 0 b (Or.inl rfl) (by omega) (fun bit hbit => by simpa using h22 bit hbit)).symm
      · set b := k - 2649
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2649) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2649 + b = k by omega])
        rw [hkeq, hs8b4 b (by omega), show k = 2641 + 8 * 1 + b by omega]
        exact (encodeSig_byte_r2_mid p (s.getReg .x23) 1 b (Or.inr rfl) (by omega) (fun bit hbit => by simpa using h23 bit hbit)).symm
  have htm_all : MemEqOutside [(0x50, 0xb60), (0x1a48, 0x1a58)] s t :=
    ((hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
      (hs5m4.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
      (fun a ha => (htm8 a).trans ((hs8m7 a (fun r hr => ha r (by simp at hr; subst hr; exact List.mem_cons_self ..))).trans
        ((hs7m6 a).trans (hs6m5 a (fun r hr => ha r (by simp at hr; subst hr; exact List.mem_cons_self ..))))))
  refine ⟨_, t, (((((((hstA.trans hstS1).trans hstB).trans hstS2).trans hstC).trans hstS3).trans hstD).trans hstS4).trans hstE,
    by dsimp only [psR2ASym.res, psR2BSym.res, psR2CSym.res, psR2DSym.res, psR2ESym.res]; omega,
    htpc, by rw [SymState.toState_getReg]; dsimp only [psR2ESym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs8pr .x8 (by decide)).trans h8]; decide,
    (hs8pr.sgWeaken (by decide)).sgComp (htpr8.sgWeaken (by decide)), htm_all,
    fun hp => (hsig8 hp).of_memEqOutside (by decide) (rs := []) (fun a _ => htm8 a) (by simp), ?_, ?_⟩
  · rw [htm8, hs8m7 _ (fun r hr => by simp at hr; subst hr; right; decide), hs7m6,
      hs6m5 _ (fun r hr => by simp at hr; subst hr; right; decide), hs5_dig9]
  · rw [htm8, hs8m7 _ (fun r hr => by simp at hr; subst hr; right; decide), hs7m6,
      hs6m5 _ (fun r hr => by simp at hr; subst hr; right; decide), hs5_dig10]

/-! ============================================================================
    SECTION 3: Combined `ps_fields_spec` (`pack_sig` insns `10..143`)
    ============================================================================ -/

def psFieldsClob : List Reg := .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: callerClob

theorem ps_fields_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x28#64)
    (hpm : ParsedSigInMem s p) :
    ∃ st t, Steps image s st st t ∧ st ≤ 18000 ∧
      t.pc = SG_PC_pack_sig + 0x228#64 ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2657 ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved psFieldsClob s t ∧
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s t ∧
      (Encodable p → SigBytesAt t p 2657) ∧
      (Encodable p → SmallDigsAt t p) := by
  -- 1. init_digs (`10..38`)
  obtain ⟨s1, hst1, hs1pc, hs1_19, hs1pr, hs1m, hs1digs⟩ := ps_init_digs_spec hc.ps p s hpc hpm
  have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; right; decide)
  -- 2. r0c (`39..82`)
  obtain ⟨st2, s2, hst2, hst2Le, hs2pc, hs2_8, hs2_20, hs2_22, hs2_23, hs2_21, hs2pr, hs2m, hs2sig, hs2digs⟩ :=
    ps_r0c_loop_spec hc p s1 hs1pc hs1pm hs1_19
  have hs2pm : ParsedSigInMem s2 p := hs1pm.of_memEqOutside hs2m
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; decide)
  have hs2_19 : s2.getReg .x19 = ADDR_SMALL_DIGS := (hs2pr .x19 (by decide)).trans hs1_19
  -- 3. r0m (`83..102`)
  obtain ⟨st3, s3, hst3, hst3Le, hs3pc, hs3_8, hs3pr, hs3m, hs3sig, hs3digs⟩ :=
    ps_r0m_loop_spec hc p s2 hs2pc hs2pm hs2_8 hs2_19 hs2_20 hs2sig
  have hs3pm : ParsedSigInMem s3 p := hs2pm.of_memEqOutside hs3m
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; decide)
  have hs3_19 : s3.getReg .x19 = ADDR_SMALL_DIGS := (hs3pr .x19 (by decide)).trans hs2_19
  -- 4. r1 (`103..118`)
  obtain ⟨st4, s4, hst4, hst4Le, hs4pc, hs4_8, hs4_20, hs4pr, hs4m, hs4sig⟩ :=
    ps_r1_loop_spec hc p s3 hs3pc hs3pm hs3_8 hs3sig
  have hs4pm : ParsedSigInMem s4 p := hs3pm.of_memEqOutside hs4m
    (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
  have hs4_19 : s4.getReg .x19 = ADDR_SMALL_DIGS := (hs4pr .x19 (by decide)).trans hs3_19
  -- 5. r2 (`119..143`)
  obtain ⟨st5, t, hst5, hst5Le, htpc, ht8, htpr, htm, htsig, htdig9, htdig10⟩ :=
    ps_r2_spec hc p s4 hs4pc hs4pm hs4_8 hs4_19 hs4_20
      (fun k hk => by rw [hs4pr .x22 (by decide), hs3pr .x22 (by decide)]; exact hs2_22 k hk)
      (fun k hk => by rw [hs4pr .x23 (by decide), hs3pr .x23 (by decide)]; exact hs2_23 k hk)
      (fun k hk => by rw [hs4pr .x21 (by decide), hs3pr .x21 (by decide)]; exact hs2_21 k hk) hs4sig
  have hmAll : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s t :=
    ((((hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by decide⟩)).trans
      (hs2m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide, by decide⟩))).trans
      (hs3m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide, le_rfl⟩))).trans
      (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))).trans
      (htm.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide, by decide⟩))
  refine ⟨_, t, (((hst1.trans hst2).trans hst3).trans hst4).trans hst5, by omega, htpc, ht8,
    (htpr .x19 (by decide)).trans hs4_19,
    ((((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))).sgComp
      (hs4pr.sgWeaken (by decide))).sgComp (htpr.sgWeaken (by decide)),
    hmAll, htsig, ?_⟩
  intro hp k hk; unfold SMALL_DIGITS at hk
  have hkN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  by_cases h9 : k < 9
  · rw [htm _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega),
      hs4m _ (fun r hr => by simp at hr; subst hr; right; rw [hkN]; omega),
      hs3m _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega),
      hs2m _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega)]
    exact hs1digs hp k h9
  · by_cases heq9 : k = 9
    · subst heq9; exact htdig9
    · by_cases heq10 : k = 10
      · subst heq10; exact htdig10
      · by_cases h145 : k < 145
        · rw [htm _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; right; rw [hkN]; omega),
            hs4m _ (fun r hr => by simp at hr; subst hr; right; rw [hkN]; omega),
            hs3m _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega)]
          simpa [show 11 + (k - 11) = k by omega] using hs2digs (k - 11) (by omega)
        · rw [htm _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; right; rw [hkN]; omega),
            hs4m _ (fun r hr => by simp at hr; subst hr; right; rw [hkN]; omega)]
          simpa [show 145 + (k - 145) = k by omega] using hs3digs hp (k - 145) (by omega)

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
