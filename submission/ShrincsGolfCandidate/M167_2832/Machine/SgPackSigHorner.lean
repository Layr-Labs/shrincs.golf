import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

/-!
# `M167_2832` `pack_sig` Horner Mixed-Radix Encoding (`SgPackSigHorner.lean`)

Proves `ps_horner_spec` and `ps_horner_steps_any` (`CODE_pack_sig[151]` → `CODE_SG_ps_horner_body[0..101]`
→ `CODE_pack_sig[200..210]`): encodes all 181 small digits in `ADDR_SMALL_DIGS` into 44 32-bit limbs at
`ADDR_SMALL_LIMBS` whose `FracCodec.ofLimbs` equals `FracCodec.encode smallRadList (smallDigitsOf p)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks -/

private def psChLast   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 54).take 2
private def psChInit   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 57).take 3
private def psChBody   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 60).take 16
private def psChStep   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 77).take 2
private def psS1Init   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 79).take 3
private def psS1Body   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 82).take 16
private def psS1Step   : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 99).take 2
private def psHHeadIni : List (BitVec 32) := (CODE_pack_sig.drop 200).take 3
private def psHHeadBdy : List (BitVec 32) := (CODE_pack_sig.drop 203).take 5
private def psHHeadStp : List (BitVec 32) := (CODE_pack_sig.drop 209).take 2

shrincs_block psChLastSym   := symRun {} psChLast   0x1000#64 4
shrincs_block psChInitSym   := symRun {} psChInit   0x1000#64 6
shrincs_block psChBodySym   := symRun {} psChBody   0x1000#64 20
shrincs_block psChStepSym   := symRun {} psChStep   0x1000#64 4
shrincs_block psS1InitSym   := symRun {} psS1Init   0x1000#64 6
shrincs_block psS1BodySym   := symRun {} psS1Body   0x1000#64 20
shrincs_block psS1StepSym   := symRun {} psS1Step   0x1000#64 4
shrincs_block psHHeadIniSym := symRun {} psHHeadIni 0x1000#64 6
shrincs_block psHHeadBdySym := symRun {} psHHeadBdy 0x1000#64 8
shrincs_block psHHeadStpSym := symRun {} psHHeadStp 0x1000#64 4

private theorem psIndepChLast   : allPcIndep psChLast   = true := rfl
private theorem psIndepChInit   : allPcIndep psChInit   = true := rfl
private theorem psIndepChBody   : allPcIndep psChBody   = true := rfl
private theorem psIndepChStep   : allPcIndep psChStep   = true := rfl
private theorem psIndepS1Init   : allPcIndep psS1Init   = true := rfl
private theorem psIndepS1Body   : allPcIndep psS1Body   = true := rfl
private theorem psIndepS1Step   : allPcIndep psS1Step   = true := rfl
private theorem psIndepHHeadIni : allPcIndep psHHeadIni = true := rfl
private theorem psIndepHHeadBdy : allPcIndep psHHeadBdy = true := rfl
private theorem psIndepHHeadStp : allPcIndep psHHeadStp = true := rfl

private theorem psPresChLast   : regFilePreserved [.x10, .x11] psChLastSym.res.st.regs = true := rfl
private theorem psPresChInit   : regFilePreserved [.x9, .x18] psChInitSym.res.st.regs = true := rfl
private theorem psPresChBody   : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psChBodySym.res.st.regs = true := rfl
private theorem psPresChStep   : regFilePreserved [.x9] psChStepSym.res.st.regs = true := rfl
private theorem psPresS1Init   : regFilePreserved [.x9, .x18] psS1InitSym.res.st.regs = true := rfl
private theorem psPresS1Body   : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psS1BodySym.res.st.regs = true := rfl
private theorem psPresS1Step   : regFilePreserved [.x9] psS1StepSym.res.st.regs = true := rfl
private theorem psPresHHeadIni : regFilePreserved [.x9, .x18] psHHeadIniSym.res.st.regs = true := rfl
private theorem psPresHHeadBdy : regFilePreserved [.x5, .x6, .x10, .x11] psHHeadBdySym.res.st.regs = true := rfl
private theorem psPresHHeadStp : regFilePreserved [.x9] psHHeadStpSym.res.st.regs = true := rfl

private theorem psMemChLast   : psChLastSym.res.st.mem   = [] := rfl
private theorem psMemChInit   : psChInitSym.res.st.mem   = [] := rfl
private theorem psMemChBody   : psChBodySym.res.st.mem   = [] := rfl
private theorem psMemChStep   : psChStepSym.res.st.mem   = [] := rfl
private theorem psMemS1Init   : psS1InitSym.res.st.mem   = [] := rfl
private theorem psMemS1Body   : psS1BodySym.res.st.mem   = [] := rfl
private theorem psMemS1Step   : psS1StepSym.res.st.mem   = [] := rfl
private theorem psMemHHeadIni : psHHeadIniSym.res.st.mem = [] := rfl
private theorem psMemHHeadBdy : psHHeadBdySym.res.st.mem = [] := rfl
private theorem psMemHHeadStp : psHHeadStpSym.res.st.mem = [] := rfl

/-! ### 125th Chain Digit (`CODE_SG_ps_horner_body[54..56]`) -/

private theorem ps_ch_last_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 54))
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 405 537 t ∧
      t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 57) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p 144 s → TailGood p 143 t) := by
  set base := SG_PC_ps_horner_body
  have hstL := symRun_reloc psChLastSym psIndepChLast (CodeAt.sub hc.horner 54 2 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psChLastSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set s1 := psChLastSym.res.st.toState s (psChLastSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 56) := by
    rw [SymState.toState_pc]; dsimp only [psChLastSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hs1pr : RegsPreserved [.x10, .x11] s s1 := regsPreserved_of_sym psPresChLast s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemChLast s _
  have htv : Encodable p → tailVal p 143 = tailVal p 144 * 135 + (smallDigitsOf p).getD 143 0 := fun hp => by
    rw [tailVal_step hp 143 (by decide), smallRadList_getD_val.2.2 143 (by decide) (by decide)]; ring
  obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p 144 s → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p 144 := by
    by_cases hg : TailGood p 144 s
    · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hg⟩
  obtain ⟨t, hstM, htpc, htpr, htm, htG⟩ :=
    ps_call_muladd_cond hc.horner hc.mal 56 0xd04fe0ef#32 0x1fe504#21 rfl rfl (by decide) s1 hs1pc
      135 ((smallDigitsOf p).getD 143 0) ls (TailGood p 144 s) (fun hg => by
        obtain ⟨hl, hval⟩ := hls hg
        have hlt := smallDigitsOf_lt_rad hg.1 143 (by decide)
        rw [smallRadList_getD_val.2.2 143 (by decide) (by decide)] at hlt
        refine ⟨by decide, by omega, ?_, by rw [SymState.toState_getReg]; rfl, ?_, LimbsAt.of_memEq hl hs1m⟩
        · rw [hval, ← htv hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 143 (by decide)) two_pow_small_le
        · rw [SymState.toState_getReg]; dsimp only [psChLastSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, show (ADDR_SMALL_DIGS + 1144#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 143) from by decide]
          exact hg.2.1 143 (by decide))
  have htmAll : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm a ha).trans (hs1m a)
  refine ⟨t, Steps.of_eq (hstL.trans hstM) (by dsimp only [psChLastSym.res]) (by dsimp only [psChLastSym.res]),
    htpc, (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)), htmAll, fun hg => ?_⟩
  obtain ⟨ls', hl', hv'⟩ := htG hg
  exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htmAll, ls', hl', by rw [hv', (hls hg).2, ← htv hg.1]⟩

/-! ### 31 × 4-Tuple Chain Loop (`CODE_SG_ps_horner_body[60..78]`) -/

private theorem ps_ch_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (j : Nat), j ≤ 30 →
    ∀ (s : MachineState),
      s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 60) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (135 ^ 4) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (421 * (j + 1)) (562 * (j + 1)) t ∧
        t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 79) ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        (TailGood p (19 + 4 * (j + 1)) s → TailGood p 19 t) := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_ps_horner_body
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 152#64 := by decide
    have hstB := symRun_reloc psChBodySym psIndepChBody (CodeAt.sub hc.horner 60 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psChBodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psChBodySym.res.st.toState s (psChBodySym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 60)) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      rw [SymState.toState_pc]; dsimp only [psChBodySym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresChBody s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemChBody s _
    set d0 := (smallDigitsOf p).getD 19 0
    set d1 := (smallDigitsOf p).getD 20 0
    set d2 := (smallDigitsOf p).getD 21 0
    set d3 := (smallDigitsOf p).getD 22 0
    set chunk := ((d3 * 135 + d2) * 135 + d1) * 135 + d0
    have htv19 : Encodable p → tailVal p 19 = tailVal p 23 * 135 ^ 4 + chunk := fun hp => by
      rw [tailVal_step hp 19 (by decide), tailVal_step hp 20 (by decide), tailVal_step hp 21 (by decide), tailVal_step hp 22 (by decide),
        smallRadList_getD_val.2.2 19 (by decide) (by decide), smallRadList_getD_val.2.2 20 (by decide) (by decide),
        smallRadList_getD_val.2.2 21 (by decide) (by decide), smallRadList_getD_val.2.2 22 (by decide) (by decide)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p 23 s → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p 23 := by
      by_cases hg : TailGood p 23 s
      · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.horner hc.mal 76 0xcb4fe0ef#32 0x1fe4b4#21 rfl rfl (by decide) s1 hs1pc
        (135 ^ 4) chunk ls (TailGood p 23 s) (fun hg => by
          obtain ⟨hl, hval⟩ := hls hg
          have hd0 : d0 < 135 := by have h := smallDigitsOf_lt_rad hg.1 19 (by decide); rw [smallRadList_getD_val.2.2 19 (by decide) (by decide)] at h; exact h
          have hd1 : d1 < 135 := by have h := smallDigitsOf_lt_rad hg.1 20 (by decide); rw [smallRadList_getD_val.2.2 20 (by decide) (by decide)] at h; exact h
          have hd2 : d2 < 135 := by have h := smallDigitsOf_lt_rad hg.1 21 (by decide); rw [smallRadList_getD_val.2.2 21 (by decide) (by decide)] at h; exact h
          have hd3 : d3 < 135 := by have h := smallDigitsOf_lt_rad hg.1 22 (by decide); rw [smallRadList_getD_val.2.2 22 (by decide) (by decide)] at h; exact h
          have hchunkLt : chunk < 135 ^ 4 := by omega
          refine ⟨by decide, by omega, ?_,
            by rw [SymState.toState_getReg]; dsimp only [psChBodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18,
            ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htv19 hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 19 (by decide)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psChBodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hptrEq,
              show (ADDR_SMALL_DIGS + 152#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 22) from by decide,
              show (ADDR_SMALL_DIGS + 152#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 21) from by decide,
              show (ADDR_SMALL_DIGS + 152#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 20) from by decide,
              show (ADDR_SMALL_DIGS + 152#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 19) from by decide,
              hg.2.1 22 (by decide), hg.2.1 21 (by decide), hg.2.1 20 (by decide), hg.2.1 19 (by decide)]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    have hstS := symRun_reloc psChStepSym psIndepChStep (CodeAt.sub hc.horner 77 2 (by decide)) s2 hs2pc (by trivial)
    set t := psChStepSym.res.st.toState s2 (psChStepSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 77)) - 0x1000#64))
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 79) := by
      rw [SymState.toState_pc]; dsimp only [psChStepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresChStep s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemChStep s2 _
    have htmAll : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))
    refine ⟨t, Steps.of_eq ((hstB.trans hstM).trans hstS) (by dsimp only [psChBodySym.res, psChStepSym.res]) (by dsimp only [psChBodySym.res, psChStepSym.res]),
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      htmAll, fun hg => ?_⟩
    obtain ⟨ls', hl', hv'⟩ := hs2G hg
    exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htmAll, ls', LimbsAt.of_memEq hl' htm2, by rw [hv', (hls hg).2, ← htv19 hg.1]⟩
  | succ j' ih =>
    intro hj s hpc h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_ps_horner_body
    set idx := 19 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 19#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add, show 8 * idx + 8 * off = 8 * (idx + off) by omega])
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psChBodySym psIndepChBody (CodeAt.sub hc.horner 60 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psChBodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq, show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psChBodySym.res.st.toState s (psChBodySym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 60)) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      rw [SymState.toState_pc]; dsimp only [psChBodySym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresChBody s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemChBody s _
    set d0 := (smallDigitsOf p).getD idx 0
    set d1 := (smallDigitsOf p).getD (idx + 1) 0
    set d2 := (smallDigitsOf p).getD (idx + 2) 0
    set d3 := (smallDigitsOf p).getD (idx + 3) 0
    set chunk := ((d3 * 135 + d2) * 135 + d1) * 135 + d0
    have hidx4 : idx + 4 = 19 + 4 * (j' + 1 + 1) := by omega
    have htv : Encodable p → tailVal p idx = tailVal p (idx + 4) * 135 ^ 4 + chunk := fun hp => by
      rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega),
        tailVal_step hp (idx + 2) (by omega), tailVal_step hp (idx + 3) (by omega),
        smallRadList_getD_val.2.2 idx (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega),
        smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p (idx + 4) s → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p (idx + 4) := by
      by_cases hg : TailGood p (idx + 4) s
      · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.horner hc.mal 76 0xcb4fe0ef#32 0x1fe4b4#21 rfl rfl (by decide) s1 hs1pc
        (135 ^ 4) chunk ls (TailGood p (idx + 4) s) (fun hg => by
          obtain ⟨hl, hval⟩ := hls hg
          have hd0 : d0 < 135 := by have h := smallDigitsOf_lt_rad hg.1 idx (by omega); rw [smallRadList_getD_val.2.2 idx (by omega) (by omega)] at h; exact h
          have hd1 : d1 < 135 := by have h := smallDigitsOf_lt_rad hg.1 (idx + 1) (by omega); rw [smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega)] at h; exact h
          have hd2 : d2 < 135 := by have h := smallDigitsOf_lt_rad hg.1 (idx + 2) (by omega); rw [smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega)] at h; exact h
          have hd3 : d3 < 135 := by have h := smallDigitsOf_lt_rad hg.1 (idx + 3) (by omega); rw [smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)] at h; exact h
          have hchunkLt : chunk < 135 ^ 4 := by omega
          refine ⟨by decide, by omega, ?_,
            by rw [SymState.toState_getReg]; dsimp only [psChBodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18,
            ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htv hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 idx (by omega)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psChBodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hptrEq, show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega),
              hg.2.1 (idx + 3) (by unfold SMALL_DIGITS; omega), hg.2.1 (idx + 2) (by unfold SMALL_DIGITS; omega),
              hg.2.1 (idx + 1) (by unfold SMALL_DIGITS; omega), hg.2.1 idx (by unfold SMALL_DIGITS; omega)]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    have hstS := symRun_reloc psChStepSym psIndepChStep (CodeAt.sub hc.horner 77 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psChStepSym.res.st.toState s2 (psChStepSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 77)) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 60) := by
      rw [SymState.toState_pc]; dsimp only [psChStepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresChStep s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemChStep s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨t, hstR, htpc, htpr3, htm3, htG⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psChStepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    refine ⟨t, Steps.of_eq (((hstB.trans hstM).trans hstS).trans hstR)
        (by dsimp only [psChBodySym.res, psChStepSym.res]; omega)
        (by dsimp only [psChBodySym.res, psChStepSym.res]; omega),
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, fun hg => ?_⟩
    rw [← hidx4] at hg
    obtain ⟨ls', hl', hv'⟩ := hs2G hg
    exact htG ⟨hg.1, smallDigsAt_limbs hg.2.1 hs3m, ls', LimbsAt.of_memEq hl' hs3m2, by rw [hv', (hls hg).2, ← htv hg.1]⟩

/-! ### 2 × 4-Tuple Step-1 Loop (`CODE_SG_ps_horner_body[82..100]`) -/

private theorem ps_s1_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (j : Nat), j ≤ 1 →
    ∀ (s : MachineState),
      s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 82) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (143 ^ 4) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (421 * (j + 1)) (562 * (j + 1)) t ∧
        t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 101) ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        (TailGood p (11 + 4 * (j + 1)) s → TailGood p 11 t) := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_ps_horner_body
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 11#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 88#64 := by decide
    have hstB := symRun_reloc psS1BodySym psIndepS1Body (CodeAt.sub hc.horner 82 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psS1BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psS1BodySym.res.st.toState s (psS1BodySym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 82)) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      rw [SymState.toState_pc]; dsimp only [psS1BodySym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresS1Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1Body s _
    set d0 := (smallDigitsOf p).getD 11 0
    set d1 := (smallDigitsOf p).getD 12 0
    set d2 := (smallDigitsOf p).getD 13 0
    set d3 := (smallDigitsOf p).getD 14 0
    set chunk := ((d3 * 143 + d2) * 143 + d1) * 143 + d0
    have htv11 : Encodable p → tailVal p 11 = tailVal p 15 * 143 ^ 4 + chunk := fun hp => by
      rw [tailVal_step hp 11 (by decide), tailVal_step hp 12 (by decide), tailVal_step hp 13 (by decide), tailVal_step hp 14 (by decide),
        smallRadList_getD_val.2.1 11 (by decide) (by decide), smallRadList_getD_val.2.1 12 (by decide) (by decide),
        smallRadList_getD_val.2.1 13 (by decide) (by decide), smallRadList_getD_val.2.1 14 (by decide) (by decide)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p 15 s → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p 15 := by
      by_cases hg : TailGood p 15 s
      · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.horner hc.mal 98 0xc5cfe0ef#32 0x1fe45c#21 rfl rfl (by decide) s1 hs1pc
        (143 ^ 4) chunk ls (TailGood p 15 s) (fun hg => by
          obtain ⟨hl, hval⟩ := hls hg
          have hd0 : d0 < 143 := by have h := smallDigitsOf_lt_rad hg.1 11 (by decide); rw [smallRadList_getD_val.2.1 11 (by decide) (by decide)] at h; exact h
          have hd1 : d1 < 143 := by have h := smallDigitsOf_lt_rad hg.1 12 (by decide); rw [smallRadList_getD_val.2.1 12 (by decide) (by decide)] at h; exact h
          have hd2 : d2 < 143 := by have h := smallDigitsOf_lt_rad hg.1 13 (by decide); rw [smallRadList_getD_val.2.1 13 (by decide) (by decide)] at h; exact h
          have hd3 : d3 < 143 := by have h := smallDigitsOf_lt_rad hg.1 14 (by decide); rw [smallRadList_getD_val.2.1 14 (by decide) (by decide)] at h; exact h
          have hchunkLt : chunk < 143 ^ 4 := by omega
          refine ⟨by decide, by omega, ?_,
            by rw [SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18,
            ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htv11 hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 11 (by decide)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hptrEq,
              show (ADDR_SMALL_DIGS + 88#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 14) from by decide,
              show (ADDR_SMALL_DIGS + 88#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 13) from by decide,
              show (ADDR_SMALL_DIGS + 88#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 12) from by decide,
              show (ADDR_SMALL_DIGS + 88#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 11) from by decide,
              hg.2.1 14 (by decide), hg.2.1 13 (by decide), hg.2.1 12 (by decide), hg.2.1 11 (by decide)]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    have hstS := symRun_reloc psS1StepSym psIndepS1Step (CodeAt.sub hc.horner 99 2 (by decide)) s2 hs2pc (by trivial)
    set t := psS1StepSym.res.st.toState s2 (psS1StepSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 99)) - 0x1000#64))
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 101) := by
      rw [SymState.toState_pc]; dsimp only [psS1StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresS1Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemS1Step s2 _
    have htmAll : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))
    refine ⟨t, Steps.of_eq ((hstB.trans hstM).trans hstS) (by dsimp only [psS1BodySym.res, psS1StepSym.res]) (by dsimp only [psS1BodySym.res, psS1StepSym.res]),
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      htmAll, fun hg => ?_⟩
    obtain ⟨ls', hl', hv'⟩ := hs2G hg
    exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htmAll, ls', LimbsAt.of_memEq hl' htm2, by rw [hv', (hls hg).2, ← htv11 hg.1]⟩
  | succ j' ih =>
    intro hj s hpc h9 h18 h19
    have hj0 : j' = 0 := by omega
    subst hj0
    set base := SG_PC_ps_horner_body
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 1 <<< ((2#64 : Word).toNat % 64)) + 11#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 120#64 := by decide
    have hstB := symRun_reloc psS1BodySym psIndepS1Body (CodeAt.sub hc.horner 82 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psS1BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psS1BodySym.res.st.toState s (psS1BodySym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 82)) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      rw [SymState.toState_pc]; dsimp only [psS1BodySym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresS1Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1Body s _
    set d0 := (smallDigitsOf p).getD 15 0
    set d1 := (smallDigitsOf p).getD 16 0
    set d2 := (smallDigitsOf p).getD 17 0
    set d3 := (smallDigitsOf p).getD 18 0
    set chunk := ((d3 * 143 + d2) * 143 + d1) * 143 + d0
    have htv15 : Encodable p → tailVal p 15 = tailVal p 19 * 143 ^ 4 + chunk := fun hp => by
      rw [tailVal_step hp 15 (by decide), tailVal_step hp 16 (by decide), tailVal_step hp 17 (by decide), tailVal_step hp 18 (by decide),
        smallRadList_getD_val.2.1 15 (by decide) (by decide), smallRadList_getD_val.2.1 16 (by decide) (by decide),
        smallRadList_getD_val.2.1 17 (by decide) (by decide), smallRadList_getD_val.2.1 18 (by decide) (by decide)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, TailGood p 19 s → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p 19 := by
      by_cases hg : TailGood p 19 s
      · obtain ⟨ls, h⟩ := hg.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.horner hc.mal 98 0xc5cfe0ef#32 0x1fe45c#21 rfl rfl (by decide) s1 hs1pc
        (143 ^ 4) chunk ls (TailGood p 19 s) (fun hg => by
          obtain ⟨hl, hval⟩ := hls hg
          have hd0 : d0 < 143 := by have h := smallDigitsOf_lt_rad hg.1 15 (by decide); rw [smallRadList_getD_val.2.1 15 (by decide) (by decide)] at h; exact h
          have hd1 : d1 < 143 := by have h := smallDigitsOf_lt_rad hg.1 16 (by decide); rw [smallRadList_getD_val.2.1 16 (by decide) (by decide)] at h; exact h
          have hd2 : d2 < 143 := by have h := smallDigitsOf_lt_rad hg.1 17 (by decide); rw [smallRadList_getD_val.2.1 17 (by decide) (by decide)] at h; exact h
          have hd3 : d3 < 143 := by have h := smallDigitsOf_lt_rad hg.1 18 (by decide); rw [smallRadList_getD_val.2.1 18 (by decide) (by decide)] at h; exact h
          have hchunkLt : chunk < 143 ^ 4 := by omega
          refine ⟨by decide, by omega, ?_,
            by rw [SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18,
            ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htv15 hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 15 (by decide)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psS1BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hptrEq,
              show (ADDR_SMALL_DIGS + 120#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 18) from by decide,
              show (ADDR_SMALL_DIGS + 120#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 17) from by decide,
              show (ADDR_SMALL_DIGS + 120#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 16) from by decide,
              show (ADDR_SMALL_DIGS + 120#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) from by decide,
              hg.2.1 18 (by decide), hg.2.1 17 (by decide), hg.2.1 16 (by decide), hg.2.1 15 (by decide)]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    have hstS := symRun_reloc psS1StepSym psIndepS1Step (CodeAt.sub hc.horner 99 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psS1StepSym.res.st.toState s2 (psS1StepSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 99)) - 0x1000#64))
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 82) := by
      rw [SymState.toState_pc]; dsimp only [psS1StepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresS1Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemS1Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨t, hstR, htpc, htpr3, htm3, htG⟩ :=
      ih (by decide) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psS1StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    refine ⟨t, Steps.of_eq (((hstB.trans hstM).trans hstS).trans hstR)
        (by dsimp only [psS1BodySym.res, psS1StepSym.res]) (by dsimp only [psS1BodySym.res, psS1StepSym.res]),
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, fun hg => ?_⟩
    obtain ⟨ls', hl', hv'⟩ := hs2G hg
    exact htG ⟨hg.1, smallDigsAt_limbs hg.2.1 hs3m, ls', LimbsAt.of_memEq hl' hs3m2, by rw [hv', (hls hg).2, ← htv15 hg.1]⟩

/-! ### 11 Head Radices Loop (`CODE_pack_sig[203..210]`) -/

private theorem ps_hhead_loop_cond {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (k : Nat), k ≤ 10 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x32c#64 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (410 * (k + 1)) (542 * (k + 1)) t ∧
        t.pc = SG_PC_pack_sig + 0x34c#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        (RodataAt s → TailGood p (k + 1) s → TailGood p 0 t) := by
  intro k; induction k with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hr0 := smallRadList_getD_val.1 0 (by decide)
    have htv0 : Encodable p → tailVal p 0 = tailVal p 1 * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 := fun hp => by
      rw [tailVal_step hp 0 (by decide), hr0.1]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, (RodataAt s ∧ TailGood p 1 s) → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p 1 := by
      by_cases hg : RodataAt s ∧ TailGood p 1 s
      · obtain ⟨ls, h⟩ := hg.2.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.ps hc.mal 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
        (smallHeadRad 0) ((smallDigitsOf p).getD 0 0) ls (RodataAt s ∧ TailGood p 1 s) (fun ⟨hro, hg⟩ => by
          obtain ⟨hl, hval⟩ := hls ⟨hro, hg⟩
          have hd0 : (smallDigitsOf p).getD 0 0 < smallHeadRad 0 := by
            have h := smallDigitsOf_lt_rad hg.1 0 (by decide); rw [hr0.1] at h; exact h
          refine ⟨by omega, by omega, ?_, ?_, ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htv0 hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 0 (by decide)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hro.smallHead 0 (by decide)
          · rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hg.2.1 0 (by decide))
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have htpc : t.pc = base + 0x34c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0x1008#64 0x34c#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have htmAll : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))
    refine ⟨t, Steps.of_eq ((hstB.trans hstM).trans hstS) (by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]) (by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]),
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      htmAll, fun hro hg => ?_⟩
    obtain ⟨ls', hl', hv'⟩ := hs2G ⟨hro, hg⟩
    exact ⟨hg.1, smallDigsAt_limbs hg.2.1 htmAll, ls', LimbsAt.of_memEq hl' htm2, by rw [hv', (hls ⟨hro, hg⟩).2, ← htv0 hg.1]⟩
  | succ k' ih =>
    intro hk s hpc h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xfffac0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega),
                 bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hrk := smallRadList_getD_val.1 (k' + 1) (by omega)
    have htvk : Encodable p → tailVal p (k' + 1) = tailVal p (k' + 2) * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 := fun hp => by
      rw [tailVal_step hp (k' + 1) (by omega), hrk.1]; ring
    obtain ⟨ls, hls⟩ : ∃ ls : List Nat, (RodataAt s ∧ TailGood p (k' + 2) s) → LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p (k' + 2) := by
      by_cases hg : RodataAt s ∧ TailGood p (k' + 2) s
      · obtain ⟨ls, h⟩ := hg.2.2.2; exact ⟨ls, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg⟩
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1, hs2G⟩ :=
      ps_call_muladd_cond hc.ps hc.mal 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
        (smallHeadRad (k' + 1)) ((smallDigitsOf p).getD (k' + 1) 0) ls (RodataAt s ∧ TailGood p (k' + 2) s) (fun ⟨hro, hg⟩ => by
          obtain ⟨hl, hval⟩ := hls ⟨hro, hg⟩
          have hdk : (smallDigitsOf p).getD (k' + 1) 0 < smallHeadRad (k' + 1) := by
            have h := smallDigitsOf_lt_rad hg.1 (k' + 1) (by omega); rw [hrk.1] at h; exact h
          refine ⟨by omega, by omega, ?_, ?_, ?_, LimbsAt.of_memEq hl hs1m⟩
          · rw [hval, ← htvk hg.1]; exact lt_of_lt_of_le (tailVal_lt hg.1 (k' + 1) (by omega)) two_pow_small_le
          · rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, hsh8]; exact hro.smallHead (k' + 1) (by omega)
          · rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hsh8]; exact hg.2.1 (k' + 1) (by unfold SMALL_DIGITS; omega))
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x32c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0xfe8#64 0x32c#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨t, hstR, htpc, htpr3, htm3, htG⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    refine ⟨t, Steps.of_eq (((hstB.trans hstM).trans hstS).trans hstR)
        (by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega)
        (by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega),
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, fun hro hg => ?_⟩
    obtain ⟨ls', hl', hv'⟩ := hs2G ⟨hro, hg⟩
    exact htG (hro.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; decide))
      ⟨hg.1, smallDigsAt_limbs hg.2.1 hs3m, ls', LimbsAt.of_memEq hl' hs3m2, by rw [hv', (hls ⟨hro, hg⟩).2, ← htvk hg.1]⟩

/-! ### Combined Horner Composition -/

private theorem ps_horner_cond {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 22731 30267 t ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (RodataAt s → TailGood p 181 s → TailGood p 0 t) := by
  -- 0. Jump from `CODE_pack_sig[151]` to `SG_PC_ps_horner_body`
  have hj0 := hts_j hc.ps 151 0x1450006f#32 0x944#21 rfl rfl s hpc
  set s0 := s.setPC (s.pc + signExtend21 0x944#21)
  have hs0pc : s0.pc = SG_PC_ps_horner_body := by dsimp only [s0, MachineState.setPC]; rw [hpc]; decide
  have hs0r : ∀ r, s0.getReg r = s.getReg r := fun _ => MachineState.getReg_setPC
  have hs0m : ∀ a, s0.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  -- 1. 9 homogeneous Merkle groups (`180..144`)
  obtain ⟨s1, hst1, hs1pc, hs1pr, hs1m, hs1G⟩ := ps_mix_spec hc p s0 hs0pc ((hs0r .x19).trans h19)
  have hs1_19 : s1.getReg .x19 = ADDR_SMALL_DIGS := (hs1pr .x19 (by decide)).trans ((hs0r .x19).trans h19)
  -- 2. 125th chain digit (`143`)
  obtain ⟨s2, hst2, hs2pc, hs2pr, hs2m, hs2G⟩ := ps_ch_last_spec hc p s1 hs1pc hs1_19
  have hs2_19 : s2.getReg .x19 = ADDR_SMALL_DIGS := (hs2pr .x19 (by decide)).trans hs1_19
  -- 3. 31 × 4-tuples of chain digits (`142..19`)
  have hstCI := symRun_reloc psChInitSym psIndepChInit (CodeAt.sub hc.horner 57 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psChInitSym.res.st.toState s2 (psChInitSym.res.pc.eval s2 + ((SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 57)) - 0x1000#64))
  have hs3pc : s3.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 60) := by
    rw [SymState.toState_pc]; dsimp only [psChInitSym.res, E.eval]; exact bv_reloc_off SG_PC_ps_horner_body _ _ _ rfl
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresChInit s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemChInit s2 _
  obtain ⟨s4, hst3, hs4pc, hs4pr3, hs4m3, hs4G⟩ :=
    ps_ch_loop hc p 30 le_rfl s3 hs3pc
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      ((hs3pr2 .x19 (by simp)).trans hs2_19)
  have hs4_19 : s4.getReg .x19 = ADDR_SMALL_DIGS := (hs4pr3 .x19 (by decide)).trans ((hs3pr2 .x19 (by simp)).trans hs2_19)
  -- 4. 2 × 4-tuples of step-1 digits (`18..11`)
  have hstSI := symRun_reloc psS1InitSym psIndepS1Init (CodeAt.sub hc.horner 79 3 (by decide)) s4 hs4pc (by trivial)
  set s5 := psS1InitSym.res.st.toState s4 (psS1InitSym.res.pc.eval s4 + ((SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 79)) - 0x1000#64))
  have hs5pc : s5.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 82) := by
    rw [SymState.toState_pc]; dsimp only [psS1InitSym.res, E.eval]; exact bv_reloc_off SG_PC_ps_horner_body _ _ _ rfl
  have hs5pr4 : RegsPreserved [.x9, .x18] s4 s5 := regsPreserved_of_sym psPresS1Init s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemS1Init s4 _
  obtain ⟨s6, hst4, hs6pc, hs6pr5, hs6m5, hs6G⟩ :=
    ps_s1_loop hc p 1 le_rfl s5 hs5pc
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      ((hs5pr4 .x19 (by simp)).trans hs4_19)
  -- 5. Jump back to `CODE_pack_sig[200]` (`SG_PC_pack_sig + 0x320#64`)
  have hj1 := hts_j hc.horner 101 0xdecff06f#32 0x1ff5ec#21 rfl rfl s6 hs6pc
  set s7 := s6.setPC (s6.pc + signExtend21 0x1ff5ec#21)
  have hs7pc : s7.pc = SG_PC_pack_sig + 0x320#64 := by dsimp only [s7, MachineState.setPC]; rw [hs6pc]; decide
  have hs7r : ∀ r, s7.getReg r = s6.getReg r := fun _ => MachineState.getReg_setPC
  have hs7m : ∀ a, s7.getMem a = s6.getMem a := fun _ => MachineState.getMem_setPC
  have hs7_19 : s7.getReg .x19 = ADDR_SMALL_DIGS :=
    (hs7r .x19).trans ((hs6pr5 .x19 (by decide)).trans ((hs5pr4 .x19 (by simp)).trans hs4_19))
  -- 6. 11 head radices (`10..0`)
  have hstHI := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 200 3 (by decide)) s7 hs7pc (by trivial)
  set s8 := psHHeadIniSym.res.st.toState s7 (psHHeadIniSym.res.pc.eval s7 + ((SG_PC_pack_sig + 0x320#64) - 0x1000#64))
  have hs8pc : s8.pc = SG_PC_pack_sig + 0x32c#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off SG_PC_pack_sig 0x320#64 0x100c#64 0x32c#64 (by decide)
  have hs8pr7 : RegsPreserved [.x9, .x18] s7 s8 := regsPreserved_of_sym psPresHHeadIni s7 _
  have hs8m7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil psMemHHeadIni s7 _
  obtain ⟨t, hst5, htpc, htpr8, htm8, htG⟩ :=
    ps_hhead_loop_cond hc p 10 le_rfl s8 hs8pc
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [psHHeadIniSym.res, RegFile.get, E.eval]; decide)
      ((hs8pr7 .x19 (by simp)).trans hs7_19)
  have hm08 : MemEqOutside [(0x1800, 0x1960)] s s8 := fun a ha =>
    (hs8m7 a).trans ((hs7m a).trans ((hs6m5 a ha).trans ((hs5m4 a).trans
      ((hs4m3 a ha).trans ((hs3m2 a).trans ((hs2m a ha).trans ((hs1m a ha).trans (hs0m a))))))))
  have hmAll : MemEqOutside [(0x1800, 0x1960)] s t := hm08.trans htm8
  have hprAll : RegsPreserved (.x9 :: .x18 :: callerClob) s t := by
    have p0 : RegsPreserved (.x9 :: .x18 :: callerClob) s s0 := fun r _ => hs0r r
    have p1 : RegsPreserved (.x9 :: .x18 :: callerClob) s0 s1 := hs1pr.sgWeaken (by decide)
    have p2 : RegsPreserved (.x9 :: .x18 :: callerClob) s1 s2 := hs2pr.sgWeaken (by decide)
    have p3 : RegsPreserved (.x9 :: .x18 :: callerClob) s2 s3 := hs3pr2.sgWeaken (by decide)
    have p4 : RegsPreserved (.x9 :: .x18 :: callerClob) s3 s4 := hs4pr3.sgWeaken (by decide)
    have p5 : RegsPreserved (.x9 :: .x18 :: callerClob) s4 s5 := hs5pr4.sgWeaken (by decide)
    have p6 : RegsPreserved (.x9 :: .x18 :: callerClob) s5 s6 := hs6pr5.sgWeaken (by decide)
    have p7 : RegsPreserved (.x9 :: .x18 :: callerClob) s6 s7 := fun r _ => hs7r r
    have p8 : RegsPreserved (.x9 :: .x18 :: callerClob) s7 s8 := hs8pr7.sgWeaken (by decide)
    have p9 : RegsPreserved (.x9 :: .x18 :: callerClob) s8 t := htpr8.sgWeaken (by decide)
    exact ((((((((p0.sgComp p1).sgComp p2).sgComp p3).sgComp p4).sgComp p5).sgComp p6).sgComp p7).sgComp p8).sgComp p9
  refine ⟨t, Steps.of_eq (((((((((hj0.trans hst1).trans hst2).trans hstCI).trans hst3).trans hstSI).trans hst4).trans hj1).trans hstHI).trans hst5)
      (by dsimp only [psChInitSym.res, psS1InitSym.res, psHHeadIniSym.res])
      (by dsimp only [psChInitSym.res, psS1InitSym.res, psHHeadIniSym.res]),
    htpc, hprAll, hmAll, fun hro hg => ?_⟩
  have tg0 : TailGood p 181 s0 := ⟨hg.1, fun k hk => (hs0m _).trans (hg.2.1 k hk),
    let ⟨ls, hl, hv⟩ := hg.2.2; ⟨ls, LimbsAt.of_memEq hl hs0m, hv⟩⟩
  have tg2 := hs2G (hs1G tg0)
  have tg3 : TailGood p 143 s3 := ⟨tg2.1, fun k hk => (hs3m2 _).trans (tg2.2.1 k hk),
    let ⟨ls, hl, hv⟩ := tg2.2.2; ⟨ls, LimbsAt.of_memEq hl hs3m2, hv⟩⟩
  have tg4 := hs4G tg3
  have tg5 : TailGood p 19 s5 := ⟨tg4.1, fun k hk => (hs5m4 _).trans (tg4.2.1 k hk),
    let ⟨ls, hl, hv⟩ := tg4.2.2; ⟨ls, LimbsAt.of_memEq hl hs5m4, hv⟩⟩
  have tg6 := hs6G tg5
  have tg8 : TailGood p 11 s8 := ⟨tg6.1, fun k hk => (hs8m7 _).trans ((hs7m _).trans (tg6.2.1 k hk)),
    let ⟨ls, hl, hv⟩ := tg6.2.2; ⟨ls, LimbsAt.of_memEq hl (fun a => (hs8m7 a).trans (hs7m a)), hv⟩⟩
  exact htG (hro.of_memEqOutside hm08 (fun r hr => by simp at hr; subst hr; decide)) tg8

theorem ps_horner_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64)
    (hro : RodataAt s) (hdg : SmallDigsAt s p)
    (hls : LimbsAt s (List.replicate 44 0)) (hval0 : FracCodec.ofLimbs (List.replicate 44 0) = 0)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 34600 ∧ cyc ≤ 45600 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRadList (smallDigitsOf p) := by
  obtain ⟨t, hst, htpc, htpr, htm, htG⟩ := ps_horner_cond hc p s hpc h19
  obtain ⟨-, -, ls', htls', htval'⟩ := htG hro ⟨hp, hdg, _, hls, hval0.trans (tailVal_181 p).symm⟩
  exact ⟨ls', _, _, t, hst, by decide, by decide, htpc, htpr, htm, htls', htval'⟩

theorem ps_horner_steps_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 34600 ∧ cyc ≤ 45600 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  obtain ⟨t, hst, htpc, htpr, htm, -⟩ :=
    ps_horner_cond hc ⟨0, fun _ => 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ s hpc h19
  exact ⟨_, _, t, hst, by decide, by decide, htpc, htpr, htm⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner
