import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
import ShrincsGolfCandidate.M167_2832.WotsSkip

/-!
# `M167_2832` PIS-2 Skip Check (`UnrankChkSpec.lean`)

Proves `unrank_chk_spec` (`CODE_unrank_chk`, 24 insns at `SG_PC_unrank_chk = 0x2ca4`), called only
from `ht_sign` idx 131. It runs `unrank_wots_mitm` on the rank in `a1/a2` (16-byte frame, so the stack
use reaches `sp - 128`), counts the chains `c < htL ly` (`s9`) whose digit is `≥ htW ly - 1` (`s10`),
which is `WotsSkip.seedDigits ly digs` (`seedDigits_eq_ucCnt`), and leaves through one of 3 exits:
- accept (`skipOK`, count `≤ 3`): `ret` to `ra`;
- fail (`¬ skipOK`, budget `mem[sp+168] = 0`): jump to `ra - 36`;
- skip (`¬ skipOK`, budget `k > 0`): store `k - 1` at `sp+168`, jump to `ra - 44`.
Bound: `UC_CYCLES = 57848` steps and cycles on every exit (b16 row: `unrankWotsMitM_spec` 57700).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.UnrankChkSpec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open scoped BigOperators

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. The digit count -/

/-- Number of `i < c` with `thr ≤ f i` (the prefix count accumulated in `t2`). -/
def ucCnt (f : Nat → Nat) (thr c : Nat) : Nat :=
  ∑ i ∈ Finset.range c, if thr ≤ f i then 1 else 0

theorem ucCnt_zero (f : Nat → Nat) (thr : Nat) : ucCnt f thr 0 = 0 := by
  simp [ucCnt]

theorem ucCnt_succ (f : Nat → Nat) (thr c : Nat) :
    ucCnt f thr (c + 1) = ucCnt f thr c + (if thr ≤ f c then 1 else 0) := by
  simp only [ucCnt, Finset.sum_range_succ]

theorem ucCnt_le (f : Nat → Nat) (thr c : Nat) : ucCnt f thr c ≤ c := by
  induction c with
  | zero => simp [ucCnt_zero]
  | succ c ih => rw [ucCnt_succ]; split <;> omega

/-- The machine count is the skip predicate's count. -/
theorem seedDigits_eq_ucCnt (l : Nat) (cw : WotsDigits) :
    WotsSkip.seedDigits l cw = ucCnt (wotsNat cw) (htW l - 1) (htL l) := by
  unfold WotsSkip.seedDigits ucCnt
  rw [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if htW l - 1 ≤ wotsNat cw i then 1 else 0) (htL l)

theorem wotsNat_lt64 (v : WotsDigits) (i : Nat) : wotsNat v i < 2 ^ 64 := by
  unfold wotsNat
  split
  · exact lt_trans (Fin.isLt _) (by norm_num)
  · norm_num

/-! ### 2. Single-step helpers (`jal ra`, `jalr x0, off(ra)`) and stack arithmetic -/

theorem uc_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec])

theorem uc_jalr0 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 12)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JALR .x0 .x1 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC ((s.getReg .x1 + signExtend12 imm) &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 imm)) =
      some (s.setPC ((s.getReg .x1 + signExtend12 imm) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem uc_steps_le_cycles {image : Image} {s t : MachineState} {st cyc : Nat}
    (h : Steps image s st cyc t) : st ≤ cyc := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have hi : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> omega
    omega

theorem uc_sp_sub (sp c : Word) (k : Nat) (hk : k ≤ sp.toNat) (hc : c.toNat + k = 2 ^ 64) :
    sp + c = BitVec.ofNat 64 (sp.toNat - k) := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64)]
  have h1 : sp.toNat + c.toNat = (sp.toNat - k) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem uc_sp_back16 (sp : Word) (h16 : 16 ≤ sp.toNat) :
    BitVec.ofNat 64 (sp.toNat - 16) + 16#64 = sp := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - 16 < 2 ^ 64)]
  have h1 : (16#64 : Word).toNat = 16 := rfl
  rw [h1, show sp.toNat - 16 + 16 = sp.toNat by omega, Nat.mod_eq_of_lt hlt]

/-! ### 3. Symbolic blocks -/

private def ucPre   : List (BitVec 32) := CODE_unrank_chk.take 2
private def ucPost  : List (BitVec 32) := (CODE_unrank_chk.drop 3).take 6
private def ucLd    : List (BitVec 32) := (CODE_unrank_chk.drop 9).take 2
private def ucInc   : List (BitVec 32) := (CODE_unrank_chk.drop 11).take 4
private def ucNoInc : List (BitVec 32) := (CODE_unrank_chk.drop 12).take 3
private def ucChk   : List (BitVec 32) := (CODE_unrank_chk.drop 15).take 2
private def ucBud   : List (BitVec 32) := (CODE_unrank_chk.drop 17).take 2
private def ucDec   : List (BitVec 32) := (CODE_unrank_chk.drop 19).take 2

shrincs_block ucPreSym   := symRun {} ucPre   0x1000#64 4
shrincs_block ucPostSym  := symRun {} ucPost  0x1000#64 8
shrincs_block ucLdSym    := symRun {} ucLd    0x1000#64 4
shrincs_block ucIncSym   := symRun {} ucInc   0x1000#64 6
shrincs_block ucNoIncSym := symRun {} ucNoInc 0x1000#64 5
shrincs_block ucChkSym   := symRun {} ucChk   0x1000#64 4
shrincs_block ucBudSym   := symRun {} ucBud   0x1000#64 4
shrincs_block ucDecSym   := symRun {} ucDec   0x1000#64 4

private theorem ucIndepPre   : allPcIndep ucPre   = true := rfl
private theorem ucIndepPost  : allPcIndep ucPost  = true := rfl
private theorem ucIndepLd    : allPcIndep ucLd    = true := rfl
private theorem ucIndepInc   : allPcIndep ucInc   = true := rfl
private theorem ucIndepNoInc : allPcIndep ucNoInc = true := rfl
private theorem ucIndepChk   : allPcIndep ucChk   = true := rfl
private theorem ucIndepBud   : allPcIndep ucBud   = true := rfl
private theorem ucIndepDec   : allPcIndep ucDec   = true := rfl

private theorem ucPresPre   : regFilePreserved [.x2] ucPreSym.res.st.regs = true := rfl
private theorem ucPresPost  : regFilePreserved [.x1, .x2, .x5, .x6, .x7] ucPostSym.res.st.regs = true := rfl
private theorem ucPresLd    : regFilePreserved [.x28] ucLdSym.res.st.regs = true := rfl
private theorem ucPresInc   : regFilePreserved [.x5, .x6, .x7] ucIncSym.res.st.regs = true := rfl
private theorem ucPresNoInc : regFilePreserved [.x5, .x6] ucNoIncSym.res.st.regs = true := rfl
private theorem ucPresChk   : regFilePreserved [.x28] ucChkSym.res.st.regs = true := rfl
private theorem ucPresBud   : regFilePreserved [.x29] ucBudSym.res.st.regs = true := rfl
private theorem ucPresDec   : regFilePreserved [.x29] ucDecSym.res.st.regs = true := rfl

private theorem ucMemPost  : ucPostSym.res.st.mem = [] := rfl
private theorem ucMemLd    : ucLdSym.res.st.mem = [] := rfl
private theorem ucMemInc   : ucIncSym.res.st.mem = [] := rfl
private theorem ucMemNoInc : ucNoIncSym.res.st.mem = [] := rfl
private theorem ucMemChk   : ucChkSym.res.st.mem = [] := rfl
private theorem ucMemBud   : ucBudSym.res.st.mem = [] := rfl

/-! ### 4. The count loop (`9..14`) -/

private theorem uc_digs_toNat (c : Nat) (hc : c < 64) :
    (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega

private theorem uc_digs_next (c : Nat) :
    ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) + 8#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) := by
  rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
    show 8 * c + 8 = 8 * (c + 1) by ring]

private theorem uc_ofNat_succ (c : Nat) (hc : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem uc_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem uc_loop {image : Image} (huc : CodeAt image SG_PC_unrank_chk CODE_unrank_chk)
    (f : Nat → Nat) (thr L : Nat) (hL : L ≤ 22) (hthr : thr < 2 ^ 64) (hf : ∀ i, f i < 2 ^ 64) :
    ∀ (rem c : Nat), c + rem = L → 0 < rem →
      ∀ (s : MachineState),
        s.pc = SG_PC_unrank_chk + 0x24#64 →
        s.getReg .x5 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) →
        s.getReg .x6 = BitVec.ofNat 64 c →
        s.getReg .x7 = BitVec.ofNat 64 (ucCnt f thr c) →
        s.getReg .x25 = BitVec.ofNat 64 L →
        s.getReg .x26 = BitVec.ofNat 64 thr →
        (∀ i < L, s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (f i)) →
        ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 6 * rem ∧ cyc ≤ 6 * rem ∧
          t.pc = SG_PC_unrank_chk + 0x3c#64 ∧
          t.getReg .x7 = BitVec.ofNat 64 (ucCnt f thr L) ∧
          RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_unrank_chk
  intro rem
  induction rem with
  | zero => intro c _ h0; omega
  | succ rem' ih =>
    intro c hsum _ s hpc h5 h6 h7 h25 h26 hmem
    have hcL : c < L := by omega
    have hdN := uc_digs_toNat c (by omega)
    have hcntLt : ucCnt f thr c < 2 ^ 64 := lt_of_le_of_lt (ucCnt_le f thr c) (by omega)
    have hcntLt1 : ucCnt f thr c + 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.succ_le_succ (ucCnt_le f thr c)) (by omega)
    -- 1. `ld t3,0(t0) ; bltu t3,s10,+8` (`9..10`)
    have hstL := symRun_reloc ucLdSym ucIndepLd (CodeAt.sub huc 9 2 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, ucLdSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [hdN]; omega) (by rw [hdN]; omega))
    set u1 := ucLdSym.res.st.toState s (ucLdSym.res.pc.eval s + ((base + 0x24#64) - 0x1000#64))
    have hu1pr : RegsPreserved [.x28] s u1 := regsPreserved_of_sym ucPresLd s _
    have hu1m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ucMemLd s _
    have hcmpL : BitVec.ult (s.getMem (s.getReg .x5)) (s.getReg .x26) = decide (f c < thr) := by
      rw [h5, hmem c hcL, h26]; exact uc_ult_ofNat _ _ (hf c) hthr
    have hc1 := uc_ofNat_succ c (by omega)
    by_cases hlt : f c < thr
    · -- no increment: `addi t0,t0,8 ; addi t1,t1,1 ; bltu t1,s9` (`12..14`)
      have hu1pc : u1.pc = base + 0x30#64 := by
        rw [SymState.toState_pc]; dsimp only [ucLdSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hcmpL]; simp [hlt])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x24#64 0x100c#64 0x30#64 (by decide)
      have hstN := symRun_reloc ucNoIncSym ucIndepNoInc (CodeAt.sub huc 12 3 (by decide)) u1 hu1pc (by trivial)
      set u2 := ucNoIncSym.res.st.toState u1 (ucNoIncSym.res.pc.eval u1 + ((base + 0x30#64) - 0x1000#64))
      have hu2pr : RegsPreserved [.x5, .x6] u1 u2 := regsPreserved_of_sym ucPresNoInc u1 _
      have hu2m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil ucMemNoInc u1 _
      have hu2_5 : u2.getReg .x5 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) := by
        rw [SymState.toState_getReg]; dsimp only [ucNoIncSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu1pr .x5 (by decide), h5, uc_digs_next]
      have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (c + 1) := by
        rw [SymState.toState_getReg]; dsimp only [ucNoIncSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu1pr .x6 (by decide), h6, hc1]
      have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (ucCnt f thr (c + 1)) := by
        rw [hu2pr .x7 (by decide), hu1pr .x7 (by decide), h7, ucCnt_succ, if_neg (by omega), Nat.add_zero]
      have hcmpN : BitVec.ult (u1.getReg .x6 + 1#64) (u1.getReg .x25) = decide (c + 1 < L) := by
        rw [hu1pr .x6 (by decide), h6, hc1, hu1pr .x25 (by decide), h25]
        exact uc_ult_ofNat _ _ (by omega) (by omega)
      have hu2pr_s : RegsPreserved [.x5, .x6, .x7, .x28] s u2 :=
        (hu1pr.sgWeaken (by decide)).sgComp (hu2pr.sgWeaken (by decide))
      have hu2m_s : ∀ a, u2.getMem a = s.getMem a := fun a => (hu2m a).trans (hu1m a)
      by_cases hr0 : rem' = 0
      · subst hr0
        have hcL1 : c + 1 = L := by omega
        have hu2pc : u2.pc = base + 0x3c#64 := by
          rw [SymState.toState_pc]; dsimp only [ucNoIncSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmpN]; simp; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x30#64 0x100c#64 0x3c#64 (by decide)
        refine ⟨_, _, u2, hstL.trans hstN, by dsimp only [ucLdSym.res, ucNoIncSym.res]; omega,
          by dsimp only [ucLdSym.res, ucNoIncSym.res]; omega, hu2pc, by rw [hu2_7, hcL1], hu2pr_s, hu2m_s⟩
      · have hu2pc : u2.pc = base + 0x24#64 := by
          rw [SymState.toState_pc]; dsimp only [ucNoIncSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmpN]; simp; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x30#64 0x0ff4#64 0x24#64 (by decide)
        obtain ⟨st', cyc', t, hst', hst'le, hcyc'le, htpc, ht7, htpr, htm⟩ :=
          ih (c + 1) (by omega) (by omega) u2 hu2pc hu2_5 hu2_6 hu2_7
            ((hu2pr .x25 (by decide)).trans ((hu1pr .x25 (by decide)).trans h25))
            ((hu2pr .x26 (by decide)).trans ((hu1pr .x26 (by decide)).trans h26))
            (fun i hi => (hu2m_s _).trans (hmem i hi))
        refine ⟨_, _, t, (hstL.trans hstN).trans hst', by dsimp only [ucLdSym.res, ucNoIncSym.res]; omega,
          by dsimp only [ucLdSym.res, ucNoIncSym.res]; omega, htpc, ht7, hu2pr_s.sgComp htpr,
          fun a => (htm a).trans (hu2m_s a)⟩
    · -- increment: `addi t2,t2,1 ; addi t0,t0,8 ; addi t1,t1,1 ; bltu t1,s9` (`11..14`)
      have hu1pc : u1.pc = base + 0x2c#64 := by
        rw [SymState.toState_pc]; dsimp only [ucLdSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hcmpL]; simp [hlt])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x24#64 0x1008#64 0x2c#64 (by decide)
      have hstN := symRun_reloc ucIncSym ucIndepInc (CodeAt.sub huc 11 4 (by decide)) u1 hu1pc (by trivial)
      set u2 := ucIncSym.res.st.toState u1 (ucIncSym.res.pc.eval u1 + ((base + 0x2c#64) - 0x1000#64))
      have hu2pr : RegsPreserved [.x5, .x6, .x7] u1 u2 := regsPreserved_of_sym ucPresInc u1 _
      have hu2m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil ucMemInc u1 _
      have hu2_5 : u2.getReg .x5 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (c + 1)) := by
        rw [SymState.toState_getReg]; dsimp only [ucIncSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu1pr .x5 (by decide), h5, uc_digs_next]
      have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (c + 1) := by
        rw [SymState.toState_getReg]; dsimp only [ucIncSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu1pr .x6 (by decide), h6, hc1]
      have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (ucCnt f thr (c + 1)) := by
        rw [SymState.toState_getReg]; dsimp only [ucIncSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu1pr .x7 (by decide), h7, ucCnt_succ, if_pos (by omega), uc_ofNat_succ _ hcntLt1]
      have hcmpN : BitVec.ult (u1.getReg .x6 + 1#64) (u1.getReg .x25) = decide (c + 1 < L) := by
        rw [hu1pr .x6 (by decide), h6, hc1, hu1pr .x25 (by decide), h25]
        exact uc_ult_ofNat _ _ (by omega) (by omega)
      have hu2pr_s : RegsPreserved [.x5, .x6, .x7, .x28] s u2 :=
        (hu1pr.sgWeaken (by decide)).sgComp (hu2pr.sgWeaken (by decide))
      have hu2m_s : ∀ a, u2.getMem a = s.getMem a := fun a => (hu2m a).trans (hu1m a)
      by_cases hr0 : rem' = 0
      · subst hr0
        have hcL1 : c + 1 = L := by omega
        have hu2pc : u2.pc = base + 0x3c#64 := by
          rw [SymState.toState_pc]; dsimp only [ucIncSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmpN]; simp; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x2c#64 0x1010#64 0x3c#64 (by decide)
        refine ⟨_, _, u2, hstL.trans hstN, by dsimp only [ucLdSym.res, ucIncSym.res]; omega,
          by dsimp only [ucLdSym.res, ucIncSym.res]; omega, hu2pc, by rw [hu2_7, hcL1], hu2pr_s, hu2m_s⟩
      · have hu2pc : u2.pc = base + 0x24#64 := by
          rw [SymState.toState_pc]; dsimp only [ucIncSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmpN]; simp; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x2c#64 0x0ff8#64 0x24#64 (by decide)
        obtain ⟨st', cyc', t, hst', hst'le, hcyc'le, htpc, ht7, htpr, htm⟩ :=
          ih (c + 1) (by omega) (by omega) u2 hu2pc hu2_5 hu2_6 hu2_7
            ((hu2pr .x25 (by decide)).trans ((hu1pr .x25 (by decide)).trans h25))
            ((hu2pr .x26 (by decide)).trans ((hu1pr .x26 (by decide)).trans h26))
            (fun i hi => (hu2m_s _).trans (hmem i hi))
        refine ⟨_, _, t, (hstL.trans hstN).trans hst', by dsimp only [ucLdSym.res, ucIncSym.res]; omega,
          by dsimp only [ucLdSym.res, ucIncSym.res]; omega, htpc, ht7, hu2pr_s.sgComp htpr,
          fun a => (htm a).trans (hu2m_s a)⟩

/-- Budget decrement `addi t4,t4,-1` on `k ≥ 1`. -/
theorem uc_bv_dec (k : Nat) (hk0 : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk, bv_ofNat_toNat_of_lt (by omega : k - 1 < 2 ^ 64),
    show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
    show k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ### 5. `unrank_chk` specification (3 exits) -/

/-- Steps / cycles of one `unrank_chk` call on any exit: `2 + 1 + 57700 + 6 + 6 * 22 + 2 + 2 + 2 + 1`
(`unrankWotsMitM_spec` at the b16 row: 57700). -/
abbrev UC_CYCLES : Nat := 57848

/-- Memory written by `unrank_chk` (all exits): stack frame down to `sp - 128`, the digit buffer, and
the skip budget slot `sp + 168` of the `ht_sign` frame. -/
def ucRange (sp : Word) : List (Nat × Nat) :=
  [(sp.toNat - 128, sp.toNat), (0x1260, 0x1320), (sp.toNat + 168, sp.toNat + 176)]

theorem unrank_chk_spec {image : Image}
    (huc : CodeAt image SG_PC_unrank_chk CODE_unrank_chk)
    (huwm : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm_SG)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (hsplit : CodeAt image SG_PC_wots_mitm_split_c2 CODE_wots_mitm_split_c2)
    (hleft  : CodeAt image SG_PC_wots_unrank_left_c2 CODE_wots_unrank_left_c2)
    (hright : CodeAt image SG_PC_wots_unrank_right_c2 CODE_wots_unrank_right_c2)
    (hs1    : CodeAt image SG_PC_wots_s1_idxs CODE_wots_s1_idxs)
    (ly rank k : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly) (hk : k < 2 ^ 64)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 128 ≤ sp.toNat)
    (hspHi : sp.toNat + 176 ≤ CKPT_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_chk)
    (hro : RodataAt s)
    (hck : CkptAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 397)
    (hdpB : Dp0TableAt s ADDR_DP0_B 10 65 520)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1))
    (hbud : s.getMem (sp + 168#64) = BitVec.ofNat 64 k) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ UC_CYCLES ∧ cyc ≤ UC_CYCLES ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (ucRange sp) s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 20 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) ∧
      (WotsSkip.skipOK ly digs = true →
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getMem (sp + 168#64) = BitVec.ofNat 64 k) ∧
      (WotsSkip.skipOK ly digs = false → k = 0 →
        t.pc = (s.getReg .x1 + 0xffffffffffffffdc#64) &&& ~~~1#64 ∧
        t.getMem (sp + 168#64) = BitVec.ofNat 64 k) ∧
      (WotsSkip.skipOK ly digs = false → 0 < k →
        t.pc = (s.getReg .x1 + 0xffffffffffffffd4#64) &&& ~~~1#64 ∧
        t.getMem (sp + 168#64) = BitVec.ofNat 64 (k - 1)) := by
  intro digs
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hckLo : CKPT_LO = 0xfff580 := rfl
  set base := SG_PC_unrank_chk with hbase
  have hspLt := sp.isLt
  have hsp16 : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) :=
    uc_sp_sub sp _ 16 (by omega) (by decide)
  have hsp16N : (BitVec.ofNat 64 (sp.toNat - 16)).toNat = sp.toNat - 16 := bv_ofNat_toNat_of_lt (by omega)
  have h168N : (sp + 168#64).toNat = sp.toNat + 168 := by
    rw [BitVec.toNat_add, show (168#64 : Word).toNat = 168 from rfl, Nat.mod_eq_of_lt (by omega)]
  -- 1. Prologue `addi sp,sp,-16 ; sd ra,0(sp)` (`0..1`)
  have hst1 := symRun_reloc ucPreSym ucIndepPre (CodeAt.sub huc 0 2 (by decide)) s (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, ucPreSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp, hsp16]
        exact accessValid_of_align8 (by rw [hsp16N]; omega) (by rw [hsp16N]; omega))
  set s1 := ucPreSym.res.st.toState s (ucPreSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 8#64 := by
    rw [SymState.toState_pc]; dsimp only [ucPreSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 8#64
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym ucPresPre s _
  have hs1_2 : s1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [SymState.toState_getReg]; dsimp only [ucPreSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsp, hsp16]
  have hs1m : MemEqOutside [(sp.toNat - 16, sp.toNat - 8)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [ucPreSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hsp, hsp16]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp16N] at h; omega)
  have hs1_ra : s1.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    rw [SymState.toState_getMem]; dsimp only [ucPreSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp, hsp16])]; rfl
  -- 2. `jal ra, unrank_wots_mitm` (`2`)
  have hjal := uc_jal huc 2 0xd50ff0ef#32 0x1ff550#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ff550#21)
  have hs2pc : s2.pc = SG_PC_unrank_wots_mitm := by
    dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0xc#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_2]
  have hs2r : ∀ r, r ≠ .x1 → r ≠ .x2 → s2.getReg r = s.getReg r := fun r h1 h2 => by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
    exact hs1pr r (by simp [h2])
  have hs2m : MemEqOutside [(sp.toNat - 16, sp.toNat - 8)] s s2 := fun a ha => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1m a ha
  have hro2 : RodataAt s2 := hro.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; omega)
  have hck2 : CkptAt s2 := hck.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; omega)
  have hdpA2 : Dp0TableAt s2 ADDR_DP0_A 11 43 397 :=
    hdpA.of_memEqOutside hs2m (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES])
      (fun r hr => by simp at hr; subst hr; simp [ADDR_DP0_A]; omega)
  have hdpB2 : Dp0TableAt s2 ADDR_DP0_B 10 65 520 :=
    hdpB.of_memEqOutside hs2m (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES])
      (fun r hr => by simp at hr; subst hr; simp [ADDR_DP0_B]; omega)
  have hcum2 : CumATableAt s2 := hcum.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; omega)
  -- 3. `unrank_wots_mitm`
  obtain ⟨stU, cycU, t, hstU, hstUle, hcycU, htpc, htpr2, htm2, htdigs, htz21, hts1i0, hts1i1⟩ :=
    unrankWotsMitM_spec huwm hdm hsplit hleft hright hs1 ly rank hly hrk s2 hs2pc hro2 hck2 hdpA2 hdpB2 hcum2
      (by rw [hs2_2, hsp16N]; omega) (by rw [hs2_2, hsp16N]; omega) (by rw [hs2_2, hsp16N]; omega)
      (by rw [hs2r .x10 (by decide) (by decide), ha0])
      (by rw [hs2r .x11 (by decide) (by decide), ha1])
      (by rw [hs2r .x12 (by decide) (by decide), ha2])
  rw [hs2_2, hsp16N] at htm2
  have htpc' : t.pc = base + 0xc#64 := by rw [htpc, hs2_ra]; decide
  have ht_2 : t.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := (htpr2 .x2 (by decide)).trans hs2_2
  have ht_ra : t.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    rw [htm2 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (rw [hsp16N]; omega))]
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1_ra
  -- memory: `s` versus `t`
  have htm_s0 : MemEqOutside [(sp.toNat - 128, sp.toNat), (0x1260, 0x1320)] s t := fun a ha => by
    have hA := ha (sp.toNat - 128, sp.toNat) (by simp)
    have hB := ha (0x1260, 0x1320) (by simp)
    dsimp only at hA hB
    have h1 : t.getMem a = s2.getMem a := htm2 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; exact hB)
    rw [h1]; exact hs2m a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      dsimp only; omega)
  have htm_s : MemEqOutside (ucRange sp) s t := htm_s0.sgWeaken (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
  -- 4. `ld ra,0(sp) ; addi sp,sp,16 ; t0 = DIGS ; t1 = t2 = 0` (`3..8`)
  have hst2 := symRun_reloc ucPostSym ucIndepPost (CodeAt.sub huc 3 6 (by decide)) t htpc'
    (by dsimp only [Result.obligs, Oblig.all, ucPostSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [ht_2, BitVec.add_zero]
        exact accessValid_of_align8 (by rw [hsp16N]; omega) (by rw [hsp16N]; omega))
  set u := ucPostSym.res.st.toState t (ucPostSym.res.pc.eval t + ((base + 0xc#64) - 0x1000#64))
  have hupc : u.pc = base + 0x24#64 := by
    rw [SymState.toState_pc]; dsimp only [ucPostSym.res, E.eval]
    exact bv_reloc_off base 0xc#64 0x1018#64 0x24#64 (by decide)
  have hupr : RegsPreserved [.x1, .x2, .x5, .x6, .x7] t u := regsPreserved_of_sym ucPresPost t _
  have hum : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil ucMemPost t _
  have hu_1 : u.getReg .x1 = s.getReg .x1 := by
    rw [SymState.toState_getReg]; dsimp only [ucPostSym.res, RegFile.get, E.eval, Addr.eval]
    rw [ht_2]; exact ht_ra
  have hu_2 : u.getReg .x2 = sp := by
    rw [SymState.toState_getReg]; dsimp only [ucPostSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ht_2]; exact uc_sp_back16 sp (by omega)
  have hu_5 : u.getReg .x5 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * 0) := by
    rw [SymState.toState_getReg]; dsimp only [ucPostSym.res, RegFile.get, E.eval]; decide
  have hu_6 : u.getReg .x6 = BitVec.ofNat 64 0 := by
    rw [SymState.toState_getReg]; dsimp only [ucPostSym.res, RegFile.get, E.eval]; try decide
  have hu_7 : u.getReg .x7 = BitVec.ofNat 64 (ucCnt (wotsNat digs) (htW ly - 1) 0) := by
    rw [ucCnt_zero, SymState.toState_getReg]; dsimp only [ucPostSym.res, RegFile.get, E.eval]; try decide
  have hur : ∀ r, r ∉ callerClob → r ≠ .x2 → u.getReg r = s.getReg r := fun r hr hr2 => by
    have hr1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
    rw [hupr r (by revert hr hr2; cases r <;> decide), htpr2 r hr, hs2r r hr1 hr2]
  have hu_25 : u.getReg .x25 = BitVec.ofNat 64 (htL ly) := (hur .x25 (by decide) (by decide)).trans h25
  have hu_26 : u.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) := (hur .x26 (by decide) (by decide)).trans h26
  have hu_bud : u.getMem (sp + 168#64) = BitVec.ofNat 64 k := by
    rw [hum, htm_s0 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (right; dsimp only; rw [h168N]; omega))]
    exact hbud
  have hu_digs : WotsDigsInMem u digs (htL ly) := fun c hc => (hum _).trans (htdigs c hc)
  have hu_z21 : htL ly = 20 → u.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64 := fun h => (hum _).trans (htz21 h)
  have hu_s1i0 : u.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) :=
    (hum _).trans hts1i0
  have hu_s1i1 : u.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) :=
    (hum _).trans hts1i1
  -- 5. Count loop (`9..14`)
  have hL22 := htL_le_22 ly
  have hLpos : 0 < htL ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hthr : htW ly - 1 < 2 ^ 64 := by have := htW_le_128 ly; omega
  obtain ⟨stL, cycL, sv, hstL, hstLle, hcycLle, hsvpc, hsv7, hsvpr, hsvm⟩ :=
    uc_loop huc (wotsNat digs) (htW ly - 1) (htL ly) hL22 hthr (wotsNat_lt64 digs)
      (htL ly) 0 (by omega) hLpos u hupc hu_5 hu_6 hu_7 hu_25 hu_26 hu_digs
  rw [← seedDigits_eq_ucCnt] at hsv7
  have hsdLt : WotsSkip.seedDigits ly digs < 2 ^ 64 := by
    rw [seedDigits_eq_ucCnt]; exact lt_of_le_of_lt (ucCnt_le _ _ _) (by omega)
  have hsv_2 : sv.getReg .x2 = sp := (hsvpr .x2 (by decide)).trans hu_2
  have hsv_1 : sv.getReg .x1 = s.getReg .x1 := (hsvpr .x1 (by decide)).trans hu_1
  -- 6. `addi t3,zero,3 ; bgeu t3,t2,+28` (`15..16`)
  have hst4 := symRun_reloc ucChkSym ucIndepChk (CodeAt.sub huc 15 2 (by decide)) sv hsvpc (by trivial)
  set sw := ucChkSym.res.st.toState sv (ucChkSym.res.pc.eval sv + ((base + 0x3c#64) - 0x1000#64))
  have hswpr : RegsPreserved [.x28] sv sw := regsPreserved_of_sym ucPresChk sv _
  have hswm : ∀ a, sw.getMem a = u.getMem a := fun a =>
    (SymState.memEq_of_nil ucMemChk sv _ a).trans (hsvm a)
  have hsw_r : ∀ r, r ∉ callerClob → sw.getReg r = s.getReg r := fun r hr => by
    have h28 : r ≠ .x28 := fun h => hr (h ▸ by decide)
    rw [hswpr r (by simp [h28]), hsvpr r (by revert hr; cases r <;> decide)]
    by_cases hr2 : r = .x2
    · subst hr2; rw [hu_2, hsp]
    · exact hur r hr hr2
  have hsw_1 : sw.getReg .x1 = s.getReg .x1 := (hswpr .x1 (by decide)).trans hsv_1
  have hsw_2 : sw.getReg .x2 = sp := (hswpr .x2 (by decide)).trans hsv_2
  have hcost : ∀ x : Nat, x ≤ 5 →
      ucPreSym.res.steps + (1 + (stU + (ucPostSym.res.steps + (stL + (ucChkSym.res.steps + x))))) ≤ UC_CYCLES ∧
      ucPreSym.res.cycles + (1 + (cycU + (ucPostSym.res.cycles + (cycL + (ucChkSym.res.cycles + x))))) ≤ UC_CYCLES := by
    intro x hx
    simp only [UC_CYCLES]; dsimp only [ucPreSym.res, ucPostSym.res, ucChkSym.res]; omega
  by_cases hok : WotsSkip.seedDigits ly digs ≤ 3
  · -- ACCEPT: `ret` (`23`)
    have hskip : WotsSkip.skipOK ly digs = true := (WotsSkip.skipOK_iff ly digs).mpr hok
    have hswpc : sw.pc = base + 0x5c#64 := by
      rw [SymState.toState_pc]; dsimp only [ucChkSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [hsv7]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hsdLt]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x3c#64 0x1020#64 0x5c#64 (by decide)
    have hret := Steps.of_ret huc 23 rfl sw hswpc
    obtain ⟨hcs, hcc⟩ := hcost 1 (by omega)
    refine ⟨_, _, sw.setPC (sw.getReg .x1 &&& ~~~1#64),
      hst1.trans (hjal.trans (hstU.trans (hst2.trans (hstL.trans (hst4.trans hret))))), hcs, hcc,
      fun r hr => by rw [MachineState.getReg_setPC]; exact hsw_r r hr,
      fun a ha => by rw [MachineState.getMem_setPC, hswm a, hum a]; exact htm_s a ha,
      fun c hc => by rw [MachineState.getMem_setPC, hswm]; exact hu_digs c hc,
      fun h20 => by rw [MachineState.getMem_setPC, hswm]; exact hu_z21 h20,
      by rw [MachineState.getMem_setPC, hswm]; exact hu_s1i0,
      by rw [MachineState.getMem_setPC, hswm]; exact hu_s1i1,
      fun _ => ⟨by show sw.getReg .x1 &&& ~~~1#64 = _; rw [hsw_1],
                by rw [MachineState.getMem_setPC, hswm]; exact hu_bud⟩,
      fun h => absurd (hskip.symm.trans h) (by decide),
      fun h => absurd (hskip.symm.trans h) (by decide)⟩
  · have hskip : WotsSkip.skipOK ly digs = false := by
      cases h : WotsSkip.skipOK ly digs
      · rfl
      · exact absurd ((WotsSkip.skipOK_iff ly digs).mp h) hok
    have hswpc : sw.pc = base + 0x44#64 := by
      rw [SymState.toState_pc]; dsimp only [ucChkSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [hsv7]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hsdLt]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x3c#64 0x1008#64 0x44#64 (by decide)
    -- 7. `ld t4,168(sp) ; beq t4,zero,+16` (`17..18`)
    have hst5 := symRun_reloc ucBudSym ucIndepBud (CodeAt.sub huc 17 2 (by decide)) sw hswpc
      (by dsimp only [Result.obligs, Oblig.all, ucBudSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hsw_2]
          exact accessValid_of_align8 (by rw [h168N]; omega) (by rw [h168N]; omega))
    set sx := ucBudSym.res.st.toState sw (ucBudSym.res.pc.eval sw + ((base + 0x44#64) - 0x1000#64))
    have hsxpr : RegsPreserved [.x29] sw sx := regsPreserved_of_sym ucPresBud sw _
    have hsxm : ∀ a, sx.getMem a = u.getMem a := fun a =>
      (SymState.memEq_of_nil ucMemBud sw _ a).trans (hswm a)
    have hsx_r : ∀ r, r ∉ callerClob → sx.getReg r = s.getReg r := fun r hr => by
      have h29 : r ≠ .x29 := fun h => hr (h ▸ by decide)
      rw [hsxpr r (by simp [h29])]; exact hsw_r r hr
    have hsx_1 : sx.getReg .x1 = s.getReg .x1 := (hsxpr .x1 (by decide)).trans hsw_1
    have hsx_2 : sx.getReg .x2 = sp := (hsxpr .x2 (by decide)).trans hsw_2
    have hsw_bud : sw.getMem (sw.getReg .x2 + 168#64) = BitVec.ofNat 64 k := by
      rw [hsw_2, hswm]; exact hu_bud
    have hsx_29 : sx.getReg .x29 = BitVec.ofNat 64 k := by
      rw [SymState.toState_getReg]; dsimp only [ucBudSym.res, RegFile.get, E.eval, BinOp.eval]
      exact hsw_bud
    by_cases hk0 : k = 0
    · -- FAIL: `jalr x0,-36(ra)` (`22`)
      have hsxpc : sx.pc = base + 0x58#64 := by
        rw [SymState.toState_pc]; dsimp only [ucBudSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hsw_bud, hk0]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x44#64 0x1014#64 0x58#64 (by decide)
      have hjr := uc_jalr0 huc 22 0xfdc08067#32 0xfdc#12 rfl rfl sx hsxpc
      have hse : signExtend12 0xfdc#12 = 0xffffffffffffffdc#64 := by decide
      obtain ⟨hcs, hcc⟩ := hcost 3 (by omega)
      refine ⟨_, _, sx.setPC ((sx.getReg .x1 + signExtend12 0xfdc#12) &&& ~~~1#64),
        hst1.trans (hjal.trans (hstU.trans (hst2.trans (hstL.trans (hst4.trans (hst5.trans hjr)))))),
        by dsimp only [ucBudSym.res] at hcs ⊢; omega, by dsimp only [ucBudSym.res] at hcc ⊢; omega,
        fun r hr => by rw [MachineState.getReg_setPC]; exact hsx_r r hr,
        fun a ha => by rw [MachineState.getMem_setPC, hsxm a, hum a]; exact htm_s a ha,
        fun c hc => by rw [MachineState.getMem_setPC, hsxm]; exact hu_digs c hc,
        fun h20 => by rw [MachineState.getMem_setPC, hsxm]; exact hu_z21 h20,
        by rw [MachineState.getMem_setPC, hsxm]; exact hu_s1i0,
        by rw [MachineState.getMem_setPC, hsxm]; exact hu_s1i1,
        fun h => absurd (hskip.symm.trans h) (by decide),
        fun _ _ => ⟨by show (sx.getReg .x1 + signExtend12 0xfdc#12) &&& ~~~1#64 = _; rw [hsx_1, hse],
                    by rw [MachineState.getMem_setPC, hsxm]; exact hu_bud⟩,
        fun _ h => absurd hk0 (by omega)⟩
    · -- SKIP: `addi t4,t4,-1 ; sd t4,168(sp)` (`19..20`), `jalr x0,-44(ra)` (`21`)
      have hsxpc : sx.pc = base + 0x4c#64 := by
        rw [SymState.toState_pc]; dsimp only [ucBudSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hsw_bud]
          have hne : BitVec.ofNat 64 k ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt hk] at this; exact hk0 this
          simp [hne])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x44#64 0x1008#64 0x4c#64 (by decide)
      have hst6 := symRun_reloc ucDecSym ucIndepDec (CodeAt.sub huc 19 2 (by decide)) sx hsxpc
        (by dsimp only [Result.obligs, Oblig.all, ucDecSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hsx_2]
            exact accessValid_of_align8 (by rw [h168N]; omega) (by rw [h168N]; omega))
      set sy := ucDecSym.res.st.toState sx (ucDecSym.res.pc.eval sx + ((base + 0x4c#64) - 0x1000#64))
      have hsypc : sy.pc = base + 0x54#64 := by
        rw [SymState.toState_pc]; dsimp only [ucDecSym.res, E.eval]
        exact bv_reloc_off base 0x4c#64 0x1008#64 0x54#64 (by decide)
      have hsypr : RegsPreserved [.x29] sx sy := regsPreserved_of_sym ucPresDec sx _
      have hsym : MemEqOutside [(sp.toNat + 168, sp.toNat + 176)] sx sy := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [ucDecSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        dsimp only [Addr.eval, E.eval]; rw [hsx_2]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [h168N] at h; omega)
      have hsy_bud : sy.getMem (sp + 168#64) = BitVec.ofNat 64 (k - 1) := by
        rw [SymState.toState_getMem]; dsimp only [ucDecSym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsx_2])]
        dsimp only [E.eval, BinOp.eval]; rw [hsx_29]
        exact uc_bv_dec k (Nat.pos_of_ne_zero hk0) hk
      have hsy_x : ∀ a, (∀ r ∈ [(sp.toNat + 168, sp.toNat + 176)], a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
          sy.getMem a = u.getMem a := fun a ha => (hsym a ha).trans (hsxm a)
      have hsy_r : ∀ r, r ∉ callerClob → sy.getReg r = s.getReg r := fun r hr => by
        have h29 : r ≠ .x29 := fun h => hr (h ▸ by decide)
        rw [hsypr r (by simp [h29])]; exact hsx_r r hr
      have hsy_1 : sy.getReg .x1 = s.getReg .x1 := (hsypr .x1 (by decide)).trans hsx_1
      have hjr := uc_jalr0 huc 21 0xfd408067#32 0xfd4#12 rfl rfl sy hsypc
      have hse : signExtend12 0xfd4#12 = 0xffffffffffffffd4#64 := by decide
      have hdigsOut : ∀ c < htL ly, ∀ r ∈ [(sp.toNat + 168, sp.toNat + 176)],
          (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat < r.1 ∨
          r.2 ≤ (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat := fun c hc r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        left; dsimp only; rw [uc_digs_toNat c (by omega)]; omega
      obtain ⟨hcs, hcc⟩ := hcost 5 (by omega)
      refine ⟨_, _, sy.setPC ((sy.getReg .x1 + signExtend12 0xfd4#12) &&& ~~~1#64),
        hst1.trans (hjal.trans (hstU.trans (hst2.trans (hstL.trans (hst4.trans
          (hst5.trans (hst6.trans hjr))))))),
        by dsimp only [ucBudSym.res, ucDecSym.res] at hcs ⊢; omega,
        by dsimp only [ucBudSym.res, ucDecSym.res] at hcc ⊢; omega,
        fun r hr => by rw [MachineState.getReg_setPC]; exact hsy_r r hr,
        fun a ha => by
          rw [MachineState.getMem_setPC, hsy_x a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            exact ha _ (by simp [ucRange])), hum a]
          exact htm_s a ha,
        fun c hc => by
          rw [MachineState.getMem_setPC, hsy_x _ (hdigsOut c hc)]; exact hu_digs c hc,
        fun h20 => by
          rw [MachineState.getMem_setPC, hsy_x _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            left; dsimp only; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega)]
          exact hu_z21 h20,
        by
          rw [MachineState.getMem_setPC, hsy_x _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            left; dsimp only; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega)]
          exact hu_s1i0,
        by
          rw [MachineState.getMem_setPC, hsy_x _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            left; dsimp only; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega)]
          exact hu_s1i1,
        fun h => absurd (hskip.symm.trans h) (by decide),
        fun _ h => absurd h hk0,
        fun _ _ => ⟨by show (sy.getReg .x1 + signExtend12 0xfd4#12) &&& ~~~1#64 = _; rw [hsy_1, hse],
                    by rw [MachineState.getMem_setPC]; exact hsy_bud⟩⟩

end ShrincsGolfCandidate.M167_2832.Machine.UnrankChkSpec
