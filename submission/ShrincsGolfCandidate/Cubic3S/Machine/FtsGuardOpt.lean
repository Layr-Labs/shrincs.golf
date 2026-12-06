import ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-!
# `Cubic3S` Sign `fts_guard_opt` Machine Refinement (`FtsGuardOpt.lean`)

Exact `SimRun` refinement for `SG_CODE_fts_guard_opt` (`25` insns at `0x1a98#64`):
- When `isSave = false` (`a3 = 0`): tail-calls `run_chain` for `cap` steps (`0..cap-1`).
- When `isSave = true` (`a3 = 1`): runs `0..cap-dVal-1`, saves midpoint `mid` to `NARR[narrSlot]`,
  then runs `cap-dVal..cap-1`, returning `(top, some mid)`.
- Includes pure monadic splitting lemma `chainComp_split`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-! ## 1. Pure Monadic Spec & Splitting Lemma -/

def ftsGuardOptComp (w0Base pos thr cap dVal : Nat) (isSave : Bool) (nd : Node) :
    OracleComp HashSpec (Node × Option Node) :=
  if isSave then do
    let mid ← chainComp w0Base pos thr 0 (cap - dVal) nd
    let top ← chainComp w0Base pos thr (cap - dVal) dVal mid
    pure (top, some mid)
  else do
    let top ← chainComp w0Base pos thr 0 cap nd
    pure (top, none)

theorem chainComp_add (w0Base tree thr : Nat) :
    ∀ (k₁ k₂ start : Nat) (x : Node),
      (do let mid ← chainComp w0Base tree thr start k₁ x
          chainComp w0Base tree thr (start + k₁) k₂ mid) =
      chainComp w0Base tree thr start (k₁ + k₂) x
  | 0, k₂, start, x => by simp [chainComp]
  | k₁ + 1, k₂, start, x => by
      simp only [chainComp, Nat.succ_add, bind_assoc]
      congr 1; funext ans
      have ih := chainComp_add w0Base tree thr k₁ k₂ (start + 1)
        (if start < thr then step1NodeOf ans else chainNodeOf ans)
      rwa [show start + 1 + k₁ = start + (k₁ + 1) by omega] at ih

theorem chainComp_split (w0Base tree thr cap dVal : Nat) (hd : dVal ≤ cap) (x : Node) :
    (do let mid ← chainComp w0Base tree thr 0 (cap - dVal) x
        chainComp w0Base tree thr (cap - dVal) dVal mid) =
    chainComp w0Base tree thr 0 cap x := by
  have h := chainComp_add w0Base tree thr (cap - dVal) dVal 0 x
  rwa [Nat.zero_add, Nat.sub_add_cancel hd] at h

theorem ftsGuardOptComp_fst_eq (w0Base pos thr cap dVal : Nat) (hd : dVal ≤ cap)
    (isSave : Bool) (nd : Node) :
    (do let r ← ftsGuardOptComp w0Base pos thr cap dVal isSave nd; pure r.1) =
    chainComp w0Base pos thr 0 cap nd := by
  cases isSave
  · simp [ftsGuardOptComp]
  · simp only [ftsGuardOptComp, ↓reduceIte, bind_assoc, pure_bind]
    have h := chainComp_split w0Base pos thr cap dVal hd nd
    simpa [bind_pure] using h

/-! ## 2. Sign Image `CodeAt` & Jump Helpers (sliced directly from `codeAt_SG_fts_guard_opt`) -/

set_option maxRecDepth 200000 in
private theorem fgo_len : SG_CODE_fts_guard_opt.length = 25 := by decide

private theorem fgo_code_sub {lo len : Nat} (hle : lo + len ≤ 25) :
    CodeAt signImage (BitVec.ofNat 64 (0x1a98 + 4 * lo)) ((SG_CODE_fts_guard_opt.drop lo).take len) := by
  have h := CodeAt.sub codeAt_SG_fts_guard_opt lo len (by rw [fgo_len]; omega)
  have hpc : SG_PC_fts_guard_opt + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1a98 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show SG_PC_fts_guard_opt.toNat = 0x1a98 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

private theorem fgo_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 25)
    (hw : (SG_CODE_fts_guard_opt.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1a98 + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := fgo_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

theorem codeAt_runChain_sign : CodeAt signImage SG_PC_run_chain runChainCode := by
  have h := codeAt_SG_run_chain
  rwa [SG_CODE_run_chain_eq_KG] at h

theorem codeAt_writeNarr_sign : CodeAt signImage SG_PC_write_narr writeNarrCode := by
  have h := codeAt_SG_write_narr
  rwa [SG_CODE_write_narr_eq_VR] at h

set_option maxRecDepth 200000 in private theorem fgo_w14 : (SG_CODE_fts_guard_opt.drop 14).take 1 = [0x8edff0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem fgo_w16 : (SG_CODE_fts_guard_opt.drop 16).take 1 = [0xa0dff0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem fgo_w21 : (SG_CODE_fts_guard_opt.drop 21).take 1 = [0x8d1ff0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem fgo_w24 : (SG_CODE_fts_guard_opt.drop 24).take 1 = [0x00008067#32] := by decide

/-! ## 3. Stack-Offset Helpers (Zero-Heavy-Kernel Pattern) -/

private theorem sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (_hsp_lo : 64 ≤ sp.toNat)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  omega

private theorem sp_sub48_add_off (sp : Word) (off k : Nat)
    (_hsp_lo : 64 ≤ sp.toNat) (_hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem sp_sub_add48 (sp : Word) (hsp_lo : 64 ≤ sp.toNat) :
    (sp - 48#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

/-! ## 4. Symbolic Blocks for `fts_guard_opt` (`0x1a98#64`, `25` insns) -/

private def fgoHeadBlk  : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 0).take 1
private def fgoNoSavBlk : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 1).take 3
private def fgoProBlk   : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 4).take 10
private def fgoLdSlot   : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 15).take 1
private def fgoLdTail   : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 17).take 4
private def fgoEpiBlk   : List (BitVec 32) := (SG_CODE_fts_guard_opt.drop 22).take 2

set_option maxRecDepth 100000 in shrincs_block fgoHeadSym  := symRun {} fgoHeadBlk  0x1a98#64 2
set_option maxRecDepth 100000 in shrincs_block fgoNoSavSym := symRun {} fgoNoSavBlk 0x1a9c#64 4
set_option maxRecDepth 100000 in shrincs_block fgoProSym   := symRun {} fgoProBlk   0x1aa8#64 12
set_option maxRecDepth 100000 in shrincs_block fgoLdSlotS  := symRun {} fgoLdSlot   0x1ad4#64 2
set_option maxRecDepth 100000 in shrincs_block fgoLdTailS  := symRun {} fgoLdTail   0x1adc#64 6
set_option maxRecDepth 100000 in shrincs_block fgoEpiSym   := symRun {} fgoEpiBlk   0x1af0#64 4

def ftsGuardOptClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

private def fgoInnerClob : List Reg := .x1 :: ftsGuardOptClob

private theorem fgoHeadPres0 : regFilePreserved [] fgoHeadSym.res.st.regs = true := rfl
private theorem fgoHeadPres  : regFilePreserved ftsGuardOptClob fgoHeadSym.res.st.regs  = true := rfl
private theorem fgoNoSavPres : regFilePreserved ftsGuardOptClob fgoNoSavSym.res.st.regs = true := rfl
private theorem fgoProPres   : regFilePreserved [.x2, .x7, .x12, .x13] fgoProSym.res.st.regs = true := rfl
private theorem fgoLdSlotP   : regFilePreserved fgoInnerClob fgoLdSlotS.res.st.regs = true := rfl
private theorem fgoLdTailP   : regFilePreserved fgoInnerClob fgoLdTailS.res.st.regs = true := rfl
private theorem fgoEpiPres   : regFilePreserved [.x1, .x2] fgoEpiSym.res.st.regs = true := rfl

private theorem fgoHeadNil   : fgoHeadSym.res.st.mem  = [] := rfl
private theorem fgoNoSavNil  : fgoNoSavSym.res.st.mem = [] := rfl
private theorem fgoLdSlotNil : fgoLdSlotS.res.st.mem  = [] := rfl
private theorem fgoLdTailNil : fgoLdTailS.res.st.mem  = [] := rfl
private theorem fgoEpiNil    : fgoEpiSym.res.st.mem   = [] := rfl

def NarrSlotAt (s : MachineState) (idx : Nat) (nd : Node) : Prop :=
  s.getMem (narrAddr idx) = nodeLo0 nd ∧
  s.getMem (narrAddr idx + 8#64) = nodeLo1 nd ∧
  s.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (nodeHiBit nd) ∧
  s.getMem (narrAddr idx + 24#64) = 0#64

/-! ## 5. Save-Branch Prologue & Main Refinement Theorem -/

private theorem fgo_save_prologue
    (w0Base pos cap dVal narrSlot : Nat) (hd : dVal ≤ cap) (hcap : cap < 256)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (u0 : MachineState) (hu0pc : u0.pc = 0x1aa8#64)
    (hu0sp : u0.getReg .x2 = sp)
    (hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 w0Base)
    (hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 pos)
    (hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 cap)
    (hu0_5  : u0.getReg .x5  = BitVec.ofNat 64 dVal)
    (hu0_6  : u0.getReg .x6  = BitVec.ofNat 64 narrSlot) :
    ∃ u1 : MachineState,
      Steps signImage u0 10 10 u1 ∧
      u1.pc = 0x1ad0#64 ∧
      u1.getReg .x2 = sp - 48#64 ∧
      u1.getReg .x10 = BitVec.ofNat 64 w0Base ∧
      u1.getReg .x11 = BitVec.ofNat 64 pos ∧
      u1.getReg .x12 = 0#64 ∧
      u1.getReg .x13 = BitVec.ofNat 64 (cap - dVal) ∧
      u1.getMem (sp - 48#64) = u0.getReg .x1 ∧
      u1.getMem (sp - 40#64) = BitVec.ofNat 64 w0Base ∧
      u1.getMem (sp - 32#64) = BitVec.ofNat 64 pos ∧
      u1.getMem (sp - 24#64) = BitVec.ofNat 64 (cap - dVal) ∧
      u1.getMem (sp - 16#64) = BitVec.ofNat 64 dVal ∧
      u1.getMem (sp - 8#64)  = BitVec.ofNat 64 narrSlot ∧
      RegsPreserved [.x2, .x7, .x12, .x13] u0 u1 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := by
  have h8  : sp + 0xfffffffffffffff8#64 = sp - 8#64  := sp_add_neg sp _ 8  rfl (by omega) (by decide) (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := sp_add_neg sp _ 16 rfl (by omega) (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := sp_add_neg sp _ 24 rfl (by omega) (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sp_add_neg sp _ 32 rfl (by omega) (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sp_add_neg sp _ 40 rfl (by omega) (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sp_add_neg sp _ 48 rfl (by omega) (by decide) (by decide)
  have hval : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hneSub : ∀ a b : Nat, 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab heq => by
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
  have hsubNat : BitVec.ofNat 64 cap - BitVec.ofNat 64 dVal = BitVec.ofNat 64 (cap - dVal) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsub : CodeAt signImage 0x1aa8#64 fgoProBlk := fgo_code_sub (lo := 4) (len := 10) (by decide)
  have hobl : fgoProSym.res.obligs u0 := by
    simp only [Result.obligs, fgoProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0sp,
      h8, h16, h24, h32, h40, h48]
    exact ⟨hval 8 (by decide) (by decide) (by decide), hval 16 (by decide) (by decide) (by decide),
      hval 24 (by decide) (by decide) (by decide), hval 32 (by decide) (by decide) (by decide),
      hval 40 (by decide) (by decide) (by decide), hval 48 (by decide) (by decide) (by decide)⟩
  have hst : Steps signImage u0 10 10 (fgoProSym.res.st.toState u0 (fgoProSym.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound fgoProSym hsub u0 hu0pc hobl) rfl rfl
  set u1 := fgoProSym.res.st.toState u0 (fgoProSym.res.pc.eval u0) with hu1
  have hmem : MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := SymState.memEqOutside u0 _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [fgoProSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hu0sp, h8, h16, h24, h32, h40, h48];
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  refine ⟨u1, hst,
    by simp only [hu1, SymState.toState_pc, fgoProSym.res, E.eval],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, BinOp.eval, hu0sp, h48],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, hu0_10],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, hu0_11],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval],
    by simp only [hu1, SymState.toState_getReg, fgoProSym.res, RegFile.get, E.eval, BinOp.eval, hu0_12, hu0_5, hsubNat],
    ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved fgoProPres u0 _, hmem⟩
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_10, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_11, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_12, hu0_5, hsubNat, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_5, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · simp only [hu1, SymState.toState_getMem, fgoProSym.res, memEval, Addr.eval, E.eval, hu0sp, hu0_6, h8, h16, h24, h32, h40, h48, ite_true]

theorem ftsGuardOpt_spec
    (w0Base pos thr cap dVal narrSlot : Nat)
    (hw0 : w0Base < 2 ^ 32) (hcap : cap < 256) (hd : dVal ≤ cap) (hthr : thr < 2 ^ 64)
    (hslot : narrSlot < 180) (isSave : Bool) (nd : Node)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_fts_guard_opt)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (if isSave then 1 else 0))
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 thr)
    (ht0 : s.getReg .x5  = BitVec.ofNat 64 dVal)
    (ht1 : s.getReg .x6  = BitVec.ofNat 64 narrSlot) :
    SimRun signImage s (ftsGuardOptComp w0Base pos thr cap dVal isSave nd) (60 + 28 * cap)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ftsGuardOptClob s t ∧
        (if isSave then
          (∃ mid, res.2 = some mid ∧ NarrSlotAt t narrSlot mid) ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t
         else
          res.2 = none ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) ∧
        c.blocks = cap ∧
        c.calls = cap) := by
  have hsubH : CodeAt signImage 0x1a98#64 fgoHeadBlk := fgo_code_sub (lo := 0) (len := 1) (by decide)
  have hstH : Steps signImage s 1 1 (fgoHeadSym.res.st.toState s (fgoHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fgoHeadSym hsubH s hpc trivial) rfl rfl
  set u0 := fgoHeadSym.res.st.toState s (fgoHeadSym.res.pc.eval s) with hu0
  have hregs0 : RegsPreserved ftsGuardOptClob s u0 := SymState.regsPreserved fgoHeadPres s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil fgoHeadNil s _
  have hu0_reg : ∀ r : Reg, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved fgoHeadPres0 s _ r (by simp)
  cases isSave
  · -- `isSave = false`: fall through to `0x1a9c`, tail-call `run_chain`
    simp only [ftsGuardOptComp, Bool.false_eq_true, ↓reduceIte]
    have hu0pc : u0.pc = 0x1a9c#64 := by
      simp only [hu0, SymState.toState_pc, fgoHeadSym.res, E.eval, CmpOp.eval, ha3]; decide
    have hsubN : CodeAt signImage 0x1a9c#64 fgoNoSavBlk := fgo_code_sub (lo := 1) (len := 3) (by decide)
    have hstN : Steps signImage u0 3 3 (fgoNoSavSym.res.st.toState u0 (fgoNoSavSym.res.pc.eval u0)) :=
      Steps.of_eq (symRun_sound fgoNoSavSym hsubN u0 hu0pc trivial) rfl rfl
    set u2 := fgoNoSavSym.res.st.toState u0 (fgoNoSavSym.res.pc.eval u0) with hu2
    have hu2pc : u2.pc = SG_PC_run_chain := by
      simp only [hu2, SymState.toState_pc, fgoNoSavSym.res, E.eval, SG_PC_run_chain]
    have hregs1 : RegsPreserved ftsGuardOptClob s u2 :=
      hregs0.trans (SymState.regsPreserved fgoNoSavPres u0 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil fgoNoSavNil u0 _ a).trans (hmem0 a)
    have hrc := runChain_spec codeAt_runChain_sign u2 hu2pc w0Base pos 0 cap thr hw0 (by omega) hthr nd
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha0])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha1])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha2])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha4])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha5])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha6])
      (by simp only [hu2, SymState.toState_getReg, fgoNoSavSym.res, RegFile.get, E.eval, hu0_reg, ha7])
    have hst02 : Steps signImage s 4 4 u2 := Steps.of_eq (hstH.trans hstN) rfl rfl
    have hrun := (SimRun.steps_then hst02 hrc).bind
      (ideal₂ := fun top => pure (top, (none : Option Node))) (m₂ := 0)
      (P₂ := fun t top _ t' res c2 => t' = t ∧ res = (top, none) ∧ c2 = ExecCost.zero)
      (fun t top _ _ _ => SimRun.of_steps_val (top, none) (Steps.refl t))
    refine hrun.conseq (by change 4 + (12 + 28 * cap) + 0 ≤ 60 + 28 * cap; omega) ?_
    rintro t res c ⟨t0, top, c1, c2, ⟨c', ⟨htpc, ht14, ht15, ht16, htregs, htmem, _, _, hblk, hcal⟩, _, hc1⟩, _, ⟨rfl, rfl, rfl⟩, _, hc⟩ _
    subst hc1 hc
    have hrcSub : ∀ r, r ∈ runChainClob → r ∈ ftsGuardOptClob := by decide
    refine ⟨by rw [htpc, hregs1 .x1 (by decide)],
      ht14, ht15, ht16,
      fun r hr => by rw [htregs r (fun hm => hr (hrcSub r hm)), hregs1 r hr],
      ⟨rfl, fun a ha => by rw [htmem a ha, hmem1 a]⟩,
      by simp only [ExecCost.add, ExecCost.zero, hblk, Nat.zero_add, Nat.add_zero],
      by simp only [ExecCost.add, ExecCost.zero, hcal, Nat.zero_add, Nat.add_zero]⟩
  · -- `isSave = true`: branch to `fgo_save = 0x1aa8`
    simp only [ftsGuardOptComp, ↓reduceIte]
    have hu0pc : u0.pc = 0x1aa8#64 := by
      simp only [hu0, SymState.toState_pc, fgoHeadSym.res, E.eval, CmpOp.eval, ha3]; decide
    obtain ⟨u1, hstPro, hu1pc, hu1sp, hu1_10, hu1_11, hu1_12, hu1_13,
        hu1Ra, hu1W0, hu1Pos, hu1Pre, hu1D, hu1Slot, hregsPro, hmemPro⟩ :=
      fgo_save_prologue w0Base pos cap dVal narrSlot hd hcap sp hspLo hspHi hspAl u0 hu0pc
        ((hu0_reg .x2).trans hsp) ((hu0_reg .x10).trans ha0) ((hu0_reg .x11).trans ha1)
        ((hu0_reg .x12).trans ha2) ((hu0_reg .x5).trans ht0) ((hu0_reg .x6).trans ht1)
    have hregs01 : RegsPreserved (.x2 :: ftsGuardOptClob) s u1 :=
      (hregs0.mono (fun _ h => List.mem_cons_of_mem _ h)).trans
        (hregsPro.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem01 : MemEqOutside [(sp.toNat - 48, sp.toNat)] s u1 := fun a ha => (hmemPro a ha).trans (hmem0 a)
    have hjal1 := fgo_jal_ra_at (lo := 14) (w := 0x8edff0ef#32) (off := 0x1ff8ec#21)
      (by decide) fgo_w14 rfl u1 hu1pc
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff8ec#21) with hu2
    have hu2pc : u2.pc = SG_PC_run_chain := by
      change u1.pc + signExtend21 0x1ff8ec#21 = SG_PC_run_chain; rw [hu1pc, SG_PC_run_chain]; decide
    have hu2_reg : ∀ r : Reg, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hu2_1 : u2.getReg .x1 = 0x1ad4#64 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
    have hst02 : Steps signImage s 12 12 u2 := Steps.of_eq ((hstH.trans hstPro).trans hjal1) rfl rfl
    have hrc1 := runChain_spec codeAt_runChain_sign u2 hu2pc w0Base pos 0 (cap - dVal) thr hw0 (by omega) hthr nd
      ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x11 (by decide)).trans hu1_11)
      ((hu2_reg .x12 (by decide)).trans hu1_12)
      ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x14 (by decide)).trans ((hregsPro .x14 (by decide)).trans ((hu0_reg .x14).trans ha4)))
      ((hu2_reg .x15 (by decide)).trans ((hregsPro .x15 (by decide)).trans ((hu0_reg .x15).trans ha5)))
      ((hu2_reg .x16 (by decide)).trans ((hregsPro .x16 (by decide)).trans ((hu0_reg .x16).trans ha6)))
      ((hu2_reg .x17 (by decide)).trans ((hregsPro .x17 (by decide)).trans ((hu0_reg .x17).trans ha7)))
    have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
      intro k hk1 hk2 hal
      refine accessValid_of_nat _ 8 ?_ ?_
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hrcSub : ∀ r, r ∈ runChainClob → r ∈ ftsGuardOptClob := by decide
    have hwnSub : ∀ r, r ∈ writeNarrClob → r ∈ ftsGuardOptClob := by decide
    have hspDisjRC : ∀ k, 8 ≤ k → k ≤ 48 →
        ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rcases List.mem_cons.mp hr with rfl | h1
      · omega
      · simp at h1; subst h1; omega
    have hspDisjWN : ∀ k, 8 ≤ k → k ≤ 48 →
        ∀ r ∈ [(0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32)],
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro k hk1 hk2 r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hnarrDisjRC : ∀ off, off ≤ 24 →
        ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
          (narrAddr narrSlot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr narrSlot + BitVec.ofNat 64 off).toNat := by
      intro off hoff r hr; right
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, narrAddr, BitVec.toNat_ofNat]
      rcases List.mem_cons.mp hr with rfl | h1
      · omega
      · simp at h1; subst h1; omega
    have hAll := (SimRun.steps_then hst02 hrc1).bind
      (ideal₂ := fun mid => do
        let top ← chainComp w0Base pos thr (cap - dVal) dVal mid
        pure (top, some mid))
      (m₂ := 30 + 28 * dVal)
      (P₂ := fun _ mid _ t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        res.2 = some mid ∧
        NarrSlotAt t narrSlot mid ∧
        RegsPreserved ftsGuardOptClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
          (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t ∧
        c.blocks = dVal ∧ c.calls = dVal)
      (by
        intro u3 mid c1 ⟨_, ⟨hu3pc, hu3_14, hu3_15, hu3_16, hregsRC1, hmemRC1, _, _, _, _⟩, _, _⟩ _
        have hu3pc' : u3.pc = 0x1ad4#64 := by rw [hu3pc, hu2_1]; decide
        have hu3sp : u3.getReg .x2 = sp - 48#64 := by
          rw [hregsRC1 .x2 (by decide), hu2_reg .x2 (by decide), hu1sp]
        have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 thr := by
          rw [hregsRC1 .x17 (by decide), hu2_reg .x17 (by decide), hregsPro .x17 (by decide), hu0_reg, ha7]
        have hmem13 : ∀ k, 8 ≤ k → k ≤ 48 → u3.getMem (sp - BitVec.ofNat 64 k) = u1.getMem (sp - BitVec.ofNat 64 k) :=
          fun k hk1 hk2 => by rw [hmemRC1 _ (hspDisjRC k hk1 hk2), hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
        -- 1. Load narrSlot + jal write_narr
        have hsubLdS : CodeAt signImage 0x1ad4#64 fgoLdSlot := fgo_code_sub (lo := 15) (len := 1) (by decide)
        have hoblLdS : fgoLdSlotS.res.obligs u3 := by
          simp only [Result.obligs, fgoLdSlotS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3sp,
            sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide)]
          exact hvalSub 8 (by decide) (by decide) (by decide)
        have hstLdS : Steps signImage u3 1 1 (fgoLdSlotS.res.st.toState u3 (fgoLdSlotS.res.pc.eval u3)) :=
          Steps.of_eq (symRun_sound fgoLdSlotS hsubLdS u3 hu3pc' hoblLdS) rfl rfl
        set u4 := fgoLdSlotS.res.st.toState u3 (fgoLdSlotS.res.pc.eval u3) with hu4
        have hu4pc : u4.pc = 0x1ad8#64 := by simp only [hu4, SymState.toState_pc, fgoLdSlotS.res, E.eval]
        have hregs34 : RegsPreserved fgoInnerClob u3 u4 := SymState.regsPreserved fgoLdSlotP u3 _
        have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil fgoLdSlotNil u3 _
        have hjalWN := fgo_jal_ra_at (lo := 16) (w := 0xa0dff0ef#32) (off := 0x1ffa0c#21)
          (by decide) fgo_w16 rfl u4 hu4pc
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffa0c#21) with hu5
        have hu5pc : u5.pc = SG_PC_write_narr := by
          change u4.pc + signExtend21 0x1ffa0c#21 = SG_PC_write_narr; rw [hu4pc, SG_PC_write_narr]; decide
        have hu5_reg : ∀ r : Reg, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
          rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hu5_1 : u5.getReg .x1 = 0x1adc#64 := by
          rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
        have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 narrSlot := by
          rw [hu5_reg .x10 (by decide)]
          simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3sp,
            sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide), hmem13 8 (by decide) (by decide), hu1Slot]
        obtain ⟨u6, hstWN, hu6pc, hu6n0, hu6n8, hu6n16, hu6n24, hregsWN, hmemWN⟩ :=
          writeNarr_spec codeAt_writeNarr_sign u5 hu5pc narrSlot hslot hu5_10
        have hu6pc' : u6.pc = 0x1adc#64 := by rw [hu6pc, hu5_1]; decide
        have hu6sp : u6.getReg .x2 = sp - 48#64 := by
          rw [hregsWN .x2 (by decide), hu5_reg .x2 (by decide), hregs34 .x2 (by decide), hu3sp]
        have hu6_14 : u6.getReg .x14 = nodeLo0 mid := by
          rw [hregsWN .x14 (by decide), hu5_reg .x14 (by decide),
            show u4.getReg .x14 = u3.getReg .x14 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_14]
        have hu6_15 : u6.getReg .x15 = nodeLo1 mid := by
          rw [hregsWN .x15 (by decide), hu5_reg .x15 (by decide),
            show u4.getReg .x15 = u3.getReg .x15 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_15]
        have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
          rw [hregsWN .x16 (by decide), hu5_reg .x16 (by decide),
            show u4.getReg .x16 = u3.getReg .x16 from by simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval], hu3_16]
        have hu6_17 : u6.getReg .x17 = BitVec.ofNat 64 thr := by
          rw [hregsWN .x17 (by decide), hu5_reg .x17 (by decide), hregs34 .x17 (by decide), hu3_17]
        have hu6Narr : NarrSlotAt u6 narrSlot mid := by
          refine ⟨?_, ?_, ?_, hu6n24⟩
          · rw [hu6n0, hu5_reg .x14 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_14]
          · rw [hu6n8, hu5_reg .x15 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_15]
          · rw [hu6n16, hu5_reg .x16 (by decide)]; simp only [hu4, SymState.toState_getReg, fgoLdSlotS.res, RegFile.get, E.eval, hu3_16]
        have hmem16 : ∀ k, 8 ≤ k → k ≤ 48 → u6.getMem (sp - BitVec.ofNat 64 k) = u1.getMem (sp - BitVec.ofNat 64 k) :=
          fun k hk1 hk2 => by
            rw [hmemWN _ (hspDisjWN k hk1 hk2), hu5, MachineState.getMem_setPC, MachineState.getMem_setReg,
              hmem34, hmem13 k hk1 hk2]
        -- 2. Load tail args + jal run_chain
        have hsubLdT : CodeAt signImage 0x1adc#64 fgoLdTail := fgo_code_sub (lo := 17) (len := 4) (by decide)
        have hoblLdT : fgoLdTailS.res.obligs u6 := by
          simp only [Result.obligs, fgoLdTailS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6sp,
            sp_sub48_add_off sp 8 40 (by omega) (by decide) (by decide),
            sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide),
            sp_sub48_add_off sp 24 24 (by omega) (by decide) (by decide),
            sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)]
          exact ⟨hvalSub 16 (by decide) (by decide) (by decide), hvalSub 24 (by decide) (by decide) (by decide),
            hvalSub 32 (by decide) (by decide) (by decide), hvalSub 40 (by decide) (by decide) (by decide)⟩
        have hstLdT : Steps signImage u6 4 4 (fgoLdTailS.res.st.toState u6 (fgoLdTailS.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound fgoLdTailS hsubLdT u6 hu6pc' hoblLdT) rfl rfl
        set u7 := fgoLdTailS.res.st.toState u6 (fgoLdTailS.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x1aec#64 := by simp only [hu7, SymState.toState_pc, fgoLdTailS.res, E.eval]
        have hregs67 : RegsPreserved fgoInnerClob u6 u7 := SymState.regsPreserved fgoLdTailP u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil fgoLdTailNil u6 _
        have hjal2 := fgo_jal_ra_at (lo := 21) (w := 0x8d1ff0ef#32) (off := 0x1ff8d0#21)
          (by decide) fgo_w21 rfl u7 hu7pc
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1ff8d0#21) with hu8
        have hu8pc : u8.pc = SG_PC_run_chain := by
          change u7.pc + signExtend21 0x1ff8d0#21 = SG_PC_run_chain; rw [hu7pc, SG_PC_run_chain]; decide
        have hu8_reg : ∀ r : Reg, r ≠ .x1 → u8.getReg r = u7.getReg r := fun r hr => by
          rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hu8_1 : u8.getReg .x1 = 0x1af0#64 := by
          rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
        have hst38 : Steps signImage u3 15 15 u8 :=
          Steps.of_eq ((((hstLdS.trans hjalWN).trans hstWN).trans hstLdT).trans hjal2) rfl rfl
        have hrc2 := runChain_spec codeAt_runChain_sign u8 hu8pc w0Base pos (cap - dVal) dVal thr hw0 (by omega) hthr mid
          (by rw [hu8_reg .x10 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu6sp,
                sp_sub48_add_off sp 8 40 (by omega) (by decide) (by decide), hmem16 40 (by decide) (by decide), hu1W0])
          (by rw [hu8_reg .x11 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu6sp,
                sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide), hmem16 32 (by decide) (by decide), hu1Pos])
          (by rw [hu8_reg .x12 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu6sp,
                sp_sub48_add_off sp 24 24 (by omega) (by decide) (by decide), hmem16 24 (by decide) (by decide), hu1Pre])
          (by rw [hu8_reg .x13 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu6sp,
                sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide), hmem16 16 (by decide) (by decide), hu1D])
          (by rw [hu8_reg .x14 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_14])
          (by rw [hu8_reg .x15 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_15])
          (by rw [hu8_reg .x16 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_16])
          (by rw [hu8_reg .x17 (by decide)]; simp only [hu7, SymState.toState_getReg, fgoLdTailS.res, RegFile.get, E.eval, hu6_17])
        -- 3. Epilogue (`ld ra, 0(sp); addi sp, sp, 48; ret`)
        have hTail := (SimRun.steps_then hst38 hrc2).bind
          (ideal₂ := fun top => pure (top, some mid)) (m₂ := 3)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x14 = nodeLo0 res.1 ∧
            t.getReg .x15 = nodeLo1 res.1 ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            res.2 = some mid ∧
            NarrSlotAt t narrSlot mid ∧
            RegsPreserved ftsGuardOptClob s t ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
              (0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32), (sp.toNat - 48, sp.toNat)] s t ∧
            c2.blocks = 0 ∧ c2.calls = 0)
          (by
            intro u9 top cRC2 ⟨_, ⟨hu9pc, hu9_14, hu9_15, hu9_16, hregsRC2, hmemRC2, _, _, _, _⟩, _, _⟩ _
            have hu9pc' : u9.pc = 0x1af0#64 := by rw [hu9pc, hu8_1]; decide
            have hu9sp : u9.getReg .x2 = sp - 48#64 := by
              rw [hregsRC2 .x2 (by decide), hu8_reg .x2 (by decide), hregs67 .x2 (by decide), hu6sp]
            have hsubEpi : CodeAt signImage 0x1af0#64 fgoEpiBlk := fgo_code_sub (lo := 22) (len := 2) (by decide)
            have hoblEpi : fgoEpiSym.res.obligs u9 := by
              simp only [Result.obligs, fgoEpiSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9sp]
              simpa [BitVec.add_zero] using hvalSub 48 (by decide) (by decide) (by decide)
            have hstEpi : Steps signImage u9 2 2 (fgoEpiSym.res.st.toState u9 (fgoEpiSym.res.pc.eval u9)) :=
              Steps.of_eq (symRun_sound fgoEpiSym hsubEpi u9 hu9pc' hoblEpi) rfl rfl
            set u10 := fgoEpiSym.res.st.toState u9 (fgoEpiSym.res.pc.eval u9) with hu10
            have hu10pc : u10.pc = 0x1af8#64 := by simp only [hu10, SymState.toState_pc, fgoEpiSym.res, E.eval]
            have hsubRet : CodeAt signImage 0x1af8#64 [0x00008067#32] := by
              have h := fgo_code_sub (lo := 24) (len := 1) (by decide); rwa [fgo_w24] at h
            have hret := Steps.of_ret hsubRet 0 rfl u10 hu10pc
            have hregsEpi : RegsPreserved [.x1, .x2] u9 u10 := SymState.regsPreserved fgoEpiPres u9 _
            have hmemEpi : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil fgoEpiNil u9 _
            have hu9Ra : u9.getMem (sp - 48#64) = s.getReg .x1 := by
              rw [hmemRC2 _ (hspDisjRC 48 (by decide) (by decide)), hu8, MachineState.getMem_setPC, MachineState.getMem_setReg,
                hmem67, hmem16 48 (by decide) (by decide), hu1Ra, hu0_reg]
            refine (SimRun.of_steps_val (top, some mid) (Steps.of_eq (hstEpi.trans hret) rfl rfl)).conseq (by decide) ?_
            rintro t res c2 ⟨rfl, rfl, rfl⟩ _
            refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
            · change u10.getReg .x1 &&& ~~~1#64 = _
              simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
            · rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hu9_14]
            · rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hu9_15]
            · rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hu9_16]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 _ (by simpa [BitVec.add_zero] using hnarrDisjRC 0 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67, hu6Narr.1]
              · rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 _ (hnarrDisjRC 8 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67, hu6Narr.2.1]
              · rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 _ (hnarrDisjRC 16 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67, hu6Narr.2.2.1]
              · rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 _ (hnarrDisjRC 24 (by decide)),
                  hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem67, hu6Narr.2.2.2]
            · intro r hr; rw [MachineState.getReg_setPC]
              by_cases hr1 : r = .x1
              · subst hr1; simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
              · by_cases hr2 : r = .x2
                · subst hr2; simp only [hu10, SymState.toState_getReg, fgoEpiSym.res, RegFile.get, E.eval, BinOp.eval, hu9sp,
                    sp_sub_add48 sp (by omega), hsp]
                · rw [hregsEpi r (by simp [hr1, hr2]),
                    hregsRC2 r (fun hm => hr (hrcSub r hm)),
                    hu8_reg r hr1,
                    hregs67 r (by simp [fgoInnerClob, hr1, hr]),
                    hregsWN r (fun hm => hr (hwnSub r hm)),
                    hu5_reg r hr1,
                    hregs34 r (by simp [fgoInnerClob, hr1, hr]),
                    hregsRC1 r (fun hm => hr (hrcSub r hm)),
                    hu2_reg r hr1,
                    hregs01 r (by simp [hr2, hr])]
            · intro a ha
              have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · simp at h1; subst h1; exact ha _ (by simp)
              have haWN : ∀ r ∈ [(0x2000 + 32 * narrSlot, 0x2000 + 32 * narrSlot + 32)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; exact ha _ (by simp)
              have haSp : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; exact ha _ (by simp)
              rw [MachineState.getMem_setPC, hmemEpi, hmemRC2 a haRC, hu8, MachineState.getMem_setPC, MachineState.getMem_setReg,
                hmem67, hmemWN a haWN, hu5, MachineState.getMem_setPC, MachineState.getMem_setReg,
                hmem34, hmemRC1 a haRC, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a haSp])
        refine hTail.conseq (by change 15 + (12 + 28 * dVal) + 3 ≤ 30 + 28 * dVal; omega) ?_
        rintro t res c ⟨u9, top, cA, cB, ⟨c', ⟨_, _, _, _, _, _, _, _, hblk2, hcal2⟩, _, hcA⟩, _,
          ⟨htpc, ht14, ht15, ht16, hres2, hnarr, htregs, htmem, hblkB, hcalB⟩, _, hcEq⟩ _
        subst hcA hcEq
        exact ⟨htpc, ht14, ht15, ht16, hres2, hnarr, htregs, htmem,
          by simp only [ExecCost.add, hblk2, hblkB, Nat.zero_add, Nat.add_zero],
          by simp only [ExecCost.add, hcal2, hcalB, Nat.zero_add, Nat.add_zero]⟩)
    refine hAll.conseq (by change 12 + (12 + 28 * (cap - dVal)) + (30 + 28 * dVal) ≤ 60 + 28 * cap; omega) ?_
    rintro t res c ⟨u3, mid, c1, c2, ⟨c', ⟨_, _, _, _, _, _, _, _, hblk1, hcal1⟩, _, hc1⟩, _,
      ⟨htpc, ht14, ht15, ht16, hres2, hnarr, htregs, htmem, hblk2, hcal2⟩, _, hcEq⟩ _
    subst hc1 hcEq
    exact ⟨htpc, ht14, ht15, ht16, htregs, ⟨⟨mid, hres2, hnarr⟩, htmem⟩,
      by simp only [ExecCost.add, hblk1, hblk2, Nat.zero_add]; omega,
      by simp only [ExecCost.add, hcal1, hcal2, Nat.zero_add]; omega⟩

end ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
