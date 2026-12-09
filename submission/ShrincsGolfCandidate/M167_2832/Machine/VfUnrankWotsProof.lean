import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.WotsC2Split
import ShrincsGolfCandidate.M167_2832.Machine.WotsC2Left
import ShrincsGolfCandidate.M167_2832.Machine.WotsC2Right
import ShrincsGolfCandidate.M167_2832.Machine.WotsC2S1

/-!
# `M167_2832` W19 `C = 2` Complete `CODE_unrank_wots_mitm` Specification (`VfUnrankWotsProof.lean`)

Composes `WotsC2Split`, `LeafMathSpecs.divmod128_64_spec`, `WotsC2Left`, `WotsC2Right`, and
`WotsC2S1` into ONE unified `unrankWotsMitm_core` (reused verbatim by `SgWotsUnrankProof`) and
instantiates `unrankWotsMitm_spec` for Verify (`CODE_unrank_wots_mitm` at `0x17ec`):
- Matches `WotsCode.unrankWots ly rk`, `WotsCode.step1Idx0`, and `WotsCode.step1Idx1` bit-for-bit.
- Preserves all callee-saved registers (`sp`, `s0..s11`) via `RegsPreserved callerClob`.
- Writes ONLY `[(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)]`.
- Sharp bounds: Shape A (`ly ∈ {0, 1, 3}`): `st ≤ 12,500`, `cyc ≤ 18,500`;
  Shape B (`ly = 2`): `st ≤ 17,200`, `cyc ≤ 26,300`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.WotsC2Split
open ShrincsGolfCandidate.M167_2832.Machine.WotsC2Left
open ShrincsGolfCandidate.M167_2832.Machine.WotsC2Right
open ShrincsGolfCandidate.M167_2832.Machine.WotsC2S1

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmSave     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 0   14
def uwmLoadMeta : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 14  11
def uwmMid      : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 125 4
def uwmSkipChk  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 131 2
def uwmSkipZ21  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 133 1
def uwmRestore  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 227 14

shrincs_block uwmSymSave     := symRun {} uwmSave     0x1000#64 20
shrincs_block uwmSymLoadMeta := symRun {} uwmLoadMeta 0x1000#64 16
shrincs_block uwmSymMid      := symRun {} uwmMid      0x1000#64 8
shrincs_block uwmSymSkipChk  := symRun {} uwmSkipChk  0x1000#64 4
shrincs_block uwmSymSkipZ21  := symRun {} uwmSkipZ21  0x1000#64 2
shrincs_block uwmSymRestore  := symRun {} uwmRestore  0x1000#64 20

private theorem uwmIndepSave     : allPcIndep uwmSave     = true := rfl
private theorem uwmIndepLoadMeta : allPcIndep uwmLoadMeta = true := rfl
private theorem uwmIndepMid      : allPcIndep uwmMid      = true := rfl
private theorem uwmIndepSkipChk  : allPcIndep uwmSkipChk  = true := rfl
private theorem uwmIndepSkipZ21  : allPcIndep uwmSkipZ21  = true := rfl
private theorem uwmIndepRestore  : allPcIndep uwmRestore  = true := rfl

private theorem uwmMemLoadMeta : uwmSymLoadMeta.res.st.mem = [] := rfl
private theorem uwmMemMid      : uwmSymMid.res.st.mem      = [] := rfl
private theorem uwmMemSkipChk  : uwmSymSkipChk.res.st.mem  = [] := rfl
private theorem uwmMemRestore  : uwmSymRestore.res.st.mem  = [] := rfl

/-! ### Pure `mitmFindS0` & `unrankMitm` Helpers -/

private theorem mitmFindS0_bounds (w b l0 l1 V : Nat) :
    ∀ s0 r, s0 ≤ V + 1 → mitmPref w b l0 l1 V s0 + r < mitmPref w b l0 l1 V (V + 1) →
      let res := mitmFindS0 w b l0 l1 V r s0
      res.1 ≤ V ∧ res.2 < mitmCnt w b l0 l1 V res.1 := by
  intro s0
  induction hrem : V + 1 - s0 generalizing s0 with
  | zero => intro r hs0 hr; have hEq : s0 = V + 1 := (by omega); rw [hEq] at hr; omega
  | succ m ih =>
    intro r hs0 hr
    have hle : s0 ≤ V := by omega
    rw [mitmFindS0, if_pos hle]
    by_cases hrc : r < mitmCnt w b l0 l1 V s0
    · rw [if_pos hrc]; exact ⟨hle, hrc⟩
    · rw [if_neg hrc]
      have hpr : mitmPref w b l0 l1 V (s0 + 1) + (r - mitmCnt w b l0 l1 V s0) =
          mitmPref w b l0 l1 V s0 + r := by rw [mitmPref]; omega
      exact ih (s0 + 1) (by omega) (r - mitmCnt w b l0 l1 V s0) (by omega) (by omega)

private theorem steps_of_j {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private theorem decode_jal_x0_188 : decodeInstruction 0x1880006f#32 = some (.base (.JAL .x0 (0x188#21))) := rfl
private theorem decode_jal_x0_170 : decodeInstruction 0x1700006f#32 = some (.base (.JAL .x0 (0x170#21))) := rfl
private theorem decode_jal_dm     : decodeInstruction 0x961ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 0x6a0)))) := rfl

private theorem sp_sub112_add (sp : Word) (hspLo : 0x50000 ≤ sp.toNat) (off : Nat) (hoff : off ≤ 96) :
    (sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 112 + off := by
  have h1 : (sp + 0xffffffffffffff90#64).toNat = sp.toNat - 112 := by
    rw [show (0xffffffffffffff90#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 112) from rfl,
      bv_add_neg_imm (by omega), bv_ofNat_toNat_of_lt (by have := sp.isLt; omega)]
  rw [BitVec.toNat_add, h1, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by have := sp.isLt; omega)

private theorem sp_slot_valid (sp : Word) (hsp8 : sp.toNat % 8 = 0)
    (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (off : Nat) (hoff : off ≤ 96) (hoff8 : off % 8 = 0) :
    accessValid (sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 off) 8 = true := by
  have h := sp_sub112_add sp hspLo off hoff
  exact accessValid_of_nat _ 8 (by rw [h]; unfold RODATA_LO at hspHi; unfold MEMORY_BYTES; omega) (by rw [h]; omega)

private theorem not_mem_callerClob_cases (r : Reg) (hr : r ∉ callerClob) :
    r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
    r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
    r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
  revert hr; cases r <;> decide

/-! ### Unified `unrankWotsMitm_core` (Shared by Verify & Sign!) -/

set_option maxHeartbeats 400000 in
theorem unrankWotsMitm_core {image : Image} {base dmBase splitBase leftBase rightBase s1Base : Word}
    {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hSave : sliceCode code 0 14 = uwmSave)
    (hMeta : sliceCode code 14 11 = uwmLoadMeta)
    (hStepSplit : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 25) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 26))).setPC splitBase))
    (hJ124 : code[26]? = some 0x1880006f#32)
    (hJdm  : code[124]? = some 0x961ff0ef#32)
    (hdmBase : base + BitVec.ofNat 64 (4 * 124) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x6a0)) = dmBase)
    (hMid : sliceCode code 125 4 = uwmMid)
    (hStepLeft : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 129) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 130))).setPC leftBase))
    (hStepRight : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 130) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 131))).setPC rightBase))
    (hSkipChk : sliceCode code 131 2 = uwmSkipChk)
    (hSkipZ21 : sliceCode code 133 1 = uwmSkipZ21)
    (hStepS1 : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 134) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 135))).setPC s1Base))
    (hJep : code[135]? = some 0x1700006f#32)
    (hRestore : sliceCode code 227 14 = uwmRestore)
    (hRet : code[241]? = some 0x00008067#32)
    (hdm : CodeAt image dmBase CODE_divmod_128_64)
    (hsplit : CodeAt image splitBase CODE_wots_mitm_split_c2)
    (hleft  : CodeAt image leftBase CODE_wots_unrank_left_c2)
    (hright : CodeAt image rightBase CODE_wots_unrank_right_c2)
    (hs1    : CodeAt image s1Base CODE_wots_s1_idxs)
    (hbase4 : base.toNat % 4 = 0)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s)
    (hck : CkptAt s)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 397)
    (hdpB : Dp0InMem s ADDR_DP0_B 10 65 520)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ CKPT_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ (if ly = 2 then 17200 else 12500) ∧
      cyc ≤ (if ly = 2 then 26300 else 18500) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 20 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)] s t := by
  intro digs sp
  have hsp_eq : s.getReg .x2 = sp := rfl
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 ≤ sp.toNat at hspLo
  change sp.toNat ≤ CKPT_LO at hspHi
  have hspHiRo : sp.toNat ≤ RODATA_LO := le_trans hspHi (by decide)
  have hspLt := sp.isLt
  have hspSub : sp + 0xffffffffffffff90#64 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [show (0xffffffffffffff90#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 112) from rfl,
      bv_add_neg_imm (by omega)]
  have hspRestore : BitVec.ofNat 64 (sp.toNat - 112) + 112#64 = sp := by
    rw [show (112#64 : Word) = BitVec.ofNat 64 112 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hCodeLen : 242 ≤ code.length := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hRet; omega
  have hretAlign : ∀ idx : Nat, idx < 242 → (base + BitVec.ofNat 64 (4 * idx)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * idx) := by
    intro idx hidx
    have hto : (base + BitVec.ofNat 64 (4 * idx)).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 4 * idx < 2 ^ 64)]
      omega
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and]
    by_cases hj0 : j = 0
    · subst hj0
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hto]
      rfl
    · have hbit : (~~~1#64 : Word).getLsbD j = true := by
        have h1j : (1#64 : Word).getLsbD j = false := by
          cases j with
          | zero => contradiction
          | succ j' => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        rw [BitVec.getLsbD_not, h1j]; simp [hj]
      rw [hbit, Bool.and_true]
  -- 1. `[0..13]` Save `ra, s0..s11` to `[sp - 112, sp)`
  have hspNeg : ∀ (k : Nat) (wneg : Word), k ≤ 112 → wneg = BitVec.ofNat 64 (2 ^ 64 - k) →
      sp + wneg = BitVec.ofNat 64 (sp.toNat - k) := fun k wneg hk hw => by
    rw [hw]; exact bv_add_neg_imm (by omega)
  have hspSlotEq : ∀ (off : Nat), off ≤ 96 →
      BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (112 - off)) := fun off hoff => by
    rw [bv_ofNat_add]; congr 1; omega
  have hspKVal : ∀ (k : Nat) (wneg : Word), 16 ≤ k → k ≤ 112 → k % 8 = 0 → wneg = BitVec.ofNat 64 (2 ^ 64 - k) →
      accessValid (sp + wneg) 8 = true := fun k wneg hk1 hk2 hk8 hw => by
    rw [hspNeg k wneg hk2 hw]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold CKPT_LO at hspHi; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsubSave : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) uwmSave := by
    have h1 := CodeAt.sub hcode 0 14 (by omega)
    rw [show sliceCode code 0 14 = code.take 14 from rfl] at hSave
    rw [← hSave]; simpa using h1
  have hstSave := symRun_reloc uwmSymSave uwmIndepSave hsubSave s (by simpa using hpc) (by
    simp only [Result.obligs, uwmSymSave.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      hsp_eq, BitVec.add_zero]
    refine ⟨hspKVal 16  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 24  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 32  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 40  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 48  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 56  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 64  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 72  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 80  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 88  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 96  _ (by decide) (by decide) (by decide) rfl,
            hspKVal 104 _ (by decide) (by decide) (by decide) rfl,
            hspKVal 112 _ (by decide) (by decide) (by decide) rfl⟩)
  set s1 := uwmSymSave.res.st.toState s _ with hs1'
  have hregSave : RegsPreserved [.x2] s s1 := SymState.regsPreserved (by decide) s _
  have hs1_sp : s1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    simp only [hs1', SymState.toState_getReg, uwmSymSave.res, RegFile.get, E.eval, BinOp.eval, hsp_eq, hspSub]
  have hs1_mem : MemEqOutside [(sp.toNat - 112, sp.toNat)] s s1 := by
    intro a ha
    have hOut := ha (sp.toNat - 112, sp.toNat) (by simp)
    have hne : ∀ (k : Nat) (wneg : Word), 16 ≤ k → k ≤ 112 → wneg = BitVec.ofNat 64 (2 ^ 64 - k) → a ≠ sp + wneg :=
      fun k wneg hk1 hk2 hw heq => by
        rw [hspNeg k wneg hk2 hw] at heq
        have h1 := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    simp only [hs1', SymState.toState_getMem, uwmSymSave.res, memEval, E.eval, Addr.eval, BinOp.eval,
      hsp_eq, BitVec.add_zero, beq_iff_eq,
      hne 16  0xfffffffffffffff0#64 (by decide) (by decide) rfl,
      hne 24  0xffffffffffffffe8#64 (by decide) (by decide) rfl,
      hne 32  0xffffffffffffffe0#64 (by decide) (by decide) rfl,
      hne 40  0xffffffffffffffd8#64 (by decide) (by decide) rfl,
      hne 48  0xffffffffffffffd0#64 (by decide) (by decide) rfl,
      hne 56  0xffffffffffffffc8#64 (by decide) (by decide) rfl,
      hne 64  0xffffffffffffffc0#64 (by decide) (by decide) rfl,
      hne 72  0xffffffffffffffb8#64 (by decide) (by decide) rfl,
      hne 80  0xffffffffffffffb0#64 (by decide) (by decide) rfl,
      hne 88  0xffffffffffffffa8#64 (by decide) (by decide) rfl,
      hne 96  0xffffffffffffffa0#64 (by decide) (by decide) rfl,
      hne 104 0xffffffffffffff98#64 (by decide) (by decide) rfl,
      hne 112 0xffffffffffffff90#64 (by decide) (by decide) rfl, ↓reduceIte]
  have hs1_slots :
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112)) = s.getReg .x1 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 8#64)  = s.getReg .x8 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 16#64) = s.getReg .x9 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 24#64) = s.getReg .x18 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 32#64) = s.getReg .x19 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 40#64) = s.getReg .x20 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 48#64) = s.getReg .x21 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 56#64) = s.getReg .x22 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 64#64) = s.getReg .x23 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 72#64) = s.getReg .x24 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 80#64) = s.getReg .x25 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 88#64) = s.getReg .x26 ∧
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + 96#64) = s.getReg .x27 := by
    have hneqNat : ∀ k1 k2 : Nat, k1 ≤ 112 → k2 ≤ 112 → k1 ≠ k2 →
        BitVec.ofNat 64 (sp.toNat - k1) ≠ BitVec.ofNat 64 (sp.toNat - k2) := fun k1 k2 h1 h2 hne heq => by
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · try rw [hspSlotEq _ (by decide)]
      simp only [hs1', SymState.toState_getMem, uwmSymSave.res, memEval, E.eval, Addr.eval, BinOp.eval,
        hsp_eq, BitVec.add_zero, beq_iff_eq,
        hspNeg 16  0xfffffffffffffff0#64 (by decide) rfl,
        hspNeg 24  0xffffffffffffffe8#64 (by decide) rfl,
        hspNeg 32  0xffffffffffffffe0#64 (by decide) rfl,
        hspNeg 40  0xffffffffffffffd8#64 (by decide) rfl,
        hspNeg 48  0xffffffffffffffd0#64 (by decide) rfl,
        hspNeg 56  0xffffffffffffffc8#64 (by decide) rfl,
        hspNeg 64  0xffffffffffffffc0#64 (by decide) rfl,
        hspNeg 72  0xffffffffffffffb8#64 (by decide) rfl,
        hspNeg 80  0xffffffffffffffb0#64 (by decide) rfl,
        hspNeg 88  0xffffffffffffffa8#64 (by decide) rfl,
        hspNeg 96  0xffffffffffffffa0#64 (by decide) rfl,
        hspNeg 104 0xffffffffffffff98#64 (by decide) rfl,
        hspNeg 112 0xffffffffffffff90#64 (by decide) rfl]
      repeat (first | (rw [if_pos rfl]) | (rw [if_neg (hneqNat _ _ (by decide) (by decide) (by decide))]))
      simp only [↓reduceIte]
  -- 2. `[14..24]` Load layer metadata from RODATA
  have hro1 : RodataAt s1 := hro.of_memEqOutside hs1_mem (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hspHiRo)
  have hck1 : CkptAt s1 := hck.of_memEqOutside hs1_mem (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hspHi)
  have hdpA1 : Dp0InMem s1 ADDR_DP0_A 11 43 397 :=
    hdpA.of_memEqOutside hs1_mem (by decide) (by decide) (by decide) (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; change 0x10000 + 12 * 8192 ≤ sp.toNat - 112; omega)
  have hdpB1 : Dp0InMem s1 ADDR_DP0_B 10 65 520 :=
    hdpB.of_memEqOutside hs1_mem (by decide) (by decide) (by decide) (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; change 0x28000 + 12 * 8192 ≤ sp.toNat - 112; omega)
  have hlyShl7 : BitVec.ofNat 64 ly <<< ((7#64 : Word).toNat % 64) = BitVec.ofNat 64 (128 * ly) := by
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hroMetaVal : ∀ (k : Nat) (baseOff : Word), k < 16 → baseOff = DATA_BASE + BitVec.ofNat 64 (8 * k) →
      accessValid (BitVec.ofNat 64 (128 * ly) + baseOff) 8 = true := by
    intro k baseOff hk hb
    have h1 : BitVec.ofNat 64 (128 * ly) + baseOff = DATA_BASE + BitVec.ofNat 64 (8 * (16 * ly + k)) := by
      rw [hb, BitVec.add_comm, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    rw [h1]
    have h2 : (DATA_BASE + BitVec.ofNat 64 (8 * (16 * ly + k))).toNat = RODATA_LO + 8 * (16 * ly + k) :=
      rodata_addr_toNat_full _ (by omega)
    exact accessValid_of_nat _ 8 (by rw [h2]; unfold RODATA_LO MEMORY_BYTES; omega) (by rw [h2]; unfold RODATA_LO; omega)
  have hsubMeta : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) uwmLoadMeta := by
    have := CodeAt.sub hcode 14 11 (by omega); simpa [sliceCode, hMeta] using this
  have hstMeta := symRun_reloc uwmSymLoadMeta uwmIndepLoadMeta hsubMeta s1
    (by simp only [hs1', SymState.toState_pc, uwmSymSave.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp only [Result.obligs, uwmSymLoadMeta.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
          hregSave .x10 (by decide), ha0, hlyShl7]
        exact ⟨hroMetaVal 13 _ (by decide) (by decide), hroMetaVal 12 _ (by decide) (by decide),
               hroMetaVal 5  _ (by decide) (by decide), hroMetaVal 4  _ (by decide) (by decide),
               hroMetaVal 3  _ (by decide) (by decide)⟩)
  set s2 := uwmSymLoadMeta.res.st.toState s1 _ with hs2
  have hregMeta : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22] s1 s2 :=
    SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil uwmMemLoadMeta s1 _
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [hs2, SymState.toState_pc, uwmSymLoadMeta.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hmetaRead : ∀ (k : Nat) (baseOff : Word), k < 16 → baseOff = DATA_BASE + BitVec.ofNat 64 (8 * k) →
      s1.getMem (BitVec.ofNat 64 (128 * ly) + baseOff) = rodataWord (16 * ly + k) := by
    intro k baseOff hk hb
    have h1 : BitVec.ofNat 64 (128 * ly) + baseOff = DATA_BASE + BitVec.ofNat 64 (8 * (16 * ly + k)) := by
      rw [hb, BitVec.add_comm, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    rw [h1]; exact hro1.getMem_word (16 * ly + k) (by omega)
  have hs2_L : s2.getReg .x8 = BitVec.ofNat 64 (htL ly) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 3 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_W : s2.getReg .x9 = BitVec.ofNat 64 (htW ly) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 4 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_V : s2.getReg .x18 = BitVec.ofNat 64 (htV ly) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 5 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_dp0 : s2.getReg .x19 = htDp0Base ly := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 12 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_l0 : s2.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 13 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_l1 : s2.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 3 _ (by decide) (by decide), hmetaRead 13 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hs2_b : s2.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by
    simp only [hs2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregSave .x10 (by decide), ha0, hlyShl7]
    rw [hmetaRead 4 _ (by decide) (by decide)]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  -- 3. `[25]` `jal ra, wots_mitm_split_c2` + `[26]` `j [124]`
  have hstJSp := hStepSplit s2 hs2pc
  set s2a := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 26))).setPC splitBase
  have hdpCur : Dp0InMem s2a (htDp0Base ly) (htHalfL0 ly) (htW ly) (htV ly) := by
    have heqM : ∀ a, s2a.getMem a = s1.getMem a := fun a => by
      dsimp only [s2a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
    rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl
    · exact fun k hk => ⟨fun j hj => (heqM _).trans ((hdpA1 k hk).1 j hj), fun sv hsv => (heqM _).trans ((hdpA1 k hk).2 sv hsv)⟩
    · exact fun k hk => ⟨fun j hj => (heqM _).trans ((hdpA1 k hk).1 j hj), fun sv hsv => (heqM _).trans ((hdpA1 k hk).2 sv hsv)⟩
    · exact fun k hk => ⟨fun j hj => (heqM _).trans ((hdpB1 k hk).1 j hj), fun sv hsv => (heqM _).trans ((hdpB1 k hk).2 sv hsv)⟩
    · exact fun k hk => ⟨fun j hj => (heqM _).trans ((hdpA1 k hk).1 j hj), fun sv hsv => (heqM _).trans ((hdpA1 k hk).2 sv hsv)⟩
  have hck2a : CkptAt s2a := by
    have : CkptAt s2 := hck1.of_getMem_eq (fun a _ => hmem2 a)
    exact (this.setReg .x1 _).setPC _
  obtain ⟨stSp, cycSp, s3, hstSpLe, hcycSpLe, hstSp, hs3pc, hs3_s0, hs3_cL, hs3_rLo, hs3_rHi, hs3_rCnt, hregSp, hmem3⟩ :=
    wots_mitm_split_c2_spec hsplit hly hrk s2a hck2a hdpCur rfl
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregMeta .x10 (by decide), hregSave .x10 (by decide), ha0])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregMeta .x11 (by decide), hregSave .x11 (by decide), ha1])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregMeta .x12 (by decide), hregSave .x12 (by decide), ha2])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_V])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_dp0])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_l0])
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_b])
  have hs3pc' : s3.pc = base + BitVec.ofNat 64 (4 * 26) := by
    rw [hs3pc]; dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hretAlign 26 (by decide)
  have hstJ124 : Steps image s3 1 1 (s3.setPC (base + BitVec.ofNat 64 (4 * 124))) := by
    have hf : fetch image s3 = some (.base (.JAL .x0 0x188#21)) := by
      rw [CodeAt.fetch_at hcode 26 _ hJ124 s3 hs3pc', decode_jal_x0_188]
    have hstep := steps_of_j hf
    have hpcEq : s3.pc + signExtend21 0x188#21 = base + BitVec.ofNat 64 (4 * 124) := by
      rw [hs3pc', BitVec.add_assoc]; rfl
    rwa [hpcEq] at hstep
  set s3a := s3.setPC (base + BitVec.ofNat 64 (4 * 124))
  -- Pure math properties of `(s0, cL, rRem, rCnt)` from `mitmFindS0`
  set w := htW ly; set b := w - 2; set l0 := htHalfL0 ly; set V := htV ly
  have hl1Eq : htHalfL1 ly = l0 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> rfl
  set res := mitmFindS0 w b l0 l0 V rk 0
  set c0 := mitmCnt0 w b l0 l0 V res.1
  set c1 := mitmCnt1 w b l0 l0 V res.1
  set cL := if res.2 < c0 then 0 else if res.2 - c0 < c1 then 1 else 2
  set rRem := if res.2 < c0 then res.2 else if res.2 - c0 < c1 then res.2 - c0 else res.2 - c0 - c1
  set rCnt := dpAtMost w b l0 (2 - cL) (V - res.1)
  have htotEq : mitmPref w b l0 l0 V (V + 1) = N_HTX ly := by
    have := mitmPref_total ly; rwa [hl1Eq] at this
  obtain ⟨hs0LeV, hremLtCnt⟩ := mitmFindS0_bounds w b l0 l0 V 0 rk (by omega) (by rw [mitmPref, Nat.zero_add, htotEq]; exact hrk)
  have hrRemLt : rRem < dpCnt w b l0 cL res.1 * rCnt := by
    dsimp only [rRem, rCnt, cL]
    by_cases h0 : res.2 < c0
    · simp only [h0, ↓reduceIte, Nat.sub_zero]; exact h0
    · by_cases h1 : res.2 - c0 < c1
      · simp only [h0, h1, ↓reduceIte]; exact h1
      · simp only [h0, h1, ↓reduceIte]
        have : res.2 - c0 - c1 < mitmCnt2 w b l0 l0 V res.1 := by unfold mitmCnt at hremLtCnt; dsimp only [res, c0, c1] at *; omega
        exact this
  have hrCntPos : 0 < rCnt := by
    by_contra h0; have h0' : rCnt = 0 := (by omega); rw [h0', Nat.mul_zero] at hrRemLt; omega
  have hcLLe2 : cL ≤ 2 := by dsimp only [cL]; split_ifs <;> omega
  have hw2 : 2 ≤ w := htW_ge_2 ly
  have hw65 : w ≤ 65 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hl0_11 : l0 ≤ 11 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hl0Pos : 1 ≤ l0 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hV540 : V ≤ 540 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hrCnt63 : rCnt < 2 ^ 63 := by
    have := dpAtMost_lt_2p63 w l0 2 (V - res.1) hw2 (by omega) hl0_11
    have hle : rCnt ≤ dpAtMost w (w - 2) l0 2 (V - res.1) := by
      dsimp only [rCnt, b]; rcases (by omega : 2 - cL = 0 ∨ 2 - cL = 1 ∨ 2 - cL = 2) with h | h | h <;> rw [h] <;> simp only [dpAtMost] <;> omega
    omega
  have hrRem128 : rRem < 2 ^ 128 := by
    have hL63 := dpAtMost_lt_2p63 w l0 2 res.1 hw2 (by omega) hl0_11
    have hLLe : dpCnt w b l0 cL res.1 ≤ dpAtMost w (w - 2) l0 2 res.1 := by
      dsimp only [b]; rcases (by omega : cL = 0 ∨ cL = 1 ∨ cL = 2) with h | h | h <;> rw [h] <;> simp only [dpAtMost] <;> omega
    have hprod : dpCnt w b l0 cL res.1 * rCnt < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
  have hrALt : rRem / rCnt < dpCnt w b l0 cL res.1 := (Nat.div_lt_iff_lt_mul hrCntPos).mpr hrRemLt
  have hrA64 : rRem / rCnt < 2 ^ 64 := by
    have hL63 := dpAtMost_lt_2p63 w l0 2 res.1 hw2 (by omega) hl0_11
    have hLLe : dpCnt w b l0 cL res.1 ≤ dpAtMost w (w - 2) l0 2 res.1 := by
      dsimp only [b]; rcases (by omega : cL = 0 ∨ cL = 1 ∨ cL = 2) with h | h | h <;> rw [h] <;> simp only [dpAtMost] <;> omega
    omega
  have hrBLt : rRem % rCnt < rCnt := Nat.mod_lt rRem hrCntPos
  -- 4. `[124]` `jal ra, divmod_128_64`
  have hstJdm : Steps image s3a 1 1 ((s3a.setReg .x1 (base + BitVec.ofNat 64 (4 * 125))).setPC dmBase) := by
    have hf : fetch image s3a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 0x6a0)))) := by
      rw [CodeAt.fetch_at hcode 124 _ hJdm s3a rfl, decode_jal_dm]
    have hstep := Steps.of_jal_ra hf
    have hpc4 : s3a.pc + 4#64 = base + BitVec.ofNat 64 (4 * 125) := by
      change base + BitVec.ofNat 64 (4 * 124) + 4#64 = _; rw [BitVec.add_assoc]; rfl
    have hpcT : s3a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x6a0)) = dmBase := hdmBase
    rwa [hpc4, hpcT] at hstep
  set s3b := (s3a.setReg .x1 (base + BitVec.ofNat 64 (4 * 125))).setPC dmBase
  obtain ⟨s4, stDm, cycDm, hstDmLe, hcycDmLe, hstDm, hs4pc, hs4_10, _, hs4_12, hregDm, hmem4⟩ :=
    divmod128_64_spec hdm s3b rfl (BitVec.ofNat 64 (rRem % 2 ^ 64)) (BitVec.ofNat 64 (rRem / 2 ^ 64))
      rCnt hrCntPos hrCnt63
      (by dsimp only [s3b, s3a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setPC]; exact hs3_rLo)
      (by dsimp only [s3b, s3a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setPC]; exact hs3_rHi)
      (by dsimp only [s3b, s3a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setPC]; exact hs3_rCnt)
  have hValEq : (BitVec.ofNat 64 (rRem % 2 ^ 64)).toNat + (BitVec.ofNat 64 (rRem / 2 ^ 64)).toNat * 2 ^ 64 = rRem := by
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [hValEq, Nat.mod_eq_of_lt hrA64] at hs4_10; rw [hValEq] at hs4_12
  have hs4pc' : s4.pc = base + BitVec.ofNat 64 (4 * 125) := by
    rw [hs4pc]; dsimp only [s3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hretAlign 125 (by decide)
  -- 5. `[125..128]` `s9 = a0; s10 = a2; s11 = 0x1260`
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) uwmMid := by
    have := CodeAt.sub hcode 125 4 (by omega); simpa [sliceCode, hMid] using this
  have hstMid := symRun_reloc uwmSymMid uwmIndepMid hsubMid s4 hs4pc'
    (by simp [Result.obligs, uwmSymMid.res, Oblig.all])
  set s5 := uwmSymMid.res.st.toState s4 _ with hs5
  have hregMid : RegsPreserved [.x25, .x26, .x27] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmem5 : ∀ a, s5.getMem a = s1.getMem a := fun a => by
    rw [SymState.memEq_of_nil uwmMemMid, hmem4]
    dsimp only [s3b, s3a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setPC, hmem3]
    dsimp only [s2a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 129) := by
    simp only [hs5, SymState.toState_pc, uwmSymMid.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  -- Helper: regs preserved from `s2` through `s5` (`x2, x3, x4, x8, x9, x18, x19, x20, x21, x22`)
  have hs5_of_s2 : ∀ r ∈ ([.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg),
      s5.getReg r = s2.getReg r := by
    intro r hr
    have hnotM : r ∉ [.x25, .x26, .x27] := by revert r hr; decide
    have hnotD : r ∉ divmod128Clob := by revert r hr; decide
    have hnotS : r ∉ wotsSplitClob := by revert r hr; decide
    have hne1 : r ≠ .x1 := by revert r hr; decide
    rw [hregMid r hnotM, hregDm r hnotD]
    dsimp only [s3b, s3a]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, MachineState.getReg_setPC,
      hregSp r hnotS]
    dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm]
  have hs5_s0 : s5.getReg .x23 = BitVec.ofNat 64 res.1 := by
    rw [hregMid .x23 (by decide), hregDm .x23 (by decide)]
    dsimp only [s3b, s3a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setPC]; exact hs3_s0
  have hs5_cL : s5.getReg .x24 = BitVec.ofNat 64 cL := by
    rw [hregMid .x24 (by decide), hregDm .x24 (by decide)]
    dsimp only [s3b, s3a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setPC]; exact hs3_cL
  have hs5_rA : s5.getReg .x25 = BitVec.ofNat 64 (rRem / rCnt) := by
    simp only [hs5, SymState.toState_getReg, uwmSymMid.res, RegFile.get, E.eval, BinOp.eval, hs4_10, BitVec.add_zero]
  have hs5_rB : s5.getReg .x26 = BitVec.ofNat 64 (rRem % rCnt) := by
    simp only [hs5, SymState.toState_getReg, uwmSymMid.res, RegFile.get, E.eval, BinOp.eval, hs4_12, BitVec.add_zero]
  have hs5_11 : s5.getReg .x27 = ADDR_WOTS_DIGS := by
    simp only [hs5, SymState.toState_getReg, uwmSymMid.res, RegFile.get, E.eval, BinOp.eval]
  -- 6. `[129]` `jal ra, wots_unrank_left_c2`
  have hstJL := hStepLeft s5 hs5pc
  set s5a := (s5.setReg .x1 (base + BitVec.ofNat 64 (4 * 130))).setPC leftBase
  have hdp8 : (htDp0Base ly).toNat % 8 = 0 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hdpLo : 0x1320 ≤ (htDp0Base ly).toNat := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hdpHi : (htDp0Base ly).toNat + 12 * 8192 ≤ MEMORY_BYTES := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> decide
  have hdp5a : Dp0InMem s5a (htDp0Base ly) l0 w V := by
    have heq : ∀ a, s5a.getMem a = s2a.getMem a := fun a => by
      dsimp only [s5a, s2a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5,
        MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
    exact fun k hk => ⟨fun j hj => (heq _).trans ((hdpCur k hk).1 j hj), fun sv hsv => (heq _).trans ((hdpCur k hk).2 sv hsv)⟩
  obtain ⟨stL, cycL, s6, hstLLe, hcycLLe, hstL, hs6pc, hs6Digs, hregL, hmem6⟩ :=
    wots_unrank_left_c2_spec hleft hdp8 hdpLo hdpHi hl0Pos hl0_11 hw2 hw65 hV540 hcLLe2 hs0LeV hrALt
      s5a hdp5a rfl
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x19 (by decide), hs2_dp0])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x20 (by decide), hs2_l0])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x22 (by decide), hs2_b])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_s0])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_cL])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_rA])
      (by dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_11])
  have hs6pc' : s6.pc = base + BitVec.ofNat 64 (4 * 130) := by
    rw [hs6pc]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hretAlign 130 (by decide)
  -- 7. `[130]` `jal ra, wots_unrank_right_c2`
  have hstJR := hStepRight s6 hs6pc'
  set s6a := (s6.setReg .x1 (base + BitVec.ofNat 64 (4 * 131))).setPC rightBase
  have hdp6a : Dp0InMem s6a (htDp0Base ly) l0 w V := by
    have hdp6 : Dp0InMem s6 (htDp0Base ly) l0 w V :=
      hdp5a.of_memEqOutside hmem6 (by omega) hl0_11 hdpHi (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; omega)
    exact fun k hk => ⟨fun j hj => by dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hdp6 k hk).1 j hj,
                       fun sv hsv => by dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hdp6 k hk).2 sv hsv⟩
  obtain ⟨stR, cycR, s7, hstRLe, hcycRLe, hstR, hs7pc, hs7Digs, hregR, hmem7⟩ :=
    wots_unrank_right_c2_spec hright hdp8 hdpLo hdpHi hl0_11 hl0Pos hl0_11 hw2 hw65 hV540 hcLLe2 hs0LeV hrBLt
      s6a hdp6a rfl
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x18 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x18 (by decide), hs2_V])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x19 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x19 (by decide), hs2_dp0])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x20 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x20 (by decide), hs2_l0])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x21 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x21 (by decide), hs2_l1, hl1Eq])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x22 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_of_s2 .x22 (by decide), hs2_b])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x23 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_s0])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x24 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_cL])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x26 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_rB])
      (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x27 (by decide)]; dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_11])
  have hs7pc' : s7.pc = base + BitVec.ofNat 64 (4 * 131) := by
    rw [hs7pc]; dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hretAlign 131 (by decide)
  -- Combine left + right digits into `WotsDigsInMem s7 digs (htL ly)`!
  have huMitmEq : unrankMitm w b l0 l0 V rk =
      unrankExact w b l0 cL res.1 (rRem / rCnt) ++ unrankAtMost w b l0 (2 - cL) (V - res.1) (rRem % rCnt) := by
    unfold unrankMitm
    dsimp only [res, c0, c1, cL, rRem, rCnt]
    by_cases h0 : (mitmFindS0 w b l0 l0 V rk 0).2 < mitmCnt0 w b l0 l0 V (mitmFindS0 w b l0 l0 V rk 0).1
    · simp only [h0, ↓reduceIte, Nat.sub_zero]
    · by_cases h1 : (mitmFindS0 w b l0 l0 V rk 0).2 - mitmCnt0 w b l0 l0 V (mitmFindS0 w b l0 l0 V rk 0).1 <
          mitmCnt1 w b l0 l0 V (mitmFindS0 w b l0 l0 V rk 0).1
      · simp only [h0, h1, ↓reduceIte]
      · simp only [h0, h1, ↓reduceIte]
  have hlenL : (unrankExact w b l0 cL res.1 (rRem / rCnt)).length = l0 :=
    (unrankExact_spec w b l0 cL res.1 (rRem / rCnt) hrALt).1
  have hlenR : (unrankAtMost w b l0 (2 - cL) (V - res.1) (rRem % rCnt)).length = l0 :=
    (unrankAtMost_spec w b l0 (2 - cL) (V - res.1) (rRem % rCnt) (by omega) hrBLt).1
  have hdigs7 : WotsDigsInMem s7 digs (htL ly) := by
    intro c hc
    have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 ly)
    have hL2l0 : htL ly = l0 + l0 := by rw [htL_eq_half_add, hl1Eq]
    have hgetEq : wotsNat digs c = (unrankMitm w b l0 l0 V rk).getD c 0 := by
      simp only [wotsNat, hc22, ↓reduceDIte, digs, unrankWots, listToWotsDigits, hl1Eq]
      have hspec := unrankMitm_spec w b l0 l0 V rk (by rw [htotEq]; exact hrk)
      have hlen : (unrankMitm w b l0 l0 V rk).length = l0 + l0 := hspec.1
      have hlt128 : (unrankMitm w b l0 l0 V rk).getD c 0 < 128 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have := hspec.2.2.1 ((unrankMitm w b l0 l0 V rk)[c]'(by rw [hlen]; omega)) (List.getElem_mem (by rw [hlen]; omega))
        omega
      dsimp only [w, b, l0, V] at hlt128 ⊢
      rw [dif_pos hlt128]
    rw [hgetEq, huMitmEq]
    by_cases hcl0 : c < l0
    · have hpresR : s7.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) =
          s6.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) := by
        have h1 := hmem7 (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * c < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * c < 2 ^ 64)
          omega)
        simpa [s6a] using h1
      rw [hpresR, hs6Digs c hcl0]; dsimp only [b, res] at hlenL ⊢; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenL]; omega)]
    · have hsub := hs7Digs (c - l0) (by omega)
      rw [show l0 + (c - l0) = c by omega] at hsub
      rw [hsub]; dsimp only [b, res] at hlenL ⊢; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenL]; omega), hlenL]
  have hmem7_1 : MemEqOutside [(0x1260, 0x1310)] s1 s7 := by
    intro a ha
    have hOut := ha (0x1260, 0x1310) (by simp)
    have h1 := hmem7 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
    have h2 := hmem6 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
    dsimp only [s6a, s5a] at h1 h2
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg] at h1 h2
    rw [h1, h2, hmem5 a]
  -- 8. `[131..133]` `if s0 != 22 then sd zero, 168(s11)`
  have hs7_of_s2 : ∀ r ∈ ([.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg),
      s7.getReg r = s2.getReg r := by
    intro r hr
    have hnotR : r ∉ wotsRightClob := by revert r hr; decide
    have hnotL : r ∉ wotsLeftClob := by revert r hr; decide
    have hne1 : r ≠ .x1 := by revert r hr; decide
    rw [hregR r hnotR]; dsimp only [s6a]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hregL r hnotL]
    dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs5_of_s2 r hr]
  have hs7_11 : s7.getReg .x27 = ADDR_WOTS_DIGS := by
    rw [hregR .x27 (by decide)]; dsimp only [s6a]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregL .x27 (by decide)]
    dsimp only [s5a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_11]
  have hsubSk : CodeAt image (base + BitVec.ofNat 64 (4 * 131)) uwmSkipChk := by
    have := CodeAt.sub hcode 131 2 (by omega); simpa [sliceCode, hSkipChk] using this
  have hstSk := symRun_reloc uwmSymSkipChk uwmIndepSkipChk hsubSk s7 hs7pc'
    (by simp [Result.obligs, uwmSymSkipChk.res, Oblig.all])
  set s7b := uwmSymSkipChk.res.st.toState s7 _ with hs7b
  have hregSk : RegsPreserved [.x5] s7 s7b := SymState.regsPreserved (by decide) s7 _
  have hmemSk : ∀ a, s7b.getMem a = s7.getMem a := SymState.memEq_of_nil uwmMemSkipChk s7 _
  have hskipStage : ∃ stSk cycSk : Nat, ∃ s8 : MachineState,
      stSk ≤ 3 ∧ cycSk ≤ 4 ∧ Steps image s7 stSk cycSk s8 ∧
      s8.pc = base + BitVec.ofNat 64 (4 * 134) ∧
      WotsDigsInMem s8 digs (htL ly) ∧
      (htL ly = 20 → s8.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      RegsPreserved [.x5] s7 s8 ∧
      MemEqOutside [(0x1308, 0x1310)] s7 s8 := by
    by_cases hL22 : htL ly = 22
    · refine ⟨_, _, s7b, by dsimp only [uwmSymSkipChk.res]; omega, by dsimp only [uwmSymSkipChk.res]; omega,
        hstSk,
        by simp only [hs7b, SymState.toState_pc, uwmSymSkipChk.res, E.eval, CmpOp.eval,
             hs7_of_s2 .x8 (by decide), hs2_L, hL22, show (BitVec.ofNat 64 22 == 22#64) = true from by decide, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        fun c hc => (hmemSk _).trans (hdigs7 c hc),
        fun h => by omega, hregSk, fun a _ => hmemSk a⟩
    · have hL20 : htL ly = 20 := by rcases (by omega : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3) with rfl | rfl | rfl | rfl <;> simp [htL] at hL22 ⊢
      have hs7bpc : s7b.pc = base + BitVec.ofNat 64 (4 * 133) := by
        simp only [hs7b, SymState.toState_pc, uwmSymSkipChk.res, E.eval, CmpOp.eval,
          hs7_of_s2 .x8 (by decide), hs2_L, hL20, show (BitVec.ofNat 64 20 == 22#64) = false from by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubZ : CodeAt image (base + BitVec.ofNat 64 (4 * 133)) uwmSkipZ21 := by
        have := CodeAt.sub hcode 133 1 (by omega); simpa [sliceCode, hSkipZ21] using this
      have hstZ := symRun_reloc uwmSymSkipZ21 uwmIndepSkipZ21 hsubZ s7b hs7bpc (by
        simp only [Result.obligs, uwmSymSkipZ21.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
          hregSk .x27 (by decide), hs7_11]; decide)
      set s8 := uwmSymSkipZ21.res.st.toState s7b _ with hs8
      have hregZ : RegsPreserved [] s7b s8 := SymState.regsPreserved (by decide) s7b _
      have hmemZ : MemEqOutside [(0x1308, 0x1310)] s7 s8 := by
        intro a ha
        have hOut := ha (0x1308, 0x1310) (by simp)
        have hne : a ≠ ADDR_WOTS_DIGS + 168#64 := fun heq => by rw [heq] at hOut; revert hOut; decide
        simp only [hs8, SymState.toState_getMem, uwmSymSkipZ21.res, memEval, E.eval, Addr.eval,
          hregSk .x27 (by decide), hs7_11, beq_iff_eq, hne, ↓reduceIte, hmemSk]
      refine ⟨_, _, s8,
        by dsimp only [uwmSymSkipChk.res, uwmSymSkipZ21.res]; omega,
        by dsimp only [uwmSymSkipChk.res, uwmSymSkipZ21.res]; omega,
        hstSk.trans hstZ,
        by simp only [hs8, SymState.toState_pc, uwmSymSkipZ21.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun c hc => by
          rw [hmemZ _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
              rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * c < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * c < 2 ^ 64)
            omega)]
          exact hdigs7 c hc,
        fun _ => by
          simp only [hs8, SymState.toState_getMem, uwmSymSkipZ21.res, memEval, E.eval, Addr.eval,
            hregSk .x27 (by decide), hs7_11, beq_self_eq_true, ↓reduceIte],
        fun r hr => (hregZ r (by simp)).trans (hregSk r hr), hmemZ⟩
  obtain ⟨stSk, cycSk, s8, hstSkLe, hcycSkLe, hstSkip, hs8pc, hdigs8, hz21_8, hregSk8, hmem8⟩ := hskipStage
  -- 9. `[134]` `jal ra, wots_s1_idxs` + `[135]` `j [227]`
  have hstJS1 := hStepS1 s8 hs8pc
  set s8a := (s8.setReg .x1 (base + BitVec.ofNat 64 (4 * 135))).setPC s1Base
  obtain ⟨stS1, cycS1, s9, hstS1Le, hcycS1Le, hstS1, hs9pc, hs9_176, hs9_184, hregS1, hmem9⟩ :=
    wots_s1_idxs_spec hs1 (unrankWots_validX hrk) s8a
      (fun c hc => by dsimp only [s8a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hdigs8 c hc)
      rfl
      (by dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSk8 .x8 (by decide), hs7_of_s2 .x8 (by decide), hs2_L])
      (by dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSk8 .x22 (by decide), hs7_of_s2 .x22 (by decide), hs2_b])
      (by dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregSk8 .x27 (by decide), hs7_11])
  have hs9pc' : s9.pc = base + BitVec.ofNat 64 (4 * 135) := by
    rw [hs9pc]; dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hretAlign 135 (by decide)
  have hstJep : Steps image s9 1 1 (s9.setPC (base + BitVec.ofNat 64 (4 * 227))) := by
    have hf : fetch image s9 = some (.base (.JAL .x0 0x170#21)) := by
      rw [CodeAt.fetch_at hcode 135 _ hJep s9 hs9pc', decode_jal_x0_170]
    have hstep := steps_of_j hf
    have hpcEq : s9.pc + signExtend21 0x170#21 = base + BitVec.ofNat 64 (4 * 227) := by
      rw [hs9pc', BitVec.add_assoc]; rfl
    rwa [hpcEq] at hstep
  set s9a := s9.setPC (base + BitVec.ofNat 64 (4 * 227))
  have hmem9a_1 : MemEqOutside [(0x1260, 0x1320)] s1 s9a := by
    intro a ha
    have hOut := ha (0x1260, 0x1320) (by simp)
    dsimp only [s9a]; rw [MachineState.getMem_setPC]
    rw [hmem9 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
    dsimp only [s8a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem8 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
    exact hmem7_1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
  have hs9a_sp : s9a.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    dsimp only [s9a]; rw [MachineState.getReg_setPC, hregS1 .x2 (by decide)]
    dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregSk8 .x2 (by decide), hs7_of_s2 .x2 (by decide), hregMeta .x2 (by decide), hs1_sp]
  have hs9a_x3 : s9a.getReg .x3 = s.getReg .x3 := by
    dsimp only [s9a]; rw [MachineState.getReg_setPC, hregS1 .x3 (by decide)]
    dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregSk8 .x3 (by decide), hs7_of_s2 .x3 (by decide), hregMeta .x3 (by decide), hregSave .x3 (by decide)]
  have hs9a_x4 : s9a.getReg .x4 = s.getReg .x4 := by
    dsimp only [s9a]; rw [MachineState.getReg_setPC, hregS1 .x4 (by decide)]
    dsimp only [s8a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregSk8 .x4 (by decide), hs7_of_s2 .x4 (by decide), hregMeta .x4 (by decide), hregSave .x4 (by decide)]
  -- 10. `[227..241]` Restore `ra, s0..s11`, `sp += 112`, `ret`
  have hsubRest : CodeAt image (base + BitVec.ofNat 64 (4 * 227)) uwmRestore := by
    have := CodeAt.sub hcode 227 14 (by omega); simpa [sliceCode, hRestore] using this
  have hstRest := symRun_reloc uwmSymRestore uwmIndepRestore hsubRest s9a rfl (by
    simp only [Result.obligs, uwmSymRestore.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      hs9a_sp, ← hspSub, BitVec.add_zero]
    refine ⟨sp_slot_valid sp hsp8 hspLo hspHiRo 96 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 88 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 80 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 72 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 64 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 56 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 48 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 40 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 32 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 24 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 16 (by decide) (by decide),
            sp_slot_valid sp hsp8 hspLo hspHiRo 8  (by decide) (by decide),
            by simpa only [BitVec.add_zero] using sp_slot_valid sp hsp8 hspLo hspHiRo 0 (by decide) (by decide)⟩)
  set sE := uwmSymRestore.res.st.toState s9a _ with hsE
  have hregRest : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s9a sE :=
    SymState.regsPreserved (by decide) s9a _
  have hmemE : ∀ a, sE.getMem a = s9a.getMem a := SymState.memEq_of_nil uwmMemRestore s9a _
  have hsEpc : sE.pc = base + BitVec.ofNat 64 (4 * 241) := by
    simp only [hsE, SymState.toState_pc, uwmSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 241 hRet sE hsEpc
  set t := sE.setPC (sE.getReg .x1 &&& ~~~1#64)
  -- Saved slots intact in `s9a` (`0x1320 ≤ 0x50000 - 112 ≤ sp - 112`)
  have hs9a_slot : ∀ off ≤ 96, s9a.getMem (BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off) =
      s1.getMem (BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off) := fun off hoff =>
    hmem9a_1 _ (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
      right; rw [← hspSub, sp_sub112_add sp hspLo off hoff]; omega)
  have hsE_ra : sE.getReg .x1 = s.getReg .x1 := by
    simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, hs9a_sp, BitVec.add_zero]
    have h0 := hs9a_slot 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0]; exact hs1_slots.1
  have hpres_all : RegsPreserved callerClob s t := by
    intro r hr
    change sE.getReg r = s.getReg r
    rcases not_mem_callerClob_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [MachineState.getReg]
    · exact hsE_ra
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hs9a_sp]; exact hspRestore
    · rw [hregRest .x3 (by decide), hs9a_x3]
    · rw [hregRest .x4 (by decide), hs9a_x4]
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 8 (by decide)]; exact hs1_slots.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 16 (by decide)]; exact hs1_slots.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 24 (by decide)]; exact hs1_slots.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 32 (by decide)]; exact hs1_slots.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 40 (by decide)]; exact hs1_slots.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 48 (by decide)]; exact hs1_slots.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 56 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 64 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 72 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 80 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 88 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.2.2.2.2.1
    · simp only [hsE, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs9a_sp]; rw [hs9a_slot 96 (by decide)]; exact hs1_slots.2.2.2.2.2.2.2.2.2.2.2.2
  have hmemAll : MemEqOutside [(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)] s t := by
    intro a ha
    have hA := ha (0x1260, 0x1320) (by simp)
    have hB := ha (sp.toNat - 112, sp.toNat) (by simp)
    change sE.getMem a = s.getMem a
    rw [hmemE a, hmem9a_1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hA)]
    exact hs1_mem a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hB)
  have htDigs : WotsDigsInMem t digs (htL ly) := by
    intro c hc
    change sE.getMem _ = _
    rw [hmemE]; dsimp only [s9a]; rw [MachineState.getMem_setPC]
    rw [hmem9 _ (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
      have hc22 := lt_of_lt_of_le hc (htL_le_22 ly)
      have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * c < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * c < 2 ^ 64)
      left; rw [hto]; omega)]
    dsimp only [s8a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hdigs8 c hc
  have htZ21 : htL ly = 20 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64 := fun h20 => by
    change sE.getMem _ = _; rw [hmemE]; dsimp only [s9a]; rw [MachineState.getMem_setPC]
    rw [hmem9 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]
    dsimp only [s8a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hz21_8 h20
  have hstBound : uwmSymSave.res.steps + uwmSymLoadMeta.res.steps + 1 + stSp + 1 + 1 + stDm +
      uwmSymMid.res.steps + 1 + stL + 1 + stR + stSk + 1 + stS1 + 1 + uwmSymRestore.res.steps + 1 ≤
      if ly = 2 then 17200 else 12500 := by
    have hs1 : uwmSymSave.res.steps ≤ 20 := by decide
    have hs2 : uwmSymLoadMeta.res.steps ≤ 20 := by decide
    have hs3 : uwmSymMid.res.steps ≤ 10 := by decide
    have hs4 : uwmSymRestore.res.steps ≤ 20 := by decide
    have hlyCases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hlyCases with rfl | rfl | rfl | rfl <;>
    · simp only [htV, htHalfL0, htL, w, l0, V, ↓reduceIte,
        show (0 = 2) = False from by decide, show (1 = 2) = False from by decide,
        show (3 = 2) = False from by decide, show (2 = 2) = True from by decide] at hstSpLe hstLLe hstRLe hstS1Le hs0LeV ⊢
      clear * - hs1 hs2 hs3 hs4 hstSpLe hstLLe hstRLe hstS1Le hs0LeV hstDmLe hstSkLe; omega
  have hcycBound : uwmSymSave.res.cycles + uwmSymLoadMeta.res.cycles + 1 + cycSp + 1 + 1 + cycDm +
      uwmSymMid.res.cycles + 1 + cycL + 1 + cycR + cycSk + 1 + cycS1 + 1 + uwmSymRestore.res.cycles + 1 ≤
      if ly = 2 then 26300 else 18500 := by
    have hc1 : uwmSymSave.res.cycles ≤ 50 := by decide
    have hc2 : uwmSymLoadMeta.res.cycles ≤ 50 := by decide
    have hc3 : uwmSymMid.res.cycles ≤ 20 := by decide
    have hc4 : uwmSymRestore.res.cycles ≤ 50 := by decide
    have hlyCases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hlyCases with rfl | rfl | rfl | rfl <;>
    · simp only [htV, htHalfL0, htL, w, l0, V, ↓reduceIte,
        show (0 = 2) = False from by decide, show (1 = 2) = False from by decide,
        show (3 = 2) = False from by decide, show (2 = 2) = True from by decide] at hcycSpLe hcycLLe hcycRLe hcycS1Le hs0LeV ⊢
      clear * - hc1 hc2 hc3 hc4 hcycSpLe hcycLLe hcycRLe hcycS1Le hs0LeV hcycDmLe hcycSkLe; omega
  refine ⟨t, _, _, hstBound, hcycBound,
    ((((((((((((((hstSave.trans hstMeta).trans hstJSp).trans hstSp).trans hstJ124).trans hstJdm).trans hstDm).trans hstMid).trans hstJL).trans hstL).trans hstJR).trans hstR).trans hstSkip).trans hstJS1).trans hstS1).trans ((hstJep.trans hstRest).trans hret),
    by change sE.getReg .x1 &&& ~~~1#64 = _; rw [hsE_ra],
    htDigs, htZ21,
    by change sE.getMem _ = _; rw [hmemE]; dsimp only [s9a]; rw [MachineState.getMem_setPC]; exact hs9_176,
    by change sE.getMem _ = _; rw [hmemE]; dsimp only [s9a]; rw [MachineState.getMem_setPC]; exact hs9_184,
    hpres_all, hmemAll⟩

/-! ### Verify Instance (`CODE_unrank_wots_mitm` at `0x17ec`) -/

private theorem decode_vf_split : decodeInstruction 0x1d0010ef#32 = some (.base (.JAL .x1 (0x11d0#21))) := rfl
private theorem decode_vf_left  : decodeInstruction 0x1f8010ef#32 = some (.base (.JAL .x1 (0x11f8#21))) := rfl
private theorem decode_vf_right : decodeInstruction 0x2c0010ef#32 = some (.base (.JAL .x1 (0x12c0#21))) := rfl
private theorem decode_vf_s1    : decodeInstruction 0x380010ef#32 = some (.base (.JAL .x1 (0x1380#21))) := rfl

theorem unrankWotsMitm_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hdm : CodeAt image (base - 0x4b0#64) CODE_divmod_128_64)
    (hsplit : CodeAt image (base + 0x1234#64) CODE_wots_mitm_split_c2)
    (hleft  : CodeAt image (base + 0x13fc#64) CODE_wots_unrank_left_c2)
    (hright : CodeAt image (base + 0x14c8#64) CODE_wots_unrank_right_c2)
    (hs1    : CodeAt image (base + 0x1598#64) CODE_wots_s1_idxs)
    (hbase4 : base.toNat % 4 = 0)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s)
    (hck : CkptAt s)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 397)
    (hdpB : Dp0InMem s ADDR_DP0_B 10 65 520)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ CKPT_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ (if ly = 2 then 17200 else 12500) ∧
      cyc ≤ (if ly = 2 then 26300 else 18500) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 20 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)] s t :=
  unrankWotsMitm_core hcode rfl rfl
    (fun u hu => by
      have hf : fetch image u = some (.base (.JAL .x1 0x11d0#21)) := by
        rw [CodeAt.fetch_at hcode 25 _ rfl u hu, decode_vf_split]
      have hst := Steps.of_jal_ra hf
      rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
      simpa only [show BitVec.ofNat 64 (4 * 25) + 4#64 = BitVec.ofNat 64 (4 * 26) from by decide,
                  show BitVec.ofNat 64 (4 * 25) + signExtend21 0x11d0#21 = 0x1234#64 from by decide] using hst)
    rfl rfl
    (by rw [BitVec.add_assoc]; rw [show BitVec.ofNat 64 (4 * 124) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x6a0)) = -0x4b0#64 from by decide]; abel)
    rfl
    (fun u hu => by
      have hf : fetch image u = some (.base (.JAL .x1 0x11f8#21)) := by
        rw [CodeAt.fetch_at hcode 129 _ rfl u hu, decode_vf_left]
      have hst := Steps.of_jal_ra hf
      rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
      simpa only [show BitVec.ofNat 64 (4 * 129) + 4#64 = BitVec.ofNat 64 (4 * 130) from by decide,
                  show BitVec.ofNat 64 (4 * 129) + signExtend21 0x11f8#21 = 0x13fc#64 from by decide] using hst)
    (fun u hu => by
      have hf : fetch image u = some (.base (.JAL .x1 0x12c0#21)) := by
        rw [CodeAt.fetch_at hcode 130 _ rfl u hu, decode_vf_right]
      have hst := Steps.of_jal_ra hf
      rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
      simpa only [show BitVec.ofNat 64 (4 * 130) + 4#64 = BitVec.ofNat 64 (4 * 131) from by decide,
                  show BitVec.ofNat 64 (4 * 130) + signExtend21 0x12c0#21 = 0x14c8#64 from by decide] using hst)
    rfl rfl
    (fun u hu => by
      have hf : fetch image u = some (.base (.JAL .x1 0x1380#21)) := by
        rw [CodeAt.fetch_at hcode 134 _ rfl u hu, decode_vf_s1]
      have hst := Steps.of_jal_ra hf
      rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
      simpa only [show BitVec.ofNat 64 (4 * 134) + 4#64 = BitVec.ofNat 64 (4 * 135) from by decide,
                  show BitVec.ofNat 64 (4 * 134) + signExtend21 0x1380#21 = 0x1598#64 from by decide] using hst)
    rfl rfl rfl hdm hsplit hleft hright hs1 hbase4 ly rk hly hrk s hpc hro hck hdpA hdpB hsp8 hspLo hspHi ha0 ha1 ha2

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
