import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon

/-!
# `M167_2832` Pack-Signature Region 0 Loops (`SgPackSigR0.lean`)

Proves:
1. `ps_r0c_loop_spec` (`pack_sig` insns `39..82`: 133 chain-like nodes → bytes `0..2010`, `s6/s7/s5`, `digs[10..143]`).
2. `ps_r0m_loop_spec` (`pack_sig` insns `83..102`: 37 Merkle nodes → bytes `2010..2565`, `digs[144..180]`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0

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

set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: `ps_r0c_loop_spec` (`pack_sig` insns `39..82`, 133 iters)
    ============================================================================ -/

private def psR0cInit : List (BitVec 32) := (CODE_pack_sig.drop 39).take 7
private def psR0cArg1 : List (BitVec 32) := (CODE_pack_sig.drop 46).take 3
private def psR0cArg2 : List (BitVec 32) := (CODE_pack_sig.drop 50).take 3
private def psR0cBr1  : List (BitVec 32) := (CODE_pack_sig.drop 54).take 6
private def psR0cLt64 : List (BitVec 32) := (CODE_pack_sig.drop 60).take 2
private def psR0cBr2  : List (BitVec 32) := (CODE_pack_sig.drop 63).take 2
private def psR0cM64  : List (BitVec 32) := (CODE_pack_sig.drop 65).take 3
private def psR0cG128 : List (BitVec 32) := (CODE_pack_sig.drop 69).take 3
private def psR0cTail : List (BitVec 32) := (CODE_pack_sig.drop 72).take 11

shrincs_block psR0cInitSym := symRun {} psR0cInit 0x1000#64 10
shrincs_block psR0cArg1Sym := symRun {} psR0cArg1 0x1000#64 6
shrincs_block psR0cArg2Sym := symRun {} psR0cArg2 0x1000#64 6
shrincs_block psR0cBr1Sym  := symRun {} psR0cBr1  0x1000#64 8
shrincs_block psR0cLt64Sym := symRun {} psR0cLt64 0x1000#64 4
shrincs_block psR0cBr2Sym  := symRun {} psR0cBr2  0x1000#64 4
shrincs_block psR0cM64Sym  := symRun {} psR0cM64  0x1000#64 6
shrincs_block psR0cG128Sym := symRun {} psR0cG128 0x1000#64 6
shrincs_block psR0cTailSym := symRun {} psR0cTail 0x1000#64 14

private theorem psIndepR0cInit : allPcIndep psR0cInit = true := rfl
private theorem psIndepR0cArg1 : allPcIndep psR0cArg1 = true := rfl
private theorem psIndepR0cArg2 : allPcIndep psR0cArg2 = true := rfl
private theorem psIndepR0cBr1  : allPcIndep psR0cBr1  = true := rfl
private theorem psIndepR0cLt64 : allPcIndep psR0cLt64 = true := rfl
private theorem psIndepR0cBr2  : allPcIndep psR0cBr2  = true := rfl
private theorem psIndepR0cM64  : allPcIndep psR0cM64  = true := rfl
private theorem psIndepR0cG128 : allPcIndep psR0cG128 = true := rfl
private theorem psIndepR0cTail : allPcIndep psR0cTail = true := rfl

private theorem psPresR0cInit : regFilePreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x23] psR0cInitSym.res.st.regs = true := rfl
private theorem psPresR0cArg1 : regFilePreserved [.x10, .x11, .x12] psR0cArg1Sym.res.st.regs = true := rfl
private theorem psPresR0cArg2 : regFilePreserved [.x10, .x11, .x12] psR0cArg2Sym.res.st.regs = true := rfl
private theorem psPresR0cBr1  : regFilePreserved [.x5, .x6, .x7, .x28] psR0cBr1Sym.res.st.regs = true := rfl
private theorem psPresR0cLt64 : regFilePreserved [.x7, .x22] psR0cLt64Sym.res.st.regs = true := rfl
private theorem psPresR0cBr2  : regFilePreserved [.x28] psR0cBr2Sym.res.st.regs = true := rfl
private theorem psPresR0cM64  : regFilePreserved [.x7, .x23, .x28] psR0cM64Sym.res.st.regs = true := rfl
private theorem psPresR0cG128 : regFilePreserved [.x7, .x21, .x28] psR0cG128Sym.res.st.regs = true := rfl
private theorem psPresR0cTail : regFilePreserved [.x7, .x8, .x9, .x20, .x28] psR0cTailSym.res.st.regs = true := rfl

private theorem psMemR0cInit : psR0cInitSym.res.st.mem = [] := rfl
private theorem psMemR0cArg1 : psR0cArg1Sym.res.st.mem = [] := rfl
private theorem psMemR0cArg2 : psR0cArg2Sym.res.st.mem = [] := rfl
private theorem psMemR0cBr1  : psR0cBr1Sym.res.st.mem = [] := rfl
private theorem psMemR0cLt64 : psR0cLt64Sym.res.st.mem = [] := rfl
private theorem psMemR0cBr2  : psR0cBr2Sym.res.st.mem = [] := rfl
private theorem psMemR0cM64  : psR0cM64Sym.res.st.mem = [] := rfl
private theorem psMemR0cG128 : psR0cG128Sym.res.st.mem = [] := rfl

def psR0cClob : List Reg := .x8 :: .x9 :: .x18 :: .x20 :: .x21 :: .x22 :: .x23 :: callerClob
def psR0mClob : List Reg := .x8 :: .x9 :: .x18 :: .x20 :: callerClob

private theorem bit_or_shift (acc : Word) (b : Bool) (pos : Nat) (hpos : pos < 64)
    (hz : acc.getLsbD pos = false) :
    ∀ k < 64, (acc ||| (BitVec.ofNat 64 (if b then 1 else 0) <<< ((BitVec.ofNat 64 pos).toNat % 64))).getLsbD k =
      if k = pos then b else acc.getLsbD k := by
  intro k hk
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hpos, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hkp : k = pos
  · subst hkp; simp only [hz, Bool.false_or, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hk, decide_true, Bool.true_and, Bool.not_false]
    cases b <;> rfl
  · by_cases hlt : k < pos
    · simp [hkp, hlt]
    · have hgt : k - pos = (k - pos - 1) + 1 := by omega
      have h0 : (BitVec.ofNat 64 (if b then 1 else 0)).getLsbD (k - pos) = false := by
        rw [hgt]; cases b <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      simp [hkp, hlt, h0]

private theorem ps_r0c_mid_branch {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (i : Nat) (hi : i < 133) (s5 : MachineState)
    (hpc : s5.pc = if i < 64 then SG_PC_pack_sig + 0xf0#64 else SG_PC_pack_sig + 0xfc#64)
    (h9 : s5.getReg .x9 = BitVec.ofNat 64 i)
    (h7 : s5.getReg .x7 = BitVec.ofNat 64 (if (p.chainLike ⟨i, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 then 1 else 0))
    (h22 : ∀ (k : Nat) (hk : k < 64), (s5.getReg .x22).getLsbD k = if _ : k < min i 64 then (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false)
    (h23 : ∀ (k : Nat) (hk : k < 64), (s5.getReg .x23).getLsbD k = if _ : k < min (i - 64) 64 then (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false)
    (h21 : ∀ (k : Nat) (hk : k < 64), (s5.getReg .x21).getLsbD k = if _ : k < i - 128 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) :
    ∃ stB s6, Steps image s5 stB stB s6 ∧ stB ≤ 6 ∧
      s6.pc = SG_PC_pack_sig + 0x120#64 ∧
      RegsPreserved [.x7, .x21, .x22, .x23, .x28] s5 s6 ∧
      (∀ a, s6.getMem a = s5.getMem a) ∧
      (∀ (k : Nat) (hk : k < 64), (s6.getReg .x22).getLsbD k = if _ : k < min (i + 1) 64 then (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) ∧
      (∀ (k : Nat) (hk : k < 64), (s6.getReg .x23).getLsbD k = if _ : k < min (i + 1 - 64) 64 then (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) ∧
      (∀ (k : Nat) (hk : k < 64), (s6.getReg .x21).getLsbD k = if _ : k < i + 1 - 128 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) := by
  set base := SG_PC_pack_sig
  set nd := p.chainLike ⟨i, by unfold N_CHAIN_LIKE; omega⟩
  by_cases hi64 : i < 64
  · rw [if_pos hi64] at hpc
    have hstL := symRun_reloc psR0cLt64Sym psIndepR0cLt64 (CodeAt.sub hc.ps 60 2 (by decide)) s5 hpc (by trivial)
    set s5a := psR0cLt64Sym.res.st.toState s5 (psR0cLt64Sym.res.pc.eval s5 + ((base + 0xf0#64) - 0x1000#64))
    have hs5apc : s5a.pc = base + 0xf8#64 := by
      rw [SymState.toState_pc]; dsimp only [psR0cLt64Sym.res, E.eval]; exact bv_reloc_off base 0xf0#64 0x1008#64 0xf8#64 (by decide)
    have hj := hts_j hc.ps 62 0x0280006f#32 0x28#21 rfl rfl s5a hs5apc
    set s6 := s5a.setPC (s5a.pc + signExtend21 0x28#21)
    have hs5apr : RegsPreserved [.x7, .x22] s5 s5a := regsPreserved_of_sym psPresR0cLt64 s5 _
    refine ⟨_, s6, hstL.trans hj, by dsimp only [psR0cLt64Sym.res]; omega,
      by dsimp only [s6, MachineState.setPC]; rw [hs5apc]; decide,
      fun r hr => by dsimp only [s6]; rw [MachineState.getReg_setPC, hs5apr r (fun h => hr (by revert h; cases r <;> decide))],
      fun a => by dsimp only [s6]; rw [MachineState.getMem_setPC, SymState.memEq_of_nil psMemR0cLt64], ?_, ?_, ?_⟩
    · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
      dsimp only [psR0cLt64Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h7, h9]
      rw [bit_or_shift (s5.getReg .x22) (nd.getLsbD 120) i hi64 (by rw [h22 i hi64]; simp [hi64]) k hk]
      by_cases hki : k = i
      · subst hki; simp [hi64, show k < min (k + 1) 64 by omega, nd]
      · rw [if_neg hki, h22 k hk]
        by_cases hklt : k < i
        · simp [show k < min i 64 by omega, show k < min (i + 1) 64 by omega]
        · simp [show ¬ (k < min i 64) by omega, show ¬ (k < min (i + 1) 64) by omega]
    · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, hs5apr .x23 (by simp), h23 k hk]
      simp [show i - 64 = 0 by omega, show i + 1 - 64 = 0 by omega]
    · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, hs5apr .x21 (by simp), h21 k hk]
      simp [show i - 128 = 0 by omega, show i + 1 - 128 = 0 by omega]
  · rw [if_neg hi64] at hpc
    have hstBr2 := symRun_reloc psR0cBr2Sym psIndepR0cBr2 (CodeAt.sub hc.ps 63 2 (by decide)) s5 hpc (by trivial)
    set s5b := psR0cBr2Sym.res.st.toState s5 (psR0cBr2Sym.res.pc.eval s5 + ((base + 0xfc#64) - 0x1000#64))
    have hs5bpr : RegsPreserved [.x28] s5 s5b := regsPreserved_of_sym psPresR0cBr2 s5 _
    have hs5bm : ∀ a, s5b.getMem a = s5.getMem a := SymState.memEq_of_nil psMemR0cBr2 s5 _
    by_cases hi128 : i < 128
    · have hs5bpc : s5b.pc = base + 0x104#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cBr2Sym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval]; rw [h9]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xfc#64 0x1008#64 0x104#64 (by decide)
      have hstM := symRun_reloc psR0cM64Sym psIndepR0cM64 (CodeAt.sub hc.ps 65 3 (by decide)) s5b hs5bpc (by trivial)
      set s5c := psR0cM64Sym.res.st.toState s5b (psR0cM64Sym.res.pc.eval s5b + ((base + 0x104#64) - 0x1000#64))
      have hs5cpc : s5c.pc = base + 0x110#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cM64Sym.res, E.eval]; exact bv_reloc_off base 0x104#64 0x100c#64 0x110#64 (by decide)
      have hj := hts_j hc.ps 68 0x0100006f#32 0x10#21 rfl rfl s5c hs5cpc
      set s6 := s5c.setPC (s5c.pc + signExtend21 0x10#21)
      have hs5cpr : RegsPreserved [.x7, .x23, .x28] s5b s5c := regsPreserved_of_sym psPresR0cM64 s5b _
      have hsub64 : BitVec.ofNat 64 i + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (i - 64) := by
        rw [show BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 64) + 64#64 by
              rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, Nat.sub_add_cancel (by omega)],
          BitVec.add_assoc, show (64#64 + 0xffffffffffffffc0#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      refine ⟨_, s6, (hstBr2.trans hstM).trans hj, by dsimp only [psR0cBr2Sym.res, psR0cM64Sym.res]; omega,
        by dsimp only [s6, MachineState.setPC]; rw [hs5cpc]; decide,
        fun r hr => by dsimp only [s6]; rw [MachineState.getReg_setPC, hs5cpr r (fun h => hr (by revert h; cases r <;> decide)),
          hs5bpr r (fun h => hr (by revert h; cases r <;> decide))],
        fun a => by dsimp only [s6]; rw [MachineState.getMem_setPC, SymState.memEq_of_nil psMemR0cM64, hs5bm], ?_, ?_, ?_⟩
      · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, hs5cpr .x22 (by simp), hs5bpr .x22 (by simp), h22 k hk]
        simp [show min i 64 = 64 by omega, show min (i + 1) 64 = 64 by omega, hk]
      · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
        dsimp only [psR0cM64Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs5bpr .x23 (by simp), hs5bpr .x7 (by simp), hs5bpr .x9 (by simp), h7, h9, hsub64]
        rw [bit_or_shift (s5.getReg .x23) (nd.getLsbD 120) (i - 64) (by omega)
          (by rw [h23 (i - 64) (by omega)]; simp [show ¬ (i - 64 < min (i - 64) 64) by omega]) k hk]
        by_cases hki : k = i - 64
        · subst hki; rw [if_pos rfl, dif_pos (by omega)]; exact congrArg (fun x => (p.chainLike x).getLsbD 120) (Fin.ext (by dsimp only; omega))
        · rw [if_neg hki, h23 k hk]
          by_cases hklt : k < i - 64
          · rw [dif_pos (by omega), dif_pos (by omega)]
          · rw [dif_neg (by omega), dif_neg (by omega)]
      · intro k hk; dsimp only [s6]; rw [MachineState.getReg_setPC, hs5cpr .x21 (by simp), hs5bpr .x21 (by simp), h21 k hk]
        simp [show i - 128 = 0 by omega, show i + 1 - 128 = 0 by omega]
    · have hs5bpc : s5b.pc = base + 0x114#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cBr2Sym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval]; rw [h9]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xfc#64 0x1018#64 0x114#64 (by decide)
      have hstG := symRun_reloc psR0cG128Sym psIndepR0cG128 (CodeAt.sub hc.ps 69 3 (by decide)) s5b hs5bpc (by trivial)
      set s6 := psR0cG128Sym.res.st.toState s5b (psR0cG128Sym.res.pc.eval s5b + ((base + 0x114#64) - 0x1000#64))
      have hs6pc : s6.pc = base + 0x120#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cG128Sym.res, E.eval]; exact bv_reloc_off base 0x114#64 0x100c#64 0x120#64 (by decide)
      have hs6pr : RegsPreserved [.x7, .x21, .x28] s5b s6 := regsPreserved_of_sym psPresR0cG128 s5b _
      have hsub128 : BitVec.ofNat 64 i + 0xffffffffffffff80#64 = BitVec.ofNat 64 (i - 128) := by
        rw [show BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 128) + 128#64 by
              rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add, Nat.sub_add_cancel (by omega)],
          BitVec.add_assoc, show (128#64 + 0xffffffffffffff80#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      refine ⟨_, s6, hstBr2.trans hstG, by dsimp only [psR0cBr2Sym.res, psR0cG128Sym.res]; omega, hs6pc,
        fun r hr => by rw [hs6pr r (fun h => hr (by revert h; cases r <;> decide)),
          hs5bpr r (fun h => hr (by revert h; cases r <;> decide))],
        fun a => by rw [SymState.memEq_of_nil psMemR0cG128, hs5bm], ?_, ?_, ?_⟩
      · intro k hk; rw [hs6pr .x22 (by simp), hs5bpr .x22 (by simp), h22 k hk]
        simp [show min i 64 = 64 by omega, show min (i + 1) 64 = 64 by omega, hk]
      · intro k hk; rw [hs6pr .x23 (by simp), hs5bpr .x23 (by simp), h23 k hk]
        rw [dif_pos (by omega), dif_pos (by omega)]
      · intro k hk; rw [SymState.toState_getReg]; dsimp only [psR0cG128Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs5bpr .x21 (by simp), hs5bpr .x7 (by simp), hs5bpr .x9 (by simp), h7, h9, hsub128]
        rw [bit_or_shift (s5.getReg .x21) (nd.getLsbD 120) (i - 128) (by omega)
          (by rw [h21 (i - 128) (by omega)]; simp [Nat.lt_irrefl]) k hk]
        by_cases hki : k = i - 128
        · subst hki; rw [if_pos rfl, dif_pos (by omega)]; exact congrArg (fun x => (p.chainLike x).getLsbD 120) (Fin.ext (by dsimp only; omega))
        · rw [if_neg hki, h21 k hk]
          by_cases hklt : k < i - 128
          · rw [dif_pos hklt, dif_pos (by omega)]
          · rw [dif_neg hklt, dif_neg (by omega)]

private theorem ps_r0c_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (rem i : Nat) (_hirem : i + rem = 133) (_hrem : rem > 0) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0xb8#64 →
      ParsedSigInMem s p →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (15 * i) →
      s.getReg .x9 = BitVec.ofNat 64 i →
      s.getReg .x18 = 133#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      (∀ (k : Nat) (hk : k < 64), (s.getReg .x22).getLsbD k = if _ : k < min i 64 then (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) →
      (∀ (k : Nat) (hk : k < 64), (s.getReg .x23).getLsbD k = if _ : k < min (i - 64) 64 then (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) →
      (∀ (k : Nat) (hk : k < 64), (s.getReg .x21).getLsbD k = if hlt : k < i - 128 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) →
      SigBytesAt s p (15 * i) →
      ∃ st t, Steps image s st st t ∧ st ≤ 100 * rem ∧
        t.pc = SG_PC_pack_sig + 0x14c#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 1995 ∧
        t.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * 133) ∧
        (∀ (k : Nat) (hk : k < 64), (t.getReg .x22).getLsbD k = (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) ∧
        (∀ (k : Nat) (hk : k < 64), (t.getReg .x23).getLsbD k = (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) ∧
        (∀ (k : Nat) (hk : k < 64), (t.getReg .x21).getLsbD k = if _ : k < 5 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) ∧
        RegsPreserved psR0cClob s t ∧
        MemEqOutside [(0x50, 0xb60), (0x1a58 + 8 * i, 0x1e80)] s t ∧
        SigBytesAt t p 1995 ∧
        (∀ j, i ≤ j → j < 133 → t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + j))) =
          BitVec.ofNat 64 ((smallDigitsOf p).getD (11 + j) 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc hpm h8 h9 h18 h19 h20 h22 h23 h21 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set nd := p.chainLike ⟨i, by unfold N_CHAIN_LIKE; omega⟩
    have hndAt := hpm.2.2.2.2.1 ⟨i, by unfold N_CHAIN_LIKE; omega⟩
    have hnarN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * i + off :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hnarN0 : (ADDR_NARR + BitVec.ofNat 64 (32 * i)).toNat = 0x2000 + 32 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (15 * i)).toNat = 0x50 + 15 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 1. Arg1 + store_le_bytes (8 B)
    have hstA1 := symRun_reloc psR0cArg1Sym psIndepR0cArg1 (CodeAt.sub hc.ps 46 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psR0cArg1Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h20, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hnarN0]; omega) (by rw [hnarN0]; omega))
    set s1 := psR0cArg1Sym.res.st.toState s (psR0cArg1Sym.res.pc.eval s + ((base + 0xb8#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 49) := by
      rw [SymState.toState_pc]; dsimp only [psR0cArg1Sym.res, E.eval]; exact bv_reloc_off base 0xb8#64 0x100c#64 0xc4#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresR0cArg1 s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR0cArg1 s _
    obtain ⟨s2, hstS1, hs2pc, hs2pr1, hs2m1, hs2b1, hs2bo1⟩ :=
      ps_call_store_le_bytes hc 49 0x970ff0ef#32 0x1ff170#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (15 * i)) (nodeLo0 nd) 8 (by decide) (by decide) (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR0cArg1Sym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
        (by rw [SymState.toState_getReg]; dsimp only [psR0cArg1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]; exact hndAt.1)
        (by rw [SymState.toState_getReg]; rfl)
    -- 2. Arg2 + store_le_bytes (7 B)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2pm : ParsedSigInMem s2 p := hpm.of_memEqOutside hs2m
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    have hstA2 := symRun_reloc psR0cArg2Sym psIndepR0cArg2 (CodeAt.sub hc.ps 50 3 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, psR0cArg2Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [(hs2pr .x20 (by decide)).trans h20]; exact bgsAccessValid8 (by rw [hnarN 8 (by omega)]; omega) (by rw [hnarN 8 (by omega)]; omega))
    set s3 := psR0cArg2Sym.res.st.toState s2 (psR0cArg2Sym.res.pc.eval s2 + ((base + 0xc8#64) - 0x1000#64))
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 53) := by
      rw [SymState.toState_pc]; dsimp only [psR0cArg2Sym.res, E.eval]; exact bv_reloc_off base 0xc8#64 0x100c#64 0xd4#64 (by decide)
    have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresR0cArg2 s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemR0cArg2 s2 _
    have hptr8 : 0x50#64 + BitVec.ofNat 64 (15 * i) + 8#64 = 0x50#64 + BitVec.ofNat 64 (15 * i + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptr8N : (0x50#64 + BitVec.ofNat 64 (15 * i + 8)).toNat = 0x50 + 15 * i + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨s4, hstS2, hs4pc, hs4pr3, hs4m3, hs4b2, hs4bo2⟩ :=
      ps_call_store_le_bytes hc 53 0x960ff0ef#32 0x1ff160#21 rfl rfl (by decide) s3 hs3pc
        (0x50#64 + BitVec.ofNat 64 (15 * i + 8)) (nodeLo1 nd) 7 (by decide) (by decide) (by rw [hptr8N]; omega) (by rw [hptr8N]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR0cArg2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs2pr .x8 (by decide)).trans h8, hptr8])
        (by rw [SymState.toState_getReg]; dsimp only [psR0cArg2Sym.res, RegFile.get, E.eval, Addr.eval]; rw [(hs2pr .x20 (by decide)).trans h20]; exact (hs2pm.2.2.2.2.1 ⟨i, by unfold N_CHAIN_LIKE; omega⟩).2.1)
        (by rw [SymState.toState_getReg]; rfl)
    have hs4pr : RegsPreserved callerClob s s4 := hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)))
    have hs4m : MemEqOutside [(0x50, 0xb60)] s s4 := hs2m.trans (fun a ha => (hs4m3 a ha).trans (hs3m2 a))
    have hs4pm : ParsedSigInMem s4 p := hpm.of_memEqOutside hs4m
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    have hs4sig : SigBytesAt s4 p (15 * (i + 1)) := by
      intro k hk
      by_cases hk1 : k < 15 * i
      · rw [hs4bo2 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
          unfold MachineState.getByte; rw [hs3m2]
        rw [hs3b, hs2bo1 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig k hk1
      · by_cases hk2 : k < 15 * i + 8
        · set b := k - 15 * i
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (15 * i)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hs4bo2 _ (fun b' hb' heq => by
            have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
          have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hs3m2]
          rw [hs3b, hkeq, hs2b1 b (by omega), show k = 15 * i + b by omega]
          exact (encodeSig_byte_r0c_lo p i b (by omega) (by omega)).symm
        · set b := k - (15 * i + 8)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (15 * i + 8)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs4b2 b (by omega), show k = 15 * i + 8 + b by omega]
          exact (encodeSig_byte_r0c_hi p i b (by omega) (by omega)).symm
    -- 3. Bit 120 dispatch (`54..71`)
    have hstBr1 := symRun_reloc psR0cBr1Sym psIndepR0cBr1 (CodeAt.sub hc.ps 54 6 (by decide)) s4 hs4pc
      (by dsimp only [Result.obligs, Oblig.all, psR0cBr1Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [(hs4pr .x20 (by decide)).trans h20]
          exact ⟨bgsAccessValid8 (by rw [hnarN 16 (by omega)]; omega) (by rw [hnarN 16 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hnarN 8 (by omega)]; omega) (by rw [hnarN 8 (by omega)]; omega)⟩)
    set s5 := psR0cBr1Sym.res.st.toState s4 (psR0cBr1Sym.res.pc.eval s4 + ((base + 0xd8#64) - 0x1000#64))
    have hs5pr4 : RegsPreserved [.x5, .x6, .x7, .x28] s4 s5 := regsPreserved_of_sym psPresR0cBr1 s4 _
    have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemR0cBr1 s4 _
    have hs5_5 : s5.getReg .x5 = nodeLo1 nd := by
      rw [SymState.toState_getReg]; dsimp only [psR0cBr1Sym.res, RegFile.get, E.eval, Addr.eval]
      rw [(hs4pr .x20 (by decide)).trans h20]; exact (hs4pm.2.2.2.2.1 ⟨i, by unfold N_CHAIN_LIKE; omega⟩).2.1
    have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 (nodeHiBit nd) := by
      rw [SymState.toState_getReg]; dsimp only [psR0cBr1Sym.res, RegFile.get, E.eval, Addr.eval]
      rw [(hs4pr .x20 (by decide)).trans h20]; exact (hs4pm.2.2.2.2.1 ⟨i, by unfold N_CHAIN_LIKE; omega⟩).2.2
    have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0) := by
      rw [SymState.toState_getReg]; dsimp only [psR0cBr1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [(hs4pr .x20 (by decide)).trans h20, (hs4pm.2.2.2.2.1 ⟨i, by unfold N_CHAIN_LIKE; omega⟩).2.1,
        show (56#64 : Word).toNat % 64 = 56 from rfl]
      exact node_bit120_word nd
    have hs5pc_if : s5.pc = if i < 64 then base + 0xf0#64 else base + 0xfc#64 := by
      by_cases hi64 : i < 64
      · rw [if_pos hi64, SymState.toState_pc]; dsimp only [psR0cBr1Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [(hs4pr .x9 (by decide)).trans h9]; simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x1018#64 0xf0#64 (by decide)
      · rw [if_neg hi64, SymState.toState_pc]; dsimp only [psR0cBr1Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [(hs4pr .x9 (by decide)).trans h9]; simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x1024#64 0xfc#64 (by decide)
    obtain ⟨stB, s6, hstB, hstBLe, hs6pc, hs6pr5, hs6m5, hs6_22, hs6_23, hs6_21⟩ :=
      ps_r0c_mid_branch hc p i (by omega) s5 hs5pc_if
        ((hs5pr4 .x9 (by simp)).trans ((hs4pr .x9 (by decide)).trans h9)) hs5_7
        (fun k hk => by rw [hs5pr4 .x22 (by simp), hs4pr .x22 (by decide)]; exact h22 k hk)
        (fun k hk => by rw [hs5pr4 .x23 (by simp), hs4pr .x23 (by decide)]; exact h23 k hk)
        (fun k hk => by rw [hs5pr4 .x21 (by simp), hs4pr .x21 (by decide)]; exact h21 k hk)
    -- 4. Store hi digit `digs[11 + i]` & loop advance (`72..82`)
    have hs6pr : RegsPreserved (.x21 :: .x22 :: .x23 :: callerClob) s s6 :=
      (hs4pr.sgWeaken (by decide)).sgComp ((hs5pr4.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide)))
    have hs6m4 : ∀ a, s6.getMem a = s4.getMem a := fun a => (hs6m5 a).trans (hs5m4 a)
    have hdigAddr : ADDR_SMALL_DIGS + ((BitVec.ofNat 64 i + 11#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i)) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hdigN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i))).toNat = 0x1a58 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstT := symRun_reloc psR0cTailSym psIndepR0cTail (CodeAt.sub hc.ps 72 11 (by decide)) s6 hs6pc
      (by dsimp only [Result.obligs, Oblig.all, psR0cTailSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs6pr .x19 (by decide), h19, hs6pr .x9 (by decide), h9, BitVec.add_zero, hdigAddr]
          exact bgsAccessValid8 (by rw [hdigN]; omega) (by rw [hdigN]; omega))
    set s7 := psR0cTailSym.res.st.toState s6 (psR0cTailSym.res.pc.eval s6 + ((base + 0x120#64) - 0x1000#64))
    have hs7pr6 : RegsPreserved [.x7, .x8, .x9, .x20, .x28] s6 s7 := regsPreserved_of_sym psPresR0cTail s6 _
    have hs7pr : RegsPreserved psR0cClob s s7 :=
      (hs6pr.sgWeaken (by decide)).sgComp (hs7pr6.sgWeaken (by decide))
    have hs7m6 : MemEqOutside [(0x1a58 + 8 * i, 0x1a58 + 8 * i + 8)] s6 s7 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psR0cTailSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [hs6pr .x19 (by decide), h19, hs6pr .x9 (by decide), h9, BitVec.add_zero, hdigAddr]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hdigN] at h; omega)
    have hs7m : MemEqOutside [(0x50, 0xb60), (0x1a58 + 8 * i, 0x1a58 + 8 * i + 8)] s s7 :=
      (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
        (fun a ha => (hs7m6 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))).trans (hs6m4 a))
    have hs7_dig : s7.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (11 + i) 0) := by
      rw [SymState.toState_getMem]; dsimp only [psR0cTailSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs6pr .x19 (by decide), h19, hs6pr .x9 (by decide), h9, BitVec.add_zero, hdigAddr])]
      dsimp only [E.eval, BinOp.eval]
      rw [hs6pr5 .x5 (by simp), hs6pr5 .x6 (by simp), hs5_5, hs5_6,
        show (57#64 : Word).toNat % 64 = 57 from rfl, show (7#64 : Word).toNat % 64 = 7 from rfl,
        node_hiDig_chain nd, (smallDigitsOf_getD_eq p).2.2.1 i (by omega)]
    have hs7_8 : s7.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (15 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psR0cTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs6pr .x8 (by decide), h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs7_9 : s7.getReg .x9 = BitVec.ofNat 64 (i + 1) := by
      rw [SymState.toState_getReg]; dsimp only [psR0cTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs6pr .x9 (by decide), h9]; exact bv_ofNat_add i 1
    have hs7_20 : s7.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psR0cTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs6pr .x20 (by decide), h20, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs7sig : SigBytesAt s7 p (15 * (i + 1)) :=
      (SigBytesAt.of_memEqOutside (by omega) hs4sig (rs := []) (fun a _ => hs6m4 a) (by simp)).of_memEqOutside (by omega) hs7m6
        (fun r hr => by simp at hr; subst hr; left; omega)
    have hstStep := (((((hstA1.trans hstS1).trans hstA2).trans hstS2).trans hstBr1).trans hstB).trans hstT
    cases rem' with
    | zero =>
      have hi133 : i = 132 := by omega
      have hs7pc : s7.pc = base + 0x14c#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cTailSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [hs6pr .x9 (by decide), h9, hs6pr .x18 (by decide), h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x120#64 0x102c#64 0x14c#64 (by decide)
      refine ⟨_, s7, hstStep, by dsimp only [psR0cArg1Sym.res, psR0cArg2Sym.res, psR0cBr1Sym.res, psR0cTailSym.res]; omega,
        hs7pc, by rw [hs7_8, hi133], by rw [hs7_20, hi133],
        fun k hk => by rw [hs7pr6 .x22 (by simp), hs6_22 k hk]; simp [hi133, hk],
        fun k hk => by rw [hs7pr6 .x23 (by simp), hs6_23 k hk]; simp [hi133, hk],
        fun k hk => by rw [hs7pr6 .x21 (by simp), hs6_21 k hk]; simp [hi133],
        hs7pr,
        hs7m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩),
        by simpa [hi133] using hs7sig,
        fun j hj1 hj2 => by have hji : j = i := (by omega); rw [hji]; exact hs7_dig⟩
    | succ rem'' =>
      have hs7pc : s7.pc = base + 0xb8#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0cTailSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [hs6pr .x9 (by decide), h9, hs6pr .x18 (by decide), h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x120#64 0xf98#64 0xb8#64 (by decide)
      have hs7pm : ParsedSigInMem s7 p := hpm.of_memEqOutside hs7m
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; omega)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht20, ht22, ht23, ht21, htpr7, htm7, htsig, htdigs⟩ :=
        ih (i + 1) (by omega) (by omega) s7 hs7pc hs7pm hs7_8 hs7_9
          ((hs7pr6 .x18 (by simp)).trans ((hs6pr .x18 (by decide)).trans h18))
          ((hs7pr .x19 (by decide)).trans h19) hs7_20
          (fun k hk => by rw [hs7pr6 .x22 (by simp)]; exact hs6_22 k hk)
          (fun k hk => by rw [hs7pr6 .x23 (by simp)]; exact hs6_23 k hk)
          (fun k hk => by rw [hs7pr6 .x21 (by simp)]; exact hs6_21 k hk) hs7sig
      refine ⟨_, t, hstStep.trans hstR, by dsimp only [psR0cArg1Sym.res, psR0cArg2Sym.res, psR0cBr1Sym.res, psR0cTailSym.res]; omega,
        htpc, ht8, ht20, ht22, ht23, ht21, hs7pr.sgComp htpr7,
        (hs7m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
          (htm7.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)),
        htsig, fun j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji; rw [htm7 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hdigN]; omega; left; rw [hdigN]; omega)]; exact hs7_dig
          · exact htdigs j (by omega) hj2⟩

theorem ps_r0c_loop_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x9c#64)
    (hpm : ParsedSigInMem s p) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ st t, Steps image s st st t ∧ st ≤ 13500 ∧
      t.pc = SG_PC_pack_sig + 0x14c#64 ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 1995 ∧
      t.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * 133) ∧
      (∀ (k : Nat) (hk : k < 64), (t.getReg .x22).getLsbD k = (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) ∧
      (∀ (k : Nat) (hk : k < 64), (t.getReg .x23).getLsbD k = (p.chainLike ⟨64 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) ∧
      (∀ (k : Nat) (hk : k < 64), (t.getReg .x21).getLsbD k = if _ : k < 5 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) ∧
      RegsPreserved psR0cClob s t ∧
      MemEqOutside [(0x50, 0xb60), (0x1a58, 0x1e80)] s t ∧
      SigBytesAt t p 1995 ∧
      (∀ i < 133, t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (11 + i) 0)) := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psR0cInitSym psIndepR0cInit (CodeAt.sub hc.ps 39 7 (by decide)) s hpc (by trivial)
  set s1 := psR0cInitSym.res.st.toState s (psR0cInitSym.res.pc.eval s + ((base + 0x9c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xb8#64 := by
    rw [SymState.toState_pc]; dsimp only [psR0cInitSym.res, E.eval]; exact bv_reloc_off base 0x9c#64 0x101c#64 0xb8#64 (by decide)
  have hs1pr : RegsPreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x23] s s1 := regsPreserved_of_sym psPresR0cInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR0cInit s _
  obtain ⟨stL, t, hstL, hstLLe, htpc, ht8, ht20, ht22, ht23, ht21, htpr, htm, htsig, htdigs⟩ :=
    ps_r0c_loop hc p 133 0 rfl (by decide) s1 hs1pc
      (hpm.of_memEqOutside (rs := []) (fun a _ => hs1m a) (by simp) (by simp) (by simp) (by simp))
      rfl rfl rfl ((hs1pr .x19 (by simp)).trans h19) rfl
      (fun k hk => by rw [SymState.toState_getReg]; simp [psR0cInitSym.res, RegFile.get, E.eval])
      (fun k hk => by rw [SymState.toState_getReg]; simp [psR0cInitSym.res, RegFile.get, E.eval])
      (fun k hk => by rw [SymState.toState_getReg]; simp [psR0cInitSym.res, RegFile.get, E.eval])
      (fun k hk => by omega)
  exact ⟨_, t, hstI.trans hstL, by dsimp only [psR0cInitSym.res]; omega, htpc, ht8, ht20, ht22, ht23, ht21,
    (hs1pr.sgWeaken (by decide)).sgComp htpr,
    fun a ha => (htm a (by simpa using ha)).trans (hs1m a), htsig, fun i hi => htdigs i (Nat.zero_le _) hi⟩

/-! ============================================================================
    SECTION 2: `ps_r0m_loop_spec` (`pack_sig` insns `83..102`, 37 iters)
    ============================================================================ -/

private def psR0mInit : List (BitVec 32) := (CODE_pack_sig.drop 83).take 2
private def psR0mArg1 : List (BitVec 32) := (CODE_pack_sig.drop 85).take 3
private def psR0mArg2 : List (BitVec 32) := (CODE_pack_sig.drop 89).take 3
private def psR0mTail : List (BitVec 32) := (CODE_pack_sig.drop 93).take 10

shrincs_block psR0mInitSym := symRun {} psR0mInit 0x1000#64 4
shrincs_block psR0mArg1Sym := symRun {} psR0mArg1 0x1000#64 6
shrincs_block psR0mArg2Sym := symRun {} psR0mArg2 0x1000#64 6
shrincs_block psR0mTailSym := symRun {} psR0mTail 0x1000#64 14

private theorem psIndepR0mInit : allPcIndep psR0mInit = true := rfl
private theorem psIndepR0mArg1 : allPcIndep psR0mArg1 = true := rfl
private theorem psIndepR0mArg2 : allPcIndep psR0mArg2 = true := rfl
private theorem psIndepR0mTail : allPcIndep psR0mTail = true := rfl

private theorem psPresR0mInit : regFilePreserved [.x9, .x18] psR0mInitSym.res.st.regs = true := rfl
private theorem psPresR0mArg1 : regFilePreserved [.x10, .x11, .x12] psR0mArg1Sym.res.st.regs = true := rfl
private theorem psPresR0mArg2 : regFilePreserved [.x10, .x11, .x12] psR0mArg2Sym.res.st.regs = true := rfl
private theorem psPresR0mTail : regFilePreserved [.x5, .x6, .x8, .x9, .x20] psR0mTailSym.res.st.regs = true := rfl

private theorem psMemR0mInit : psR0mInitSym.res.st.mem = [] := rfl
private theorem psMemR0mArg1 : psR0mArg1Sym.res.st.mem = [] := rfl
private theorem psMemR0mArg2 : psR0mArg2Sym.res.st.mem = [] := rfl

private theorem ps_r0m_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) :
    ∀ (rem j : Nat), j + rem = 37 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x154#64 →
      ParsedSigInMem s p →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (1995 + 15 * j) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = 37#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) →
      SigBytesAt s p (1995 + 15 * j) →
      ∃ st t, Steps image s st st t ∧ st ≤ 90 * rem ∧
        t.pc = SG_PC_pack_sig + 0x19c#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2550 ∧
        RegsPreserved psR0mClob s t ∧
        MemEqOutside [(0x50, 0xb60), (0x1e80 + 8 * j, 0x1fb0)] s t ∧
        SigBytesAt t p 2550 ∧
        (Encodable p → ∀ k, j ≤ k → k < 37 → t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + k))) =
          BitVec.ofNat 64 ((smallDigitsOf p).getD (144 + k) 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro j hjrem _ s hpc hpm h8 h9 h18 h19 h20 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set nd := p.merkle ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩
    have hndAt := hpm.2.2.2.2.2 ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩
    have hnarN : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (133 + j) + off :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hnarN0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j))).toNat = 0x2000 + 32 * (133 + j) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j)).toNat = 0x50 + 1995 + 15 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA1 := symRun_reloc psR0mArg1Sym psIndepR0mArg1 (CodeAt.sub hc.ps 85 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psR0mArg1Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h20, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hnarN0]; omega) (by rw [hnarN0]; omega))
    set s1 := psR0mArg1Sym.res.st.toState s (psR0mArg1Sym.res.pc.eval s + ((base + 0x154#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 88) := by
      rw [SymState.toState_pc]; dsimp only [psR0mArg1Sym.res, E.eval]; exact bv_reloc_off base 0x154#64 0x100c#64 0x160#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresR0mArg1 s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR0mArg1 s _
    obtain ⟨s2, hstS1, hs2pc, hs2pr1, hs2m1, hs2b1, hs2bo1⟩ :=
      ps_call_store_le_bytes hc 88 0x8d4ff0ef#32 0x1ff0d4#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j)) (nodeLo0 nd) 8 (by decide) (by decide) (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR0mArg1Sym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
        (by rw [SymState.toState_getReg]; dsimp only [psR0mArg1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]; exact hndAt.1)
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2pm : ParsedSigInMem s2 p := hpm.of_memEqOutside hs2m
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    have hstA2 := symRun_reloc psR0mArg2Sym psIndepR0mArg2 (CodeAt.sub hc.ps 89 3 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, psR0mArg2Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [(hs2pr .x20 (by decide)).trans h20]; exact bgsAccessValid8 (by rw [hnarN 8 (by omega)]; omega) (by rw [hnarN 8 (by omega)]; omega))
    set s3 := psR0mArg2Sym.res.st.toState s2 (psR0mArg2Sym.res.pc.eval s2 + ((base + 0x164#64) - 0x1000#64))
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 92) := by
      rw [SymState.toState_pc]; dsimp only [psR0mArg2Sym.res, E.eval]; exact bv_reloc_off base 0x164#64 0x100c#64 0x170#64 (by decide)
    have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresR0mArg2 s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemR0mArg2 s2 _
    have hptr8 : 0x50#64 + BitVec.ofNat 64 (1995 + 15 * j) + 8#64 = 0x50#64 + BitVec.ofNat 64 (1995 + 15 * j + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptr8N : (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j + 8)).toNat = 0x50 + 1995 + 15 * j + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨s4, hstS2, hs4pc, hs4pr3, hs4m3, hs4b2, hs4bo2⟩ :=
      ps_call_store_le_bytes hc 92 0x8c4ff0ef#32 0x1ff0c4#21 rfl rfl (by decide) s3 hs3pc
        (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j + 8)) (nodeLo1 nd) 7 (by decide) (by decide) (by rw [hptr8N]; omega) (by rw [hptr8N]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psR0mArg2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [(hs2pr .x8 (by decide)).trans h8, hptr8])
        (by rw [SymState.toState_getReg]; dsimp only [psR0mArg2Sym.res, RegFile.get, E.eval, Addr.eval]; rw [(hs2pr .x20 (by decide)).trans h20]; exact (hs2pm.2.2.2.2.2 ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩).2.1)
        (by rw [SymState.toState_getReg]; rfl)
    have hs4pr : RegsPreserved callerClob s s4 := hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide)))
    have hs4m : MemEqOutside [(0x50, 0xb60)] s s4 := hs2m.trans (fun a ha => (hs4m3 a ha).trans (hs3m2 a))
    have hs4pm : ParsedSigInMem s4 p := hpm.of_memEqOutside hs4m
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
    have hs4sig : SigBytesAt s4 p (1995 + 15 * (j + 1)) := by
      intro k hk
      by_cases hk1 : k < 1995 + 15 * j
      · rw [hs4bo2 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
          unfold MachineState.getByte; rw [hs3m2]
        rw [hs3b, hs2bo1 _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig k hk1
      · by_cases hk2 : k < 1995 + 15 * j + 8
        · set b := k - (1995 + 15 * j)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hs4bo2 _ (fun b' hb' heq => by
            have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
          have hs3b : s3.getByte (0x50#64 + BitVec.ofNat 64 k) = s2.getByte (0x50#64 + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hs3m2]
          rw [hs3b, hkeq, hs2b1 b (by omega), show k = 1995 + 15 * j + b by omega]
          exact (encodeSig_byte_r0m_lo p j b (by omega) (by omega)).symm
        · set b := k - (1995 + 15 * j + 8)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (1995 + 15 * j + 8)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs4b2 b (by omega), show k = 1995 + 15 * j + 8 + b by omega]
          exact (encodeSig_byte_r0m_hi p j b (by omega) (by omega)).symm
    have hdigAddr : ADDR_SMALL_DIGS + ((BitVec.ofNat 64 j + 144#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j)) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hdigN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j))).toNat = 0x1e80 + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstT := symRun_reloc psR0mTailSym psIndepR0mTail (CodeAt.sub hc.ps 93 10 (by decide)) s4 hs4pc
      (by dsimp only [Result.obligs, Oblig.all, psR0mTailSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [(hs4pr .x20 (by decide)).trans h20, (hs4pr .x19 (by decide)).trans h19, (hs4pr .x9 (by decide)).trans h9,
            BitVec.add_zero, hdigAddr]
          exact ⟨bgsAccessValid8 (by rw [hdigN]; omega) (by rw [hdigN]; omega),
                 bgsAccessValid8 (by rw [hnarN 8 (by omega)]; omega) (by rw [hnarN 8 (by omega)]; omega)⟩)
    set s5 := psR0mTailSym.res.st.toState s4 (psR0mTailSym.res.pc.eval s4 + ((base + 0x174#64) - 0x1000#64))
    have hs5pr4 : RegsPreserved [.x5, .x6, .x8, .x9, .x20] s4 s5 := regsPreserved_of_sym psPresR0mTail s4 _
    have hs5pr : RegsPreserved psR0mClob s s5 := (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
    have hs5m4 : MemEqOutside [(0x1e80 + 8 * j, 0x1e80 + 8 * j + 8)] s4 s5 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psR0mTailSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [(hs4pr .x19 (by decide)).trans h19, (hs4pr .x9 (by decide)).trans h9, BitVec.add_zero, hdigAddr]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hdigN] at h; omega)
    have hs5m : MemEqOutside [(0x50, 0xb60), (0x1e80 + 8 * j, 0x1e80 + 8 * j + 8)] s s5 :=
      (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
        (hs5m4.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
    have hs5_dig : Encodable p → s5.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (144 + j) 0) := fun hp => by
      rw [SymState.toState_getMem]; dsimp only [psR0mTailSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [(hs4pr .x19 (by decide)).trans h19, (hs4pr .x9 (by decide)).trans h9, BitVec.add_zero, hdigAddr])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]
      rw [(hs4pr .x20 (by decide)).trans h20, (hs4pm.2.2.2.2.2 ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩).2.1,
        show (56#64 : Word).toNat % 64 = 56 from rfl,
        node_hiDig_merkle (hp.2.2.2.2.2 ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩),
        (smallDigitsOf_getD_eq p).2.2.2 j (by omega)]
    have hs5_8 : s5.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (1995 + 15 * (j + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psR0mTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x8 (by decide)).trans h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 (j + 1) := by
      rw [SymState.toState_getReg]; dsimp only [psR0mTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x9 (by decide)).trans h9]; exact bv_ofNat_add j 1
    have hs5_20 : s5.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (133 + (j + 1))) := by
      rw [SymState.toState_getReg]; dsimp only [psR0mTailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs4pr .x20 (by decide)).trans h20, BitVec.add_assoc]
      exact congrArg (ADDR_NARR + ·) (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hs5sig : SigBytesAt s5 p (1995 + 15 * (j + 1)) :=
      hs4sig.of_memEqOutside (by omega) hs5m4 (fun r hr => by simp at hr; subst hr; left; omega)
    have hstStep := (((hstA1.trans hstS1).trans hstA2).trans hstS2).trans hstT
    cases rem' with
    | zero =>
      have hj36 : j = 36 := by omega
      have hs5pc : s5.pc = base + 0x19c#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0mTailSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [(hs4pr .x9 (by decide)).trans h9, (hs4pr .x18 (by decide)).trans h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : j + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x174#64 0x1028#64 0x19c#64 (by decide)
      refine ⟨_, s5, hstStep, by dsimp only [psR0mArg1Sym.res, psR0mArg2Sym.res, psR0mTailSym.res]; omega,
        hs5pc, by rw [hs5_8, hj36], hs5pr,
        hs5m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩),
        by simpa [hj36] using hs5sig,
        fun hp k hk1 hk2 => by have hkj : k = j := (by omega); rw [hkj]; exact hs5_dig hp⟩
    | succ rem'' =>
      have hs5pc : s5.pc = base + 0x154#64 := by
        rw [SymState.toState_pc]; dsimp only [psR0mTailSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [(hs4pr .x9 (by decide)).trans h9, (hs4pr .x18 (by decide)).trans h18, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : j + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x174#64 0xfe0#64 0x154#64 (by decide)
      have hs5pm : ParsedSigInMem s5 p := hpm.of_memEqOutside hs5m
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; omega)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, htpr5, htm5, htsig, htdigs⟩ :=
        ih (j + 1) (by omega) (by omega) s5 hs5pc hs5pm hs5_8 hs5_9
          ((hs5pr4 .x18 (by simp)).trans ((hs4pr .x18 (by decide)).trans h18))
          ((hs5pr .x19 (by decide)).trans h19) hs5_20 hs5sig
      refine ⟨_, t, hstStep.trans hstR, by dsimp only [psR0mArg1Sym.res, psR0mArg2Sym.res, psR0mTailSym.res]; omega,
        htpc, ht8, hs5pr.sgComp htpr5,
        (hs5m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
          (htm5.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)),
        htsig, fun hp k hk1 hk2 => by
          by_cases hkj : k = j
          · subst hkj; rw [htm5 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hdigN]; omega; left; rw [hdigN]; omega)]; exact hs5_dig hp
          · exact htdigs hp k (by omega) hk2⟩

theorem ps_r0m_loop_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x14c#64)
    (hpm : ParsedSigInMem s p)
    (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 1995)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS)
    (h20 : s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * 133))
    (hsig : SigBytesAt s p 1995) :
    ∃ st t, Steps image s st st t ∧ st ≤ 3400 ∧
      t.pc = SG_PC_pack_sig + 0x19c#64 ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2550 ∧
      RegsPreserved psR0mClob s t ∧
      MemEqOutside [(0x50, 0xb60), (0x1e80, 0x1fb0)] s t ∧
      SigBytesAt t p 2550 ∧
      (Encodable p → ∀ j < 37, t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (144 + j) 0)) := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psR0mInitSym psIndepR0mInit (CodeAt.sub hc.ps 83 2 (by decide)) s hpc (by trivial)
  set s1 := psR0mInitSym.res.st.toState s (psR0mInitSym.res.pc.eval s + ((base + 0x14c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x154#64 := by
    rw [SymState.toState_pc]; dsimp only [psR0mInitSym.res, E.eval]; exact bv_reloc_off base 0x14c#64 0x1008#64 0x154#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18] s s1 := regsPreserved_of_sym psPresR0mInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR0mInit s _
  obtain ⟨stL, t, hstL, hstLLe, htpc, ht8, htpr, htm, htsig, htdigs⟩ :=
    ps_r0m_loop hc p 37 0 rfl (by decide) s1 hs1pc
      (hpm.of_memEqOutside (rs := []) (fun a _ => hs1m a) (by simp) (by simp) (by simp) (by simp))
      ((hs1pr .x8 (by simp)).trans h8) rfl rfl ((hs1pr .x19 (by simp)).trans h19)
      ((hs1pr .x20 (by simp)).trans h20) (hsig.of_memEqOutside (by decide) (rs := []) (fun a _ => hs1m a) (by simp))
  exact ⟨_, t, hstI.trans hstL, by dsimp only [psR0mInitSym.res]; omega, htpc, ht8,
    (hs1pr.sgWeaken (by decide)).sgComp htpr,
    fun a ha => (htm a (by simpa using ha)).trans (hs1m a), htsig, fun hp j hj => htdigs hp j (Nat.zero_le _) hj⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
