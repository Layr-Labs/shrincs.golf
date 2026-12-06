import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

/-!
# gc-F5 Verify Stubs (`GcVerify.lean`)

Machine semantics of the two gc-F5 stubs appended after the F5_2871 verify image (no existing address
moves):
- `gcHook_spec` (`VF_CODE_gc_hook`, 11 insns at `0x22a4`, entered by `jal ra` from verify word 28 right
  after the `H_MSG` query): the digest word `w0` at `0x1060` becomes `(w0 <<< 16) >>> 16` (answer bits
  `48..63` cleared), Merkle slot 41 `lo64` at `0x3600` becomes `lo64 ||| (w0 >>> 48)`, then `jal zero`
  to `check_hmsg` (`0x12c0`), which returns through the caller's `ra` to word 29. Clobbers
  `x5 x6 x7 x28` only (a subset of `check_hmsg`'s clobbers).
- `gcCstub_spec` (`VF_CODE_gc_cstub`, 4 insns at `0x22d0`, entered from the slot-34 test of the Merkle
  dispatch): `j = 41` continues on the carried path (`0x19ac`) with `s5 = 16`, every other `j` on the
  uncarried path (`0x1968`).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000

private def gcBlkHook : List (BitVec 32) := VF_CODE_gc_hook
private def gcBlkChk41 : List (BitVec 32) := (VF_CODE_gc_cstub.drop 0).take 2
private def gcBlkHit41 : List (BitVec 32) := (VF_CODE_gc_cstub.drop 2).take 2

shrincs_block gcSymHook := symRun {} gcBlkHook 0x1000#64 14
shrincs_block gcSymChk41 := symRun {} gcBlkChk41 0x1000#64 4
shrincs_block gcSymHit41 := symRun {} gcBlkHit41 0x1000#64 4

private theorem gcIndepHook : allPcIndep gcBlkHook = true := by decide
private theorem gcIndepChk41 : allPcIndep gcBlkChk41 = true := by decide
private theorem gcIndepHit41 : allPcIndep gcBlkHit41 = true := by decide
private theorem gcMemNilChk41 : gcSymChk41.res.st.mem = [] := rfl
private theorem gcMemNilHit41 : gcSymHit41.res.st.mem = [] := rfl

private theorem gcSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_gc_cstub.drop off).take len) (hlen : off + len ≤ VF_CODE_gc_cstub.length) :
    CodeAt verifyImage (0x2248#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_gc_cstub off len hlen

private theorem gcHookCode : CodeAt verifyImage 0x221c#64 gcBlkHook := codeAt_VF_gc_hook

/-- `(w <<< 16) >>> 16` keeps exactly the low 48 bits. -/
theorem gc_clear_top16 (w : Word) : (w <<< 16) >>> 16 = w &&& BitVec.ofNat 64 (2 ^ 48 - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h48 : i < 48
  · have h1 : 16 + i < 64 := by omega
    simp only [h1, decide_true, Bool.true_and, show ¬ (16 + i < 16) by omega, decide_false,
      Bool.not_false, h48, Bool.and_true, show 16 + i - 16 = i by omega]
  · have h1 : ¬ (16 + i < 64) := by omega
    simp [h1, h48]

/-- The gate-carry hook: `w0` bits `48..63` cleared in the digest buffer, `w0 >>> 48` OR-ed into Merkle
slot 41 `lo64`, then a jump to `check_hmsg` with the caller's `ra` intact. -/
theorem gcHook_spec (s : MachineState) (hpc : s.pc = 0x221c#64) :
    ∃ t, Steps verifyImage s 11 11 t ∧
      t.pc = 0x12b8#64 ∧
      t.getMem 0x1060#64 = s.getMem 0x1060#64 &&& BitVec.ofNat 64 (2 ^ 48 - 1) ∧
      t.getMem 0x3600#64 = s.getMem 0x3600#64 ||| (s.getMem 0x1060#64 >>> 48) ∧
      MemEqOutside [(0x1060, 0x1068), (0x3600, 0x3608)] s t ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t := by
  have hst := symRun_reloc gcSymHook gcIndepHook gcHookCode s hpc
    (by simp [Result.obligs, gcSymHook.res, Oblig.all])
  set t := gcSymHook.res.st.toState s (gcSymHook.res.pc.eval s + (0x221c#64 - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [gcSymHook.res]) (by simp [gcSymHook.res]), ?_, ?_, ?_, ?_,
    SymState.regsPreserved (by decide) s _⟩
  · rw [ht, SymState.toState_pc]; simp only [gcSymHook.res, E.eval]; decide
  · rw [ht, SymState.toState_getMem, ← gc_clear_top16]
    simp [gcSymHook.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · rw [ht, SymState.toState_getMem]
    simp [gcSymHook.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · rw [ht]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1060, 0x1068) (by simp)
    have h1 := ha (0x3600, 0x3608) (by simp)
    simp only [gcSymHook.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq; simp at h0 h1 this; omega)

/-- The slot-41 dispatch stub. -/
theorem gcCstub_spec (j : Nat) (hj : j < 42) (s : MachineState) (hpc : s.pc = 0x2248#64)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t, st ≤ 4 ∧ Steps verifyImage s st st t ∧
      t.pc = (if j = 41 then 0x1978#64 else 0x1934#64) ∧
      t.getReg .x21 = (if j = 41 then 16#64 else s.getReg .x21) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hpc0 : s.pc = 0x2248#64 + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; decide
  have hst1 := symRun_reloc gcSymChk41 gcIndepChk41 (gcSub 0 2 gcBlkChk41 rfl (by decide)) s hpc0
    (by simp [Result.obligs, gcSymChk41.res, Oblig.all])
  set s1 := gcSymChk41.res.st.toState s (gcSymChk41.res.pc.eval s + ((0x2248#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil gcMemNilChk41 s _
  have hne41 : (BitVec.ofNat 64 j != 41#64) = decide (j ≠ 41) := by
    by_cases h : j = 41
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 41#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, bne_iff_ne, hb]
  by_cases h41 : j = 41
  · subst h41
    have hs1_pc : s1.pc = 0x2248#64 + BitVec.ofNat 64 (4 * 2) := by
      rw [hs1, SymState.toState_pc]; simp only [gcSymChk41.res, E.eval, CmpOp.eval, h18]; decide
    have hstH := symRun_reloc gcSymHit41 gcIndepHit41 (gcSub 2 2 gcBlkHit41 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, gcSymHit41.res, Oblig.all])
    set s2 := gcSymHit41.res.st.toState s1 (gcSymHit41.res.pc.eval s1 + ((0x2248#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs2
    have hregH : RegsPreserved [.x21] s1 s2 := SymState.regsPreserved (by decide) s1 _
    refine ⟨_, s2, by simp [gcSymChk41.res, gcSymHit41.res], hst1.trans hstH, ?_, ?_,
      hreg1.trans hregH (fun r hr => reg_mem_of_subset rfl hr) (fun r hr => reg_mem_of_subset rfl hr),
      fun a => (SymState.memEq_of_nil gcMemNilHit41 s1 _ a).trans (hmem1 a)⟩
    · rw [hs2, SymState.toState_pc]; simp only [gcSymHit41.res, E.eval]; decide
    · rw [hs2, SymState.toState_getReg]; simp [gcSymHit41.res, RegFile.get, E.eval]
  · have hs1_pc : s1.pc = 0x1934#64 := by
      rw [hs1, SymState.toState_pc]
      simp only [gcSymChk41.res, E.eval, CmpOp.eval, h18, hne41, decide_eq_true h41, ↓reduceIte]; decide
    refine ⟨_, s1, by simp [gcSymChk41.res], hst1, by simp [h41, hs1_pc], ?_,
      hreg1.mono (fun r hr => reg_mem_of_subset rfl hr), hmem1⟩
    simp only [h41, ↓reduceIte]
    exact hreg1 .x21 (by decide)

end ShrincsGolfCandidate.F5_2871.Machine.GcVerify
