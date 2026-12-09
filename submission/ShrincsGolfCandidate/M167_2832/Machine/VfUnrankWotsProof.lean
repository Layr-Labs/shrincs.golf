import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight

/-!
# `M167_2832` Complete `CODE_unrank_wots_mitm` Specification (`VfUnrankWotsProof.lean`)

Composes `VfUnrankWotsBs`, `VfUnrankWotsSb`, `VfUnrankWotsLeft`, `VfUnrankWotsRight`, and
`LeafMathSpecs.divmod128_64_spec` to prove `unrankWotsMitm_spec` for `S = 2802`:
- Matches `WotsCode.unrankWots ly rk`, `WotsCode.step1Idx ly (unrankWots ly rk)` (`+176`),
  and `WotsCode.step1Idx2 ly (unrankWots ly rk)` (`+184`) bit-for-bit.
- Preserves all callee-saved registers (`sp`, `s0..s11`) via `RegsPreserved callerClob`.
- Writes ONLY `[(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)]`.
- Sharp cycle bounds: `≤ 11,400` cycles for Shape A (`ly ∈ {0, 1, 3}`, `C = 2`),
  `≤ 34,500` cycles for Shape B (`ly = 2`, `C = 1`).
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
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Bundled `CodeAt` witness for the four `S = 2802` `C = 2` verify-image extensions of `unrank_wots_mitm`. -/
structure UwmC2At (image : Image) (base : Word) : Prop where
  hSa  : CodeAt image (base + 0x1408#64) CODE_VF_uwm_shape_a_c2
  hL   : CodeAt image (base + 0x1548#64) CODE_VF_uwm_L_c2
  hR   : CodeAt image (base + 0x1654#64) CODE_VF_uwm_R_c2
  hS1i : CodeAt image (base + 0x1790#64) CODE_VF_uwm_s1i_c2

theorem codeAt_VF_uwm_c2 : UwmC2At verifyImage 0x17ec#64 :=
  ⟨codeAt_VF_uwm_shape_a_c2, codeAt_VF_uwm_L_c2, codeAt_VF_uwm_R_c2, codeAt_VF_uwm_s1i_c2⟩

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def uwmSave     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 0   14
private def uwmLoadMeta : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 14  13
private def uwmSbInit   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 73  9
private def uwmMidL     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 125 7
private def uwmMidR     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 170 1
private def uwmRestore  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 227 14

shrincs_block uwmSymSave     := symRun {} uwmSave     0x1000#64 20
shrincs_block uwmSymLoadMeta := symRun {} uwmLoadMeta 0x1000#64 16
shrincs_block uwmSymSbInit   := symRun {} uwmSbInit   0x1000#64 12
shrincs_block uwmSymMidL     := symRun {} uwmMidL     0x1000#64 10
shrincs_block uwmSymMidR     := symRun {} uwmMidR     0x1000#64 4
shrincs_block uwmSymRestore  := symRun {} uwmRestore  0x1000#64 20

private theorem uwmIndepSave     : allPcIndep uwmSave     = true := rfl
private theorem uwmIndepLoadMeta : allPcIndep uwmLoadMeta = true := rfl
private theorem uwmIndepSbInit   : allPcIndep uwmSbInit   = true := rfl
private theorem uwmIndepMidL     : allPcIndep uwmMidL     = true := rfl
private theorem uwmIndepMidR     : allPcIndep uwmMidR     = true := rfl
private theorem uwmIndepRestore  : allPcIndep uwmRestore  = true := rfl

private theorem uwmMemLoadMeta : uwmSymLoadMeta.res.st.mem = [] := rfl
private theorem uwmMemSbInit   : uwmSymSbInit.res.st.mem   = [] := rfl
private theorem uwmMemMidL     : uwmSymMidL.res.st.mem     = [] := rfl
private theorem uwmMemMidR     : uwmSymMidR.res.st.mem     = [] := rfl
private theorem uwmMemRestore  : uwmSymRestore.res.st.mem  = [] := rfl

private theorem uwm_jmp_sa_insn : CODE_unrank_wots_mitm[27]?  = some (0x39c0106f#32) := by decide
private theorem decode_jmp_sa   : decodeInstruction (0x39c0106f#32) = some (.base (.JAL .x0 0x139c#21)) := rfl
private theorem uwm_jal_dm128   : CODE_unrank_wots_mitm[124]? = some (0x961ff0ef#32) := by decide
private theorem decode_jal_dm128 : decodeInstruction (0x961ff0ef#32) = some (.base (.JAL .x1 0x1ff960#21)) := rfl
private theorem uwm_jmp_L_insn  : CODE_unrank_wots_mitm[132]? = some (0x3380106f#32) := by decide
private theorem decode_jmp_L    : decodeInstruction (0x3380106f#32) = some (.base (.JAL .x0 0x1338#21)) := rfl
private theorem uwm_jmp_R_insn  : CODE_unrank_wots_mitm[171]? = some (0x3a80106f#32) := by decide
private theorem decode_jmp_R    : decodeInstruction (0x3a80106f#32) = some (.base (.JAL .x0 0x13a8#21)) := rfl
private theorem uwm_ret_insn    : CODE_unrank_wots_mitm[241]? = some (0x00008067#32) := by decide

private theorem steps_of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private theorem wotsNat_listToWotsDigits {u : List Nat} (hlen : u.length ≤ 22) (hlt : ∀ x ∈ u, x < 128)
    {c : Nat} (hc : c < u.length) :
    wotsNat (listToWotsDigits u) c = u.getD c 0 := by
  unfold wotsNat listToWotsDigits
  rw [dif_pos (by omega)]
  have hget : u.getD c 0 = u[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hx64 : u.getD c 0 < 128 := by rw [hget]; exact hlt u[c] (List.getElem_mem hc)
  dsimp only
  rw [dif_pos hx64]

private theorem sum_getD_eq_count (u : List Nat) (b : Nat) :
    (∑ i ∈ Finset.range u.length, if u.getD i 0 = b then 1 else 0) = u.count b := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
    by_cases h : x = b <;> simp [h, beq_iff_eq, Nat.add_comm]

private theorem wotsStep1Count_eq_count {ly : Nat} {u : List Nat} (hlen : u.length = htL ly)
    (hlt : ∀ x ∈ u, x < 128) :
    wotsStep1Count ly (listToWotsDigits u) = u.count (htW ly - 2) := by
  have hL22 := htL_le_22 ly
  rw [← sum_getD_eq_count u (htW ly - 2), hlen]
  unfold wotsStep1Count
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL ly) (Finset.subset_univ _)]
  · symm
    refine Finset.sum_bij (fun i hi => ⟨i, by have := Finset.mem_range.mp hi; omega⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h => Fin.mk.inj_iff.mp h)
      (fun j hj => ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun i hi => ?_)
    have hiL : i < htL ly := Finset.mem_range.mp hi
    have hi22 : i < 22 := by omega
    have hwn := wotsNat_listToWotsDigits (by omega) hlt (by omega : i < u.length)
    simp only [wotsNat, hi22, ↓reduceDIte] at hwn
    simp only [hiL, true_and, hwn]
  · intro i _ hi; simp at hi; simp [show ¬ i.val < htL ly by omega]

private def uwmSplitClob : List Reg := uwmSaClob

private theorem uwm_split_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) (hc2 : UwmC2At image base)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (u2 : MachineState)
    (hdpA1 : Dp0InMem u2 ADDR_DP0_A 11 43 398)
    (hdpB1 : Dp0InMem u2 ADDR_DP0_B 11 66 516)
    (hcum1 : CumAInMem u2)
    (hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (if ly = 2 then 73 else 27)))
    (hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htV ly))
    (s0 rem cnt0 cnt1 c0 rem' rCnt : Nat)
    (hfind : mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rk 0 = (s0, rem))
    (hcnt0 : cnt0 = mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0)
    (hcnt1 : cnt1 = mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0)
    (hc0 : c0 = if rem < cnt0 then 0 else if rem - cnt0 < cnt1 then 1 else 2)
    (hrem' : rem' = if rem < cnt0 then rem else if rem - cnt0 < cnt1 then rem - cnt0 else rem - cnt0 - cnt1)
    (hrCnt : rCnt = dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0)) :
    ∃ u3 : MachineState, ∃ stS cycS : Nat,
      stS  ≤ (if ly = 2 then 33 * s0 + 36 else 189) ∧
      cycS ≤ (if ly = 2 then 51 * s0 + 54 else 210) ∧
      Steps image u2 stS cycS u3 ∧
      u3.pc = base + BitVec.ofNat 64 (4 * 124) ∧
      s0 ≤ htV ly ∧ c0 ≤ htC ly ∧ rem' < 2 ^ 128 ∧ 0 < rCnt ∧
      rem' / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 ∧
      u3.getReg .x23 = BitVec.ofNat 64 s0 ∧
      u3.getReg .x24 = BitVec.ofNat 64 c0 ∧
      u3.getReg .x10 = BitVec.ofNat 64 (rem' % 2 ^ 64) ∧
      u3.getReg .x11 = BitVec.ofNat 64 (rem' / 2 ^ 64) ∧
      u3.getReg .x12 = BitVec.ofNat 64 rCnt ∧
      RegsPreserved uwmSplitClob u2 u3 ∧
      (∀ a, u3.getMem a = u2.getMem a) := by
  by_cases hly2 : ly = 2
  · subst hly2
    simp only [↓reduceIte, htW, htV, htC, htHalfL0, htHalfL1, show (66 - 2 : Nat) = 64 from rfl] at hu2pc hfind hcnt0 hcnt1 hrCnt ⊢
    have hsubSbI : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) uwmSbInit := by
      simpa [uwmSbInit] using CodeAt.sub hcode 73 9 (by decide)
    have hstSbI := symRun_reloc uwmSymSbInit uwmIndepSbInit hsubSbI u2 hu2pc
      (by simp [Result.obligs, uwmSymSbInit.res, Oblig.all])
    set v := uwmSymSbInit.res.st.toState u2 _ with hv
    have hregSbI : RegsPreserved [.x5, .x6, .x7, .x23, .x28] u2 v := SymState.regsPreserved (by decide) u2 _
    have hmemSbI : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil uwmMemSbInit u2 _
    have hdpBv : Dp0InMem v ADDR_DP0_B 11 66 516 := fun k hk =>
      ⟨fun j hj => by rw [hmemSbI]; exact (hdpB1 k hk).1 j hj,
       fun sv hsv => by rw [hmemSbI]; exact (hdpB1 k hk).2.1 sv hsv,
       fun sv hlo hhi => by rw [hmemSbI]; exact (hdpB1 k hk).2.2 sv hlo hhi⟩
    obtain ⟨u3, stL, cycL, hstL_le, hcycL_le, hstL, hu3pc, _, hs0_le, hremLt, hrem128, hrPos,
            hu3_23, hu3_24, hu3_10, hu3_11, hu3_12, hregL, hmemL⟩ :=
      uwm_sb_loop_spec hcode 516 0 rk (by decide) (by simpa [mitmPref] using hrk) v hdpBv
        (by simp only [hv, SymState.toState_pc, uwmSymSbInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp [hv, uwmSymSbInit.res, RegFile.get, E.eval])
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hregSbI .x11 (by decide), hu2_11])
        (by rw [hregSbI .x12 (by decide), hu2_12])
    rw [hfind] at hstL_le hcycL_le hs0_le hremLt hrem128 hrPos hu3_23 hu3_24 hu3_10 hu3_11 hu3_12
    dsimp only at hstL_le hcycL_le hs0_le hremLt hrem128 hrPos hu3_23 hu3_24 hu3_10 hu3_11 hu3_12
    have hcnt2_zero : mitmCnt2 66 64 9 11 1 516 s0 = 0 := by unfold mitmCnt2; simp
    have hrem_sum : mitmCnt 66 64 9 11 1 516 s0 = cnt0 + cnt1 := by
      rw [hcnt0, hcnt1]; unfold mitmCnt; rw [hcnt2_zero, Nat.add_zero]
    have hc0_eq : c0 = if rem < cnt0 then 0 else 1 := by
      rw [hc0]; by_cases hlt0 : rem < cnt0
      · rw [if_pos hlt0, if_pos hlt0]
      · rw [if_neg hlt0, if_neg hlt0, if_pos (by omega)]
    have hrem'_eq : rem' = if rem < cnt0 then rem else rem - cnt0 := by
      rw [hrem']; by_cases hlt0 : rem < cnt0
      · rw [if_pos hlt0, if_pos hlt0]
      · rw [if_neg hlt0, if_neg hlt0, if_pos (by omega)]
    rw [← hcnt0, ← hrem'_eq] at hrem128 hu3_10 hu3_11
    rw [← hcnt0, ← hc0_eq] at hu3_24 hrPos hu3_12
    rw [← hrCnt] at hrPos hu3_12
    have hqLt : rem' / rCnt < dpCnt 66 64 9 c0 s0 := by
      apply (Nat.div_lt_iff_lt_mul hrPos).mpr
      by_cases hlt0 : rem < cnt0
      · have hc00 : c0 = 0 := by rw [hc0_eq, if_pos hlt0]
        have hr0 : rem' = rem := by rw [hrem'_eq, if_pos hlt0]
        rw [hc00, hr0, hrCnt, hc00, Nat.sub_zero]; exact hlt0.trans_eq hcnt0
      · have hc01 : c0 = 1 := by rw [hc0_eq, if_neg hlt0]
        have hr1 : rem' = rem - cnt0 := by rw [hrem'_eq, if_neg hlt0]
        rw [hc01, hr1, hrCnt, hc01, Nat.sub_self]
        have h1 : cnt1 = dpCnt 66 64 9 1 s0 * dpAtMost 66 64 11 0 (516 - s0) := by rw [hcnt1]; unfold mitmCnt1; rfl
        omega
    exact ⟨u3, 9 + stL, 9 + cycL, by omega, by omega,
      Steps.of_eq (hstSbI.trans hstL)
        (by rw [show uwmSymSbInit.res.steps = 9 from rfl])
        (by rw [show uwmSymSbInit.res.cycles = 9 from rfl]),
      hu3pc, hs0_le, by rw [hc0_eq]; split_ifs <;> decide, hrem128, hrPos, hqLt,
      hu3_23, hu3_24, hu3_10, hu3_11, hu3_12,
      (hregSbI.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemL, hmemSbI]⟩
  · -- Shape A (`ly ∈ {0, 1, 3}`): `[27]` jump to `CODE_VF_uwm_shape_a_c2`
    have hA_W  : htW ly = 43 := by rcases ly with _ | _ | _ | _ | k <;> simp [htW] at hly hly2 ⊢
    have hA_V  : htV ly = 398 := by rcases ly with _ | _ | _ | _ | k <;> simp [htV] at hly hly2 ⊢
    have hA_C  : htC ly = 2 := by rcases ly with _ | _ | _ | _ | k <;> simp [htC] at hly hly2 ⊢
    have hA_L0 : htHalfL0 ly = 11 := by rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0] at hly hly2 ⊢
    have hA_L1 : htHalfL1 ly = 11 := by rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1] at hly hly2 ⊢
    have hA_N  : N_HTX ly = N_HTX 0 := by rcases ly with _ | _ | _ | _ | k <;> simp [N_HTX] at hly hly2 ⊢
    simp only [hly2, ↓reduceIte] at hu2pc ⊢
    simp only [hA_W, hA_V, hA_C, hA_L0, hA_L1, show (43 - 2 : Nat) = 41 from rfl] at hu2_18 hfind hcnt0 hcnt1 hrCnt ⊢
    have hfJmp : fetch image u2 = some (.base (.JAL .x0 0x139c#21)) := by
      rw [CodeAt.fetch_at hcode 27 _ uwm_jmp_sa_insn u2 hu2pc, decode_jmp_sa]
    have hstJmp := steps_of_jal_x0 hfJmp
    set u2j := u2.setPC (u2.pc + signExtend21 0x139c#21) with hu2j
    have hu2j_pc : u2j.pc = base + 0x1408#64 := by
      change u2.pc + signExtend21 0x139c#21 = base + 0x1408#64
      rw [hu2pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 27) + signExtend21 0x139c#21 = 0x1408#64 by decide]
    obtain ⟨u3, stA, cycA, hstA_le, hcycA_le, hstA, hu3pc, hs0_le, hrem128, hrPos, hqLt,
            hu3_23, hu3_24, hu3_10, hu3_11, hu3_12, hregA, hmemA⟩ :=
      uwm_shape_a_spec hc2.hSa rk (by rw [← hA_N]; exact hrk) s0 rem hfind u2j hdpA1 hcum1 hu2j_pc hu2_11 hu2_12 hu2_18
    rw [← hcnt0, ← hcnt1] at hrem128 hrPos hqLt hu3_24 hu3_10 hu3_11 hu3_12
    rw [← hrem'] at hrem128 hqLt hu3_10 hu3_11
    rw [← hc0] at hrPos hqLt hu3_24 hu3_12
    rw [← hrCnt] at hrPos hqLt hu3_12
    exact ⟨u3, 1 + stA, 1 + cycA, by omega, by omega, hstJmp.trans hstA, hu3pc, hs0_le,
      by rw [hc0]; split_ifs <;> decide, hrem128, hrPos, hqLt,
      hu3_23, hu3_24, hu3_10, hu3_11, hu3_12,
      fun r hr => (hregA r hr).trans MachineState.getReg_setPC,
      fun a => (hmemA a).trans MachineState.getMem_setPC⟩

/-- Helper for `[227..241]` stack restore + return of `CODE_unrank_wots_mitm`. -/
private theorem uwm_restore_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u9 : MachineState)
    (hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 227))
    (hu9_sp : u9.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112))
    (hx3 : u9.getReg .x3 = s.getReg .x3) (hx4 : u9.getReg .x4 = s.getReg .x4)
    (hsaved :
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0))  = s.getReg .x1 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1))  = s.getReg .x8 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2))  = s.getReg .x9 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3))  = s.getReg .x18 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4))  = s.getReg .x19 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5))  = s.getReg .x20 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6))  = s.getReg .x21 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7))  = s.getReg .x22 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8))  = s.getReg .x23 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9))  = s.getReg .x24 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10)) = s.getReg .x25 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11)) = s.getReg .x26 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12)) = s.getReg .x27)
    (hsp_eq : s.getReg .x2 = sp) :
    ∃ t : MachineState,
      Steps image u9 15 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u9.getMem a) := by
  have hsp_toNat : ∀ k < 13, (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)).toNat = sp.toNat - 112 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_valid : ∀ k < 13, accessValid (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsubRes : CodeAt image (base + BitVec.ofNat 64 (4 * 227)) uwmRestore := by
    simpa [uwmRestore] using CodeAt.sub hcode 227 14 (by decide)
  have hoblRes : uwmSymRestore.res.obligs u9 := by
    have hp : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
        BitVec.ofNat 64 (sp.toNat - 112) + off = BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) :=
      fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
    simp only [Result.obligs, uwmSymRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu9_sp, BitVec.add_zero, and_true,
      hp 1 8#64 rfl, hp 2 16#64 rfl, hp 3 24#64 rfl, hp 4 32#64 rfl, hp 5 40#64 rfl, hp 6 48#64 rfl,
      hp 7 56#64 rfl, hp 8 64#64 rfl, hp 9 72#64 rfl, hp 10 80#64 rfl, hp 11 88#64 rfl, hp 12 96#64 rfl]
    exact ⟨hsp_valid 12 (by decide), hsp_valid 11 (by decide), hsp_valid 10 (by decide),
      hsp_valid 9 (by decide), hsp_valid 8 (by decide), hsp_valid 7 (by decide),
      hsp_valid 6 (by decide), hsp_valid 5 (by decide), hsp_valid 4 (by decide),
      hsp_valid 3 (by decide), hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      by simpa only [Nat.mul_zero, Nat.add_zero] using hsp_valid 0 (by decide)⟩
  have hstRes := symRun_reloc uwmSymRestore uwmIndepRestore hsubRes u9 hu9pc hoblRes
  set u10 := uwmSymRestore.res.st.toState u9 _ with hu10
  have hmemRes : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil uwmMemRestore u9 _
  have hu10pc : u10.pc = base + BitVec.ofNat 64 (4 * 241) := by
    simp only [hu10, SymState.toState_pc, uwmSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 241 uwm_ret_insn u10 hu10pc
  set t := u10.setPC (u10.getReg .x1 &&& ~~~1#64) with ht
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 112) + 112#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega),
      show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)]; omega
  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u9 u10 :=
    SymState.regsPreserved (by decide) u9 _
  have hu10_1 : u10.getReg .x1 = s.getReg .x1 := by
    simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval,
      hu9_sp, BitVec.add_zero]
    simpa only [Nat.mul_zero, Nat.add_zero] using hsaved.1
  have hld : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
      BitVec.ofNat 64 (sp.toNat - 112) + off = BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) :=
    fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
  refine ⟨t, Steps.of_eq (hstRes.trans hret) (by rw [show uwmSymRestore.res.steps = 14 from rfl])
      (by rw [show uwmSymRestore.res.cycles = 14 from rfl]),
    by change u10.getReg .x1 &&& ~~~1#64 = _; rw [hu10_1],
    fun r hr => by
      have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨
          r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨
          r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
        cases r <;> simp [callerClob] at hr ⊢
      rw [ht, MachineState.getReg_setPC]
      rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MachineState.getReg]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hsp_back, hsp_eq]
      · rw [hregRes .x3 (by decide), hx3]
      · rw [hregRes .x4 (by decide), hx4]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 1 8#64 rfl, hsaved.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 2 16#64 rfl, hsaved.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 3 24#64 rfl, hsaved.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 4 32#64 rfl, hsaved.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 5 40#64 rfl, hsaved.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 6 48#64 rfl, hsaved.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 7 56#64 rfl, hsaved.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 8 64#64 rfl, hsaved.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 9 72#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 10 80#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 11 88#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 12 96#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.2.2],
    fun a => by rw [ht, MachineState.getMem_setPC, hmemRes]⟩

set_option maxHeartbeats 400000 in
/-- Complete specification of `CODE_unrank_wots_mitm` (`0x17ec`, 242 insns) with its `S = 2802` `C = 2` extensions. -/
theorem unrankWotsMitm_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hc2 : UwmC2At image base)
    (hdm : CodeAt image (base - 0x4b0#64) CODE_divmod_128_64)
    (hbase4 : base.toNat % 4 = 0)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 398)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 66 516)
    (hcum : CumAInMem s)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st  ≤ (if ly = 2 then 23600 else 8900) ∧
      cyc ≤ (if ly = 2 then 34500 else 11400) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)] s t := by
  intro digs sp
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp_neg : ∀ k < 13, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (112 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (112 - 8 * k) = sp.toNat - 112 + 8 * k by omega]
  have hsp_toNat : ∀ k < 13, (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)).toNat = sp.toNat - 112 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  have hsp_valid : ∀ k < 13, accessValid (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 13 → k < 13 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hneg_simp :
      s.getReg .x2 + (18446744073709551504#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0) ∧
      s.getReg .x2 + (18446744073709551512#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1) ∧
      s.getReg .x2 + (18446744073709551520#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2) ∧
      s.getReg .x2 + (18446744073709551528#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3) ∧
      s.getReg .x2 + (18446744073709551536#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4) ∧
      s.getReg .x2 + (18446744073709551544#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5) ∧
      s.getReg .x2 + (18446744073709551552#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6) ∧
      s.getReg .x2 + (18446744073709551560#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7) ∧
      s.getReg .x2 + (18446744073709551568#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8) ∧
      s.getReg .x2 + (18446744073709551576#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9) ∧
      s.getReg .x2 + (18446744073709551584#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10) ∧
      s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11) ∧
      s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12) :=
    ⟨hsp_neg 0 (by decide), hsp_neg 1 (by decide), hsp_neg 2 (by decide), hsp_neg 3 (by decide),
     hsp_neg 4 (by decide), hsp_neg 5 (by decide), hsp_neg 6 (by decide), hsp_neg 7 (by decide),
     hsp_neg 8 (by decide), hsp_neg 9 (by decide), hsp_neg 10 (by decide), hsp_neg 11 (by decide),
     hsp_neg 12 (by decide)⟩
  -- Step 1: `[0..13]` save callee-saved registers to stack
  have hsubSave : CodeAt image base uwmSave := by simpa [uwmSave, sliceCode] using CodeAt.sub hcode 0 14 (by decide)
  have hoblSave : uwmSymSave.res.obligs s := by
    simp only [Result.obligs, uwmSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2, and_true]
    exact ⟨hsp_valid 12 (by decide), hsp_valid 11 (by decide), hsp_valid 10 (by decide),
      hsp_valid 9 (by decide), hsp_valid 8 (by decide), hsp_valid 7 (by decide),
      hsp_valid 6 (by decide), hsp_valid 5 (by decide), hsp_valid 4 (by decide),
      hsp_valid 3 (by decide), hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      hsp_valid 0 (by decide)⟩
  have hstSave := symRun_reloc uwmSymSave uwmIndepSave hsubSave s hpc hoblSave
  set u1 := uwmSymSave.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu1, SymState.toState_pc, uwmSymSave.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregSave : RegsPreserved [.x2] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSave.res, RegFile.get, E.eval, BinOp.eval,
      hneg_simp.1, Nat.mul_zero, Nat.add_zero]
  have hmemSave : MemEqOutside [(sp.toNat - 112, sp.toNat)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [uwmSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval,
          hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2] at h1
        rw [hsp_toNat _ (by decide)] at h1; omega))]
  have hsaved :
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0))  = s.getReg .x1 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1))  = s.getReg .x8 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2))  = s.getReg .x9 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3))  = s.getReg .x18 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4))  = s.getReg .x19 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5))  = s.getReg .x20 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6))  = s.getReg .x21 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7))  = s.getReg .x22 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8))  = s.getReg .x23 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9))  = s.getReg .x24 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10)) = s.getReg .x25 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11)) = s.getReg .x26 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12)) = s.getReg .x27 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      simp only [hu1, SymState.toState_getMem, uwmSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      repeat first | rw [if_pos rfl] | rw [if_pos trivial] | rw [if_neg (hsp_ne _ _ (by decide) (by decide) (by decide))])
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; exact hspHi')
  have hdpA1 : Dp0InMem u1 ADDR_DP0_A 11 43 398 :=
    hdpA.of_memEqOutside hmemSave (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; change 0x10000 + 12 * 8192 ≤ _; omega)
  have hdpB1 : Dp0InMem u1 ADDR_DP0_B 11 66 516 :=
    hdpB.of_memEqOutside hmemSave (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; change 0x28000 + 12 * 8192 ≤ _; omega)
  have hcum1 : CumAInMem u1 :=
    hcum.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; right; omega)
  have hdpLy_u1 : Dp0InMem u1 (htDp0Base ly) 11 (htW ly) (htV ly) := by
    rcases ly with _ | _ | _ | _ | k
    · exact hdpA1
    · exact hdpA1
    · exact hdpB1
    · exact hdpA1
    · omega
  have htbl8 : (htDp0Base ly).toNat % 8 = 0 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htDp0Base]
  have htblHi : (htDp0Base ly).toNat + 12 * 8192 ≤ MEMORY_BYTES := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> (simp only [htDp0Base]; decide)
  have htblLoL : 0x1320 ≤ (htDp0Base ly).toNat := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> (simp only [htDp0Base]; decide)
  have htblLoR : 0x10000 ≤ (htDp0Base ly).toNat := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> (simp only [htDp0Base]; decide)
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hW66 : htW ly ≤ 66 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htW]
  have hV560 : htV ly ≤ 560 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htV]
  have hL0_le : htHalfL0 ly ≤ 11 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0]
  have hL1_le : htHalfL1 ly ≤ 11 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1]
  have hL0_pos : 1 ≤ htHalfL0 ly := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0]
  have hL1_pos : 1 ≤ htHalfL1 ly := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1]
  have hV_ly : htV ly = if ly = 2 then 516 else 398 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htV] at hly ⊢
  have hL_eq : htL ly = if ly = 2 then 20 else 22 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htL] at hly ⊢
  have hC_eq : htC ly = if ly = 2 then 1 else 2 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htC] at hly ⊢
  have hL0_eq' : htHalfL0 ly = if ly = 2 then 9 else 11 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0] at hly ⊢
  have hL1_eq' : htHalfL1 ly = 11 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1] at hly ⊢
  -- Step 2: `[14..26]` load `HT_META[ly]` and branch on `ly == 2`
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 ly := by rw [hregSave .x10 (by decide), ha0]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by rw [hregSave .x11 (by decide), ha1]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by rw [hregSave .x12 (by decide), ha2]
  have hmeta := hro1.htMeta ly hly
  have hly128 : BitVec.ofNat 64 ly <<< 7 = BitVec.ofNat 64 (128 * ly) := by
    rw [bv_shl_ofNat_eq ly 7 (by decide) (by omega), show ly * 2 ^ 7 = 128 * ly by omega]
  have hmeta_fold : ∀ (c off : Word), c = DATA_BASE + off →
      BitVec.ofNat 64 (128 * ly) + c = DATA_BASE + BitVec.ofNat 64 (128 * ly) + off := fun c off hc => by
    rw [hc]; abel
  have hmf24  := hmeta_fold 16774936#64 24#64 rfl
  have hmf32  := hmeta_fold 16774944#64 32#64 rfl
  have hmf40  := hmeta_fold 16774952#64 40#64 rfl
  have hmf96  := hmeta_fold 16775008#64 96#64 rfl
  have hmf104 := hmeta_fold 16775016#64 104#64 rfl
  have hmeta_valid : ∀ off, off % 8 = 0 → off < 128 →
      accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt => by
    have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
        DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
    rw [h1]; exact accessValid_of_nat _ 8
      (by rw [rodata_addr_toNat _ (by omega)]; unfold MEMORY_BYTES RODATA_LO; omega)
      (by rw [rodata_addr_toNat _ (by omega)]; unfold RODATA_LO; omega)
  have hsubMeta : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) uwmLoadMeta := by
    simpa [uwmLoadMeta] using CodeAt.sub hcode 14 13 (by decide)
  have hoblMeta : uwmSymLoadMeta.res.obligs u1 := by
    simp only [Result.obligs, uwmSymLoadMeta.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128,
      hmf24, hmf32, hmf40, hmf96, hmf104, and_true]
    exact ⟨hmeta_valid 104 (by decide) (by decide), hmeta_valid 96 (by decide) (by decide),
      hmeta_valid 40 (by decide) (by decide), hmeta_valid 32 (by decide) (by decide),
      hmeta_valid 24 (by decide) (by decide)⟩
  have hstMeta := symRun_reloc uwmSymLoadMeta uwmIndepLoadMeta hsubMeta u1 hu1pc hoblMeta
  set u2 := uwmSymLoadMeta.res.st.toState u1 _ with hu2
  have hregMeta : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22] u1 u2 :=
    SymState.regsPreserved (by decide) u1 _
  have hmemMeta : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil uwmMemLoadMeta u1 _
  have hu2_8  : u2.getReg .x8  = BitVec.ofNat 64 (htL ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf24]; exact hmeta.2.2.2.1
  have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htV ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf40]; exact hmeta.2.2.2.2.2.1
  have hu2_19 : u2.getReg .x19 = htDp0Base ly := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf96]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf104]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf24, hmf104,
      hmeta.2.2.2.1, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hadd := htL_eq_half_add ly; have hL22 := htL_le_22 ly
    rw [bv_ofNat_sub (by omega) (by omega), show htL ly - htHalfL0 ly = htHalfL1 ly by omega]
  have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf32, hmeta.2.2.2.2.1,
      show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) from rfl]
    have hW2 := htW_ge_2 ly; have hW64 := htW_le_128 ly
    rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (if ly = 2 then 73 else 27)) := by
    by_cases h2 : ly = 2
    · subst h2
      simp only [↓reduceIte, hu2, SymState.toState_pc, uwmSymLoadMeta.res, E.eval, CmpOp.eval, hu1_10,
        show BitVec.ofNat 64 2 = 2#64 from rfl, beq_self_eq_true]
      exact bv_reloc_off base _ _ _ rfl
    · have hne2 : (BitVec.ofNat 64 ly == 2#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1; omega
      simp only [h2, ↓reduceIte, hu2, SymState.toState_pc, uwmSymLoadMeta.res, E.eval, CmpOp.eval, hu1_10,
        hne2, Bool.false_eq_true]
      exact bv_reloc_off base _ _ _ rfl
  -- Step 3: Split search (Shape A vs Shape B) reaching `[124]`
  set res  := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rk 0
  set s0   := res.1
  set rem  := res.2
  set cnt0 := mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0
  set cnt1 := mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0
  set c0   := if rem < cnt0 then 0 else if rem - cnt0 < cnt1 then 1 else 2
  set rem' := if rem < cnt0 then rem else if rem - cnt0 < cnt1 then rem - cnt0 else rem - cnt0 - cnt1
  set rCnt := dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0)
  obtain ⟨u3, stS, cycS, hstS_le, hcycS_le, hstS, hu3pc, hs0_le, hc0_leC, hrem128, hrPos, hqLt,
          hu3_23, hu3_24, hu3_10, hu3_11, hu3_12, hregS, hmemS'⟩ :=
    uwm_split_spec hcode hc2 ly rk hly hrk u2
      (fun k hk => ⟨fun j hj => by rw [hmemMeta]; exact (hdpA1 k hk).1 j hj,
        fun sv hsv => by rw [hmemMeta]; exact (hdpA1 k hk).2.1 sv hsv,
        fun sv hlo hhi => by rw [hmemMeta]; exact (hdpA1 k hk).2.2 sv hlo hhi⟩)
      (fun k hk => ⟨fun j hj => by rw [hmemMeta]; exact (hdpB1 k hk).1 j hj,
        fun sv hsv => by rw [hmemMeta]; exact (hdpB1 k hk).2.1 sv hsv,
        fun sv hlo hhi => by rw [hmemMeta]; exact (hdpB1 k hk).2.2 sv hlo hhi⟩)
      (fun i hi => by rw [hmemMeta, hmemMeta]; exact hcum1 i hi)
      hu2pc (by rw [hregMeta .x11 (by decide), hu1_11]) (by rw [hregMeta .x12 (by decide), hu1_12]) hu2_18
      s0 rem cnt0 cnt1 c0 rem' rCnt (Prod.eta _).symm rfl rfl rfl rfl rfl
  have hmemS : ∀ a, u3.getMem a = u1.getMem a := fun a => by rw [hmemS', hmemMeta]
  -- Step 4: `[124]` `jal divmod_128_64`
  have hf_jal : fetch image u3 = some (.base (.JAL .x1 0x1ff960#21)) := by
    rw [CodeAt.fetch_at hcode 124 _ uwm_jal_dm128 u3 hu3pc, decode_jal_dm128]
  have hjal := Steps.of_jal_ra hf_jal
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ff960#21) with hu3j
  have hu3j_pc : u3j.pc = base - 0x4b0#64 := by
    change u3.pc + signExtend21 0x1ff960#21 = base - 0x4b0#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + signExtend21 0x1ff960#21 = -0x4b0#64 by decide,
      ← sub_eq_add_neg]
  have hrCnt63 : rCnt < 2 ^ 63 := dpAtMost_lt_2p63 (htW ly) (htHalfL1 ly) (htC ly - c0) (htV ly - s0)
    hW2 hW66 hL1_le
  obtain ⟨u4, stDm, cycDm, hstDm_le, hcycDm_le, hstDm, hu4pc, hu4_10, hu4_11, hu4_12, hregDm, hmemDm⟩ :=
    divmod128_64_spec hdm u3j hu3j_pc (BitVec.ofNat 64 (rem' % 2 ^ 64)) (BitVec.ofNat 64 (rem' / 2 ^ 64)) rCnt
      hrPos hrCnt63 (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_10])
      (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_11])
      (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_12])
  have hV_eq : (BitVec.ofNat 64 (rem' % 2 ^ 64)).toNat + (BitVec.ofNat 64 (rem' / 2 ^ 64)).toNat * 2 ^ 64 = rem' := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)),
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by omega)), Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  rw [hV_eq] at hu4_10 hu4_11 hu4_12
  have hc0_le2 : c0 ≤ 2 := by dsimp only [c0]; split_ifs <;> decide
  have hq64 : rem' / rCnt < 2 ^ 64 := by
    have hq' : rem' / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 := hqLt
    rcases (show c0 = 0 ∨ c0 = 1 ∨ c0 = 2 by omega) with h | h | h
    · rw [h] at hq'; exact lt_trans hq' (lt_trans (dpCnt_zero_lt_2p63 _ _ _ hW2 hW66 hL0_le) (by decide))
    · rw [h] at hq'; exact lt_trans hq' (lt_trans (dpCnt_one_lt_2p63 _ _ _ hW2 hW66 hL0_le) (by decide))
    · rw [h] at hq'; exact lt_trans hq' (lt_trans (dpCnt_two_lt_2p63 _ _ _ hW2 hW66 hL0_le) (by decide))
  rw [Nat.mod_eq_of_lt hq64] at hu4_10
  have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 125) := by
    rw [hu4pc, hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + 4#64 = BitVec.ofNat 64 (4 * 125) by decide]
    apply BitVec.eq_of_toNat_eq
    have hev : (base + BitVec.ofNat 64 (4 * 125)).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega
    rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 from rfl]
    have hlt := (base + BitVec.ofNat 64 (4 * 125)).isLt
    have hbit : ∀ n < 2 ^ 64, n % 2 = 0 → n &&& (2 ^ 64 - 2) = n := fun n hn h0 => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 64
      · by_cases hi0 : i = 0
        · subst hi0; simp [Nat.testBit_zero, h0]
        · have hmask : (2 ^ 64 - 2 : Nat).testBit i = true := by
            have h64 : (2 ^ 64 - 2 : Nat) = ((2 ^ 63 - 1) <<< 1) := by decide
            rw [h64, Nat.testBit_shiftLeft]
            simp only [show 1 ≤ i by omega, decide_true, Bool.true_and]
            have : (2 ^ 63 - 1 : Nat) = 2 ^ 63 - 1 := rfl
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [hmask, Bool.and_true]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))),
            Bool.false_and]
    exact hbit _ hlt hev
  have hreg_u2u4 : RegsPreserved (uwmSplitClob ++ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) u2 u4 :=
    fun r hr => by
      have h1 : u4.getReg r = u3j.getReg r :=
        RegsPreserved.mono (c₂ := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31])
          hregDm (by decide) r (by intro h; apply hr; simp only [List.mem_append]; right; exact h)
      have h2 : u3j.getReg r = u3.getReg r := by
        rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro heq; subst heq; apply hr; decide)]
      exact h1.trans (h2.trans (hregS r (by intro h; apply hr; simp only [List.mem_append]; left; exact h)))
  have hmemu4 : ∀ a, u4.getMem a = u1.getMem a := fun a => by
    rw [hmemDm, hu3j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemS]
  have hu4_sp : u4.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [hreg_u2u4 .x2 (by decide), hregMeta .x2 (by decide), hu1_sp]
  have hu4_8  : u4.getReg .x8  = BitVec.ofNat 64 (htL ly) := by rw [hreg_u2u4 .x8 (by decide), hu2_8]
  have hu4_18 : u4.getReg .x18 = BitVec.ofNat 64 (htV ly) := by rw [hreg_u2u4 .x18 (by decide), hu2_18]
  have hu4_19 : u4.getReg .x19 = htDp0Base ly := by rw [hreg_u2u4 .x19 (by decide), hu2_19]
  have hu4_20 : u4.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by rw [hreg_u2u4 .x20 (by decide), hu2_20]
  have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by rw [hreg_u2u4 .x21 (by decide), hu2_21]
  have hu4_22 : u4.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by rw [hreg_u2u4 .x22 (by decide), hu2_22]
  have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 s0 := by
    rw [hregDm .x23 (by decide), hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_23]
  have hu4_24 : u4.getReg .x24 = BitVec.ofNat 64 c0 := by
    rw [hregDm .x24 (by decide), hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_24]
  -- Step 5: `[125..131]` `uwmMidL` + `[132]` jump to `CODE_VF_uwm_L_c2`
  have hsubML : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) uwmMidL := by
    simpa [uwmMidL] using CodeAt.sub hcode 125 7 (by decide)
  have hstML := symRun_reloc uwmSymMidL uwmIndepMidL hsubML u4 hu4pc'
    (by simp [Result.obligs, uwmSymMidL.res, Oblig.all])
  set u5 := uwmSymMidL.res.st.toState u4 _ with hu5
  have hregML : RegsPreserved [.x10, .x11, .x12, .x25, .x26, .x27] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmemu5 : ∀ a, u5.getMem a = u1.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemMidL, hmemu4]
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 132) := by
    simp only [hu5, SymState.toState_pc, uwmSymMidL.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jmpL : fetch image u5 = some (.base (.JAL .x0 0x1338#21)) := by
    rw [CodeAt.fetch_at hcode 132 _ uwm_jmp_L_insn u5 hu5pc, decode_jmp_L]
  have hstJmpL := steps_of_jal_x0 hf_jmpL
  set u5j := u5.setPC (u5.pc + signExtend21 0x1338#21) with hu5j
  have hu5j_pc : u5j.pc = base + 0x1548#64 := by
    change u5.pc + signExtend21 0x1338#21 = base + 0x1548#64
    rw [hu5pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 132) + signExtend21 0x1338#21 = 0x1548#64 by decide]
  have hdpLy_u5 : Dp0InMem u5j (htDp0Base ly) 11 (htW ly) (htV ly) :=
    fun k hk => ⟨fun j hj => by rw [hu5j, MachineState.getMem_setPC, hmemu5]; exact (hdpLy_u1 k hk).1 j hj,
      fun sv hsv => by rw [hu5j, MachineState.getMem_setPC, hmemu5]; exact (hdpLy_u1 k hk).2.1 sv hsv,
      fun sv hlo hhi => by rw [hu5j, MachineState.getMem_setPC, hmemu5]; exact (hdpLy_u1 k hk).2.2 sv hlo hhi⟩
  -- Step 6: left half unrank (`uwm_L_loop_spec`) -> returns to `[170]`
  have hL0_eq : htHalfL0 ly - 1 + 1 = htHalfL0 ly := by omega
  obtain ⟨u6, stL, cycL, hstL_le, hcycL_le, hstL, hu6pc, hu6_digs, hregL, hmemL⟩ :=
    uwm_L_loop_spec hc2.hL htbl8 htblHi htblLoL le_rfl hL0_le hW2 hW66 hV560
      (htHalfL0 ly - 1) 0 c0 s0 (rem' / rCnt) (by omega) hc0_le2 hs0_le (by rwa [hL0_eq]) u5j hdpLy_u5 hu5j_pc
      (by simp only [hu5j, MachineState.getReg_setPC, hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_23, BitVec.add_zero])
      (by simp only [hu5j, MachineState.getReg_setPC, hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_24, BitVec.add_zero])
      (by simp [hu5j, hu5, uwmSymMidL.res, RegFile.get, E.eval])
      (by rw [hu5j, MachineState.getReg_setPC, hregML .x19 (by decide), hu4_19])
      (by rw [hu5j, MachineState.getReg_setPC, hregML .x20 (by decide), hu4_20])
      (by rw [hu5j, MachineState.getReg_setPC, hregML .x22 (by decide), hu4_22])
      (by simp only [hu5j, MachineState.getReg_setPC, hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_10, BitVec.add_zero])
      (by simp only [hu5j, MachineState.getReg_setPC, hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Step 7: `[170]` `uwmMidR` + `[171]` jump to `CODE_VF_uwm_R_c2` + `uwm_R_init_spec`
  have hsubMR : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) uwmMidR := by
    simpa [uwmMidR] using CodeAt.sub hcode 170 1 (by decide)
  have hstMR := symRun_reloc uwmSymMidR uwmIndepMidR hsubMR u6 hu6pc
    (by simp [Result.obligs, uwmSymMidR.res, Oblig.all])
  set u7a := uwmSymMidR.res.st.toState u6 _ with hu7a
  have hregMR : RegsPreserved [.x10] u6 u7a := SymState.regsPreserved (by decide) u6 _
  have hmemMR : ∀ a, u7a.getMem a = u6.getMem a := SymState.memEq_of_nil uwmMemMidR u6 _
  have hu7apc : u7a.pc = base + BitVec.ofNat 64 (4 * 171) := by
    simp only [hu7a, SymState.toState_pc, uwmSymMidR.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jmpR : fetch image u7a = some (.base (.JAL .x0 0x13a8#21)) := by
    rw [CodeAt.fetch_at hcode 171 _ uwm_jmp_R_insn u7a hu7apc, decode_jmp_R]
  have hstJmpR := steps_of_jal_x0 hf_jmpR
  set u7j := u7a.setPC (u7a.pc + signExtend21 0x13a8#21) with hu7j
  have hu7j_pc : u7j.pc = base + 0x1654#64 := by
    change u7a.pc + signExtend21 0x13a8#21 = base + 0x1654#64
    rw [hu7apc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 171) + signExtend21 0x13a8#21 = 0x1654#64 by decide]
  have hu6_8  : u6.getReg .x8  = BitVec.ofNat 64 (htL ly) := by rw [hregL .x8 (by decide), hu5j, MachineState.getReg_setPC, hregML .x8 (by decide), hu4_8]
  have hu6_18 : u6.getReg .x18 = BitVec.ofNat 64 (htV ly) := by rw [hregL .x18 (by decide), hu5j, MachineState.getReg_setPC, hregML .x18 (by decide), hu4_18]
  have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 s0 := by rw [hregL .x23 (by decide), hu5j, MachineState.getReg_setPC, hregML .x23 (by decide), hu4_23]
  have hu6_24 : u6.getReg .x24 = BitVec.ofNat 64 c0 := by rw [hregL .x24 (by decide), hu5j, MachineState.getReg_setPC, hregML .x24 (by decide), hu4_24]
  obtain ⟨u7, stRI, hstRI_le, hstRI, hu7pc, hu7_11, hu7_12, hregRI, hmemRI⟩ :=
    uwm_R_init_spec hc2.hR ly c0 hly hc0_leC u7j hu7j_pc
      (by rw [hu7j, MachineState.getReg_setPC, hregMR .x8 (by decide), hu6_8])
      (by rw [hu7j, MachineState.getReg_setPC, hregMR .x24 (by decide), hu6_24])
  have hmem_u6u7 : ∀ a, u7.getMem a = u6.getMem a := fun a => by
    rw [hmemRI, hu7j, MachineState.getMem_setPC, hmemMR]
  have hdpLy_u7 : Dp0InMem u7 (htDp0Base ly) 11 (htW ly) (htV ly) :=
    (hdpLy_u5.of_memEqOutside hmemL hV560 le_rfl htblHi (by
      intro r hr; simp at hr; subst hr; left; omega)).of_memEqOutside
      (show MemEqOutside [] u6 u7 from fun a _ => hmem_u6u7 a) hV560 le_rfl htblHi (by simp)
  -- Step 8: right half unrank (`uwm_R_loop_spec`) -> returns to `[213]`
  have hL1_eq : htHalfL1 ly - 1 + 1 = htHalfL1 ly := by omega
  have hrMod : rem' % rCnt < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly - 1 + 1) (htC ly - c0) (htV ly - s0) := by
    rw [hL1_eq]; exact Nat.mod_lt _ hrPos
  have hC_le2 : htC ly ≤ 2 := by rw [hC_eq]; split_ifs <;> omega
  obtain ⟨u8, stR, cycR, hstR_le, hcycR_le, hstR, hu8pc, hu8_digs, hregR, hmemR⟩ :=
    uwm_R_loop_spec (l0 := htHalfL0 ly) hc2.hR htbl8 htblHi htblLoR le_rfl hL1_le
      (by have := htL_eq_half_add ly; have := htL_le_22 ly; omega)
      hW2 hW66 hV560
      (htHalfL1 ly - 1) 0 (htC ly - c0) (htV ly - s0) (rem' % rCnt) (by omega) (by omega) (by omega) hrMod u7 hdpLy_u7 hu7pc
      (by rw [hregRI .x10 (by decide), hu7j, MachineState.getReg_setPC]
          simp only [hu7a, SymState.toState_getReg, uwmSymMidR.res, RegFile.get, E.eval, BinOp.eval, hu6_18, hu6_23]
          exact bv_ofNat_sub hs0_le (by omega))
      hu7_11 hu7_12
      (by rw [hregRI .x19 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x19 (by decide), hregL .x19 (by decide), hu5j, MachineState.getReg_setPC, hregML .x19 (by decide), hu4_19])
      (by rw [hregRI .x20 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x20 (by decide), hregL .x20 (by decide), hu5j, MachineState.getReg_setPC, hregML .x20 (by decide), hu4_20])
      (by rw [hregRI .x21 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x21 (by decide), hregL .x21 (by decide), hu5j, MachineState.getReg_setPC, hregML .x21 (by decide), hu4_21])
      (by rw [hregRI .x22 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x22 (by decide), hregL .x22 (by decide), hu5j, MachineState.getReg_setPC, hregML .x22 (by decide), hu4_22])
      (by rw [hregRI .x26 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x26 (by decide), hregL .x26 (by decide), hu5j, MachineState.getReg_setPC]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_12, BitVec.add_zero])
      (by rw [hregRI .x27 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x27 (by decide), hregL .x27 (by decide), hu5j, MachineState.getReg_setPC]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Establish `WotsDigsInMem u8 digs (htL ly)` and `wotsStep1Count ly digs ≤ htC ly`
  set uL := unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem' / rCnt)
  set uR := unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem' % rCnt)
  have hMitm_eq : unrankMitm (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rk = uL ++ uR := by
    by_cases hlt0 : rem < cnt0
    · unfold unrankMitm; dsimp only [uL, uR, c0, rem', rCnt]; rw [if_pos hlt0, if_pos hlt0, if_pos hlt0, Nat.sub_zero]
    · by_cases hlt1 : rem - cnt0 < cnt1
      · unfold unrankMitm; dsimp only [uL, uR, c0, rem', rCnt]
        rw [if_neg hlt0, if_neg hlt0, if_neg hlt0, if_pos hlt1, if_pos hlt1, if_pos hlt1]
      · unfold unrankMitm; dsimp only [uL, uR, c0, rem', rCnt]
        rw [if_neg hlt0, if_neg hlt0, if_neg hlt0, if_neg hlt1, if_neg hlt1, if_neg hlt1]
  have huL_spec := unrankExact_spec (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem' / rCnt) hqLt
  have huR_spec := unrankAtMost_spec (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem' % rCnt)
    (by omega) (Nat.mod_lt _ hrPos)
  have hMitm_len : (uL ++ uR).length = htL ly := by
    rw [List.length_append, huL_spec.1, huR_spec.1, ← htL_eq_half_add]
  have hMitm_lt128 : ∀ x ∈ uL ++ uR, x < 128 := fun x hx => by
    have hw128 := htW_le_128 ly
    rcases List.mem_append.mp hx with hx | hx
    · exact lt_of_lt_of_le (huL_spec.2.2.1 x hx) hw128
    · exact lt_of_lt_of_le (huR_spec.2.2.1 x hx) hw128
  have hstep1_le : wotsStep1Count ly digs ≤ htC ly := by
    dsimp only [digs]; unfold unrankWots; rw [hMitm_eq, wotsStep1Count_eq_count hMitm_len hMitm_lt128,
      List.count_append]
    have hLcnt : uL.count (htW ly - 2) = c0 := huL_spec.2.2.2.1
    have hRcnt : uR.count (htW ly - 2) ≤ htC ly - c0 := huR_spec.2.2.2.1
    omega
  have hdigs_u8 : WotsDigsInMem u8 digs (htL ly) := by
    intro c hc
    have hwn : wotsNat digs c = (uL ++ uR).getD c 0 := by
      dsimp only [digs]; unfold unrankWots; rw [hMitm_eq]
      exact wotsNat_listToWotsDigits (by rw [hMitm_len]; exact htL_le_22 ly) hMitm_lt128 (by omega)
    rw [hwn]
    by_cases hcl : c < htHalfL0 ly
    · have hgetD : (uL ++ uR).getD c 0 = uL.getD c 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [huL_spec.1]; exact hcl)]
      rw [hgetD]
      have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
        rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR _ (by intro r hr; simp at hr; subst hr; rw [haddr_toNat]; omega), hmem_u6u7]
      have h0 := hu6_digs c (by omega)
      simpa only [Nat.zero_add, hL0_eq] using h0
    · have hcR : c - htHalfL0 ly < htHalfL1 ly := by have := htL_eq_half_add ly; omega
      have hgetD : (uL ++ uR).getD c 0 = uR.getD (c - htHalfL0 ly) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [huL_spec.1]; omega), huL_spec.1]
      rw [hgetD]
      have h0 := hu8_digs (c - htHalfL0 ly) (by omega)
      simpa only [Nat.add_zero, show htHalfL0 ly + (c - htHalfL0 ly) = c by omega, hL1_eq] using h0
  -- Step 9: `[213..216]` + `CODE_VF_uwm_s1i_c2` -> returns to `[227]`
  obtain ⟨u9, stS1, hstS1_le, hstS1, hu9pc, hdigs_u9, hs1i_u9, hs1i2_u9, hregS1, hmemS1⟩ :=
    uwm_s1i_spec hcode hc2.hS1i ly hly digs
      (fun c _ => by unfold wotsNat; split_ifs with h; exact (digs ⟨c, h⟩).isLt; decide)
      u8 hdigs_u8 hu8pc
      (by rw [hregR .x8 (by decide), hregRI .x8 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x8 (by decide), hu6_8])
      (by rw [hregR .x22 (by decide), hregRI .x22 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x22 (by decide), hregL .x22 (by decide), hu5j, MachineState.getReg_setPC, hregML .x22 (by decide), hu4_22])
      (by rw [hregR .x27 (by decide), hregRI .x27 (by decide), hu7j, MachineState.getReg_setPC, hregMR .x27 (by decide), hregL .x27 (by decide), hu5j, MachineState.getReg_setPC]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Compose memory preservation from `u1` to `u9` (writes only `[(0x1260, 0x1320)]`)
  have hmem_u1u9 : MemEqOutside [(0x1260, 0x1320)] u1 u9 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    have hL22 := htL_le_22 ly; have hLadd := htL_eq_half_add ly
    rw [hmemS1 a (by intro r hr; simp at hr; subst hr; clear * - h0; omega),
      hmemR a (by intro r hr; simp at hr; subst hr; clear * - h0 hL22 hLadd hL1_pos; omega),
      hmem_u6u7,
      hmemL a (by intro r hr; simp at hr; subst hr; clear * - h0 hL22 hLadd hL0_pos; omega),
      hu5j, MachineState.getMem_setPC, hmemu5]
  have hmem_su9 : MemEqOutside [(0x1260, 0x1320), (sp.toNat - 112, sp.toNat)] s u9 := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmem_u1u9 a (by intro r hr; simp at hr; subst hr; exact h0),
      hmemSave a (by intro r hr; simp at hr; subst hr; exact h1)]
  have hu9_sp : u9.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [hregS1 .x2 (by decide), hregR .x2 (by decide), hregRI .x2 (by decide), hu7j, MachineState.getReg_setPC,
      hregMR .x2 (by decide), hregL .x2 (by decide), hu5j, MachineState.getReg_setPC, hregML .x2 (by decide), hu4_sp]
  have hsp_unchanged : ∀ k < 13, u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) =
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) := fun k hk =>
    hmem_u1u9 _ (by intro r hr; simp at hr; subst hr; rw [hsp_toNat k hk]; clear * - hk hspLo'; omega)
  -- Step 10: `[227..241]` `uwm_restore_spec`
  obtain ⟨t, hstRes, htpc, hreg_final, hmemRes⟩ :=
    uwm_restore_spec hcode hsp8' hspLo' hspHi' s u9 hu9pc hu9_sp
      (by rw [hregS1 .x3 (by decide), hregR .x3 (by decide), hregRI .x3 (by decide), hu7j, MachineState.getReg_setPC,
            hregMR .x3 (by decide), hregL .x3 (by decide), hu5j, MachineState.getReg_setPC, hregML .x3 (by decide),
            hreg_u2u4 .x3 (by decide), hregMeta .x3 (by decide), hregSave .x3 (by decide)])
      (by rw [hregS1 .x4 (by decide), hregR .x4 (by decide), hregRI .x4 (by decide), hu7j, MachineState.getReg_setPC,
            hregMR .x4 (by decide), hregL .x4 (by decide), hu5j, MachineState.getReg_setPC, hregML .x4 (by decide),
            hreg_u2u4 .x4 (by decide), hregMeta .x4 (by decide), hregSave .x4 (by decide)])
      ⟨(hsp_unchanged 0 (by decide)).trans hsaved.1,
       (hsp_unchanged 1 (by decide)).trans hsaved.2.1,
       (hsp_unchanged 2 (by decide)).trans hsaved.2.2.1,
       (hsp_unchanged 3 (by decide)).trans hsaved.2.2.2.1,
       (hsp_unchanged 4 (by decide)).trans hsaved.2.2.2.2.1,
       (hsp_unchanged 5 (by decide)).trans hsaved.2.2.2.2.2.1,
       (hsp_unchanged 6 (by decide)).trans hsaved.2.2.2.2.2.2.1,
       (hsp_unchanged 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
       (hsp_unchanged 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 9 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 10 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 11 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 12 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.2.2⟩ hsp_eq
  have hstTot := hstSave.trans (hstMeta.trans (hstS.trans (hjal.trans (hstDm.trans (hstML.trans (hstJmpL.trans
    (hstL.trans (hstMR.trans (hstJmpR.trans (hstRI.trans (hstR.trans (hstS1.trans hstRes))))))))))))
  have hst_bd : 14 + 13 + stS + 1 + stDm + 7 + 1 + stL + 1 + 1 + stRI + stR + stS1 + 15 ≤
      (if ly = 2 then 23600 else 8900) := by
    clear * - hstS_le hstDm_le hstL_le hstRI_le hstR_le hstS1_le hstep1_le hV_ly hL_eq hC_eq hL0_eq' hL1_eq' hs0_le hc0_leC hc0_le2
    dsimp only [s0, c0] at hs0_le hc0_leC hc0_le2 hstS_le hstL_le hstR_le
    rw [hV_ly] at hs0_le hstR_le; rw [hL_eq] at hstS1_le; rw [hC_eq] at hc0_leC hstR_le hstep1_le
    rw [hL0_eq'] at hstL_le; rw [hL1_eq'] at hstR_le
    split_ifs at hstS_le hs0_le hc0_leC hstL_le hstR_le hstS1_le hstep1_le ⊢ <;> omega
  have hcyc_bd : 14 + 13 + cycS + 1 + cycDm + 7 + 1 + cycL + 1 + 1 + stRI + cycR + stS1 + 15 ≤
      (if ly = 2 then 34500 else 11400) := by
    clear * - hcycS_le hcycDm_le hcycL_le hstRI_le hcycR_le hstS1_le hstep1_le hV_ly hL_eq hC_eq hL0_eq' hL1_eq' hs0_le hc0_leC hc0_le2
    dsimp only [s0, c0] at hs0_le hc0_leC hc0_le2 hcycS_le hcycL_le hcycR_le
    rw [hV_ly] at hs0_le hcycR_le; rw [hL_eq] at hstS1_le; rw [hC_eq] at hc0_leC hcycR_le hstep1_le
    rw [hL0_eq'] at hcycL_le; rw [hL1_eq'] at hcycR_le
    split_ifs at hcycS_le hs0_le hc0_leC hcycL_le hcycR_le hstS1_le hstep1_le ⊢ <;> omega
  exact ⟨t,
    14 + 13 + stS + 1 + stDm + 7 + 1 + stL + 1 + 1 + stRI + stR + stS1 + 15,
    14 + 13 + cycS + 1 + cycDm + 7 + 1 + cycL + 1 + 1 + stRI + cycR + stS1 + 15,
    hst_bd, hcyc_bd,
    Steps.of_eq hstTot
      (by rw [show uwmSymSave.res.steps = 14 from rfl, show uwmSymLoadMeta.res.steps = 13 from rfl,
              show uwmSymMidL.res.steps = 7 from rfl, show uwmSymMidR.res.steps = 1 from rfl]; clear * -; omega)
      (by rw [show uwmSymSave.res.cycles = 14 from rfl, show uwmSymLoadMeta.res.cycles = 13 from rfl,
              show uwmSymMidL.res.cycles = 7 from rfl, show uwmSymMidR.res.cycles = 1 from rfl]; clear * -; omega),
    htpc,
    fun c hc => by rw [hmemRes]; exact hdigs_u9 c hc,
    by rw [hmemRes]; exact hs1i_u9,
    by rw [hmemRes]; exact hs1i2_u9,
    hreg_final,
    fun a ha => by rw [hmemRes]; exact hmem_su9 a ha⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
