import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotient
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables (capAddr cap_get)

set_option maxRecDepth 8000

private abbrev dest := WireSlots.quotientAddr

shrincs_block store := symRun { noAlias := true } verify_block_1648 0x1648#64 8
shrincs_block lower := symRun { noAlias := true } verify_block_166c 0x166c#64 3
shrincs_block upper := symRun {} verify_block_1664 0x1664#64 3
shrincs_block advance := symRun {} verify_block_1674 0x1674#64 7
shrincs_block reject := symRun {} verify_block_168c 0x168c#64 2

private theorem cmpWords (lo hi clo chi : Word) :
    (if hi = chi then lo.ult clo else hi.ult chi) = true ↔
      lo.toNat + 2 ^ 64 * hi.toNat < clo.toNat + 2 ^ 64 * chi.toNat := by
  by_cases he : hi = chi
  · rw [if_pos he, he, BitVec.ult_iff_toNat_lt]
    omega
  · rw [if_neg he, BitVec.ult_iff_toNat_lt]
    have hn : hi.toNat ≠ chi.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    have hl := lo.isLt
    have hc := clo.isLt
    omega

/-- Write a carried quotient and test it against the two words of the cap. -/
theorem run (s : MachineState) (i : Fin 5) (lo high32 upper32 : Word)
    (hpc : s.pc = 0x1648#64) (h12 : s.getReg .x12 = lo)
    (h11 : s.getReg .x11 = high32) (h10 : s.getReg .x10 = upper32)
    (h20 : s.getReg .x20 = 0xffffffff#64)
    (h22 : s.getReg .x22 = capAddr i) (h26 : s.getReg .x26 = dest i)
    (hro : RodataAt verifyImage s) :
    let hi := (high32 &&& 0xffffffff#64) ||| (upper32 <<< 32)
    let accepted := lo.toNat + 2 ^ 64 * hi.toNat < VerifyDecodeCodec.cap i
    ∃ k t, k ≤ 16 ∧ Steps verifyImage s k k t ∧
      t.pc = (if accepted then 0x15dc#64 else 0x1a24#64) ∧
      t.getReg .x10 = (if accepted then 1#64 else 0#64) ∧
      t.getMem (dest i) = lo ∧ t.getMem (dest i + 8#64) = hi ∧
      MemEqOutside [((dest i).toNat, (dest i).toNat + 16)] s t ∧
      RegsPreserved [.x10, .x11, .x21, .x22, .x24, .x25, .x26] s t ∧
      t.getReg .x21 = s.getReg .x21 + 8#64 ∧ t.getReg .x22 = capAddr i + 16#64 ∧
      t.getReg .x24 = s.getReg .x24 + 96#64 ∧ t.getReg .x25 = s.getReg .x25 + 12#64 ∧
      t.getReg .x26 = dest i + 16#64 := by
  let hi := (high32 &&& 0xffffffff#64) ||| (upper32 <<< 32)
  let clo := (BitVec.ofNat 128 (VerifyDecodeCodec.cap i)).extractLsb' 0 64
  let chi := (BitVec.ofNat 128 (VerifyDecodeCodec.cap i)).extractLsb' 64 64
  let u := store.res.toState s
  have ho : store.res.obligs s := by
    simp only [store.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h22, h26, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    fin_cases i <;> decide
  have hsu : Steps verifyImage s 7 7 u :=
    symRun_sound store codeAt_verify_block_1648 s hpc ho
  have hu10 : u.getReg .x10 = hi := by
    change (s.getReg .x11 &&& s.getReg .x20) ||| (s.getReg .x10 <<< 32) = _
    rw [h11, h20, h10]
  have hc := cap_get s hro i
  have hu11 : u.getReg .x11 = chi := by
    change s.getMem (s.getReg .x22 + 8#64) = _
    rw [h22]
    exact hc.2
  have huPc : u.pc = if hi = chi then 0x166c#64 else 0x1664#64 := by
    change (if u.getReg .x10 == u.getReg .x11 then 0x166c#64 else 0x1664#64) = _
    simp only [hu10, hu11, beq_iff_eq]
  have hf : MemEqOutside [((dest i).toNat, (dest i).toNat + 16)] s u := by
    apply SymState.memEqOutside
    intro kv hk a ha
    have hh := ha _ (List.mem_singleton_self _)
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;>
      simp only [Addr.eval, E.eval, h26] <;> intro he
    · have haddr : (dest i + 8#64).toNat = (dest i).toNat + 8 := by fin_cases i <;> decide
      rw [he, haddr] at hh
      omega
    · rw [he, BitVec.add_zero] at hh
      omega
  have huLo : u.getMem (dest i) = lo := by
    simp only [u, Result.toState_getMem, store.res, memEval, Addr.eval, E.eval, h26]
    have hne : dest i ≠ dest i + 8#64 := by fin_cases i <;> decide
    simp [hne, h12]
  have huHi : u.getMem (dest i + 8#64) = hi := by
    simp only [u, Result.toState_getMem, store.res, memEval, Addr.eval, E.eval, h26,
      if_pos rfl]
    exact hu10
  have hur : RegsPreserved [.x10, .x11] s u :=
    SymState.regsPreserved (st := store.res.st) rfl s _
  have huCap : u.getMem (capAddr i) = clo := (hf _ (by fin_cases i <;> decide)).trans hc.1
  obtain ⟨v, huv, hvPc, hv10, hvMem, hvr⟩ :
      ∃ v, Steps verifyImage u 2 2 v ∧ v.pc = 0x1674#64 ∧
        v.getReg .x10 = (if (if hi = chi then lo.ult clo else hi.ult chi) then 1#64 else 0#64) ∧
        v.mem = u.mem ∧ RegsPreserved [.x10] u v := by
    by_cases he : hi = chi
    · let v := lower.res.toState u
      rw [if_pos he] at huPc
      have hu22 := (hur .x22 (by decide)).trans h22
      have ho : lower.res.obligs u := by
        simp only [lower.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hu22, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
        fin_cases i <;> decide
      refine ⟨v, symRun_sound lower codeAt_verify_block_166c u huPc ho, rfl, ?_, rfl,
        SymState.regsPreserved (st := lower.res.st) rfl u _⟩
      change BinOp.eval .sltu (u.getReg .x12) (u.getMem (u.getReg .x22)) = _
      rw [if_pos he, (hur .x12 (by decide)).trans h12, hu22, huCap]
      rfl
    · let v := upper.res.toState u
      rw [if_neg he] at huPc
      refine ⟨v, symRun_sound upper codeAt_verify_block_1664 u huPc (by simp [upper.res, Result.obligs, Oblig.all]),
        rfl, ?_, rfl, SymState.regsPreserved (st := upper.res.st) rfl u _⟩
      change BinOp.eval .sltu (u.getReg .x10) (u.getReg .x11) = _
      rw [if_neg he, hu10, hu11]
      rfl
  have hcap : clo.toNat + 2 ^ 64 * chi.toNat = VerifyDecodeCodec.cap i := by
    fin_cases i <;> decide
  have hvCode : v.getReg .x10 = if lo.toNat + 2 ^ 64 * hi.toNat < VerifyDecodeCodec.cap i then 1#64 else 0#64 := by
    have hc := cmpWords lo hi clo chi
    rw [hcap] at hc
    rw [hv10]
    by_cases h : lo.toNat + 2 ^ 64 * hi.toNat < VerifyDecodeCodec.cap i
    · rw [if_pos h, if_pos (hc.mpr h)]
    · rw [if_neg h, if_neg (mt hc.mp h)]
  let w := advance.res.toState v
  have hvw := symRun_sound advance codeAt_verify_block_1674 v hvPc
    (by simp [advance.res, Result.obligs, Oblig.all])
  have hwPc : w.pc = if v.getReg .x10 != 0#64 then 0x15dc#64 else 0x168c#64 := rfl
  have hwReg : RegsPreserved [.x21, .x22, .x24, .x25, .x26] v w :=
    SymState.regsPreserved (st := advance.res.st) rfl v _
  have hvFrom (r : Reg) (hr : r ≠ .x10 ∧ r ≠ .x11) : v.getReg r = s.getReg r :=
    (hvr r (by simpa using hr.1)).trans (hur r (by simpa using hr))
  obtain ⟨k, t, hk, hwt, htPc, htMem, htReg⟩ :
      ∃ k t, k ≤ 1 ∧ Steps verifyImage w k k t ∧
        t.pc = (if lo.toNat + 2 ^ 64 * hi.toNat < VerifyDecodeCodec.cap i then 0x15dc#64 else 0x1a24#64) ∧
        t.mem = w.mem ∧ RegsPreserved [] w t := by
    by_cases h : lo.toNat + 2 ^ 64 * hi.toNat < VerifyDecodeCodec.cap i
    · rw [if_pos h] at hvCode ⊢
      exact ⟨0, w, by decide, Steps.refl _, by simpa [hvCode] using hwPc, rfl, RegsPreserved.refl _ _⟩
    · rw [if_neg h] at hvCode ⊢
      have hwPc' : w.pc = 0x168c#64 := by simpa [hvCode] using hwPc
      exact ⟨1, reject.res.toState w, le_rfl,
        symRun_sound reject codeAt_verify_block_168c w hwPc' (by simp [reject.res, Result.obligs, Oblig.all]),
        rfl, rfl, SymState.regsPreserved (st := reject.res.st) rfl w _⟩
  have hm : t.mem = u.mem := htMem.trans hvMem
  have hreg (r : Reg) : t.getReg r = w.getReg r := htReg r (by simp)
  refine ⟨7 + 2 + 6 + k, t, by omega, ((hsu.trans huv).trans hvw).trans hwt, htPc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg, hwReg .x10 (by decide), hvCode]
  · simpa only [MachineState.getMem, hm] using huLo
  · simpa only [MachineState.getMem, hm] using huHi
  · intro a ha
    exact (show t.getMem a = u.getMem a from congrFun hm a).trans (hf a ha)
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, not_or] at hr
    rw [hreg, hwReg r (by simpa only [List.mem_cons, List.mem_singleton, not_or] using hr.2.2)]
    exact hvFrom r ⟨hr.1, hr.2.1⟩
  · rw [hreg]
    change v.getReg .x21 + 8#64 = _
    rw [hvFrom .x21 (by decide)]
  · rw [hreg]
    change v.getReg .x22 + 16#64 = _
    rw [hvFrom .x22 (by decide), h22]
  · rw [hreg]
    change v.getReg .x24 + 96#64 = _
    rw [hvFrom .x24 (by decide)]
  · rw [hreg]
    change v.getReg .x25 + 12#64 = _
    rw [hvFrom .x25 (by decide)]
  · rw [hreg]
    change v.getReg .x26 + 16#64 = _
    rw [hvFrom .x26 (by decide), h26]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientGate
