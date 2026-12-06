import ShrincsGolfCandidate.F139_2846.Machine.SignDivide

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDivideRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignDivide

set_option maxRecDepth 8000

private def remCode := sign_block_1748.take 2
private def quotientCode := sign_block_1754.take 6

shrincs_block branch := symRun {} sign_block_16ec sign_pc_divide_node 24
shrincs_block remBlock := symRun {} remCode 0x1748#64 3
shrincs_block quotient := symRun {} quotientCode 0x1754#64 7

private theorem branchPc (s : MachineState) :
    (branch.res.toState s).pc = (if s.getReg .x13 = 0#64 then 0x1754#64 else 0x1748#64) := by
  simp [Result.toState, SymState.toState, branch.res, E.eval, CmpOp.eval]

private theorem wide₁_eq (lo hi d : Word) :
    appendLimb (hi - rv64_divu (wide₂ hi d) d * d) (high lo) = wide₁ lo hi d := by
  change (hi - rv64_divu (wide₂ hi d) d * d) <<< 32 ||| high lo =
    (wide₂ hi d - rv64_divu (wide₂ hi d) d * d) <<< 32 ||| high lo
  rw [sub_shift_congr hi (wide₂ hi d) _
    ((appendLimb_shift _ _).trans (low_shift hi)).symm]

private theorem wide₀_eq (lo hi d : Word) :
    appendLimb (high lo - rv64_divu (wide₁ lo hi d) d * d) (low lo) = wide₀ lo hi d := by
  change (high lo - rv64_divu (wide₁ lo hi d) d * d) <<< 32 ||| low lo =
    (wide₁ lo hi d - rv64_divu (wide₁ lo hi d) d * d) <<< 32 ||| low lo
  rw [sub_shift_congr (high lo) (wide₁ lo hi d) _ (appendLimb_shift _ _).symm]

private theorem branchQuotients (s : MachineState) (lo hi d : Word)
    (hlo : s.getReg .x10 = lo) (hhi : s.getReg .x11 = hi) (hd : s.getReg .x12 = d) :
    let t := branch.res.toState s
    t.getReg .x11 = rv64_divu (wide₁ lo hi d) d ∧
    t.getReg .x14 = rv64_divu (high hi) d ∧
    t.getReg .x15 = rv64_divu (wide₂ hi d) d ∧
    t.getReg .x16 = rv64_divu (wide₀ lo hi d) d := by
  dsimp only
  constructor
  · rw [← wide₁_eq]
    change rv64_divu (appendLimb (s.getReg .x11 -
      rv64_divu (appendLimb (remainder (high (s.getReg .x11)) (s.getReg .x12))
        ((s.getReg .x11 <<< 32) >>> 32)) (s.getReg .x12) * s.getReg .x12)
      (high (s.getReg .x10))) (s.getReg .x12) = _
    rw [hlo, hhi, hd, low_shifts]
  refine ⟨?_, ?_, ?_⟩
  · change rv64_divu (high (s.getReg .x11)) (s.getReg .x12) = _
    rw [hhi, hd]
  · change rv64_divu (appendLimb (remainder (high (s.getReg .x11)) (s.getReg .x12))
        ((s.getReg .x11 <<< 32) >>> 32)) (s.getReg .x12) = _
    rw [hhi, hd, low_shifts]
  · change rv64_divu
      (appendLimb (high (s.getReg .x10) -
        rv64_divu (appendLimb (s.getReg .x11 -
          rv64_divu (appendLimb (remainder (high (s.getReg .x11)) (s.getReg .x12))
            ((s.getReg .x11 <<< 32) >>> 32)) (s.getReg .x12) * s.getReg .x12)
          (high (s.getReg .x10))) (s.getReg .x12) * s.getReg .x12)
        ((s.getReg .x10 <<< 32) >>> 32)) (s.getReg .x12) = _
    rw [hlo, hhi, hd, low_shifts, low_shifts, wide₁_eq, wide₀_eq]

private theorem writeStep (s : MachineState) (hp : s.pc = 0x1750#64)
    (hv : accessValid (s.getReg .x13) 4 = true) :
    Steps signImage s 1 1
      ((s.setWord32 (s.getReg .x13) ((s.getReg .x10).truncate 32)).setPC 0x1754#64) := by
  have hf : fetch signImage s = some (.base (.SW .x13 .x10 0#12)) :=
    (CodeAt.fetch_at codeAt_sign_block_1748 2 _ rfl s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.SW .x13 .x10 0#12)) =
    some (.store .w .x13 .x10 0#64) from rfl)]
  simp [Micro.exec, StoreKind.write, StoreKind.width, hv, hp]

abbrev clobbers : List Reg := [.x10, .x11, .x12, .x14, .x15, .x16, .x17]

private theorem optionalStore (s : MachineState) (lo hi d p : Word)
    (hpc : s.pc = (if p = 0#64 then 0x1754#64 else 0x1748#64))
    (hlo : s.getReg .x10 = lo) (hd : s.getReg .x12 = d)
    (hp : s.getReg .x13 = p) (hq : s.getReg .x16 = rv64_divu (wide₀ lo hi d) d)
    (hv : p ≠ 0#64 → accessValid p 4 = true) :
    ∃ t, Steps signImage s (if p = 0#64 then 0 else 3) (if p = 0#64 then 0 else 6) t ∧
      t.pc = 0x1754#64 ∧ RegsPreserved [.x10, .x12] s t ∧
      t.mem = (if p = 0#64 then s else
        s.setWord32 p ((divideWords lo hi d).2.2.truncate 32)).mem := by
  by_cases hn : p = 0#64
  · simp only [hn, if_true] at hpc ⊢
    exact ⟨s, Steps.refl s, hpc, fun _ _ => rfl, rfl⟩
  · simp only [hn, if_false] at hpc ⊢
    have hc : CodeAt signImage 0x1748#64 remCode :=
      sign_codeAt_slice 466 2 (by rw [signCode_length]; decide)
    have ho : remBlock.res.obligs s := by simp [Result.obligs, remBlock.res, Oblig.all]
    let u := remBlock.res.toState s
    have hs := symRun_sound remBlock hc s hpc ho
    have hr : RegsPreserved [.x10, .x12] s u :=
      SymState.regsPreserved (st := remBlock.res.st) rfl s _
    have huPtr := (hr .x13 (by decide)).trans hp
    have hh := writeStep u rfl (by rw [huPtr]; exact hv hn)
    refine ⟨_, hs.trans hh, rfl, ?_, ?_⟩
    · intro r hr'
      exact hr r hr'
    · have h10 : u.getReg .x10 = lo - rv64_divu (wide₀ lo hi d) d * d := by
        change s.getReg .x10 - s.getReg .x16 * s.getReg .x12 = _
        rw [hlo, hq, hd]
      have hvalue : (u.getReg .x10).truncate 32 = (divideWords lo hi d).2.2.truncate 32 := by
        rw [h10]
        exact sub_truncate_congr _ _ _
          ((appendLimb_shift _ _).trans (low_shift lo)).symm
      change (u.setWord32 (u.getReg .x13) ((u.getReg .x10).truncate 32)).mem = _
      rw [huPtr, hvalue]
      rfl

/-- Run division with either a null remainder pointer or an aligned
    four-byte target slot. The result registers hold the full quotient. -/
theorem divide (s : MachineState) (lo hi p : Word) (d : Nat)
    (hd : 0 < d) (hb : d ≤ SignDivideMath.limbBase) (hpc : s.pc = sign_pc_divide_node)
    (hlo : s.getReg .x10 = lo) (hhi : s.getReg .x11 = hi) (hptr : s.getReg .x13 = p)
    (hdiv : s.getReg .x12 = BitVec.ofNat 64 d) (hv : p ≠ 0#64 → accessValid p 4 = true) :
    let dividend := hi.toNat * 2 ^ 64 + lo.toNat
    ∃ t, Steps signImage s (30 + if p = 0#64 then 0 else 3) (51 + if p = 0#64 then 0 else 6) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (t.getReg .x11).toNat * 2 ^ 64 + (t.getReg .x10).toNat = dividend / d ∧
      t.mem = (if p = 0#64 then s else s.setWord32 p (BitVec.ofNat 32 (dividend % d))).mem ∧
      RegsPreserved clobbers s t := by
  let dw := BitVec.ofNat 64 d
  let out := divideWords lo hi dw
  let u := branch.res.toState s
  have ho : branch.res.obligs s := by simp [Result.obligs, branch.res, Oblig.all]
  have hsu := symRun_sound branch codeAt_sign_block_16ec s hpc ho
  have huPc := branchPc s
  rw [hptr] at huPc
  obtain ⟨hu₁, hu₃, hu₂, hu₀⟩ := branchQuotients s lo hi dw hlo hhi hdiv
  obtain ⟨v, huv, hvPc, hvReg, hvMem⟩ :=
    optionalStore u lo hi dw p huPc hlo hdiv hptr hu₀ hv
  have hc : CodeAt signImage 0x1754#64 quotientCode :=
    sign_codeAt_slice 469 6 (by rw [signCode_length]; decide)
  have ho' : quotient.res.obligs v := by simp [Result.obligs, quotient.res, Oblig.all]
  let w := quotient.res.toState v
  have hvw := symRun_sound quotient hc v hvPc ho'
  have hwret := Steps.of_ret codeAt_sign_block_1754 6 rfl w rfl
  have hw₀ : w.getReg .x10 = out.1 := by
    change appendLimb (v.getReg .x11) (v.getReg .x16) = _
    rw [hvReg .x11 (by decide), hvReg .x16 (by decide), hu₁, hu₀]
    rfl
  have hw₁ : w.getReg .x11 = out.2.1 := by
    change (v.getReg .x15 ||| (v.getReg .x14 <<< 32)) ||| (v.getReg .x11 >>> 32) = _
    rw [hvReg .x15 (by decide), hvReg .x14 (by decide), hvReg .x11 (by decide), hu₂, hu₃, hu₁]
    unfold out divideWords appendLimb
    rw [BitVec.or_comm (rv64_divu (wide₂ hi dw) dw)]
  have hun : RegsPreserved clobbers s u :=
    SymState.regsPreserved (st := branch.res.st) rfl s _
  have hwn : RegsPreserved clobbers v w :=
    SymState.regsPreserved (st := quotient.res.st) rfl v _
  have hrw : RegsPreserved clobbers s w :=
    fun r hr => (hwn r hr).trans ((hvReg r (by
      intro hm; exact hr (reg_mem_of_subset (by decide) hm))).trans (hun r hr))
  obtain ⟨hr, hq⟩ := divideWords_correct lo hi d hd hb
  have hr' : out.2.2.truncate 32 = BitVec.ofNat 32 ((hi.toNat * 2 ^ 64 + lo.toNat) % d) := by
    change out.2.2.toNat = _ at hr
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr]
  refine ⟨_, (hsu.trans (huv.trans (hvw.trans hwret))).of_eq ?_ ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hp : p = 0#64 <;> simp [hp, branch.res, quotient.res]
  · by_cases hp : p = 0#64 <;> simp [hp, branch.res, quotient.res]
  · change w.getReg .x1 &&& ~~~1#64 = _
    rw [hrw .x1 (by decide)]
  · change out.2.1.toNat * 2 ^ 64 + out.1.toNat = _ at hq
    simpa only [MachineState.getReg_setPC, hw₁, hw₀] using hq
  · change v.mem = _
    rw [hvMem, hr']
    split <;> rfl
  · intro r hr
    exact hrw r hr

end ShrincsGolfCandidate.F139_2846.Machine.SignDivideRun
