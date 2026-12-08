import ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash

/-!
# `M167_2832` Shared Routines `cp9` and `unr11` of the Sign Image (`SgShared2.lean`)

Both are entered with `jal t4, R` and left with `jalr x0, 0(t4)` (code lists and `CodeAt` facts in `MemPreds.lean`,
namespace `SgShared`).

* `cp9` (`sg_start`, twice): `[48],[56],[64],[72] -> 24..48(a0)` via `t1`, `sd zero, 56(a0)`.
  Spec `cp9_call` for `a0 = HBUF = 0x1000`: 11 steps / 11 cycles (jal + 9 + jalr); only `t1`, `t4` and
  `HBUF[24..64)` change.
* `unr11` (`unrank_wots_mitm_SG`, twice): the 11-instruction address block
  `addi a3,a3,-1 ; slli t0,a3,13 ; add t0,s3,t0 ; addi t0,t0,512 ; slli t1,a0,3 ; add t0,t0,t1 ;
   lui t2,2 ; sub t1,t0,t2 ; slli t2,s6,3 ; sub t1,t1,t2 ; li a4,0`.
  Spec `unr11_call`: 13 steps / 13 cycles; only `t0, t1, t2, a3, a4, t4` change, memory unchanged.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgShared2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli
open ShrincsGolfCandidate.M167_2832.Machine.SgShared

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem sh13 : ((13#64 : Word).toNat % 64) = 13 := rfl
private theorem sh3  : ((3#64 : Word).toNat % 64) = 3 := rfl

/-! ### `cp9` -/

private def cp9Body : List (BitVec 32) := CODE_cp9.take 9

shrincs_block cp9Sym := symRun { noAlias := true } cp9Body 0x1000#64 12

private theorem cp9Indep : allPcIndep cp9Body = true := rfl
private theorem cp9Pres : regFilePreserved [.x6] cp9Sym.res.st.regs = true := rfl

/-- `jal t4, cp9` with `a0 = 0x1000`, the routine and its `jalr x0, 0(t4)`. -/
theorem cp9_call {image : Image} {H : Word} (hh : CodeAt image H CODE_cp9)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x29 off))) (hto : s.pc + signExtend21 off = H)
    (ha0 : s.getReg .x10 = 0x1000#64) (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) :
    ∃ u, Steps image s 11 11 u ∧ u.pc = s.pc + 4#64 ∧
      u.getReg .x29 = s.pc + 4#64 ∧
      RegsPreserved [.x6, .x29] s u ∧
      MemEqOutside [(0x1018, 0x1040)] s u ∧
      u.getMem 0x1018#64 = s.getMem 0x30#64 ∧ u.getMem 0x1020#64 = s.getMem 0x38#64 ∧
      u.getMem 0x1028#64 = s.getMem 0x40#64 ∧ u.getMem 0x1030#64 = s.getMem 0x48#64 ∧
      u.getMem 0x1038#64 = 0#64 := by
  have hj := Steps.of_jal' hf
  set v := (s.setReg .x29 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hv
  have hvpc : v.pc = H := hto
  have hvr : ∀ r, Reg.x29 ≠ r → v.getReg r = s.getReg r := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hv29 : v.getReg .x29 = s.pc + 4#64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a => by
    rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hv10 : v.getReg .x10 = 0x1000#64 := (hvr _ (by decide)).trans ha0
  have hsub : CodeAt image H cp9Body := by
    simpa [cp9Body] using CodeAt.sub hh 0 9 (by decide)
  have hobl : cp9Sym.res.obligs v := by
    simp [Result.obligs, cp9Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv10, accessValid, rangeValid,
      MEMORY_BYTES]
  have hst := symRun_reloc cp9Sym cp9Indep hsub v hvpc hobl
  set w := cp9Sym.res.st.toState v (cp9Sym.res.pc.eval v + (H - 0x1000#64)) with hw
  have hwpc : w.pc = H + BitVec.ofNat 64 (4 * 9) := by
    simp only [hw, SymState.toState_pc, cp9Sym.res, E.eval]; exact bv_reloc_eq H _ _ rfl
  have hwr : RegsPreserved [.x6] v w := SymState.regsPreserved cp9Pres v _
  have hret := Steps.of_jr' (s := w) (rs := .x29) (by rw [CodeAt.fetch_at hh 9 0x000e8067#32 rfl w hwpc]; rfl)
  set u := w.setPC (w.getReg .x29 &&& ~~~1#64) with hu
  have hur : ∀ r, u.getReg r = w.getReg r := fun r => by rw [hu, MachineState.getReg_setPC]
  have hum : ∀ a, u.getMem a = w.getMem a := fun a => by rw [hu, MachineState.getMem_setPC]
  have hw29 : w.getReg .x29 = s.pc + 4#64 := (hwr .x29 (by decide)).trans hv29
  have hwmem : MemEqOutside [(0x1018, 0x1040)] v w := by
    apply SymState.memEqOutside v _
    intro kv hkv a ha
    simp only [cp9Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hv10]; intro heq; subst heq
       have h0 := ha (0x1018, 0x1040) (by simp); simp at h0)
  have hm : ∀ a, u.getMem a = memEval v cp9Sym.res.st.mem a := fun a => by
    rw [hum, hw, SymState.toState_getMem]
  refine ⟨u, Steps.of_eq ((hj.trans hst).trans hret) (by simp [cp9Sym.res]) (by simp [cp9Sym.res]), ?_,
    by rw [hur, hw29], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (w.getReg .x29 &&& ~~~1#64) = _; rw [hw29, hal]
  · have hsv : RegsPreserved [.x29] s v := fun r hr => hvr r (fun h => hr (by rw [← h]; simp))
    intro r hr; rw [hur]; exact (hsv.trans hwr (by decide) (by decide)) r hr
  · intro a ha; rw [hum, hwmem a ha, hvm]
  · rw [hm]; simp [cp9Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv10, hvm]
  · rw [hm]; simp [cp9Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv10, hvm]
  · rw [hm]; simp [cp9Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv10, hvm]
  · rw [hm]; simp [cp9Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv10, hvm]
  · rw [hm]; simp [cp9Sym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv10, hvm]

/-! ### `unr11` -/

private def unr11Body : List (BitVec 32) := CODE_unr11.take 11

shrincs_block unr11Sym := symRun {} unr11Body 0x1000#64 14

private theorem unr11Indep : allPcIndep unr11Body = true := rfl
private theorem unr11Pres : regFilePreserved [.x5, .x6, .x7, .x13, .x14] unr11Sym.res.st.regs = true := rfl
private theorem unr11Mem : unr11Sym.res.st.mem = [] := rfl

/-- `jal t4, unr11`, the 11-instruction address block and `jalr x0, 0(t4)`. -/
theorem unr11_call {image : Image} {H : Word} (hh : CodeAt image H CODE_unr11)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x29 off))) (hto : s.pc + signExtend21 off = H)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) :
    ∃ u, Steps image s 13 13 u ∧ u.pc = s.pc + 4#64 ∧
      u.getReg .x29 = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x29] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x13 = s.getReg .x13 + 0xffffffffffffffff#64 ∧
      u.getReg .x5 = s.getReg .x19 + (s.getReg .x13 + 0xffffffffffffffff#64) <<< 13 + 512#64 + s.getReg .x10 <<< 3 ∧
      u.getReg .x6 = s.getReg .x19 + (s.getReg .x13 + 0xffffffffffffffff#64) <<< 13 + 512#64 + s.getReg .x10 <<< 3
        + 18446744073709543424#64 - s.getReg .x22 <<< 3 ∧
      u.getReg .x7 = s.getReg .x22 <<< 3 ∧
      u.getReg .x14 = 0#64 := by
  have hj := Steps.of_jal' hf
  set v := (s.setReg .x29 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hv
  have hvpc : v.pc = H := hto
  have hvr : ∀ r, Reg.x29 ≠ r → v.getReg r = s.getReg r := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hv29 : v.getReg .x29 = s.pc + 4#64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a => by
    rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsub : CodeAt image H unr11Body := by
    simpa [unr11Body] using CodeAt.sub hh 0 11 (by decide)
  have hst := symRun_reloc unr11Sym unr11Indep hsub v hvpc (by trivial)
  set w := unr11Sym.res.st.toState v (unr11Sym.res.pc.eval v + (H - 0x1000#64)) with hw
  have hwpc : w.pc = H + BitVec.ofNat 64 (4 * 11) := by
    simp only [hw, SymState.toState_pc, unr11Sym.res, E.eval]; exact bv_reloc_eq H _ _ rfl
  have hwr : RegsPreserved [.x5, .x6, .x7, .x13, .x14] v w := SymState.regsPreserved unr11Pres v _
  have hret := Steps.of_jr' (s := w) (rs := .x29) (by rw [CodeAt.fetch_at hh 11 0x000e8067#32 rfl w hwpc]; rfl)
  set u := w.setPC (w.getReg .x29 &&& ~~~1#64) with hu
  have hur : ∀ r, u.getReg r = w.getReg r := fun r => by rw [hu, MachineState.getReg_setPC]
  have hum : ∀ a, u.getMem a = w.getMem a := fun a => by rw [hu, MachineState.getMem_setPC]
  have hw29 : w.getReg .x29 = s.pc + 4#64 := (hwr .x29 (by decide)).trans hv29
  have h13 := hvr .x13 (by decide)
  have h19 := hvr .x19 (by decide)
  have h10 := hvr .x10 (by decide)
  have h22 := hvr .x22 (by decide)
  refine ⟨u, Steps.of_eq ((hj.trans hst).trans hret) (by simp [unr11Sym.res]) (by simp [unr11Sym.res]), ?_,
    by rw [hur, hw29], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (w.getReg .x29 &&& ~~~1#64) = _; rw [hw29, hal]
  · have hsv : RegsPreserved [.x29] s v := fun r hr => hvr r (fun h => hr (by rw [← h]; simp))
    intro r hr; rw [hur]; exact (hsv.trans hwr (by decide) (by decide)) r hr
  · intro a; rw [hum, SymState.memEq_of_nil unr11Mem v _ a, hvm]
  · rw [hur, hw, SymState.toState_getReg]; dsimp only [unr11Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h13]
  · rw [hur, hw, SymState.toState_getReg]; dsimp only [unr11Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh13, sh3, h13, h19, h10]
  · rw [hur, hw, SymState.toState_getReg]; dsimp only [unr11Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh13, sh3, h13, h19, h10, h22]
  · rw [hur, hw, SymState.toState_getReg]; dsimp only [unr11Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh3, h22]
  · rw [hur, hw, SymState.toState_getReg]; rfl

end ShrincsGolfCandidate.M167_2832.Machine.SgShared2
