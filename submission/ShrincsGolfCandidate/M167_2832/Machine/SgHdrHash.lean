import ShrincsGolfCandidate.M167_2832.Machine.SgMilli

/-!
# `M167_2832` Shared "Header + Hash" Helper of the Sign Image (`SgHdrHash.lean`)

`CODE_hdr_hash` (16 words, after the millicode at the end of the sign image), entered with `jal t6, hdr_hash`:

```
lui a0, 1 ; sd t1, 0(a0) ; sd a1, 8(a0) ; ld t2, 16(zero) ; sd t2, 16(a0) ; ld t2, 24(zero) ; sd t2, 24(a0)
sd zero, 32(a0) .. sd zero, 56(a0) ; li t0, 0 ; li a1, 64 ; addi a2, a0, 64 ; ecall ; jalr x0, 0(t6)
```

`hdrHash_call` gives the effect of the `jal` and the 14 words before the `ecall` (one-block query at `HBUF`);
`hdrHash_ret` gives the final `jalr x0, 0(t6)`. Only `t0, t2, a0, a1, a2, t6` and `HBUF[0..64)` change.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hhBody : List (BitVec 32) := CODE_hdr_hash.take 14

shrincs_block hhSym := symRun {} hhBody 0x1000#64 16

private theorem hhIndep : allPcIndep hhBody = true := rfl
private theorem hhPres : regFilePreserved [.x5, .x7, .x10, .x11, .x12] hhSym.res.st.regs = true := rfl

/-- One `jal x0, off` step. -/
theorem Steps.of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-- `jal t6, hdr_hash` and the helper up to its `ecall`: `HBUF = [t1, a1, sk0, sk1, 0, 0, 0, 0]`, hash arguments set. -/
theorem hdrHash_call {image : Image} {H : Word} (hh : CodeAt image H CODE_hdr_hash)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x31 off))) (hto : s.pc + signExtend21 off = H) :
    ∃ u, Steps image s 15 15 u ∧ u.pc = H + BitVec.ofNat 64 (4 * 14) ∧
      u.getReg .x31 = s.pc + 4#64 ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x31] s u ∧
      MemEqOutside [(0x1000, 0x1040)] s u ∧
      u.getReg .x5 = 0#64 ∧ u.getReg .x10 = ADDR_HBUF ∧ u.getReg .x11 = 64#64 ∧ u.getReg .x12 = ADDR_HOUT ∧
      u.getMem 0x1000#64 = s.getReg .x6 ∧ u.getMem 0x1008#64 = s.getReg .x11 ∧
      u.getMem 0x1010#64 = s.getMem 0x10#64 ∧ u.getMem 0x1018#64 = s.getMem 0x18#64 ∧
      u.getMem 0x1020#64 = 0#64 ∧ u.getMem 0x1028#64 = 0#64 ∧
      u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64 ∧
      fetch image u = some (.base .ECALL) ∧ hashArgumentsValid u = true := by
  have hj := Steps.of_jal' hf
  set v := (s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hv
  have hvpc : v.pc = H := hto
  have hvr : ∀ r, Reg.x31 ≠ r → v.getReg r = s.getReg r := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hv31 : v.getReg .x31 = s.pc + 4#64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a => by
    rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsub : CodeAt image H hhBody := by
    simpa [hhBody] using CodeAt.sub hh 0 14 (by decide)
  have hobl : hhSym.res.obligs v := by
    dsimp only [Result.obligs, hhSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst := symRun_reloc hhSym hhIndep hsub v hvpc hobl
  set u := hhSym.res.st.toState v (hhSym.res.pc.eval v + (H - 0x1000#64)) with hu
  have hupc : u.pc = H + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hhSym.res, E.eval]; exact bv_reloc_eq H _ _ rfl
  have hreg : RegsPreserved [.x5, .x7, .x10, .x11, .x12] v u := SymState.regsPreserved hhPres v _
  have hmem : MemEqOutside [(0x1000, 0x1040)] v u := by
    apply SymState.memEqOutside v _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1040) (by simp)
    simp only [hhSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hu5  : u.getReg .x5  = 0#64      := by rw [hu, SymState.toState_getReg]; rfl
  have hu10 : u.getReg .x10 = ADDR_HBUF := by rw [hu, SymState.toState_getReg]; rfl
  have hu11 : u.getReg .x11 = 64#64     := by rw [hu, SymState.toState_getReg]; rfl
  have hu12 : u.getReg .x12 = ADDR_HOUT := by rw [hu, SymState.toState_getReg]; rfl
  have hm0 : u.getMem 0x1000#64 = s.getReg .x6 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    exact hvr _ (by decide)
  have hm1 : u.getMem 0x1008#64 = s.getReg .x11 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    exact hvr _ (by decide)
  have hm2 : u.getMem 0x1010#64 = s.getMem 0x10#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    exact hvm _
  have hm3 : u.getMem 0x1018#64 = s.getMem 0x18#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    exact hvm _
  have hm4 : u.getMem 0x1020#64 = 0#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    rfl
  have hm5 : u.getMem 0x1028#64 = 0#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    rfl
  have hm6 : u.getMem 0x1030#64 = 0#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    rfl
  have hm7 : u.getMem 0x1038#64 = 0#64 := by
    rw [hu, SymState.toState_getMem]
    dsimp only [hhSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte]
    rfl
  have hfe : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hh 14 0x00000073#32 rfl u hupc, decode_ecall]
  have hva : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hregv : RegsPreserved [.x31] s v := fun r hr => hvr r (fun h => hr (by rw [← h]; simp))
  refine ⟨u, Steps.of_eq (hj.trans hst) (by simp [hhSym.res]) (by simp [hhSym.res]), hupc, ?_,
    hregv.trans hreg (by decide) (by decide), fun a ha => (hmem a ha).trans (hvm a),
    hu5, hu10, hu11, hu12, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hfe, hva⟩
  rw [hreg .x31 (by decide), hv31]

/-- The helper's last word `jalr x0, 0(t6)` (after the `ecall`). -/
theorem hdrHash_ret {image : Image} {H : Word} (hh : CodeAt image H CODE_hdr_hash)
    (w : MachineState) (hpc : w.pc = H + BitVec.ofNat 64 (4 * 15)) :
    Steps image w 1 1 (w.setPC (w.getReg .x31 &&& ~~~1#64)) :=
  Steps.of_jr' (by rw [CodeAt.fetch_at hh 15 0x000f8067#32 rfl w hpc]; rfl)

/-- `writeHash` after moving the program counter. -/
theorem writeHash_setPC (s : MachineState) (p : Word) (a : BitVec 256) :
    writeHash (s.setPC p) a = (writeHash s a).setPC (p + 4#64) := rfl

/-- PRF header word built as `((layer << 12) | (lf << 16)) | 1`. -/
theorem hdr_prf_or (layer lf : Nat) (hly : layer < 16) (hlf : lf < 4096) :
    ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 1#64 =
      packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
  rw [← packHdr0_prfHt layer lf 0 hly hlf (by decide),
    show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 from rfl, BitVec.or_zero,
    BitVec.or_comm _ 1#64, ← BitVec.or_assoc]

/-- The WOTS leaf header is the PRF header plus 255. -/
theorem hdr_leaf_of_prf (layer lf : Nat) (hly : layer < 16) (hlf : lf < 4096) :
    packHdr0 TAG_PRF 0 layer lf 0 0 0 + 255#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 0 := by
  unfold packHdr0
  rw [show (255#64 : Word) = BitVec.ofNat 64 255 from rfl, bv_ofNat_add]
  congr 1
  simp only [TAG_PRF, KIND_WOTS_LEAF, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.reducePow, Nat.reduceMod]
  omega

end ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash
