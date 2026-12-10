import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.Match.Machine.TreeFrameOld
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Frames of `ht_leaf` in the keygen image: the save and restore blocks around the `ms_search` body

`ht_leaf`: `addi sp, sp, -128 ; jal t4, KG_save + 4` (the slots of `leafSave`) at the entry, `addi t0, sp, 128 ; j KG_restore`
at the exit. The body base of the proofs (`TreeEnt.ht_leaf`) is 9 words before the entry, so the body words keep their
offsets. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def kgEL : List (BitVec 32) := (CODE_ht_leaf.drop 88).take 2
def kgRA : List (BitVec 32) := (CODE_KG_restore.drop 0).take 11
/-- The ten stores of `leafSave` in `KG_save` (words 1 to 10). -/
def kgSV : List (BitVec 32) := (CODE_KG_save.drop 1).take 10
shrincs_block kgELSym := symRun {} kgEL 0x1000#64 2
shrincs_block kgRASym := symRun {} kgRA 0x1000#64 30
shrincs_block kgSVSym := symRun {} kgSV 0x1000#64 30

theorem kgL_w0 : CODE_ht_leaf[0]? = some 0xf8010113#32 := by decide +kernel
theorem kgL_w1 : CODE_ht_leaf[1]? = some 0xa60ffeef#32 := by decide +kernel
theorem kgS_w11 : CODE_KG_save[11]? = some 0x000e8067#32 := by decide +kernel
theorem kgL_d0 : decodeInstruction 0xf8010113#32 = some (.base (.ADDI .x2 .x2 0xf80#12)) := rfl
theorem kgL_d1 : decodeInstruction 0xa60ffeef#32 = some (.base (.JAL .x29 2093664#21)) := rfl
theorem kgS_d11 : decodeInstruction 0x000e8067#32 = some (.base (.JALR .x0 .x29 0#12)) := rfl
theorem kgL_pc1 : KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 1) + signExtend21 2093664#21 = KG_PC_save + BitVec.ofNat 64 (4 * 1) := by
  decide +kernel
theorem kgL_pc2 : KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 1) + 4#64 = KG_PC_ht_leaf + 8#64 := by decide +kernel
theorem kgL_pc3 : (KG_PC_ht_leaf + 8#64) &&& ~~~1#64 = KG_PC_ht_leaf + 8#64 := by decide +kernel
theorem kgL_pc0 : KG_PC_ht_leaf = KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 0) := by decide +kernel

section
variable {En : TreeEnt}

theorem leafPro_KG (hin : En.leaf_in = KG_PC_ht_leaf) (hb : En.ht_leaf + 0x2c#64 = KG_PC_ht_leaf + 8#64) (hx : En.lx = false) :
    LeafPro keygenImage En := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hpc' : s.pc = KG_PC_ht_leaf := hpc.trans hin
  have hf0 : fetch keygenImage s = some (.base (.ADDI .x2 .x2 0xf80#12)) := by
    rw [CodeAt.fetch_at codeAt_KG_ht_leaf 0 0xf8010113#32 kgL_w0 s (hpc'.trans kgL_pc0), kgL_d0]
  have st0 := SgSave.sv_addi hf0
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 0xf80#12)).setPC (s.pc + 4#64) with hs1
  have s1pc : s1.pc = KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc']; try rfl
  have s1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact SgSave.sp_sub 128 _ hsp (by decide) (by decide) (by omega)
  have s1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have s1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch keygenImage s1 = some (.base (.JAL .x29 2093664#21)) := by
    rw [CodeAt.fetch_at codeAt_KG_ht_leaf 1 0xa60ffeef#32 kgL_w1 s1 s1pc, kgL_d1]
  have st1 := SgSave.sv_jal hf1
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 2093664#21) with hs2
  have s2pc : s2.pc = KG_PC_save + BitVec.ofNat 64 (4 * 1) := by change s1.pc + signExtend21 2093664#21 = _; rw [s1pc]; exact kgL_pc1
  have s2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), s1sp]
  have s2t : s2.getReg .x29 = KG_PC_ht_leaf + 8#64 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), s1pc]; exact kgL_pc2
  have s2r : ∀ r, r ≠ .x2 → r ≠ .x29 → s2.getReg r = s.getReg r := fun r hr h29 => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h29), s1r r hr]
  have s2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, s1m]
  have st2 := symRun_reloc kgSVSym rfl (CodeAt.sub codeAt_KG_save 1 10 (by decide +kernel)) s2 s2pc (by
    simp only [Result.obligs, kgSVSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s2sp]
    oblw)
  set s3 := kgSVSym.res.st.toState s2 _ with hs3
  have s3r : ∀ r, s3.getReg r = s2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s2 _ r (by simp)
  have s3pc : s3.pc = KG_PC_save + BitVec.ofNat 64 (4 * 11) := by
    rw [hs3, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kgSVSym.res, E.eval])
  have hf3 : fetch keygenImage s3 = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_KG_save 11 0x000e8067#32 kgS_w11 s3 s3pc, kgS_d11]
  have st3 := SgSave.sv_jr hf3
  have mo : MemEqOutside [(F, F + 104)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    simp only [kgSVSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, s2sp, bv_ofNat_add] <;> rintro rfl <;> natw at ha' <;> omega
  have sv : Saved leafSave F s2 s3 := by
    simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hs3, SymState.toState_getMem, kgSVSym.res, memEval, Addr.eval, E.eval, s2sp, bv_ofNat_add, ↓reduceIte] <;> memw
  clear_value s3 s2 s1
  refine ⟨s3.setPC (s3.getReg .x29 &&& ~~~1#64), 13, by decide, ((st0.trans st1).trans st2).trans st3, ?_, ?_, fun r h2 h29 => ?_, fun a ha => ?_, fun p hp => ?_, ?_⟩
  · show s3.getReg .x29 &&& ~~~1#64 = _
    rw [s3r, s2t, hb]; exact kgL_pc3
  · rw [MachineState.getReg_setPC, s3r, s2sp]
  · rw [MachineState.getReg_setPC, s3r, s2r r h2 h29]
  · rw [MachineState.getMem_setPC, mo a ha, s2m]
  · rw [MachineState.getMem_setPC, sv p hp]
    simp only [leafSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact s2r _ (by decide) (by decide)
  · rw [hx]; intro p hp; simp [lxL] at hp

theorem leafEpi_KG (hb : En.ht_leaf + 0x184#64 = KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 88)) : LeafEpi keygenImage En := by
  intro s0 s F hpc hsp hF8 hFhi _ _
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc kgELSym rfl (CodeAt.sub codeAt_KG_ht_leaf 88 2 (by decide)) s (hpc.trans hb) (by trivial)
  set u := kgELSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans hsp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 128) := by
    rw [hu, SymState.toState_getReg]; dsimp only [kgELSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 128
  have up : u.pc = KG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [kgELSym.res, E.eval]; rfl
  have r2 := symRun_reloc kgRASym rfl (CodeAt.sub codeAt_KG_restore 0 11 (by decide)) u up (by
    simp only [Result.obligs, kgRASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := kgRASym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = KG_PC_restore + BitVec.ofNat 64 (4 * 11) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kgRASym.res, E.eval])
  have r3 := Steps.of_ret codeAt_KG_restore 11 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 96)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 128) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [kgRASym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s14 : Steps keygenImage s 14 14 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 14, by decide, s14, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24, .x27] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g24, g27⟩

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
