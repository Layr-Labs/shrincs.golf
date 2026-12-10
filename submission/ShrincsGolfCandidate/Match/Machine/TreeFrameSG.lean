import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.Match.Machine.TreeFrameOld

/-! # [yG] Frames of `ht_leaf` and `ht_tree` in the sign image: the shared save block and `restore`

`ht_leaf`: `addi sp, sp, -128 ; jal t4, save` (all thirteen slots) at the entry, `addi t0, sp, 128 ; j restore` at the exit.
`ht_tree`: `addi sp, sp, -112 ; jal t4, save + 8` (slots of `s9 .. ra`), `addi t0, sp, 112 ; j restore + 8`.
The body bases of the proofs (`TreeEnt.ht_leaf`, `TreeEnt.ht_tree`) are 9 and 10 words before the entries, so the body
words keep their offsets. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- The slots written by the shared save block (from slot `j`) as a `Saved` list. -/
theorem saved_of_slots {L : List (Reg × Nat)} {F j : Nat} {s t : MachineState}
    (h : ∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i))
    (hL : ∀ p ∈ L, ∃ i < 13, j ≤ i ∧ p.1 = SgSave.saveReg i ∧ p.2 = 96 - 8 * i) : Saved L F s t := fun p hp => by
  obtain ⟨i, hi, hji, h1, h2⟩ := hL p hp
  rw [h1, h2]; exact h i hji hi

def sgEL : List (BitVec 32) := (CODE_SG_ht_leaf.drop 88).take 2
def kgEL : List (BitVec 32) := (CODE_ht_leaf.drop 88).take 2
def sgET : List (BitVec 32) := (CODE_SG_ht_tree.drop 64).take 2
def sgEC : List (BitVec 32) := (CODE_SG_coefs.drop 63).take 2
def kgEC : List (BitVec 32) := (CODE_KG_coefs.drop 63).take 2
def sgEP : List (BitVec 32) := (CODE_SG_poly_at.drop 14).take 2
def kgEP : List (BitVec 32) := (CODE_KG_poly_at.drop 14).take 2
def sgRA : List (BitVec 32) := (CODE_restore.drop 0).take 14
def sgRB : List (BitVec 32) := (CODE_restore.drop 2).take 12
def sgRC : List (BitVec 32) := (CODE_restore.drop 4).take 10
def sgRP : List (BitVec 32) := (CODE_restore.drop 10).take 4
shrincs_block sgELSym := symRun {} sgEL 0x1000#64 2
shrincs_block kgELSym := symRun {} kgEL 0x1000#64 2
shrincs_block sgETSym := symRun {} sgET 0x1000#64 2
shrincs_block sgECSym := symRun {} sgEC 0x1000#64 2
shrincs_block kgECSym := symRun {} kgEC 0x1000#64 2
shrincs_block sgEPSym := symRun {} sgEP 0x1000#64 2
shrincs_block kgEPSym := symRun {} kgEP 0x1000#64 2
shrincs_block sgRASym := symRun {} sgRA 0x1000#64 30
shrincs_block sgRBSym := symRun {} sgRB 0x1000#64 30
shrincs_block sgRCSym := symRun {} sgRC 0x1000#64 30
shrincs_block sgRPSym := symRun {} sgRP 0x1000#64 30

section
variable {En : TreeEnt}

theorem leafPro_SG (hin : En.leaf_in = SG_PC_ht_leaf) (hb : En.ht_leaf + 0x2c#64 = SG_PC_ht_leaf + BitVec.ofNat 64 (4 * 0) + BitVec.ofNat 64 (4 * 2))
    (hx : En.lx = true) : LeafPro signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_leaf 0 2 (by decide +kernel)) 0 (by decide)
    0xf80#12 0x1cc8#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (hin.trans (by decide))) F
    (SgSave.sp_sub 128 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, 16 - 0, by decide, st, tp.trans hb.symm, t2, tr, SgSave.save_out (by omega) tm 104 (by decide), saved_of_slots ts (by decide), ?_⟩
  rw [hx]; exact saved_of_slots ts (by decide)

theorem leafPro_KG (hin : En.leaf_in = KG_PC_ht_leaf) (hb : En.ht_leaf + 0x2c#64 = KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 0) + BitVec.ofNat 64 (4 * 2))
    (hx : En.lx = true) : LeafPro keygenImage En := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec_at codeAt_KG_save (CodeAt.sub codeAt_KG_ht_leaf 0 2 (by decide +kernel)) 0 (by decide)
    0xf80#12 0x3ac#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (hin.trans (by decide))) F
    (SgSave.sp_sub 128 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, 16 - 0, by decide, st, tp.trans hb.symm, t2, tr, SgSave.save_out (by omega) tm 104 (by decide), saved_of_slots ts (by decide), ?_⟩
  rw [hx]; exact saved_of_slots ts (by decide)

theorem treePro_SG (hin : En.tree_in = SG_PC_ht_tree) (hb : En.ht_tree + 0x30#64 = SG_PC_ht_tree + BitVec.ofNat 64 (4 * 0) + BitVec.ofNat 64 (4 * 2)) :
    TreePro signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_tree 0 2 (by decide +kernel)) 2 (by decide)
    0xf90#12 0x1b68#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (hin.trans (by decide))) F
    (SgSave.sp_sub 112 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  exact ⟨t, 16 - 2, by decide, st, tp.trans hb.symm, t2, tr, SgSave.save_out (by omega) tm 88 (by decide), saved_of_slots ts (by decide)⟩

theorem leafEpi_SG (hb : En.ht_leaf + 0x184#64 = SG_PC_ht_leaf + BitVec.ofNat 64 (4 * 88)) (hx : En.lx = true) : LeafEpi signImage En := by
  intro s0 s F hpc hsp hF8 hFhi hsx hxr
  rw [hx] at hsx hxr
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc sgELSym rfl (CodeAt.sub codeAt_SG_ht_leaf 88 2 (by decide)) s (hpc.trans hb) (by trivial)
  set u := sgELSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans hsp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 128) := by
    rw [hu, SymState.toState_getReg]; dsimp only [sgELSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 128
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [sgELSym.res, E.eval]; rfl
  have r2 := symRun_reloc sgRASym rfl (CodeAt.sub codeAt_SG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligs, sgRASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRASym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRASym.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (BitVec.ofNat 64 (F + 80)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (BitVec.ofNat 64 (F + 88)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 96)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 128) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval]
  have hsx' : ∀ p ∈ lxL true, s.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1 := fun p hp => (hsx p hp).trans (hxr p hp).symm
  have x23 := hsx' (.x23, 64) (by decide)
  have x25 := hsx' (.x25, 80) (by decide)
  have x26 := hsx' (.x26, 88) (by decide)
  clear_value v u
  have s17 : Steps signImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 17, le_rfl, s17, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    by_cases h3 : r = .x23
    · subst h3; exact g23.trans x23
    by_cases h5 : r = .x25
    · subst h5; exact g25.trans x25
    by_cases h6 : r = .x26
    · subst h6; exact g26.trans x26
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by
      revert hr h3 h5 h6; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g24, g27⟩

theorem treeEpi_SG (hb : En.ht_tree + 0x128#64 = SG_PC_ht_tree + BitVec.ofNat 64 (4 * 64)) : TreeEpi signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc sgETSym rfl (CodeAt.sub codeAt_SG_ht_tree 64 2 (by decide)) s (hpc.trans hb) (by trivial)
  set u := sgETSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans hsp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 112) := by
    rw [hu, SymState.toState_getReg]; dsimp only [sgETSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 112
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 2) := by rw [hu, SymState.toState_pc]; dsimp only [sgETSym.res, E.eval]; rfl
  have r2 := symRun_reloc sgRBSym rfl (CodeAt.sub codeAt_SG_restore 2 12 (by decide)) u up (by
    simp only [Result.obligs, sgRBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRBSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRBSym.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (BitVec.ofNat 64 (F + 80)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 112) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s15 : Steps signImage s 15 15 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 15, le_rfl, s15, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [treeSv, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25⟩

theorem leafEpi_KG (hb : En.ht_leaf + 0x184#64 = KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 88)) (hx : En.lx = true) : LeafEpi keygenImage En := by
  intro s0 s F hpc hsp hF8 hFhi hsx hxr
  rw [hx] at hsx hxr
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
  have r2 := symRun_reloc sgRASym rfl (CodeAt.sub codeAt_KG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligs, sgRASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRASym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = KG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRASym.res, E.eval])
  have r3 := Steps.of_ret codeAt_KG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (BitVec.ofNat 64 (F + 80)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (BitVec.ofNat 64 (F + 88)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 96)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 128) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval]
  have hsx' : ∀ p ∈ lxL true, s.getMem (BitVec.ofNat 64 (F + p.2)) = s.getReg p.1 := fun p hp => (hsx p hp).trans (hxr p hp).symm
  have x23 := hsx' (.x23, 64) (by decide)
  have x25 := hsx' (.x25, 80) (by decide)
  have x26 := hsx' (.x26, 88) (by decide)
  clear_value v u
  have s17 : Steps keygenImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 17, le_rfl, s17, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    by_cases h3 : r = .x23
    · subst h3; exact g23.trans x23
    by_cases h5 : r = .x25
    · subst h5; exact g25.trans x25
    by_cases h6 : r = .x26
    · subst h6; exact g26.trans x26
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by
      revert hr h3 h5 h6; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g24, g27⟩

end

/-! ### Frames of `coefs` and `poly_at` in both `signImage` and `keygenImage` -/

private theorem coefsPro_at {image : Image} {sv p : Word} (hsv : CodeAt image sv CODE_save)
    {code : List (BitVec 32)} (hc : CodeAt image p code) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 0xfb0#12)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : p + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = sv + BitVec.ofNat 64 (4 * 4)) :
    CoefsPro image p := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec_at hsv hc 4 (by decide)
    0xfb0#12 offJ hw0 hw1 htgt s hpc F (SgSave.sp_sub 80 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, 16 - 4, by decide, st, tp, t2, tr, SgSave.save_out (by omega) tm 80 (by decide), ?_⟩
  · intro q hq
    simp only [coefsSave, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ts 12 (by decide) (by decide)
    · exact ts 11 (by decide) (by decide)
    · exact ts 10 (by decide) (by decide)
    · exact ts 9 (by decide) (by decide)
    · exact ts 8 (by decide) (by decide)
    · exact ts 7 (by decide) (by decide)
    · exact ts 6 (by decide) (by decide)
    · exact ts 5 (by decide) (by decide)
    · exact ts 4 (by decide) (by decide)

theorem coefsPro_SG : CoefsPro signImage SG_PC_coefs :=
  coefsPro_at codeAt_SG_save codeAt_SG_coefs 0x1e38#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)

theorem coefsPro_KG : CoefsPro keygenImage KG_PC_coefs :=
  coefsPro_at codeAt_KG_save codeAt_KG_coefs 0x500#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)

private theorem polyPro_at {image : Image} {sv p : Word} (hsv : CodeAt image sv CODE_save)
    {code : List (BitVec 32)} (hc : CodeAt image p code) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 0xfe0#12)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : p + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = sv + BitVec.ofNat 64 (4 * 10)) :
    PolyPro image p := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec_at hsv hc 10 (by decide)
    0xfe0#12 offJ hw0 hw1 htgt s hpc F (SgSave.sp_sub 32 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, 16 - 10, by decide, st, tp, t2, tr, SgSave.save_out (by omega) tm 32 (by decide), ?_⟩
  · intro q hq
    simp only [polySave, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ts 12 (by decide) (by decide)
    · exact ts 11 (by decide) (by decide)
    · exact ts 10 (by decide) (by decide)

theorem polyPro_SG : PolyPro signImage SG_PC_poly_at :=
  polyPro_at codeAt_SG_save codeAt_SG_poly_at 0x1d4c#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)

theorem polyPro_KG : PolyPro keygenImage KG_PC_poly_at :=
  polyPro_at codeAt_KG_save codeAt_KG_poly_at 0x414#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)

private theorem coefsEpi_of {image : Image} {rs p : Word} (hrs : CodeAt image rs CODE_restore)
    (hstep : ∀ s F, s.pc = p + BitVec.ofNat 64 (4 * 63) → s.getReg .x2 = BitVec.ofNat 64 F →
      ∃ u, Steps image s 2 2 u ∧ u.pc = rs + BitVec.ofNat 64 (4 * 4) ∧ u.getReg .x2 = BitVec.ofNat 64 F ∧
        u.getReg .x5 = BitVec.ofNat 64 (F + 80) ∧ RegsPreserved [.x5] s u ∧ ∀ a, u.getMem a = s.getMem a) :
    CoefsEpi image p := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨u, r1, up, u2, u5, ur, um⟩ := hstep s F hpc hsp
  have r2 := symRun_reloc sgRCSym rfl (CodeAt.sub hrs 4 10 (by decide)) u up (by
    simp only [Result.obligs, sgRCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRCSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = rs + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRCSym.res, E.eval])
  have r3 := Steps.of_ret hrs 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 80) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRCSym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v
  have s13 : Steps image s 13 13 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 13, by decide, s13, ?_, fun r hr => ?_, g2, ?_, fun a => (vm a).trans (um a)⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [g1]; rfl
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · simp only [coefsSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g23⟩

theorem coefsEpi_SG : CoefsEpi signImage SG_PC_coefs :=
  coefsEpi_of codeAt_SG_restore fun s F hpc hsp => by
    have r1 := symRun_reloc sgECSym rfl (CodeAt.sub codeAt_SG_coefs 63 2 (by decide)) s hpc (by trivial)
    refine ⟨_, r1, ?_, (SymState.regsPreserved (clob := [.x5]) rfl s _ .x2 (by decide)).trans hsp, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · rw [SymState.toState_pc]; dsimp only [sgECSym.res, E.eval]; rfl
    · rw [SymState.toState_getReg]; dsimp only [sgECSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 80

theorem coefsEpi_KG : CoefsEpi keygenImage KG_PC_coefs :=
  coefsEpi_of codeAt_KG_restore fun s F hpc hsp => by
    have r1 := symRun_reloc kgECSym rfl (CodeAt.sub codeAt_KG_coefs 63 2 (by decide)) s hpc (by trivial)
    refine ⟨_, r1, ?_, (SymState.regsPreserved (clob := [.x5]) rfl s _ .x2 (by decide)).trans hsp, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · rw [SymState.toState_pc]; dsimp only [kgECSym.res, E.eval]; rfl
    · rw [SymState.toState_getReg]; dsimp only [kgECSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 80

private theorem polyEpi_of {image : Image} {rs p : Word} (hrs : CodeAt image rs CODE_restore)
    (hstep : ∀ s F, s.pc = p + BitVec.ofNat 64 (4 * 14) → s.getReg .x2 = BitVec.ofNat 64 F →
      ∃ u, Steps image s 2 2 u ∧ u.pc = rs + BitVec.ofNat 64 (4 * 10) ∧ u.getReg .x2 = BitVec.ofNat 64 F ∧
        u.getReg .x5 = BitVec.ofNat 64 (F + 32) ∧ RegsPreserved [.x5] s u ∧ ∀ a, u.getMem a = s.getMem a) :
    PolyEpi image p := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨u, r1, up, u2, u5, ur, um⟩ := hstep s F hpc hsp
  have r2 := symRun_reloc sgRPSym rfl (CodeAt.sub hrs 10 4 (by decide)) u up (by
    simp only [Result.obligs, sgRPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRPSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = rs + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRPSym.res, E.eval])
  have r3 := Steps.of_ret hrs 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRPSym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRPSym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRPSym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 32) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRPSym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v
  have s7 : Steps image s 7 7 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 7, by decide, s7, ?_, fun r hr => ?_, g2, ?_, fun a => (vm a).trans (um a)⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [g1]; rfl
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · simp only [polySave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9⟩

theorem polyEpi_SG : PolyEpi signImage SG_PC_poly_at :=
  polyEpi_of codeAt_SG_restore fun s F hpc hsp => by
    have r1 := symRun_reloc sgEPSym rfl (CodeAt.sub codeAt_SG_poly_at 14 2 (by decide)) s hpc (by trivial)
    refine ⟨_, r1, ?_, (SymState.regsPreserved (clob := [.x5]) rfl s _ .x2 (by decide)).trans hsp, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · rw [SymState.toState_pc]; dsimp only [sgEPSym.res, E.eval]; rfl
    · rw [SymState.toState_getReg]; dsimp only [sgEPSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 32

theorem polyEpi_KG : PolyEpi keygenImage KG_PC_poly_at :=
  polyEpi_of codeAt_KG_restore fun s F hpc hsp => by
    have r1 := symRun_reloc kgEPSym rfl (CodeAt.sub codeAt_KG_poly_at 14 2 (by decide)) s hpc (by trivial)
    refine ⟨_, r1, ?_, (SymState.regsPreserved (clob := [.x5]) rfl s _ .x2 (by decide)).trans hsp, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · rw [SymState.toState_pc]; dsimp only [kgEPSym.res, E.eval]; rfl
    · rw [SymState.toState_getReg]; dsimp only [kgEPSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 32

end ShrincsGolfCandidate.S2769.Machine.TreeT
