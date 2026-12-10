import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # [yG] Frames of `ht_leaf` and `ht_tree` with their own stores and loads (the keygen image)

The statements `LeafPro`, `LeafEpi`, `TreePro`, `TreeEpi` of `TreeLeafLay.lean` for code that saves and restores the
registers itself: `addi sp; sd ..` at the entry, `ld ..; addi sp; ret` at the exit. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def foLF : List (BitVec 32) := (CODE_ht_leaf_s0.drop 0).take 11
def foLX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
shrincs_block foLFSym := symRun {} foLF 0x1000#64 30
shrincs_block foLXSym := symRun {} foLX 0x1000#64 30
def foTFK : List (BitVec 32) := (treeK0.drop 0).take 2
def foTXK : List (BitVec 32) := (treeK4.drop 0).take 1
shrincs_block foTFKSym := symRun {} foTFK 0x1000#64 40
shrincs_block foTXKSym := symRun {} foTXK 0x1000#64 40

private theorem foLX_eq : (S2769.Machine.CODE_ht_leaf.drop 92).take 11 = foLX := by decide +kernel
private theorem foLX_ret : (S2769.Machine.CODE_ht_leaf.drop 92)[11]? = some 0x00008067#32 := by decide +kernel

theorem treeFrame0 (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num)⟩

theorem not_mem_x5 {L : List Reg} {r : Reg} (h : r ∉ Reg.x2 :: Reg.x5 :: L) : r ∉ Reg.x2 :: L := fun hm => h (by
  rcases List.mem_cons.1 hm with rfl | hm
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

section
variable {image : Image} {En : TreeEnt}

theorem leafPro_old (h0 : CodeAt image (En.ht_leaf + 0#64) foLF) (hin : En.leaf_in = En.ht_leaf) (hx : En.lx = false) : LeafPro image En := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_reloc foLFSym rfl h0 s (by rw [hpc, hin, BitVec.add_zero]) (by
    simp only [Result.obligs, foLFSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblw)
  generalize hq : foLFSym.res.pc.eval s + (En.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = En.ht_leaf + 0x2c#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [foLFSym.res, E.eval]))
  refine ⟨_, 11, by decide, st1, p1, ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, foLFSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foLFSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      natw at ha' <;> omega
  · simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, foLFSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  · rw [hx]; intro p hp; simp [lxL] at hp

theorem leafEpi_old (h5 : CodeAt image (En.ht_leaf + 0x170#64) (S2769.Machine.CODE_ht_leaf.drop 92)) : LeafEpi image En := by
  intro s0 s F hpc hsp hF8 hFhi _ _
  unfold MEMORY_BYTES at hFhi
  have h5' : CodeAt image (En.ht_leaf + 0x170#64) foLX := by
    have h := CodeAt.sub h5 0 11 (by decide +kernel)
    simp only [Nat.mul_zero, List.drop_zero, foLX_eq, show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have st1 := symRun_reloc foLXSym rfl h5' s hpc (by
    simp only [Result.obligs, foLXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off En.ht_leaf 0x170#64 (foLXSym.res.pc.eval s) 0x19c#64 (by simp [foLXSym.res, E.eval])
  have st2 := Steps.of_ret h5 11 foLX_ret (foLXSym.res.st.toState s (foLXSym.res.pc.eval s + (En.ht_leaf + 0x170#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 12, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r (not_mem_x5 hr)
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, foLXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, foLXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Entry of the keygen routine: `sp` goes down by 112 and `ra` goes to the frame; nothing else is saved. -/
theorem treeProK_old (h0 : CodeAt image (En.ht_tree + 0x28#64) foTFK) (hin : En.tree_in = En.ht_tree + 0x28#64) : TreeProK image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have f0 := (treeFrame0 F).1
  refine ⟨_, 2, by decide, symRun_reloc foTFKSym rfl h0 s (by rw [hpc, hin]) ?_,
    bv_reloc_off _ _ _ _ (by simp [foTFKSym.res, E.eval]), ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_⟩
  · simp only [Result.obligs, foTFKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0]
    oblw
  · simp only [SymState.toState_getReg, foTFKSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foTFKSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    subst hkv; simp only [Addr.eval, E.eval, hsp, f0]; rintro rfl; natw at ha'; omega
  · simp only [SymState.toState_getMem, foTFKSym.res, memEval, Addr.eval, E.eval, hsp, f0]
    memw

/-- Exit of the keygen routine: `ra` comes back; `sp` and the registers `s0 … s9` are left as they are. -/
theorem treeEpiK_old (h4 : CodeAt image (En.ht_tree + 0x120#64) treeK4) : TreeEpiK image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc foTXKSym rfl (piece (off' := 0x120#64) h4 0 1 (by decide) rfl) s hpc (by
    simp only [Result.obligs, foTXKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off En.ht_tree 0x120#64 (foTXKSym.res.pc.eval s) 0x124#64 (by simp [foTXKSym.res, E.eval])
  have st2 := Steps.of_ret h4 1 rfl (foTXKSym.res.st.toState s (foTXKSym.res.pc.eval s + (En.ht_tree + 0x120#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 2, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x1]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · simp only [treeSaveK, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, foTXKSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

end


/-! ### Inline prologues and epilogues of `coefs` and `poly_at` in `keygenImage` -/

def foCP : List (BitVec 32) := [0xfb010113#32, 0x00113023#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x05713023#32]
def foCE : List (BitVec 32) := [0x00013083#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04013b83#32, 0x05010113#32]
def foPP : List (BitVec 32) := [0xfe010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32]
def foPE : List (BitVec 32) := [0x00013083#32, 0x00813403#32, 0x01013483#32, 0x02010113#32]
shrincs_block foCPSym := symRun {} foCP 0x1000#64 20
shrincs_block foCESym := symRun {} foCE 0x1000#64 20
shrincs_block foPPSym := symRun {} foPP 0x1000#64 20
shrincs_block foPESym := symRun {} foPE 0x1000#64 20

private theorem foCP_eq : S2769.Machine.CODE_coefs.take 8 = foCP := by decide +kernel
private theorem foCE_eq : (S2769.Machine.CODE_coefs.drop 66).take 8 = foCE := by decide +kernel
private theorem foCE_ret : S2769.Machine.CODE_coefs[74]? = some 0x00008067#32 := by decide +kernel
private theorem foPP_eq : S2769.Machine.CODE_poly_at.take 4 = foPP := by decide +kernel
private theorem foPE_eq : (S2769.Machine.CODE_poly_at.drop 16).take 4 = foPE := by decide +kernel
private theorem foPE_ret : S2769.Machine.CODE_poly_at[20]? = some 0x00008067#32 := by decide +kernel

theorem coefsPro_KG : CoefsPro S2769.Machine.keygenImage false (S2769.Machine.KG_PC_mulmod + FIELD_coefs) (S2769.Machine.KG_PC_coefs + 0x20#64) := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have e0 : BitVec.ofNat 64 (F + 80) + 18446744073709551536#64 = BitVec.ofNat 64 (F + 0) := below_sp F 80 _ _ (by norm_num)
  have e16 : BitVec.ofNat 64 (F + 80) + 18446744073709551552#64 = BitVec.ofNat 64 (F + 16) := below_sp F 80 _ _ (by norm_num)
  have e24 : BitVec.ofNat 64 (F + 80) + 18446744073709551560#64 = BitVec.ofNat 64 (F + 24) := below_sp F 80 _ _ (by norm_num)
  have e32 : BitVec.ofNat 64 (F + 80) + 18446744073709551568#64 = BitVec.ofNat 64 (F + 32) := below_sp F 80 _ _ (by norm_num)
  have e40 : BitVec.ofNat 64 (F + 80) + 18446744073709551576#64 = BitVec.ofNat 64 (F + 40) := below_sp F 80 _ _ (by norm_num)
  have e48 : BitVec.ofNat 64 (F + 80) + 18446744073709551584#64 = BitVec.ofNat 64 (F + 48) := below_sp F 80 _ _ (by norm_num)
  have e64 : BitVec.ofNat 64 (F + 80) + 18446744073709551600#64 = BitVec.ofNat 64 (F + 64) := below_sp F 80 _ _ (by norm_num)
  have hc0 : CodeAt S2769.Machine.keygenImage (S2769.Machine.KG_PC_coefs + BitVec.ofNat 64 (4 * 0)) foCP := by
    have h := CodeAt.sub S2769.Machine.codeAt_KG_coefs 0 8 (by decide +kernel)
    rwa [List.drop_zero, foCP_eq] at h
  have st1 := symRun_reloc foCPSym rfl hc0 s (hpc.trans (by decide)) (by
    simp only [Result.obligs, foCPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, e0, e16, e24, e32, e40, e48, e64]
    oblw)
  have p1 : foCPSym.res.pc.eval s + (S2769.Machine.KG_PC_coefs + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = S2769.Machine.KG_PC_coefs + 0x20#64 :=
    bv_reloc_off _ _ _ _ (by simp [foCPSym.res, E.eval])
  refine ⟨_, 8, by decide, st1, p1, ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_⟩
  · simp only [SymState.toState_getReg, foCPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, e0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foCPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, e0, e16, e24, e32, e40, e48, e64] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [cSave, coefsSave, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, foCPSym.res, memEval, Addr.eval, E.eval, hsp, e0, e16, e24, e32, e40, e48, e64] <;> memw

theorem coefsEpi_KG : CoefsEpi S2769.Machine.keygenImage false (S2769.Machine.KG_PC_coefs + 0x20#64) := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have hpc' : s.pc = S2769.Machine.KG_PC_coefs + BitVec.ofNat 64 (4 * 66) := by rw [hpc]; decide
  have hc0 : CodeAt S2769.Machine.keygenImage (S2769.Machine.KG_PC_coefs + BitVec.ofNat 64 (4 * 66)) foCE := by
    have h := CodeAt.sub S2769.Machine.codeAt_KG_coefs 66 8 (by decide +kernel)
    rwa [foCE_eq] at h
  have st1 := symRun_reloc foCESym rfl hc0 s hpc' (by
    simp only [Result.obligs, foCESym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off S2769.Machine.KG_PC_coefs (4 * 66) (foCESym.res.pc.eval s) (4 * 74) (by simp [foCESym.res, E.eval])
  let v := foCESym.res.st.toState s (foCESym.res.pc.eval s + (S2769.Machine.KG_PC_coefs + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
  have st2 := Steps.of_ret S2769.Machine.codeAt_KG_coefs 74 foCE_ret v (by rw [SymState.toState_pc]; exact pc1)
  refine ⟨_, 9, by decide, st1.trans st2, ?_, fun r hr => ?_, ?_, ?_, fun a => ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    simp only [v, SymState.toState_getReg, foCESym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_zero]
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x23]) rfl s _ r (by revert hr; cases r <;> decide)
  · rw [MachineState.getReg_setPC]
    simp only [v, SymState.toState_getReg, foCESym.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_ofNat_add F 80
  · simp only [cSave, coefsSave, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      MachineState.getReg_setPC, v, SymState.toState_getReg, foCESym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact congrArg s.getMem (bv_ofNat_add F _)
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

theorem polyPro_KG : PolyPro S2769.Machine.keygenImage (S2769.Machine.KG_PC_mulmod + 0x1f4#64) (S2769.Machine.KG_PC_poly_at + 0x10#64) := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have e0 : BitVec.ofNat 64 (F + 32) + 18446744073709551584#64 = BitVec.ofNat 64 (F + 0) := below_sp F 32 _ _ (by norm_num)
  have e8 : BitVec.ofNat 64 (F + 32) + 18446744073709551592#64 = BitVec.ofNat 64 (F + 8) := below_sp F 32 _ _ (by norm_num)
  have e16 : BitVec.ofNat 64 (F + 32) + 18446744073709551600#64 = BitVec.ofNat 64 (F + 16) := below_sp F 32 _ _ (by norm_num)
  have hc0 : CodeAt S2769.Machine.keygenImage (S2769.Machine.KG_PC_poly_at + BitVec.ofNat 64 (4 * 0)) foPP := by
    have h := CodeAt.sub S2769.Machine.codeAt_KG_poly_at 0 4 (by decide +kernel)
    rwa [List.drop_zero, foPP_eq] at h
  have st1 := symRun_reloc foPPSym rfl hc0 s (hpc.trans (by decide)) (by
    simp only [Result.obligs, foPPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, e0, e8, e16]
    oblw)
  have p1 : foPPSym.res.pc.eval s + (S2769.Machine.KG_PC_poly_at + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = S2769.Machine.KG_PC_poly_at + 0x10#64 :=
    bv_reloc_off _ _ _ _ (by simp [foPPSym.res, E.eval])
  refine ⟨_, 4, by decide, st1, p1, ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_⟩
  · simp only [SymState.toState_getReg, foPPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, e0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foPPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, e0, e8, e16] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [polySave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, foPPSym.res, memEval, Addr.eval, E.eval, hsp, e0, e8, e16] <;> memw

theorem polyEpi_KG : PolyEpi S2769.Machine.keygenImage (S2769.Machine.KG_PC_poly_at + 0x10#64) := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have hpc' : s.pc = S2769.Machine.KG_PC_poly_at + BitVec.ofNat 64 (4 * 16) := by rw [hpc]; decide
  have hc0 : CodeAt S2769.Machine.keygenImage (S2769.Machine.KG_PC_poly_at + BitVec.ofNat 64 (4 * 16)) foPE := by
    have h := CodeAt.sub S2769.Machine.codeAt_KG_poly_at 16 4 (by decide +kernel)
    rwa [foPE_eq] at h
  have st1 := symRun_reloc foPESym rfl hc0 s hpc' (by
    simp only [Result.obligs, foPESym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off S2769.Machine.KG_PC_poly_at (4 * 16) (foPESym.res.pc.eval s) (4 * 20) (by simp [foPESym.res, E.eval])
  let v := foPESym.res.st.toState s (foPESym.res.pc.eval s + (S2769.Machine.KG_PC_poly_at + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have st2 := Steps.of_ret S2769.Machine.codeAt_KG_poly_at 20 foPE_ret v (by rw [SymState.toState_pc]; exact pc1)
  refine ⟨_, 5, by decide, st1.trans st2, ?_, fun r hr => ?_, ?_, ?_, fun a => ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    simp only [v, SymState.toState_getReg, foPESym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_zero]
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9]) rfl s _ r (by revert hr; cases r <;> decide)
  · rw [MachineState.getReg_setPC]
    simp only [v, SymState.toState_getReg, foPESym.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_ofNat_add F 32
  · simp only [polySave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      MachineState.getReg_setPC, v, SymState.toState_getReg, foPESym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    refine ⟨rfl, ?_, ?_⟩ <;> exact congrArg s.getMem (bv_ofNat_add F _)
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

end ShrincsGolfCandidate.S2769.Machine.TreeT
