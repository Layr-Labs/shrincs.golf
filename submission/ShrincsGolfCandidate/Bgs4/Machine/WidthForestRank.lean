import ShrincsGolfCandidate.Bgs4.Machine.WidthForestRows
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof WidthVerifyInterface
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
open private RanksAt vrBlkVblRank0 vrIndepVblRank0 vrPresVblRank0 vrMemNilVblRank0 bv_ofNat_toNat_small decodeHMsg_fields from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

theorem route (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans=some gd)
    (layer : Nat) (hl : layer<BGS_R) (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState)
    (hpc : s.pc=VR_PC_ver_bgs_layer) (hx8 : s.getReg .x8=BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20=BitVec.ofNat 64 (bgsLayerSigBase layer))
    (view : HtInputs sig pk (rowFlags gd (layer+1)) s) (tables : Tables ans s) :
    ∃ k c t,k ≤ 973 ∧ c ≤ 973 ∧ Steps WidthImages.verifyImage s k c t ∧ t.pc=0x10b4 ∧
      RegsPreserved WidthForestCall.clob s t ∧ DataEq s t ∧
      HtInputs sig pk (rowFlags gd layer) t ∧
      WidthForestRouted.Digits (gd.ranks ⟨layer,hl⟩) t := by
  have hsubRank0 : CodeAt WidthImages.verifyImage VR_PC_ver_bgs_layer vrBlkVblRank0 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hf_rk := (decodeHMsg_fields hdec).2.2.2
  have hranks := tables.ranks
  have hl8 : layer<8 := hl
  -- 1. vrBlkVblRank0 (4 steps) + lhu a0, 0(t0) (1 step)
  have hstRank0 : Steps WidthImages.verifyImage s 4 4 _ :=
    symRun_reloc vrSymVblRank0 vrIndepVblRank0 hsubRank0 s hpc trivial
  set s1a := vrSymVblRank0.res.st.toState s (vrSymVblRank0.res.pc.eval s + (VR_PC_ver_bgs_layer - 0x1000#64))
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved vrPresVblRank0 s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVblRank0 s _
  have hpc1a : s1a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 43) := by
    simp only [s1a, SymState.toState_pc, vrSymVblRank0.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_bgs_layer 0x10#64
  have hs1a_5 : s1a.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    simp only [s1a, SymState.toState_getReg, vrSymVblRank0.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (1#64 : Word).toNat % 64 = 1 by rfl, bv_ofNat_shl, show 2 ^ 1 = 2 by rfl, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hflhu : fetch WidthImages.verifyImage s1a = some (.base (.LHU .x10 .x5 0#12)) := by
    change fetch WidthImages.verifyImage (initialMachine.setPC s1a.pc)=_
    rw [hpc1a];rfl
  have haddr_lhu : s1a.getReg .x5 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    rw [hs1a_5]; simp [signExtend12]
  have hval_lhu : accessValid (s1a.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [haddr_lhu, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 2
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; omega)
  have hstLhu := Steps.of_lhu hflhu hval_lhu
  set s1 := (s1a.setReg .x10 ((s1a.getHalfword (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1a.pc + 4#64)
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
    change s1a.pc + 4#64 = _; rw [hpc1a, BitVec.add_assoc]; rfl
  have hregs1 : RegsPreserved [.x5, .x6, .x10] s s1 := by
    have rLhu : RegsPreserved [.x10] s1a s1 :=
      (setReg_regsPreserved (clob := [.x10]) (by decide) s1a _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs1a.trans rLhu (by decide) (by decide)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a a]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (gd.ranks ⟨layer, hl⟩).val := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_lhu]
    have hhw : s1a.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) =
        s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) := by
      unfold MachineState.getHalfword; rw [hmem1a]
    rw [hhw]; have hrk := hranks ⟨layer, hl⟩; rw [← hf_rk] at hrk
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)))).toNat =
      (BitVec.ofNat 64 (gd.ranks ⟨layer, hl⟩).val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrk]
  let i : Row := ⟨layer,hl⟩
  have frame : DataEq s s1 := fun a _ => hmem1 a
  have d := (tables_move frame tables).dp
  have reg8 := (hregs1 .x8 (by decide)).trans hx8
  have reg20 := (hregs1 .x20 (by decide)).trans hx20
  have index : s1.getReg .x20=BitVec.ofNat 64 (rowFlags gd (layer+1)).length := by
    rw [before_length gd i];exact reg20
  have cap : (rowFlags gd (layer+1)).length+13≤184 := by
    rw [before_length gd i]
    simp only [bgsLayerSigBase,BGS_R,BGS_L];dsimp [i];omega
  have v := WidthRoute.verifyFlags_frame (fun a _=>hmem1 a) (fields view)
  obtain ⟨nu,cu,t,bn,bc,path,pc,regs,mem,digits,flags⟩ :=
    WidthForestRouted.verify (WidthWire.short sig).2.1 (rowFlags gd (layer+1)) i (gd.ranks i) s1 hpc1 hs1_10 reg8 index cap d v
  have whole := frame.trans (frames_of_route mem)
  rw [prefix_next gd i] at flags
  exact ⟨_,_,t,by omega,by omega,(hstRank0.trans hstLhu).trans path,pc,
    hregs1.trans regs (by decide) (by decide),whole,move whole view flags,digits⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
