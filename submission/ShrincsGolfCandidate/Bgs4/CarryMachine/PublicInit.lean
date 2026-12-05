import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages
import ShrincsGolfCandidate.Bgs4.CarryMachine.LoadPad
import ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyGateProof
namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
open Machine.Rv Machine.Base Machine.BgsTree Machine.TablesAndCtrs Machine.SigCodec
open _root_.ShrincsGolfCandidate.Bgs4.CarryMachine.Images (verifyImage dataBase_verify verifyImage_data SEL_BASE)
open CarryMachine.PublicImages CarryMachine.VerifyProof
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes 2890) :
    initialState submission .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState PublicImages.submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  rw [dataBase_verify, verifyImage_data]
  rfl

/-- The D180 select table is loaded at `SEL_BASE = dataBase verifyImage`; the inputs sit below it. -/
theorem initialState_verify_sel (msg : Message) (pk : PublicKey) (sig : Bytes 2890) :
    SelTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine SelTableAt.setReg ?_ _ _
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, S_BYTES, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, SEL_LO])
  exact SelTableAt.of_writeBytesAsWords _

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes 2890) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes 2890) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

theorem widen_extract (sig : Bytes 2890) (i : Nat) (hi : i < 2890) :
    (CarryPublicWire.widen sig).extractLsb' (8*i) 8 = sig.extractLsb' (8*i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
  rw [CarryWire.widen_bit,if_pos (by omega)]

theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes 2890) :
    SigBytesAt (initialState submission .verify (msg,pk,sig)) (CarryPublicWire.widen sig) := by
  intro i hi
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG+i)) = _
  rw [← bv_ofNat_add]
  by_cases hb : i < 2890
  · rw [getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hb,widen_extract sig i hb]
  · rw [LoadPad.getByte_writeBytesAsWords_padded _ _ (bytes sig)
      (by decide) (by simp [bytes,LAYOUT_SIG]) i (by simp [bytes]; unfold S_BYTES at hi; omega)]
    rw [List.getElem?_eq_none (by simp [bytes]; omega)]
    simp only [Option.getD_none]
    symm
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
    rw [CarryWire.widen_bit,if_neg (by omega)]
    simp

theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes 2890)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes 2890)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicInit
