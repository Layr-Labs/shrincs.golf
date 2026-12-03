import ShrincsGolfCandidate.ShrincsForsIndicesMemory

/-! Loaded FORS indices, including the global tree offset, match the reference digest. -/
namespace ShrincsGolfCandidate.ShrincsForsDecodedIndices
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsIndices (indexBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

theorem index_bound (a : BitVec 256) (i : Fin 8) : (indexBits a i).toNat < 65536 := by
  unfold indexBits
  rw [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
  exact BitVec.isLt _

def globalBits (a : BitVec 256) (i : Fin 8) : BitVec 19 :=
  BitVec.ofNat 19 (65536*i.val+(indexBits a i).toNat)

theorem global_val (a : BitVec 256) (i : Fin 8) :
    (globalBits a i).toNat = 65536*i.val+(indexBits a i).toNat := by
  apply Nat.mod_eq_of_lt
  have := index_bound a i
  have := i.isLt
  omega

theorem global_spec (a : BitVec 256) (i : Fin 8) :
    (globalBits a i).toNat = i.val * 2^ShrincsSha2.params.a +
      SLHDSA.forsIdx ShrincsSha2.params
        (SLHDSA.splitDigest ShrincsSha2.params
          (ShrincsBytes.unpack (a.extractLsb' 0 184))).md.toList i.val := by
  rw [global_val, ShrincsForsParsing.fors_index_spec]
  change 65536*i.val+(indexBits a i).toNat = i.val*65536+(indexBits a i).toNat
  omega

theorem add_index_word (i : Fin 8) (x : BitVec 32) (hx : x.toNat < 65536) :
    ((BitVec.ofNat 64 (65536*i.val)+x.signExtend 64).setWidth 32).signExtend 64 =
      (BitVec.ofNat 19 (65536*i.val+x.toNat)).setWidth 64 := by
  have hi := i.isLt
  have hs : 65536*i.val+x.toNat < 524288 := by omega
  have hxm : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hxm]
  have hn : ((BitVec.ofNat 64 (65536*i.val)+x.setWidth 64).setWidth 32).toNat =
      65536*i.val+x.toNat := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 65536*i.val < 2^64),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega : 65536*i.val+x.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega : 65536*i.val+x.toNat < 2^32)]
  have hm : ((BitVec.ofNat 64 (65536*i.val)+x.setWidth 64).setWidth 32).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [hn]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_setWidth_of_le (by decide : 19 ≤ 64), hn, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt hs).symm

theorem decoded_word32 (s : MachineState) (a : BitVec 256) (i : Fin 8) :
    (ShrincsForsLeafContext.decoded s a).getWord32
      (BitVec.ofNat 64 (16776304+4*i.val)) = indexBits a i := by
  apply BitVec.eq_of_toNat_eq
  rw [ShrincsForsIndicesMemory.word32_at]
  exact (ShrincsForsParsing.machine_index s a i).trans
    (ShrincsForsParsing.fors_index_spec a i)

theorem setup_word32 (s : MachineState) (a : BitVec 256) (i : Fin 8) :
    (ShrincsForsLoopSetup.setup.res.toState (ShrincsForsLeafContext.decoded s a)).getWord32
      (BitVec.ofNat 64 (16776304+4*i.val)) = indexBits a i :=
  (ShrincsForsIndicesMemory.word32_preserved _ _ (ShrincsForsIndicesMemory.setup _) i).trans
    (decoded_word32 s a i)

theorem setup_globalIndex (s : MachineState) (a : BitVec 256) (i : Fin 8) :
    ShrincsForsLeafCall.globalIndex
      (ShrincsForsLoopSetup.setup.res.toState (ShrincsForsLeafContext.decoded s a)) i =
        (globalBits a i).setWidth 64 := by
  unfold ShrincsForsLeafCall.globalIndex
  rw [setup_word32]
  exact add_index_word i _ (index_bound a i)

end ShrincsGolfCandidate.ShrincsForsDecodedIndices
#print axioms ShrincsGolfCandidate.ShrincsForsDecodedIndices.setup_globalIndex
