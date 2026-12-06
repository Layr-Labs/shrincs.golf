import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigChain

/-!
# F5_2871 `unpack_sig` Phase 3, part 2 (`UnpackSigMerkle.lean`)

`us_merkle_loop` (`[161..226]`, 41 Merkle nodes: uncarried, label and gate paths) and `sigMerkleNode_decodeSig_q`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

theorem us_merkle_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 778)
    (hallMid : allMid = usAllMid raw) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 161) →
      s.getReg .x2 = US_SP_FRAME →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1024) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) →
      (∀ l : Fin 4, s.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (usQd raw l * htT l)) →
      ∃ st t,
        st ≤ 170 * rem ∧
        Steps verifyImage s st st t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 227) ∧
        (∀ k : Fin N_MERKLE, j ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val))) = (sigMerkleNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val) + 8)) = (sigMerkleNode (decodeSig raw) k).2.1.zeroExtend 64) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hraw hmid h8 h9 h18 h19 h20 hqt
    have hj_lt : j < N_MERKLE := by omega
    have hj41 : j < 41 := hj_lt
    have hbo_le := merkleByteOff_le j hj41
    have hbit_le := merkleBitOff_le j hj41
    -- Dispatch `[161..176]`
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ := us_merkle_dispatch j hj_lt s hpc h18
    -- One-body step reaching `us_m_next` `[224]`
    have hbody : ∃ stB sB,
        stB ≤ 150 ∧
        Steps verifyImage sD stB stB sB ∧
        sB.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 224) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (merkleBitOff (j + 1)) ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).1 ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8)) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).2.1.zeroExtend 64 ∧
        (∀ k : Fin N_NODES,
          sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x21, .x28, .x29, .x30, .x31] sD sB ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by rw [hregD .x8 (by decide), h8]
      have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
      have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by rw [hregD .x20 (by decide), h20]
      have hsD_2 : sD.getReg .x2 = US_SP_FRAME := by rw [hregD .x2 (by decide), h2]
      have hrawD : readBuffer sD 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hmemD]
      have hmidD : MidBufHolds sD (allMid.zeroExtend 1024) := fun k hk => by
        unfold MachineState.getByte; rw [hmemD]; exact hmid k hk
      by_cases hcp : merkleCarryP j = 0
      · -- Uncarried branch `[177..193]`
        simp only [hcp, ↓reduceIte] at hsD_pc hbo_le hbit_le
        have hWu : merkleMidW j = 10 := by unfold merkleMidW; rw [if_pos hcp]
        rw [hWu] at hbit_le
        have hstU1 := symRun_reloc usSymMU1 usIndepMU1 (usSub 177 2 usBlkMU1 rfl (by decide)) sD hsD_pc
          (by simp [Result.obligs, usSymMU1.res, Oblig.all])
        set u1 := usSymMU1.res.st.toState sD (usSymMU1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64)) with hu1
        have hu1_pc : u1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 179) := by
          rw [hu1, SymState.toState_pc]; simp only [usSymMU1.res, E.eval]; decide
        have hregU1 : RegsPreserved [.x10, .x11] sD u1 := SymState.regsPreserved (by decide) sD _
        have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMU1 sD _
        have hfJ1 : fetch verifyImage u1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 764)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 179 0xd05ff0ef#32 rfl u1 hu1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 764))) with hu2
        have hu2_pc : u2.pc = 0x1690#64 := by change u1.pc + _ = _; rw [hu1_pc]; decide
        have hu2_ra : u2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 180) := by rw [hu2, jal_getReg_x1, hu1_pc]; decide
        obtain ⟨u3, hstL1, hu3_pc, hu3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u2 hu2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [usSymMU1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [usSymMU1.res, RegFile.get, E.eval])
        rw [hu2_ra] at hu3_pc
        have hu3_pc' : u3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 180) := by rw [hu3_pc]; decide
        have hmem03 : ∀ a, u3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hu2, jal_getMem, hmemU1]
        have hu3_lo : u3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hu3_10]
          have hrb : readBuffer u2 (BitVec.ofNat 64 (80 + merkleByteOff j)).toNat 8 = readBuffer sD (80 + merkleByteOff j) 8 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
        have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
          rw [hregL1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
        have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregL1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
        have hoblU2 : usSymMU2.res.obligs u3 := by
          simp only [Result.obligs, usSymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU2 := symRun_reloc usSymMU2 usIndepMU2 (usSub 180 3 usBlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
        set u4 := usSymMU2.res.st.toState u3 (usSymMU2.res.pc.eval u3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 180)) - 0x1000#64)) with hu4
        have hu4_pc : u4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 183) := by
          rw [hu4, SymState.toState_pc]; simp only [usSymMU2.res, E.eval]; decide
        have hregU2 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemU2 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8)] u3 u4 := by
          rw [hu4]; apply SymState.memEqOutside u3 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8) (by simp)
          simp only [usSymMU2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu3_9, BitVec.add_zero] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hu4_lo : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hu4, SymState.toState_getMem]; simp only [usSymMU2.res, memEval, Addr.eval, E.eval, hu3_9, BitVec.add_zero, ↓reduceIte, hu3_lo]
        have hfJ2 : fetch verifyImage u4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 780)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 183 0xcf5ff0ef#32 rfl u4 hu4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 780))) with hu5
        have hu5_pc : u5.pc = 0x1690#64 := by change u4.pc + _ = _; rw [hu4_pc]; decide
        have hu5_ra : u5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 184) := by rw [hu5, jal_getReg_x1, hu4_pc]; decide
        obtain ⟨u6, hstL2, hu6_pc, hu6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u5 hu5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 6
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [usSymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [usSymMU2.res, RegFile.get, E.eval])
        rw [hu5_ra] at hu6_pc
        have hu6_pc' : u6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 184) := by rw [hu6_pc]; decide
        have hu6_hi48 : u6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 48).toNat := by
          rw [hu6_10]
          have hrb : readBuffer u5 (BitVec.ofNat 64 (80 + merkleByteOff j + 8)).toNat 6 = readBuffer sD (80 + (merkleByteOff j + 8)) 6 := by
            rw [bv_ofNat_toNat_of_lt (by omega), show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hb : u5.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) = u4.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) := by
              unfold MachineState.getByte; rw [hu5, jal_getMem]
            rw [hb, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
              (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j + 8) 6 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
          rw [hregL2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
            hregL1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
        have hstU3 := symRun_reloc usSymMU3 usIndepMU3 (usSub 184 3 usBlkMU3 rfl (by decide)) u6 hu6_pc'
          (by simp [Result.obligs, usSymMU3.res, Oblig.all])
        set u7 := usSymMU3.res.st.toState u6 (usSymMU3.res.pc.eval u6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 184)) - 0x1000#64)) with hu7
        have hu7_pc : u7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 187) := by
          rw [hu7, SymState.toState_pc]; simp only [usSymMU3.res, E.eval]; decide
        have hregU3 : RegsPreserved [.x10, .x11, .x21] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usMemNilMU3 u6 _
        have hfJ3 : fetch verifyImage u7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 880)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 187 0xc91ff0ef#32 rfl u7 hu7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 880))) with hu8
        have hu8_pc : u8.pc = 0x163c#64 := by change u7.pc + _ = _; rw [hu7_pc]; decide
        have hu8_ra : u8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hu8, jal_getReg_x1, hu7_pc]; decide
        have hmid8 : MidBufHolds u8 (allMid.zeroExtend 1024) := fun k hk => by
          have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem]
          rw [h1, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
        obtain ⟨u9, hstBG, hu9_pc, hu9_10, hregBG, hmemBG⟩ :=
          bitGet_spec codeAt_VF_bit_get u8 hu8_pc (allMid.zeroExtend 1024) hmid8 (merkleBitOff j) 10
            (by omega) (by decide) (by decide)
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [usSymMU3.res, RegFile.get, E.eval, hu6_20])
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [usSymMU3.res, RegFile.get, E.eval])
        rw [hu8_ra] at hu9_pc
        have hu9_pc' : u9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hu9_pc]; decide
        have hu9_mid : u9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) 10).zeroExtend 64 := by
          rw [hu9_10]; exact congrArg (BitVec.zeroExtend 64) (by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
              show merkleBitOff j + b < 1024 by omega, show merkleBitOff j + b < 778 by omega])
        have hu9_8 : u9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
          rw [hregBG .x8 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x8 (by decide),
            hregL2 .x8 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x8 (by decide), hu3_8]
        have hu9_9 : u9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregBG .x9 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x9 (by decide),
            hregL2 .x9 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x9 (by decide), hu3_9]
        have hu9_20 : u9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
          rw [hregBG .x20 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x20 (by decide), hu6_20]
        have hu9_21 : u9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 48).toNat := by
          rw [hregBG .x21 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
          simp only [usSymMU3.res, RegFile.get, E.eval, hu6_hi48]
        have hoblU4 : usSymMU4.res.obligs u9 := by
          simp only [Result.obligs, usSymMU4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU4 := symRun_reloc usSymMU4 usIndepMU4 (usSub 188 6 usBlkMU4 rfl (by decide)) u9 hu9_pc' hoblU4
        set u10 := usSymMU4.res.st.toState u9 (usSymMU4.res.pc.eval u9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with hu10
        have hregU4 : RegsPreserved [.x8, .x10, .x20, .x21] u9 u10 := SymState.regsPreserved (by decide) u9 _
        have hmemU4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] u9 u10 := by
          rw [hu10]; apply SymState.memEqOutside u9 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
          simp only [usSymMU4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu9_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                     (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD u10 := fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          rw [hmemU4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
        have hdm := decodeMerkleNode_uncarried raw allMid hallMid ⟨j, hj_lt⟩ hcp
        refine ⟨_, u10, by simp [usSymMU1.res, usSymMU2.res, usSymMU3.res, usSymMU4.res],
          ((((((((hstU1.trans hstJ1).trans hstL1).trans hstU2).trans hstJ2).trans hstL2).trans hstU3).trans hstJ3).trans hstBG).trans hstU4,
          by rw [hu10, SymState.toState_pc]; simp only [usSymMU4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_8]
          rw [merkleByteOff_succ j hj41, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_20]
          rw [merkleBitOff_succ j hj41, hWu]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem, hu4_lo, hdm.1]
        · rw [hu10, SymState.toState_getMem]
          simp only [usSymMU4.res, memEval, Addr.eval, E.eval, BinOp.eval, hu9_9, hu9_21, hu9_mid,
            show (48#64 : Word).toNat % 64 = 48 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, if_pos rfl, merkle_hi_reconstruct, hdm.2]
        · intro k
          rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmem03]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregU4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu8, jal_getReg_ne _ _ _ hr1,
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu5, jal_getReg_ne _ _ _ hr1,
            hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu2, jal_getReg_ne _ _ _ hr1,
            hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · -- Carried branch `[194..]`
        simp only [hcp, ↓reduceIte] at hsD_pc hbo_le hbit_le
        by_cases h40 : j = 40
        · -- Gate slot `j = 40` (`[194]`, `us43_carried` gate entry, then `[196..223]`)
          have hW40 : merkleMidW j = 10 := by rw [h40]; rfl
          have hsD_21g : sD.getReg .x21 = BitVec.ofNat 64 16 := by rw [hsD_21, h40]; rfl
          rw [hW40] at hbit_le
          obtain ⟨c1, hstC1, hc1_pc, hc1_10, hc1_11, hregC1, hmemC1⟩ := us_gate_entry sD hsD_pc hsD_21g
          have hfJ1 : fetch verifyImage c1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 832)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 196 0xcc1ff0ef#32 rfl c1 hc1_pc]; rfl
          have hstJ1 := Steps.of_jal_ra hfJ1
          set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 832))) with hc2
          have hc2_pc : c2.pc = 0x1690#64 := by change c1.pc + _ = _; rw [hc1_pc]; decide
          have hc2_ra : c2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 197) := by rw [hc2, jal_getReg_x1, hc1_pc]; decide
          obtain ⟨c3, hstL1, hc3_pc, hc3_10, hregL1, hmemL1⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes c2 hc2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
              (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1_10, hsD_8])
              (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1_11])
          rw [hc2_ra] at hc3_pc
          have hc3_pc' : c3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 197) := by rw [hc3_pc]; decide
          have hmem03 : ∀ a, c3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hc2, jal_getMem, hmemC1]
          have hc3_v0 : c3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hc3_10]
            have hrb : readBuffer c2 (BitVec.ofNat 64 (80 + merkleByteOff j)).toNat 8 = readBuffer sD (80 + merkleByteOff j) 8 := by
              rw [bv_ofNat_toNat_of_lt (by omega)]
              apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
              refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hc2, jal_getMem, hmemC1]
            rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
            apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
          have hc3_2 : c3.getReg .x2 = US_SP_FRAME := by
            rw [hregL1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
          have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregL1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
          have hoblC2 : usSymMC2.res.obligs c3 := by
            simp only [Result.obligs, usSymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc3_2]; decide
          have hstC2 := symRun_reloc usSymMC2 usIndepMC2 (usSub 197 3 usBlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
          set c4 := usSymMC2.res.st.toState c3 (usSymMC2.res.pc.eval c3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hc4
          have hc4_pc : c4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 200) := by
            rw [hc4, SymState.toState_pc]; simp only [usSymMC2.res, E.eval]; decide
          have hregC2 : RegsPreserved [.x10, .x11] c3 c4 := SymState.regsPreserved (by decide) c3 _
          have hmemC2 : MemEqOutside [(US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] c3 c4 := by
            rw [hc4]; apply SymState.memEqOutside c3 _
            intro kv hkv a ha
            have h0 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            simp only [usSymMC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc3_2] at heq
            subst heq; revert h0; decide
          have hc4_v0 : c4.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hc4, SymState.toState_getMem]; simp only [usSymMC2.res, memEval, Addr.eval, E.eval, hc3_2, ↓reduceIte, hc3_v0]
          have hfJ2 : fetch verifyImage c4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 848)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 200 0xcb1ff0ef#32 rfl c4 hc4_pc]; rfl
          have hstJ2 := Steps.of_jal_ra hfJ2
          set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 848))) with hc5
          have hc5_pc : c5.pc = 0x1690#64 := by change c4.pc + _ = _; rw [hc4_pc]; decide
          have hc5_ra : c5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 201) := by rw [hc5, jal_getReg_x1, hc4_pc]; decide
          obtain ⟨c6, hstL2, hc6_pc, hc6_10, hregL2, hmemL2⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes c5 hc5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 4
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
              (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                  simp only [usSymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8]
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                  simp only [usSymMC2.res, RegFile.get, E.eval])
          rw [hc5_ra] at hc6_pc
          have hc6_pc' : c6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 201) := by rw [hc6_pc]; decide
          have hc6_v1lo : c6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hc6_10]
            have hrb : readBuffer c5 (BitVec.ofNat 64 (80 + merkleByteOff j + 8)).toNat 4 = readBuffer sD (80 + (merkleByteOff j + 8)) 4 := by
              rw [bv_ofNat_toNat_of_lt (by omega), show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega]
              apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_range.mp hk
              have hb : c5.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) = c4.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) := by
                unfold MachineState.getByte; rw [hc5, jal_getMem]
              rw [hb, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
                (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng; left
                  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [US_SP_FRAME, BitVec.toNat_ofNat]; omega)]
              unfold MachineState.getByte; rw [hmem03]
            rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          -- [201..205] + `jal bit_get10` [206]
          have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregL2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x9 (by decide),
              hregL1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x9 (by decide), hsD_9]
          have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregL2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
              hregL1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
          have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 16 := by
            rw [hregL2 .x21 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x21 (by decide),
              hregL1 .x21 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x21 (by decide), hsD_21g]
          have hoblC3 : usSymMC3.res.obligs c6 := by
            simp only [Result.obligs, usSymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc6_9]
            apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hstC3 := symRun_reloc usSymMC3 usIndepMC3 (usSub 201 5 usBlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
          set c7 := usSymMC3.res.st.toState c6 (usSymMC3.res.pc.eval c6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 201)) - 0x1000#64)) with hc7
          have hc7_pc : c7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 206) := by
            rw [hc7, SymState.toState_pc]; simp only [usSymMC3.res, E.eval]; decide
          have hregC3 : RegsPreserved [.x5, .x10, .x11, .x31] c6 c7 := SymState.regsPreserved (by decide) c6 _
          have hmemC3 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c6 c7 := by
            rw [hc7]; apply SymState.memEqOutside c6 _
            intro kv hkv a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            simp only [usSymMC3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc6_9] at heq
            have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
          have hc7_v1lo : c7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
              BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hc7, SymState.toState_getMem]; simp only [usSymMC3.res, memEval, Addr.eval, E.eval, hc6_9, ↓reduceIte, hc6_v1lo]
          have hfJ3 : fetch verifyImage c7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 956)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 206 0xc45ff0ef#32 rfl c7 hc7_pc]; rfl
          have hstJ3 := Steps.of_jal_ra hfJ3
          set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 956))) with hc8
          have hc8_pc : c8.pc = 0x163c#64 := by change c7.pc + _ = _; rw [hc7_pc]; decide
          have hc8_ra : c8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 207) := by rw [hc8, jal_getReg_x1, hc7_pc]; decide
          have hmid8 : MidBufHolds c8 (allMid.zeroExtend 1024) := fun k hk => by
            have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c7.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
              unfold MachineState.getByte; rw [hc8, jal_getMem]
            rw [h1, hmemC3.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
              (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            have h2 : c6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
              unfold MachineState.getByte; rw [hmemL2, hc5, jal_getMem]
            rw [h2, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
              (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                simp only [ADDR_MIDBUF, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
          obtain ⟨c9, hstBG, hc9_pc, hc9_10, hregBG, hmemBG⟩ :=
            bitGet_spec codeAt_VF_bit_get c8 hc8_pc (allMid.zeroExtend 1024) hmid8 (merkleBitOff j) 10
              (by omega) (by omega) (by omega)
              (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                  simp only [usSymMC3.res, RegFile.get, E.eval, hc6_20])
              (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                  simp only [usSymMC3.res, RegFile.get, E.eval, BinOp.eval, hc6_21]
                  all_goals decide)
          rw [hc8_ra] at hc9_pc
          have hc9_pc' : c9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 207) := by rw [hc9_pc]; decide
          have hc9_mid : c9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) 10).zeroExtend 64 := by
            rw [hc9_10]; exact congrArg (BitVec.zeroExtend 64) (by
              apply BitVec.eq_of_getLsbD_eq; intro b hb
              simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
                show merkleBitOff j + b < 1024 by omega, show merkleBitOff j + b < 778 by omega])
          -- `[207..223]`
          have hc9_2 : c9.getReg .x2 = US_SP_FRAME := by
            rw [hregBG .x2 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x2 (by decide),
              hregL2 .x2 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x2 (by decide), hc3_2]
          have hc9_8 : c9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregBG .x8 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x8 (by decide),
              hregL2 .x8 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x8 (by decide), hc3_8]
          have hc9_9 : c9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregBG .x9 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x9 (by decide), hc6_9]
          have hc9_20 : c9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregBG .x20 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x20 (by decide), hc6_20]
          have hc9_21 : c9.getReg .x21 = BitVec.ofNat 64 16 := by
            rw [hregBG .x21 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x21 (by decide), hc6_21]
          have hc9_v0 : c9.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hmemBG, hc8, jal_getMem,
              hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [US_SP_FRAME, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
              hmemL2, hc5, jal_getMem, hc4_v0]
          have hc9_v1lo : c9.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
              BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hmemBG, hc8, jal_getMem, hc7_v1lo]
          have hoblC4 : usSymMC4.res.obligs c9 := by
            simp only [Result.obligs, usSymMC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc9_2, hc9_9, BitVec.add_zero]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              first
              | decide
              | (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
          have hstC4 := symRun_reloc usSymMC4 usIndepMC4 (usSub 207 17 usBlkMC4 rfl (by decide)) c9 hc9_pc' hoblC4
          set c10 := usSymMC4.res.st.toState c9 (usSymMC4.res.pc.eval c9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hc10
          have hregC4 : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x20, .x28, .x29, .x30, .x31] c9 c10 :=
            SymState.regsPreserved (by decide) c9 _
          have hmemC4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c9 c10 := by
            rw [hc10]; apply SymState.memEqOutside c9 _
            intro kv hkv a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            simp only [usSymMC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, hc9_9, BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                       (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c10 := fun a ha => by
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            rw [hmemC4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemBG, hc8, jal_getMem,
              hmemC3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemL2, hc5, jal_getMem,
              hmemC2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
          have hdm := decodeMerkleNode_gate raw allMid hallMid ⟨j, hj_lt⟩ h40
          set lo96 : BitVec 96 := raw.extractLsb' (8 * merkleByteOff j) 96
          set mid : BitVec 10 := allMid.extractLsb' (merkleBitOff j) 10
          have hv0_eq : raw.extractLsb' (8 * merkleByteOff j) 64 = lo96.extractLsb' 0 64 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
          have hv1lo_eq : raw.extractLsb' (8 * (merkleByteOff j + 8)) 32 = lo96.extractLsb' 64 32 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
              show 8 * merkleByteOff j + (64 + b) = 8 * (merkleByteOff j + 8) + b by omega]
          have hPmod : (BitVec.ofNat 64 16).toNat % 64 = 16 := by decide
          have h64Pmod : (64#64 - BitVec.ofNat 64 16).toNat % 64 = 64 - 16 := by decide
          refine ⟨_, c10, by simp [usSymMC2.res, usSymMC3.res, usSymMC4.res],
            ((((((((hstC1.trans hstJ1).trans hstL1).trans hstC2).trans hstJ2).trans hstL2).trans hstC3).trans hstJ3).trans hstBG).trans hstC4,
            by rw [hc10, SymState.toState_pc]; simp only [usSymMC4.res, E.eval]; decide,
            ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
          · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_8]
            rw [merkleByteOff_succ j hj41, if_neg hcp]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_20, hc9_21]
            rw [merkleBitOff_succ j hj41, hW40]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega
          · rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, BitVec.add_zero]
            have hne8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
              intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
            rw [if_neg hne8, if_pos trivial]; simp only [hPmod, hv0_eq, hdm]
            exact carried_shift_lo_eq 16 (by decide) (by decide) lo96 mid _
          · rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, hc9_v1lo, hc9_mid,
              show (32#64 : Word).toNat % 64 = 32 from rfl]
            have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
            rw [ha, if_pos rfl]; simp only [hPmod, h64Pmod, hv0_eq, hv1lo_eq, hdm]
            exact carried_shift_hi_eq 16 (by decide) (by decide) lo96 mid _
          · intro k
            have hqne : ∀ off : Nat, (off = 0 ∨ off = 8 ∨ off = 24) →
                ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + BitVec.ofNat 64 off := fun off hoff heq => by
              have hto := congrArg BitVec.toNat heq; have hk := k.isLt; unfold N_NODES at hk
              simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
            have hqne0 : ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
              have h0 := hqne 0 (by decide); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
            rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, hc9_9, BitVec.add_zero]
            rw [if_neg (hqne 8 (by decide)), if_neg hqne0, if_neg (hqne 24 (by decide)),
              hmemBG, hc8, jal_getMem,
              hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
              hmemL2, hc5, jal_getMem,
              hmemC2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := k.isLt; unfold N_NODES at this; simp [US_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
              hmem03]
          · intro r hr
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregC4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hc8, jal_getReg_ne _ _ _ hr1,
              hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hc5, jal_getReg_ne _ _ _ hr1,
              hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hc2, jal_getReg_ne _ _ _ hr1,
              hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        · -- Label slots `j ∈ {4, 14, 24, 33}`: `us43_carried` `uc_lab` (`VF_CODE_s43[106..132]`)
          have hlab : j = 4 ∨ j = 14 ∨ j = 24 ∨ j = 33 := by
            unfold merkleCarryP at hcp; split_ifs at hcp <;> omega
          have hS : merkleS5 j = (labOf j).val := by rcases hlab with h | h | h | h <;> (subst h; rfl)
          have hW0 : merkleMidW j = 0 := by rcases hlab with h | h | h | h <;> (subst h; rfl)
          have hlt4 : (labOf j).val < 4 := (labOf j).isLt
          have hst1 := symRun_reloc usSymMJ usIndepMJ (usSub 194 1 usBlkMJ rfl (by decide)) sD hsD_pc
            (by simp [Result.obligs, usSymMJ.res, Oblig.all])
          set d1 := usSymMJ.res.st.toState sD (usSymMJ.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 194)) - 0x1000#64)) with hd1
          have hd1_pc : d1.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 106) := by
            rw [hd1, SymState.toState_pc]; simp only [usSymMJ.res, E.eval]; decide
          have hregD1 : RegsPreserved [] sD d1 := SymState.regsPreserved (by decide) sD _
          have hmemD1 : ∀ a, d1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMJ sD _
          have hd1_21 : d1.getReg .x21 = BitVec.ofNat 64 (merkleS5 j) := by rw [hregD1 .x21 (by decide), hsD_21]
          have hst2 := symRun_reloc ucSymG0 ucIndepG0 (ucSub 106 2 ucBlkG0 rfl (by decide)) d1 hd1_pc
            (by simp [Result.obligs, ucSymG0.res, Oblig.all])
          set d2 := ucSymG0.res.st.toState d1 (ucSymG0.res.pc.eval d1 + ((0x256c#64 + BitVec.ofNat 64 (4 * 106)) - 0x1000#64)) with hd2
          have hd2_pc : d2.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 110) := by
            rw [hd2, SymState.toState_pc]; simp only [ucSymG0.res, E.eval, CmpOp.eval, hd1_21]
            rcases hlab with h | h | h | h <;> (subst h; decide)
          have hregD2 : RegsPreserved [.x5] d1 d2 := SymState.regsPreserved (by decide) d1 _
          have hmemD2 : ∀ a, d2.getMem a = d1.getMem a := SymState.memEq_of_nil ucMemNilG0 d1 _
          have hd2_8 : d2.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregD2 .x8 (by decide), hregD1 .x8 (by decide), hsD_8]
          have hst3 := symRun_reloc ucSymL1 ucIndepL1 (ucSub 110 2 ucBlkL1 rfl (by decide)) d2 hd2_pc
            (by simp [Result.obligs, ucSymL1.res, Oblig.all])
          set d3 := ucSymL1.res.st.toState d2 (ucSymL1.res.pc.eval d2 + ((0x256c#64 + BitVec.ofNat 64 (4 * 110)) - 0x1000#64)) with hd3
          have hd3_pc : d3.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 112) := by
            rw [hd3, SymState.toState_pc]; simp only [ucSymL1.res, E.eval]; decide
          have hregD3 : RegsPreserved [.x10, .x11] d2 d3 := SymState.regsPreserved (by decide) d2 _
          have hmemD3 : ∀ a, d3.getMem a = d2.getMem a := SymState.memEq_of_nil ucMemNilL1 d2 _
          have hmem3 : ∀ a, d3.getMem a = sD.getMem a := fun a => by rw [hmemD3, hmemD2, hmemD1]
          have hd3_8 : d3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by rw [hregD3 .x8 (by decide), hd2_8]
          have hd3_2 : d3.getReg .x2 = US_SP_FRAME := by
            rw [hregD3 .x2 (by decide), hregD2 .x2 (by decide), hregD1 .x2 (by decide), hsD_2]
          have hfJ1 : fetch verifyImage d3 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 4252)))) := by
            rw [CodeAt.fetch_at codeAt_VF_s43 112 0xf65fe0ef#32 rfl d3 hd3_pc]; rfl
          have hstJ1 := Steps.of_jal_ra hfJ1
          set d4 := (d3.setReg .x1 (d3.pc + 4#64)).setPC (d3.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4252))) with hd4
          have hd4_pc : d4.pc = 0x1690#64 := by change d3.pc + _ = _; rw [hd3_pc]; decide
          have hd4_ra : d4.getReg .x1 = 0x256c#64 + BitVec.ofNat 64 (4 * 113) := by rw [hd4, jal_getReg_x1, hd3_pc]; decide
          obtain ⟨d5, hstL1, hd5_pc, hd5_10, hregL1, hmemL1⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes d4 hd4_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
              (by rw [hd4, jal_getReg_ne _ _ _ (by decide), hd3, SymState.toState_getReg]
                  simp only [ucSymL1.res, RegFile.get, E.eval, hd2_8])
              (by rw [hd4, jal_getReg_ne _ _ _ (by decide), hd3, SymState.toState_getReg]
                  simp only [ucSymL1.res, RegFile.get, E.eval])
          rw [hd4_ra] at hd5_pc
          have hd5_pc' : d5.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 113) := by rw [hd5_pc]; decide
          have hmem5 : ∀ a, d5.getMem a = sD.getMem a := fun a => by rw [hmemL1, hd4, jal_getMem, hmem3]
          have hd5_v0 : d5.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hd5_10]
            have hrb : readBuffer d4 (BitVec.ofNat 64 (80 + merkleByteOff j)).toNat 8 = readBuffer sD (80 + merkleByteOff j) 8 := by
              rw [bv_ofNat_toNat_of_lt (by omega)]
              apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
              refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hd4, jal_getMem, hmem3]
            rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
            apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
          have hd5_2 : d5.getReg .x2 = US_SP_FRAME := by
            rw [hregL1 .x2 (by decide), hd4, jal_getReg_ne _ _ _ (by decide), hd3_2]
          have hd5_8 : d5.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregL1 .x8 (by decide), hd4, jal_getReg_ne _ _ _ (by decide), hd3_8]
          have hoblL2 : ucSymL2.res.obligs d5 := by
            simp only [Result.obligs, ucSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd5_2]; decide
          have hst4 := symRun_reloc ucSymL2 ucIndepL2 (ucSub 113 3 ucBlkL2 rfl (by decide)) d5 hd5_pc' hoblL2
          set d6 := ucSymL2.res.st.toState d5 (ucSymL2.res.pc.eval d5 + ((0x256c#64 + BitVec.ofNat 64 (4 * 113)) - 0x1000#64)) with hd6
          have hd6_pc : d6.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 116) := by
            rw [hd6, SymState.toState_pc]; simp only [ucSymL2.res, E.eval]; decide
          have hregD6 : RegsPreserved [.x10, .x11] d5 d6 := SymState.regsPreserved (by decide) d5 _
          have hmemD6 : MemEqOutside [(US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] d5 d6 := by
            rw [hd6]; apply SymState.memEqOutside d5 _
            intro kv hkv a ha
            have h0 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            simp only [ucSymL2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hd5_2] at heq
            subst heq; revert h0; decide
          have hd6_v0 : d6.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hd6, SymState.toState_getMem]; simp only [ucSymL2.res, memEval, Addr.eval, E.eval, hd5_2, ↓reduceIte, hd5_v0]
          have hfJ2 : fetch verifyImage d6 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 4268)))) := by
            rw [CodeAt.fetch_at codeAt_VF_s43 116 0xf55fe0ef#32 rfl d6 hd6_pc]; rfl
          have hstJ2 := Steps.of_jal_ra hfJ2
          set d7 := (d6.setReg .x1 (d6.pc + 4#64)).setPC (d6.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4268))) with hd7
          have hd7_pc : d7.pc = 0x1690#64 := by change d6.pc + _ = _; rw [hd6_pc]; decide
          have hd7_ra : d7.getReg .x1 = 0x256c#64 + BitVec.ofNat 64 (4 * 117) := by rw [hd7, jal_getReg_x1, hd6_pc]; decide
          obtain ⟨d8, hstL2, hd8_pc, hd8_10, hregL2, hmemL2⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes d7 hd7_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 4
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
              (by rw [hd7, jal_getReg_ne _ _ _ (by decide), hd6, SymState.toState_getReg]
                  simp only [ucSymL2.res, RegFile.get, E.eval, BinOp.eval, hd5_8]
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              (by rw [hd7, jal_getReg_ne _ _ _ (by decide), hd6, SymState.toState_getReg]
                  simp only [ucSymL2.res, RegFile.get, E.eval])
          rw [hd7_ra] at hd8_pc
          have hd8_pc' : d8.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 117) := by rw [hd8_pc]; decide
          have hd8_v1lo : d8.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hd8_10]
            have hrb : readBuffer d7 (BitVec.ofNat 64 (80 + merkleByteOff j + 8)).toNat 4 = readBuffer sD (80 + (merkleByteOff j + 8)) 4 := by
              rw [bv_ofNat_toNat_of_lt (by omega), show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega]
              apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_range.mp hk
              have hb : d7.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) = d6.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) := by
                unfold MachineState.getByte; rw [hd7, jal_getMem]
              rw [hb, hmemD6.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
                (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng; left
                  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [US_SP_FRAME, BitVec.toNat_ofNat]; omega)]
              unfold MachineState.getByte; rw [hmem5]
            rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          have hd8_2 : d8.getReg .x2 = US_SP_FRAME := by
            rw [hregL2 .x2 (by decide), hd7, jal_getReg_ne _ _ _ (by decide), hregD6 .x2 (by decide), hd5_2]
          have hd8_8 : d8.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregL2 .x8 (by decide), hd7, jal_getReg_ne _ _ _ (by decide), hregD6 .x8 (by decide), hd5_8]
          have hd8_9 : d8.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregL2 .x9 (by decide), hd7, jal_getReg_ne _ _ _ (by decide), hregD6 .x9 (by decide),
              hregL1 .x9 (by decide), hd4, jal_getReg_ne _ _ _ (by decide), hregD3 .x9 (by decide),
              hregD2 .x9 (by decide), hregD1 .x9 (by decide), hsD_9]
          have hd8_20 : d8.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregL2 .x20 (by decide), hd7, jal_getReg_ne _ _ _ (by decide), hregD6 .x20 (by decide),
              hregL1 .x20 (by decide), hd4, jal_getReg_ne _ _ _ (by decide), hregD3 .x20 (by decide),
              hregD2 .x20 (by decide), hregD1 .x20 (by decide), hsD_20]
          have hd8_21 : d8.getReg .x21 = BitVec.ofNat 64 (merkleS5 j) := by
            rw [hregL2 .x21 (by decide), hd7, jal_getReg_ne _ _ _ (by decide), hregD6 .x21 (by decide),
              hregL1 .x21 (by decide), hd4, jal_getReg_ne _ _ _ (by decide), hregD3 .x21 (by decide),
              hregD2 .x21 (by decide), hd1_21]
          have hd8_v0 : d8.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hmemL2, hd7, jal_getMem, hd6_v0]
          have hoblL3a : ucSymL3a.res.obligs d8 := by
            simp only [Result.obligs, ucSymL3a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd8_2, hd8_9, BitVec.add_zero]
            refine ⟨?_, ?_⟩ <;>
              first
              | decide
              | (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
          have hst5 := symRun_reloc ucSymL3a ucIndepL3a (ucSub 117 9 ucBlkL3a rfl (by decide)) d8 hd8_pc' hoblL3a
          set d9 := ucSymL3a.res.st.toState d8 (ucSymL3a.res.pc.eval d8 + ((0x256c#64 + BitVec.ofNat 64 (4 * 117)) - 0x1000#64)) with hd9
          have hd9_pc : d9.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 126) := by
            rw [hd9, SymState.toState_pc]; simp only [ucSymL3a.res, E.eval]; decide
          have hregD9 : RegsPreserved [.x6, .x7, .x28, .x29] d8 d9 := SymState.regsPreserved (by decide) d8 _
          have hmemD9 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] d8 d9 := by
            rw [hd9]; apply SymState.memEqOutside d8 _
            intro kv hkv a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
            simp only [ucSymL3a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hd8_9] at heq
            have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
          have hd9_6 : d9.getReg .x6 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hd9, SymState.toState_getReg]; simp only [ucSymL3a.res, RegFile.get, E.eval, BinOp.eval, hd8_2, hd8_v0]
          have hd9_28 : d9.getReg .x28 = ADDR_QT + BitVec.ofNat 64 (8 * (labOf j).val) := by
            rw [hd9, SymState.toState_getReg]; simp only [ucSymL3a.res, RegFile.get, E.eval, BinOp.eval, hd8_21]
            rcases hlab with h | h | h | h <;> (subst h; decide)
          have hd9_8 : d9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by rw [hregD9 .x8 (by decide), hd8_8]
          have hd9_9 : d9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD9 .x9 (by decide), hd8_9]
          have hd9_20 : d9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by rw [hregD9 .x20 (by decide), hd8_20]
          have hqtD : ∀ l : Fin 4, sD.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (usQd raw l * htT l) :=
            fun l => by rw [hmemD]; exact hqt l
          have hqt9 : d9.getMem (ADDR_QT + BitVec.ofNat 64 (8 * (labOf j).val)) =
              BitVec.ofNat 64 (usQd raw (labOf j) * htT (labOf j)) := by
            rw [hmemD9 _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                simp only [ADDR_QT, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
              hmemL2, hd7, jal_getMem,
              hmemD6 _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                simp only [ADDR_QT, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
              hmem5, hqtD]
          have hoblL3b : ucSymL3b.res.obligs d9 := by
            simp only [Result.obligs, ucSymL3b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd9_9, hd9_28, BitVec.add_zero]
            refine ⟨?_, ?_, ?_⟩ <;>
              (apply accessValid_of_nat <;>
                (simp only [ADDR_QT, ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
          have hst6 := symRun_reloc ucSymL3b ucIndepL3b (ucSub 126 7 ucBlkL3b rfl (by decide)) d9 hd9_pc hoblL3b
          set d10 := ucSymL3b.res.st.toState d9 (ucSymL3b.res.pc.eval d9 + ((0x256c#64 + BitVec.ofNat 64 (4 * 126)) - 0x1000#64)) with hd10
          have hregD10 : RegsPreserved [.x6, .x8, .x28] d9 d10 := SymState.regsPreserved (by decide) d9 _
          have hmemD10 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] d9 d10 := by
            rw [hd10]; apply SymState.memEqOutside d9 _
            intro kv hkv a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            simp only [ucSymL3b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, hd9_9, BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                       (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD d10 := fun a ha => by
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            rw [hmemD10 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemD9 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemL2, hd7, jal_getMem,
              hmemD6 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem5]
          have hdm := decodeMerkleNode_label raw ⟨j, hj_lt⟩ hlab
          set lo96 : BitVec 96 := raw.extractLsb' (8 * merkleByteOff j) 96
          have hv0_eq : raw.extractLsb' (8 * merkleByteOff j) 64 = lo96.extractLsb' 0 64 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
          have hv1lo_eq : raw.extractLsb' (8 * (merkleByteOff j + 8)) 32 = lo96.extractLsb' 64 32 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
              show 8 * merkleByteOff j + (64 + b) = 8 * (merkleByteOff j + 8) + b by omega]
          have hne24 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64 := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          have hne8_24 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64 := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          have hne8_0 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          refine ⟨_, d10, by simp [usSymMJ.res, ucSymG0.res, ucSymL1.res, ucSymL2.res, ucSymL3a.res, ucSymL3b.res],
            ((((((((hst1.trans hst2).trans hst3).trans hstJ1).trans hstL1).trans hst4).trans hstJ2).trans hstL2).trans hst5).trans hst6,
            by rw [hd10, SymState.toState_pc]; simp only [ucSymL3b.res, E.eval]; decide,
            ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
          · rw [hd10, SymState.toState_getReg]; simp only [ucSymL3b.res, RegFile.get, E.eval, BinOp.eval, hd9_8]
            rw [merkleByteOff_succ j hj41, if_neg hcp]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          · rw [hregD10 .x20 (by decide), hd9_20, merkleBitOff_succ j hj41, hW0, Nat.add_zero]
          · rw [hd10, SymState.toState_getMem]
            simp only [ucSymL3b.res, memEval, Addr.eval, E.eval, BinOp.eval, hd9_9, hd9_6, hd9_28, hqt9, BitVec.add_zero,
              hne24, eq_self_iff_true, ↓reduceIte, show (26#64 : Word).toNat % 64 = 26 from rfl]
            rw [hv0_eq, hdm]; exact label_node_lo _ _ _ _
          · have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
            rw [ha, hd10, SymState.toState_getMem]
            simp only [ucSymL3b.res, memEval, Addr.eval, E.eval, hd9_9, BitVec.add_zero, hne8_24, hne8_0, ↓reduceIte]
            rw [hd9, SymState.toState_getMem]
            simp only [ucSymL3a.res, memEval, Addr.eval, E.eval, BinOp.eval, hd8_9, hd8_2, hd8_v0, hd8_v1lo,
              eq_self_iff_true, ↓reduceIte, show (38#64 : Word).toNat % 64 = 38 from rfl,
              show (26#64 : Word).toNat % 64 = 26 from rfl]
            rw [hv0_eq, hv1lo_eq, hdm]; exact label_node_hi _ _ _ _
          · intro k
            have hqne : ∀ off : Nat, (off = 0 ∨ off = 8 ∨ off = 24) →
                ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + BitVec.ofNat 64 off := fun off hoff heq => by
              have hto := congrArg BitVec.toNat heq; have hk := k.isLt; unfold N_NODES at hk
              simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
            have hqne0 : ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
              have h0 := hqne 0 (by decide); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
            have hqne24 := hqne 24 (by decide)
            rw [hd10, SymState.toState_getMem]
            simp only [ucSymL3b.res, memEval, Addr.eval, E.eval, hd9_9, BitVec.add_zero, hqne24, hqne0, ↓reduceIte]
            rw [hmemD9 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
              hmemL2, hd7, jal_getMem,
              hmemD6 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := k.isLt; unfold N_NODES at this; simp [US_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
              hmem5]
          · intro r hr
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregD10 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregD9 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hd7, jal_getReg_ne _ _ _ hr1,
              hregD6 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hd4, jal_getReg_ne _ _ _ hr1,
              hregD3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregD2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregD1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    -- `us_m_next` `[224..226]`
    obtain ⟨stB, sB, hstB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_lo, hsB_hi, hsB_q, hregB, hmemB⟩ := hbody
    have hstN := symRun_reloc usSymMNext usIndepMNext (usSub 224 3 usBlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, usSymMNext.res, Oblig.all])
    set sN := usSymMNext.res.st.toState sB (usSymMNext.res.pc.eval sB + ((VF_US_BASE + BitVec.ofNat 64 (4 * 224)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil usMemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
      rw [hregB .x9 (by decide), hregD .x9 (by decide), h9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by
      rw [hregB .x18 (by decide), hregD .x18 (by decide), h18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by
      rw [hregB .x19 (by decide), hregD .x19 (by decide), h19]
    have hreg0N : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s sN :=
      ((hregD.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregN
        (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm))
    have hmem0N : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hq0N : ∀ k : Fin N_NODES,
        sN.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k => by
      rw [hmemN, hsB_q k, hmemD]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst0N : Steps verifyImage s (stD + stB + usSymMNext.res.steps) (stD + stB + usSymMNext.res.cycles) sN :=
      (hstD.trans hstB).trans hstN
    have hst0N_eq : usSymMNext.res.steps = 3 ∧ usSymMNext.res.cycles = 3 := ⟨rfl, rfl⟩
    cases m with
    | zero =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨stD + stB + 3, sN, by omega, Steps.of_eq hst0N (by omega) (by omega), hsN_pc, ?_, hq0N, hreg0N, ?_⟩
      · intro k hk
        have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by have := k.isLt; unfold N_MERKLE at this hj; dsimp; omega)
        subst hkeq; rw [hmemN, hmemN]; exact ⟨hsB_lo, hsB_hi⟩
      · exact hmem0N.mono (fun a ha rng hrng => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega))
    | succ m' =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 161) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]
        decide
      have hrawN : readBuffer sN 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
      have hmidN : MidBufHolds sN (allMid.zeroExtend 1024) := fun k hk => by
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact hmid k hk
      obtain ⟨stT, t, hstT_le, hstT, htpc, htnodes, htq, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc (by rw [hreg0N .x2 (by decide), h2]) hrawN hmidN
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hregN .x19 (by decide), hsB_19]) (by rw [hregN .x20 (by decide), hsB_20])
          (fun l => by
            rw [hmem0N _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              have := l.isLt
              rcases hrng with rfl | rfl <;> (left; simp only [ADDR_QT, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            exact hqt l)
      refine ⟨stD + stB + 3 + stT, t, by omega,
        Steps.of_eq (hst0N.trans hstT) (by omega) (by omega), htpc, ?_,
        fun k => (htq k).trans (hq0N k), hreg0N.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : j + 1 ≤ k.val
        · exact htnodes k hgt
        · have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          constructor
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_lo]
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_hi]
      · refine (hmem0N.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

theorem sigMerkleNode_decodeSig_q (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) :
    (sigMerkleNode (decodeSig raw) j).2.2 =
      ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35,
        Nat.mod_lt _ (by decide)⟩ := by
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes]
  unfold decodeMerkleNode
  by_cases hq0 : j.val < 4
  · rw [dif_pos hq0]; rfl
  rw [dif_neg hq0]
  by_cases hq1 : j.val = 4
  · rw [dif_pos hq1]; rfl
  rw [dif_neg hq1]
  by_cases hq2 : j.val < 14
  · rw [dif_pos hq2]; rfl
  rw [dif_neg hq2]
  by_cases hq3 : j.val = 14
  · rw [dif_pos hq3]; rfl
  rw [dif_neg hq3]
  by_cases hq4 : j.val < 24
  · rw [dif_pos hq4]; rfl
  rw [dif_neg hq4]
  by_cases hq5 : j.val = 24
  · rw [dif_pos hq5]; rfl
  rw [dif_neg hq5]
  by_cases hq6 : j.val < 33
  · rw [dif_pos hq6]; rfl
  rw [dif_neg hq6]
  by_cases hq7 : j.val = 33
  · rw [dif_pos hq7]; rfl
  rw [dif_neg hq7]
  by_cases hq8 : j.val < 40
  · rw [dif_pos hq8]; rfl
  rw [dif_neg hq8]
  rfl

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
