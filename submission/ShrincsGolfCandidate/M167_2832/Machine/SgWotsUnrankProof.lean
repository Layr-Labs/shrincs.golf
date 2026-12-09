import ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

/-!
# `M167_2832` Sign Stack `CODE_unrank_wots_mitm_SG` Specification (`SgWotsUnrankProof.lean`)

Thin 50-line instantiation of `VfUnrankWotsProof.unrankWotsMitm_core` for `CODE_unrank_wots_mitm_SG`
at `SG_PC_unrank_wots_mitm = 0x1ea8`, bridging `Dp0TableAt` → `Dp0InMem`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

theorem Dp0TableAt.toDp0InMem {s : MachineState} {base : Word} {nh w V : Nat}
    (h : Dp0TableAt s base nh w V) : Dp0InMem s base nh w V :=
  fun k hk => ⟨(h k hk).1, (h k hk).2⟩

private theorem decode_sg_split : decodeInstruction 0x720010ef#32 = some (.base (.JAL .x1 (0x1720#21))) := rfl
private theorem decode_sg_left  : decodeInstruction 0x748010ef#32 = some (.base (.JAL .x1 (0x1748#21))) := rfl
private theorem decode_sg_right : decodeInstruction 0x011010ef#32 = some (.base (.JAL .x1 (0x1810#21))) := rfl
private theorem decode_sg_s1    : decodeInstruction 0x0d1010ef#32 = some (.base (.JAL .x1 (0x18d0#21))) := rfl

theorem unrankWotsMitM_spec {image : Image}
    (hcode  : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm_SG)
    (hdm    : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (hsplit : CodeAt image SG_PC_wots_mitm_split_c2 CODE_wots_mitm_split_c2)
    (hleft  : CodeAt image SG_PC_wots_unrank_left_c2 CODE_wots_unrank_left_c2)
    (hright : CodeAt image SG_PC_wots_unrank_right_c2 CODE_wots_unrank_right_c2)
    (hs1    : CodeAt image SG_PC_wots_s1_idxs CODE_wots_s1_idxs)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm)
    (hro : RodataAt s)
    (hck : CkptAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 397)
    (hdpB : Dp0TableAt s ADDR_DP0_B 10 65 520)
    (_hcum : CumATableAt s)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ CKPT_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ st cyc : Nat, ∃ t : MachineState,
      Steps image s st cyc t ∧
      st ≤ 27000 ∧ cyc ≤ 27000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1320)] s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 20 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) := by
  have ha1' : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by
    rw [ha1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  obtain ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, hdigs, hz21, hs1i0, hs1i1, hpres, hmem⟩ :=
    unrankWotsMitm_core hcode (by decide) (by decide)
      (fun u hu => by
        have hf : fetch image u = some (.base (.JAL .x1 0x1720#21)) := by
          rw [CodeAt.fetch_at hcode 25 _ rfl u hu, decode_sg_split]
        have hst := Steps.of_jal_ra hf
        rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
        simpa only [show BitVec.ofNat 64 (4 * 25) + 4#64 = BitVec.ofNat 64 (4 * 26) from by decide,
                    show SG_PC_unrank_wots_mitm + (BitVec.ofNat 64 (4 * 25) + signExtend21 0x1720#21) = SG_PC_wots_mitm_split_c2 from by decide] using hst)
      rfl rfl (by decide) (by decide)
      (fun u hu => by
        have hf : fetch image u = some (.base (.JAL .x1 0x1748#21)) := by
          rw [CodeAt.fetch_at hcode 129 _ rfl u hu, decode_sg_left]
        have hst := Steps.of_jal_ra hf
        rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
        simpa only [show BitVec.ofNat 64 (4 * 129) + 4#64 = BitVec.ofNat 64 (4 * 130) from by decide,
                    show SG_PC_unrank_wots_mitm + (BitVec.ofNat 64 (4 * 129) + signExtend21 0x1748#21) = SG_PC_wots_unrank_left_c2 from by decide] using hst)
      (fun u hu => by
        have hf : fetch image u = some (.base (.JAL .x1 0x1810#21)) := by
          rw [CodeAt.fetch_at hcode 130 _ rfl u hu, decode_sg_right]
        have hst := Steps.of_jal_ra hf
        rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
        simpa only [show BitVec.ofNat 64 (4 * 130) + 4#64 = BitVec.ofNat 64 (4 * 131) from by decide,
                    show SG_PC_unrank_wots_mitm + (BitVec.ofNat 64 (4 * 130) + signExtend21 0x1810#21) = SG_PC_wots_unrank_right_c2 from by decide] using hst)
      (by decide) (by decide)
      (fun u hu => by
        have hf : fetch image u = some (.base (.JAL .x1 0x18d0#21)) := by
          rw [CodeAt.fetch_at hcode 134 _ rfl u hu, decode_sg_s1]
        have hst := Steps.of_jal_ra hf
        rw [hu, BitVec.add_assoc, BitVec.add_assoc] at hst
        simpa only [show BitVec.ofNat 64 (4 * 134) + 4#64 = BitVec.ofNat 64 (4 * 135) from by decide,
                    show SG_PC_unrank_wots_mitm + (BitVec.ofNat 64 (4 * 134) + signExtend21 0x18d0#21) = SG_PC_wots_s1_idxs from by decide] using hst)
      rfl (by decide) rfl hdm hsplit hleft hright hs1 (by decide)
      ly rk hly hrk s hpc hro hck (Dp0TableAt.toDp0InMem hdpA) (Dp0TableAt.toDp0InMem hdpB) hsp8 hspLo hspHi ha0 ha1' ha2
  refine ⟨st, cyc, t, hst, by split_ifs at hstLe <;> omega, by split_ifs at hcycLe <;> omega,
    htpc, hpres, ?_, hdigs, hz21, hs1i0, hs1i1⟩
  intro a ha
  exact hmem a (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp))

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
