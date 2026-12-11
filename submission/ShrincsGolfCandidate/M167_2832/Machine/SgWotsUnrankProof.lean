import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

/-!
# `M167_2832` Full `unrank_wots_mitm` Sign Wrapper (`SgWotsUnrankProof.lean`)

Thin wrapper delegating `CODE_unrank_wots_mitm` directly to `VfUnrankWotsProof.unrankWotsMitm_spec`.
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
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

theorem unrankWotsMitM_spec {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 412)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 475)
    (hcum : CumATableAt s)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 26000 ∧ cyc ≤ 25500 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1320)] s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 21 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) := by
  have hdm' : CodeAt image (SG_PC_unrank_wots_mitm - 0x500#64) CODE_divmod_128_64 := hdm
  obtain ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, hdigs, hpad, hs1, hs2, hreg, hmem⟩ :=
    VfUnrankWotsProof.unrankWotsMitm_spec hcode hdm' (by decide) ly rk hly hrk s hpc hro hdpA hdpB hcum
      hsp8 hspLo hspHi ha0 ha1 ha2
  refine ⟨st, cyc, t, hst, by split_ifs at hstLe <;> omega, by split_ifs at hcycLe <;> omega,
    htpc, hreg, ?_, hdigs, hpad, hs1, hs2⟩
  intro a ha
  exact hmem a (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact ha _ List.mem_cons_self)

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
