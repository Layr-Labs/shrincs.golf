import ShrincsGolfCandidate.Match.Machine.FtsVerTree

/-! # Lane V1: `bgs_verify`

S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (gd : GoodDigest) (p : ParsedSig) (hro : RodataAt s) (hsig : SigInMem s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 128) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (h3 : s.getReg .x3 = 0x1000#64) :
    SimRun verifyImage s (ftsVerifyM gd p) 27000 (fun t r c =>
      (t.pc = VF_PC_ht_verify ∧ RegsPreserved (.x3 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] s t ∧ t.getReg .x22 = 0x30a0#64 ∧
        t.getReg .x3 = 0x1000#64) ∧
      NodeAt t (t.getReg .x2 + 18446744073709551560#64) r.1 ∧ NodeAt t (t.getReg .x2 + 18446744073709551584#64) r.2 ∧ Cost c 26000 600) := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)), hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; omega⟩
  refine SimRun.conseq (FtsVerP.whole (e := e) rfl hpc hsub rfl h3) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hc⟩ _
  refine ⟨⟨h1, fun x hx => ?_, h4.mono fun a ha rng hr => ?_, h7, h8⟩, h5, h6, hc⟩
  · by_cases hx2 : x = .x2
    · subst hx2; rw [h2]; exact S2795.Machine.VfCommonHelpers.bv_sub_add_cancel_nat (k := 144) (by omega)
    · exact h3 x (by simp only [List.mem_cons, not_or] at hx ⊢; exact ⟨hx.1, hx2, hx.2⟩)
  · have hs := ha (stk s 144) (by simp)
    simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · simp only [stk] at hs
      simp only [e, hn]; omega

end ShrincsGolfCandidate.S2769.Machine
