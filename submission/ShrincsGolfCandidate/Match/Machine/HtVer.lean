import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.Iface

/-! # Lane V2: `ht_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Machine.GpRun

set_option maxRecDepth 8000

/-- `ht_verify` computes layers 0 to 3. On success the last hash answer is at `ADDR_HOUT`, and the ideal result is its public key. -/
theorem htVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (hgp : GpOk GP3 GP4 s) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node)
    (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s authTop)
    (htop : authTop * 2 ^ mBit 3 1 < MERKLE_RADIX) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (h22 : s.getReg .x22 = 0x30a0#64) (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 112000 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), stk s 208] s t) ∧ Cost c 110000 1739 ∧
      match r with
      | none => t.pc = 0x1120#64
      | some pk => t.pc = 0x10fc#64 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) :=
  HtVer.run_spec ⟨hp, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi, hgp⟩ hpc h22 hL hR

theorem root_words (raw : BitVec 256) : (pkRootOf raw).extractLsb' 0 64 = raw.extractLsb' 0 64 ∧ (pkRootOf raw).extractLsb' 64 64 = raw.extractLsb' 64 64 := by
  constructor <;> (unfold pkRootOf; ext i hi; simp [show i < 128 by omega, show 64 + i < 128 by omega])

/-- The interface that the main program uses. -/
theorem htVerify_iface : HtSpec := fun s gd p authTop msg hpc hgp hp htop hro hsig hgd hsl hat hdp hsp hhi h22 hL hR => by
  refine (htVerify_spec s hpc hgp gd p authTop msg hp hro hsig hgd hsl hat htop hdp hsp hhi h22 hL hR).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3⟩ _
  refine ⟨h1, HtVer.costMono h2 le_rfl (by decide), ?_⟩
  rcases r with _ | k
  · exact h3
  · obtain ⟨h4, raw, h5, rfl⟩ := h3
    exact ⟨h4, (by simpa using h5 0 (by decide) : t.getMem 0x1040#64 = raw.extractLsb' 0 64).trans (root_words raw).1.symm, (h5 1 (by decide)).trans (root_words raw).2.symm⟩

end ShrincsGolfCandidate.S2769.Machine
