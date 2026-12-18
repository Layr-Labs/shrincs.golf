-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Reconstruct the verifier tables using the PR 998 generator and PR 1010 bounded rows.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk is the fold payload and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfff910; the decoder starts at 0x33e4; the start-up takes 110,789 steps (was 111,761).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
import ShrincsGolfCandidate.Match.Machine.VdpInstall
import ShrincsGolfCandidate.Match.Machine.VdpFold

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

namespace Survive

open NttBoot

set_option maxHeartbeats 2500000

private theorem vdp_at : CodeAt verifyImage VF_PC_boot Vdp.synthCode := by
  have code : bootWords = Vdp.synthCode := by decide +kernel
  rw [← code]
  exact codeAt_boot

private theorem vdp_keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

/-- Recover the old logical verifier data. The compact image has a higher
load address. Below the scratch region, all initial zeroes are preserved. -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 93554 98684 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ RodataAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc, hr, hpk, hmsg, hsig, hro, hzero⟩ := verify_init msg pk sig
  let u := surviveEntry.res.toState s
  have he := symRun_sound surviveEntry codeAt_entry s hpc
    (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have blank : Vdp.Blank u := by
    intro a ha hb
    change s.getMem (W a) = _
    apply hzero
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
  have packet : DataAt (VFold.payload ++ RankBoot.sgCompact) 0xfffaf0 u := by
    intro i hi
    exact hro i hi
  obtain ⟨desc,ranks⟩ := DpBoot.split_data (b := 0xfffb20) packet
    (by rw [VFold.payload_length]) (by rw [VFold.payload_length])
  have schedule := Vdp.schedule vdp_at
  obtain ⟨w,uw,wp,_,fold,decoded⟩ :=
    FoldGen.vf_fold_run schedule.foldGlue schedule.folds u rfl hr desc
      (fun a lo hi => hzero a (by omega) (by unfold diskBase; omega))
  rw [← FoldGen.vf_fold_bytes] at fold
  have fresh : Vdp.Blank w := by
    intro q hq hlt
    have qnat : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    exact (decoded (W q) (.inl (by omega))).trans (blank q hq hlt)
  have packed : DataAt RankBoot.sgCompact 0xfffb20 w := by
    apply Vdp.keep_data ranks _ (by rw [RankBoot.sgCompact_len]; decide)
    intro x lo _
    exact decoded x (.inr (by omega))
  obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩ :=
    Vdp.restore schedule (s := w) wp fresh fold packed
  have hs : MemEqOutside [(0xfe05f0,0x1000000)] s t := by
    intro a ha
    have before : t.getMem a = w.getMem a := frame a ha
    simp at ha
    exact before.trans (decoded a (by omega))
  have eq (a : Word) (h : a.toNat < 0xfe05f0) : t.getMem a = s.getMem a :=
    hs a (by simp [h])
  refine ⟨t,(he.trans uw).trans ht,hentry,hra,hsp,
    ⟨(eq _ (by decide)).trans hpk.1,(eq _ (by decide)).trans hpk.2⟩,?_,?_,?_,?_⟩
  · intro i hi
    have l : (BitVec.ofNat 64 (48+8*i)).toNat < 0xfe05f0 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (eq _ l).trans (hmsg i hi)
  · exact (vdp_keep_sig hs (by simp) (by simp)).trans hsig
  · unfold RodataAt
    rw [DpBoot.original]
    exact data
  · intro a lo hi
    exact (eq a hi).trans (hzero a lo (by unfold diskBase;omega))

end Survive
end ShrincsGolfCandidate.S2769.Machine
