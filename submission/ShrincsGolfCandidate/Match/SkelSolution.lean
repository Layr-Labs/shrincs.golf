import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.UnpackSig
import ShrincsGolfCandidate.Match.Machine.VerifyTopStart
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.HtSignRest
import ShrincsGolfCandidate.Match.Machine.HtSignGate
import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.HtSignCtr
import ShrincsGolfCandidate.Match.Machine.HtSignKeep
import ShrincsGolfCandidate.Match.Machine.HtSignTop3
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.KeygenTop
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain

/-! === Merged from ShrincsGolfCandidate/Match/Machine/Unpack.lean === -/
section
/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) (h31 : s.getReg .x31 = 0x1000000#64) :
    ∃ t k cyc, k ≤ 65900 ∧ cyc ≤ 65900 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0x10f4#64
      | some p => (t.pc = 0x1004#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0xc08, 0xc18), (0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t) ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat - 80 ∧ (s.getReg .x2).toNat - 80 < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc sig hro hsig hsp hhi h31
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 124) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨t8, g8, -, m8, hret⟩ := UnpackU.ret_run hsp hhi _ i7.fr p7
    obtain ⟨k, c, hk, hc, hst⟩ := (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).mono (b := 65900) (by decide)
    have e : MemEqOutside [] t7 t8 := fun a _ => m8 a
    exact ⟨t8, k, c, hk, hc, hst, hret, UnpackU.sig_in_mem (i7.digs.keep le_rfl e (by simp)) (q1.keep le_rfl e (by simp)) (q2.keep e (by simp))
      (fun c hc => by rw [m8, m8]; exact q3 c hc) ((m8 _).trans q4) ((m8 _).trans q5)⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 65900) (by decide)
    exact ⟨t2, k, c, hk, hc, hst, p2⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hro hsig hsp hhi h31 => by
  obtain ⟨t, k, c, hk, hc, hst, h⟩ := unpackSig_spec s hpc sig hro hsig hsp hhi h31
  refine ⟨t, k, c, hk, hc, hst, ?_⟩
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at h
    exact h
  | some p =>
    rw [hd] at h
    obtain ⟨⟨r1, r2, r3⟩, h4⟩ := h
    refine ⟨⟨r1, r2, fun a ha => r3 a fun r hr => ?_⟩, h4⟩
    have h2 : a.toNat < 0x1800 ∨ 0x30a0 ≤ a.toNat := ha (0x1800, 0x30a0) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
    · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
    · exact ha _ (by simp)

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/VerifyTop.lean === -/
section
/-! # Lane V0: the verify program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Cycles besides the compressions: `unpack_sig`, `bgs_verify`, two tables, `ht_verify`, `path_slots`, and 1,500 for the digest routines and the main program. -/
abbrev VF_OWN : Nat := 65900 + 26000 + 42400 + 103000 + 1700 + 800 + 16569
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 551600 := by decide

theorem verify_sim (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  (VerifyTopP.all_run (pk := pk) UN HT pathSlots_spec msg sig).halt (by decide) fun t ok c ⟨⟨h1, h2, h3⟩, h4⟩ _ => by
    refine ⟨h1, h2, ?_, rfl, ?_⟩
    · cases ok <;> simp [h3]
    · simp only [VF_OWN]; omega

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/VerifyDone.lean === -/
section
/-!
# The verify program in any submission of this layout, if `ht_verify` is correct (`HtSpec`)

For all images with `image .verify = verifyImage`. `VerifyOk.lean` puts in the proof of `HtSpec`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- The verify program: exit code, compressions and cycles. -/
theorem verify_run (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim unpack_spec HT msg pk sig

variable {image : Program → Image}

theorem verify_start (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

/-- The run, for every hash. -/
theorem verify_eval (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.cycles ≤ 551600 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_start hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_run HT msg pk sig).eval h
  have hk := Bud.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (compBlocks_map h _ _).symm, (hc.trans ((verify_run HT msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)

/-- Output, compressions, calls and termination. -/
theorem verify_ok_of (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval HT hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

/-- 551,600 = 200 * 2,758. -/
theorem verify_cycles_of (HT : HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551600 :=
  fun h (msg, pk, sig) => (verify_eval HT hv h msg pk sig).2.2.2

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/HtVer.lean === -/
section
/-! # Lane V2: `ht_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `ht_verify` computes layers 0 to 3. On success the last hash answer is at `ADDR_HOUT`, and the ideal result is its public key. -/
theorem htVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node)
    (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s authTop)
    (htop : authTop * 2 ^ mBit 3 1 < MERKLE_RADIX) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (h22 : s.getReg .x22 = 0x30a0#64) (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 105000 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s 208] s t) ∧ Cost c 103000 1731 ∧
      match r with
      | none => t.pc = 0x10f4#64
      | some pk => t.pc = 0x10cc#64 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) :=
  HtVer.run_spec ⟨hp, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi⟩ hpc h22 hL hR

theorem root_words (raw : BitVec 256) : (pkRootOf raw).extractLsb' 0 64 = raw.extractLsb' 0 64 ∧ (pkRootOf raw).extractLsb' 64 64 = raw.extractLsb' 64 64 := by
  constructor <;> (unfold pkRootOf; ext i hi; simp [show i < 128 by omega, show 64 + i < 128 by omega])

/-- The interface that the main program uses. -/
theorem htVerify_iface : HtSpec := fun s gd p authTop msg hpc hp htop hro hsig hgd hsl hat hdp hsp hhi h22 hL hR => by
  refine (htVerify_spec s hpc gd p authTop msg hp hro hsig hgd hsl hat htop hdp hsp hhi h22 hL hR).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3⟩ _
  refine ⟨h1, HtVer.costMono h2 le_rfl (by decide), ?_⟩
  rcases r with _ | k
  · exact h3
  · obtain ⟨h4, raw, h5, rfl⟩ := h3
    exact ⟨h4, (by simpa using h5 0 (by decide) : t.getMem 0x1040#64 = raw.extractLsb' 0 64).trans (root_words raw).1.symm, (h5 1 (by decide)).trans (root_words raw).2.symm⟩

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/VerifyOk.lean === -/
section
/-!
# The verify program in any submission of this layout

`verify_ok` and `verify_cycles` for all images with `image .verify = verifyImage`. The statement of `verify_ok` unfolds to `ProgOk .verify`
(`SkelSolution.lean`) and to `ProgOkS S layout69 image .verify` (`TopP.lean`), because the ideal verifier does not depend on the tree search.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Program → Image}

/-- Output, compressions, calls and termination. -/
theorem verify_ok (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT :=
  verify_ok_of htVerify_iface hv h input

/-- 551,600 = 200 * 2,758. -/
theorem verify_cycles (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551600 := verify_cycles_of htVerify_iface hv

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/HtSign.lean === -/
section
/-! # `ht_sign`, with the round of a tree as the only hypothesis -/

namespace ShrincsGolfCandidate.S2769.Machine

theorem htSign_spec (hT : HtS.TreeRSpec) : HtSignSpec := HtS.sign_of HtS.entrySpec HtS.exitSpec HtS.sib_spec HtS.sib0_spec HtS.ag0_spec hT HtS.keep_run HtS.top_spec

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/SignAll.lean === -/
section
/-! # The sign program from the top tree, the search routine and the round of a tree (`SignAll.lean`)

2,760: `hs_pre0` (`Pre0P.pre0_spec`) runs `bgs_sign` (`FtsSignP.bgsSign_spec`, from `MsUFSpec`, `Sr.UO.msUF`). `hMs` is the statement of the search routine of
the earlier entries; the joint search of 2,760 is `msUF`, so `hMs` is not used. -/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

theorem sign_all (hT3 : HtTreeSpec3 signImage SG_PC_ht_tree) (_hMs : MsSpec3 signImage SG_PC_ms_search) (hT : HtS.TreeRSpec) : ProgOkP layout69 images69 .sign :=
  sign_ok hT3 (Pre0P.pre0_spec (FtsSignP.bgsSign_spec Sr.UO.msUF FtsOwn.buildOwner_spec)) (htSign_spec hT) PackP.packSig

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/Machine/KeygenTopOk.lean === -/
section
/-! # `ProgOkP` for keygen -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud

/-- **The key generator is correct.** -/
theorem keygen_ok : ProgOkP layout69 images69 .keygen := keygen_ok_of (htTree_specCK treeAt_KG treePK_KG (cl := msKGX) (by decide) Sr.TopE.ms_spec_keygen)

end ShrincsGolfCandidate.S2769.Machine

end

/-! === Merged from ShrincsGolfCandidate/Match/SkelSolution.lean === -/
section
/-!
# The certificate at 2,762 bytes from the proofs of the programs (`SkelSolution.lean`)

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpec` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

/-- The certificate, given `MsUSpec` (the joint search of the trees below the top). -/
theorem certificate_of_open (hU : MsUSpec) : ShrincsGolf.Certificate submission69 551600 :=
  certificateP admission69
    (fun
      | .keygen => keygen_ok
      | .sign => sign_all (htTree_spec treeAt_SG treeP_SG treeX_SG rfl Sr.TopE.ms_spec_sign) Sr.TopE.ms_spec_sign (HtS.TR.tree_round (htTreeU_spec hU))
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

theorem signature_bytes : submission69.sizes.signature = 2758 := rfl

end ShrincsGolfCandidate.S2769.Draft

end
