import ShrincsGolf
import ShrincsGolfCandidate.Match.WinTable
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolfCandidate.Match.TopP
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.Machine.VerifyTopStart
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.Machine.UnpackSig
import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.KeygenTop
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSignRest
import ShrincsGolfCandidate.Match.Machine.HtSignGate
import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.HtSignKeep
import ShrincsGolfCandidate.Match.Machine.HtSignTop3
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.VmBoot
import ShrincsGolfCandidate.Match.Machine.VmSignExec
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.TreeAllRun
import ShrincsGolfCandidate.Match.Machine.Hash


section -- folded ShrincsGolfCandidate.Match.Machine.TreeAll
/-! # Lane T2: `ht_tree` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

/-- `ht_tree` for the top tree (cold VM): all its leaves and matched nodes. -/
theorem htTree_specCold {E : TreeEnt} (hT : TreeAt hybridSignImage E) (hP : TreePro E) (hX : TreeEpi E)
    (hco_lt : (E.field + FIELD_coefs).toNat < SG_PC_COLD_BASE.toNat) (hlf_lt : E.leaf_in.toNat < SG_PC_COLD_BASE.toNat) (hms_lt : E.ms_search.toNat < SG_PC_COLD_BASE.toNat)
    (hMs : MsSpec3 hybridSignImage E.ms_search) :
    HtTreeSpec3Cold E.tree_in := by
  intro s seed l tree pre opn ds heap m tab hpc hgp hl3 htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hpre hopn hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hpre : ∀ p, pre = some p → p.lf < htN l ∧ InLeaf l p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs := fun p hp =>
    let ⟨a, b, c, d⟩ := hpre p hp
    ⟨a, b, c, d.pos, d.len, fun x hx => lt_of_lt_of_le (d.lt x hx) (by norm_num [P_F, S2795.P_F]), d.mem, d.last⟩
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TreeCtx s F l tree heap.toNat m.toNat (optR (pre.map Pre.lf)) (optR opn) seed pre opn ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hpre, hopn, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · cases pre with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
      | some p =>
        have hp := (hpre p rfl).1
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases pre with
      | none =>
        refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (optR (Option.map Pre.lf none) >>> 2).toNat = 4611686018427387903 from rfl] at this
        omega
      | some p =>
        have hp := (hpre p rfl).1
        have e : optR (Option.map Pre.lf (some p)) >>> 2 = BitVec.ofNat 64 (p.lf / 4) := TreeT.shr_ofNat p.lf 2 (by omega)
        rw [e]
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases opn with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
      | some lf =>
        have hp := (hopn lf rfl).1
        refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
        by_contra hne
        exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.tree_run hT hP hX hco_lt hlf_lt hms_lt hMs C (by omega) htr hpc hgp hx2 htab ht8 (by omega) hthi ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  rw [hHe] at h2
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine
end -- folded ShrincsGolfCandidate.Match.Machine.TreeAll

section -- ShrincsGolfCandidate.Match.SearchP6
/-!
# What the certificate needs of the program's searches (`SearchP6.lean`)

`searchP_ref`, `searchP_ok`, `searchP_like`; `searchP_sign`, `searchP_key`: the two budgets of the programs (`searchP` and `againU fullUP`). `certificateP`: the certificate from the programs.
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery)
open ShrincsGolfCandidate.S2795.Budgets (V zSign RCache OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open ShrincsGolfCandidate.S2769.Top (SearchRef)
open ShrincsGolfCandidate.S2769.Bud (signIdealS keygenIdealS againU)
open ShrincsGolfCandidate.S2769.BudU (LinkS V_keygenS V_sign_again)
open ShrincsGolfCandidate.S2769.BudU.Prog (only_fillP only_nextP only_batchP)
open ShrincsGolfCandidate.Match (Mo errG)

theorem only_searchP {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) : ∀ t k, OnlyQueries P (searchP c t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b n tl tr, k => by
    refine onlyQueries_bind (only_fillP (only_nextP hc tl _ _) (only_nextP hc tr _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_pure _ _

/-! ### Blocks -/

theorem blocks_searchP {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) = (asked h (searchP c t k)).length := by
  have e : ∀ q ∈ asked h (searchP c t k), q.blocks = 1 := fun q hq => by
    have hq := (searchP_mem h c t k q).1 hq
    cases t with
    | tip r => cases hq
    | join b n tl tr =>
      obtain ⟨La, Lb, p, f1, f2, _⟩ := search2_log h c b n tl tr k
      rcases List.mem_append.1 (p.mem_iff.1 hq) with hq | hq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f1.at _ _ _ hq; exact h1 ..
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f2.at _ _ _ hq; exact h1 ..
  rw [compBlocks_asked, List.map_congr_left e]; simp

theorem blocks_searchP_le {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) ≤ t.hard := by
  rw [blocks_searchP h1]; exact searchP_calls h c t k

/-! ### The hypotheses of the certificate -/

theorem searchP_ref : SearchRef searchP := ⟨fun h c t k _ => searchP_eq h c t k, fun h c t k _ q hq => (searchP_mem h c t k q).2 hq⟩

theorem searchP_ok : LinkS searchP where
  only hc := only_searchP hc
  hard h _ _ _ _ := blocks_searchP_le (one_fts' _ _) h _ _

theorem searchP_like : Like searchP where
  good h c t k h1 _ _ w g := by rw [blocks_searchP h1, blocks_search2 c h1, (searchP_good h c t k w g).length_eq]
  hard h c t k h1 _ _ _ := blocks_searchP_le h1 h t k

/-- **Signing budget of the program.** -/
theorem searchP_sign (sk : SecretKey) (msg : Message) : V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 := V_sign_again searchP_ok searchP_like sk msg
/-- **Keygen budget of the program.** -/
theorem searchP_key (sk : SecretKey) : V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16 := V_keygenS searchP_like sk

/-- **The certificate**, from the three programs. -/
theorem certificateP (hW : KeyW.Security.WinBill94) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (hadm : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).Admission) (hok : ∀ p, Top.ProgOkP layout image p)
    (hcyc : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).VerificationCycles C) (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (ShrincsGolfCandidate.S2769.Top.sub69 layout image) C :=
  Top.certificate_of_programs hW searchP_ref Top.again_ref searchP_sign searchP_key hadm hok hcyc hclim

/-- The bound of `V_search2_le`. -/
theorem V_searchP_le (c : Ctx) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchP c t k) c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) :=
  V_like_le c _ ht hc hf hw hb h1 (fun h => searchP_like.good h c t k h1 hc hf hw) (fun h => searchP_like.hard h c t k h1 hc hf hw) h0 z hz

end ShrincsGolfCandidate.S2769.SearchP
end -- ShrincsGolfCandidate.Match.SearchP6

section -- ShrincsGolfCandidate.Match.Machine.Unpack
/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hctr0 : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t k cyc, k ≤ 47243 ∧ cyc ≤ 47243 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t) ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 hctr0 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 100) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨k, c, hk, hc, hst⟩ :=
      ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono (b := 47243) (by decide)
    obtain ⟨regs, frame⟩ := UnpackU.unpack_frame hgp htp i7.fr
    exact ⟨t7, k, c, hk, hc, hst, ⟨p7, regs, frame⟩, UnpackU.sig_in_mem i7.digs q1 q2 q3 q4 q5⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 47243) (by decide)
    exact ⟨t2, k, c, hk, hc, hst, p2⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hgp htp hro hsig hctr0 hsp hhi => by
  obtain ⟨t, k, c, hk, hc, hst, h⟩ := unpackSig_spec s hpc hgp htp sig hro hsig hctr0 hsp hhi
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
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
    · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
    · exact ha _ (by simp)

end ShrincsGolfCandidate.S2769.Machine
end -- ShrincsGolfCandidate.Match.Machine.Unpack

/-!
# The certificate at 2,757 bytes from the proofs of the programs (`SkelSolution.lean`)

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpec` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- Cycles besides the compressions: `unpack_sig`, `bgs_verify`, two tables, `ht_verify`, `path_slots`, and the digest routines and main program. -/
abbrev VF_OWN : Nat := 47243 + 28400 + 56820 + 105472 + 1340 + 1000 + 13737
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 551400 := by decide

theorem verify_sim (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  VerifyTopP.finish (VerifyTopP.all_run (pk := pk) UN HT pathSlots_spec msg sig) (by decide) fun t ok c ⟨hd, h4⟩ _ => by
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
    · refine .inl ⟨h1, h2, ?_, rfl, ?_⟩
      · cases ok <;> simp_all
      · simp only [VF_OWN]; omega
    · refine .inr ⟨h1, rfl, rfl, ?_⟩
      simp only [VF_OWN]; omega

theorem htVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node)
    (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s authTop)
    (htop : authTop * 2 ^ mBit 3 1 < MERKLE_RADIX) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat + 144 ≤ RO_R0)
    (hL : NodeRegs s .x12 .x13 .x14 msg.1) (hR : NodeRegs s .x15 .x16 .x17 msg.2)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 108610 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144), stk s 208] s t) ∧ Cost c 105472 1733 ∧
      match r with
      | none => t.pc = 0xffc#64
      | some pk => t.pc = VF_PC_vf_start + 200#64 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) :=
  HtVer.run_spec ⟨hp, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi⟩ hpc hgp htp hL hR hx22 hhi1 hhi2

theorem root_words (raw : BitVec 256) : (pkRootOf raw).extractLsb' 0 64 = raw.extractLsb' 0 64 ∧ (pkRootOf raw).extractLsb' 64 64 = raw.extractLsb' 64 64 := by
  constructor <;> (unfold pkRootOf; ext i hi; simp [show i < 128 by omega, show 64 + i < 128 by omega])

theorem htVerify_iface : HtSpec := fun s gd p authTop msg hpc hgp htp hp htop hro hsig hgd hsl hat hdp hsp hhi hL hR hx22 hhi1 hhi2 => by
  refine (htVerify_spec s hpc hgp htp gd p authTop msg hp hro hsig hgd hsl hat htop hdp hsp hhi hL hR hx22 hhi1 hhi2).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3⟩ _
  refine ⟨h1, HtVer.costMono h2 le_rfl (by decide), ?_⟩
  rcases r with _ | k
  · exact h3
  · obtain ⟨h4, raw, h5, rfl⟩ := h3
    exact ⟨h4, (by simpa using h5 0 (by decide) : t.getMem 0x1040#64 = raw.extractLsb' 0 64).trans (root_words raw).1.symm, (h5 1 (by decide)).trans (root_words raw).2.symm⟩

theorem verify_run (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim unpack_spec HT msg pk sig

section
variable {image : Program → Image}

theorem verify_start (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

theorem verify_eval (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.cycles ≤ 551400 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_start hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_run HT msg pk sig).eval h
  have hk := Bud.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map h _ _).symm, (hc.trans ((verify_run HT msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)

/-- Every direct verification run uses at most 2,261 compressions. -/
theorem verify_compressions_of (HT : HtSpec) (hv : image .verify = verifyImage)
    (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))).compressions ≤ 2261 := by
  rw [(verify_eval HT hv h msg pk sig).2.1, ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map]
  exact Bud.compBlocks_verifyIdeal_le h pk msg sig

theorem verify_ok_of (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval HT hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

theorem verify_cycles_of (HT : HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 :=
  fun h (msg, pk, sig) => (verify_eval HT hv h msg pk sig).2.2.2

theorem verify_ok (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT :=
  verify_ok_of htVerify_iface hv h input

theorem verify_cycles (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 := verify_cycles_of htVerify_iface hv
end

theorem keygen_ok : ProgOkP layout69 images69 .keygen := keygen_ok_of

/-! ### Hybrid sign cold-call stub wrappers (`VmSg.emulate_cold_call` / `emulate_cold_steps`) -/

private theorem safe_slotA {k : Nat} (hk : k < 200) : (BitVec.ofNat 64 (slotA k)).toNat + 24 ≤ VmSafe.VM_LO := by
  unfold slotA VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem safe_mnodeA {k : Nat} (hk : k < 64) : (BitVec.ofNat 64 (mnodeA k)).toNat + 24 ≤ VmSafe.VM_LO := by
  unfold mnodeA VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem safe_nodeAt {s t : MachineState} {a : Word} {nd : Node}
    (ha : a.toNat + 24 ≤ VmSafe.VM_LO)
    (he : ∀ x : Word, VmSafe.SafeWord x → t.getMem x = s.getMem x)
    (h : NodeAt s a nd) : NodeAt t a nd := by
  have e : ∀ k ≤ 16, t.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk =>
    he _ (Or.inl (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VmSafe.VM_LO at ha ⊢; omega))
  exact ⟨(he a (Or.inl (by unfold VmSafe.VM_LO at ha ⊢; omega))).trans h.1,
    (e 8 (by decide)).trans h.2.1, (e 16 (by decide)).trans h.2.2⟩

private theorem readBuffer_eq_of_safe {s t : MachineState} {addr n : Nat}
    (hbd : addr + n < VmSafe.VM_LO)
    (he : ∀ a : Word, VmSafe.SafeWord a → t.getMem a = s.getMem a) :
    readBuffer t addr n = readBuffer s addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  simp only [MachineState.getByte]
  have hsafe : VmSafe.SafeWord (alignToDword (BitVec.ofNat 64 (addr + i))) := by
    left
    have h1 : (BitVec.ofNat 64 (addr + i)).toNat = addr + i := bv_ofNat_toNat_of_lt (by unfold VmSafe.VM_LO at hbd; omega)
    have h2 : (alignToDword (BitVec.ofNat 64 (addr + i))).toNat ≤ (BitVec.ofNat 64 (addr + i)).toNat := by
      unfold alignToDword; rw [BitVec.toNat_and]; exact Nat.and_le_left
    omega
  rw [he _ hsafe]

theorem htTree3_stub : HtTreeSpec3 hybridSignImage SG_STUB_SG_ht_tree := by
  have hcold := htTree_specCold treeAt_SG treeP_SG treeX_SG (by decide) (by decide) (by decide) Sr.TopE.ms_spec_sign
  intro s seed l tree pre opn ds heap m tab hpc hgp hl3 htr huops hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hpre hopn hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 161).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 161 hr
  have hrun := hcold (VmSg.guestOnEnter s 161) seed l tree pre opn ds heap m tab rfl ((hg_in (by decide)).trans hgp) hl3 htr
    hheap hm hm8 (by rw [hg_in (by decide)]; exact hmlo) hmhi htab ht8 (by rw [hg_in (by decide)]; exact htlo) hthi hseed
    (fun p hp => let ⟨a, b, c, d⟩ := hpre p hp; ⟨a, b, c, ⟨d.pos, d.len, d.lt, d.mem, d.last⟩⟩) hopn hds
    ⟨by rw [hg_in (by decide)]; exact hsp.1, by rw [hg_in (by decide)]; exact hsp.2.1, by rw [hg_in (by decide)]; exact hsp.2.2⟩
    ((hg_in (by decide)).trans ha0) ((hg_in (by decide)).trans ha1) ((hg_in (by decide)).trans ha2) ((hg_in (by decide)).trans ha3)
    ((hg_in (by decide)).trans ha4) ((hg_in (by decide)).trans ha5) ((hg_in (by decide)).trans ha6)
  have hrun' := hrun.conseq le_rfl (fun g' r c hpost _ =>
    And.intro (hpost.1.1.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)) hpost)
  have hemu := VmSg.emulate_cold_call VmSg.sgStubOk_ht_tree (by decide) hpc huops hrun'
  have hbd : trCyc l + msCyc l + trBl l - 100 + 51 ≤ trCyc l + msCyc l + trBl l := by
    subst hl3; unfold trCyc msCyc trBl; decide
  refine hemu.conseq hbd ?_
  rintro h_end r c ⟨g', c', ⟨⟨_, hreg, hmem⟩, ⟨hc1, hc2⟩, hlv, hmids, htop⟩, hst_le, hcy_le, hbl_eq, _, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ _
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm hreg hmem
  have hsp_eq : stk (VmSg.guestOnEnter s 161) 272 = stk s 272 := by unfold stk; rw [hg_in (by decide)]
  rw [hsp_eq] at hret
  have hheap_hi : heap.toNat + 32 * 1024 ≤ VmSafe.VM_LO := by
    rcases hheap with rfl | rfl <;> decide
  have hheap_eq : ∀ a : Word, heap.toNat ≤ a.toNat → a.toNat < heap.toNat + 32 * 1024 → h_end.getMem a = g'.getMem a :=
    fun a _ h2 => he_safe a (Or.inl (by omega))
  refine ⟨by simpa [List.cons_append, List.nil_append] using hret,
    ⟨by subst hl3; rw [hbl_eq]; have hcm : 100 ≤ trCyc 3 + msCyc 3 := by decide
        exact Nat.le_trans hcy_le (by omega), by rw [hbl_eq]; exact hc2⟩,
    ?_, ?_, ?_⟩
  · refine ⟨hlv.len, hlv.lt, fun lf hlf => ?_⟩
    have hlf_bd : 2 ^ (htHeight l - shallow l lf) + leafIdx l lf < 1023 := by
      subst hl3; unfold shallow leafIdx; rw [show htDeep 3 = 312 from rfl, show htHeight 3 = 9 from rfl]
      have : lf < 412 := hlf
      split_ifs <;> norm_num <;> omega
    exact safe_nodeAt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VmSafe.VM_LO at hheap_hi ⊢; omega) he_safe (hlv.mem lf hlf)
  · intro lf hop c hc
    have hcl : 1 + htChainOff l + c < 200 := by
      subst hl3
      have h1 : htL 3 ≤ 32 := by decide
      have h2 : htChainOff 3 ≤ 150 := by decide
      omega
    exact safe_nodeAt (safe_slotA hcl) he_safe (hmids lf hop c hc)
  · cases hrt : r.top with
    | none => rw [hrt] at htop; exact (he_in .x10 (by decide)).trans htop
    | some p =>
      rw [hrt] at htop
      refine ⟨(he_in .x10 (by decide)).trans htop.1, ?_⟩
      subst hl3
      obtain ⟨b, n, x, y, e, hx, hy⟩ := SgTop.shape3
      have hf := htop.2.fit
      have hhe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine ⟨hf, ?_, ?_⟩ <;> rw [e] at hf
      · have h1 := SgTop.VTAt.frame (H := heap.toNat) (N := 1024) (by unfold VmSafe.VM_LO at hheap_hi; omega) hheap_eq x _ 2 7 hf.1 hx (by decide) (by rw [hhe]; exact htop.2.left)
        rwa [hhe] at h1
      · have h1 := SgTop.VTAt.frame (H := heap.toNat) (N := 1024) (by unfold VmSafe.VM_LO at hheap_hi; omega) hheap_eq y _ 3 7 hf.2 hy (by decide) (by rw [hhe]; exact htop.2.right)
        rwa [hhe] at h1

theorem buildDp_stub : SgTop.BuildDpSpec := by
  intro s l hl D hD hpc huops hz ha0 ha1 ha2
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 350).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 350 hr
  obtain ⟨g', k, cyc, hk, hcyc, hst, ⟨hgpc, hreg, hmem⟩, hdp, hx11⟩ :=
    WDp.build_run_safe (VmHybrid.codeAt_cold codeAt_SG_build_dp0_only) (VmSg.guestOnEnter s 350) rfl l hl hz
      ((hg_in (by decide)).trans ha0) ((hg_in (by decide)).trans ha1) ((hg_in (by decide)).trans ha2) D hD
  have hgpc' : g'.pc = SG_PC_VM_EXIT := hgpc.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)
  obtain ⟨h_end, kt, ct, hkt, hct, st_end, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ :=
    VmSg.emulate_cold_steps VmSg.sgStubOk_build_dp0 (by decide) hpc huops hst hgpc'
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm (hreg.mono (by decide)) hmem
  refine ⟨h_end, kt, ct, by omega, by omega, st_end, by simpa using hret, ?_, (he_in .x11 (by decide)).trans hx11⟩
  intro kk hkk x hx
  have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
  have h2 : htV l ≤ 445 := by interval_cases l <;> decide
  exact (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hdp kk hkk x hx)

theorem decodeHmsg_stub : SgTop.DecodeHmsgSpec := by
  intro s ans gd carry hpc hgp htp huops hout hmt hgd ha2 ha3
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 250).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 250 hr
  obtain ⟨g', k, cyc, hk, hcyc, hst, ⟨hgpc, hreg, hmem⟩, hdg⟩ :=
    decodeHmsgFields_spec_safe (VmHybrid.codeAt_cold codeAt_SG_decode_hmsg_fields) (VmSg.guestOnEnter s 250) rfl
      ((hg_in (by decide)).trans hgp) ((hg_in (by decide)).trans htp) ans gd carry hout ⟨hmt.r0, hmt.r1, hmt.r14, hmt.mid⟩ hgd
      ((hg_in (by decide)).trans ha2) ((hg_in (by decide)).trans ha3)
  have hgpc' : g'.pc = SG_PC_VM_EXIT := hgpc.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)
  obtain ⟨h_end, kt, ct, hkt, hct, st_end, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ :=
    VmSg.emulate_cold_steps VmSg.sgStubOk_decode_hmsg (by decide) hpc huops hst hgpc'
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm (hreg.mono (by decide)) hmem
  have hdg' : CodeW.Dig.M.DigestInMem h_end (goodEquiv60 gd) :=
    ⟨(he_safe _ (Or.inl (by unfold VmSafe.VM_LO; decide))).trans hdg.pos,
      fun l hl => (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hdg.leaf l hl),
      (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; decide))).trans hdg.own0,
      (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; decide))).trans hdg.uLog,
      fun r hr => (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hdg.leaves r hr),
      fun r hr => (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hdg.owners r hr),
      fun r => (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; have := r.isLt; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hdg.words r)⟩
  exact ⟨h_end, kt, ct, by omega, by omega, st_end, hret, hdg'⟩

theorem pre0_stub : Pre0Spec := by
  have hcold := Pre0P.pre0_spec (FtsSignP.bgsSign_spec Sr.UO.msUF FtsOwn.buildOwner_spec)
  intro s seed t3 gd hpc hgp htp huops hro htb hdg hsd hdp hsp hhs
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 871).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 871 hr
  have hrun := hcold (VmSg.guestOnEnter s 871) seed t3 gd rfl ((hg_in (by decide)).trans hgp) ((hg_in (by decide)).trans htp)
    hro htb (hdg.frame fun _ _ => rfl) hsd hdp
    ⟨by rw [hg_in (by decide)]; exact hsp.1, by rw [hg_in (by decide)]; exact hsp.2.1, by rw [hg_in (by decide)]; exact hsp.2.2⟩
    (by rw [hg_in (by decide)]; exact hhs)
  have hrun' := hrun.conseq le_rfl (fun g' r c hpost _ =>
    And.intro (hpost.1.1.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)) hpost)
  have hemu := VmSg.emulate_cold_call VmSg.sgStubOk_hs_pre0 (by decide) hpc huops hrun'
  have hbd : PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4 + (PRE_BL + BG_BL) - 100 + 51 ≤
      PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4 + (PRE_BL + BG_BL) := by
    unfold PRE_CYC msCyc PC mTop PRE_BL BG_BL; decide
  refine hemu.conseq hbd ?_
  rintro h_end r c ⟨g', c', ⟨⟨_, hreg, hmem⟩, ⟨hc1, hc2⟩, hlf, hin, hN, hC, hof⟩, hst_le, hcy_le, hbl_eq, _, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ _
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm hreg hmem
  have hsp_eq : stk (VmSg.guestOnEnter s 871) 384 = stk s 384 := by unfold stk; rw [hg_in (by decide)]
  rw [hsp_eq] at hret
  refine ⟨by simpa [List.cons_append, List.nil_append] using hret,
    ⟨by rw [hbl_eq]; have hcm : 100 ≤ PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4 := by decide
        exact Nat.le_trans hcy_le (by omega), by rw [hbl_eq]; exact hc2⟩,
    hlf, hin, safe_nodeAt (by unfold ADDR_AUTH0 VmSafe.VM_LO; decide) he_safe hN, ?_, ?_⟩
  · refine ⟨hC.pos, hC.len, hC.lt, fun i hi => ?_, (he_safe _ (Or.inl (by unfold VmSafe.VM_LO; decide))).trans hC.last⟩
    have hil : i < 12 := by have := hC.len; omega
    exact safe_nodeAt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VmSafe.VM_LO; omega) he_safe (hC.mem i hi)
  · cases h2 : r.2 with
    | none => rw [h2] at hof; exact (he_in .x16 (by decide)).trans hof
    | some fd =>
      rw [h2] at hof
      obtain ⟨x16, nL, nR, fm, wd, iL, iR⟩ := hof
      refine ⟨(he_in .x16 (by decide)).trans x16,
        ⟨(he_in .x10 (by decide)).trans nL.1, (he_in .x11 (by decide)).trans nL.2.1, (he_in .x12 (by decide)).trans nL.2.2⟩,
        ⟨(he_in .x13 (by decide)).trans nR.1, (he_in .x14 (by decide)).trans nR.2.1, (he_in .x15 (by decide)).trans nR.2.2⟩,
        ⟨safe_nodeAt (safe_slotA (by decide)) he_safe fm.guard,
         fun i hi => safe_nodeAt (safe_slotA (by omega)) he_safe (fm.edges i hi),
         fun k hk => safe_nodeAt (safe_mnodeA (by have := (SgTop.uLog_le gd.pos).2; omega)) he_safe (fm.path k hk),
         (he_safe _ (Or.inl (by unfold ADDR_SMALL_DIGS VmSafe.VM_LO; decide))).trans fm.nonce⟩,
        fun i hi => by
          have h0 : htL 0 ≤ 32 := by decide
          have hi32 : i < 32 := by omega
          exact (he_safe _ (Or.inl (by unfold ADDR_WOTS_DIGS VmSafe.VM_LO; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans (wd i hi),
        iL, iR⟩

theorem htSign_stub (hT : HtS.TreeRSpec) : HtSignSpec := by
  have hcold := HtS.sign_of HtS.entrySpec HtS.exitSpec HtS.sib_spec HtS.sib0_spec HtS.ag0_spec hT HtS.keep_run HtS.top_spec
  intro s seed t3 gd s0 d0 msg hpc hgp htp huops hro htb hdg hsd hlv hdp hsp hhs hlf hin hN hC hwd hd0 nL nR iL iR
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 518).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 518 hr
  have hrun := hcold (VmSg.guestOnEnter s 518) seed t3 gd s0 d0 msg rfl ((hg_in (by decide)).trans hgp) ((hg_in (by decide)).trans htp)
    hro htb (hdg.frame fun _ _ => rfl) hsd (hlv.frame fun _ _ => rfl) hdp
    ⟨by rw [hg_in (by decide)]; exact hsp.1, by rw [hg_in (by decide)]; exact hsp.2.1, by rw [hg_in (by decide)]; exact hsp.2.2⟩
    (by rw [hg_in (by decide)]; exact hhs) hlf hin hN ⟨hC.pos, hC.len, hC.lt, hC.mem, hC.last⟩ hwd hd0
    ⟨(hg_in (by decide)).trans nL.1, (hg_in (by decide)).trans nL.2.1, (hg_in (by decide)).trans nL.2.2⟩
    ⟨(hg_in (by decide)).trans nR.1, (hg_in (by decide)).trans nR.2.1, (hg_in (by decide)).trans nR.2.2⟩ iL iR
  have hrun' := hrun.conseq le_rfl (fun g' r c hpost _ =>
    And.intro (hpost.1.1.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)) hpost)
  have hemu := VmSg.emulate_cold_call VmSg.sgStubOk_ht_sign (by decide) hpc huops hrun'
  have hbd : HS_CYC + HS_BL - 100 + 51 ≤ HS_CYC + HS_BL := by unfold HS_CYC HS_OWN msCyc HS_BL; decide
  refine hemu.conseq hbd ?_
  rintro h_end r c ⟨g', c', ⟨⟨_, hreg, hmem⟩, ⟨hc1, hc2⟩, hr⟩, hst_le, hcy_le, hbl_eq, _, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ _
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm hreg hmem
  have hsp_eq : stk (VmSg.guestOnEnter s 518) 528 = stk s 528 := by unfold stk; rw [hg_in (by decide)]
  rw [hsp_eq] at hret
  refine ⟨by simpa [List.cons_append, List.nil_append] using hret,
    ⟨by rw [hbl_eq]; have hcm : 100 ≤ HS_CYC := by decide
        exact Nat.le_trans hcy_le (by omega), by rw [hbl_eq]; exact hc2⟩, ?_⟩
  cases r with
  | inl k => exact ⟨hr.1, (he_in .x10 (by decide)).trans hr.2⟩
  | inr os =>
    obtain ⟨h10, hlen, hL⟩ := hr
    refine ⟨(he_in .x10 (by decide)).trans h10, hlen, fun l hl => ?_⟩
    have hLl := hL l hl
    have hl_off : htChainOff l + htL l ≤ 133 := by interval_cases l <;> decide
    have hpl : laySlot gd.pos l + (pathLen l (gd.pos.leafAt l) - 1) ≤ 37 := (HtS.pos_nums gd.pos hl).2.2.2.2.1
    exact ⟨(he_safe _ (Or.inl (by unfold ADDR_CTRS VmSafe.VM_LO; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hLl.ctr,
      (he_safe _ (Or.inl (by unfold ADDR_SMALL_DIGS VmSafe.VM_LO; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hLl.nonce,
      ⟨(he_safe _ (Or.inl (by unfold ADDR_CARRY VmSafe.VM_LO; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hLl.rem.1,
       (he_safe _ (Or.inl (by unfold ADDR_CARRY VmSafe.VM_LO; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hLl.rem.2⟩,
      fun cc hcc => safe_nodeAt (safe_slotA (by omega)) he_safe (hLl.chains cc hcc),
      fun jj hjj => safe_nodeAt (safe_mnodeA (by omega)) he_safe (hLl.path jj hjj)⟩

theorem pack_stub : PackSpec := by
  intro s p nds gd hpc hgp htp huops hp hmk hhi hstr hro hsig hdg hsp hhs
  have hg_in : ∀ {r : Reg}, r ∈ [.x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16] →
      (VmSg.guestOnEnter s 683).getReg r = s.getReg r := fun hr => VmSg.guestOnEnter_getReg_in s 683 hr
  obtain ⟨g', k, cyc, hk, hcyc, hst, ⟨hgpc, hreg, hmem⟩, hrb⟩ :=
    PackP.packSigCold (VmSg.guestOnEnter s 683) p nds gd rfl ((hg_in (by decide)).trans hgp) ((hg_in (by decide)).trans htp)
      hp hmk hhi hstr hro ⟨hsig.r0, hsig.r1, hsig.ctr, hsig.top, hsig.carried, hsig.chains, hsig.nonce, hsig.nodes⟩ (hdg.frame fun _ _ => rfl)
      ⟨by rw [hg_in (by decide)]; exact hsp.1, by rw [hg_in (by decide)]; exact hsp.2.1, by rw [hg_in (by decide)]; exact hsp.2.2⟩
      (by rw [hg_in (by decide)]; exact hhs)
  have hgpc' : g'.pc = SG_PC_VM_EXIT := hgpc.trans (show SG_PC_VM_EXIT &&& ~~~1#64 = SG_PC_VM_EXIT by decide)
  obtain ⟨h_end, kt, ct, hkt, hct, st_end, he_pc, he_x2, he_x3, he_x4, he_in, he_sv, he_safe, he_vm⟩ :=
    VmSg.emulate_cold_steps VmSg.sgStubOk_pack_sig (by decide) hpc huops hst hgpc'
  have hret := VmSg.cold_call_ret he_pc he_x2 he_x3 he_x4 he_sv he_safe he_vm hreg hmem
  have hsp_eq : stk (VmSg.guestOnEnter s 683) 80 = stk s 80 := by unfold stk; rw [hg_in (by decide)]
  rw [hsp_eq] at hret
  have hrb_eq : readBuffer h_end 80 S_BYTES = readBuffer g' 80 S_BYTES :=
    readBuffer_eq_of_safe (by decide) he_safe
  exact ⟨h_end, kt, ct, by omega, by omega, st_end, by simpa [List.cons_append, List.nil_append] using hret, hrb_eq.trans hrb⟩

theorem sign_all {img : Program → Image} (himg : img .sign = hybridSignImage) (hT : HtS.TreeRSpec) : ProgOkP layout69 img .sign :=
  sign_ok himg htTree3_stub buildDp_stub decodeHmsg_stub pre0_stub (htSign_stub hT) pack_stub

end ShrincsGolfCandidate.S2769.Machine

section -- ShrincsGolfCandidate.Match.Machine.VmKeygenOk
/-
# End-to-End Black-Box VM Correctness for Keygen (`VmKeygenOk.lean`)

Composes:
1. `VmBoot.boot_unpack` (uncompressed uops + zeroed blob + `HostMatches` at `PC_VM_FETCH`),
2. `SafeSimRun0.emulate` (structural lift of ANY `SafeSimRun0 keygenImage` proof through the VM), and
3. `KeygenTopP.all_run` (`keygen_ok`)

to prove `ProgOkP layout69 emuImages69 .keygen` for the 2,990 B compressed-code VM keygen image.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 8000

/-- Multi-step lift of `SafeSteps keygenImage` into `Steps emuKeygenImage`. -/
theorem emu_steps {g g' : MachineState} {k c : Nat}
    (hst : SafeSteps keygenImage g k c g') :
    ∀ {h : MachineState}, HostMatches kgUops64 vmKgJtab h g →
      ∃ h' hk hc, hk ≤ 30 * k ∧ hc ≤ 30 * k ∧
        Steps emuKeygenImage h hk hc h' ∧
        HostMatches kgUops64 vmKgJtab h' g' := by
  induction hst with
  | refl s =>
    intro h hm
    exact ⟨h, 0, 0, by omega, by omega, Steps.refl h, hm⟩
  | @step s t u i k' c' hf hs hsafe _ ih =>
    intro h hm
    obtain ⟨h1, hk1, hc1, hle1, hce1, st1, hm1⟩ := emu_ordinary_step hm hf hs hsafe
    obtain ⟨h2, hk2, hc2, hle2, hce2, st2, hm2⟩ := ih hm1
    exact ⟨h2, hk1 + hk2, hc1 + hc2, by omega, by omega, st1.trans st2, hm2⟩

/-- Black-box emulation theorem: ANY `SafeSimRun0 keygenImage` proof lifts directly to `emuKeygenImage`
with at most `30` host steps and `30` non-oracle host cycles per guest step, identical oracle
queries, and identical compression counts. -/
theorem SafeSimRun0.emulate {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 keygenImage g ideal m P) :
    ∀ {h : MachineState}, HostMatches kgUops64 vmKgJtab h g →
      ∀ (fuel : Nat), 30 * m ≤ fuel →
        ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
          (∀ t a c h' hk hc, P t a c → c.steps ≤ m →
            hk ≤ 30 * c.steps → hc ≤ 30 * c.steps →
            HostMatches kgUops64 vmKgJtab h' t →
            ExecSim (fun e b tailBlks tailCalls =>
              R (e.charge (hc + ORACLE_QUERY_RISCV_CYCLES * c.blocks) c.blocks)
                b (c.blocks + tailBlks) (c.calls + tailCalls))
              (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) →
          ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont) := by
  induction hrun with
  | @of_steps_val s t k cyc α val hst =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨h', hk, hc, hle, hce, rst, hm'⟩ := emu_steps hst hm
    have hfk : fuel - hk + hk = fuel := by omega
    rw [← hfk, rst.execute (fuel - hk), pure_bind]
    apply ExecSim.map_left (fun r => r.charge hc 0)
    have hres := hcont t val ⟨k, cyc, 0, 0⟩ h' hk hc ⟨rfl, rfl, rfl⟩ le_rfl hle hce hm'
    simpa [Nat.mul_zero, Nat.add_zero] using hres
  | @of_hash s q hf ht0 hv hsafe hq =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5, h10, h11, h12, hmem⟩ :=
      emu_ecall_pre hm hf
    obtain ⟨hv_he, hq_he⟩ := emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
    have hke_fuel : (fuel - ke) + ke = fuel := by omega
    rw [← hke_fuel, ste.execute (fuel - ke)]
    apply ExecSim.map_left (fun r => r.charge ke 0)
    have h1_fuel : (fuel - ke - 1) + 1 = fuel - ke := by omega
    rw [← h1_fuel, execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he, hq_he, hq]
    apply ExecSim.query_bind
    intro a
    apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
    obtain ⟨h', stpost, hm'⟩ := emu_hash_post a hm hpe hs0 hs1 hs2 hs4 h12 hmem hv hsafe
    have hpost_fuel : (fuel - ke - 1 - 1) + 1 = fuel - ke - 1 := by omega
    rw [← hpost_fuel, stpost.execute (fuel - ke - 1 - 1)]
    apply ExecSim.map_left (fun r => r.charge 1 0)
    have hsub : fuel - ke - 1 - 1 = fuel - (ke + 2) := by omega
    rw [hsub]
    have hres := hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
      h' (ke + 2) (ke + 1) ⟨rfl, rfl⟩ le_rfl (by dsimp only; omega) (by dsimp only; omega) hm'
    refine hres.conseq ?_
    intro e b tailBlks tailCalls hr
    have hchg : ((e.charge 1 0).charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks).charge ke 0 =
        e.charge (ke + 1 + ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks := by
      simp only [charge_charge, Nat.zero_add, Nat.add_zero]
      congr 1; omega
    rw [hchg]; exact hr
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
    intro h hm fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks)
          b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
    have hsub : fuel - hk₁ - hk₂ = fuel - (hk₁ + hk₂) := by omega
    rw [hsub]
    have hres := hcont u b (c₁.add c₂) h2 (hk₁ + hk₂) (hc₁ + hc₂)
      ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega) hm₂
    refine hres.conseq ?_
    intro e g tailBlks tailCalls hr
    have hchg : (e.charge (hc₂ + ORACLE_QUERY_RISCV_CYCLES * c₂.blocks) c₂.blocks).charge
          (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks =
        e.charge (hc₁ + hc₂ + ORACLE_QUERY_RISCV_CYCLES * (c₁.add c₂).blocks) (c₁.add c₂).blocks := by
      simp only [charge_charge, ExecCost.add]
      congr 1; ring
    rw [hchg]
    simpa [ExecCost.add, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro h hm fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih hm fuel hfuel (fun a => cont (a, f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
        hcont t (a, f a g) c h' hk hc ⟨hp.1, hf1 a g hp.2⟩ hst hle hce hm'
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
    intro h hm fuel hfuel β cont R hcont
    apply ih hm fuel (by omega) cont R
    intro t a c h' hk hc hp hst hle hce hm''
    exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''

theorem emu_kg_limit :
    1900000 + 30 * KeygenTopP.KG_STEPS + ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + 100 < CYCLE_LIMIT := by
  decide +kernel

/-- Emulated image bundle (compressed VM keygen + hybrid VM sign + native verify). -/
def emuImages69 : Program → Image
  | .keygen => emuKeygenImage
  | .verify => images69 .verify
  | .sign   => hybridSignImage

def emuSubmission69 : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := emuImages69 }

private theorem readBuffer_of_mem_eq {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

/-- Emulated keygen simulation: output, exact compressions, and cycle bound `< 2^36`. -/
theorem emu_keygen_sim (sk : SecretKey) :
    ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute emuKeygenImage CYCLE_LIMIT (initialState emuSubmission69 .keygen sk))
      (keygenIdealS searchP sk) := by
  have hinit : initialState emuSubmission69 .keygen sk = emuKgInit sk := by
    simp only [initialState, emuKgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have hnat : initialState submission69 .keygen sk = natKgInit sk := by
    simp only [initialState, natKgInit, submission69, images69, inputBuffers, layout69, List.foldl]
  rw [hinit]
  obtain ⟨h0, kboot, hkboot, stboot, hm0⟩ := boot_unpack sk
  rw [← hnat] at hm0
  have hlim := emu_kg_limit
  have hboot_fuel : (CYCLE_LIMIT - kboot) + kboot = CYCLE_LIMIT := by omega
  rw [← hboot_fuel, stboot.execute (CYCLE_LIMIT - kboot)]
  apply ExecSim.map_left (fun r => r.charge kboot 0)
  have hbind : keygenIdealS searchP sk >>= pure = keygenIdealS searchP sk := bind_pure _
  rw [← hbind]
  apply SafeSimRun0.emulate (KeygenTopP.all_run_safe sk) hm0 (CYCLE_LIMIT - kboot) (by omega) pure
  intro t pk c h' hk hc ⟨⟨hfe, h5, h10, hpk, hcost⟩, _⟩ hst hle hce hm'
  obtain ⟨he, ke, hke, ste, hfe_he, _, _, _, _, _, h5_he, h10_he, _, _, hmem_he⟩ :=
    emu_ecall_pre hm' hfe
  have hke_fuel : (CYCLE_LIMIT - kboot - hk - ke) + ke = CYCLE_LIMIT - kboot - hk := by omega
  rw [← hke_fuel, ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel : (CYCLE_LIMIT - kboot - hk - ke - 1) + 1 = CYCLE_LIMIT - kboot - hk - ke := by omega
  rw [← h1_fuel, execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
  apply ExecSim.pure
  have hrb_he : readBuffer he 32 16 = readBuffer h' 32 16 := readBuffer_of_mem_eq hmem_he 32 16
  have hrb_t : readBuffer h' 32 16 = readBuffer t 32 16 :=
    hm'.readBuffer_eq (Or.inl (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Execution.charge, h10_he, h10]
  · simp only [Execution.charge]; rw [hrb_he, hrb_t, hpk]
  · simp [Execution.charge]
  · simp only [Execution.charge]
    have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hcost.2
    omega

/-- **`ProgOkP` for the 2,990 B compressed-code VM keygen image.** -/
theorem emu_keygen_ok : ProgOkP layout69 emuImages69 .keygen := by
  intro h sk
  have ho := eval_run_output emuSubmission69 .keygen sk h
  have hb := eval_run_compressions emuSubmission69 .keygen sk h
  have hy := eval_run_cycles emuSubmission69 .keygen sk h
  have hc := hashCalls_run emuSubmission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (emu_keygen_sim sk).eval h
  refine ⟨?_, (hb.trans h3).trans (compBlocks_map h _ _).symm,
    (hc.trans ((emu_keygen_sim sk).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end ShrincsGolfCandidate.S2769.Machine.Vm
end -- ShrincsGolfCandidate.Match.Machine.VmKeygenOk

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Vm

theorem emuAdmission69 : emuSubmission69.Admission := by
  constructor
  · decide +kernel
  · intro p
    cases p <;> decide +kernel

theorem emu_verify_compressions (h : Hash) (input : Input emuSubmission69.sizes .verify) :
    (evalWithAnswerFn h (emuSubmission69.run .verify input)).compressions ≤ 2261 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact verify_compressions_of (image := emuImages69) htVerify_iface rfl h msg pk sig

/-- The certificate for the VM-compressed keygen + hybrid-VM sign submission, given `MsUSpec`. -/
theorem emu_certificate_of_open (hU : MsUSpec) : ShrincsGolf.Certificate emuSubmission69 551400 :=
  certificateP ShrincsGolfCandidate.KeyW.Security.winBill94 emuAdmission69
    (fun
      | .keygen => emu_keygen_ok
      | .sign => sign_all rfl (HtS.TR.tree_round (htTreeU_spec hU))
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

theorem emu_signature_bytes : emuSubmission69.sizes.signature = 2757 := rfl

end ShrincsGolfCandidate.S2769.Draft
