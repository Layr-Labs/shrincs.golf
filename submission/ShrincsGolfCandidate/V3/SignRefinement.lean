import ShrincsGolfCandidate.V3.R2aSignSlots
import ShrincsGolfCandidate.V3.R2aSignQueries
import ShrincsGolfCandidate.V3.SignBgsStage
import ShrincsGolfCandidate.V3.SignHtPath

/-!
# The frozen-v3 R2a signer refines `R2a.Spec.v3SignStructF`

PRF_msg and the FTS grind (`SignFtsRefinement`), the BGS stage (`SignBgsStage`), the four hypertree
layers (`SignHtPath`), then the pack (`SignPack`, `R2aSigEncode.pack_encode`) and the halt
(`R2aSignFinish.finishPacked`). The output is `encodeSig` of the specified signature, the compressions
are at most `signCompBoundF`, the raw hash calls at least `signCallsF`, the run halts inside the cycle
limit, and every query has at most seven blocks (`R2aSignQueries`).
-/

set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open SignFtsRefinement R2aSignFinish R2aSignSlots SignBgsRefinement SignBgsSignature SignBgsStage
open SignHtRefinement SignHtPath R2aHtLayout

theorem sign_queries_bounded (input : Input Images.submission.sizes .sign) :
    R2a.Spec.AllQueriesBounded (Images.submission.run .sign input) :=
  R2aSignQueries.sign_queries_bounded input

private theorem findCtrSteps_le (p : Nat → Bool) (fuel i : Nat) :
    R2a.Spec.findCtrSteps p fuel i ≤ fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [R2a.Spec.findCtrSteps]
    split
    · omega
    · exact Nat.add_le_add_left (ih (i + 1)) 1 |>.trans (by omega)

attribute [local irreducible] R2a.Spec.findCtrAux R2a.Spec.findCtrSteps R2a.Spec.findFtsCtrF
  R2a.Spec.findWotsCtrF R2a.Spec.xmssNodeF R2a.Spec.xmssRootF R2a.Spec.xmssAuthF R2a.Spec.wotsChainF
  R2a.Spec.bgsRootF

/-- The signature assembled from the salt, the BGS stage and the hypertree layers. -/
def signature (h : Hash) (seed r : R2a.Requests.Node) (d : R2a.BgsCode.HMsgDecoded) (f : Nat)
    (layers : (l : Fin 4) → R2a.Spec.HtLayerSig l) : R2a.Spec.Sig :=
  ⟨r, R2a.Spec.bgsSignUPathF h seed (BitVec.ofNat 64 d.treeIdx.val) d.uIdx.val,
    signedRound6 h seed d, signedRound5 h seed d, layers, BitVec.ofNat 17 f⟩

private theorem ftsCounterWord (f : Nat) (h : f < 2 ^ 17) :
    (BitVec.ofNat 17 f).setWidth 64 = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (h.trans (by decide : 2 ^ 17 < 2 ^ 64))]

private theorem deterministicBlocks :
    1 + 759551 + htDetBlocks 0 + htDetBlocks 1 + htDetBlocks 2 + htDetBlocks 3 + extraBlocks 0 +
      extraBlocks 1 + extraBlocks 2 + extraBlocks 3 = R2a.Spec.SIGN_DET_COMPS := by decide

private theorem signRefines (h : Hash) (sk : SecretKey) (msg : Message) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (R2a.Spec.v3SignStructF h sk msg).map R2aSigEncode.encodeSig ∧
      result.compressions ≤ R2a.Spec.signCompBoundF h sk msg ∧
      R2a.Spec.signCallsF h sk msg ≤ R2a.Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  let r := signRand h sk msg
  let f := signCtr h sk msg
  have hsmall : f < 2 ^ 17 := signCtr_lt h sk msg
  let seed := R2a.Spec.skSeedOf sk
  cases hFound : R2a.Spec.findFtsCtrF h r f msg with
  | none =>
    obtain ⟨ho, hc, hq, hy⟩ := sign_refines_of_fts_failure h sk msg hFound
    exact ⟨ho, hc.le, hq.le, hy⟩
  | some ctr =>
    let rs := R2a.Requests.foldSalt r ctr
    let d := R2a.BgsCode.decodeHMsg (h (R2a.Requests.reqHMsg f rs msg))
    let tree := BitVec.ofNat 64 d.treeIdx.val
    let root := R2a.Spec.bgsRootF h seed tree
    let tries := R2a.Spec.findCtrSteps
      (fun i => R2a.BgsCode.hmsgAccept (h (R2a.Requests.reqHMsg f (R2a.Requests.foldSalt r i) msg)))
      (R2a.BgsCode.BGS_GM + 1) 0
    have htry : tries ≤ 16777216 := findCtrSteps_le _ _ _
    obtain ⟨s0, h0, hready, hR, hK, hM⟩ := signEntry h sk msg
    obtain ⟨s1, c1, h1, hc1, hf1, he1⟩ := ftsGrind h r f msg s0 hready
    rw [ftsTries_bridge] at hc1
    change c1.Fits (40 * tries) (169 * tries) tries tries at hc1
    rw [findFts_bridge] at he1
    change (match R2a.Spec.findFtsCtrF h r f msg with
      | none => s1.pc = 0x1158 | some ctr => FtsAccepted h r f msg ctr s1) at he1
    rw [hFound] at he1
    have hseed : MemNode s1 0 seed := hf1.node (by decide) (by decide) (by decide) hK
    have hr : MemNode s1 128 r := hf1.node (by decide) (by decide) (by decide) hR
    have hmask : MemWord s1 0x2408 0 := (hf1 0x2408 (by decide) (by decide)).trans (hM ⟨0, by decide⟩)
    have hmasks (l : Fin 4) : MemWord s1 (0x2410 + 8 * l.val) 0 := by
      have hh := l.isLt
      have ha : 0x2410 + 8 * l.val < 0x2430 := by omega
      exact (hf1 _ (ha.trans (by decide)) (by omega)).trans (by
        have hmem := hM ⟨l.val + 1, by omega⟩
        rw [show 0x2408 + 8 * (l.val + 1) = 0x2410 + 8 * l.val by omega] at hmem
        exact hmem)
    obtain ⟨s2, c2, h2, hc2, hbgs⟩ := bgsStage h s1 r seed f msg ctr he1 hsmall hseed hr hmask hmasks
    have hstart : HtLayerInput 0 (BitVec.ofNat 64 d.treeIdx.val) seed root s2 :=
      ⟨hbgs.pc, hbgs.layer, hbgs.address, hbgs.inputBase, hbgs.outputBase, hbgs.seedMem, hbgs.root⟩
    obtain ⟨s3, c3, h3, hs3, hy3, hb3, hq3, hf3, he3⟩ :=
      htPath h s2 d.treeIdx seed root hstart hbgs.wotsTop
    have he0 := entry_cost
    let cost := (((⟨prfMsgSetup.res.steps + 1 + ftsSetup.res.steps,
      prfMsgSetup.res.cycles + 130 + ftsSetup.res.cycles, 1, 1⟩ : Cost).add c1).add c2).add c3
    have hseg : Segment h (initialState Images.submission .sign (sk, msg)) s3 cost :=
      ((h0.trans h1).trans h2).trans h3
    have hFound' : R2a.Spec.findFtsCtrF h
        (R2a.Requests.saltNode (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg)))
        (R2a.Requests.saltCtr (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg))) msg = some ctr := hFound
    have hspec : R2a.Spec.v3SignStructF h sk msg =
        (htPathResult h seed root d.treeIdx.val).map (signature h seed rs d f) := by
      simp only [R2a.Spec.v3SignStructF, hFound', Bind.bind, Option.bind]
      exact htPath_bind h seed root d.treeIdx.val (signature h seed rs d f)
    let cHT := htPathBlocks h seed root d.treeIdx.val
    have hcomp : cost.blocks ≤ R2a.Spec.signCompBoundF h sk msg := by
      have hk : R2a.Spec.signCompBoundF h sk msg = 1 + 759551 + tries + cHT := by
        have hdet := deterministicBlocks
        rw [R2a.Spec.signCompBoundF, hFound']
        change R2a.Spec.SIGN_DET_COMPS + tries + htTrials h seed d.treeIdx.val 0 (htChild h seed root d.treeIdx.val 0) +
          htTrials h seed d.treeIdx.val 1 (htChild h seed root d.treeIdx.val 1) +
          htTrials h seed d.treeIdx.val 2 (htChild h seed root d.treeIdx.val 2) +
          htTrials h seed d.treeIdx.val 3 (htChild h seed root d.treeIdx.val 3) = _
        rw [← hdet]
        dsimp only [cHT, htPathBlocks, htPathBlocksWith, pathBlocks]
        omega
      rw [hk]
      have htc : c3.blocks ≤ cHT := hb3
      have hf : c1.blocks = tries := hc1.2.2.1
      have hb : c2.blocks = 759551 := hc2.2.2.1
      dsimp only [cost, Cost.add]
      omega
    have hcalls : R2a.Spec.signCallsF h sk msg ≤ cost.calls := by
      have hf : c1.calls = tries := hc1.2.2.2
      have hb : c2.calls = 759551 := hc2.2.2.2
      dsimp only [cost, Cost.add]
      rw [hf, hb, signCallsF_of_fts h sk msg ctr hFound']
      exact Nat.add_le_add_left hq3 (1 + tries + 759551)
    have hsteps : cost.steps + 20002 ≤ CYCLE_LIMIT := by
      have h1' : c1.steps ≤ 40 * tries := hc1.1
      have h2' := hc2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add] at *
      omega
    have hcycles : cost.cycles + 20002 < CYCLE_LIMIT := by
      have h1' : c1.cycles ≤ 169 * tries := hc1.2.1
      have h2' := hc2.2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add] at *
      omega
    cases hout : htPathResult h seed root d.treeIdx.val with
    | none =>
      rw [hout] at he3 hspec
      exact finishHtFailure h sk msg hseg he3 hspec hcomp hcalls (by omega) (by omega)
    | some layers =>
      rw [hout] at he3 hspec
      let sig := signature h seed rs d f layers
      obtain ⟨hsig, hlayers⟩ := he3
      have keep {a : Nat} {n : R2a.Requests.Node} (ha : a + 8 < 1088) (hm : MemNode s2 a n) : MemNode s3 a n :=
        hf3.node (ha.trans (by decide)) (by unfold htPathWrites; omega) (by unfold htPathWrites; omega) hm
      have hnodes := slot_nodes s3 sig (keep (by decide) hbgs.randMem)
        (fun i => keep (by have := i.isLt; omega) (hbgs.top i))
        (fun i => keep (by have := i.isLt; omega) (hbgs.guard6 i))
        (fun i j => keep (by have := i.isLt; have := j.isLt; omega) (hbgs.edges6 i j))
        (keep (by decide) hbgs.guard5)
        (fun j => keep (by have := j.isLt; omega) (hbgs.edges5 j))
        (fun l k => (hlayers l).wots k) (fun l k => (hlayers l).auth k)
      have hmaskW : MemWord s3 0x2408 ((bgsTopBits sig).setWidth 64) := by
        have hh := (hf3 0x2408 (by decide) (by decide)).trans hbgs.mask
        exact hh.trans (bgsRoundsMask_encode h seed d sig rfl rfl)
      have hfts : MemWord s3 0x2400 (sig.ctrFts.setWidth 64) := by
        have hh := (hf3 0x2400 (by decide) (by decide)).trans hbgs.counter
        change MemWord s3 0x2400 ((BitVec.ofNat 17 f).setWidth 64)
        rw [ftsCounterWord f hsmall]
        exact hh
      have hslots := slotsHold_of s3 sig hnodes hmaskW (fun l => (hlayers l).top) hfts
        (fun l => (hlayers l).counter)
      obtain ⟨ho, hc, hq, hy⟩ := finishPacked h sk msg sig hseg hsig hslots hsteps hcycles
      refine ⟨?_, ?_, ?_, hy⟩
      · rw [ho, hspec]
        rfl
      · rw [hc]
        exact hcomp
      · rw [← hashCalls_bridge, hq]
        exact hcalls

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
      (R2a.Spec.v3SignStructF h sk msg).map R2aSigEncode.encodeSig :=
  (signRefines h sk msg).1

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤
      R2a.Spec.signCompBoundF h sk msg :=
  (signRefines h sk msg).2.1

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    R2a.Spec.signCallsF h sk msg ≤
      R2a.Spec.hashCalls h (Images.submission.run .sign (sk, msg)) :=
  (signRefines h sk msg).2.2.1

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  (signRefines h sk msg).2.2.2

end ShrincsGolfCandidate.V3.SignRefinement

#print axioms ShrincsGolfCandidate.V3.SignRefinement.sign_output
#print axioms ShrincsGolfCandidate.V3.SignRefinement.sign_compressions
#print axioms ShrincsGolfCandidate.V3.SignRefinement.sign_calls
#print axioms ShrincsGolfCandidate.V3.SignRefinement.sign_cycles
#print axioms ShrincsGolfCandidate.V3.SignRefinement.sign_queries_bounded
