import ShrincsGolfCandidate.V3.SignRefinement

namespace ShrincsGolfCandidate.V3.Compact2941.SignEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode Digits SignFtsRefinement SignTailRefinement SignRefinement
set_option maxRecDepth 8192

def Ready (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  ∃ (s : MachineState) (c : Cost),
    Segment h (initialState LongImages.submission .sign (sk,msg)) s c ∧
    c.steps + 1013 ≤ CYCLE_LIMIT ∧ c.cycles + 2023 < CYCLE_LIMIT ∧
    c.blocks ≤ Spec.signCompBoundF h sk msg ∧ Spec.signCallsF h sk msg ≤ c.calls ∧
    match Spec.v3SignStructF h sk msg with
    | none => s.pc = 0x1170 ∨ s.pc = 0x1e54
    | some sig => s.pc = 0x21f0 ∧ SignatureNodes s sig ∧ TailFields s sig

private theorem findCtrSteps_le (p : Nat → Bool) (fuel i : Nat) :
    Spec.findCtrSteps p fuel i ≤ fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [Spec.findCtrSteps]
    split
    · omega
    · exact Nat.add_le_add_left (ih (i + 1)) 1 |>.trans (by omega)

section
attribute [local irreducible] Spec.findCtrAux Spec.findCtrSteps Spec.findFtsCtrF

private theorem ftsFailure (h : Hash) (sk : SecretKey) (msg : Message)
    (hfail : Spec.findFtsCtrF h (signRand h sk msg) msg = none) : Ready h sk msg := by
  let r := signRand h sk msg
  let accept := fun ctr => hmsgAccept (h (reqHMsg ctr r msg))
  let tries := Spec.findCtrSteps accept (BGS_GM + 1) 0
  have htries : tries ≤ 33554432 := findCtrSteps_le accept (BGS_GM + 1) 0
  obtain ⟨s, hs, hready, _, _⟩ := signEntry h sk msg
  obtain ⟨t, c, ht, hc, _, hend⟩ := ftsGrind h r msg s hready
  change c.Fits (40 * tries) (169 * tries) tries tries at hc
  change match Spec.findFtsCtrF h r msg with | none => t.pc = 0x1170 | some _ => _ at hend
  rw [hfail] at hend
  let cost := (⟨54, 183, 1, 1⟩ : Cost).add c
  have hseg : Segment h (initialState LongImages.submission .sign (sk, msg)) t cost := hs.trans ht
  have hsteps : cost.steps + 1013 ≤ CYCLE_LIMIT := by
    have := hc.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add]
    omega
  have hcycles : cost.cycles + 2023 < CYCLE_LIMIT := by
    have := hc.2.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add]
    omega
  have hf : Spec.findFtsCtrF h (saltNode (h (reqPrfMsg (Spec.skPrfOf sk) msg))) msg = none := hfail
  have hspec : Spec.v3SignStructF h sk msg = none := by
    simp only [Spec.v3SignStructF, hf]
    rfl
  have hcomp : Spec.signCompBoundF h sk msg = 1 + tries := by
    simp only [Spec.signCompBoundF, hf]
    rfl
  have hcall : Spec.signCallsF h sk msg = 1 + tries := by
    simp only [Spec.signCallsF, hf]
    rfl
  refine ⟨t, cost, hseg, hsteps, hcycles, ?_, ?_, ?_⟩
  · rw [hcomp]
    change 1 + c.blocks ≤ 1 + tries
    exact Nat.add_le_add_left hc.2.2.1.le 1
  · rw [hcall]
    change 1 + tries ≤ 1 + c.calls
    exact Nat.add_le_add_left hc.2.2.2.ge 1
  · rw [hspec]
    exact Or.inl hend
end

open SignHtRefinement SignHtPath SignBgsSignature SignBgsStage

attribute [local irreducible] Spec.findCtrAux Spec.findCtrSteps Spec.findFtsCtrF Spec.findWotsCtrF
  Spec.xmssNodeF Spec.xmssRootF Spec.xmssAuthF Spec.wotsChainF Spec.bgsRootF

private def signature (h : Hash) (seed r : Node) (d : HMsgDecoded) (ctr : Nat)
    (layers : (l : Fin 4) → Spec.HtLayerSig l) : Spec.Sig :=
  ⟨r, Spec.bgsSignUPathF h seed (BitVec.ofNat 64 d.treeIdx.val) d.uIdx.val,
    signedRound6 h seed d, signedRound5 h seed d, layers, BitVec.ofNat 25 ctr⟩

private theorem ftsCounterWord (ctr : Nat) (hc : ctr ≤ BGS_GM) :
    (BitVec.ofNat 25 ctr).setWidth 64 = BitVec.ofNat 64 ctr := by
  have h : ctr < 2 ^ 25 := hc.trans_lt (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem deterministicBlocks :
    1 + 702751 + htDetBlocks 0 + htDetBlocks 1 + htDetBlocks 2 + htDetBlocks 3 = Spec.SIGN_DET_COMPS := by decide

/-- All original signing paths reach either a proved failure exit or the serialization boundary. -/
theorem reached (h : Hash) (sk : SecretKey) (msg : Message) : Ready h sk msg := by
  let r := signRand h sk msg
  let seed := Spec.skSeedOf sk
  cases hFound : Spec.findFtsCtrF h r msg with
  | none =>
    exact ftsFailure h sk msg hFound
  | some ctr =>
    let d := decodeHMsg (h (reqHMsg ctr r msg))
    let root := Spec.bgsRootF h seed (BitVec.ofNat 64 d.treeIdx.val)
    let tries := Spec.findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
    have htry : tries ≤ 33554432 := findCtrSteps_le _ _ _
    obtain ⟨s0, h0, hready, hR, hK, hM⟩ := signEntry h sk msg
    obtain ⟨s1, c1, h1, hc1, hf1, he1⟩ := ftsGrind h r msg s0 hready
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
    obtain ⟨s2, c2, h2, hc2, hbgs⟩ := bgsStage h s1 r seed msg ctr he1 hseed hr hmask hmasks
    have hstart : HtLayerInput 0 (BitVec.ofNat 64 d.treeIdx.val) seed root s2 :=
      ⟨hbgs.pc, hbgs.layer, hbgs.address, hbgs.inputBase, hbgs.outputBase, hbgs.seedMem, hbgs.root⟩
    obtain ⟨s3, c3, h3, hs3, hy3, hb3, hq3, hf3, he3⟩ := htPath h s2 d.treeIdx seed root hstart hbgs.wotsTop
    let cost := (((⟨54, 183, 1, 1⟩ : Cost).add c1).add c2).add c3
    have hseg : Segment h (initialState LongImages.submission .sign (sk, msg)) s3 cost := ((h0.trans h1).trans h2).trans h3
    have hFound' : Spec.findFtsCtrF h (saltNode (h (reqPrfMsg (Spec.skPrfOf sk) msg))) msg = some ctr := hFound
    have hspec : Spec.v3SignStructF h sk msg =
        (htPathResult h seed root d.treeIdx.val).map (signature h seed r d ctr) := by
      simp only [Spec.v3SignStructF, hFound', Bind.bind, Option.bind]
      exact htPath_bind h seed root d.treeIdx.val (signature h seed r d ctr)
    let cHT := htPathBlocks h seed root d.treeIdx.val
    have hcomp : cost.blocks ≤ Spec.signCompBoundF h sk msg := by
      have hk : Spec.signCompBoundF h sk msg = 1 + 702751 + tries + cHT := by
        have hdet := deterministicBlocks
        rw [Spec.signCompBoundF, hFound']
        change Spec.SIGN_DET_COMPS + tries + htTrials h d.treeIdx.val 0 (htChild h seed root d.treeIdx.val 0) +
          htTrials h d.treeIdx.val 1 (htChild h seed root d.treeIdx.val 1) +
          htTrials h d.treeIdx.val 2 (htChild h seed root d.treeIdx.val 2) +
          htTrials h d.treeIdx.val 3 (htChild h seed root d.treeIdx.val 3) = _
        rw [← hdet]
        dsimp only [cHT, htPathBlocks, htPathBlocksWith, pathBlocks]
        omega
      rw [hk]
      have htc : c3.blocks ≤ cHT := hb3
      have hf : c1.blocks = tries := hc1.2.2.1
      have hb : c2.blocks = 702751 := hc2.2.2.1
      dsimp only [cost, Cost.add]
      omega
    have hcalls : Spec.signCallsF h sk msg ≤ cost.calls := by
      have hf : c1.calls = tries := hc1.2.2.2
      have hb : c2.calls = 702751 := hc2.2.2.2
      dsimp only [cost, Cost.add]
      rw [hf, hb, hq3, signCallsF_of_fts h sk msg ctr hFound'] <;> exact le_rfl
    have hsteps : cost.steps + 1013 ≤ CYCLE_LIMIT := by
      have h1' : c1.steps ≤ 40 * tries := hc1.1
      have h2' := hc2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add]
      omega
    have hcycles : cost.cycles + 2023 < CYCLE_LIMIT := by
      have h1' : c1.cycles ≤ 169 * tries := hc1.2.1
      have h2' := hc2.2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add]
      omega
    cases hout : htPathResult h seed root d.treeIdx.val with
    | none =>
      rw [hout] at he3 hspec
      refine ⟨s3, cost, hseg, hsteps, hcycles, hcomp, hcalls, ?_⟩
      rw [hspec]
      exact Or.inr he3
    | some layers =>
      rw [hout] at he3 hspec
      let sig := signature h seed r d ctr layers
      obtain ⟨hsig, hlayers⟩ := he3
      have keep {a : Nat} {n : Node} (ha : a + 8 < 1088) (hm : MemNode s2 a n) : MemNode s3 a n :=
        hf3.node (ha.trans (by decide)) (by unfold htPathWrites; omega) (by unfold htPathWrites; omega) hm
      have nodes : SignatureNodes s3 sig := by
        refine ⟨keep (by decide) hbgs.randMem, ?_, ?_, ?_, keep (by decide) hbgs.guard5, ?_,
          fun l k => (hlayers l).wots k, fun l k => (hlayers l).auth k⟩
        · intro i
          exact keep (by have := i.isLt; omega) (hbgs.top i)
        · intro i
          exact keep (by have := i.isLt; omega) (hbgs.guard6 i)
        · intro i j
          exact keep (by have := i.isLt; have := j.isLt; omega) (hbgs.edges6 i j)
        · intro j
          exact keep (by have := j.isLt; omega) (hbgs.edges5 j)
      have fields : TailFields s3 sig := by
        refine ⟨?_, ?_, fun l => (hlayers l).top, fun l => (hlayers l).counter⟩
        · have hh := (hf3 0x2400 (by decide) (by decide)).trans hbgs.counter
          change MemWord s3 0x2400 ((BitVec.ofNat 25 ctr).setWidth 64)
          rw [ftsCounterWord ctr he1.withinLimit]
          exact hh
        · have hh := (hf3 0x2408 (by decide) (by decide)).trans hbgs.mask
          rw [← bgsRoundsMask_encode h seed d sig rfl rfl]
          exact hh
      refine ⟨s3, cost, hseg, hsteps, hcycles, hcomp, hcalls, ?_⟩
      rw [hspec]
      exact ⟨hsig,nodes,fields⟩

end ShrincsGolfCandidate.V3.Compact2941.SignEntry
