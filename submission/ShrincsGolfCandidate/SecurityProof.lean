import ShrincsGolfCandidate.SecurityBlind

/-!
# Full EUF-CMA Security Proof (`SecurityProof.lean`)

Couples the tape-coupled game `G1` (`SecurityTape.runTapeAdv`) to the secret-blind eager game
`blindGameEager` (`SecurityBlind`) for every fixed `(sk, hp, hn, tape)`:

1. `prob_blindGameEager_of_doomed`: once `AlreadyDoomed sk hn st` holds (either
   `hashHiNode sk ∈ st.skPrfGuesses` or `∃ p ∈ st.nodeGuesses, hn p.1 = p.2`), `blindGameEager`
   returns `true` with probability `1`.
2. `classifyQuery_honCacheCore`: exact characterization of `honCacheCore hp hn sk q` for every
   branch of `classifyQuery hp q`.
3. `prob_G1_le_blindGameEager`: step-by-step Identical-Until-Bad coupling across `runTapeAdv`,
   `runFastSignTape`, `runGrindPowTapeAux`, and `verifySpec`, concluding via
   `verifySpec_fresh_contradiction` + `honCacheCore_extends_patch` + `verifySpec_queryAddr_inBounds`.
4. `security`: proves `(Submission.mk Params.sizes layout image).Security` for any
   `SpecRefines layout image` (all `Q ≥ 1`, achieving `≤ Q / 2 ^ 127`).
-/

namespace ShrincsGolfCandidate.SecurityProof

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness
  ShrincsGolfCandidate.SecurityOccupancy ShrincsGolfCandidate.SecurityContradiction
  ShrincsGolfCandidate.SecurityPreplant ShrincsGolfCandidate.SecurityHypertree
  ShrincsGolfCandidate.SecurityTape
open ShrincsGolfCandidate.SecurityBlind hiding NodeSpec

/-! ### 1. `AlreadyDoomed` Monotonicity for `blindGameEager` -/

/-- The secret-blind simulator is already guaranteed to output `true` at the end. -/
def AlreadyDoomed (sk : SecretKey) (hn : NodeTable) (st : BlindState) : Prop :=
  hashHiNode sk ∈ st.skPrfGuesses ∨ ∃ p ∈ st.nodeGuesses, hn p.1 = p.2

private theorem tsum_probOutput_eq_one' {α : Type} (ma : ProbComp α) [NeverFail ma] :
    (∑' a : α, Pr[= a | ma]) = 1 := by
  have htrue : Pr[fun _ => True | ma] = 1 := by simp
  rw [probEvent_eq_tsum_ite] at htrue
  simp only [↓reduceIte] at htrue
  exact htrue

private theorem prob_runNodeEager_liftUnif {α β : Type} (hn : NodeTable)
    (p : ProbComp α) (k : α → OracleComp (unifSpec + NodeSpec) β) :
    runNodeEager hn ((liftM p : OracleComp (unifSpec + NodeSpec) α) >>= k) =
      p >>= fun x => runNodeEager hn (k x) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [pure_bind]
  | query_bind u cont ih =>
    rw [liftM_bind, bind_assoc]
    change runNodeEager hn (unifNodeQuery u >>= fun r => (liftM (cont r) : OracleComp _ _) >>= k) = _
    rw [runNodeEager_unif, bind_assoc]
    exact bind_congr fun r => ih r

private theorem prob_runNodeEager_sampleBV256 {α : Type} (hn : NodeTable)
    (k : BitVec 256 → OracleComp (unifSpec + NodeSpec) α) :
    runNodeEager hn (sampleBV256 >>= k) =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => runNodeEager hn (k v) :=
  prob_runNodeEager_liftUnif hn ($ᵗ BitVec 256) k

private theorem prob_checkNodeAddrs_eq_one (hn : NodeTable) (gs : Finset (NodeAddr × Node)) :
    ∀ addrs : List NodeAddr, (∃ na ∈ addrs, (na, hn na) ∈ gs) →
      Pr[= true | runNodeEager hn (checkNodeAddrs gs addrs)] = 1 := by
  intro addrs
  induction addrs with
  | nil => rintro ⟨na, hna, _⟩; cases hna
  | cons na rest ih =>
    rintro ⟨a, ha, hmem⟩
    unfold checkNodeAddrs
    rw [runNodeEager_node]
    rcases List.mem_cons.mp ha with rfl | hrest
    · simp only [hmem, ↓reduceIte, runNodeEager_pure, probOutput_pure_self]
    · by_cases hna : (na, hn na) ∈ gs
      · simp only [hna, ↓reduceIte, runNodeEager_pure, probOutput_pure_self]
      · simp only [hna, ↓reduceIte]
        exact ih ⟨a, hrest, hmem⟩

private theorem prob_finalCheckWith_none (sk : SecretKey) (hn : NodeTable) :
    Pr[= true | runNodeEager hn (finalCheckWith sk none)] = 1 := by
  simp [finalCheckWith, runNodeEager_pure]

private theorem prob_finalCheckWith_of_doomed (sk : SecretKey) (hn : NodeTable) (st : BlindState)
    (hd : AlreadyDoomed sk hn st) :
    Pr[= true | runNodeEager hn (finalCheckWith sk (some st))] = 1 := by
  unfold finalCheckWith
  rcases hd with hsk | ⟨p, hp, hpeq⟩
  · simp only [hsk, ↓reduceIte, runNodeEager_pure, probOutput_pure_self]
  · by_cases hsk : hashHiNode sk ∈ st.skPrfGuesses
    · simp only [hsk, ↓reduceIte, runNodeEager_pure, probOutput_pure_self]
    · simp only [hsk, ↓reduceIte]
      refine prob_checkNodeAddrs_eq_one hn st.nodeGuesses _ ⟨p.1, ?_, ?_⟩
      · rw [Finset.mem_toList, Finset.mem_image]
        exact ⟨p, hp, rfl⟩
      · rwa [hpeq]

private theorem prob_getNode_of_doomed (sk : SecretKey) (hn : NodeTable) (na : NodeAddr)
    (st : BlindState) (hd : AlreadyDoomed sk hn st)
    (k : Node → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ u st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k u st' >>= finalCheckWith sk)] = 1) :
    Pr[= true | runNodeEager hn (getNode na st k >>= finalCheckWith sk)] = 1 := by
  unfold getNode
  cases hnc : st.nc na with
  | some u => exact hk u st hd
  | none =>
    rw [bind_assoc, runNodeEager_node]
    by_cases hhit : (na, hn na) ∈ st.nodeGuesses
    · simp only [hhit, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
    · simp only [hhit, ↓reduceIte]
      refine hk (hn na) _ ?_
      rcases hd with hsk | ⟨p, hp, hpeq⟩
      · exact Or.inl hsk
      · right
        refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, hpeq⟩
        intro hna; apply hhit; rwa [← hna, hpeq]

private theorem prob_revealNodes_of_doomed (sk : SecretKey) (hn : NodeTable) :
    ∀ (addrs : List NodeAddr) (st : BlindState), AlreadyDoomed sk hn st →
      ∀ (k : BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ st', AlreadyDoomed sk hn st' →
          Pr[= true | runNodeEager hn (k st' >>= finalCheckWith sk)] = 1) →
        Pr[= true | runNodeEager hn (revealNodes addrs st k >>= finalCheckWith sk)] = 1 := by
  intro addrs
  induction addrs with
  | nil => intro st hd k hk; exact hk st hd
  | cons na rest ih =>
    intro st hd k hk
    exact prob_getNode_of_doomed sk hn na st hd _ fun _ st' hd' => ih st' hd' k hk

private theorem prob_makeSigOptBlind_of_doomed (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (r : Node) (gCtr : BitVec 32) (dig : BitVec 256) (st : BlindState)
    (hd : AlreadyDoomed sk hn st)
    (k : Option (Bytes Params.sizes.signature) → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k res st' >>= finalCheckWith sk)] = 1) :
    Pr[= true | runNodeEager hn (makeSigOptBlind hp r gCtr dig st k >>= finalCheckWith sk)] = 1 := by
  unfold makeSigOptBlind; dsimp only
  split
  · exact prob_revealNodes_of_doomed sk hn _ st hd _ fun st' hd' => hk _ st' hd'
  · exact hk none st hd

private theorem doomed_insert_skPrf {sk : SecretKey} {hn : NodeTable} {st : BlindState}
    (hd : AlreadyDoomed sk hn st) (x : Node) (c' : QueryCache HashSpec) :
    AlreadyDoomed sk hn { st with c := c', skPrfGuesses := insert x st.skPrfGuesses } := by
  rcases hd with hsk | ⟨p, hp, hpeq⟩
  · exact Or.inl (Finset.mem_insert_of_mem hsk)
  · exact Or.inr ⟨p, hp, hpeq⟩

private theorem doomed_insert_node {sk : SecretKey} {hn : NodeTable} {st : BlindState}
    (hd : AlreadyDoomed sk hn st) (p0 : NodeAddr × Node) (c' : QueryCache HashSpec) :
    AlreadyDoomed sk hn { st with c := c', nodeGuesses := insert p0 st.nodeGuesses } := by
  rcases hd with hsk | ⟨p, hp, hpeq⟩
  · exact Or.inl hsk
  · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpeq⟩

private theorem prob_bv256_const_one (f : BitVec 256 → ProbComp Bool)
    (hf : ∀ v, Pr[= true | f v] = 1) :
    Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= f] = 1 := by
  rw [probOutput_bind_eq_tsum]
  simp_rw [hf, mul_one]
  exact tsum_probOutput_eq_one' ($ᵗ BitVec 256)

open Classical in
private theorem prob_blindQueryStep_of_doomed (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (q : Query) (st : BlindState) (hd : AlreadyDoomed sk hn st)
    (k : BitVec 256 → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ v st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k v st' >>= finalCheckWith sk)] = 1) :
    Pr[= true | runNodeEager hn (blindQueryStep hp tape q st k >>= finalCheckWith sk)] = 1 := by
  unfold blindQueryStep
  cases hcq : st.c q with
  | some v => exact hk v st hd
  | none =>
    cases hcl : classifyQuery hp q with
    | skPrf cand =>
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      exact prob_bv256_const_one _ fun v => hk v _ (doomed_insert_skPrf hd cand _)
    | dom3 =>
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      refine prob_bv256_const_one _ fun v => ?_
      split_ifs
      · rw [pure_bind]; exact prob_finalCheckWith_none sk hn
      · exact hk v _ hd
    | dom4 mH r =>
      dsimp only
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      refine prob_bv256_const_one _ fun v => ?_
      by_cases hcov : tapeCovers tape v
      · simp only [hcov, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
      · simp only [hcov, ↓reduceIte]; exact hk v _ hd
    | pubHon ans => exact hk ans _ hd
    | pubOther tgt =>
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      refine prob_bv256_const_one _ fun v => ?_
      cases tgt with
      | none => exact hk v _ hd
      | some t =>
        dsimp only
        by_cases heq : hashLoNode v = t
        · simp only [heq, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
        · simp only [heq, ↓reduceIte]; exact hk v _ hd
    | dom6 fa cand ans =>
      dsimp only
      cases st.nc (.forsSk fa) with
      | some u =>
        dsimp only
        by_cases hqeq : q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val u
        · simp only [hqeq, ↓reduceIte]; exact hk ans _ hd
        · simp only [hqeq, ↓reduceIte]
          rw [bind_assoc, prob_runNodeEager_sampleBV256]
          refine prob_bv256_const_one _ fun v => ?_
          by_cases hcoll : hashLoNode v = hashLoNode ans
          · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
          · simp only [hcoll, ↓reduceIte]; exact hk v _ hd
      | none =>
        dsimp only
        rw [bind_assoc, prob_runNodeEager_sampleBV256]
        refine prob_bv256_const_one _ fun v => ?_
        by_cases hcoll : hashLoNode v = hashLoNode ans
        · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
        · simp only [hcoll, ↓reduceIte]; exact hk v _ (doomed_insert_node hd (NodeAddr.forsSk fa, cand) _)
    | dom9 wc step cand =>
      dsimp only
      have hmis : ∀ st1 : BlindState, AlreadyDoomed sk hn st1 →
          Pr[= true | runNodeEager hn
            ((sampleBV256 >>= fun v =>
              if hs1 : step.val + 1 < wotsMaxDigit wc.2.val then
                let naNext := NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩
                match st1.nc naNext with
                | some uNext =>
                  if hashLoNode v = uNext then pure none
                  else k v { st1 with c := st1.c.cacheQuery q v }
                | none =>
                  k v { st1 with
                    c := st1.c.cacheQuery q v
                    nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses }
              else
                if hashLoNode v = hashLoNode (hp (.dom9End wc)) then pure none
                else k v { st1 with c := st1.c.cacheQuery q v }) >>= finalCheckWith sk)] = 1 := by
        intro st1 hd1
        rw [bind_assoc, prob_runNodeEager_sampleBV256]
        refine prob_bv256_const_one _ fun v => ?_
        by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
        · simp only [hs1, ↓reduceDIte]
          cases st1.nc (NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) with
          | some uNext =>
            dsimp only
            by_cases hcoll : hashLoNode v = uNext
            · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
            · simp only [hcoll, ↓reduceIte]; exact hk v _ hd1
          | none => exact hk v _ (doomed_insert_node hd1 _ _)
        · simp only [hs1, ↓reduceDIte]
          by_cases hcoll : hashLoNode v = hashLoNode (hp (.dom9End wc))
          · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
          · simp only [hcoll, ↓reduceIte]; exact hk v _ hd1
      cases st.nc (.wotsVal ⟨wc, step⟩) with
      | some u =>
        by_cases hqeq : q = qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val u
        · simp only [hqeq, ↓reduceIte]
          by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
          · simp only [hs1, ↓reduceDIte]
            exact prob_getNode_of_doomed sk hn _ st hd _ fun hi st1 hd1 =>
              prob_getNode_of_doomed sk hn _ st1 hd1 _ fun lo st2 hd2 => hk (hi ++ lo) _ hd2
          · simp only [hs1, ↓reduceDIte]
            exact hk _ _ hd
        · simp only [hqeq, ↓reduceIte]
          exact hmis st hd
      | none =>
        exact hmis { st with nodeGuesses := insert (.wotsVal ⟨wc, step⟩, cand) st.nodeGuesses }
          (doomed_insert_node hd (.wotsVal ⟨wc, step⟩, cand) st.c)
    | other =>
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      exact prob_bv256_const_one _ fun v => hk v _ hd

attribute [local irreducible] blindQueryStep

private theorem prob_blindGrindPowAux_of_doomed (sk : SecretKey) (hn : NodeTable)
    (row : TapeRow) (r : Node) (mHash : BitVec 256) :
    ∀ (rem ctr B : Nat) (st : BlindState), AlreadyDoomed sk hn st →
      ∀ (k : Option (BitVec 32 × BitVec 256) → Nat → BlindState →
          OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ res B' st', AlreadyDoomed sk hn st' →
          Pr[= true | runNodeEager hn (k res B' st' >>= finalCheckWith sk)] = 1) →
        Pr[= true | runNodeEager hn (blindGrindPowAux row r mHash rem ctr B st k >>= finalCheckWith sk)] = 1 := by
  intro rem
  induction rem with
  | zero => intro ctr B st hd k hk; exact hk none B st hd
  | succ rem ih =>
    intro ctr B st hd k hk
    cases B with
    | zero =>
      simp only [blindGrindPowAux, pure_bind]
      exact prob_finalCheckWith_of_doomed sk hn st hd
    | succ B' =>
      rw [blindGrindPowAux.eq_3]
      dsimp only
      cases st.c (qMsgDigest ctr r mHash) with
      | some v =>
        dsimp only; split_ifs
        · exact hk _ B' st hd
        · exact ih (ctr + 1) B' st hd k hk
      | none =>
        dsimp only
        rw [bind_assoc, prob_runNodeEager_sampleBV256]
        refine prob_bv256_const_one _ fun v => ?_
        let v' := if powOk v then patchRow v row else v
        let st' : BlindState := { st with c := st.c.cacheQuery (qMsgDigest ctr r mHash) v' }
        by_cases hp : powOk v' = true
        · simp only [v', hp, ↓reduceIte]; exact hk _ B' st' hd
        · simp only [v', hp]; exact ih (ctr + 1) B' st' hd k hk

attribute [local irreducible] blindGrindPowAux

private theorem prob_blindFastSign_of_doomed (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (row : TapeRow) (msg : Message) (B : Nat) (st : BlindState) (hd : AlreadyDoomed sk hn st)
    (k : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res B' st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k res B' st' >>= finalCheckWith sk)] = 1) :
    Pr[= true | runNodeEager hn (blindFastSign hp row msg B st k >>= finalCheckWith sk)] = 1 := by
  have hwrap : ∀ r res B3 st3, AlreadyDoomed sk hn st3 →
      Pr[= true | runNodeEager hn (wrapBlindSignCont hp r k res B3 st3 >>= finalCheckWith sk)] = 1 := by
    intro r res B3 st3 hd3
    unfold wrapBlindSignCont
    cases res with
    | none => exact hk none B3 st3 hd3
    | some p => exact prob_makeSigOptBlind_of_doomed sk hp hn r p.1 p.2 st3 hd3 _ fun sigOpt st4 hd4 => hk sigOpt B3 st4 hd4
  cases B with
  | zero =>
    simp only [blindFastSign, pure_bind]
    exact prob_finalCheckWith_of_doomed sk hn st hd
  | succ B1 =>
    unfold blindFastSign; dsimp only
    cases st.rMap msg with
    | some r =>
      cases B1 with
      | zero => simp only [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st hd
      | succ B2 =>
        dsimp only
        cases st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          exact prob_blindGrindPowAux_of_doomed sk hn row r mHash POW_MAX_CTR 0 B2 st hd _ (hwrap r)
        | none =>
          rw [bind_assoc, prob_runNodeEager_sampleBV256]
          refine prob_bv256_const_one _ fun mHash => ?_
          by_cases hm : mHash ∈ st.dom3Vals
          · simp only [hm, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
          · simp only [hm, ↓reduceIte]
            exact prob_blindGrindPowAux_of_doomed sk hn row r mHash POW_MAX_CTR 0 B2
              { st with
                c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
                dom3Vals := insert mHash st.dom3Vals
                usedMHashes := insert mHash st.usedMHashes } hd _ (hwrap r)
    | none =>
      cases B1 with
      | zero => simp only [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st hd
      | succ B2 =>
        dsimp only
        rw [bind_assoc, prob_runNodeEager_sampleBV256]
        refine prob_bv256_const_one _ fun v0 => ?_
        cases st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          dsimp only
          by_cases hp0 : (mHash, hashLoNode v0) ∈ st.d4Pending
          · simp only [hp0, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
          · simp only [hp0, ↓reduceIte]
            exact prob_blindGrindPowAux_of_doomed sk hn row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
              { st with
                rMap := Function.update st.rMap msg (some (hashLoNode v0))
                d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
                usedMHashes := insert mHash st.usedMHashes } hd _ (hwrap (hashLoNode v0))
        | none =>
          dsimp only
          rw [bind_assoc, prob_runNodeEager_sampleBV256]
          refine prob_bv256_const_one _ fun mHash => ?_
          by_cases hm : mHash ∈ st.dom3Vals
          · simp only [hm, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
          · by_cases hp0 : (mHash, hashLoNode v0) ∈ st.d4Pending
            · simp only [hm, hp0, ↓reduceIte, pure_bind, prob_finalCheckWith_none]
            · simp only [hm, hp0, ↓reduceIte]
              exact prob_blindGrindPowAux_of_doomed sk hn row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                { st with
                  c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
                  rMap := Function.update st.rMap msg (some (hashLoNode v0))
                  dom3Vals := insert mHash st.dom3Vals
                  d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
                  usedMHashes := insert mHash st.usedMHashes } hd _ (hwrap (hashLoNode v0))

attribute [local irreducible] blindFastSign

private theorem prob_blindHashComp_of_doomed {α : Type} (sk : SecretKey) (hp : PubTable)
    (hn : NodeTable) (tape : Tape) (comp : OracleComp HashSpec α) :
    ∀ (B : Nat) (st : BlindState), AlreadyDoomed sk hn st →
      ∀ (k : α → Nat → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ a B' st', AlreadyDoomed sk hn st' →
          Pr[= true | runNodeEager hn (k a B' st' >>= finalCheckWith sk)] = 1) →
        Pr[= true | runNodeEager hn (blindHashComp hp tape comp B st k >>= finalCheckWith sk)] = 1 := by
  induction comp using OracleComp.inductionOn with
  | pure a => intro B st hd k hk; exact hk a B st hd
  | query_bind h cont ih =>
    intro B st hd k hk
    cases B with
    | zero =>
      change Pr[= true | runNodeEager hn (pure (some st) >>= finalCheckWith sk)] = 1
      rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st hd
    | succ B' =>
      change Pr[= true | runNodeEager hn
        ((blindQueryStep hp tape h st fun v st' =>
          blindHashComp hp tape (cont v) B' st' k) >>= finalCheckWith sk)] = 1
      exact prob_blindQueryStep_of_doomed sk hp hn tape h st hd _ fun v st' hd' =>
        ih v B' st' hd' k hk

private theorem prob_blindAdv_of_doomed (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (slot B : Nat) (st : BlindState) (log : SigningLog Params.sizes),
      AlreadyDoomed sk hn st →
      ∀ (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → BlindState →
          OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ final log' B' st', AlreadyDoomed sk hn st' →
          Pr[= true | runNodeEager hn (post final log' B' st' >>= finalCheckWith sk)] = 1) →
        Pr[= true | runNodeEager hn (blindAdv hp tape oa slot B st log post >>= finalCheckWith sk)] = 1 := by
  induction oa using OracleComp.inductionOn with
  | pure r => intro slot B st log hd post hpost; exact hpost r log B st hd
  | query_bind q cont ih =>
    intro slot B st log hd post hpost
    cases q with
    | inl w =>
      cases w with
      | inl u =>
        change Pr[= true | runNodeEager hn
          ((unifNodeQuery u >>= fun r =>
            blindAdv hp tape (cont r) slot B st log post) >>= finalCheckWith sk)] = 1
        rw [bind_assoc, runNodeEager_unif, probOutput_bind_eq_tsum]
        simp_rw [ih _ slot B st log hd post hpost, mul_one]
        exact tsum_probOutput_eq_one' _
      | inr h =>
        cases B with
        | zero =>
          change Pr[= true | runNodeEager hn (pure (some st) >>= finalCheckWith sk)] = 1
          rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st hd
        | succ B' =>
          change Pr[= true | runNodeEager hn
            ((blindQueryStep hp tape h st fun v st' =>
              blindAdv hp tape (cont v) slot B' st' log post) >>= finalCheckWith sk)] = 1
          exact prob_blindQueryStep_of_doomed sk hp hn tape h st hd _ fun v st' hd' =>
            ih v slot B' st' log hd' post hpost
    | inr msg =>
      let row := if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow
      change Pr[= true | runNodeEager hn
        ((blindFastSign hp row msg B st fun res B' st' =>
          blindAdv hp tape (cont res) (slot + 1) B' st'
            (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post) >>=
          finalCheckWith sk)] = 1
      exact prob_blindFastSign_of_doomed sk hp hn row msg B st hd _ fun res B' st' hd' =>
        ih res (slot + 1) B' st' _ hd' post hpost

/-! ### 2. `honCacheCore` Characterization & `classifyQuery` Bridge -/

private theorem fForsNodeVal_honEquiv (hp : PubTable) (hn : NodeTable)
    (pos : ForsPos) (t : Fin FORS_TREES) (h : Nat) (hh : h ≤ FORS_HEIGHT)
    (idx : Nat) (hidx : idx < 2 ^ (FORS_HEIGHT - h)) :
    fForsNodeVal (honEquiv (hp, hn)) pos t h hh idx hidx =
      pubForsNodeVal hp pos t h hh idx hidx := by
  cases h <;> rfl

private theorem fXmssNodeVal_honEquiv (hp : PubTable) (hn : NodeTable)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (h : Nat) (hh : h ≤ layerHp l.val) (idx : Nat) (hidx : idx < 2 ^ (layerHp l.val - h)) :
    fXmssNodeVal (honEquiv (hp, hn)) l tree h hh idx hidx =
      pubXmssNodeVal hp l tree h hh idx hidx := by
  cases h <;> rfl

private theorem honQ_honEquiv_dom5 (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (htl : HtLeafAddr) (c : Fin WOTS_MAX_CTR) :
    honQ sk (honEquiv (hp, hn)) (.dom5 (htl, c)) =
      qWotsDigest htl.1.val htl.2.1.val htl.2.2.val c.val (pubChildRoot hp htl) := by
  rcases htl with ⟨l, tree, leaf⟩
  unfold honQ pubChildRoot; dsimp only
  by_cases hl0 : l.val = 0
  · simp [hl0, pubForsRoot, honEquiv]
  · simp [hl0, fXmssNodeVal_honEquiv]

private theorem honQ_honEquiv_dom6 (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (fa : ForsLeafAddr) :
    honQ sk (honEquiv (hp, hn)) (.dom6 fa) =
      qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) := by
  rcases fa with ⟨⟨tree0, leaf0⟩, t, idx⟩
  unfold honQ; dsimp only
  have hsk : (if idx.val % 2 = 0 then
      hashLoNode (honEquiv (hp, hn) (.dom1 ((tree0, leaf0), t,
        ⟨idx.val / 2, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩)))
      else hashHiNode (honEquiv (hp, hn) (.dom1 ((tree0, leaf0), t,
        ⟨idx.val / 2, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩)))) =
      hn (.forsSk ((tree0, leaf0), t, idx)) := by
    have heq := congrArg Prod.snd (honEquiv.left_inv (hp, hn))
    exact congrFun heq (.forsSk ((tree0, leaf0), t, idx))
  rw [hsk]

private theorem honQ_honEquiv_dom9 (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (ws : WotsStepAddr) :
    honQ sk (honEquiv (hp, hn)) (.dom9 ws) =
      qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)) := by
  rcases ws with ⟨⟨⟨l, tree, leaf⟩, j⟩, s⟩
  unfold honQ; dsimp only
  have hval : (if hs : s.val = 0 then
      let pair : Fin 11 := ⟨j.val / 2, by have := j.isLt; dsimp [WOTS_LEN] at *; omega⟩
      if j.val % 2 = 0 then hashLoNode (honEquiv (hp, hn) (.dom2 (⟨l, tree, leaf⟩, pair)))
      else hashHiNode (honEquiv (hp, hn) (.dom2 (⟨l, tree, leaf⟩, pair)))
      else hashLoNode (honEquiv (hp, hn) (.dom9 ⟨(⟨l, tree, leaf⟩, j),
        ⟨s.val - 1, by have := s.isLt; omega⟩⟩))) =
      hn (.wotsVal ⟨(⟨l, tree, leaf⟩, j), s⟩) := by
    have heq := congrArg Prod.snd (honEquiv.left_inv (hp, hn))
    exact congrFun heq (.wotsVal ⟨(⟨l, tree, leaf⟩, j), s⟩)
  rw [hval]

private theorem honQ_honEquiv_dom10 (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (htl : HtLeafAddr) :
    honQ sk (honEquiv (hp, hn)) (.dom10 htl) =
      qWotsCompress htl.1.val htl.2.1.val htl.2.2.val fun j =>
        hashLoNode (hp (.dom9End (htl, j))) := by
  rcases htl with ⟨l, tree, leaf⟩
  unfold honQ; dsimp only
  congr 1; funext j
  have hnot : ¬ (wotsMaxDigit j.val - 1 + 1 < wotsMaxDigit j.val) := by
    have := wotsMaxDigit_pos j.val; omega
  simp only [honEquiv, Equiv.coe_fn_mk, dif_neg hnot]

private theorem queryDomain_honQ (sk : SecretKey) (f : HonAddr → BitVec 256) (a : HonAddr) :
    queryDomain (honQ sk f a) =
      match a with
      | .dom1 _ => 1 | .dom2 _ => 2 | .dom5 _ => 5 | .dom6 _ => 6
      | .dom7 _ => 7 | .dom8 _ => 8 | .dom9 _ => 9 | .dom10 _ => 10 | .dom11 _ => 11 := by
  cases a with
  | dom1 x => rcases x with ⟨⟨t0, l0⟩, t, p⟩; unfold honQ; exact queryDomain_qPrfFors _ _ _ _ _
  | dom2 x => rcases x with ⟨⟨l, tr, lf⟩, p⟩; unfold honQ; exact queryDomain_qPrfWots _ _ _ _ _
  | dom5 x => rcases x with ⟨⟨l, tr, lf⟩, c⟩; unfold honQ; exact queryDomain_qWotsDigest _ _ _ _ _
  | dom6 x => rcases x with ⟨⟨t0, l0⟩, t, i⟩; unfold honQ; exact queryDomain_qForsLeaf _ _ _ _ _
  | dom7 x => rcases x with ⟨⟨t0, l0⟩, t, ⟨h, i⟩⟩; unfold honQ; exact queryDomain_qForsNode _ _ _ _ _ _ _
  | dom8 x => rcases x with ⟨t0, l0⟩; unfold honQ; exact queryDomain_qForsCompress _ _ _
  | dom9 x => rcases x with ⟨⟨⟨l, tr, lf⟩, j⟩, s⟩; unfold honQ; exact queryDomain_qWotsChain _ _ _ _ _ _
  | dom10 x => rcases x with ⟨l, tr, lf⟩; unfold honQ; exact queryDomain_qWotsCompress _ _ _ _
  | dom11 x => rcases x with ⟨l, tr, h, i⟩; unfold honQ; exact queryDomain_qXmssNode _ _ _ _ _ _

private theorem queryAddr_honQ (sk : SecretKey) (f : HonAddr → BitVec 256) (a : HonAddr) :
    queryAddr (honQ sk f a) =
      match a with
      | .dom1 _ => none
      | .dom2 _ => none
      | .dom5 (⟨l, tr, lf⟩, _) => some (.dom5 l.val tr.val lf.val)
      | .dom6 ((t0, l0), t, i) => some (.dom6 t0.val l0.val t.val i.val)
      | .dom7 ((t0, l0), t, ⟨h, i⟩) => some (.dom7 t0.val l0.val t.val (h.val + 1) i.val)
      | .dom8 (t0, l0) => some (.dom8 t0.val l0.val)
      | .dom9 ⟨(⟨l, tr, lf⟩, j), s⟩ => some (.dom9 l.val tr.val lf.val j.val s.val)
      | .dom10 ⟨l, tr, lf⟩ => some (.dom10 l.val tr.val lf.val)
      | .dom11 ⟨l, tr, h, i⟩ => some (.dom11 l.val tr.val (h.val + 1) i.val) := by
  cases a with
  | dom1 x =>
    rcases x with ⟨⟨t0, l0⟩, t, p⟩
    unfold honQ queryAddr
    have hw0 : queryWord (qPrfFors t0.val l0.val t.val p.val sk) 0 =
        hdr0 1 0 (t.val * 512 + l0.val) p.val := by
      unfold qPrfFors query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩
    simp [hw0, hdrDom_hdr0]
  | dom2 x =>
    rcases x with ⟨⟨l, tr, lf⟩, p⟩
    unfold honQ queryAddr
    have hw0 : queryWord (qPrfWots l.val tr.val lf.val p.val sk) 0 =
        hdr0 2 l.val lf.val p.val := by
      unfold qPrfWots query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩
    simp [hw0, hdrDom_hdr0]
  | dom5 x =>
    rcases x with ⟨⟨l, tr, lf⟩, c⟩
    have hl256 : l.val < 256 := by have := l.isLt; dsimp [HT_LAYERS] at this; omega
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
    have hlf65 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide)
      (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
    unfold honQ; exact queryAddr_qWotsDigest hl256 htr64 hlf65
  | dom6 x =>
    rcases x with ⟨⟨t0, l0⟩, t, i⟩
    have htr64 : t0.val < 2 ^ 64 := lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide))
    have hi32 : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt (by decide)
    unfold honQ; exact queryAddr_qForsLeaf htr64 l0.isLt t.isLt hi32
  | dom7 x =>
    rcases x with ⟨⟨t0, l0⟩, t, ⟨h, i⟩⟩
    have htr64 : t0.val < 2 ^ 64 := lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide))
    have hh256 : h.val + 1 < 256 := by have := h.isLt; dsimp [FORS_HEIGHT] at this; omega
    have hi32 : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [FORS_HEIGHT]; omega))
    unfold honQ; exact queryAddr_qForsNode htr64 l0.isLt t.isLt hh256 hi32
  | dom8 x =>
    rcases x with ⟨t0, l0⟩
    have htr64 : t0.val < 2 ^ 64 := lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide))
    unfold honQ; exact queryAddr_qForsCompress htr64 (by have := l0.isLt; omega)
  | dom9 x =>
    rcases x with ⟨⟨⟨l, tr, lf⟩, j⟩, s⟩
    have hl256 : l.val < 256 := by have := l.isLt; dsimp [HT_LAYERS] at this; omega
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
    have hlf65 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide)
      (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
    have hj24 : j.val < 2 ^ 24 := by have := j.isLt; dsimp [WOTS_LEN] at this; omega
    have hs256 : s.val < 256 := by
      have hm : wotsMaxDigit j.val ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
      have := s.isLt; dsimp only at this; omega
    unfold honQ; exact queryAddr_qWotsChain hl256 htr64 hlf65 hj24 hs256
  | dom10 x =>
    rcases x with ⟨l, tr, lf⟩
    have hl256 : l.val < 256 := by have := l.isLt; dsimp [HT_LAYERS] at this; omega
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
    have hlf65 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide)
      (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
    unfold honQ; exact queryAddr_qWotsCompress hl256 htr64 hlf65
  | dom11 x =>
    rcases x with ⟨l, tr, h, i⟩
    have hl256 : l.val < 256 := by have := l.isLt; dsimp [HT_LAYERS] at this; omega
    have htr64 : tr.val < 2 ^ 64 := lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
    have hle9 : layerHp l.val ≤ 9 := by unfold layerHp; split_ifs <;> decide
    have hh65 : h.val + 1 < 65536 := by have := h.isLt; omega
    have hi32 : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    unfold honQ; exact queryAddr_qXmssNode hl256 htr64 hh65 hi32

private theorem honCacheCore_none_of_dom34 (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (q : Query) (hd : queryDomain q = 3 ∨ queryDomain q = 4) :
    honCacheCore hp hn sk q = none := by
  refine honCacheCore_apply_none hp hn sk q fun a _ hq => ?_
  have := congrArg queryDomain hq
  rw [queryDomain_honQ] at this
  cases a <;> (dsimp only at this; rcases hd with h3 | h4 <;> omega)

private theorem honCacheCore_none_of_skPrf_ne (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (q : Query) (cand : Node) (hext : extractSkPrf q = some cand) (hne : cand ≠ hashHiNode sk) :
    honCacheCore hp hn sk q = none ∧ ∀ msg, q ≠ qPrfMsg sk msg := by
  constructor
  · refine honCacheCore_apply_none hp hn sk q fun a _ hq => ?_
    cases a with
    | dom1 x =>
      rcases x with ⟨⟨t0, l0⟩, t, p⟩
      unfold honQ at hq
      rw [← hq, extractSkPrf_qPrfFors] at hext; cases hext; exact hne rfl
    | dom2 x =>
      rcases x with ⟨⟨l, tr, lf⟩, p⟩
      unfold honQ at hq
      rw [← hq, extractSkPrf_qPrfWots] at hext; cases hext; exact hne rfl
    | dom5 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ =>
      have hdom := congrArg queryDomain hq
      rw [queryDomain_honQ] at hdom
      dsimp only at hdom
      unfold extractSkPrf at hext
      dsimp only at hext
      split_ifs at hext with h0 h12
      · omega
      · rcases h12 with h1 | h2 <;> omega
  · intro msg hq; rw [hq, extractSkPrf_qPrfMsg] at hext; cases hext; exact hne rfl

private theorem bv256_eq_of_words' {a b : BitVec 256}
    (h0 : wordOf256 a 0 = wordOf256 b 0) (h1 : wordOf256 a 1 = wordOf256 b 1)
    (h2 : wordOf256 a 2 = wordOf256 b 2) (h3 : wordOf256 a 3 = wordOf256 b 3) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun w : U64 => w.getLsbD i) h0
    simpa [wordOf256, BitVec.getLsbD_extractLsb', h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun w : U64 => w.getLsbD (i - 64)) h1
      have hlt : i - 64 < 64 := by omega
      have hadd : 64 * 1 + (i - 64) = i := by omega
      simpa [wordOf256, BitVec.getLsbD_extractLsb', hlt, hadd] using this
    · by_cases h192 : i < 192
      · have := congrArg (fun w : U64 => w.getLsbD (i - 128)) h2
        have hlt : i - 128 < 64 := by omega
        have hadd : 64 * 2 + (i - 128) = i := by omega
        simpa [wordOf256, BitVec.getLsbD_extractLsb', hlt, hadd] using this
      · have := congrArg (fun w : U64 => w.getLsbD (i - 192)) h3
        have hlt : i - 192 < 64 := by omega
        have hadd : 64 * 3 + (i - 192) = i := by omega
        simpa [wordOf256, BitVec.getLsbD_extractLsb', hlt, hadd] using this

private theorem qPrehash_inj {pk : PublicKey} {m1 m2 : Message}
    (h : qPrehash pk m1 = qPrehash pk m2) : m1 = m2 := by
  have hw : ∀ i : Nat, i < 4 → wordOf256 m1 i = wordOf256 m2 i := by
    intro i hi
    have hwi : queryWord (qPrehash pk m1) (4 + i) = queryWord (qPrehash pk m2) (4 + i) :=
      congrArg (fun q => queryWord q (4 + i)) h
    have h1 : queryWord (qPrehash pk m1) (4 + i) = wordOf256 m1 i := by
      unfold qPrehash query1
      interval_cases i
      · exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨6, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨7, by decide⟩
    have h2 : queryWord (qPrehash pk m2) (4 + i) = wordOf256 m2 i := by
      unfold qPrehash query1
      interval_cases i
      · exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨6, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨7, by decide⟩
    rw [← h1, ← h2, hwi]
  exact bv256_eq_of_words' (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (hw 3 (by decide))

private theorem qPrfMsg_inj {sk : SecretKey} {m1 m2 : Message}
    (h : qPrfMsg sk m1 = qPrfMsg sk m2) : m1 = m2 := by
  have hw : ∀ i : Nat, i < 4 → wordOf256 m1 i = wordOf256 m2 i := by
    intro i hi
    have hwi : queryWord (qPrfMsg sk m1) (4 + i) = queryWord (qPrfMsg sk m2) (4 + i) :=
      congrArg (fun q => queryWord q (4 + i)) h
    have h1 : queryWord (qPrfMsg sk m1) (4 + i) = wordOf256 m1 i := by
      unfold qPrfMsg query1
      interval_cases i
      · exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨6, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨7, by decide⟩
    have h2 : queryWord (qPrfMsg sk m2) (4 + i) = wordOf256 m2 i := by
      unfold qPrfMsg query1
      interval_cases i
      · exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨6, by decide⟩
      · exact queryWord_queryOfWords (k := 0) _ ⟨7, by decide⟩
    rw [← h1, ← h2, hwi]
  exact bv256_eq_of_words' (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (hw 3 (by decide))

private theorem hdrF3_qWotsDigest (l tree leaf c : Nat) (root : Node) (hc : c < 2 ^ 32) :
    hdrF3 (queryWord (qWotsDigest l tree leaf c root) 0) = c := by
  have hw0 : queryWord (qWotsDigest l tree leaf c root) 0 = hdr0 5 l leaf c := by
    unfold qWotsDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩
  rw [hw0, hdrF3_hdr0, Nat.mod_eq_of_lt hc]

attribute [local irreducible] qPrfMsg qPrfFors qPrfWots qPrehash qMsgDigest qWotsDigest
  qForsLeaf qForsNode qForsCompress qWotsChain qWotsCompress qXmssNode
  pubForsNodeVal pubXmssNodeVal pubChildRoot pubGrindWots winCtr

/-- Exact characterization of `honCacheCore hp hn sk q` for every branch of `classifyQuery hp q`. -/
private theorem classifyQuery_spec (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (q : Query) :
    match classifyQuery hp q with
    | .skPrf cand =>
      (cand ≠ hashHiNode sk → honCacheCore hp hn sk q = none ∧ ∀ msg, q ≠ qPrfMsg sk msg) ∧
      queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧ queryAddr q = none
    | .dom3 =>
      honCacheCore hp hn sk q = none ∧ queryDomain q = 3 ∧ queryAddr q = none ∧ ∀ msg, q ≠ qPrfMsg sk msg
    | .dom4 mH r =>
      honCacheCore hp hn sk q = none ∧ queryDomain q = 4 ∧ extractDom4 q = (mH, r) ∧
      queryAddr q = none ∧ ∀ msg, q ≠ qPrfMsg sk msg
    | .pubHon ans =>
      honCacheCore hp hn sk q = some ans ∧ queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧
      (∀ msg, q ≠ qPrfMsg sk msg) ∧
      (∀ fa, q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa))) ∧
      (∀ ws : WotsStepAddr, q ≠ qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)))
    | .pubOther _tgt =>
      honCacheCore hp hn sk q = none ∧ queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧
      (∀ msg, q ≠ qPrfMsg sk msg) ∧
      (∀ fa, q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa))) ∧
      (∀ ws : WotsStepAddr, q ≠ qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)))
    | .dom6 fa cand ans =>
      queryAddr q = some (.dom6 fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val) ∧
      cand = extractNode23 q ∧ ans = hp (.dom6 fa) ∧
      queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧ (∀ msg, q ≠ qPrfMsg sk msg) ∧
      (q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) →
        honCacheCore hp hn sk q = some ans) ∧
      (q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) →
        honCacheCore hp hn sk q = none)
    | .dom9 wc step cand =>
      queryAddr q = some (.dom9 wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val) ∧
      cand = extractNode23 q ∧
      queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧ (∀ msg, q ≠ qPrfMsg sk msg) ∧
      (q = qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val (hn (.wotsVal ⟨wc, step⟩)) →
        honCacheCore hp hn sk q = some (honEquiv (hp, hn) (.dom9 ⟨wc, step⟩))) ∧
      (q ≠ qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val (hn (.wotsVal ⟨wc, step⟩)) →
        honCacheCore hp hn sk q = none)
    | .other =>
      honCacheCore hp hn sk q = none ∧ queryDomain q ≠ 3 ∧ queryDomain q ≠ 4 ∧
      (∀ msg, q ≠ qPrfMsg sk msg) ∧
      (∀ a, queryAddr q = some a → ¬ TreeAddrInBounds a) := by
  have hne_prfMsg : ∀ q' : Query, extractSkPrf q' = none → ∀ msg, q' ≠ qPrfMsg sk msg := by
    intro q' hnone msg heq; rw [heq, extractSkPrf_qPrfMsg] at hnone; cases hnone
  have hqa_none_of_dom : ∀ q' : Query, queryDomain q' < 5 → queryAddr q' = none := by
    intro q' hlt; unfold queryAddr; unfold queryDomain at hlt
    dsimp only
    have hlt' : hdrDom (queryWord q' 0) < 5 := hlt
    split_ifs <;> first | rfl | omega
  unfold classifyQuery
  cases hext : extractSkPrf q with
  | some cand =>
    have hdom : queryDomain q = 0 ∨ queryDomain q = 1 ∨ queryDomain q = 2 := by
      unfold extractSkPrf at hext; dsimp only at hext
      split_ifs at hext with h0 h12
      · exact Or.inl h0
      · exact Or.inr h12
    refine ⟨fun hne => honCacheCore_none_of_skPrf_ne hp hn sk q cand hext hne,
      by omega, by omega, hqa_none_of_dom q (by omega)⟩
  | none =>
    by_cases hd3 : queryDomain q = 3
    · rw [if_pos hd3]
      exact ⟨honCacheCore_none_of_dom34 hp hn sk q (Or.inl hd3), hd3,
        hqa_none_of_dom q (by omega), hne_prfMsg q hext⟩
    · by_cases hd4 : queryDomain q = 4
      · rw [if_neg hd3, if_pos hd4]
        exact ⟨honCacheCore_none_of_dom34 hp hn sk q (Or.inr hd4), hd4, rfl,
          hqa_none_of_dom q (by omega), hne_prfMsg q hext⟩
      · rw [if_neg hd3, if_neg hd4]
        have hdom_ne_of_qa : ∀ a, queryAddr q = some a →
            (∀ fa, a ≠ .dom6 fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val →
              q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa))) ∧
            (∀ ws : WotsStepAddr, a ≠ .dom9 ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val →
              q ≠ qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws))) := by
          intro a hqa
          constructor
          · intro fa hne hq
            have h1 := congrArg queryAddr hq
            rw [hqa, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ] at h1
            cases h1; exact hne rfl
          · intro ws hne hq
            have h1 := congrArg queryAddr hq
            rw [hqa, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ] at h1
            cases h1; exact hne rfl
        cases hqa : queryAddr q with
        | none =>
          refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
            fun _ h => by cases h⟩
          cases a with
          | dom1 x =>
            rcases x with ⟨⟨t0, l0⟩, t, p⟩
            unfold honQ at hq; rw [← hq, extractSkPrf_qPrfFors] at hext; cases hext
          | dom2 x =>
            rcases x with ⟨⟨l, tr, lf⟩, p⟩
            unfold honQ at hq; rw [← hq, extractSkPrf_qPrfWots] at hext; cases hext
          | dom5 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ =>
            have h1 := congrArg queryAddr hq
            rw [queryAddr_honQ, hqa] at h1; cases h1
        | some addr =>
          cases addr with
          | dom5 l tree leaf =>
            by_cases hl : l < HT_LAYERS
            · by_cases ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l)
              · by_cases hlf : leaf < 2 ^ layerHp l
                · simp only [hl, ht, hlf, ↓reduceDIte]
                  let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
                  let c := hdrF3 (queryWord q 0)
                  by_cases hc : c < WOTS_MAX_CTR ∧ c ≤ winCtr hp htl ∧
                      q = qWotsDigest l tree leaf c (pubChildRoot hp htl)
                  · rw [dif_pos hc]
                    refine ⟨?_, hd3, hd4, hne_prfMsg q hext,
                      (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro h; cases h),
                      (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro h; cases h)⟩
                    have hqeq : q = honQ sk (honEquiv (hp, hn)) (.dom5 (htl, ⟨c, hc.1⟩)) := by
                      rw [honQ_honEquiv_dom5]; exact hc.2.2
                    have hk : keepHon hp (.dom5 (htl, ⟨c, hc.1⟩)) = true := by
                      simp [keepHon, hc.2.1]
                    have hcong : ∀ q1 q2 : Query, q1 = q2 → honCacheCore hp hn sk q1 = honCacheCore hp hn sk q2 := by
                      rintro _ _ rfl; rfl
                    exact (hcong _ _ hqeq).trans (honCacheCore_apply_kept hp hn sk (.dom5 (htl, ⟨c, hc.1⟩)) hk)
                  · rw [dif_neg hc]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a hk hq => ?_,
                      hd3, hd4, hne_prfMsg q hext,
                      (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro h; cases h),
                      (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro h; cases h)⟩
                    cases a with
                    | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ =>
                      have h1 := congrArg queryAddr hq
                      rw [queryAddr_honQ, hqa] at h1; cases h1
                    | dom5 x =>
                      rcases x with ⟨htl', c'⟩
                      have h1 := congrArg queryAddr hq
                      rw [queryAddr_honQ, hqa] at h1; cases h1
                      have hhtl : htl' = htl := by
                        rcases htl' with ⟨l', tr', lf'⟩
                        refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
                      rw [hhtl] at hq hk
                      rw [honQ_honEquiv_dom5] at hq
                      have hce : c = c'.val := by
                        dsimp only [c]; rw [← hq]
                        exact hdrF3_qWotsDigest _ _ _ _ _ (lt_of_lt_of_le c'.isLt (by decide))
                      have hkle : c'.val ≤ winCtr hp htl := by
                        dsimp only [keepHon] at hk; exact of_decide_eq_true hk
                      exact hc ⟨hce ▸ c'.isLt, hce ▸ hkle, hce ▸ hq.symm⟩
                · simp only [hl, ht, hlf, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hlf hib.2.2⟩
                  cases a with
                  | dom5 x =>
                    rcases x with ⟨⟨l', tr', lf'⟩, _⟩
                    have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                    exact hlf lf'.isLt
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [hl, ht, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact ht hib.2.1⟩
                cases a with
                | dom5 x =>
                  rcases x with ⟨⟨l', tr', lf'⟩, _⟩
                  have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                  exact ht tr'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [hl, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact hl hib.1⟩
              cases a with
              | dom5 x =>
                rcases x with ⟨⟨l', tr', lf'⟩, _⟩
                have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                exact hl l'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom6 tree0 leaf0 t idx =>
            by_cases ht : tree0 < 2 ^ (HT_HEIGHT - 9)
            · by_cases hlf : leaf0 < 512
              · by_cases hft : t < FORS_TREES
                · by_cases hidx : idx < 2 ^ FORS_HEIGHT
                  · dsimp only; rw [dif_pos ht, dif_pos hlf, dif_pos hft, dif_pos hidx]
                    let fa : ForsLeafAddr := ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩)
                    refine ⟨rfl, rfl, rfl, hd3, hd4, hne_prfMsg q hext, fun hq => ?_, fun hne => ?_⟩
                    · have h1 : q = honQ sk (honEquiv (hp, hn)) (.dom6 fa) := by
                        rw [honQ_honEquiv_dom6]; exact hq
                      rw [h1]; exact honCacheCore_apply_kept hp hn sk (.dom6 fa) rfl
                    · refine honCacheCore_apply_none hp hn sk q fun a _ hq => ?_
                      cases a with
                      | dom6 fa' =>
                        rcases fa' with ⟨⟨t0', l0'⟩, t', i'⟩
                        have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                        have hfe : ((t0', l0'), t', i') = fa :=
                          Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
                        rw [hfe, honQ_honEquiv_dom6] at hq
                        exact hne hq.symm
                      | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                  · simp only [ht, hlf, hft, hidx, ↓reduceDIte]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                      fun a' ha' hib => by cases ha'; exact hidx hib.2.2.2⟩
                    cases a with
                    | dom6 x => rcases x with ⟨⟨_, _⟩, _, i'⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hidx i'.isLt
                    | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                · simp only [ht, hlf, hft, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hft hib.2.2.1⟩
                  cases a with
                  | dom6 x => rcases x with ⟨⟨_, _⟩, t', _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hft t'.isLt
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [ht, hlf, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact hlf hib.2.1⟩
                cases a with
                | dom6 x => rcases x with ⟨⟨_, l0'⟩, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hlf l0'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [ht, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact ht hib.1⟩
              cases a with
              | dom6 x => rcases x with ⟨⟨t0', _⟩, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht t0'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom7 tree0 leaf0 t h idx =>
            by_cases ht : tree0 < 2 ^ (HT_HEIGHT - 9)
            · by_cases hlf : leaf0 < 512
              · by_cases hft : t < FORS_TREES
                · by_cases hh1 : 1 ≤ h
                  · by_cases hh2 : h ≤ FORS_HEIGHT
                    · by_cases hidx : idx < 2 ^ (FORS_HEIGHT - h)
                      · simp only [ht, hlf, hft, hh1, hh2, hidx, ↓reduceDIte]
                        let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
                        let t' : Fin FORS_TREES := ⟨t, hft⟩
                        let h' : Fin FORS_HEIGHT := ⟨h - 1, by omega⟩
                        let idx' : Fin (2 ^ (FORS_HEIGHT - 1 - h'.val)) :=
                          ⟨idx, by have heq : FORS_HEIGHT - 1 - h'.val = FORS_HEIGHT - h := by dsimp [h']; omega
                                   rwa [heq]⟩
                        let addr7 : ForsNodeAddr := (pos0, t', ⟨h', idx'⟩)
                        have hq_hon : honQ sk (honEquiv (hp, hn)) (.dom7 addr7) =
                            qForsNode tree0 leaf0 t h idx
                              (pubForsNodeVal hp pos0 t' h'.val (by dsimp [h']; omega) (2 * idx) (by
                                have hexp : FORS_HEIGHT - h'.val = (FORS_HEIGHT - h) + 1 := by dsimp [h']; omega
                                rw [hexp, Nat.pow_succ']; omega))
                              (pubForsNodeVal hp pos0 t' h'.val (by dsimp [h']; omega) (2 * idx + 1) (by
                                have hexp : FORS_HEIGHT - h'.val = (FORS_HEIGHT - h) + 1 := by dsimp [h']; omega
                                rw [hexp, Nat.pow_succ']; omega)) := by
                          unfold honQ; dsimp only [addr7, pos0, t', h', idx']
                          have hadd : h - 1 + 1 = h := by omega
                          simp only [hadd, fForsNodeVal_honEquiv]
                        by_cases hqeq : q = honQ sk (honEquiv (hp, hn)) (.dom7 addr7)
                        · rw [hq_hon] at hqeq
                          rw [if_pos hqeq]
                          refine ⟨?_, hd3, hd4, hne_prfMsg q hext,
                            (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                            (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                          rw [← hq_hon] at hqeq; rw [hqeq]
                          exact honCacheCore_apply_kept hp hn sk (.dom7 addr7) rfl
                        · rw [hq_hon] at hqeq
                          rw [if_neg hqeq]
                          refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                            (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                            (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                          cases a with
                          | dom7 x =>
                            rcases x with ⟨⟨t0', l0'⟩, t1, ⟨h1, i1⟩⟩
                            have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                            have hfe : ((t0', l0'), t1, ⟨h1, i1⟩) = addr7 := by
                              refine Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
                                (Prod.ext (Fin.ext rfl) (Sigma.ext (Fin.ext (by dsimp [addr7, h'])) ?_))
                              exact heq_of_eq (Fin.ext rfl)
                            rw [hfe, hq_hon] at hq; exact hqeq hq.symm
                          | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                      · simp only [ht, hlf, hft, hh1, hh2, hidx, ↓reduceDIte]
                        refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                          fun a' ha' hib => by cases ha'; exact hidx hib.2.2.2.2.2⟩
                        cases a with
                        | dom7 x =>
                          rcases x with ⟨⟨_, _⟩, _, ⟨h1, i1⟩⟩
                          have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                          have heq : FORS_HEIGHT - 1 - h1.val = FORS_HEIGHT - (h1.val + 1) := by omega
                          exact hidx (heq ▸ i1.isLt)
                        | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                    · simp only [ht, hlf, hft, hh1, hh2, ↓reduceDIte]
                      refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                        fun a' ha' hib => by cases ha'; exact hh2 hib.2.2.2.2.1⟩
                      cases a with
                      | dom7 x =>
                        rcases x with ⟨⟨_, _⟩, _, ⟨h1, _⟩⟩
                        have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                        exact hh2 (Nat.succ_le_of_lt h1.isLt)
                      | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                  · simp only [ht, hlf, hft, hh1, ↓reduceDIte]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                      fun a' ha' hib => by cases ha'; exact hh1 hib.2.2.2.1⟩
                    cases a with
                    | dom7 x =>
                      rcases x with ⟨⟨_, _⟩, _, ⟨h1, _⟩⟩
                      have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                      exact hh1 (Nat.succ_pos _)
                    | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                · simp only [ht, hlf, hft, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hft hib.2.2.1⟩
                  cases a with
                  | dom7 x => rcases x with ⟨⟨_, _⟩, t1, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hft t1.isLt
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [ht, hlf, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact hlf hib.2.1⟩
                cases a with
                | dom7 x => rcases x with ⟨⟨_, l0'⟩, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hlf l0'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [ht, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact ht hib.1⟩
              cases a with
              | dom7 x => rcases x with ⟨⟨t0', _⟩, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht t0'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom8 tree0 leaf0 =>
            by_cases ht : tree0 < 2 ^ (HT_HEIGHT - 9)
            · by_cases hlf : leaf0 < 512
              · simp only [ht, hlf, ↓reduceDIte]
                let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
                have hq_hon : honQ sk (honEquiv (hp, hn)) (.dom8 pos0) =
                    qForsCompress tree0 leaf0 fun t =>
                      pubForsNodeVal hp pos0 t FORS_HEIGHT le_rfl 0 (by simp) := by
                  unfold honQ; dsimp only [pos0]
                  congr 1; funext t; exact fForsNodeVal_honEquiv hp hn pos0 t FORS_HEIGHT le_rfl 0 (by simp)
                by_cases hqeq : q = honQ sk (honEquiv (hp, hn)) (.dom8 pos0)
                · rw [hq_hon] at hqeq
                  rw [if_pos hqeq]
                  refine ⟨?_, hd3, hd4, hne_prfMsg q hext,
                    (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                    (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                  rw [← hq_hon] at hqeq; rw [hqeq]
                  exact honCacheCore_apply_kept hp hn sk (.dom8 pos0) rfl
                · rw [hq_hon] at hqeq
                  rw [if_neg hqeq]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                    (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                  cases a with
                  | dom8 x =>
                    rcases x with ⟨t0', l0'⟩
                    have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                    have hfe : (t0', l0') = pos0 := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
                    rw [hfe, hq_hon] at hq; exact hqeq hq.symm
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [ht, hlf, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact hlf hib.2⟩
                cases a with
                | dom8 x => rcases x with ⟨_, l0'⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hlf l0'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [ht, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact ht hib.1⟩
              cases a with
              | dom8 x => rcases x with ⟨t0', _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht t0'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom9 l tree leaf j step =>
            by_cases hl : l < HT_LAYERS
            · by_cases ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l)
              · by_cases hlf : leaf < 2 ^ layerHp l
                · by_cases hj : j < WOTS_LEN
                  · by_cases hstep : step < wotsMaxDigit j
                    · dsimp only; rw [dif_pos hl, dif_pos ht, dif_pos hlf, dif_pos hj, dif_pos hstep]
                      let wc : WotsChainAddr := (⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩)
                      let stp : Fin (wotsMaxDigit wc.2.val) := ⟨step, hstep⟩
                      refine ⟨rfl, rfl, hd3, hd4, hne_prfMsg q hext, fun hq => ?_, fun hne => ?_⟩
                      · have h1 : q = honQ sk (honEquiv (hp, hn)) (.dom9 ⟨wc, stp⟩) := by
                          rw [honQ_honEquiv_dom9]; exact hq
                        rw [h1]; exact honCacheCore_apply_kept hp hn sk (.dom9 ⟨wc, stp⟩) rfl
                      · refine honCacheCore_apply_none hp hn sk q fun a _ hq => ?_
                        cases a with
                        | dom9 ws' =>
                          rcases ws' with ⟨⟨⟨l', tr', lf'⟩, j'⟩, s'⟩
                          have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                          have hwc : (⟨l', tr', lf'⟩, j') = wc :=
                            Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
                          have hfe : (⟨(⟨l', tr', lf'⟩, j'), s'⟩ : WotsStepAddr) = ⟨wc, stp⟩ :=
                            Sigma.ext hwc (heq_of_eq (Fin.ext rfl))
                          rw [hfe, honQ_honEquiv_dom9] at hq
                          exact hne hq.symm
                        | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                    · simp only [hl, ht, hlf, hj, hstep, ↓reduceDIte]
                      refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                        fun a' ha' hib => by cases ha'; exact hstep hib.2.2.2.2⟩
                      cases a with
                      | dom9 x => rcases x with ⟨⟨_, _⟩, s'⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hstep s'.isLt
                      | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                  · simp only [hl, ht, hlf, hj, ↓reduceDIte]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                      fun a' ha' hib => by cases ha'; exact hj hib.2.2.2.1⟩
                    cases a with
                    | dom9 x => rcases x with ⟨⟨_, j'⟩, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hj j'.isLt
                    | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                · simp only [hl, ht, hlf, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hlf hib.2.2.1⟩
                  cases a with
                  | dom9 x => rcases x with ⟨⟨⟨_, _, lf'⟩, _⟩, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hlf lf'.isLt
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [hl, ht, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact ht hib.2.1⟩
                cases a with
                | dom9 x => rcases x with ⟨⟨⟨_, tr', _⟩, _⟩, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht tr'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [hl, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact hl hib.1⟩
              cases a with
              | dom9 x => rcases x with ⟨⟨⟨l', _, _⟩, _⟩, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hl l'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom10 l tree leaf =>
            by_cases hl : l < HT_LAYERS
            · by_cases ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l)
              · by_cases hlf : leaf < 2 ^ layerHp l
                · simp only [hl, ht, hlf, ↓reduceDIte]
                  let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
                  have hq_hon := honQ_honEquiv_dom10 hp hn sk htl
                  by_cases hqeq : q = honQ sk (honEquiv (hp, hn)) (.dom10 htl)
                  · rw [hq_hon] at hqeq
                    rw [if_pos hqeq]
                    refine ⟨?_, hd3, hd4, hne_prfMsg q hext,
                      (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                      (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                    rw [← hq_hon] at hqeq; rw [hqeq]
                    exact honCacheCore_apply_kept hp hn sk (.dom10 htl) rfl
                  · rw [hq_hon] at hqeq
                    rw [if_neg hqeq]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                      (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                      (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                    cases a with
                    | dom10 x =>
                      rcases x with ⟨l', tr', lf'⟩
                      have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                      have hfe : (⟨l', tr', lf'⟩ : HtLeafAddr) = htl :=
                        Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
                      rw [hfe, hq_hon] at hq; exact hqeq hq.symm
                    | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                · simp only [hl, ht, hlf, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hlf hib.2.2⟩
                  cases a with
                  | dom10 x => rcases x with ⟨_, _, lf'⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hlf lf'.isLt
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [hl, ht, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact ht hib.2.1⟩
                cases a with
                | dom10 x => rcases x with ⟨_, tr', _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht tr'.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [hl, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact hl hib.1⟩
              cases a with
              | dom10 x => rcases x with ⟨l', _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hl l'.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
          | dom11 l tree h idx =>
            by_cases hl : l < HT_LAYERS
            · by_cases ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l)
              · by_cases hh1 : 1 ≤ h
                · by_cases hh2 : h ≤ layerHp l
                  · by_cases hidx : idx < 2 ^ (layerHp l - h)
                    · simp only [hl, ht, hh1, hh2, hidx, ↓reduceDIte]
                      let l' : Fin HT_LAYERS := ⟨l, hl⟩
                      let tree' : Fin (2 ^ (HT_HEIGHT - layerShift l - layerHp l)) := ⟨tree, ht⟩
                      let h' : Fin (layerHp l) := ⟨h - 1, by omega⟩
                      let idx' : Fin (2 ^ (layerHp l - 1 - h'.val)) :=
                        ⟨idx, by have heq : layerHp l - 1 - h'.val = layerHp l - h := by dsimp [h']; omega
                                 rwa [heq]⟩
                      let addr11 : XmssNodeAddr := ⟨l', tree', h', idx'⟩
                      have hq_hon : honQ sk (honEquiv (hp, hn)) (.dom11 addr11) =
                          qXmssNode l tree h idx
                            (pubXmssNodeVal hp l' tree' h'.val (by dsimp [l', h']; omega) (2 * idx) (by
                              have hexp : layerHp l - h'.val = (layerHp l - h) + 1 := by dsimp [h']; omega
                              dsimp [l']; rw [hexp, Nat.pow_succ']; omega))
                            (pubXmssNodeVal hp l' tree' h'.val (by dsimp [l', h']; omega) (2 * idx + 1) (by
                              have hexp : layerHp l - h'.val = (layerHp l - h) + 1 := by dsimp [h']; omega
                              dsimp [l']; rw [hexp, Nat.pow_succ']; omega)) := by
                        unfold honQ; dsimp only [addr11, l', tree', h', idx']
                        have hadd : h - 1 + 1 = h := by omega
                        simp only [hadd, fXmssNodeVal_honEquiv]
                      by_cases hqeq : q = honQ sk (honEquiv (hp, hn)) (.dom11 addr11)
                      · rw [hq_hon] at hqeq
                        rw [if_pos hqeq]
                        refine ⟨?_, hd3, hd4, hne_prfMsg q hext,
                          (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                          (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                        rw [← hq_hon] at hqeq; rw [hqeq]
                        exact honCacheCore_apply_kept hp hn sk (.dom11 addr11) rfl
                      · rw [hq_hon] at hqeq
                        rw [if_neg hqeq]
                        refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                          (hdom_ne_of_qa _ hqa).1 |> fun f fa => f fa (by intro e; cases e),
                          (hdom_ne_of_qa _ hqa).2 |> fun f ws => f ws (by intro e; cases e)⟩
                        cases a with
                        | dom11 x =>
                          rcases x with ⟨l1, tr1, h1, i1⟩
                          have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                          have hfe : (⟨l1, tr1, h1, i1⟩ : XmssNodeAddr) = addr11 := by
                            refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl)
                              (Sigma.ext (Fin.ext (by dsimp [addr11, h'])) (heq_of_eq (Fin.ext rfl)))))
                          rw [hfe, hq_hon] at hq; exact hqeq hq.symm
                        | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                    · simp only [hl, ht, hh1, hh2, hidx, ↓reduceDIte]
                      refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                        fun a' ha' hib => by cases ha'; exact hidx hib.2.2.2.2⟩
                      cases a with
                      | dom11 x =>
                        rcases x with ⟨l1, _, h1, i1⟩
                        have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq
                        have heq : layerHp l1.val - 1 - h1.val = layerHp l1.val - (h1.val + 1) := by omega
                        exact hidx (heq ▸ i1.isLt)
                      | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                  · simp only [hl, ht, hh1, hh2, ↓reduceDIte]
                    refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                      fun a' ha' hib => by cases ha'; exact hh2 hib.2.2.2.1⟩
                    cases a with
                    | dom11 x => rcases x with ⟨_, _, h1, _⟩; have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq; exact hh2 (Nat.succ_le_of_lt h1.isLt)
                    | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
                · simp only [hl, ht, hh1, ↓reduceDIte]
                  refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                    fun a' ha' hib => by cases ha'; exact hh1 hib.2.2.1⟩
                  cases a with
                  | dom11 x => rcases x with ⟨_, _, h1, _⟩; have h1eq := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1eq; cases h1eq; exact hh1 (Nat.succ_pos _)
                  | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
              · simp only [hl, ht, ↓reduceDIte]
                refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                  fun a' ha' hib => by cases ha'; exact ht hib.2.1⟩
                cases a with
                | dom11 x => rcases x with ⟨_, tr1, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact ht tr1.isLt
                | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1
            · simp only [hl, ↓reduceDIte]
              refine ⟨honCacheCore_apply_none hp hn sk q fun a _ hq => ?_, hd3, hd4, hne_prfMsg q hext,
                fun a' ha' hib => by cases ha'; exact hl hib.1⟩
              cases a with
              | dom11 x => rcases x with ⟨l1, _, _, _⟩; have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1; exact hl l1.isLt
              | _ => have h1 := congrArg queryAddr hq; rw [queryAddr_honQ, hqa] at h1; cases h1

/-! ### 3. Coupling Invariant `CoupleInv` & `prob_G1_le_blindGameEager` -/

/-- Binding-safety condition for a single `(q, v)` entry in `st.c`. -/
def BindSafeEntry (hp : PubTable) (hn : NodeTable) (ng : Finset (NodeAddr × Node))
    (q : Query) (v : BitVec 256) : Prop :=
  ∀ a : TreeAddr, queryAddr q = some a → TreeAddrInBounds a →
    match a with
    | .dom5 l tree leaf =>
      ∀ (hl : l < HT_LAYERS) (ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l))
        (hlf : leaf < 2 ^ layerHp l) wctr d,
        pubGrindWots hp ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩ = some (wctr, d) →
        q ≠ qWotsDigest l tree leaf wctr.toNat (pubChildRoot hp ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩) →
        hashLoNode v ≠ d
    | .dom6 tree0 leaf0 t idx =>
      ∀ (ht : tree0 < 2 ^ (HT_HEIGHT - 9)) (hlf : leaf0 < 512)
        (hft : t < FORS_TREES) (hidx : idx < 2 ^ FORS_HEIGHT),
        q ≠ qForsLeaf tree0 leaf0 t idx (hn (.forsSk ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩))) →
        hashLoNode v ≠ hashLoNode (hp (.dom6 ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩)))
    | .dom7 tree0 leaf0 t h idx =>
      ∀ (ht : tree0 < 2 ^ (HT_HEIGHT - 9)) (hlf : leaf0 < 512)
        (hft : t < FORS_TREES) (hh1 : 1 ≤ h) (hh2 : h ≤ FORS_HEIGHT)
        (hidx : idx < 2 ^ (FORS_HEIGHT - h)),
        q ≠ qForsNode tree0 leaf0 t h idx
          (pubForsNodeVal hp (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) ⟨t, hft⟩ (h - 1) (by omega) (2 * idx) (by
            have hexp : FORS_HEIGHT - (h - 1) = (FORS_HEIGHT - h) + 1 := by omega
            rw [hexp, Nat.pow_succ']; omega))
          (pubForsNodeVal hp (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) ⟨t, hft⟩ (h - 1) (by omega) (2 * idx + 1) (by
            have hexp : FORS_HEIGHT - (h - 1) = (FORS_HEIGHT - h) + 1 := by omega
            rw [hexp, Nat.pow_succ']; omega)) →
        hashLoNode v ≠ hashLoNode (hp (.dom7 ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩,
          ⟨⟨h - 1, by omega⟩, ⟨idx, by
            have heq : FORS_HEIGHT - 1 - (h - 1) = FORS_HEIGHT - h := by omega
            rwa [heq]⟩⟩)))
    | .dom8 tree0 leaf0 =>
      ∀ (ht : tree0 < 2 ^ (HT_HEIGHT - 9)) (hlf : leaf0 < 512),
        q ≠ qForsCompress tree0 leaf0 (fun t => pubForsNodeVal hp (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) t FORS_HEIGHT le_rfl 0 (by simp)) →
        hashLoNode v ≠ hashLoNode (hp (.dom8 (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)))
    | .dom9 l tree leaf j step =>
      ∀ (hl : l < HT_LAYERS) (ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l))
        (hlf : leaf < 2 ^ layerHp l) (hj : j < WOTS_LEN) (hstep : step < wotsMaxDigit j),
        q ≠ qWotsChain l tree leaf j step (hn (.wotsVal ⟨(⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩), ⟨step, hstep⟩⟩)) →
        if hs1 : step + 1 < wotsMaxDigit j then
          let naNext := NodeAddr.wotsVal ⟨(⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩), ⟨step + 1, hs1⟩⟩
          hashLoNode v ≠ hn naNext ∨ (naNext, hn naNext) ∈ ng
        else
          hashLoNode v ≠ hashLoNode (hp (.dom9End (⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩)))
    | .dom10 l tree leaf =>
      ∀ (hl : l < HT_LAYERS) (ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l))
        (hlf : leaf < 2 ^ layerHp l),
        q ≠ qWotsCompress l tree leaf (fun j => hashLoNode (hp (.dom9End (⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, j)))) →
        hashLoNode v ≠ hashLoNode (hp (.dom10 ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩))
    | .dom11 l tree h idx =>
      ∀ (hl : l < HT_LAYERS) (ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l))
        (hh1 : 1 ≤ h) (hh2 : h ≤ layerHp l) (hidx : idx < 2 ^ (layerHp l - h)),
        q ≠ qXmssNode l tree h idx
          (pubXmssNodeVal hp ⟨l, hl⟩ ⟨tree, ht⟩ (h - 1) (by dsimp only; omega) (2 * idx) (by
            have hexp : layerHp l - (h - 1) = (layerHp l - h) + 1 := by omega
            dsimp only; rw [hexp, Nat.pow_succ']; omega))
          (pubXmssNodeVal hp ⟨l, hl⟩ ⟨tree, ht⟩ (h - 1) (by dsimp only; omega) (2 * idx + 1) (by
            have hexp : layerHp l - (h - 1) = (layerHp l - h) + 1 := by omega
            dsimp only; rw [hexp, Nat.pow_succ']; omega)) →
        hashLoNode v ≠ hashLoNode (hp (.dom11 ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨h - 1, by dsimp only; omega⟩, ⟨idx, by
          have heq : layerHp l - 1 - (h - 1) = layerHp l - h := by omega
          dsimp only; rwa [heq]⟩⟩))

/-- Full coupling invariant between `G1` (`c1`, `log`) and `blindGameEager` (`st`). -/
structure CoupleInv (sk : SecretKey) (hp : PubTable) (hn : NodeTable) (tape : Tape)
    (c1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes) : Prop where
  extCore : CacheExtends (honCacheCore hp hn sk) c1
  cAgree : CacheExtends st.c c1
  cCover : ∀ q v, c1 q = some v →
    honCacheCore hp hn sk q = some v ∨ st.c q = some v ∨
      ∃ m r, q = qPrfMsg sk m ∧ st.rMap m = some r ∧ hashLoNode v = r
  ncAgree : ∀ na u, st.nc na = some u → hn na = u
  rMapSync : ∀ m, match st.rMap m with
    | none => c1 (qPrfMsg sk m) = none
    | some r => ∃ v0, c1 (qPrfMsg sk m) = some v0 ∧ hashLoNode v0 = r
  rMapDone : ∀ m r, st.rMap m = some r →
    ∃ mHash, st.c (qPrehash (pubPk hp) m) = some mHash ∧
      ((∀ c < POW_MAX_CTR, ∃ v, st.c (qMsgDigest c r mHash) = some v ∧ powOk v = false) ∨
       (∃ gCtr : BitVec 32, gCtr.toNat < POW_MAX_CTR ∧
         ∃ dig, st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧
           powOk dig = true ∧
           (∀ c' < gCtr.toNat, ∃ v', st.c (qMsgDigest c' r mHash) = some v' ∧ powOk v' = false) ∧
           (∃ slot : Fin LIFETIME,
             (tape slot).1.val = digestPos dig ∧
             ∀ k : Fin FORS_TREES, ((tape slot).2 k).val = digestForsIdx dig k.val) ∧
           (∀ sig, makeSigOpt hp hn r gCtr dig = some sig → log.Contains m (encodeSig sig))))
  dom3Inj : ∀ (q : Query) (v : BitVec 256), st.c q = some v → queryDomain q = 3 → v ∈ st.dom3Vals
  dom3Unique : ∀ (q1 q2 : Query) (v : BitVec 256), st.c q1 = some v → st.c q2 = some v →
    queryDomain q1 = 3 → queryDomain q2 = 3 → q1 = q2
  dom4Sync : ∀ q v, st.c q = some v → queryDomain q = 4 →
    (∃ m r, st.rMap m = some r ∧
      ∃ mHash, st.c (qPrehash (pubPk hp) m) = some mHash ∧
        ∃ ctr < POW_MAX_CTR, q = qMsgDigest ctr r mHash ∧
          (∀ c' < ctr, ∃ v', st.c (qMsgDigest c' r mHash) = some v' ∧ powOk v' = false) ∧
          (powOk v = true →
            ∃ slot : Fin LIFETIME,
              (tape slot).1.val = digestPos v ∧
              ∀ k : Fin FORS_TREES, ((tape slot).2 k).val = digestForsIdx v k.val) ∧
          (powOk v = true → ∀ sig, makeSigOpt hp hn r (BitVec.ofNat 32 ctr) v = some sig →
            log.Contains m (encodeSig sig))) ∨
    (¬ tapeCovers tape v ∧
      let p := extractDom4 q
      p.1 ∈ st.usedMHashes ∨ p ∈ st.d4Pending)
  usedMHash_spec : ∀ mH ∈ st.usedMHashes,
    ∃ m r, st.rMap m = some r ∧ st.c (qPrehash (pubPk hp) m) = some mH
  logCons : ∀ m sb, log.Contains m sb →
    ∃ r mHash gCtr dig sig,
      st.rMap m = some r ∧
      st.c (qPrehash (pubPk hp) m) = some mHash ∧
      st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧
      gCtr.toNat < POW_MAX_CTR ∧
      powOk dig = true ∧
      (∀ c' < gCtr.toNat, ∃ v', st.c (qMsgDigest c' r mHash) = some v' ∧ powOk v' = false) ∧
      makeSigOpt hp hn r gCtr dig = some sig ∧
      sb = encodeSig sig ∧
      ∃ slot : Fin LIFETIME,
        (tape slot).1.val = digestPos dig ∧
        ∀ k : Fin FORS_TREES, ((tape slot).2 k).val = digestForsIdx dig k.val
  revFors : ∀ fa u, st.nc (.forsSk fa) = some u →
    ∃ m sb, log.Contains m sb ∧
      ∃ r mHash gCtr dig sig,
        st.rMap m = some r ∧
        st.c (qPrehash (pubPk hp) m) = some mHash ∧
        st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧
        makeSigOpt hp hn r gCtr dig = some sig ∧
        sb = encodeSig sig ∧
        layerTree (digestPos dig) 0 = fa.1.1.val ∧
        layerLeaf (digestPos dig) 0 = fa.1.2.val ∧
        digestForsIdx dig fa.2.1.val = fa.2.2.val
  revWots : ∀ ws u, st.nc (.wotsVal ws) = some u →
    ∃ m sb, log.Contains m sb ∧
      ∃ r mHash gCtr dig sig,
        st.rMap m = some r ∧
        st.c (qPrehash (pubPk hp) m) = some mHash ∧
        st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧
        makeSigOpt hp hn r gCtr dig = some sig ∧
        sb = encodeSig sig ∧
        layerTree (digestPos dig) ws.1.1.1.val = ws.1.1.2.1.val ∧
        layerLeaf (digestPos dig) ws.1.1.1.val = ws.1.1.2.2.val ∧
        ∃ wctr d_l, pubGrindWots hp ws.1.1 = some (wctr, d_l) ∧
          wotsDigit d_l ws.1.2.val ≤ ws.2.val
  dom6Safe : ∀ q v, st.c q = some v →
    ∀ fa, q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) →
      st.nc (.forsSk fa) ≠ none ∨ (NodeAddr.forsSk fa, hn (.forsSk fa)) ∈ st.nodeGuesses
  dom9Safe : ∀ q v, st.c q = some v →
    ∀ ws : WotsStepAddr,
      q = qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)) →
      st.nc (.wotsVal ws) ≠ none ∨ (NodeAddr.wotsVal ws, hn (.wotsVal ws)) ∈ st.nodeGuesses
  bindSafe : ∀ q v, st.c q = some v → BindSafeEntry hp hn st.nodeGuesses q v

private theorem bindSafeEntry_mono {hp : PubTable} {hn : NodeTable}
    {ng1 ng2 : Finset (NodeAddr × Node)} (hsub : ng1 ⊆ ng2) {q : Query} {v : BitVec 256}
    (hb : BindSafeEntry hp hn ng1 q v) : BindSafeEntry hp hn ng2 q v := by
  intro a hqa hib
  have h := hb a hqa hib
  cases a with
  | dom5 _ _ _ | dom6 _ _ _ _ | dom7 _ _ _ _ _ | dom8 _ _ | dom10 _ _ _ | dom11 _ _ _ _ => exact h
  | dom9 l tree leaf j step =>
    intro hl ht hlf hj hstep hne
    have h1 := h hl ht hlf hj hstep hne
    by_cases hs1 : step + 1 < wotsMaxDigit j
    · simp only [hs1, ↓reduceDIte] at h1 ⊢
      exact h1.imp id (fun hm => hsub hm)
    · simpa [hs1] using h1

private theorem coupleInv_init (sk : SecretKey) (hp : PubTable) (hn : NodeTable) (tape : Tape) :
    CoupleInv sk hp hn tape (honCacheCore hp hn sk) BlindState.empty [] where
  extCore := CacheExtends.refl _
  cAgree := fun _ _ h => by cases h
  cCover := fun _ _ h => Or.inl h
  ncAgree := fun _ _ h => by cases h
  rMapSync := fun m => by
    dsimp [BlindState.empty]
    exact honCacheCore_apply_none hp hn sk (qPrfMsg sk m) fun a _ hq => by
      have hdom := congrArg queryDomain hq
      rw [queryDomain_honQ, queryDomain_qPrfMsg] at hdom
      cases a <;> (dsimp only at hdom; omega)
  rMapDone := fun _ _ h => by cases h
  dom3Inj := fun _ _ h _ => by cases h
  dom3Unique := fun _ _ _ h _ _ _ => by cases h
  dom4Sync := fun _ _ h _ => by cases h
  usedMHash_spec := fun _ h => by cases h
  logCons := fun _ _ h => by rcases h with ⟨e, he, _⟩; cases he
  revFors := fun _ _ h => by cases h
  revWots := fun _ _ h => by cases h
  dom6Safe := fun _ _ h => by cases h
  dom9Safe := fun _ _ h => by cases h
  bindSafe := fun _ _ h => by cases h

/-- Helper: if `c1` satisfies `CoupleInv`, `st.c q = none`, `honCacheCore hp hn sk q = none`, and
`∀ m, q ≠ qPrfMsg sk m`, then `c1 q = none`. -/
private theorem c1_none_of_inv {sk : SecretKey} {hp : PubTable} {hn : NodeTable} {tape : Tape}
    {c1 : QueryCache HashSpec} {st : BlindState} {log : SigningLog Params.sizes}
    (hinv : CoupleInv sk hp hn tape c1 st log) {q : Query}
    (hst : st.c q = none) (hcore : honCacheCore hp hn sk q = none)
    (hprf : ∀ m, q ≠ qPrfMsg sk m) : c1 q = none := by
  cases h : c1 q with
  | none => rfl
  | some v =>
    rcases hinv.cCover q v h with hc | hs | ⟨m, _, hq, _⟩
    · rw [hcore] at hc; cases hc
    · rw [hst] at hs; cases hs
    · exact absurd hq (hprf m)

/-- Helper: updating `c1` and `st.c` on a fresh non-dom3/4/6/9/bind-safe query preserves `CoupleInv`. -/
private theorem coupleInv_cache_common {sk : SecretKey} {hp : PubTable} {hn : NodeTable} {tape : Tape}
    {c1 : QueryCache HashSpec} {st : BlindState} {log : SigningLog Params.sizes}
    (hinv : CoupleInv sk hp hn tape c1 st log) {q : Query} {v : BitVec 256}
    (hc1_upd : c1 q = none ∨ c1 q = some v)
    (hst_none : st.c q = none)
    (hprf : ∀ m, q ≠ qPrfMsg sk m)
    (hd3 : queryDomain q ≠ 3) (hd4 : queryDomain q ≠ 4)
    (hd6 : ∀ fa, q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) →
      st.nc (.forsSk fa) ≠ none ∨ (NodeAddr.forsSk fa, hn (.forsSk fa)) ∈ st.nodeGuesses)
    (hd9 : ∀ ws : WotsStepAddr,
      q = qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)) →
      st.nc (.wotsVal ws) ≠ none ∨ (NodeAddr.wotsVal ws, hn (.wotsVal ws)) ∈ st.nodeGuesses)
    (hbind : BindSafeEntry hp hn st.nodeGuesses q v) :
    let c1' := match c1 q with | some _ => c1 | none => c1.cacheQuery q v
    CoupleInv sk hp hn tape c1' { st with c := st.c.cacheQuery q v } log := by
  intro c1'
  have hc1'_ext : CacheExtends c1 c1' := by
    intro q' v' hq'
    dsimp only [c1']
    cases h : c1 q with
    | some _ => exact hq'
    | none => exact (CacheExtends.refl c1).cacheQuery_of_none h v q' v' hq'
  have hc1'_q : c1' q = some v := by
    dsimp only [c1']
    cases h : c1 q with
    | some v0 =>
      rcases hc1_upd with hn0 | hs0
      · rw [hn0] at h; cases h
      · rw [hs0] at h; cases h; exact hs0
    | none => simp [QueryCache.cacheQuery]
  have hst'_ext : CacheExtends st.c (st.c.cacheQuery q v) :=
    (CacheExtends.refl st.c).cacheQuery_of_none hst_none v
  refine
    { extCore := fun q' v' h => hc1'_ext q' v' (hinv.extCore q' v' h)
      cAgree := fun q' v' hq' => by
        by_cases he : q' = q
        · subst he; simp [QueryCache.cacheQuery] at hq'; subst hq'; exact hc1'_q
        · simp [QueryCache.cacheQuery, he] at hq'; exact hc1'_ext q' v' (hinv.cAgree q' v' hq')
      cCover := fun q' v' hq' => by
        by_cases he : q' = q
        · subst he; rw [hc1'_q] at hq'; cases hq'; exact Or.inr (Or.inl (by simp [QueryCache.cacheQuery]))
        · have h1 : c1 q' = some v' := by
            dsimp only [c1'] at hq'
            cases h : c1 q with
            | some _ => simpa [h] using hq'
            | none => rw [h] at hq'; simpa [QueryCache.cacheQuery, he] using hq'
          rcases hinv.cCover q' v' h1 with hc | hs | hm
          · exact Or.inl hc
          · exact Or.inr (Or.inl (hst'_ext q' v' hs))
          · exact Or.inr (Or.inr hm)
      ncAgree := hinv.ncAgree
      rMapSync := fun m => by
        have hrm := hinv.rMapSync m
        have hne : qPrfMsg sk m ≠ q := (hprf m).symm
        cases hm : st.rMap m with
        | none =>
          rw [hm] at hrm
          dsimp only [c1']; cases h : c1 q with
          | some _ => exact hrm
          | none => simp [QueryCache.cacheQuery, hne, hrm]
        | some r =>
          rw [hm] at hrm; rcases hrm with ⟨v0, hv0, hlo⟩
          exact ⟨v0, hc1'_ext _ _ hv0, hlo⟩
      rMapDone := fun m r hrm => by
        rcases hinv.rMapDone m r hrm with ⟨mH, hmH, hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog⟩⟩
        · exact ⟨mH, hst'_ext _ _ hmH, Or.inl fun c hc => let ⟨v', hv', hp'⟩ := hall c hc; ⟨v', hst'_ext _ _ hv', hp'⟩⟩
        · exact ⟨mH, hst'_ext _ _ hmH, Or.inr ⟨gCtr, hlt, dig, hst'_ext _ _ hdig, hpow,
            fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hslot, hlog⟩⟩
      dom3Inj := fun q' v' hq' h3 => by
        by_cases he : q' = q
        · subst he; exact absurd h3 hd3
        · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom3Inj q' v' hq' h3
      dom3Unique := fun q1 q2 v' h1 h2 h31 h32 => by
        have he1 : q1 ≠ q := fun e => hd3 (e ▸ h31)
        have he2 : q2 ≠ q := fun e => hd3 (e ▸ h32)
        simp [QueryCache.cacheQuery, he1] at h1
        simp [QueryCache.cacheQuery, he2] at h2
        exact hinv.dom3Unique q1 q2 v' h1 h2 h31 h32
      dom4Sync := fun q' v' hq' h4 => by
        have he : q' ≠ q := fun e => hd4 (e ▸ h4)
        simp [QueryCache.cacheQuery, he] at hq'
        rcases hinv.dom4Sync q' v' hq' h4 with ⟨m, r, hrm, mH, hmH, ctr, hctr, hqe, hprev, rest⟩ | h2
        · exact Or.inl ⟨m, r, hrm, mH, hst'_ext _ _ hmH, ctr, hctr, hqe,
            fun c' hc' => let ⟨v0, hv0, hp0⟩ := hprev c' hc'; ⟨v0, hst'_ext _ _ hv0, hp0⟩, rest⟩
        · exact Or.inr h2
      usedMHash_spec := fun mH hmH => by
        rcases hinv.usedMHash_spec mH hmH with ⟨m, r, hrm, hc⟩
        exact ⟨m, r, hrm, hst'_ext _ _ hc⟩
      logCons := fun m sb hlog => by
        rcases hinv.logCons m sb hlog with ⟨r, mH, gCtr, dig, sig, hrm, hmH, hdig, hlt, hpow, hprev, hms, hsb, hslot⟩
        exact ⟨r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, hlt, hpow,
          fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hms, hsb, hslot⟩
      revFors := fun fa u hu => by
        rcases hinv.revFors fa u hu with ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
        exact ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
      revWots := fun ws u hu => by
        rcases hinv.revWots ws u hu with ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
        exact ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
      dom6Safe := fun q' v' hq' fa hfa => by
        by_cases he : q' = q
        · subst he; exact hd6 fa hfa
        · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom6Safe q' v' hq' fa hfa
      dom9Safe := fun q' v' hq' ws hws => by
        by_cases he : q' = q
        · subst he; exact hd9 ws hws
        · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom9Safe q' v' hq' ws hws
      bindSafe := fun q' v' hq' => by
        by_cases he : q' = q
        · subst he; simp [QueryCache.cacheQuery] at hq'; subst hq'; exact hbind
        · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.bindSafe q' v' hq' }

open Classical in
/-- Coupling lemma for a single hash query (`blindQueryStep` vs `c1`). -/
private theorem couple_blindQueryStep (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (q : Query) (c1 : QueryCache HashSpec) (st : BlindState)
    (log : SigningLog Params.sizes) (hinv : CoupleInv sk hp hn tape c1 st log)
    (k1 : BitVec 256 → QueryCache HashSpec → ProbComp Bool)
    (k2 : BitVec 256 → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hdoomed : ∀ v st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k2 v st' >>= finalCheckWith sk)] = 1)
    (hk : ∀ v c1' st', CoupleInv sk hp hn tape c1' st' log →
      st'.c q = some v → CacheExtends st.c st'.c → CacheExtends c1 c1' →
      Pr[= true | k1 v c1'] ≤ Pr[= true | runNodeEager hn (k2 v st' >>= finalCheckWith sk)]) :
    Pr[= true | match c1 q with
      | some v => k1 v c1
      | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => k1 v (c1.cacheQuery q v)] ≤
    Pr[= true | runNodeEager hn (blindQueryStep hp tape q st k2 >>= finalCheckWith sk)] := by
  by_cases hd0 : AlreadyDoomed sk hn st
  · rw [prob_blindQueryStep_of_doomed sk hp hn tape q st hd0 k2 hdoomed]
    exact probOutput_le_one
  unfold blindQueryStep
  cases hstq : st.c q with
  | some v =>
    have hc1 : c1 q = some v := hinv.cAgree q v hstq
    rw [hc1]
    exact hk v c1 st hinv hstq (CacheExtends.refl _) (CacheExtends.refl _)
  | none =>
    have hspec := classifyQuery_spec hp hn sk q
    cases hcl : classifyQuery hp q with
    | skPrf cand =>
      rw [hcl] at hspec
      rw [bind_assoc, prob_runNodeEager_sampleBV256]
      by_cases hhit : cand = hashHiNode sk
      · have hd1 : ∀ v, AlreadyDoomed sk hn
            { st with c := st.c.cacheQuery q v, skPrfGuesses := insert cand st.skPrfGuesses } :=
          fun _ => Or.inl (by simp [hhit])
        rw [prob_bv256_const_one _ fun v => hdoomed v _ (hd1 v)]
        exact probOutput_le_one
      · obtain ⟨hcore, hprf⟩ := hspec.1 hhit
        have hc1 : c1 q = none := c1_none_of_inv hinv hstq hcore hprf
        rw [hc1, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
        let st1 : BlindState := { st with skPrfGuesses := insert cand st.skPrfGuesses }
        have hinv_st1 : CoupleInv sk hp hn tape c1 st1 log := { hinv with cAgree := hinv.cAgree }
        have hinv1 := coupleInv_cache_common (v := v) hinv_st1 (Or.inl hc1) hstq hprf hspec.2.1 hspec.2.2.1
          (fun fa hfa => by
            have := congrArg queryAddr hfa; rw [hspec.2.2.2, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ] at this; cases this)
          (fun ws hws => by
            have := congrArg queryAddr hws; rw [hspec.2.2.2, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ] at this; cases this)
          (fun a hqa _ => by rw [hspec.2.2.2] at hqa; cases hqa)
        rw [hc1] at hinv1
        exact hk v (c1.cacheQuery q v) _ hinv1
          (by simp [QueryCache.cacheQuery])
          ((CacheExtends.refl _).cacheQuery_of_none hstq v)
          ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
    | dom3 =>
      rw [hcl] at hspec
      have hc1 : c1 q = none := c1_none_of_inv hinv hstq hspec.1 hspec.2.2.2
      rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      by_cases hmem : v ∈ st.dom3Vals
      · simp only [hmem, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
      · simp only [hmem, ↓reduceIte]
        have hst'_ext : CacheExtends st.c (st.c.cacheQuery q v) :=
          (CacheExtends.refl st.c).cacheQuery_of_none hstq v
        have hc1'_ext : CacheExtends c1 (c1.cacheQuery q v) :=
          (CacheExtends.refl c1).cacheQuery_of_none hc1 v
        have hinv' : CoupleInv sk hp hn tape (c1.cacheQuery q v)
            { st with c := st.c.cacheQuery q v, dom3Vals := insert v st.dom3Vals } log :=
          { extCore := fun q' v' h => hc1'_ext q' v' (hinv.extCore q' v' h)
            cAgree := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq' ⊢; exact hq'
              · simp [QueryCache.cacheQuery, he] at hq' ⊢; exact hinv.cAgree q' v' hq'
            cCover := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq' ⊢; exact Or.inr (Or.inl hq')
              · simp [QueryCache.cacheQuery, he] at hq'
                rcases hinv.cCover q' v' hq' with hc | hs | hm
                · exact Or.inl hc
                · exact Or.inr (Or.inl (hst'_ext q' v' hs))
                · exact Or.inr (Or.inr hm)
            ncAgree := hinv.ncAgree
            rMapSync := fun m => by
              have hrm := hinv.rMapSync m
              have hne : qPrfMsg sk m ≠ q := (hspec.2.2.2 m).symm
              cases hm : st.rMap m with
              | none => rw [hm] at hrm; simp [QueryCache.cacheQuery, hne, hrm]
              | some r => rw [hm] at hrm; rcases hrm with ⟨v0, hv0, hlo⟩; exact ⟨v0, hc1'_ext _ _ hv0, hlo⟩
            rMapDone := fun m r hrm => by
              rcases hinv.rMapDone m r hrm with ⟨mH, hmH, hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog⟩⟩
              · exact ⟨mH, hst'_ext _ _ hmH, Or.inl fun c hc => let ⟨v', hv', hp'⟩ := hall c hc; ⟨v', hst'_ext _ _ hv', hp'⟩⟩
              · exact ⟨mH, hst'_ext _ _ hmH, Or.inr ⟨gCtr, hlt, dig, hst'_ext _ _ hdig, hpow,
                  fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hslot, hlog⟩⟩
            dom3Inj := fun q' v' hq' h3 => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq'; subst hq'; exact Finset.mem_insert_self _ _
              · simp [QueryCache.cacheQuery, he] at hq'; exact Finset.mem_insert_of_mem (hinv.dom3Inj q' v' hq' h3)
            dom3Unique := fun q1 q2 v' h1 h2 h31 h32 => by
              by_cases he1 : q1 = q <;> by_cases he2 : q2 = q
              · exact he1.trans he2.symm
              · subst he1; simp [QueryCache.cacheQuery] at h1; subst h1
                simp [QueryCache.cacheQuery, he2] at h2
                exact absurd (hinv.dom3Inj q2 v h2 h32) hmem
              · subst he2; simp [QueryCache.cacheQuery] at h2; subst h2
                simp [QueryCache.cacheQuery, he1] at h1
                exact absurd (hinv.dom3Inj q1 v h1 h31) hmem
              · simp [QueryCache.cacheQuery, he1] at h1; simp [QueryCache.cacheQuery, he2] at h2
                exact hinv.dom3Unique q1 q2 v' h1 h2 h31 h32
            dom4Sync := fun q' v' hq' h4 => by
              have he : q' ≠ q := fun e => by rw [e, hspec.2.1] at h4; cases h4
              simp [QueryCache.cacheQuery, he] at hq'
              rcases hinv.dom4Sync q' v' hq' h4 with ⟨m, r, hrm, mH, hmH, ctr, hctr, hqe, hprev, rest⟩ | h2
              · exact Or.inl ⟨m, r, hrm, mH, hst'_ext _ _ hmH, ctr, hctr, hqe,
                  fun c' hc' => let ⟨v0, hv0, hp0⟩ := hprev c' hc'; ⟨v0, hst'_ext _ _ hv0, hp0⟩, rest⟩
              · exact Or.inr h2
            usedMHash_spec := fun mH hmH => by
              rcases hinv.usedMHash_spec mH hmH with ⟨m, r, hrm, hc⟩
              exact ⟨m, r, hrm, hst'_ext _ _ hc⟩
            logCons := fun m sb hlog => by
              rcases hinv.logCons m sb hlog with ⟨r, mH, gCtr, dig, sig, hrm, hmH, hdig, hlt, hpow, hprev, hms, hsb, hslot⟩
              exact ⟨r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, hlt, hpow,
                fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hms, hsb, hslot⟩
            revFors := fun fa u hu => by
              rcases hinv.revFors fa u hu with ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
              exact ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
            revWots := fun ws u hu => by
              rcases hinv.revWots ws u hu with ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
              exact ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
            dom6Safe := fun q' v' hq' fa hfa => by
              by_cases he : q' = q
              · subst he; have := congrArg queryAddr hfa; rw [hspec.2.2.1, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ] at this; cases this
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom6Safe q' v' hq' fa hfa
            dom9Safe := fun q' v' hq' ws hws => by
              by_cases he : q' = q
              · subst he; have := congrArg queryAddr hws; rw [hspec.2.2.1, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ] at this; cases this
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom9Safe q' v' hq' ws hws
            bindSafe := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; intro a hqa _; rw [hspec.2.2.1] at hqa; cases hqa
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.bindSafe q' v' hq' }
        exact hk v (c1.cacheQuery q v) _ hinv' (by simp [QueryCache.cacheQuery]) hst'_ext hc1'_ext
    | dom4 mH r =>
      rw [hcl] at hspec
      dsimp only
      have hc1 : c1 q = none := c1_none_of_inv hinv hstq hspec.1 hspec.2.2.2.2
      rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      by_cases hcov : tapeCovers tape v
      · simp only [hcov, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
      · simp only [hcov, ↓reduceIte]
        have hst'_ext : CacheExtends st.c (st.c.cacheQuery q v) :=
          (CacheExtends.refl st.c).cacheQuery_of_none hstq v
        have hc1'_ext : CacheExtends c1 (c1.cacheQuery q v) :=
          (CacheExtends.refl c1).cacheQuery_of_none hc1 v
        let d4' := if mH ∈ st.usedMHashes then st.d4Pending else insert (mH, r) st.d4Pending
        have hd4_sub : st.d4Pending ⊆ d4' := by
          dsimp only [d4']; split_ifs; exact Finset.Subset.refl _; exact Finset.subset_insert _ _
        have hinv' : CoupleInv sk hp hn tape (c1.cacheQuery q v)
            { st with c := st.c.cacheQuery q v, d4Pending := d4' } log :=
          { extCore := fun q' v' h => hc1'_ext q' v' (hinv.extCore q' v' h)
            cAgree := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq' ⊢; exact hq'
              · simp [QueryCache.cacheQuery, he] at hq' ⊢; exact hinv.cAgree q' v' hq'
            cCover := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq' ⊢; exact Or.inr (Or.inl hq')
              · simp [QueryCache.cacheQuery, he] at hq'
                rcases hinv.cCover q' v' hq' with hc | hs | hm
                · exact Or.inl hc
                · exact Or.inr (Or.inl (hst'_ext q' v' hs))
                · exact Or.inr (Or.inr hm)
            ncAgree := hinv.ncAgree
            rMapSync := fun m => by
              have hrm := hinv.rMapSync m
              have hne : qPrfMsg sk m ≠ q := (hspec.2.2.2.2 m).symm
              cases hm : st.rMap m with
              | none => rw [hm] at hrm; simp [QueryCache.cacheQuery, hne, hrm]
              | some r => rw [hm] at hrm; rcases hrm with ⟨v0, hv0, hlo⟩; exact ⟨v0, hc1'_ext _ _ hv0, hlo⟩
            rMapDone := fun m r hrm => by
              rcases hinv.rMapDone m r hrm with ⟨mH, hmH, hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog⟩⟩
              · exact ⟨mH, hst'_ext _ _ hmH, Or.inl fun c hc => let ⟨v', hv', hp'⟩ := hall c hc; ⟨v', hst'_ext _ _ hv', hp'⟩⟩
              · exact ⟨mH, hst'_ext _ _ hmH, Or.inr ⟨gCtr, hlt, dig, hst'_ext _ _ hdig, hpow,
                  fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hslot, hlog⟩⟩
            dom3Inj := fun q' v' hq' h3 => by
              have he : q' ≠ q := fun e => by rw [e, hspec.2.1] at h3; cases h3
              simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom3Inj q' v' hq' h3
            dom3Unique := fun q1 q2 v' h1 h2 h31 h32 => by
              have he1 : q1 ≠ q := fun e => by rw [e, hspec.2.1] at h31; cases h31
              have he2 : q2 ≠ q := fun e => by rw [e, hspec.2.1] at h32; cases h32
              simp [QueryCache.cacheQuery, he1] at h1; simp [QueryCache.cacheQuery, he2] at h2
              exact hinv.dom3Unique q1 q2 v' h1 h2 h31 h32
            dom4Sync := fun q' v' hq' h4 => by
              by_cases he : q' = q
              · subst he; simp [QueryCache.cacheQuery] at hq'; subst hq'
                refine Or.inr ⟨hcov, ?_⟩
                rw [hspec.2.2.1]
                by_cases hu : mH ∈ st.usedMHashes
                · exact Or.inl hu
                · exact Or.inr (by dsimp only [d4']; rw [if_neg hu]; exact Finset.mem_insert_self _ _)
              · simp [QueryCache.cacheQuery, he] at hq'
                rcases hinv.dom4Sync q' v' hq' h4 with ⟨m, r0, hrm, mH0, hmH, ctr, hctr, hqe, hprev, rest⟩ | ⟨hncov, hpend⟩
                · exact Or.inl ⟨m, r0, hrm, mH0, hst'_ext _ _ hmH, ctr, hctr, hqe,
                    fun c' hc' => let ⟨v0, hv0, hp0⟩ := hprev c' hc'; ⟨v0, hst'_ext _ _ hv0, hp0⟩, rest⟩
                · exact Or.inr ⟨hncov, hpend.imp id (fun hp' => hd4_sub hp')⟩
            usedMHash_spec := fun mH0 hmH0 => by
              rcases hinv.usedMHash_spec mH0 hmH0 with ⟨m, r0, hrm, hc⟩
              exact ⟨m, r0, hrm, hst'_ext _ _ hc⟩
            logCons := fun m sb hlog => by
              rcases hinv.logCons m sb hlog with ⟨r0, mH0, gCtr, dig, sig, hrm, hmH, hdig, hlt, hpow, hprev, hms, hsb, hslot⟩
              exact ⟨r0, mH0, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, hlt, hpow,
                fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst'_ext _ _ hv', hp'⟩, hms, hsb, hslot⟩
            revFors := fun fa u hu => by
              rcases hinv.revFors fa u hu with ⟨m, sb, hlog, r0, mH0, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
              exact ⟨m, sb, hlog, r0, mH0, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
            revWots := fun ws u hu => by
              rcases hinv.revWots ws u hu with ⟨m, sb, hlog, r0, mH0, gCtr, dig, sig, hrm, hmH, hdig, rest⟩
              exact ⟨m, sb, hlog, r0, mH0, gCtr, dig, sig, hrm, hst'_ext _ _ hmH, hst'_ext _ _ hdig, rest⟩
            dom6Safe := fun q' v' hq' fa hfa => by
              by_cases he : q' = q
              · subst he; have := congrArg queryAddr hfa; rw [hspec.2.2.2.1, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ] at this; cases this
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom6Safe q' v' hq' fa hfa
            dom9Safe := fun q' v' hq' ws hws => by
              by_cases he : q' = q
              · subst he; have := congrArg queryAddr hws; rw [hspec.2.2.2.1, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ] at this; cases this
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.dom9Safe q' v' hq' ws hws
            bindSafe := fun q' v' hq' => by
              by_cases he : q' = q
              · subst he; intro a hqa _; rw [hspec.2.2.2.1] at hqa; cases hqa
              · simp [QueryCache.cacheQuery, he] at hq'; exact hinv.bindSafe q' v' hq' }
        exact hk v (c1.cacheQuery q v) _ hinv' (by simp [QueryCache.cacheQuery]) hst'_ext hc1'_ext
    | pubHon ans =>
      rw [hcl] at hspec
      have hc1 : c1 q = some ans := hinv.extCore q ans hspec.1
      rw [hc1]
      have hbind : BindSafeEntry hp hn st.nodeGuesses q ans := by
        intro a hqa hib
        unfold classifyQuery at hcl
        cases hext : extractSkPrf q with
        | some _ => rw [hext] at hcl; cases hcl
        | none =>
          rw [hext, if_neg hspec.2.1, if_neg hspec.2.2.1, hqa] at hcl
          dsimp only at hcl
          cases a with
          | dom5 l tree leaf =>
            intro hl ht hlf wctr d hgw hne
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf] at hcl
            let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
            let c := hdrF3 (queryWord q 0)
            split_ifs at hcl with hc
            cases hcl
            have hw_eq : winCtr hp htl = wctr.toNat := by
              unfold winCtr; rw [hgw]
            have hlt : c < winCtr hp htl := by
              rcases Nat.lt_or_eq_of_le hc.2.1 with hlt | heq
              · exact hlt
              · exact absurd (by rw [← hw_eq, ← heq]; exact hc.2.2) hne
            exact dom5_lt_winCtr_ne hp htl wctr d hgw ⟨c, hc.1⟩ (hw_eq ▸ hlt)
          | dom6 tree0 leaf0 t idx =>
            intro ht hlf hft hidx _
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf, dif_pos hft, dif_pos hidx] at hcl
            cases hcl
          | dom7 tree0 leaf0 t h idx =>
            intro ht hlf hft hh1 hh2 hidx hne
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf, dif_pos hft, dif_pos hh1, dif_pos hh2, dif_pos hidx] at hcl
            split_ifs at hcl with hqe
            exact absurd hqe hne
          | dom8 tree0 leaf0 =>
            intro ht hlf hne
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf] at hcl
            split_ifs at hcl with hqe
            exact absurd hqe hne
          | dom9 l tree leaf j step =>
            intro hl ht hlf hj hstep _
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf, dif_pos hj, dif_pos hstep] at hcl
            cases hcl
          | dom10 l tree leaf =>
            intro hl ht hlf hne
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf] at hcl
            split_ifs at hcl with hqe
            exact absurd hqe hne
          | dom11 l tree h idx =>
            intro hl ht hh1 hh2 hidx hne
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hh1, dif_pos hh2, dif_pos hidx] at hcl
            split_ifs at hcl with hqe
            exact absurd hqe hne
      have hinv1 := coupleInv_cache_common hinv (Or.inr hc1) hstq hspec.2.2.2.1 hspec.2.1 hspec.2.2.1
        (fun fa hfa => absurd hfa (hspec.2.2.2.2.1 fa))
        (fun ws hws => absurd hws (hspec.2.2.2.2.2 ws))
        hbind
      rw [hc1] at hinv1
      exact hk ans c1 _ hinv1 (by simp [QueryCache.cacheQuery])
        ((CacheExtends.refl _).cacheQuery_of_none hstq ans) (CacheExtends.refl _)
    | pubOther tgt =>
      rw [hcl] at hspec
      have hc1 : c1 q = none := c1_none_of_inv hinv hstq hspec.1 hspec.2.2.2.1
      rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      have hmk_bind : (∀ t, tgt = some t → hashLoNode v ≠ t) →
          BindSafeEntry hp hn st.nodeGuesses q v := by
        intro hne_t a hqa hib
        unfold classifyQuery at hcl
        cases hext : extractSkPrf q with
        | some _ => rw [hext] at hcl; cases hcl
        | none =>
          rw [hext, if_neg hspec.2.1, if_neg hspec.2.2.1, hqa] at hcl
          dsimp only at hcl
          cases a with
          | dom5 l tree leaf =>
            intro hl ht hlf wctr d hgw _
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf] at hcl
            split_ifs at hcl
            cases hcl
            exact hne_t d (by rw [hgw]; rfl)
          | dom6 tree0 leaf0 t idx =>
            intro ht hlf hft hidx _
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf, dif_pos hft, dif_pos hidx] at hcl
            cases hcl
          | dom7 tree0 leaf0 t h idx =>
            intro ht hlf hft hh1 hh2 hidx _
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf, dif_pos hft, dif_pos hh1, dif_pos hh2, dif_pos hidx] at hcl
            split_ifs at hcl
            cases hcl; exact hne_t _ rfl
          | dom8 tree0 leaf0 =>
            intro ht hlf _
            dsimp only at hcl
            rw [dif_pos ht, dif_pos hlf] at hcl
            split_ifs at hcl
            cases hcl; exact hne_t _ rfl
          | dom9 l tree leaf j step =>
            intro hl ht hlf hj hstep _
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf, dif_pos hj, dif_pos hstep] at hcl
            cases hcl
          | dom10 l tree leaf =>
            intro hl ht hlf _
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hlf] at hcl
            split_ifs at hcl
            cases hcl; exact hne_t _ rfl
          | dom11 l tree h idx =>
            intro hl ht hh1 hh2 hidx _
            dsimp only at hcl
            rw [dif_pos hl, dif_pos ht, dif_pos hh1, dif_pos hh2, dif_pos hidx] at hcl
            split_ifs at hcl
            cases hcl; exact hne_t _ rfl
      cases htgt : tgt with
      | none =>
        have hinv1 := coupleInv_cache_common (v := v) hinv (Or.inl hc1) hstq hspec.2.2.2.1 hspec.2.1 hspec.2.2.1
          (fun fa hfa => absurd hfa (hspec.2.2.2.2.1 fa))
          (fun ws hws => absurd hws (hspec.2.2.2.2.2 ws))
          (hmk_bind (fun _ h => by rw [htgt] at h; cases h))
        rw [hc1] at hinv1
        exact hk v (c1.cacheQuery q v) _ hinv1 (by simp [QueryCache.cacheQuery])
          ((CacheExtends.refl _).cacheQuery_of_none hstq v)
          ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
      | some t =>
        by_cases heq : hashLoNode v = t
        · simp only [heq, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
        · simp only [heq, ↓reduceIte]
          have hinv1 := coupleInv_cache_common (v := v) hinv (Or.inl hc1) hstq hspec.2.2.2.1 hspec.2.1 hspec.2.2.1
            (fun fa hfa => absurd hfa (hspec.2.2.2.2.1 fa))
            (fun ws hws => absurd hws (hspec.2.2.2.2.2 ws))
            (hmk_bind (fun t' h => by rw [htgt] at h; cases h; exact heq))
          rw [hc1] at hinv1
          exact hk v (c1.cacheQuery q v) _ hinv1 (by simp [QueryCache.cacheQuery])
            ((CacheExtends.refl _).cacheQuery_of_none hstq v)
            ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
    | dom6 fa cand ans =>
      rw [hcl] at hspec
      dsimp only
      have hdom6_fa_eq : ∀ fa' : ForsLeafAddr,
          q = qForsLeaf fa'.1.1.val fa'.1.2.val fa'.2.1.val fa'.2.2.val (hn (.forsSk fa')) → fa' = fa := by
        intro fa' hq'
        rcases fa' with ⟨⟨t0', l0'⟩, t', i'⟩
        have h1 := congrArg queryAddr hq'
        rw [hspec.1, ← honQ_honEquiv_dom6 hp hn sk ((t0', l0'), t', i'), queryAddr_honQ] at h1
        rcases TreeAddr.dom6.inj (Option.some.inj h1) with ⟨h_t0, h_l0, h_t, h_i⟩
        exact Prod.ext (Prod.ext (Fin.ext h_t0.symm) (Fin.ext h_l0.symm)) (Prod.ext (Fin.ext h_t.symm) (Fin.ext h_i.symm))
      have hdom9_ne : ∀ ws : WotsStepAddr,
          q ≠ qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)) := by
        intro ws hws
        have h1 := congrArg queryAddr hws
        rw [hspec.1, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ] at h1; cases h1
      cases hnc : st.nc (.forsSk fa) with
      | some u =>
        have hu : hn (.forsSk fa) = u := hinv.ncAgree (.forsSk fa) u hnc
        by_cases hqeq : q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val u
        · simp only [hqeq, ↓reduceIte]
          have hcore : honCacheCore hp hn sk q = some ans := hspec.2.2.2.2.2.2.1 (hu ▸ hqeq)
          have hc1 : c1 q = some ans := hinv.extCore q ans hcore
          rw [hc1]
          have hbind : BindSafeEntry hp hn st.nodeGuesses q ans := by
            intro a hqa _; rw [hspec.1] at hqa; cases hqa
            intro ht hlf hft hidx hne
            have hfe : ((⟨fa.1.1.val, ht⟩, ⟨fa.1.2.val, hlf⟩), ⟨fa.2.1.val, hft⟩, ⟨fa.2.2.val, hidx⟩) = fa :=
              Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
            rw [hfe, hu] at hne; exact absurd hqeq hne
          have hinv1 := coupleInv_cache_common hinv (Or.inr hc1) hstq hspec.2.2.2.2.2.1
            hspec.2.2.2.1 hspec.2.2.2.2.1
            (fun fa' hfa' => Or.inl (by rw [hdom6_fa_eq fa' hfa', hnc]; simp))
            (fun ws hws => absurd hws (hdom9_ne ws)) hbind
          rw [hc1] at hinv1
          exact hk ans c1 _ hinv1 (by simp [QueryCache.cacheQuery])
            ((CacheExtends.refl _).cacheQuery_of_none hstq ans) (CacheExtends.refl _)
        · simp only [hqeq, ↓reduceIte]
          have hcore : honCacheCore hp hn sk q = none := hspec.2.2.2.2.2.2.2 (hu ▸ hqeq)
          have hc1 : c1 q = none := c1_none_of_inv hinv hstq hcore hspec.2.2.2.2.2.1
          rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
          by_cases hcoll : hashLoNode v = hashLoNode ans
          · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
          · simp only [hcoll, ↓reduceIte]
            have hbind : BindSafeEntry hp hn st.nodeGuesses q v := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro ht hlf hft hidx _
              have hfe : ((⟨fa.1.1.val, ht⟩, ⟨fa.1.2.val, hlf⟩), ⟨fa.2.1.val, hft⟩, ⟨fa.2.2.val, hidx⟩) = fa :=
                Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
              rw [hfe, ← hspec.2.2.1]; exact hcoll
            have hinv1 := coupleInv_cache_common (v := v) hinv (Or.inl hc1) hstq hspec.2.2.2.2.2.1
              hspec.2.2.2.1 hspec.2.2.2.2.1
              (fun fa' hfa' => Or.inl (by rw [hdom6_fa_eq fa' hfa', hnc]; simp))
              (fun ws hws => absurd hws (hdom9_ne ws)) hbind
            rw [hc1] at hinv1
            exact hk v (c1.cacheQuery q v) _ hinv1 (by simp [QueryCache.cacheQuery])
              ((CacheExtends.refl _).cacheQuery_of_none hstq v)
              ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
      | none =>
        dsimp only
        rw [bind_assoc, prob_runNodeEager_sampleBV256]
        let st1 : BlindState := { st with nodeGuesses := insert (NodeAddr.forsSk fa, cand) st.nodeGuesses }
        by_cases hhit : cand = hn (.forsSk fa)
        · have hd1 : AlreadyDoomed sk hn st1 := Or.inr ⟨(NodeAddr.forsSk fa, cand), Finset.mem_insert_self _ _, hhit.symm⟩
          have hall1 : ∀ v : BitVec 256,
              Pr[= true | runNodeEager hn ((if hashLoNode v = hashLoNode ans then pure none
                else k2 v { st1 with c := st1.c.cacheQuery q v }) >>= finalCheckWith sk)] = 1 := by
            intro v; split_ifs
            · rw [pure_bind]; exact prob_finalCheckWith_none sk hn
            · exact hdoomed v _ hd1
          rw [prob_bv256_const_one _ hall1]; exact probOutput_le_one
        · have hne_hon : q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) := by
            intro hq; apply hhit
            rw [hspec.2.1, hq, extractNode23_qForsLeaf]
          have hcore : honCacheCore hp hn sk q = none := hspec.2.2.2.2.2.2.2 hne_hon
          have hc1 : c1 q = none := c1_none_of_inv hinv hstq hcore hspec.2.2.2.2.2.1
          rw [hc1, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
          by_cases hcoll : hashLoNode v = hashLoNode ans
          · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
          · simp only [hcoll, ↓reduceIte]
            have hbind : BindSafeEntry hp hn st1.nodeGuesses q v := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro ht hlf hft hidx _
              have hfe : ((⟨fa.1.1.val, ht⟩, ⟨fa.1.2.val, hlf⟩), ⟨fa.2.1.val, hft⟩, ⟨fa.2.2.val, hidx⟩) = fa :=
                Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
              rw [hfe, ← hspec.2.2.1]; exact hcoll
            have hsub_ng : st.nodeGuesses ⊆ st1.nodeGuesses := Finset.subset_insert _ _
            have hinv_st1 : CoupleInv sk hp hn tape c1 st1 log :=
              { hinv with
                dom6Safe := fun q' v' hq' fa' hfa' => (hinv.dom6Safe q' v' hq' fa' hfa').imp id (fun h => hsub_ng h)
                dom9Safe := fun q' v' hq' ws hws => (hinv.dom9Safe q' v' hq' ws hws).imp id (fun h => hsub_ng h)
                bindSafe := fun q' v' hq' => bindSafeEntry_mono hsub_ng (hinv.bindSafe q' v' hq') }
            have hinv1 := coupleInv_cache_common (v := v) hinv_st1 (Or.inl hc1) hstq hspec.2.2.2.2.2.1
              hspec.2.2.2.1 hspec.2.2.2.2.1
              (fun fa' hfa' => absurd (hdom6_fa_eq fa' hfa' ▸ hfa') hne_hon)
              (fun ws hws => absurd hws (hdom9_ne ws)) hbind
            rw [hc1] at hinv1
            exact hk v (c1.cacheQuery q v) _ hinv1 (by simp [QueryCache.cacheQuery])
              ((CacheExtends.refl _).cacheQuery_of_none hstq v)
              ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
    | dom9 wc step cand =>
      rw [hcl] at hspec
      dsimp only
      have hdom9_ws_eq : ∀ ws : WotsStepAddr,
          q = qWotsChain ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val (hn (.wotsVal ws)) →
          ws = ⟨wc, step⟩ := by
        intro ws hws
        rcases ws with ⟨⟨⟨l', tr', lf'⟩, j'⟩, s'⟩
        rcases wc with ⟨⟨l0, tr0, lf0⟩, j0⟩
        have h1 := congrArg queryAddr hws
        rw [hspec.1, ← honQ_honEquiv_dom9 hp hn sk ⟨(⟨l', tr', lf'⟩, j'), s'⟩, queryAddr_honQ] at h1
        rcases TreeAddr.dom9.inj (Option.some.inj h1) with ⟨h_l, h_tr, h_lf, h_j, h_s⟩
        have hl_eq : l' = l0 := Fin.ext h_l.symm
        have hj_eq : j' = j0 := Fin.ext h_j.symm
        subst hl_eq; subst hj_eq
        have htr_eq : tr' = tr0 := Fin.ext h_tr.symm
        have hlf_eq : lf' = lf0 := Fin.ext h_lf.symm
        have hs_eq : s' = step := Fin.ext h_s.symm
        subst htr_eq; subst hlf_eq; subst hs_eq; rfl
      have hdom6_ne : ∀ fa : ForsLeafAddr,
          q ≠ qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val (hn (.forsSk fa)) := by
        intro fa hfa
        have h1 := congrArg queryAddr hfa
        rw [hspec.1, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ] at h1; cases h1
      -- Helper for mismatch case (`q ≠ honQ (.dom9 ⟨wc, step⟩)`) given `st1` satisfying `CoupleInv`
      have hmis : ∀ (st1 : BlindState), CoupleInv sk hp hn tape c1 st1 log →
          st1.c = st.c →
          q ≠ qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val (hn (.wotsVal ⟨wc, step⟩)) →
          Pr[= true | match c1 q with
            | some v => k1 v c1
            | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => k1 v (c1.cacheQuery q v)] ≤
          Pr[= true | runNodeEager hn
            ((sampleBV256 >>= fun v =>
              if hs1 : step.val + 1 < wotsMaxDigit wc.2.val then
                let naNext := NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩
                match st1.nc naNext with
                | some uNext =>
                  if hashLoNode v = uNext then pure none
                  else k2 v { st1 with c := st1.c.cacheQuery q v }
                | none =>
                  k2 v { st1 with
                    c := st1.c.cacheQuery q v
                    nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses }
              else
                if hashLoNode v = hashLoNode (hp (.dom9End wc)) then pure none
                else k2 v { st1 with c := st1.c.cacheQuery q v }) >>= finalCheckWith sk)] := by
        intro st1 hinv1 hst1c hne_hon
        have hst1q : st1.c q = none := by rw [hst1c]; exact hstq
        have hcore : honCacheCore hp hn sk q = none := hspec.2.2.2.2.2.2 hne_hon
        have hc1 : c1 q = none := c1_none_of_inv hinv1 hst1q hcore hspec.2.2.2.2.1
        rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
        by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
        · simp only [hs1, ↓reduceDIte]
          let naNext := NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩
          cases hnc2 : st1.nc naNext with
          | some uNext =>
            have huNext : hn naNext = uNext := hinv1.ncAgree naNext uNext hnc2
            by_cases hcoll : hashLoNode v = uNext
            · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
            · simp only [hcoll, ↓reduceIte]
              have hbind : BindSafeEntry hp hn st1.nodeGuesses q v := by
                intro a hqa _; rw [hspec.1] at hqa; cases hqa
                intro hl ht hlf hj hstep _
                have hwc : (⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩) = wc :=
                  Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
                simp only [hs1, ↓reduceDIte]
                have hna : NodeAddr.wotsVal ⟨(⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩),
                    ⟨step.val + 1, hs1⟩⟩ = naNext :=
                  congrArg NodeAddr.wotsVal (Sigma.ext hwc (heq_of_eq (Fin.ext rfl)))
                rw [hna, huNext]; exact Or.inl hcoll
              have hinv2 := coupleInv_cache_common (v := v) hinv1 (Or.inl hc1) hst1q hspec.2.2.2.2.1
                hspec.2.2.1 hspec.2.2.2.1
                (fun fa hfa => absurd hfa (hdom6_ne fa))
                (fun ws hws => by have he := hdom9_ws_eq ws hws; subst he; exact absurd hws hne_hon) hbind
              rw [hc1] at hinv2
              exact hk v (c1.cacheQuery q v) _ hinv2 (by simp [QueryCache.cacheQuery])
                (by rw [← hst1c]; exact (CacheExtends.refl _).cacheQuery_of_none hst1q v)
                ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
          | none =>
            let st2 : BlindState := { st1 with nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses }
            have hsub_ng : st1.nodeGuesses ⊆ st2.nodeGuesses := Finset.subset_insert _ _
            have hinv_st2 : CoupleInv sk hp hn tape c1 st2 log :=
              { hinv1 with
                dom6Safe := fun q' v' hq' fa hfa => (hinv1.dom6Safe q' v' hq' fa hfa).imp id (fun h => hsub_ng h)
                dom9Safe := fun q' v' hq' ws hws => (hinv1.dom9Safe q' v' hq' ws hws).imp id (fun h => hsub_ng h)
                bindSafe := fun q' v' hq' => bindSafeEntry_mono hsub_ng (hinv1.bindSafe q' v' hq') }
            have hbind : BindSafeEntry hp hn st2.nodeGuesses q v := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro hl ht hlf hj hstep _
              have hwc : (⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩) = wc :=
                Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
              simp only [hs1, ↓reduceDIte]
              have hna : NodeAddr.wotsVal ⟨(⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩),
                  ⟨step.val + 1, hs1⟩⟩ = naNext :=
                congrArg NodeAddr.wotsVal (Sigma.ext hwc (heq_of_eq (Fin.ext rfl)))
              rw [hna]
              by_cases hcoll : hashLoNode v = hn naNext
              · exact Or.inr (by rw [← hcoll]; exact Finset.mem_insert_self _ _)
              · exact Or.inl hcoll
            have hinv2 := coupleInv_cache_common (v := v) hinv_st2 (Or.inl hc1) hst1q hspec.2.2.2.2.1
              hspec.2.2.1 hspec.2.2.2.1
              (fun fa hfa => absurd hfa (hdom6_ne fa))
              (fun ws hws => by have he := hdom9_ws_eq ws hws; subst he; exact absurd hws hne_hon) hbind
            rw [hc1] at hinv2
            exact hk v (c1.cacheQuery q v) _ hinv2 (by simp [QueryCache.cacheQuery])
              (by rw [← hst1c]; exact (CacheExtends.refl _).cacheQuery_of_none hst1q v)
              ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
        · simp only [hs1, ↓reduceDIte]
          by_cases hcoll : hashLoNode v = hashLoNode (hp (.dom9End wc))
          · simp only [hcoll, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
          · simp only [hcoll, ↓reduceIte]
            have hbind : BindSafeEntry hp hn st1.nodeGuesses q v := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro hl ht hlf hj hstep _
              have hwc : (⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩) = wc :=
                Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
              simp only [hs1, ↓reduceDIte, hwc]; exact hcoll
            have hinv2 := coupleInv_cache_common (v := v) hinv1 (Or.inl hc1) hst1q hspec.2.2.2.2.1
              hspec.2.2.1 hspec.2.2.2.1
              (fun fa hfa => absurd hfa (hdom6_ne fa))
              (fun ws hws => by have he := hdom9_ws_eq ws hws; subst he; exact absurd hws hne_hon) hbind
            rw [hc1] at hinv2
            exact hk v (c1.cacheQuery q v) _ hinv2 (by simp [QueryCache.cacheQuery])
              (by rw [← hst1c]; exact (CacheExtends.refl _).cacheQuery_of_none hst1q v)
              ((CacheExtends.refl _).cacheQuery_of_none hc1 v)
      cases hnc : st.nc (.wotsVal ⟨wc, step⟩) with
      | some u =>
        have hu : hn (.wotsVal ⟨wc, step⟩) = u := hinv.ncAgree (.wotsVal ⟨wc, step⟩) u hnc
        by_cases hqeq : q = qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val u
        · simp only [hqeq, ↓reduceIte]
          have hcore : honCacheCore hp hn sk q = some (honEquiv (hp, hn) (.dom9 ⟨wc, step⟩)) :=
            hspec.2.2.2.2.2.1 (hu ▸ hqeq)
          have hc1 : c1 q = some (honEquiv (hp, hn) (.dom9 ⟨wc, step⟩)) := hinv.extCore q _ hcore
          by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
          · simp only [hs1, ↓reduceDIte]
            have hans : honEquiv (hp, hn) (.dom9 ⟨wc, step⟩) =
                hn (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) ++ hn (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) := by
              simp [honEquiv, hs1]
            rw [hans] at hc1
            -- Step through the two `getNode` calls under `runNodeEager hn`
            have hget_inv : ∀ (na : NodeAddr) (st0 : BlindState),
                CoupleInv sk hp hn tape c1 st0 log →
                (∀ ws, na = .wotsVal ws →
                  ∃ m sb, log.Contains m sb ∧
                    ∃ r mH gCtr dig sig,
                      st0.rMap m = some r ∧ st0.c (qPrehash (pubPk hp) m) = some mH ∧
                      st0.c (qMsgDigest gCtr.toNat r mH) = some dig ∧
                      makeSigOpt hp hn r gCtr dig = some sig ∧ sb = encodeSig sig ∧
                      layerTree (digestPos dig) ws.1.1.1.val = ws.1.1.2.1.val ∧
                      layerLeaf (digestPos dig) ws.1.1.1.val = ws.1.1.2.2.val ∧
                      ∃ wctr d_l, pubGrindWots hp ws.1.1 = some (wctr, d_l) ∧
                        wotsDigit d_l ws.1.2.val ≤ ws.2.val) →
                (∀ fa, na ≠ .forsSk fa) →
                ∀ (k' : Node → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
                  (∀ st', CoupleInv sk hp hn tape c1 st' log → st'.c = st0.c → st'.nc na = some (hn na) →
                    st0.nc (.wotsVal ⟨wc, step⟩) = some u → st'.nc (.wotsVal ⟨wc, step⟩) = some u →
                    Pr[= true | k1 (hn (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) ++ hn (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩)) c1] ≤
                      Pr[= true | runNodeEager hn (k' (hn na) st' >>= finalCheckWith sk)]) →
                  st0.nc (.wotsVal ⟨wc, step⟩) = some u →
                  Pr[= true | k1 (hn (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) ++ hn (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩)) c1] ≤
                    Pr[= true | runNodeEager hn (getNode na st0 k' >>= finalCheckWith sk)] := by
              intro na st0 hinv0 hrevW hnotF k' hk' hstep0
              unfold getNode
              cases hna0 : st0.nc na with
              | some u0 =>
                have hu0 : hn na = u0 := hinv0.ncAgree na u0 hna0
                rw [← hu0] at hna0 ⊢
                exact hk' st0 hinv0 rfl hna0 hstep0 hstep0
              | none =>
                rw [bind_assoc, runNodeEager_node]
                by_cases hhit : (na, hn na) ∈ st0.nodeGuesses
                · simp only [hhit, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
                · simp only [hhit, ↓reduceIte]
                  let st' : BlindState :=
                    { st0 with
                      nc := st0.nc.cacheQuery na (hn na)
                      nodeGuesses := st0.nodeGuesses.filter (fun p => p.1 ≠ na) }
                  have hinv' : CoupleInv sk hp hn tape c1 st' log :=
                    { hinv0 with
                      ncAgree := fun na' u' h' => by
                        by_cases he : na' = na
                        · subst he; simp [st', QueryCache.cacheQuery] at h'; exact h'
                        · simp [st', QueryCache.cacheQuery, he] at h'; exact hinv0.ncAgree na' u' h'
                      revFors := fun fa u' h' => by
                        have hne : NodeAddr.forsSk fa ≠ na := (hnotF fa).symm
                        simp [st', QueryCache.cacheQuery, hne] at h'
                        exact hinv0.revFors fa u' h'
                      revWots := fun ws u' h' => by
                        by_cases he : NodeAddr.wotsVal ws = na
                        · exact hrevW ws he.symm
                        · simp [st', QueryCache.cacheQuery, he] at h'; exact hinv0.revWots ws u' h'
                      dom6Safe := fun q' v' hq' fa hfa => by
                        rcases hinv0.dom6Safe q' v' hq' fa hfa with hne | hmem
                        · exact Or.inl (by
                            have hne2 : NodeAddr.forsSk fa ≠ na := (hnotF fa).symm
                            simp [st', QueryCache.cacheQuery, hne2]; exact hne)
                        · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, (hnotF fa).symm⟩)
                      dom9Safe := fun q' v' hq' ws hws => by
                        by_cases he : NodeAddr.wotsVal ws = na
                        · exact Or.inl (by rw [he]; simp [st', QueryCache.cacheQuery])
                        · rcases hinv0.dom9Safe q' v' hq' ws hws with hne | hmem
                          · exact Or.inl (by simp [st', QueryCache.cacheQuery, he]; exact hne)
                          · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, he⟩)
                      bindSafe := fun q' v' hq' a hqa hib => by
                        have hb := hinv0.bindSafe q' v' hq' a hqa hib
                        cases a with
                        | dom5 _ _ _ | dom6 _ _ _ _ | dom7 _ _ _ _ _ | dom8 _ _ | dom10 _ _ _ | dom11 _ _ _ _ => exact hb
                        | dom9 l' tr' lf' j' s' =>
                          intro hl' ht' hlf' hj' hs' hne'
                          have h1 := hb hl' ht' hlf' hj' hs' hne'
                          by_cases hs1' : s' + 1 < wotsMaxDigit j'
                          · simp only [hs1', ↓reduceDIte] at h1 ⊢
                            rcases h1 with hne_v | hmem
                            · exact Or.inl hne_v
                            · by_cases hena : NodeAddr.wotsVal ⟨(⟨⟨l', hl'⟩, ⟨tr', ht'⟩, ⟨lf', hlf'⟩⟩, ⟨j', hj'⟩), ⟨s' + 1, hs1'⟩⟩ = na
                              · rw [hena] at hmem; exact absurd hmem hhit
                              · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hena⟩)
                          · simpa [hs1'] using h1 }
                  have hstep' : st'.nc (.wotsVal ⟨wc, step⟩) = some u := by
                    have hne : NodeAddr.wotsVal ⟨wc, step⟩ ≠ na := fun e => by rw [← e, hstep0] at hna0; cases hna0
                    simp [st', QueryCache.cacheQuery, hne, hstep0]
                  exact hk' st' hinv' rfl (by simp [st', QueryCache.cacheQuery]) hstep0 hstep'
            rw [hc1]
            refine hget_inv (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) st hinv
              (fun _ h => by cases h) (fun _ h => by cases h) _ (fun st1 hinv1 hc1_eq _ _ hstep1 => ?_) hnc
            refine hget_inv (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) st1 hinv1
              (fun ws hws => by
                cases hws
                rcases hinv1.revWots ⟨wc, step⟩ u hstep1 with ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, hms, hsb, htr, hlf, wctr, d_l, hgw, hle⟩
                exact ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, hms, hsb, htr, hlf, wctr, d_l, hgw, by dsimp only at hle ⊢; omega⟩)
              (fun _ h => by cases h) _ (fun st2 hinv2 hc2_eq _ _ hstep2 => ?_) hstep1
            have hbind : BindSafeEntry hp hn st2.nodeGuesses q
                (hn (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) ++ hn (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩)) := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro hl ht hlf hj hstep hne
              have hwc : (⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩) = wc :=
                Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
              have hws : (⟨(⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩),
                  ⟨step.val, hstep⟩⟩ : WotsStepAddr) = ⟨wc, step⟩ :=
                Sigma.ext hwc (heq_of_eq (Fin.ext rfl))
              rw [hws, hu] at hne; exact absurd hqeq hne
            have hinv3 := coupleInv_cache_common hinv2 (Or.inr hc1) (by rw [hc2_eq, hc1_eq]; exact hstq)
              hspec.2.2.2.2.1 hspec.2.2.1 hspec.2.2.2.1
              (fun fa hfa => absurd hfa (hdom6_ne fa))
              (fun ws hws => Or.inl (by rw [hdom9_ws_eq ws hws, hstep2]; simp)) hbind
            rw [hc1] at hinv3
            exact hk _ c1 _ hinv3 (by simp [QueryCache.cacheQuery])
              (by rw [← hc1_eq, ← hc2_eq]; exact (CacheExtends.refl _).cacheQuery_of_none (by rw [hc2_eq, hc1_eq]; exact hstq) _)
              (CacheExtends.refl _)
          · simp only [hs1, ↓reduceDIte]
            have hans : honEquiv (hp, hn) (.dom9 ⟨wc, step⟩) = hp (.dom9End wc) := by
              simp [honEquiv, hs1]
            rw [hans] at hc1
            rw [hc1]
            have hbind : BindSafeEntry hp hn st.nodeGuesses q (hp (.dom9End wc)) := by
              intro a hqa _; rw [hspec.1] at hqa; cases hqa
              intro hl ht hlf hj hstep hne
              have hwc : (⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩) = wc :=
                Prod.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))) (Fin.ext rfl)
              have hws : (⟨(⟨⟨wc.1.1.val, hl⟩, ⟨wc.1.2.1.val, ht⟩, ⟨wc.1.2.2.val, hlf⟩⟩, ⟨wc.2.val, hj⟩),
                  ⟨step.val, hstep⟩⟩ : WotsStepAddr) = ⟨wc, step⟩ :=
                Sigma.ext hwc (heq_of_eq (Fin.ext rfl))
              rw [hws, hu] at hne; exact absurd hqeq hne
            have hinv1 := coupleInv_cache_common hinv (Or.inr hc1) hstq hspec.2.2.2.2.1
              hspec.2.2.1 hspec.2.2.2.1
              (fun fa hfa => absurd hfa (hdom6_ne fa))
              (fun ws hws => Or.inl (by rw [hdom9_ws_eq ws hws, hnc]; simp)) hbind
            rw [hc1] at hinv1
            exact hk _ c1 _ hinv1 (by simp [QueryCache.cacheQuery])
              ((CacheExtends.refl _).cacheQuery_of_none hstq _) (CacheExtends.refl _)
        · simp only [hqeq, ↓reduceIte]
          exact hmis st hinv rfl (hu ▸ hqeq)
      | none =>
        let st1 : BlindState := { st with nodeGuesses := insert (NodeAddr.wotsVal ⟨wc, step⟩, cand) st.nodeGuesses }
        by_cases hhit : cand = hn (.wotsVal ⟨wc, step⟩)
        · have hd1 : AlreadyDoomed sk hn st1 := Or.inr ⟨(NodeAddr.wotsVal ⟨wc, step⟩, cand), Finset.mem_insert_self _ _, hhit.symm⟩
          have hall1 : Pr[= true | runNodeEager hn
              ((sampleBV256 >>= fun v =>
                if hs1 : step.val + 1 < wotsMaxDigit wc.2.val then
                  let naNext := NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩
                  match st1.nc naNext with
                  | some uNext =>
                    if hashLoNode v = uNext then pure none
                    else k2 v { st1 with c := st1.c.cacheQuery q v }
                  | none =>
                    k2 v { st1 with
                      c := st1.c.cacheQuery q v
                      nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses }
                else
                  if hashLoNode v = hashLoNode (hp (.dom9End wc)) then pure none
                  else k2 v { st1 with c := st1.c.cacheQuery q v }) >>= finalCheckWith sk)] = 1 := by
            rw [bind_assoc, prob_runNodeEager_sampleBV256]
            refine prob_bv256_const_one _ fun v => ?_
            by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
            · simp only [hs1, ↓reduceDIte]
              cases st1.nc (NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) with
              | some uNext =>
                dsimp only
                split_ifs
                · rw [pure_bind]; exact prob_finalCheckWith_none sk hn
                · exact hdoomed v _ hd1
              | none => exact hdoomed v _ (doomed_insert_node hd1 _ _)
            · simp only [hs1, ↓reduceDIte]
              split_ifs
              · rw [pure_bind]; exact prob_finalCheckWith_none sk hn
              · exact hdoomed v _ hd1
          exact le_trans probOutput_le_one (le_of_eq hall1.symm)
        · have hne_hon : q ≠ qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val (hn (.wotsVal ⟨wc, step⟩)) := by
            intro hq; apply hhit; rw [hspec.2.1, hq, extractNode23_qWotsChain]
          have hsub_ng : st.nodeGuesses ⊆ st1.nodeGuesses := Finset.subset_insert _ _
          have hinv_st1 : CoupleInv sk hp hn tape c1 st1 log :=
            { hinv with
              dom6Safe := fun q' v' hq' fa hfa => (hinv.dom6Safe q' v' hq' fa hfa).imp id (fun h => hsub_ng h)
              dom9Safe := fun q' v' hq' ws hws => (hinv.dom9Safe q' v' hq' ws hws).imp id (fun h => hsub_ng h)
              bindSafe := fun q' v' hq' => bindSafeEntry_mono hsub_ng (hinv.bindSafe q' v' hq') }
          exact hmis st1 hinv_st1 rfl hne_hon
    | other =>
      rw [hcl] at hspec
      have hc1 : c1 q = none := c1_none_of_inv hinv hstq hspec.1 hspec.2.2.2.1
      rw [hc1, bind_assoc, prob_runNodeEager_sampleBV256, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      have hinv1 := coupleInv_cache_common (v := v) hinv (Or.inl hc1) hstq hspec.2.2.2.1 hspec.2.1 hspec.2.2.1
        (fun fa hfa => by
          have hqa : queryAddr q = some (.dom6 fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val) := by
            rw [hfa, ← honQ_honEquiv_dom6 hp hn sk fa, queryAddr_honQ]
          exact absurd ⟨fa.1.1.isLt, fa.1.2.isLt, fa.2.1.isLt, fa.2.2.isLt⟩ (hspec.2.2.2.2 _ hqa))
        (fun ws hws => by
          have hqa : queryAddr q = some (.dom9 ws.1.1.1.val ws.1.1.2.1.val ws.1.1.2.2.val ws.1.2.val ws.2.val) := by
            rw [hws, ← honQ_honEquiv_dom9 hp hn sk ws, queryAddr_honQ]
          exact absurd ⟨ws.1.1.1.isLt, ws.1.1.2.1.isLt, ws.1.1.2.2.isLt, ws.1.2.isLt, ws.2.isLt⟩
            (hspec.2.2.2.2 _ hqa))
        (fun a hqa hib => absurd hib (hspec.2.2.2.2 a hqa))
      rw [hc1] at hinv1
      exact hk v (c1.cacheQuery q v) _ hinv1 (by simp [QueryCache.cacheQuery])
        ((CacheExtends.refl _).cacheQuery_of_none hstq v)
        ((CacheExtends.refl _).cacheQuery_of_none hc1 v)

/-! ### 4. Coupling `verifySpec` & Terminal Deterministic Contradiction -/

/-- Coupling `runWorld c1 (cutWorld B (liftM comp >>= k1))` to `blindHashComp hp tape comp B st k2`,
also proving that `comp` evaluates to `evalWithAnswerFn (hashOfCache c1') comp` and every query in
its `queryTrace` lands in `st'.c`! -/
private theorem couple_blindHashComp {α : Type} (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (log : SigningLog Params.sizes) (comp : OracleComp HashSpec α) :
    ∀ (B : Nat) (c1 : QueryCache HashSpec) (st : BlindState),
      CoupleInv sk hp hn tape c1 st log →
      ∀ (k1 : α → OracleComp World Bool)
        (k2 : α → Nat → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ a B' st', AlreadyDoomed sk hn st' →
          Pr[= true | runNodeEager hn (k2 a B' st' >>= finalCheckWith sk)] = 1) →
        (∀ a B' c1' st', CoupleInv sk hp hn tape c1' st' log →
          CacheExtends st.c st'.c → CacheExtends c1 c1' →
          a = evalWithAnswerFn (hashOfCache c1') comp →
          (∀ q ∈ queryTrace (hashOfCache c1') comp, st'.c q = some (hashOfCache c1' q)) →
          Pr[= true | runWorld c1' (cutWorld B' (k1 a))] ≤
            Pr[= true | runNodeEager hn (k2 a B' st' >>= finalCheckWith sk)]) →
        Pr[= true | runWorld c1 (cutWorld B (liftM comp >>= k1))] ≤
          Pr[= true | runNodeEager hn (blindHashComp hp tape comp B st k2 >>= finalCheckWith sk)] := by
  induction comp using OracleComp.inductionOn with
  | pure a =>
    intro B c1 st hinv k1 k2 _ hk
    simp only [liftM_pure, pure_bind]
    exact hk a B c1 st hinv (CacheExtends.refl _) (CacheExtends.refl _)
      (evalWithAnswerFn_pure _ a).symm (fun q hq => by rw [queryTrace_pure] at hq; cases hq)
  | query_bind h cont ih =>
    intro B c1 st hinv k1 k2 hdoomed hk
    have hb : (liftM (liftM (OracleSpec.query h) >>= cont) : OracleComp World α) >>= k1 =
        worldQuery (Sum.inr h) >>= fun v => (liftM (cont v) : OracleComp World α) >>= k1 := by
      rw [liftM_bind, bind_assoc]; rfl
    rw [hb]
    cases B with
    | zero =>
      rw [cutWorld_query_inr_zero, runWorld_pure, probOutput_pure]; simp
    | succ B' =>
      rw [cutWorld_query_inr_succ, runWorld_query_inr]
      change Pr[= true | match c1 h with
        | some v => runWorld c1 (cutWorld B' (liftM (cont v) >>= k1))
        | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
            runWorld (c1.cacheQuery h v) (cutWorld B' (liftM (cont v) >>= k1))] ≤
        Pr[= true | runNodeEager hn
          ((blindQueryStep hp tape h st fun v st' =>
            blindHashComp hp tape (cont v) B' st' k2) >>= finalCheckWith sk)]
      refine couple_blindQueryStep sk hp hn tape h c1 st log hinv
        (fun v c1' => runWorld c1' (cutWorld B' (liftM (cont v) >>= k1)))
        (fun v st' => blindHashComp hp tape (cont v) B' st' k2)
        (fun v st' hd' => prob_blindHashComp_of_doomed sk hp hn tape (cont v) B' st' hd' k2 hdoomed)
        (fun v c1' st' hinv' hst'_h hst_ext hc1_ext => ?_)
      refine ih v B' c1' st' hinv' k1 k2 hdoomed fun a B'' c1'' st'' hinv'' hst'_ext hc1'_ext ha htr => ?_
      have hst''_h : st''.c h = some v := hst'_ext h v hst'_h
      have hc1''_h : c1'' h = some v := hinv''.cAgree h v hst''_h
      have hfn_h : hashOfCache c1'' h = v := by simp [hashOfCache, hc1''_h]
      have heval_step : evalWithAnswerFn (hashOfCache c1'') (liftM (OracleSpec.query h) >>= cont) =
          evalWithAnswerFn (hashOfCache c1'') (cont (hashOfCache c1'' h)) := rfl
      have htr_step : queryTrace (hashOfCache c1'') (liftM (OracleSpec.query h) >>= cont) =
          insert h (queryTrace (hashOfCache c1'') (cont (hashOfCache c1'' h))) := rfl
      refine hk a B'' c1'' st'' hinv''
        (fun q' v' h' => hst'_ext q' v' (hst_ext q' v' h'))
        (fun q' v' h' => hc1'_ext q' v' (hc1_ext q' v' h'))
        (by rw [heval_step, hfn_h]; exact ha)
        (fun q hq => ?_)
      rw [htr_step, hfn_h] at hq
      rcases Finset.mem_insert.mp hq with rfl | hrest
      · rw [hfn_h]; exact hst''_h
      · exact htr q hrest

/-- Forward evaluation of `grindPow` from a cached prefix of failures + winning `gCtr`. -/
private theorem eval_grindPow_of_cached (hash : Hash) (r : Node) (mHash : BitVec 256)
    (gCtr : BitVec 32) (hlt : gCtr.toNat < POW_MAX_CTR)
    (hpow : powOk (hash (qMsgDigest gCtr.toNat r mHash)) = true)
    (hprev : ∀ c' < gCtr.toNat, powOk (hash (qMsgDigest c' r mHash)) = false) :
    evalWithAnswerFn hash (grindPow r mHash) = some (gCtr, hash (qMsgDigest gCtr.toNat r mHash)) := by
  have hgo : ∀ (rem ctr : Nat), ctr + rem = POW_MAX_CTR → ctr ≤ gCtr.toNat →
      evalWithAnswerFn hash (grindPowLoop r mHash rem ctr) =
        some (gCtr, hash (qMsgDigest gCtr.toNat r mHash)) := by
    intro rem
    induction rem with
    | zero => intro ctr hsum hle; omega
    | succ rem ih =>
      intro ctr hsum hle
      simp only [grindPowLoop, evalWithAnswerFn_bind, evalWithAnswerFn_queryH]
      by_cases he : ctr = gCtr.toNat
      · subst he
        simp only [hpow, ↓reduceIte, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq]
        exact ⟨BitVec.eq_of_toNat_eq (by simp), trivial⟩
      · have hltc : ctr < gCtr.toNat := by omega
        rw [hprev ctr hltc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (ctr + 1) (by omega) (by omega)
  exact hgo POW_MAX_CTR 0 (Nat.zero_add _) (Nat.zero_le _)

/-- Helper: `makeSigOpt` fields (`r`, `gCtr`, `wctr`) when it returns `some sig`. -/
private theorem makeSigOpt_fields {hp : PubTable} {hn : NodeTable} {r : Node} {gCtr : BitVec 32}
    {dig : BitVec 256} {sig : Sig} (h : makeSigOpt hp hn r gCtr dig = some sig) :
    sig.r = r ∧ sig.gCtr = gCtr ∧
      ∀ l : Fin HT_LAYERS, ∃ d_l,
        pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) = some (sig.wctr l, d_l) := by
  unfold makeSigOpt at h
  dsimp only at h
  generalize hg0 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨0, by decide⟩) = g0 at h
  generalize hg1 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨1, by decide⟩) = g1 at h
  generalize hg2 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨2, by decide⟩) = g2 at h
  generalize hg3 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨3, by decide⟩) = g3 at h
  generalize hg4 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨4, by decide⟩) = g4 at h
  cases g0 with
  | none => cases h
  | some p0 =>
    cases g1 with
    | none => cases h
    | some p1 =>
      cases g2 with
      | none => cases h
      | some p2 =>
        cases g3 with
        | none => cases h
        | some p3 =>
          cases g4 with
          | none => cases h
          | some p4 =>
            cases h
            refine ⟨rfl, rfl, fun l => ?_⟩
            rcases l with ⟨lv, hlv⟩
            dsimp [HT_LAYERS] at hlv
            interval_cases lv
            · exact ⟨p0.2, hg0⟩
            · exact ⟨p1.2, hg1⟩
            · exact ⟨p2.2, hg2⟩
            · exact ⟨p3.2, hg3⟩
            · exact ⟨p4.2, hg4⟩

/-- Helper: `makeSigOpt` is `some` whenever all 5 layers have `pubGrindWots = some _`. -/
private theorem makeSigOpt_isSome_of_all {hp : PubTable} {hn : NodeTable} {r : Node} {gCtr : BitVec 32}
    {dig : BitVec 256}
    (hall : ∀ l : Fin HT_LAYERS, ∃ p, pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) = some p) :
    ∃ sig, makeSigOpt hp hn r gCtr dig = some sig := by
  obtain ⟨p0, hg0⟩ := hall ⟨0, by decide⟩
  obtain ⟨p1, hg1⟩ := hall ⟨1, by decide⟩
  obtain ⟨p2, hg2⟩ := hall ⟨2, by decide⟩
  obtain ⟨p3, hg3⟩ := hall ⟨3, by decide⟩
  obtain ⟨p4, hg4⟩ := hall ⟨4, by decide⟩
  unfold makeSigOpt; dsimp only
  rw [hg0, hg1, hg2, hg3, hg4]
  exact ⟨_, rfl⟩

/-- Helper: `layerTree pos 0` and `layerLeaf pos 0` uniquely determine `pos`. -/
private theorem pos_eq_of_layer0 {p1 p2 : Nat}
    (htr : layerTree p1 0 = layerTree p2 0) (hlf : layerLeaf p1 0 = layerLeaf p2 0) :
    p1 = p2 := by
  have h1 : layerTree p1 0 = p1 / 512 := by
    unfold layerTree; rw [if_pos (by decide), Nat.shiftRight_eq_div_pow]
  have h2 : layerTree p2 0 = p2 / 512 := by
    unfold layerTree; rw [if_pos (by decide), Nat.shiftRight_eq_div_pow]
  have h3 : layerLeaf p1 0 = p1 % 512 := by
    unfold layerLeaf; rw [if_pos (by decide), Nat.mul_zero, Nat.shiftRight_zero]
  have h4 : layerLeaf p2 0 = p2 % 512 := by
    unfold layerLeaf; rw [if_pos (by decide), Nat.mul_zero, Nat.shiftRight_zero]
  rw [h1, h2] at htr; rw [h3, h4] at hlf
  omega

/-- Terminal deterministic contradiction: under `CoupleInv` and `¬ AlreadyDoomed`, a fresh
accepting verification trace is impossible! -/
private theorem couple_verify_contradiction (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (c1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes)
    (hinv : CoupleInv sk hp hn tape c1 st log) (hnd : ¬ AlreadyDoomed sk hn st)
    (msg : Message) (sigBytes : Bytes SIG_BYTES) (hfresh : ¬ log.Contains msg sigBytes)
    (hver : evalWithAnswerFn (hashOfCache c1) (verifySpec msg (pubPk hp) (decodeSig sigBytes)) = true)
    (htr : ∀ q ∈ queryTrace (hashOfCache c1) (verifySpec msg (pubPk hp) (decodeSig sigBytes)),
      st.c q = some (hashOfCache c1 q)) : False := by
  set hash : Hash := hashOfCache c1
  let post : WotsDigestAddr → BitVec 256 := fun x => hash (honQ sk (honEquiv (hp, hn)) (.dom5 x))
  let hp1 : PubTable := patchPostDom5 hp post
  have hagree1 : (honCache hp1 hn sk).AgreesWithFn hash :=
    honCacheCore_extends_patch hp hn sk c1 hinv.extCore
  have hpk_eq : evalWithAnswerFn hash (keygenSpec sk) = pubPk hp := by
    rw [honCache_agrees_pk hp1 hn sk hash hagree1, pubPk_patchPostDom5]
  have hcanon_pk : canonicalXmssRoot hash sk 4 0 = pubPk hp := by
    rw [← eval_keygenSpec_eq_canonical hash sk, hpk_eq]
  have hhash_st : ∀ q v, st.c q = some v → hash q = v := fun q v hq => by
    have hc1 := hinv.cAgree q v hq
    simp [hash, hashOfCache, hc1]
  have hlog_eval : ∀ m sb, log.Contains m sb →
      ∃ r mHash gCtr dig sig,
        st.rMap m = some r ∧
        st.c (qPrehash (pubPk hp) m) = some mHash ∧
        st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧
        evalWithAnswerFn hash (signSpec sk m) = some sig ∧
        makeSigOpt hp hn r gCtr dig = some sig ∧
        sb = encodeSig sig ∧
        hash (qPrehash (pubPk hp) m) = mHash ∧
        hash (qMsgDigest gCtr.toNat r mHash) = dig ∧
        sig.r = r ∧ sig.gCtr = gCtr ∧
        (∀ l : Fin HT_LAYERS, ∃ d_l,
          pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) = some (sig.wctr l, d_l)) ∧
        ∃ slot : Fin LIFETIME,
          (tape slot).1.val = digestPos dig ∧
          ∀ k : Fin FORS_TREES, ((tape slot).2 k).val = digestForsIdx dig k.val := by
    intro m sb hlog
    obtain ⟨r, mH, gCtr, dig, sig, hrm, hmH, hdig, hlt, hpow, hprev, hms, hsb, hslot⟩ :=
      hinv.logCons m sb hlog
    have hrm_c1 := hinv.rMapSync m
    rw [hrm] at hrm_c1
    obtain ⟨v0, hv0, hlo0⟩ := hrm_c1
    have hr_hash : hashLoNode (hash (qPrfMsg sk m)) = r := by
      have h1 : hash (qPrfMsg sk m) = v0 := by simp [hash, hashOfCache, hv0]
      rw [h1, hlo0]
    have hmH_hash : hash (qPrehash (pubPk hp) m) = mH := hhash_st _ _ hmH
    have hdig_hash : hash (qMsgDigest gCtr.toNat r mH) = dig := hhash_st _ _ hdig
    have hgp : evalWithAnswerFn hash (grindPow (hashLoNode (hash (qPrfMsg sk m)))
        (hash (qPrehash (pubPk hp1) m))) = some (gCtr, dig) := by
      have h1 : grindPow (hashLoNode (hash (qPrfMsg sk m))) (hash (qPrehash (pubPk hp1) m)) =
          grindPow r mH :=
        congrArg₂ grindPow hr_hash (by rw [pubPk_patchPostDom5, hmH_hash])
      have h2 := eval_grindPow_of_cached hash r mH gCtr hlt (by rw [hdig_hash]; exact hpow)
        (fun c' hc' => by
          obtain ⟨v', hv', hpf⟩ := hprev c' hc'
          rw [hhash_st _ _ hv']; exact hpf)
      exact (congrArg (evalWithAnswerFn hash) h1).trans
        (h2.trans (congrArg (fun d => some (gCtr, d)) hdig_hash))
    have hsign : evalWithAnswerFn hash (signSpec sk m) = some sig := by
      rw [honCache_eval_signSpec hp1 hn sk hash hagree1 m gCtr dig hgp,
        hr_hash, makeSigOpt_patchPostDom5, hms]
    obtain ⟨hsr, hsg, hsw⟩ := makeSigOpt_fields hms
    exact ⟨r, mH, gCtr, dig, sig, hrm, hmH, hdig, hsign, hms, hsb, hmH_hash, hdig_hash, hsr, hsg, hsw, hslot⟩
  set S := queryTrace hash (verifySpec msg (pubPk hp) (decodeSig sigBytes))
  have hsub : queryTrace hash (verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) (decodeSig sigBytes)) ⊆ S := by
    rw [hpk_eq]
  have hver' : evalWithAnswerFn hash (verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) (decodeSig sigBytes)) = true := by
    rw [hpk_eq]; exact hver
  have hno_node : ∀ na, (na, hn na) ∉ st.nodeGuesses := fun na hmem =>
    hnd (Or.inr ⟨(na, hn na), hmem, rfl⟩)
  -- Apply `verifySpec_fresh_contradiction`!
  refine verifySpec_fresh_contradiction hash sk log msg sigBytes S
    (fun m sb hlog => let ⟨_, _, _, _, sig, _, _, _, hsign, _, hsb, _⟩ := hlog_eval m sb hlog; ⟨sig, hsign, hsb⟩)
    hsub hver' hfresh ?_ ?_ ?_ ?_ ?_
  · -- 1. `NoBindCollision hash sk S`
    intro q hqS a hqa qh hqh hne
    have hstq : st.c q = some (hash q) := htr q hqS
    have hib : TreeAddrInBounds a := verifySpec_queryAddr_inBounds hash msg (pubPk hp) (decodeSig sigBytes) q hqS a hqa
    have hbind := hinv.bindSafe q (hash q) hstq a hqa hib
    cases a with
    | dom5 l tree leaf =>
      rcases hib with ⟨hl, ht, hlf⟩
      let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
      dsimp only [honQuery, honWotsDigestQ] at hqh
      have hdiv : (tree * 2 ^ layerHp l + leaf) / 2 ^ layerHp l = tree := by
        rw [Nat.mul_comm tree, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlf, Nat.add_zero]
      have hmod : (tree * 2 ^ layerHp l + leaf) % 2 ^ layerHp l = leaf := by
        rw [Nat.mul_comm tree, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
      have hcr : canonicalChildRoot hash sk l (tree * 2 ^ layerHp l + leaf) = pubChildRoot hp htl := by
        have h1 := honCache_agrees_childRoot hp1 hn sk hash hagree1 htl
        rw [pubChildRoot_patchPostDom5] at h1; exact h1
      have hgw_eq : evalWithAnswerFn hash (grindWots l tree leaf (pubChildRoot hp htl)) = pubGrindWots hp htl := by
        have h1 := honCache_agrees_grindWots hp1 hn sk hash hagree1 htl
        rw [pubChildRoot_patchPostDom5, pubGrindWots_patchPostDom5] at h1; exact h1
      rw [hdiv, hmod, hcr, hgw_eq] at hqh
      cases hgw : pubGrindWots hp htl with
      | none => rw [hgw] at hqh; cases hqh
      | some p =>
        rcases p with ⟨wctr, d⟩
        rw [hgw] at hqh; cases hqh
        have hd_eq : hashLoNode (hash (qWotsDigest l tree leaf wctr.toNat (pubChildRoot hp htl))) = d := by
          have hgw_h : evalWithAnswerFn hash (grindWots l tree leaf (pubChildRoot hp htl)) = some (wctr, d) := by
            rw [hgw_eq, hgw]
          exact (eval_grindWots_some hash l tree leaf (pubChildRoot hp htl) wctr d hgw_h).1.symm
        rw [hd_eq]
        exact hbind hl ht hlf wctr d hgw hne
    | dom6 tree0 leaf0 t idx =>
      rcases hib with ⟨ht, hlf, hft, hidx⟩
      let fa : ForsLeafAddr := ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩)
      dsimp only [honQuery, honForsLeafQ] at hqh; cases hqh
      have hsk_eq : honForsSk hash sk tree0 leaf0 t idx = hn (.forsSk fa) :=
        honCache_agrees_forsSk hp1 hn sk hash hagree1 (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) ⟨t, hft⟩ ⟨idx, hidx⟩
      have hval_eq : hashLoNode (hash (qForsLeaf tree0 leaf0 t idx (hn (.forsSk fa)))) = hashLoNode (hp (.dom6 fa)) := by
        have h1 := honCache_agrees_forsNodeVal hp1 hn sk hash hagree1 (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) ⟨t, hft⟩ 0
          (Nat.zero_le _) idx (by simpa using hidx)
        unfold honForsNodeVal honForsLeafQ at h1
        rw [hsk_eq, pubForsNodeVal_patchPostDom5] at h1
        unfold pubForsNodeVal at h1
        exact h1
      rw [hsk_eq] at hne ⊢; rw [hval_eq]
      exact hbind ht hlf hft hidx hne
    | dom7 tree0 leaf0 t h idx =>
      rcases hib with ⟨ht, hlf, hft, hh1, hh2, hidx⟩
      have hhne : h ≠ 0 := by omega
      dsimp only [honQuery, honForsNodeQ] at hqh
      rw [if_neg hhne] at hqh; cases hqh
      let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
      let t' : Fin FORS_TREES := ⟨t, hft⟩
      have hadd : h - 1 + 1 = h := by omega
      have h0 : 2 * idx < 2 ^ (FORS_HEIGHT - (h - 1)) := by
        have hexp : FORS_HEIGHT - (h - 1) = (FORS_HEIGHT - h) + 1 := by omega
        rw [hexp, Nat.pow_succ']; omega
      have h1 : 2 * idx + 1 < 2 ^ (FORS_HEIGHT - (h - 1)) := by
        have hexp : FORS_HEIGHT - (h - 1) = (FORS_HEIGHT - h) + 1 := by omega
        rw [hexp, Nat.pow_succ']; omega
      have hL : honForsNodeVal hash sk tree0 leaf0 t (h - 1) (2 * idx) =
          pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx) h0 := by
        rw [honCache_agrees_forsNodeVal hp1 hn sk hash hagree1 pos0 t' (h - 1) (by omega) (2 * idx) h0,
          pubForsNodeVal_patchPostDom5]
      have hR : honForsNodeVal hash sk tree0 leaf0 t (h - 1) (2 * idx + 1) =
          pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx + 1) h1 := by
        rw [honCache_agrees_forsNodeVal hp1 hn sk hash hagree1 pos0 t' (h - 1) (by omega) (2 * idx + 1) h1,
          pubForsNodeVal_patchPostDom5]
      rw [hadd, hL, hR] at hne ⊢
      have hval : hashLoNode (hash (qForsNode tree0 leaf0 t h idx
          (pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx) h0)
          (pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx + 1) h1))) =
          hashLoNode (hp (.dom7 (pos0, t', ⟨⟨h - 1, by omega⟩, ⟨idx, by
            have heq : FORS_HEIGHT - 1 - (h - 1) = FORS_HEIGHT - h := by omega
            rwa [heq]⟩⟩))) := by
        have hnode := honCache_agrees_forsNodeVal hp1 hn sk hash hagree1 pos0 t' ((h - 1) + 1) (by omega) idx (by rwa [hadd])
        rw [pubForsNodeVal_patchPostDom5] at hnode
        have hlhs : honForsNodeVal hash sk tree0 leaf0 t ((h - 1) + 1) idx =
            hashLoNode (hash (qForsNode tree0 leaf0 t h idx
              (pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx) h0)
              (pubForsNodeVal hp pos0 t' (h - 1) (by omega) (2 * idx + 1) h1))) := by
          unfold honForsNodeVal; rw [hadd, hL, hR]
        rw [← hlhs]; rw [hnode]; unfold pubForsNodeVal; rfl
      rw [hval]
      exact hbind ht hlf hft hh1 hh2 hidx hne
    | dom8 tree0 leaf0 =>
      rcases hib with ⟨ht, hlf⟩
      let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
      dsimp only [honQuery, honForsCompressQ] at hqh; cases hqh
      have hfn : (fun t : Fin FORS_TREES => honForsNodeVal hash sk tree0 leaf0 t.val FORS_HEIGHT 0) =
          (fun t : Fin FORS_TREES => pubForsNodeVal hp pos0 t FORS_HEIGHT le_rfl 0 (by simp)) := by
        funext t
        rw [honCache_agrees_forsNodeVal hp1 hn sk hash hagree1 pos0 t FORS_HEIGHT le_rfl 0 (by simp),
          pubForsNodeVal_patchPostDom5]
      rw [hfn] at hne ⊢
      have hval : hashLoNode (hash (qForsCompress tree0 leaf0 fun t =>
          pubForsNodeVal hp pos0 t FORS_HEIGHT le_rfl 0 (by simp))) = hashLoNode (hp (.dom8 pos0)) := by
        have h1 := honCache_agrees_forsRoot hp1 hn sk hash hagree1 pos0
        rw [← honForsRoot_eq_canonical] at h1
        unfold honForsCompressQ at h1
        rw [hfn, pubForsRoot_patchPostDom5] at h1
        exact h1
      rw [hval]
      exact hbind ht hlf hne
    | dom9 l tree leaf j step =>
      rcases hib with ⟨hl, ht, hlf, hj, hstep⟩
      let wc : WotsChainAddr := (⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩)
      dsimp only [honQuery, honWotsChainQ] at hqh; cases hqh
      have hcur : honWotsChainVal hash sk l tree leaf j step = hn (.wotsVal ⟨wc, ⟨step, hstep⟩⟩) := by
        have h1 := honCache_agrees_wotsChainVal hp1 hn sk hash hagree1 wc step (by dsimp [wc]; omega)
        rw [dif_pos hstep] at h1; exact h1
      rw [hcur] at hne ⊢
      have hnxt : hashLoNode (hash (qWotsChain l tree leaf j step (hn (.wotsVal ⟨wc, ⟨step, hstep⟩⟩)))) =
          if hs1 : step + 1 < wotsMaxDigit j then
            hn (.wotsVal ⟨wc, ⟨step + 1, hs1⟩⟩)
          else hashLoNode (hp (.dom9End wc)) := by
        have h1 := honCache_agrees_wotsChainVal hp1 hn sk hash hagree1 wc (step + 1) (by dsimp [wc]; omega)
        change hashLoNode (hash (qWotsChain l tree leaf j step (honWotsChainVal hash sk l tree leaf j step))) = _ at h1
        rw [hcur] at h1; exact h1
      rw [hnxt]
      have hb := hbind hl ht hlf hj hstep hne
      by_cases hs1 : step + 1 < wotsMaxDigit j
      · rw [dif_pos hs1] at hb ⊢
        rcases hb with hne' | hmem
        · exact hne'
        · exact absurd hmem (hno_node _)
      · rw [dif_neg hs1] at hb ⊢
        exact hb
    | dom10 l tree leaf =>
      rcases hib with ⟨hl, ht, hlf⟩
      let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
      dsimp only [honQuery, honWotsCompressQ] at hqh; cases hqh
      have hends : (fun j : Fin WOTS_LEN => honWotsChainVal hash sk l tree leaf j.val (wotsMaxDigit j.val)) =
          (fun j : Fin WOTS_LEN => hashLoNode (hp (.dom9End (htl, j)))) := by
        funext j
        have h1 := honCache_agrees_wotsChainVal hp1 hn sk hash hagree1 (htl, j) (wotsMaxDigit j.val) le_rfl
        rw [dif_neg (Nat.lt_irrefl _)] at h1; exact h1
      rw [hends] at hne ⊢
      have hval : hashLoNode (hash (qWotsCompress l tree leaf fun j => hashLoNode (hp (.dom9End (htl, j))))) =
          hashLoNode (hp (.dom10 htl)) := by
        have h1 := honCache_agrees_xmssNodeVal hp1 hn sk hash hagree1 ⟨l, hl⟩ ⟨tree, ht⟩ 0
          (Nat.zero_le _) leaf (by simpa using hlf)
        unfold honXmssNodeVal honWotsCompressQ at h1
        rw [hends, pubXmssNodeVal_patchPostDom5] at h1
        rw [h1]; unfold pubXmssNodeVal; rfl
      rw [hval]
      exact hbind hl ht hlf hne
    | dom11 l tree h idx =>
      rcases hib with ⟨hl, ht, hh1, hh2, hidx⟩
      have hhne : h ≠ 0 := by omega
      dsimp only [honQuery, honXmssNodeQ] at hqh
      rw [if_neg hhne] at hqh; cases hqh
      let l' : Fin HT_LAYERS := ⟨l, hl⟩
      let tr' : Fin (2 ^ (HT_HEIGHT - layerShift l - layerHp l)) := ⟨tree, ht⟩
      have hadd : h - 1 + 1 = h := by omega
      have h0 : 2 * idx < 2 ^ (layerHp l - (h - 1)) := by
        have hexp : layerHp l - (h - 1) = (layerHp l - h) + 1 := by omega
        rw [hexp, Nat.pow_succ']; omega
      have h1 : 2 * idx + 1 < 2 ^ (layerHp l - (h - 1)) := by
        have hexp : layerHp l - (h - 1) = (layerHp l - h) + 1 := by omega
        rw [hexp, Nat.pow_succ']; omega
      have hL : honXmssNodeVal hash sk l tree (h - 1) (2 * idx) =
          pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx) (by dsimp [l']; exact h0) := by
        rw [honCache_agrees_xmssNodeVal hp1 hn sk hash hagree1 l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx) (by dsimp [l']; exact h0),
          pubXmssNodeVal_patchPostDom5]
      have hR : honXmssNodeVal hash sk l tree (h - 1) (2 * idx + 1) =
          pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx + 1) (by dsimp [l']; exact h1) := by
        rw [honCache_agrees_xmssNodeVal hp1 hn sk hash hagree1 l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx + 1) (by dsimp [l']; exact h1),
          pubXmssNodeVal_patchPostDom5]
      rw [hadd, hL, hR] at hne ⊢
      have hval : hashLoNode (hash (qXmssNode l tree h idx
          (pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx) (by dsimp [l']; exact h0))
          (pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx + 1) (by dsimp [l']; exact h1)))) =
          hashLoNode (hp (.dom11 ⟨l', tr', ⟨h - 1, by dsimp [l']; omega⟩, ⟨idx, by
            have heq : layerHp l - 1 - (h - 1) = layerHp l - h := by omega
            dsimp [l']; rwa [heq]⟩⟩)) := by
        have hnode := honCache_agrees_xmssNodeVal hp1 hn sk hash hagree1 l' tr' ((h - 1) + 1) (by dsimp [l']; omega) idx (by dsimp [l']; rwa [hadd])
        rw [pubXmssNodeVal_patchPostDom5] at hnode
        have hlhs : honXmssNodeVal hash sk l tree ((h - 1) + 1) idx =
            hashLoNode (hash (qXmssNode l tree h idx
              (pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx) (by dsimp [l']; exact h0))
              (pubXmssNodeVal hp l' tr' (h - 1) (by dsimp [l']; omega) (2 * idx + 1) (by dsimp [l']; exact h1)))) := by
          unfold honXmssNodeVal; rw [hadd, hL, hR]
        rw [← hlhs]; rw [hnode]; unfold pubXmssNodeVal; rfl
      rw [hval]
      exact hbind hl ht hh1 hh2 hidx hne
  · -- 2. `NoDom3Collision hash (evalWithAnswerFn hash (keygenSpec sk)) log msg`
    intro m sb hlog heq
    rw [hpk_eq] at heq
    have hq_mem : qPrehash (pubPk hp) msg ∈ S := by
      dsimp only [S]; unfold verifySpec
      rw [queryTrace_bind, queryTrace_queryH]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hst_msg : st.c (qPrehash (pubPk hp) msg) = some (hash (qPrehash (pubPk hp) msg)) := htr _ hq_mem
    obtain ⟨_, mH, _, _, _, _, hmH, _, _, _, _, hmH_hash, _⟩ := hlog_eval m sb hlog
    have hst_m : st.c (qPrehash (pubPk hp) m) = some (hash (qPrehash (pubPk hp) msg)) := by
      rw [hmH, ← hmH_hash]; exact congrArg some heq.symm
    have hqeq := hinv.dom3Unique _ _ _ hst_msg hst_m (queryDomain_qPrehash _ _) (queryDomain_qPrehash _ _)
    exact qPrehash_inj hqeq
  · -- 3. `NoUnrevealedDom6 hash sk log S`
    intro tree0 leaf0 t idx ht hlf hft hidx hmem
    let fa : ForsLeafAddr := ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩)
    have hsk_eq : honForsSk hash sk tree0 leaf0 t idx = hn (.forsSk fa) :=
      honCache_agrees_forsSk hp1 hn sk hash hagree1 (⟨tree0, ht⟩, ⟨leaf0, hlf⟩) ⟨t, hft⟩ ⟨idx, hidx⟩
    have hq_eq : honForsLeafQ hash sk tree0 leaf0 t idx = qForsLeaf tree0 leaf0 t idx (hn (.forsSk fa)) := by
      unfold honForsLeafQ; rw [hsk_eq]
    have hstq := htr _ hmem
    rw [hq_eq] at hstq
    rcases hinv.dom6Safe _ _ hstq fa rfl with hnc_ne | hguess
    · cases hnc : st.nc (.forsSk fa) with
      | none => exact absurd hnc hnc_ne
      | some u =>
        obtain ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, hms, hsb, htr0, hlf0, hfidx⟩ :=
          hinv.revFors fa u hnc
        obtain ⟨r', mH', gCtr', dig', sig', hrm', hmH', hdig', hsign', hms', hsb', hmH_h, hdig_h, hsr, hsg, _⟩ :=
          hlog_eval m sb hlog
        have hr_eq : r' = r := Option.some.inj (hrm'.symm.trans hrm)
        have hmH_eq : mH' = mH := Option.some.inj (hmH'.symm.trans hmH)
        have hdig_sig : hash (qMsgDigest sig'.gCtr.toNat sig'.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m))) = dig' := by
          rw [hsg, hsr, hcanon_pk, hmH_h, hdig_h]
        have hsig_eq : sig' = sig := by
          -- Both encode to `sb`!
          have henc : encodeSig sig' = encodeSig sig := hsb'.symm.trans hsb
          have := congrArg decodeSig henc
          rwa [decodeSig_encodeSig, decodeSig_encodeSig] at this
        subst hsig_eq
        have hdig_eq : dig' = dig := by
          have hsg2 : gCtr = sig'.gCtr := (makeSigOpt_fields hms).2.1.symm
          rw [hr_eq, hmH_eq, ← hsg, ← hsg2] at hdig'
          exact Option.some.inj (hdig'.symm.trans hdig)
        exact ⟨m, sb, hlog, sig', hsign', by rw [hdig_sig, hdig_eq]; exact ⟨htr0, hlf0, hfidx⟩⟩
    · exact absurd hguess (hno_node _)
  · -- 4. `NoUnrevealedDom9 hash sk log S`
    intro l tree leaf j step ht hlf hj hstep hmem
    let ws : WotsStepAddr := ⟨(⟨l, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩), ⟨step, hstep⟩⟩
    have hcur : honWotsChainVal hash sk l.val tree leaf j step = hn (.wotsVal ws) := by
      have h1 := honCache_agrees_wotsChainVal hp1 hn sk hash hagree1 ws.1 step (by dsimp [ws]; omega)
      rw [dif_pos hstep] at h1; exact h1
    have hq_eq : honWotsChainQ hash sk l.val tree leaf j step = qWotsChain l.val tree leaf j step (hn (.wotsVal ws)) := by
      unfold honWotsChainQ; rw [hcur]
    have hstq := htr _ hmem
    rw [hq_eq] at hstq
    rcases hinv.dom9Safe _ _ hstq ws rfl with hnc_ne | hguess
    · cases hnc : st.nc (.wotsVal ws) with
      | none => exact absurd hnc hnc_ne
      | some u =>
        obtain ⟨m, sb, hlog, r, mH, gCtr, dig, sig, hrm, hmH, hdig, hms, hsb, htr_l, hlf_l, wctr, d_l, hgw, hle⟩ :=
          hinv.revWots ws u hnc
        obtain ⟨r', mH', gCtr', dig', sig', hrm', hmH', hdig', hsign', hms', hsb', hmH_h, hdig_h, hsr, hsg, hsw, _⟩ :=
          hlog_eval m sb hlog
        have hr_eq : r' = r := Option.some.inj (hrm'.symm.trans hrm)
        have hmH_eq : mH' = mH := Option.some.inj (hmH'.symm.trans hmH)
        have hsig_eq : sig' = sig := by
          have henc : encodeSig sig' = encodeSig sig := hsb'.symm.trans hsb
          have := congrArg decodeSig henc
          rwa [decodeSig_encodeSig, decodeSig_encodeSig] at this
        subst hsig_eq
        have hdig_eq : dig' = dig := by
          have hsg2 : gCtr = sig'.gCtr := (makeSigOpt_fields hms).2.1.symm
          rw [hr_eq, hmH_eq, ← hsg, ← hsg2] at hdig'
          exact Option.some.inj (hdig'.symm.trans hdig)
        have hdig_sig : hash (qMsgDigest sig'.gCtr.toNat sig'.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m))) = dig := by
          rw [hsg, hsr, hcanon_pk, hmH_h, hdig_h, hdig_eq]
        have hhtl_eq : htLeafOfPos (digestPos dig) (digestPos_lt dig) l = ws.1.1 := by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr_l) (Fin.ext hlf_l)))
        obtain ⟨d_l', hgw'⟩ := hsw l
        rw [hdig_eq, hhtl_eq, hgw] at hgw'
        have hpair := Option.some.inj hgw'
        have hwctr_eq : wctr = sig'.wctr l := congrArg Prod.fst hpair
        have hd_eq : d_l = d_l' := congrArg Prod.snd hpair
        have hglob : tree * 2 ^ layerHp l.val + leaf = layerGlobalLeaf (digestPos dig) l.val := by
          have h2 := Nat.div_add_mod (layerGlobalLeaf (digestPos dig) l.val) (2 ^ layerHp l.val)
          rw [← layerTree_eq_globalDiv (digestPos dig) l.val (digestPos_lt dig) l.isLt,
            ← layerLeaf_eq_globalMod (digestPos dig) l.val l.isLt, htr_l, hlf_l] at h2
          linarith
        have hcr : canonicalChildRoot hash sk l.val (layerGlobalLeaf (digestPos dig) l.val) = pubChildRoot hp ws.1.1 := by
          rw [← hglob]
          have h1 := honCache_agrees_childRoot hp1 hn sk hash hagree1 ws.1.1
          rw [pubChildRoot_patchPostDom5] at h1; exact h1
        have hgw_eval : evalWithAnswerFn hash (grindWots l.val tree leaf
            (canonicalChildRoot hash sk l.val (layerGlobalLeaf (digestPos dig) l.val))) = some (sig'.wctr l, d_l) := by
          rw [hcr]
          have h1 := honCache_agrees_grindWots hp1 hn sk hash hagree1 ws.1.1
          rw [pubChildRoot_patchPostDom5, pubGrindWots_patchPostDom5] at h1
          rw [h1, hgw, hwctr_eq]
        exact ⟨m, sb, hlog, sig', hsign', by rw [hdig_sig]; exact ⟨htr_l, hlf_l, d_l, hgw_eval, hle⟩⟩
    · exact absurd hguess (hno_node _)
  · -- 5. `NoCoveredFreshDom4 hash sk log S`
    intro gCtr r mH q hqS hpow hcov_log
    have hstq : st.c q = some (hash q) := htr q hqS
    rcases hinv.dom4Sync q (hash q) hstq (queryDomain_qMsgDigest _ _ _) with
      ⟨m, r0, hrm, mH0, hmH, ctr, hctr, hqeq, hprev, _, hlog_of_sig⟩ | ⟨hncov, _⟩
    · -- Branch 1: `q` was generated by our signing oracle for `(m, r0, mH0, ctr)`!
      -- From `hcov_log ⟨0, by decide⟩`, `digestPos (hash q)` already succeeded on all 5 HT layers,
      -- so `makeSigOpt hp hn r0 (BitVec.ofNat 32 ctr) (hash q)` MUST be `some sig`!
      obtain ⟨m0, sb0, hlog0, sig0, hsign0, htr0, hlf0, _⟩ := hcov_log ⟨0, by decide⟩
      obtain ⟨_, _, _, dig0, sig0', _, _, _, hsign0', _, _, hmH0_h, hdig0_h, hsr0, hsg0, hsw0, _⟩ :=
        hlog_eval m0 sb0 hlog0
      have hsig0_eq : sig0 = sig0' := Option.some.inj (hsign0.symm.trans hsign0')
      subst hsig0_eq
      have hdig0_eq : hash (qMsgDigest sig0.gCtr.toNat sig0.r
          (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m0))) = dig0 := by
        rw [hsg0, hsr0, hcanon_pk, hmH0_h, hdig0_h]
      rw [hdig0_eq] at htr0 hlf0
      have hpos_eq : digestPos dig0 = digestPos (hash q) := pos_eq_of_layer0 htr0 hlf0
      have hall5 : ∀ l : Fin HT_LAYERS, ∃ p,
          pubGrindWots hp (htLeafOfPos (digestPos (hash q)) (digestPos_lt (hash q)) l) = some p := by
        intro l
        obtain ⟨d_l, hg_l⟩ := hsw0 l
        have hht_eq : htLeafOfPos (digestPos (hash q)) (digestPos_lt (hash q)) l =
            htLeafOfPos (digestPos dig0) (digestPos_lt dig0) l := by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simp [htLeafOfPos, hpos_eq]))
            (Fin.ext (by simp [htLeafOfPos, hpos_eq]))))
        rw [hht_eq]; exact ⟨(sig0.wctr l, d_l), hg_l⟩
      obtain ⟨sig, hms⟩ := makeSigOpt_isSome_of_all (hp := hp) (hn := hn) (r := r0)
        (gCtr := BitVec.ofNat 32 ctr) (dig := hash q) hall5
      have hlog_m : log.Contains m (encodeSig sig) := hlog_of_sig hpow sig hms
      have hrm_c1 := hinv.rMapSync m
      rw [hrm] at hrm_c1
      obtain ⟨v0, hv0, hlo0⟩ := hrm_c1
      have hr_hash : hashLoNode (hash (qPrfMsg sk m)) = r0 := by
        have h1 : hash (qPrfMsg sk m) = v0 := by simp [hash, hashOfCache, hv0]
        rw [h1, hlo0]
      have hmH_hash : hash (qPrehash (pubPk hp) m) = mH0 := hhash_st _ _ hmH
      have hctr32 : ctr < 2 ^ 32 := by dsimp [POW_MAX_CTR] at hctr; omega
      have htoNat : (BitVec.ofNat 32 ctr).toNat = ctr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr32]
      have hgp : evalWithAnswerFn hash (grindPow (hashLoNode (hash (qPrfMsg sk m)))
          (hash (qPrehash (pubPk hp1) m))) = some (BitVec.ofNat 32 ctr, hash q) := by
        have h1 : grindPow (hashLoNode (hash (qPrfMsg sk m))) (hash (qPrehash (pubPk hp1) m)) =
            grindPow r0 mH0 :=
          congrArg₂ grindPow hr_hash (by rw [pubPk_patchPostDom5, hmH_hash])
        have hq_eq' : qMsgDigest (BitVec.ofNat 32 ctr).toNat r0 mH0 = q := by
          rw [htoNat]; exact hqeq.symm
        have hq_sub : evalH hash (qMsgDigest (BitVec.ofNat 32 ctr).toNat r0 mH0) = evalH hash q :=
          congrArg (evalH hash) hq_eq'
        have h2 := eval_grindPow_of_cached hash r0 mH0 (BitVec.ofNat 32 ctr) (by rw [htoNat]; exact hctr)
          (by change powOk (evalH hash (qMsgDigest (BitVec.ofNat 32 ctr).toNat r0 mH0)) = true; rw [hq_sub]; exact hpow)
          (fun c' hc' => by
            rw [htoNat] at hc'
            obtain ⟨v', hv', hpf⟩ := hprev c' hc'
            rw [hhash_st _ _ hv']; exact hpf)
        exact (congrArg (evalWithAnswerFn hash) h1).trans
          (h2.trans (congrArg (fun d : BitVec 256 => some (BitVec.ofNat 32 ctr, d)) hq_sub))
      have hsign_m : evalWithAnswerFn hash (signSpec sk m) = some sig := by
        rw [honCache_eval_signSpec hp1 hn sk hash hagree1 m (BitVec.ofNat 32 ctr) (hash q) hgp,
          hr_hash, makeSigOpt_patchPostDom5, hms]
      obtain ⟨hsr, hsg, _⟩ := makeSigOpt_fields hms
      exact ⟨m, encodeSig sig, hlog_m, sig, hsign_m, by
        rw [hsg, htoNat, hsr, hcanon_pk, hmH_hash]; exact hqeq⟩
    · -- Branch 2: `¬ tapeCovers tape (hash q)`, contradicting `hcov_log`!
      exfalso; apply hncov
      refine ⟨hpow, fun t => ?_⟩
      obtain ⟨m_t, sb_t, hlog_t, sig_t, hsign_t, htr_t, hlf_t, hfidx_t⟩ := hcov_log t
      obtain ⟨_, _, _, dig_t, sig_t', _, _, _, hsign_t', _, _, hmH_t, hdig_t, hsr_t, hsg_t, _, slot_t, hpos_s, hf_s⟩ :=
        hlog_eval m_t sb_t hlog_t
      have hs_eq : sig_t = sig_t' := Option.some.inj (hsign_t.symm.trans hsign_t')
      subst hs_eq
      have hdig_eq : hash (qMsgDigest sig_t.gCtr.toNat sig_t.r
          (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m_t))) = dig_t := by
        rw [hsg_t, hsr_t, hcanon_pk, hmH_t, hdig_t]
      rw [hdig_eq] at htr_t hlf_t hfidx_t
      have hpos_eq : digestPos dig_t = digestPos (hash q) := pos_eq_of_layer0 htr_t hlf_t
      exact ⟨slot_t, hpos_s.trans hpos_eq, (hf_s t).trans hfidx_t⟩

/-! ### 5. Coupling `makeSigOptBlind`, `blindGrindPowAux`, `blindFastSign`, `blindAdv` -/

/-- Helper: `SigningLog.Contains` is preserved when appending a new entry. -/
private theorem signingLog_contains_append {log : SigningLog Params.sizes}
    {m m0 : Message} {sb : Bytes SIG_BYTES} {res : Option (Bytes SIG_BYTES)}
    (h : log.Contains m sb) :
    (log ++ [(⟨m0, res⟩ : Sigma (SigningSpec Params.sizes).Range)]).Contains m sb := by
  rcases h with ⟨e, he, h1, h2⟩
  exact ⟨e, List.mem_append_left _ he, h1, h2⟩

private theorem signingLog_contains_append_self {log : SigningLog Params.sizes}
    {m : Message} {sb : Bytes SIG_BYTES} :
    (log ++ [(⟨m, some sb⟩ : Sigma (SigningSpec Params.sizes).Range)]).Contains m sb :=
  ⟨⟨m, some sb⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩

/-- Coupling `revealNodes` under `CoupleInv`: every address in `addrs` gets revealed into `st'.nc`
with value `hn na` (or aborts with `pure none`, probability `1`), preserving `CoupleInv`. -/
private theorem couple_revealNodes (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (c1 : QueryCache HashSpec) (log : SigningLog Params.sizes)
    (m : Message) (r : Node) (mHash : BitVec 256) (gCtr : BitVec 32) (dig : BitVec 256) (sig : Sig)
    (hlog : log.Contains m (encodeSig sig)) (hms : makeSigOpt hp hn r gCtr dig = some sig) :
    ∀ (addrs : List NodeAddr),
      (∀ na ∈ addrs,
        (∃ fa, na = .forsSk fa ∧
          layerTree (digestPos dig) 0 = fa.1.1.val ∧
          layerLeaf (digestPos dig) 0 = fa.1.2.val ∧
          digestForsIdx dig fa.2.1.val = fa.2.2.val) ∨
        (∃ ws, na = .wotsVal ws ∧
          layerTree (digestPos dig) ws.1.1.1.val = ws.1.1.2.1.val ∧
          layerLeaf (digestPos dig) ws.1.1.1.val = ws.1.1.2.2.val ∧
          ∃ wctr d_l, pubGrindWots hp ws.1.1 = some (wctr, d_l) ∧
            wotsDigit d_l ws.1.2.val ≤ ws.2.val)) →
      ∀ (st : BlindState), CoupleInv sk hp hn tape c1 st log →
        st.rMap m = some r →
        st.c (qPrehash (pubPk hp) m) = some mHash →
        st.c (qMsgDigest gCtr.toNat r mHash) = some dig →
        ∀ (p : ProbComp Bool)
          (k : BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
          (∀ st', CoupleInv sk hp hn tape c1 st' log →
            st'.c = st.c → st'.rMap = st.rMap →
            (∀ na u, st.nc na = some u → st'.nc na = some u) →
            (∀ na ∈ addrs, st'.nc na = some (hn na)) →
            Pr[= true | p] ≤ Pr[= true | runNodeEager hn (k st' >>= finalCheckWith sk)]) →
          Pr[= true | p] ≤
            Pr[= true | runNodeEager hn (revealNodes addrs st k >>= finalCheckWith sk)] := by
  intro addrs
  induction addrs with
  | nil =>
    intro _ st hinv _ _ _ p k hk
    exact hk st hinv rfl rfl (fun _ _ h => h) (fun _ h => by cases h)
  | cons na rest ih =>
    intro hspec st hinv hrm hmH hdig p k hk
    unfold revealNodes getNode
    cases hna : st.nc na with
    | some u =>
      have hu : hn na = u := hinv.ncAgree na u hna
      refine ih (fun a ha => hspec a (List.mem_cons_of_mem _ ha)) st hinv hrm hmH hdig p k
        fun st' hinv' hc' hrm' hnc_mono hrest =>
          hk st' hinv' hc' hrm' hnc_mono fun a ha => by
            rcases List.mem_cons.mp ha with rfl | hr
            · rw [hu]; exact hnc_mono a u hna
            · exact hrest a hr
    | none =>
      rw [bind_assoc, runNodeEager_node]
      by_cases hhit : (na, hn na) ∈ st.nodeGuesses
      · simp only [hhit, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
      · simp only [hhit, ↓reduceIte]
        let st1 : BlindState :=
          { st with
            nc := st.nc.cacheQuery na (hn na)
            nodeGuesses := st.nodeGuesses.filter (fun q => q.1 ≠ na) }
        have hspec_na := hspec na (List.mem_cons_self ..)
        have hinv1 : CoupleInv sk hp hn tape c1 st1 log :=
          { hinv with
            ncAgree := fun na' u' h' => by
              by_cases he : na' = na
              · subst he; simp [st1, QueryCache.cacheQuery] at h'; exact h'
              · simp [st1, QueryCache.cacheQuery, he] at h'; exact hinv.ncAgree na' u' h'
            revFors := fun fa u' h' => by
              by_cases he : NodeAddr.forsSk fa = na
              · rcases hspec_na with ⟨fa', hfa', htr0, hlf0, hfidx⟩ | ⟨ws', hws', _⟩
                · rw [← he] at hfa'; cases hfa'
                  exact ⟨m, encodeSig sig, hlog, r, mHash, gCtr, dig, sig, hrm, hmH, hdig, hms, rfl, htr0, hlf0, hfidx⟩
                · rw [← he] at hws'; cases hws'
              · simp [st1, QueryCache.cacheQuery, he] at h'; exact hinv.revFors fa u' h'
            revWots := fun ws u' h' => by
              by_cases he : NodeAddr.wotsVal ws = na
              · rcases hspec_na with ⟨fa', hfa', _⟩ | ⟨ws', hws', htr_l, hlf_l, wctr, d_l, hgw, hle⟩
                · rw [← he] at hfa'; cases hfa'
                · rw [← he] at hws'; cases hws'
                  exact ⟨m, encodeSig sig, hlog, r, mHash, gCtr, dig, sig, hrm, hmH, hdig, hms, rfl, htr_l, hlf_l, wctr, d_l, hgw, hle⟩
              · simp [st1, QueryCache.cacheQuery, he] at h'; exact hinv.revWots ws u' h'
            dom6Safe := fun q' v' hq' fa hfa => by
              by_cases he : NodeAddr.forsSk fa = na
              · exact Or.inl (by rw [he]; simp [st1, QueryCache.cacheQuery])
              · rcases hinv.dom6Safe q' v' hq' fa hfa with hne | hmem
                · exact Or.inl (by simp [st1, QueryCache.cacheQuery, he]; exact hne)
                · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, he⟩)
            dom9Safe := fun q' v' hq' ws hws => by
              by_cases he : NodeAddr.wotsVal ws = na
              · exact Or.inl (by rw [he]; simp [st1, QueryCache.cacheQuery])
              · rcases hinv.dom9Safe q' v' hq' ws hws with hne | hmem
                · exact Or.inl (by simp [st1, QueryCache.cacheQuery, he]; exact hne)
                · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, he⟩)
            bindSafe := fun q' v' hq' a hqa hib => by
              have hb := hinv.bindSafe q' v' hq' a hqa hib
              cases a with
              | dom5 _ _ _ | dom6 _ _ _ _ | dom7 _ _ _ _ _ | dom8 _ _ | dom10 _ _ _ | dom11 _ _ _ _ => exact hb
              | dom9 l' tr' lf' j' s' =>
                intro hl' ht' hlf' hj' hs' hne'
                have h1 := hb hl' ht' hlf' hj' hs' hne'
                by_cases hs1' : s' + 1 < wotsMaxDigit j'
                · simp only [hs1', ↓reduceDIte] at h1 ⊢
                  rcases h1 with hne_v | hmem
                  · exact Or.inl hne_v
                  · by_cases hena : NodeAddr.wotsVal ⟨(⟨⟨l', hl'⟩, ⟨tr', ht'⟩, ⟨lf', hlf'⟩⟩, ⟨j', hj'⟩), ⟨s' + 1, hs1'⟩⟩ = na
                    · rw [hena] at hmem; exact absurd hmem hhit
                    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hena⟩)
                · simpa [hs1'] using h1 }
        have hnc1_mono : ∀ a u, st.nc a = some u → st1.nc a = some u := fun a u hu => by
          have hne : a ≠ na := fun e => by rw [e, hna] at hu; cases hu
          simp [st1, QueryCache.cacheQuery, hne, hu]
        refine ih (fun a ha => hspec a (List.mem_cons_of_mem _ ha)) st1 hinv1 hrm hmH hdig p k
          fun st' hinv' hc' hrm' hnc'_mono hrest =>
            hk st' hinv' hc' hrm' (fun a u hu => hnc'_mono a u (hnc1_mono a u hu)) fun a ha => by
              rcases List.mem_cons.mp ha with rfl | hr
              · exact hnc'_mono a (hn a) (by simp [st1, QueryCache.cacheQuery])
              · exact hrest a hr

/-- Once all `na ∈ sigRevealAddrs hp dig` satisfy `nc na = some (hn na)`, `makeSigOptFromCache`
equals `makeSigOpt hp hn`! -/
private theorem makeSigOptFromCache_eq_makeSigOpt (hp : PubTable) (hn : NodeTable)
    (nc : QueryCache NodeSpec) (r : Node) (gCtr : BitVec 32) (dig : BitVec 256)
    (hrev : ∀ na ∈ sigRevealAddrs hp dig, nc na = some (hn na)) :
    makeSigOptFromCache hp nc r gCtr dig = makeSigOpt hp hn r gCtr dig := by
  unfold makeSigOptFromCache makeSigOpt
  dsimp only
  generalize hg0 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨0, by decide⟩) = g0
  generalize hg1 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨1, by decide⟩) = g1
  generalize hg2 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨2, by decide⟩) = g2
  generalize hg3 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨3, by decide⟩) = g3
  generalize hg4 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨4, by decide⟩) = g4
  cases g0 with
  | none => rfl
  | some p0 =>
    cases g1 with
    | none => rfl
    | some p1 =>
      cases g2 with
      | none => rfl
      | some p2 =>
        cases g3 with
        | none => rfl
        | some p3 =>
          cases g4 with
          | none => rfl
          | some p4 =>
            dsimp only
            congr 1
            have hmk : ∀ (f1 f2 : Fin FORS_TREES → Node)
                (fa : Fin FORS_TREES → Fin FORS_HEIGHT → Node)
                (w1 w2 : Fin HT_LAYERS → Fin WOTS_LEN → Node)
                (ha : (l : Fin HT_LAYERS) → Fin (layerHp l.val) → Node)
                (wc : Fin HT_LAYERS → BitVec 16),
                f1 = f2 → w1 = w2 →
                ({ r := r, forsSk := f1, forsAuth := fa, wotsSig := w1, htAuth := ha, gCtr := gCtr, wctr := wc } : Sig) =
                { r := r, forsSk := f2, forsAuth := fa, wotsSig := w2, htAuth := ha, gCtr := gCtr, wctr := wc } := by
              rintro _ _ _ _ _ _ _ rfl rfl; rfl
            apply hmk
            · funext t
              have hmem : NodeAddr.forsSk (pos0OfPos (digestPos dig) (digestPos_lt dig), t,
                  ⟨digestForsIdx dig t.val, digestForsIdx_lt dig t.val⟩) ∈ sigRevealAddrs hp dig := by
                unfold sigRevealAddrs
                refine List.mem_append_left _ ?_
                exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
              rw [hrev _ hmem]; rfl
            · funext l j
              have hgw_l : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) =
                  some (match l.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4) := by
                rcases l with ⟨lv, hlv⟩; dsimp [HT_LAYERS] at hlv
                interval_cases lv <;> assumption
              split_ifs with hlt
              · have hmem : NodeAddr.wotsVal ⟨(htLeafOfPos (digestPos dig) (digestPos_lt dig) l, j),
                    ⟨wotsDigit (match l.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4).2 j.val, hlt⟩⟩ ∈
                    sigRevealAddrs hp dig := by
                  unfold sigRevealAddrs
                  refine List.mem_append_right _ ?_
                  rw [List.mem_flatMap]
                  refine ⟨l, List.mem_finRange l, ?_⟩
                  rw [hgw_l, List.mem_filterMap]
                  refine ⟨j, List.mem_finRange j, ?_⟩
                  dsimp only; split_ifs; rfl; exact absurd hlt ‹_›
                exact congrArg (fun o : Option Node => o.getD 0) (hrev _ hmem)
              · rfl

/-- Coupling `makeSigOptBlind` to `makeSigOpt` on a state already satisfying `CoupleInv` for `log'`. -/
private theorem couple_makeSigOptBlind (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (c1 : QueryCache HashSpec) (st : BlindState) (log' : SigningLog Params.sizes)
    (m : Message) (r : Node) (mHash : BitVec 256) (gCtr : BitVec 32) (dig : BitVec 256)
    (hinv : CoupleInv sk hp hn tape c1 st log')
    (hrm : st.rMap m = some r)
    (hmH : st.c (qPrehash (pubPk hp) m) = some mHash)
    (hdig : st.c (qMsgDigest gCtr.toNat r mHash) = some dig)
    (hlog_of : ∀ sig, makeSigOpt hp hn r gCtr dig = some sig → log'.Contains m (encodeSig sig))
    (k1 : Option (Bytes Params.sizes.signature) → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ st', CoupleInv sk hp hn tape c1 st' log' →
      Pr[= true | k1 ((makeSigOpt hp hn r gCtr dig).map encodeSig)] ≤
        Pr[= true | runNodeEager hn (k2 ((makeSigOpt hp hn r gCtr dig).map encodeSig) st' >>= finalCheckWith sk)]) :
    Pr[= true | k1 ((makeSigOpt hp hn r gCtr dig).map encodeSig)] ≤
      Pr[= true | runNodeEager hn (makeSigOptBlind hp r gCtr dig st k2 >>= finalCheckWith sk)] := by
  unfold makeSigOptBlind
  dsimp only
  generalize hg0 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨0, by decide⟩) = g0
  generalize hg1 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨1, by decide⟩) = g1
  generalize hg2 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨2, by decide⟩) = g2
  generalize hg3 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨3, by decide⟩) = g3
  generalize hg4 : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) ⟨4, by decide⟩) = g4
  have hnone : ∀ (h : makeSigOpt hp hn r gCtr dig = none),
      Pr[= true | k1 ((makeSigOpt hp hn r gCtr dig).map encodeSig)] ≤
        Pr[= true | runNodeEager hn (k2 none st >>= finalCheckWith sk)] := fun h => by
    have hk0 := hk st hinv; rw [h] at hk0 ⊢; exact hk0
  cases g0 with
  | none => exact hnone (by unfold makeSigOpt; dsimp only; rw [hg0])
  | some p0 =>
    cases g1 with
    | none => exact hnone (by unfold makeSigOpt; dsimp only; rw [hg0, hg1])
    | some p1 =>
      cases g2 with
      | none => exact hnone (by unfold makeSigOpt; dsimp only; rw [hg0, hg1, hg2])
      | some p2 =>
        cases g3 with
        | none => exact hnone (by unfold makeSigOpt; dsimp only; rw [hg0, hg1, hg2, hg3])
        | some p3 =>
          cases g4 with
          | none => exact hnone (by unfold makeSigOpt; dsimp only; rw [hg0, hg1, hg2, hg3, hg4])
          | some p4 =>
            have hall : ∀ l : Fin HT_LAYERS, ∃ p,
                pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) = some p := by
              intro l; rcases l with ⟨lv, hlv⟩; dsimp [HT_LAYERS] at hlv
              interval_cases lv
              · exact ⟨p0, hg0⟩
              · exact ⟨p1, hg1⟩
              · exact ⟨p2, hg2⟩
              · exact ⟨p3, hg3⟩
              · exact ⟨p4, hg4⟩
            obtain ⟨sig, hms⟩ := makeSigOpt_isSome_of_all (hp := hp) (hn := hn) (r := r)
              (gCtr := gCtr) (dig := dig) hall
            have hspec_addrs : ∀ na ∈ sigRevealAddrs hp dig,
                (∃ fa, na = .forsSk fa ∧
                  layerTree (digestPos dig) 0 = fa.1.1.val ∧
                  layerLeaf (digestPos dig) 0 = fa.1.2.val ∧
                  digestForsIdx dig fa.2.1.val = fa.2.2.val) ∨
                (∃ ws, na = .wotsVal ws ∧
                  layerTree (digestPos dig) ws.1.1.1.val = ws.1.1.2.1.val ∧
                  layerLeaf (digestPos dig) ws.1.1.1.val = ws.1.1.2.2.val ∧
                  ∃ wctr d_l, pubGrindWots hp ws.1.1 = some (wctr, d_l) ∧
                    wotsDigit d_l ws.1.2.val ≤ ws.2.val) := by
              intro na hna
              unfold sigRevealAddrs at hna
              rcases List.mem_append.mp hna with hf | hw
              · rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
                exact Or.inl ⟨_, rfl, rfl, rfl, rfl⟩
              · rcases List.mem_flatMap.mp hw with ⟨l, _, hlmem⟩
                cases hgwl : pubGrindWots hp (htLeafOfPos (digestPos dig) (digestPos_lt dig) l) with
                | none => rw [hgwl] at hlmem; cases hlmem
                | some p =>
                  rw [hgwl] at hlmem
                  rcases List.mem_filterMap.mp hlmem with ⟨j, _, hjmem⟩
                  dsimp only at hjmem
                  split_ifs at hjmem with hlt
                  cases hjmem
                  exact Or.inr ⟨_, rfl, rfl, rfl, p.1, p.2, hgwl, le_refl _⟩
            refine couple_revealNodes sk hp hn tape c1 log' m r mHash gCtr dig sig
              (hlog_of sig hms) hms (sigRevealAddrs hp dig) hspec_addrs st hinv hrm hmH hdig
              (k1 ((makeSigOpt hp hn r gCtr dig).map encodeSig))
              (fun st' => k2 ((makeSigOptFromCache hp st'.nc r gCtr dig).map encodeSig) st')
              fun st' hinv' _ _ _ hrev => ?_
            rw [makeSigOptFromCache_eq_makeSigOpt hp hn st'.nc r gCtr dig hrev]
            exact hk st' hinv'

/-- Coupling `runGrindPowTapeAux` to `blindGrindPowAux` when all queries up to the stopping point
are ALREADY cached in `st.c` (repeat-message case). -/
private theorem couple_blindGrindPowAux_cached (hn : NodeTable) (sk : SecretKey)
    (row : TapeRow) (r : Node) (mHash : BitVec 256) (c1 : QueryCache HashSpec) (st : BlindState)
    (hcAgree : CacheExtends st.c c1) :
    ∀ (rem ctr B : Nat)
      (k1 : Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool)
      (k2 : Option (BitVec 32 × BitVec 256) → Nat → BlindState →
        OracleComp (unifSpec + NodeSpec) (Option BlindState)),
      ctr + rem = POW_MAX_CTR →
      ((∀ c, ctr ≤ c → c < POW_MAX_CTR → ∃ v, st.c (qMsgDigest c r mHash) = some v ∧ powOk v = false) ∧
        (∀ B', Pr[= true | k1 none B' c1] ≤ Pr[= true | runNodeEager hn (k2 none B' st >>= finalCheckWith sk)])) ∨
      (∃ gCtr : BitVec 32, ctr ≤ gCtr.toNat ∧ gCtr.toNat < POW_MAX_CTR ∧
        ∃ dig, st.c (qMsgDigest gCtr.toNat r mHash) = some dig ∧ powOk dig = true ∧
          (∀ c, ctr ≤ c → c < gCtr.toNat → ∃ v, st.c (qMsgDigest c r mHash) = some v ∧ powOk v = false) ∧
          (∀ B', Pr[= true | k1 (some (gCtr, dig)) B' c1] ≤
            Pr[= true | runNodeEager hn (k2 (some (gCtr, dig)) B' st >>= finalCheckWith sk)])) →
      Pr[= true | runGrindPowTapeAux row r mHash rem ctr B c1 k1] ≤
        Pr[= true | runNodeEager hn (blindGrindPowAux row r mHash rem ctr B st k2 >>= finalCheckWith sk)] := by
  intro rem
  induction rem with
  | zero =>
    intro ctr B k1 k2 hsum hcase
    rcases hcase with ⟨_, hk⟩ | ⟨gCtr, hle, hlt, _⟩
    · rw [runGrindPowTapeAux.eq_1, blindGrindPowAux.eq_1]; exact hk B
    · omega
  | succ rem ih =>
    intro ctr B k1 k2 hsum hcase
    cases B with
    | zero =>
      rw [runGrindPowTapeAux.eq_2, probOutput_pure]; simp
    | succ B' =>
      rw [runGrindPowTapeAux.eq_3, blindGrindPowAux.eq_3]; dsimp only
      rcases hcase with ⟨hall, hk⟩ | ⟨gCtr, hle, hlt, dig, hdig, hpow, hprev, hk⟩
      · obtain ⟨v, hv, hpf⟩ := hall ctr le_rfl (by omega)
        rw [hv, hcAgree _ _ hv]; dsimp only; rw [hpf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (ctr + 1) B' k1 k2 (by omega)
          (Or.inl ⟨fun c hc1 hc2 => hall c (by omega) hc2, hk⟩)
      · by_cases he : ctr = gCtr.toNat
        · subst he
          rw [hdig, hcAgree _ _ hdig]; dsimp only; rw [hpow]
          simp only [↓reduceIte, BitVec.ofNat_toNat]
          exact hk B'
        · obtain ⟨v, hv, hpf⟩ := hprev ctr le_rfl (by omega)
          rw [hv, hcAgree _ _ hv]; dsimp only; rw [hpf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (ctr + 1) B' k1 k2 (by omega)
            (Or.inr ⟨gCtr, by omega, hlt, dig, hdig, hpow, fun c hc1 hc2 => hprev c (by omega) hc2, hk⟩)

/-- Coupling `runGrindPowTapeAux` to `blindGrindPowAux` when all remaining counters `ctr..POW_MAX_CTR-1`
are uncached in BOTH `c1` and `st.c` (fresh-message case). Tracks exact cache delta! -/
private theorem couple_blindGrindPowAux_fresh (hn : NodeTable) (sk : SecretKey)
    (row : TapeRow) (r : Node) (mHash : BitVec 256) :
    ∀ (rem ctr B : Nat) (c1 : QueryCache HashSpec) (st : BlindState),
      ctr + rem = POW_MAX_CTR →
      (∀ c, ctr ≤ c → c < POW_MAX_CTR → c1 (qMsgDigest c r mHash) = none ∧ st.c (qMsgDigest c r mHash) = none) →
      ∀ (k1 : Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool)
        (k2 : Option (BitVec 32 × BitVec 256) → Nat → BlindState →
          OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ B' c1' st',
          st' = { st with c := st'.c } →
          CacheExtends c1 c1' → CacheExtends st.c st'.c →
          (∀ c, ctr ≤ c → c < POW_MAX_CTR → ∃ v, st'.c (qMsgDigest c r mHash) = some v ∧
            c1' (qMsgDigest c r mHash) = some v ∧ powOk v = false) →
          (∀ q, (∀ c, ctr ≤ c → c < POW_MAX_CTR → q ≠ qMsgDigest c r mHash) →
            c1' q = c1 q ∧ st'.c q = st.c q) →
          Pr[= true | k1 none B' c1'] ≤
            Pr[= true | runNodeEager hn (k2 none B' st' >>= finalCheckWith sk)]) →
        (∀ (gCtr : BitVec 32) (dig : BitVec 256) B' c1' st',
          st' = { st with c := st'.c } →
          CacheExtends c1 c1' → CacheExtends st.c st'.c →
          ctr ≤ gCtr.toNat → gCtr.toNat < POW_MAX_CTR →
          st'.c (qMsgDigest gCtr.toNat r mHash) = some dig →
          c1' (qMsgDigest gCtr.toNat r mHash) = some dig →
          powOk dig = true →
          digestPos dig = row.1.val →
          (∀ k : Fin FORS_TREES, digestForsIdx dig k.val = (row.2 k).val) →
          (∀ c, ctr ≤ c → c < gCtr.toNat → ∃ v, st'.c (qMsgDigest c r mHash) = some v ∧
            c1' (qMsgDigest c r mHash) = some v ∧ powOk v = false) →
          (∀ q, (∀ c, ctr ≤ c → c ≤ gCtr.toNat → q ≠ qMsgDigest c r mHash) →
            c1' q = c1 q ∧ st'.c q = st.c q) →
          Pr[= true | k1 (some (gCtr, dig)) B' c1'] ≤
            Pr[= true | runNodeEager hn (k2 (some (gCtr, dig)) B' st' >>= finalCheckWith sk)]) →
        Pr[= true | runGrindPowTapeAux row r mHash rem ctr B c1 k1] ≤
          Pr[= true | runNodeEager hn (blindGrindPowAux row r mHash rem ctr B st k2 >>= finalCheckWith sk)] := by
  intro rem
  induction rem with
  | zero =>
    intro ctr B c1 st hsum _ k1 k2 hk_none _
    rw [runGrindPowTapeAux.eq_1, blindGrindPowAux.eq_1]
    exact hk_none B c1 st (by cases st; rfl) (CacheExtends.refl _) (CacheExtends.refl _)
      (fun c hc1 hc2 => by omega) (fun _ _ => ⟨rfl, rfl⟩)
  | succ rem ih =>
    intro ctr B c1 st hsum hfresh k1 k2 hk_none hk_some
    cases B with
    | zero =>
      rw [runGrindPowTapeAux.eq_2, probOutput_pure]; simp
    | succ B' =>
      rw [runGrindPowTapeAux.eq_3, blindGrindPowAux.eq_3]; dsimp only
      obtain ⟨hc1_n, hst_n⟩ := hfresh ctr le_rfl (by omega)
      rw [hc1_n, hst_n, bind_assoc, prob_runNodeEager_sampleBV256,
        probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      set v' := if powOk v then patchRow v row else v
      set c1_1 := c1.cacheQuery (qMsgDigest ctr r mHash) v'
      set st_1 : BlindState := { st with c := st.c.cacheQuery (qMsgDigest ctr r mHash) v' }
      have hc1_ext1 : CacheExtends c1 c1_1 := (CacheExtends.refl _).cacheQuery_of_none hc1_n v'
      have hst_ext1 : CacheExtends st.c st_1.c := (CacheExtends.refl _).cacheQuery_of_none hst_n v'
      have hctr32 : ctr < 2 ^ 32 := by dsimp [POW_MAX_CTR] at hsum; omega
      have htoNat : (BitVec.ofNat 32 ctr).toNat = ctr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr32]
      by_cases hp : powOk v = true
      · have hv'_eq : v' = patchRow v row := by simp [v', hp]
        have hp' : powOk v' = true := by rw [hv'_eq, patchRow_powOk, hp]
        simp only [hp', ↓reduceIte]
        exact hk_some (BitVec.ofNat 32 ctr) v' B' c1_1 st_1 (by cases st; rfl) hc1_ext1 hst_ext1
          (by rw [htoNat]) (by rw [htoNat]; omega)
          (by rw [htoNat]; simp [st_1, QueryCache.cacheQuery])
          (by rw [htoNat]; simp [c1_1, QueryCache.cacheQuery])
          hp'
          (by rw [hv'_eq, patchRow_digestPos])
          (fun k => by rw [hv'_eq, patchRow_digestForsIdx])
          (fun c hc1 hc2 => by rw [htoNat] at hc2; omega)
          (fun q hq => by
            have hne : q ≠ qMsgDigest ctr r mHash := hq ctr le_rfl (by rw [htoNat])
            simp [c1_1, st_1, QueryCache.cacheQuery, hne])
      · have hpf : powOk v = false := Bool.eq_false_iff.mpr hp
        have hv'_eq : v' = v := by simp [v', hpf]
        have hpf' : powOk v' = false := by rw [hv'_eq]; exact hpf
        simp only [hpf', Bool.false_eq_true, ↓reduceIte]
        have hfresh1 : ∀ c, ctr + 1 ≤ c → c < POW_MAX_CTR →
            c1_1 (qMsgDigest c r mHash) = none ∧ st_1.c (qMsgDigest c r mHash) = none := by
          intro c hc1 hc2
          have hne : qMsgDigest c r mHash ≠ qMsgDigest ctr r mHash := fun he => by
            have hc32 : c < 2 ^ 32 := by dsimp [POW_MAX_CTR] at hc2; omega
            have := (qMsgDigest_inj hc32 hctr32 he).1
            omega
          obtain ⟨h1, h2⟩ := hfresh c (by omega) hc2
          exact ⟨by simp [c1_1, QueryCache.cacheQuery, hne, h1], by simp [st_1, QueryCache.cacheQuery, hne, h2]⟩
        refine ih (ctr + 1) B' c1_1 st_1 (by omega) hfresh1 k1 k2 ?_ ?_
        · intro B'' c1' st' hst'_eq hc1_ext2 hst_ext2 hall hdiff
          refine hk_none B'' c1' st' (by rw [hst'_eq])
            (fun q' u h => hc1_ext2 q' u (hc1_ext1 q' u h))
            (fun q' u h => hst_ext2 q' u (hst_ext1 q' u h))
            (fun c hc1 hc2 => by
              by_cases he : c = ctr
              · subst he
                exact ⟨v', hst_ext2 _ _ (by simp [st_1, QueryCache.cacheQuery]),
                  hc1_ext2 _ _ (by simp [c1_1, QueryCache.cacheQuery]), hpf'⟩
              · exact hall c (by omega) hc2)
            (fun q hq => by
              have hd := hdiff q (fun c hc1 hc2 => hq c (by omega) hc2)
              have hne : q ≠ qMsgDigest ctr r mHash := hq ctr le_rfl (by omega)
              rw [hd.1, hd.2]
              simp [c1_1, st_1, QueryCache.cacheQuery, hne])
        · intro gCtr dig B'' c1' st' hst'_eq hc1_ext2 hst_ext2 hle hlt hdig_s hdig_c hpow hpos hfi hprev hdiff
          refine hk_some gCtr dig B'' c1' st' (by rw [hst'_eq])
            (fun q' u h => hc1_ext2 q' u (hc1_ext1 q' u h))
            (fun q' u h => hst_ext2 q' u (hst_ext1 q' u h))
            (by omega) hlt hdig_s hdig_c hpow hpos hfi
            (fun c hc1 hc2 => by
              by_cases he : c = ctr
              · subst he
                exact ⟨v', hst_ext2 _ _ (by simp [st_1, QueryCache.cacheQuery]),
                  hc1_ext2 _ _ (by simp [c1_1, QueryCache.cacheQuery]), hpf'⟩
              · exact hprev c (by omega) hc2)
            (fun q hq => by
              have hd := hdiff q (fun c hc1 hc2 => hq c (by omega) hc2)
              have hne : q ≠ qMsgDigest ctr r mHash := hq ctr le_rfl (by omega)
              rw [hd.1, hd.2]
              simp [c1_1, st_1, QueryCache.cacheQuery, hne])

/-- Helper: building `CoupleInv` after `blindGrindPowAux` finishes for a fresh message `msg`
(handles both `mHash` already in `st.c` and newly sampled `mHash`). -/
private theorem coupleInv_after_fresh_sign {sk : SecretKey} {hp : PubTable} {hn : NodeTable}
    {tape : Tape} {c1 : QueryCache HashSpec} {st : BlindState} {log : SigningLog Params.sizes}
    (hinv : CoupleInv sk hp hn tape c1 st log)
    (slot : Fin LIFETIME) (msg : Message) (hrm_none : st.rMap msg = none)
    (v0 : BitVec 256) (mHash : BitVec 256)
    (c1_pre : QueryCache HashSpec) (st_pre : BlindState)
    (hc1_pre_def :
      (st.c (qPrehash (pubPk hp) msg) = some mHash ∧
        c1_pre = c1.cacheQuery (qPrfMsg sk msg) v0 ∧
        st_pre = { st with
          rMap := Function.update st.rMap msg (some (hashLoNode v0))
          d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
          usedMHashes := insert mHash st.usedMHashes }) ∨
      (st.c (qPrehash (pubPk hp) msg) = none ∧ mHash ∉ st.dom3Vals ∧
        c1_pre = (c1.cacheQuery (qPrfMsg sk msg) v0).cacheQuery (qPrehash (pubPk hp) msg) mHash ∧
        st_pre = { st with
          c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
          rMap := Function.update st.rMap msg (some (hashLoNode v0))
          dom3Vals := insert mHash st.dom3Vals
          d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
          usedMHashes := insert mHash st.usedMHashes }))
    (c1' : QueryCache HashSpec) (st' : BlindState)
    (hst'_eq : st' = { st_pre with c := st'.c })
    (hc1'_ext : CacheExtends c1_pre c1') (hst'_ext : CacheExtends st_pre.c st'.c)
    (res : Option (Bytes Params.sizes.signature))
    (hdelta :
      (res = none ∧
        (∀ c < POW_MAX_CTR, ∃ v, st'.c (qMsgDigest c (hashLoNode v0) mHash) = some v ∧
          c1' (qMsgDigest c (hashLoNode v0) mHash) = some v ∧ powOk v = false) ∧
        (∀ q, (∀ c < POW_MAX_CTR, q ≠ qMsgDigest c (hashLoNode v0) mHash) →
          c1' q = c1_pre q ∧ st'.c q = st_pre.c q)) ∨
      (∃ (gCtr : BitVec 32) (dig : BitVec 256),
        gCtr.toNat < POW_MAX_CTR ∧
        res = (makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig ∧
        st'.c (qMsgDigest gCtr.toNat (hashLoNode v0) mHash) = some dig ∧
        c1' (qMsgDigest gCtr.toNat (hashLoNode v0) mHash) = some dig ∧
        powOk dig = true ∧
        digestPos dig = (tape slot).1.val ∧
        (∀ k : Fin FORS_TREES, digestForsIdx dig k.val = ((tape slot).2 k).val) ∧
        (∀ c < gCtr.toNat, ∃ v, st'.c (qMsgDigest c (hashLoNode v0) mHash) = some v ∧
          c1' (qMsgDigest c (hashLoNode v0) mHash) = some v ∧ powOk v = false) ∧
        (∀ q, (∀ c ≤ gCtr.toNat, q ≠ qMsgDigest c (hashLoNode v0) mHash) →
          c1' q = c1_pre q ∧ st'.c q = st_pre.c q))) :
    CoupleInv sk hp hn tape c1' st' (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) := by
  set r := hashLoNode v0
  set log' := log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]
  have hc1_prf_none : c1 (qPrfMsg sk msg) = none := by
    have h := hinv.rMapSync msg; rwa [hrm_none] at h
  have hpre_ne_prf : ∀ m', qPrehash (pubPk hp) msg ≠ qPrfMsg sk m' := fun m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qPrehash, queryDomain_qPrfMsg] at this; cases this
  have hdig_ne_prf : ∀ c m', qMsgDigest c r mHash ≠ qPrfMsg sk m' := fun c m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrfMsg] at this; cases this
  have hdig_ne_pre : ∀ c m', qMsgDigest c r mHash ≠ qPrehash (pubPk hp) m' := fun c m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrehash] at this; cases this
  have hqa_none_of_dom : ∀ q', queryDomain q' = 3 ∨ queryDomain q' = 4 → queryAddr q' = none := by
    intro q' hd; unfold queryAddr; unfold queryDomain at hd; dsimp only
    rcases hd with h3 | h4 <;> (split_ifs <;> first | rfl | omega)
  have hpre_ext_c1 : CacheExtends c1 c1_pre := by
    rcases hc1_pre_def with ⟨_, hc1p, _⟩ | ⟨hnone3, _, hc1p, _⟩
    · rw [hc1p]; exact (CacheExtends.refl _).cacheQuery_of_none hc1_prf_none v0
    · rw [hc1p]
      have hc1_3_none : c1 (qPrehash (pubPk hp) msg) = none :=
        c1_none_of_inv hinv hnone3 (honCacheCore_none_of_dom34 hp hn sk _ (Or.inl (queryDomain_qPrehash _ _))) hpre_ne_prf
      have h1 : CacheExtends c1 (c1.cacheQuery (qPrfMsg sk msg) v0) :=
        (CacheExtends.refl _).cacheQuery_of_none hc1_prf_none v0
      have h2 : (c1.cacheQuery (qPrfMsg sk msg) v0) (qPrehash (pubPk hp) msg) = none := by
        simp [QueryCache.cacheQuery, hpre_ne_prf msg, hc1_3_none]
      exact h1.cacheQuery_of_none h2 mHash
  have hpre_ext_st : CacheExtends st.c st_pre.c := by
    rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨hnone3, _, _, hstp⟩
    · rw [hstp]; exact CacheExtends.refl _
    · rw [hstp]; exact (CacheExtends.refl _).cacheQuery_of_none hnone3 mHash
  have hc1_total_ext : CacheExtends c1 c1' := fun q v h => hc1'_ext q v (hpre_ext_c1 q v h)
  have hst_total_ext : CacheExtends st.c st'.c := fun q v h => hst'_ext q v (hpre_ext_st q v h)
  have hst_pre_mH : st_pre.c (qPrehash (pubPk hp) msg) = some mHash := by
    rcases hc1_pre_def with ⟨hmH, _, hstp⟩ | ⟨_, _, _, hstp⟩
    · rw [hstp]; exact hmH
    · rw [hstp]; simp [QueryCache.cacheQuery]
  have hst'_mH : st'.c (qPrehash (pubPk hp) msg) = some mHash := hst'_ext _ _ hst_pre_mH
  have hst'_rMap : st'.rMap = Function.update st.rMap msg (some r) := by
    rw [hst'_eq]; rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩ <;> rw [hstp]
  have hst'_nc : st'.nc = st.nc := by
    rw [hst'_eq]; rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩ <;> rw [hstp]
  have hst'_ng : st'.nodeGuesses = st.nodeGuesses := by
    rw [hst'_eq]; rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩ <;> rw [hstp]
  have hst'_used : st'.usedMHashes = insert mHash st.usedMHashes := by
    rw [hst'_eq]; rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩ <;> rw [hstp]
  have hst'_d4p : st'.d4Pending = st.d4Pending.filter (fun p => p.1 ≠ mHash) := by
    rw [hst'_eq]; rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩ <;> rw [hstp]
  have hst_pre_agree : CacheExtends st_pre.c c1_pre := by
    intro q v hq
    rcases hc1_pre_def with ⟨_, hc1p, hstp⟩ | ⟨_, _, hc1p, hstp⟩
    · rw [hstp] at hq; rw [hc1p]
      exact ((CacheExtends.refl _).cacheQuery_of_none hc1_prf_none v0) q v (hinv.cAgree q v hq)
    · rw [hstp] at hq; rw [hc1p]
      by_cases he : q = qPrehash (pubPk hp) msg
      · subst he; simp [QueryCache.cacheQuery] at hq ⊢; exact hq
      · simp [QueryCache.cacheQuery, he] at hq ⊢
        have h1 := hinv.cAgree q v hq
        have hne : q ≠ qPrfMsg sk msg := fun e => by rw [e] at h1; rw [hc1_prf_none] at h1; cases h1
        simp [hne, h1]
  have hst'_agree : CacheExtends st'.c c1' := by
    intro q v hq
    rcases hdelta with ⟨_, hall, hdiff⟩ | ⟨gCtr, dig, hlt, _, hdig_s, hdig_c, _, _, _, hprev, hdiff⟩
    · by_cases hex : ∃ c < POW_MAX_CTR, q = qMsgDigest c r mHash
      · obtain ⟨c, hc, rfl⟩ := hex
        obtain ⟨v1, hv1_s, hv1_c, _⟩ := hall c hc
        rw [hv1_s] at hq; cases hq; exact hv1_c
      · push Not at hex
        obtain ⟨hc1e, hste⟩ := hdiff q hex
        rw [hste] at hq; rw [hc1e]; exact hst_pre_agree q v hq
    · by_cases hex : ∃ c ≤ gCtr.toNat, q = qMsgDigest c r mHash
      · obtain ⟨c, hc, rfl⟩ := hex
        rcases Nat.lt_or_eq_of_le hc with hltc | heq
        · obtain ⟨v1, hv1_s, hv1_c, _⟩ := hprev c hltc
          rw [hv1_s] at hq; cases hq; exact hv1_c
        · subst heq; rw [hdig_s] at hq; cases hq; exact hdig_c
      · push Not at hex
        obtain ⟨hc1e, hste⟩ := hdiff q hex
        rw [hste] at hq; rw [hc1e]; exact hst_pre_agree q v hq
  -- Helper: any entry in `st'.c` is either in `st_pre.c` or one of the fresh `dom4` entries!
  have hst'_cases : ∀ q v, st'.c q = some v →
      st_pre.c q = some v ∨
      (∃ c < POW_MAX_CTR, q = qMsgDigest c r mHash ∧
        (∀ c' < c, ∃ v', st'.c (qMsgDigest c' r mHash) = some v' ∧ powOk v' = false) ∧
        (powOk v = true →
          (∃ slot' : Fin LIFETIME, (tape slot').1.val = digestPos v ∧
            ∀ k : Fin FORS_TREES, ((tape slot').2 k).val = digestForsIdx v k.val) ∧
          (∀ sig, makeSigOpt hp hn r (BitVec.ofNat 32 c) v = some sig → log'.Contains msg (encodeSig sig)))) := by
    intro q v hq
    rcases hdelta with ⟨_, hall, hdiff⟩ | ⟨gCtr, dig, hlt, hres, hdig_s, _, hpow, hpos, hfi, hprev, hdiff⟩
    · by_cases hex : ∃ c < POW_MAX_CTR, q = qMsgDigest c r mHash
      · obtain ⟨c, hc, rfl⟩ := hex
        obtain ⟨v1, hv1_s, _, hpf1⟩ := hall c hc
        rw [hv1_s] at hq; cases hq
        refine Or.inr ⟨c, hc, rfl, fun c' hc' => let ⟨v', hv', _, hp'⟩ := hall c' (by omega); ⟨v', hv', hp'⟩,
          fun hpt => by rw [hpf1] at hpt; cases hpt⟩
      · push Not at hex; rw [(hdiff q hex).2] at hq; exact Or.inl hq
    · by_cases hex : ∃ c ≤ gCtr.toNat, q = qMsgDigest c r mHash
      · obtain ⟨c, hc, rfl⟩ := hex
        rcases Nat.lt_or_eq_of_le hc with hltc | heq
        · obtain ⟨v1, hv1_s, _, hpf1⟩ := hprev c hltc
          rw [hv1_s] at hq; cases hq
          refine Or.inr ⟨c, by omega, rfl, fun c' hc' => let ⟨v', hv', _, hp'⟩ := hprev c' (by omega); ⟨v', hv', hp'⟩,
            fun hpt => by rw [hpf1] at hpt; cases hpt⟩
        · subst heq; rw [hdig_s] at hq; cases hq
          refine Or.inr ⟨gCtr.toNat, hlt, rfl,
            fun c' hc' => let ⟨v', hv', _, hp'⟩ := hprev c' hc'; ⟨v', hv', hp'⟩,
            fun _ => ⟨⟨slot, hpos.symm, fun k => (hfi k).symm⟩, fun sig hms => by
              have hgc : BitVec.ofNat 32 gCtr.toNat = gCtr := BitVec.eq_of_toNat_eq (by simp)
              rw [hgc] at hms
              have hres_eq : res = some (encodeSig sig) := by rw [hres, hms]; rfl
              dsimp only [log']; rw [hres_eq]; exact signingLog_contains_append_self⟩⟩
      · push Not at hex; rw [(hdiff q hex).2] at hq; exact Or.inl hq
  -- Helper: any entry in `st'.c` with `queryDomain q ≠ 4` is ALREADY in `st_pre.c`!
  have hst'_ne4 : ∀ q v, st'.c q = some v → queryDomain q ≠ 4 → st_pre.c q = some v := by
    intro q v hq hne4
    rcases hst'_cases q v hq with h | ⟨c, _, rfl, _⟩
    · exact h
    · exact absurd (queryDomain_qMsgDigest _ _ _) hne4
  -- Helper: any entry in `st'.c` with `queryDomain q ≠ 3 ∧ queryDomain q ≠ 4` is ALREADY in `st.c`!
  have hst'_ne34 : ∀ q v, st'.c q = some v → queryDomain q ≠ 3 → queryDomain q ≠ 4 → st.c q = some v := by
    intro q v hq hne3 hne4
    have hpre := hst'_ne4 q v hq hne4
    rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩
    · rwa [hstp] at hpre
    · rw [hstp] at hpre
      have hne : q ≠ qPrehash (pubPk hp) msg := fun e => hne3 (e ▸ queryDomain_qPrehash _ _)
      simpa [QueryCache.cacheQuery, hne] using hpre
  -- Helper: `rMap` preservation
  have hrMap_pres : ∀ m' r', st.rMap m' = some r' → st'.rMap m' = some r' := fun m' r' hm' => by
    have hne : m' ≠ msg := fun e => by rw [e, hrm_none] at hm'; cases hm'
    rw [hst'_rMap, Function.update_of_ne hne]; exact hm'
  refine
    { extCore := fun q v h => hc1_total_ext q v (hinv.extCore q v h)
      cAgree := hst'_agree
      cCover := fun q v hq => by
        by_cases hdig_q : (∃ c < POW_MAX_CTR, q = qMsgDigest c r mHash) ∧ st'.c q = some v
        · exact Or.inr (Or.inl hdig_q.2)
        · have hpre_q : c1_pre q = some v ∨ st'.c q = some v := by
            rcases hdelta with ⟨_, hall, hdiff⟩ | ⟨gCtr, dig, hlt, _, hdig_s, hdig_c, _, _, _, hprev, hdiff⟩
            · by_cases hex : ∃ c < POW_MAX_CTR, q = qMsgDigest c r mHash
              · obtain ⟨c, hc, rfl⟩ := hex
                obtain ⟨v1, hv1_s, hv1_c, _⟩ := hall c hc
                rw [hv1_c] at hq; cases hq; exact Or.inr hv1_s
              · push Not at hex; rw [(hdiff q hex).1] at hq; exact Or.inl hq
            · by_cases hex : ∃ c ≤ gCtr.toNat, q = qMsgDigest c r mHash
              · obtain ⟨c, hc, rfl⟩ := hex
                rcases Nat.lt_or_eq_of_le hc with hltc | heq
                · obtain ⟨v1, hv1_s, hv1_c, _⟩ := hprev c hltc
                  rw [hv1_c] at hq; cases hq; exact Or.inr hv1_s
                · subst heq; rw [hdig_c] at hq; cases hq; exact Or.inr hdig_s
              · push Not at hex; rw [(hdiff q hex).1] at hq; exact Or.inl hq
          rcases hpre_q with hcp | hst_v
          · by_cases hq_prf : q = qPrfMsg sk msg
            · subst hq_prf
              have hv_eq : v = v0 := by
                rcases hc1_pre_def with ⟨_, hc1p, _⟩ | ⟨_, _, hc1p, _⟩
                · rw [hc1p] at hcp; simp [QueryCache.cacheQuery] at hcp; exact hcp.symm
                · rw [hc1p] at hcp
                  simp [QueryCache.cacheQuery, (hpre_ne_prf msg).symm] at hcp; exact hcp.symm
              subst hv_eq
              exact Or.inr (Or.inr ⟨msg, r, rfl, by rw [hst'_rMap, Function.update_self], rfl⟩)
            · by_cases hq_pre : q = qPrehash (pubPk hp) msg
              · subst hq_pre
                have hv_eq : v = mHash := by
                  have h1 := hst'_agree _ _ hst'_mH
                  have h2 := hc1'_ext _ _ hcp
                  exact Option.some.inj (h2.symm.trans h1)
                subst hv_eq; exact Or.inr (Or.inl hst'_mH)
              · have hc1_q : c1 q = some v := by
                  rcases hc1_pre_def with ⟨_, hc1p, _⟩ | ⟨_, _, hc1p, _⟩
                  · rw [hc1p] at hcp; simpa [QueryCache.cacheQuery, hq_prf] using hcp
                  · rw [hc1p] at hcp; simpa [QueryCache.cacheQuery, hq_pre, hq_prf] using hcp
                rcases hinv.cCover q v hc1_q with hc | hs | ⟨m', r', hqe, hrm', hlo'⟩
                · exact Or.inl hc
                · exact Or.inr (Or.inl (hst_total_ext q v hs))
                · exact Or.inr (Or.inr ⟨m', r', hqe, hrMap_pres m' r' hrm', hlo'⟩)
          · exact Or.inr (Or.inl hst_v)
      ncAgree := fun na u h => by rw [hst'_nc] at h; exact hinv.ncAgree na u h
      rMapSync := fun m' => by
        rw [hst'_rMap]
        by_cases he : m' = msg
        · subst he; rw [Function.update_self]
          have hc1_p : c1_pre (qPrfMsg sk m') = some v0 := by
            rcases hc1_pre_def with ⟨_, hc1p, _⟩ | ⟨_, _, hc1p, _⟩
            · rw [hc1p]; simp [QueryCache.cacheQuery]
            · rw [hc1p]; simp [QueryCache.cacheQuery, (hpre_ne_prf m').symm]
          exact ⟨v0, hc1'_ext _ _ hc1_p, rfl⟩
        · rw [Function.update_of_ne he]
          have hrm := hinv.rMapSync m'
          cases hm' : st.rMap m' with
          | none =>
            rw [hm'] at hrm
            have hne_prf : qPrfMsg sk m' ≠ qPrfMsg sk msg := fun e => he (qPrfMsg_inj e)
            have hc1_pre_n : c1_pre (qPrfMsg sk m') = none := by
              rcases hc1_pre_def with ⟨_, hc1p, _⟩ | ⟨_, _, hc1p, _⟩
              · rw [hc1p]; simp [QueryCache.cacheQuery, hne_prf, hrm]
              · rw [hc1p]; simp [QueryCache.cacheQuery, (hpre_ne_prf m').symm, hne_prf, hrm]
            rcases hdelta with ⟨_, _, hdiff⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hdiff⟩
            · rw [(hdiff _ (fun c _ => (hdig_ne_prf c m').symm)).1]; exact hc1_pre_n
            · rw [(hdiff _ (fun c _ => (hdig_ne_prf c m').symm)).1]; exact hc1_pre_n
          | some r' =>
            rw [hm'] at hrm; rcases hrm with ⟨v1, hv1, hlo1⟩
            exact ⟨v1, hc1_total_ext _ _ hv1, hlo1⟩
      rMapDone := fun m' r' hrm' => by
        rw [hst'_rMap] at hrm'
        by_cases he : m' = msg
        · subst he; rw [Function.update_self] at hrm'; cases hrm'
          rcases hdelta with ⟨_, hall, _⟩ | ⟨gCtr, dig, hlt, hres, hdig_s, _, hpow, hpos, hfi, hprev, _⟩
          · exact ⟨mHash, hst'_mH, Or.inl fun c hc => let ⟨v, hv, _, hp⟩ := hall c hc; ⟨v, hv, hp⟩⟩
          · refine ⟨mHash, hst'_mH, Or.inr ⟨gCtr, hlt, dig, hdig_s, hpow,
              fun c' hc' => let ⟨v', hv', _, hp'⟩ := hprev c' hc'; ⟨v', hv', hp'⟩,
              ⟨slot, hpos.symm, fun k => (hfi k).symm⟩, fun sig hms => ?_⟩⟩
            have hres_eq : res = some (encodeSig sig) := by rw [hres, hms]; rfl
            dsimp only [log']; rw [hres_eq]; exact signingLog_contains_append_self
        · rw [Function.update_of_ne he] at hrm'
          rcases hinv.rMapDone m' r' hrm' with ⟨mH', hmH', hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog⟩⟩
          · exact ⟨mH', hst_total_ext _ _ hmH', Or.inl fun c hc =>
              let ⟨v', hv', hp'⟩ := hall c hc; ⟨v', hst_total_ext _ _ hv', hp'⟩⟩
          · exact ⟨mH', hst_total_ext _ _ hmH', Or.inr ⟨gCtr, hlt, dig, hst_total_ext _ _ hdig, hpow,
              fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst_total_ext _ _ hv', hp'⟩,
              hslot, fun sig hms => signingLog_contains_append (hlog sig hms)⟩⟩
      dom3Inj := fun q' v' hq' h3 => by
        have hpre := hst'_ne4 q' v' hq' (by omega)
        rw [hst'_eq]
        rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩
        · rw [hstp] at hpre ⊢; exact hinv.dom3Inj q' v' hpre h3
        · rw [hstp] at hpre ⊢
          by_cases he : q' = qPrehash (pubPk hp) msg
          · subst he; simp [QueryCache.cacheQuery] at hpre; subst hpre; exact Finset.mem_insert_self _ _
          · simp [QueryCache.cacheQuery, he] at hpre; exact Finset.mem_insert_of_mem (hinv.dom3Inj q' v' hpre h3)
      dom3Unique := fun q1 q2 v' h1 h2 h31 h32 => by
        have hp1 := hst'_ne4 q1 v' h1 (by omega)
        have hp2 := hst'_ne4 q2 v' h2 (by omega)
        rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, hnm, _, hstp⟩
        · rw [hstp] at hp1 hp2; exact hinv.dom3Unique q1 q2 v' hp1 hp2 h31 h32
        · rw [hstp] at hp1 hp2
          by_cases he1 : q1 = qPrehash (pubPk hp) msg <;> by_cases he2 : q2 = qPrehash (pubPk hp) msg
          · exact he1.trans he2.symm
          · subst he1; simp [QueryCache.cacheQuery] at hp1; subst hp1
            simp [QueryCache.cacheQuery, he2] at hp2
            exact absurd (hinv.dom3Inj q2 mHash hp2 h32) hnm
          · subst he2; simp [QueryCache.cacheQuery] at hp2; subst hp2
            simp [QueryCache.cacheQuery, he1] at hp1
            exact absurd (hinv.dom3Inj q1 mHash hp1 h31) hnm
          · simp [QueryCache.cacheQuery, he1] at hp1; simp [QueryCache.cacheQuery, he2] at hp2
            exact hinv.dom3Unique q1 q2 v' hp1 hp2 h31 h32
      dom4Sync := fun q' v' hq' h4 => by
        rcases hst'_cases q' v' hq' with hpre | ⟨c, hc, hqe, hprev, hpow_imp⟩
        · have hst_q : st.c q' = some v' := by
            rcases hc1_pre_def with ⟨_, _, hstp⟩ | ⟨_, _, _, hstp⟩
            · rwa [hstp] at hpre
            · rw [hstp] at hpre
              have hne : q' ≠ qPrehash (pubPk hp) msg := fun e => by rw [e, queryDomain_qPrehash] at h4; cases h4
              simpa [QueryCache.cacheQuery, hne] using hpre
          rcases hinv.dom4Sync q' v' hst_q h4 with ⟨m', r', hrm', mH', hmH', ctr, hctr, hqe, hprev, hslot, hlog⟩ | ⟨hncov, hpend⟩
          · exact Or.inl ⟨m', r', hrMap_pres m' r' hrm', mH', hst_total_ext _ _ hmH', ctr, hctr, hqe,
              fun c' hc' => let ⟨v0', hv0', hp0'⟩ := hprev c' hc'; ⟨v0', hst_total_ext _ _ hv0', hp0'⟩,
              hslot, fun hp' sig hms => signingLog_contains_append (hlog hp' sig hms)⟩
          · refine Or.inr ⟨hncov, ?_⟩
            rw [hst'_used, hst'_d4p]
            rcases hpend with hu | hdp
            · exact Or.inl (Finset.mem_insert_of_mem hu)
            · by_cases he : (extractDom4 q').1 = mHash
              · exact Or.inl (he ▸ Finset.mem_insert_self _ _)
              · exact Or.inr (Finset.mem_filter.mpr ⟨hdp, he⟩)
        · exact Or.inl ⟨msg, r, by rw [hst'_rMap, Function.update_self], mHash, hst'_mH, c, hc, hqe, hprev,
            fun hp' => (hpow_imp hp').1, fun hp' => (hpow_imp hp').2⟩
      usedMHash_spec := fun mH' hmH' => by
        rw [hst'_used] at hmH'
        rcases Finset.mem_insert.mp hmH' with heq | hrest
        · rw [heq]; exact ⟨msg, r, by rw [hst'_rMap, Function.update_self], hst'_mH⟩
        · rcases hinv.usedMHash_spec mH' hrest with ⟨m', r', hrm', hc⟩
          exact ⟨m', r', hrMap_pres m' r' hrm', hst_total_ext _ _ hc⟩
      logCons := fun m' sb' hlog' => by
        rcases hlog' with ⟨e, he, hm_e, hsb_e⟩
        rcases List.mem_append.mp he with hold | hnew
        · rcases hinv.logCons m' sb' ⟨e, hold, hm_e, hsb_e⟩ with ⟨r', mH', gCtr, dig, sig, hrm', hmH', hdig, hlt, hpow, hprev, hms, hsb, hslot⟩
          exact ⟨r', mH', gCtr, dig, sig, hrMap_pres m' r' hrm', hst_total_ext _ _ hmH', hst_total_ext _ _ hdig,
            hlt, hpow, fun c' hc' => let ⟨v', hv', hp'⟩ := hprev c' hc'; ⟨v', hst_total_ext _ _ hv', hp'⟩,
            hms, hsb, hslot⟩
        · have he_eq := List.mem_singleton.mp hnew
          subst he_eq; dsimp only at hm_e hsb_e; subst hm_e
          rcases hdelta with ⟨rfl, _⟩ | ⟨gCtr, dig, hlt, hres, hdig_s, _, hpow, hpos, hfi, hprev, _⟩
          · cases hsb_e
          · rw [hres] at hsb_e
            cases hms : makeSigOpt hp hn r gCtr dig with
            | none => rw [hms] at hsb_e; cases hsb_e
            | some sig =>
              rw [hms] at hsb_e; cases hsb_e
              exact ⟨r, mHash, gCtr, dig, sig, by rw [hst'_rMap, Function.update_self], hst'_mH, hdig_s,
                hlt, hpow, fun c' hc' => let ⟨v', hv', _, hp'⟩ := hprev c' hc'; ⟨v', hv', hp'⟩,
                hms, rfl, slot, hpos.symm, fun k => (hfi k).symm⟩
      revFors := fun fa u hu => by
        rw [hst'_nc] at hu
        rcases hinv.revFors fa u hu with ⟨m', sb', hlog', r', mH', gCtr, dig, sig, hrm', hmH', hdig, rest⟩
        exact ⟨m', sb', signingLog_contains_append hlog', r', mH', gCtr, dig, sig,
          hrMap_pres m' r' hrm', hst_total_ext _ _ hmH', hst_total_ext _ _ hdig, rest⟩
      revWots := fun ws u hu => by
        rw [hst'_nc] at hu
        rcases hinv.revWots ws u hu with ⟨m', sb', hlog', r', mH', gCtr, dig, sig, hrm', hmH', hdig, rest⟩
        exact ⟨m', sb', signingLog_contains_append hlog', r', mH', gCtr, dig, sig,
          hrMap_pres m' r' hrm', hst_total_ext _ _ hmH', hst_total_ext _ _ hdig, rest⟩
      dom6Safe := fun q' v' hq' fa hfa => by
        have hdom := congrArg queryDomain hfa; rw [queryDomain_qForsLeaf] at hdom
        have hst_q := hst'_ne34 q' v' hq' (by omega) (by omega)
        rw [hst'_nc, hst'_ng]; exact hinv.dom6Safe q' v' hst_q fa hfa
      dom9Safe := fun q' v' hq' ws hws => by
        have hdom := congrArg queryDomain hws; rw [queryDomain_qWotsChain] at hdom
        have hst_q := hst'_ne34 q' v' hq' (by omega) (by omega)
        rw [hst'_nc, hst'_ng]; exact hinv.dom9Safe q' v' hst_q ws hws
      bindSafe := fun q' v' hq' a hqa hib => by
        by_cases h34 : queryDomain q' = 3 ∨ queryDomain q' = 4
        · rw [hqa_none_of_dom q' h34] at hqa; cases hqa
        · push Not at h34
          have hst_q := hst'_ne34 q' v' hq' h34.1 h34.2
          rw [hst'_ng]; exact hinv.bindSafe q' v' hst_q a hqa hib }

attribute [local irreducible] runGrindPowTapeAux makeSigOpt

private theorem runFastSignTapeStep1_some (hp : PubTable) (hn : NodeTable) (row : TapeRow)
    (msg : Message) (v0 : BitVec 256) (B2 : Nat) (c1 : QueryCache HashSpec)
    (k : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (mHash : BitVec 256) (h : c1 (qPrehash (pubPk hp) msg) = some mHash) :
    runFastSignTapeStep1 hp hn row msg v0 (B2 + 1) c1 k =
      runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1
        (fun gp B3 c3 => match gp with
          | none => k none B3 c3
          | some (gCtr, dig) => k ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig) B3 c3) := by
  unfold runFastSignTapeStep1; rw [h]; rfl

private theorem runFastSignTapeStep1_none (hp : PubTable) (hn : NodeTable) (row : TapeRow)
    (msg : Message) (v0 : BitVec 256) (B2 : Nat) (c1 : QueryCache HashSpec)
    (k : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (h : c1 (qPrehash (pubPk hp) msg) = none) :
    runFastSignTapeStep1 hp hn row msg v0 (B2 + 1) c1 k =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
        runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
          (c1.cacheQuery (qPrehash (pubPk hp) msg) mHash)
          (fun gp B3 c3 => match gp with
            | none => k none B3 c3
            | some (gCtr, dig) => k ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig) B3 c3) := by
  unfold runFastSignTapeStep1; rw [h]; rfl

private theorem couple_blindFastSign_fresh_some (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (slot : Fin LIFETIME) (msg : Message) (B2 : Nat)
    (c1 c1_1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes)
    (hinv : CoupleInv sk hp hn tape c1 st log)
    (hrm : st.rMap msg = none) (v0 : BitVec 256)
    (hc1_1 : c1.cacheQuery (qPrfMsg sk msg) v0 = c1_1)
    (mHash : BitVec 256) (hmH_st : st.c (qPrehash (pubPk hp) msg) = some mHash)
    (k1 : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res B' c1' st',
      CoupleInv sk hp hn tape c1' st' (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) →
      Pr[= true | k1 res B' c1'] ≤
        Pr[= true | runNodeEager hn (k2 res B' st' >>= finalCheckWith sk)]) :
    Pr[= true | runFastSignTapeStep1 hp hn (tape slot) msg v0 (B2 + 1) c1_1 k1] ≤
      Pr[= true | runNodeEager hn ((if (mHash, hashLoNode v0) ∈ st.d4Pending then pure none
        else blindGrindPowAux (tape slot) (hashLoNode v0) mHash POW_MAX_CTR 0 B2
          { st with
            rMap := Function.update st.rMap msg (some (hashLoNode v0))
            d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
            usedMHashes := insert mHash st.usedMHashes }
          (wrapBlindSignCont hp (hashLoNode v0) k2)) >>= finalCheckWith sk)] := by
  have hpre_ne_prf : ∀ m', qPrehash (pubPk hp) msg ≠ qPrfMsg sk m' := fun m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qPrehash, queryDomain_qPrfMsg] at this; cases this
  have hdig_ne_prf : ∀ c m', qMsgDigest c (hashLoNode v0) m' ≠ qPrfMsg sk msg := fun c m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrfMsg] at this; cases this
  have hmH_c1 : c1_1 (qPrehash (pubPk hp) msg) = some mHash := by
    rw [← hc1_1]; simp [QueryCache.cacheQuery, hpre_ne_prf msg, hinv.cAgree _ _ hmH_st]
  rw [runFastSignTapeStep1_some hp hn (tape slot) msg v0 B2 c1_1 k1 mHash hmH_c1]
  by_cases hpend : (mHash, hashLoNode v0) ∈ st.d4Pending
  · simp only [hpend, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
  · simp only [hpend, ↓reduceIte]
    generalize hst_pre : ({ st with
        rMap := Function.update st.rMap msg (some (hashLoNode v0))
        d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
        usedMHashes := insert mHash st.usedMHashes } : BlindState) = st_pre
    have hfresh_dig : ∀ c, 0 ≤ c → c < POW_MAX_CTR →
        c1_1 (qMsgDigest c (hashLoNode v0) mHash) = none ∧ st_pre.c (qMsgDigest c (hashLoNode v0) mHash) = none := by
      intro c _ hc
      have hst_n : st.c (qMsgDigest c (hashLoNode v0) mHash) = none := by
        cases hq : st.c (qMsgDigest c (hashLoNode v0) mHash) with
        | none => rfl
        | some v =>
          exfalso
          rcases hinv.dom4Sync _ v hq (queryDomain_qMsgDigest _ _ _) with
            ⟨m', r', hrm', mH', hmH', c', hc', hqe, _⟩ | ⟨_, hpu⟩
          · have hc32 : c < 2 ^ 32 := by unfold POW_MAX_CTR at hc; omega
            have hc'32 : c' < 2 ^ 32 := by unfold POW_MAX_CTR at hc'; omega
            obtain ⟨_, _, hmHeq⟩ := qMsgDigest_inj hc32 hc'32 hqe
            subst hmHeq
            have hqeq := hinv.dom3Unique _ _ _ hmH_st hmH' (queryDomain_qPrehash _ _) (queryDomain_qPrehash _ _)
            have hmeq : msg = m' := qPrehash_inj hqeq
            rw [hmeq, hrm'] at hrm; cases hrm
          · rw [extractDom4_qMsgDigest] at hpu
            rcases hpu with hu | hdp
            · obtain ⟨m', r', hrm', hmH'⟩ := hinv.usedMHash_spec mHash hu
              have hqeq := hinv.dom3Unique _ _ _ hmH_st hmH' (queryDomain_qPrehash _ _) (queryDomain_qPrehash _ _)
              have hmeq : msg = m' := qPrehash_inj hqeq
              rw [hmeq, hrm'] at hrm; cases hrm
            · exact hpend hdp
      have hc1_n : c1 (qMsgDigest c (hashLoNode v0) mHash) = none :=
        c1_none_of_inv hinv hst_n
          (honCacheCore_none_of_dom34 hp hn sk _ (Or.inr (queryDomain_qMsgDigest _ _ _)))
          (fun m' h => by have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrfMsg] at this; cases this)
      exact ⟨by rw [← hc1_1]; simp [QueryCache.cacheQuery, hdig_ne_prf c mHash, hc1_n], by rw [← hst_pre]; exact hst_n⟩
    refine couple_blindGrindPowAux_fresh hn sk (tape slot) (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1_1 st_pre
      (Nat.zero_add _) hfresh_dig _ (wrapBlindSignCont hp (hashLoNode v0) k2) ?_ ?_
    · intro B' c1' st' hst'_eq hc1'_ext hst'_ext hall hdiff
      have hinv' := coupleInv_after_fresh_sign hinv slot msg hrm v0 mHash c1_1 st_pre
        (Or.inl ⟨hmH_st, hc1_1.symm, hst_pre.symm⟩) c1' st' hst'_eq hc1'_ext hst'_ext none
        (Or.inl ⟨rfl, fun c hc => hall c (Nat.zero_le _) hc, fun q hq => hdiff q (fun c _ hc => hq c hc)⟩)
      exact hk none B' c1' st' hinv'
    · intro gCtr dig B' c1' st' hst'_eq hc1'_ext hst'_ext _ hlt hdig_s hdig_c hpow hpos hfi hprev hdiff
      dsimp only [wrapBlindSignCont]
      have hinv' := coupleInv_after_fresh_sign hinv slot msg hrm v0 mHash c1_1 st_pre
        (Or.inl ⟨hmH_st, hc1_1.symm, hst_pre.symm⟩) c1' st' hst'_eq hc1'_ext hst'_ext
        ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig)
        (Or.inr ⟨gCtr, dig, hlt, rfl, hdig_s, hdig_c, hpow, hpos, hfi,
          fun c hc => hprev c (Nat.zero_le _) hc, fun q hq => hdiff q (fun c _ hc => hq c hc)⟩)
      exact couple_makeSigOptBlind sk hp hn tape c1' st' _ msg (hashLoNode v0) mHash gCtr dig hinv'
        (by rw [hst'_eq, ← hst_pre]; simp)
        (hst'_ext _ _ (by rw [← hst_pre]; exact hmH_st)) hdig_s
        (fun sig hms => by rw [hms]; exact signingLog_contains_append_self)
        (fun res => k1 res B' c1') (fun res st'' => k2 res B' st'')
        (fun st'' hinv'' => hk _ B' c1' st'' hinv'')

private theorem couple_blindFastSign_fresh_none (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (slot : Fin LIFETIME) (msg : Message) (B2 : Nat)
    (c1 c1_1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes)
    (hinv : CoupleInv sk hp hn tape c1 st log)
    (hrm : st.rMap msg = none) (v0 : BitVec 256)
    (hc1_1 : c1.cacheQuery (qPrfMsg sk msg) v0 = c1_1)
    (hmH_st : st.c (qPrehash (pubPk hp) msg) = none)
    (k1 : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res B' c1' st',
      CoupleInv sk hp hn tape c1' st' (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) →
      Pr[= true | k1 res B' c1'] ≤
        Pr[= true | runNodeEager hn (k2 res B' st' >>= finalCheckWith sk)]) :
    Pr[= true | runFastSignTapeStep1 hp hn (tape slot) msg v0 (B2 + 1) c1_1 k1] ≤
      Pr[= true | runNodeEager hn ((sampleBV256 >>= fun mHash =>
        if mHash ∈ st.dom3Vals then pure none
        else if (mHash, hashLoNode v0) ∈ st.d4Pending then pure none
        else blindGrindPowAux (tape slot) (hashLoNode v0) mHash POW_MAX_CTR 0 B2
          { st with
            c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
            rMap := Function.update st.rMap msg (some (hashLoNode v0))
            dom3Vals := insert mHash st.dom3Vals
            d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
            usedMHashes := insert mHash st.usedMHashes }
          (wrapBlindSignCont hp (hashLoNode v0) k2)) >>= finalCheckWith sk)] := by
  have hpre_ne_prf : ∀ m', qPrehash (pubPk hp) msg ≠ qPrfMsg sk m' := fun m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qPrehash, queryDomain_qPrfMsg] at this; cases this
  have hdig_ne_prf : ∀ c m', qMsgDigest c (hashLoNode v0) m' ≠ qPrfMsg sk msg := fun c m' h => by
    have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrfMsg] at this; cases this
  have hmH_c1 : c1_1 (qPrehash (pubPk hp) msg) = none := by
    have h1 := c1_none_of_inv hinv hmH_st
      (honCacheCore_none_of_dom34 hp hn sk _ (Or.inl (queryDomain_qPrehash _ _))) hpre_ne_prf
    rw [← hc1_1]; simp [QueryCache.cacheQuery, hpre_ne_prf msg, h1]
  rw [runFastSignTapeStep1_none hp hn (tape slot) msg v0 B2 c1_1 k1 hmH_c1]
  rw [bind_assoc, prob_runNodeEager_sampleBV256,
    probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun mHash => mul_le_mul_right ?_ _
  by_cases hmem3 : mHash ∈ st.dom3Vals
  · simp only [hmem3, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
  · by_cases hpend : (mHash, hashLoNode v0) ∈ st.d4Pending
    · simp only [hmem3, hpend, ↓reduceIte, pure_bind, prob_finalCheckWith_none]; exact probOutput_le_one
    · simp only [hmem3, hpend, ↓reduceIte]
      generalize hc1_2 : c1_1.cacheQuery (qPrehash (pubPk hp) msg) mHash = c1_2
      generalize hst_pre : ({ st with
          c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
          rMap := Function.update st.rMap msg (some (hashLoNode v0))
          dom3Vals := insert mHash st.dom3Vals
          d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
          usedMHashes := insert mHash st.usedMHashes } : BlindState) = st_pre
      have hdig_ne_pre : ∀ c, qMsgDigest c (hashLoNode v0) mHash ≠ qPrehash (pubPk hp) msg := fun c h => by
        have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrehash] at this; cases this
      have hfresh_dig : ∀ c, 0 ≤ c → c < POW_MAX_CTR →
          c1_2 (qMsgDigest c (hashLoNode v0) mHash) = none ∧ st_pre.c (qMsgDigest c (hashLoNode v0) mHash) = none := by
        intro c _ hc
        have hst_n : st.c (qMsgDigest c (hashLoNode v0) mHash) = none := by
          cases hq : st.c (qMsgDigest c (hashLoNode v0) mHash) with
          | none => rfl
          | some v =>
            exfalso
            rcases hinv.dom4Sync _ v hq (queryDomain_qMsgDigest _ _ _) with
              ⟨m', r', _, mH', hmH', c', hc', hqe, _⟩ | ⟨_, hpu⟩
            · have hc32 : c < 2 ^ 32 := by unfold POW_MAX_CTR at hc; omega
              have hc'32 : c' < 2 ^ 32 := by unfold POW_MAX_CTR at hc'; omega
              obtain ⟨_, _, hmHeq⟩ := qMsgDigest_inj hc32 hc'32 hqe
              subst hmHeq
              exact hmem3 (hinv.dom3Inj _ mHash hmH' (queryDomain_qPrehash _ _))
            · rw [extractDom4_qMsgDigest] at hpu
              rcases hpu with hu | hdp
              · obtain ⟨m', _, _, hmH'⟩ := hinv.usedMHash_spec mHash hu
                exact hmem3 (hinv.dom3Inj _ mHash hmH' (queryDomain_qPrehash _ _))
              · exact hpend hdp
        have hc1_n : c1 (qMsgDigest c (hashLoNode v0) mHash) = none :=
          c1_none_of_inv hinv hst_n
            (honCacheCore_none_of_dom34 hp hn sk _ (Or.inr (queryDomain_qMsgDigest _ _ _)))
            (fun m' h => by have := congrArg queryDomain h; rw [queryDomain_qMsgDigest, queryDomain_qPrfMsg] at this; cases this)
        exact ⟨by rw [← hc1_2, ← hc1_1]; simp [QueryCache.cacheQuery, hdig_ne_pre c, hdig_ne_prf c mHash, hc1_n],
          by rw [← hst_pre]; simp [QueryCache.cacheQuery, hdig_ne_pre c, hst_n]⟩
      refine couple_blindGrindPowAux_fresh hn sk (tape slot) (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1_2 st_pre
        (Nat.zero_add _) hfresh_dig _ (wrapBlindSignCont hp (hashLoNode v0) k2) ?_ ?_
      · intro B' c1' st' hst'_eq hc1'_ext hst'_ext hall hdiff
        have hinv' := coupleInv_after_fresh_sign hinv slot msg hrm v0 mHash c1_2 st_pre
          (Or.inr ⟨hmH_st, hmem3, by rw [← hc1_2, ← hc1_1], hst_pre.symm⟩) c1' st' hst'_eq hc1'_ext hst'_ext none
          (Or.inl ⟨rfl, fun c hc => hall c (Nat.zero_le _) hc, fun q hq => hdiff q (fun c _ hc => hq c hc)⟩)
        exact hk none B' c1' st' hinv'
      · intro gCtr dig B' c1' st' hst'_eq hc1'_ext hst'_ext _ hlt hdig_s hdig_c hpow hpos hfi hprev hdiff
        dsimp only [wrapBlindSignCont]
        have hinv' := coupleInv_after_fresh_sign hinv slot msg hrm v0 mHash c1_2 st_pre
          (Or.inr ⟨hmH_st, hmem3, by rw [← hc1_2, ← hc1_1], hst_pre.symm⟩) c1' st' hst'_eq hc1'_ext hst'_ext
          ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig)
          (Or.inr ⟨gCtr, dig, hlt, rfl, hdig_s, hdig_c, hpow, hpos, hfi,
            fun c hc => hprev c (Nat.zero_le _) hc, fun q hq => hdiff q (fun c _ hc => hq c hc)⟩)
        exact couple_makeSigOptBlind sk hp hn tape c1' st' _ msg (hashLoNode v0) mHash gCtr dig hinv'
          (by rw [hst'_eq, ← hst_pre]; simp)
          (hst'_ext _ _ (by rw [← hst_pre]; simp [QueryCache.cacheQuery])) hdig_s
          (fun sig hms => by rw [hms]; exact signingLog_contains_append_self)
          (fun res => k1 res B' c1') (fun res st'' => k2 res B' st'')
          (fun st'' hinv'' => hk _ B' c1' st'' hinv'')

/-- Coupling `runFastSignTape` to `blindFastSign` for a single signing query at slot `slot < LIFETIME`. -/
private theorem couple_blindFastSign (sk : SecretKey) (hp : PubTable) (hn : NodeTable)
    (tape : Tape) (slot : Fin LIFETIME) (msg : Message) (B : Nat)
    (c1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes)
    (hinv : CoupleInv sk hp hn tape c1 st log)
    (k1 : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hdoomed : ∀ res B' st', AlreadyDoomed sk hn st' →
      Pr[= true | runNodeEager hn (k2 res B' st' >>= finalCheckWith sk)] = 1)
    (hk : ∀ res B' c1' st',
      CoupleInv sk hp hn tape c1' st' (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) →
      Pr[= true | k1 res B' c1'] ≤
        Pr[= true | runNodeEager hn (k2 res B' st' >>= finalCheckWith sk)]) :
    Pr[= true | runFastSignTape hp hn sk (tape slot) msg B c1 k1] ≤
      Pr[= true | runNodeEager hn (blindFastSign hp (tape slot) msg B st k2 >>= finalCheckWith sk)] := by
  by_cases hd0 : AlreadyDoomed sk hn st
  · rw [prob_blindFastSign_of_doomed sk hp hn (tape slot) msg B st hd0 k2 hdoomed]
    exact probOutput_le_one
  cases B with
  | zero =>
    unfold runFastSignTape; dsimp only; rw [probOutput_pure]; simp
  | succ B1 =>
    cases B1 with
    | zero =>
      unfold runFastSignTape
      cases hc : c1 (qPrfMsg sk msg) with
      | some v0 =>
        dsimp only [runFastSignTapeStep1]; rw [probOutput_pure]; simp
      | none =>
        dsimp only [runFastSignTapeStep1]
        rw [probOutput_bind_eq_tsum]
        simp [probOutput_pure]
    | succ B2 =>
      have hrm_sync := hinv.rMapSync msg
      cases hrm : st.rMap msg with
      | some r =>
        -- Case A: repeat message (`st.rMap msg = some r`)
        rw [hrm] at hrm_sync
        obtain ⟨v0, hv0, hlo0⟩ := hrm_sync
        subst hlo0
        obtain ⟨mHash, hmH_st, hdone⟩ := hinv.rMapDone msg (hashLoNode v0) hrm
        have hmH_c1 : c1 (qPrehash (pubPk hp) msg) = some mHash := hinv.cAgree _ _ hmH_st
        simp only [runFastSignTape, runFastSignTapeStep1, blindFastSign, hv0, hrm, hmH_c1, hmH_st]
        -- Note `CoupleInv` is trivially preserved under appending `⟨msg, res⟩` when `msg` is already in `rMapDone`!
        have hinv_app_none : CoupleInv sk hp hn tape c1 st
            (log ++ [(⟨msg, none⟩ : Sigma (SigningSpec Params.sizes).Range)]) :=
          { hinv with
            rMapDone := fun m' r' h' => by
              rcases hinv.rMapDone m' r' h' with ⟨mH', hmH', hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog⟩⟩
              · exact ⟨mH', hmH', Or.inl hall⟩
              · exact ⟨mH', hmH', Or.inr ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot,
                  fun sig hms => signingLog_contains_append (hlog sig hms)⟩⟩
            dom4Sync := fun q' v' hq' h4 => by
              rcases hinv.dom4Sync q' v' hq' h4 with ⟨m', r', hrm', mH', hmH', ctr, hctr, hqe, hprev, hslot, hlog⟩ | h2
              · exact Or.inl ⟨m', r', hrm', mH', hmH', ctr, hctr, hqe, hprev, hslot,
                  fun hp' sig hms => signingLog_contains_append (hlog hp' sig hms)⟩
              · exact Or.inr h2
            logCons := fun m' sb' hlog' => by
              rcases hlog' with ⟨e, he, hm_e, hsb_e⟩
              rcases List.mem_append.mp he with hold | hnew
              · exact hinv.logCons m' sb' ⟨e, hold, hm_e, hsb_e⟩
              · have he_eq := List.mem_singleton.mp hnew
                subst he_eq; cases hsb_e
            revFors := fun fa u hu => by
              rcases hinv.revFors fa u hu with ⟨m', sb', hlog', rest⟩
              exact ⟨m', sb', signingLog_contains_append hlog', rest⟩
            revWots := fun ws u hu => by
              rcases hinv.revWots ws u hu with ⟨m', sb', hlog', rest⟩
              exact ⟨m', sb', signingLog_contains_append hlog', rest⟩ }
        refine couple_blindGrindPowAux_cached hn sk (tape slot) (hashLoNode v0) mHash c1 st hinv.cAgree
          POW_MAX_CTR 0 B2 _ (wrapBlindSignCont hp (hashLoNode v0) k2) (Nat.zero_add _) ?_
        rcases hdone with hall | ⟨gCtr, hlt, dig, hdig, hpow, hprev, hslot, hlog_of⟩
        · exact Or.inl ⟨fun c _ hc => hall c hc, fun B' => hk none B' c1 st hinv_app_none⟩
        · refine Or.inr ⟨gCtr, Nat.zero_le _, hlt, dig, hdig, hpow, fun c _ hc => hprev c hc, fun B' => ?_⟩
          dsimp only [wrapBlindSignCont]
          have hinv_app_res : CoupleInv sk hp hn tape c1 st
              (log ++ [(⟨msg, (makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig⟩ : Sigma (SigningSpec Params.sizes).Range)]) :=
            { hinv with
              rMapDone := fun m' r' h' => by
                rcases hinv.rMapDone m' r' h' with ⟨mH', hmH', hall | ⟨gCtr', hlt', dig', hdig', hpow', hprev', hslot', hlog'⟩⟩
                · exact ⟨mH', hmH', Or.inl hall⟩
                · exact ⟨mH', hmH', Or.inr ⟨gCtr', hlt', dig', hdig', hpow', hprev', hslot',
                    fun sig hms => signingLog_contains_append (hlog' sig hms)⟩⟩
              dom4Sync := fun q' v' hq' h4 => by
                rcases hinv.dom4Sync q' v' hq' h4 with ⟨m', r', hrm', mH', hmH', ctr, hctr, hqe, hprev', hslot', hlog'⟩ | h2
                · exact Or.inl ⟨m', r', hrm', mH', hmH', ctr, hctr, hqe, hprev', hslot',
                    fun hp' sig hms => signingLog_contains_append (hlog' hp' sig hms)⟩
                · exact Or.inr h2
              logCons := fun m' sb' hlog' => by
                rcases hlog' with ⟨e, he, hm_e, hsb_e⟩
                rcases List.mem_append.mp he with hold | hnew
                · exact hinv.logCons m' sb' ⟨e, hold, hm_e, hsb_e⟩
                · have he_eq := List.mem_singleton.mp hnew
                  subst he_eq; dsimp only at hm_e hsb_e; subst hm_e
                  cases hms : makeSigOpt hp hn (hashLoNode v0) gCtr dig with
                  | none => rw [hms] at hsb_e; cases hsb_e
                  | some sig =>
                    rw [hms] at hsb_e; cases hsb_e
                    exact ⟨hashLoNode v0, mHash, gCtr, dig, sig, hrm, hmH_st, hdig, hlt, hpow, hprev, hms, rfl, hslot⟩
              revFors := fun fa u hu => by
                rcases hinv.revFors fa u hu with ⟨m', sb', hlog', rest⟩
                exact ⟨m', sb', signingLog_contains_append hlog', rest⟩
              revWots := fun ws u hu => by
                rcases hinv.revWots ws u hu with ⟨m', sb', hlog', rest⟩
                exact ⟨m', sb', signingLog_contains_append hlog', rest⟩ }
          exact couple_makeSigOptBlind sk hp hn tape c1 st _ msg (hashLoNode v0) mHash gCtr dig hinv_app_res
            hrm hmH_st hdig (fun sig hms => signingLog_contains_append (hlog_of sig hms))
            (fun res => k1 res B' c1) (fun res st' => k2 res B' st')
            (fun st' hinv' => hk _ B' c1 st' hinv')
      | none =>
        -- Case B: fresh message (`st.rMap msg = none`)
        rw [hrm] at hrm_sync
        simp only [runFastSignTape, blindFastSign, hrm_sync, hrm]
        rw [bind_assoc, prob_runNodeEager_sampleBV256,
          probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_le_tsum fun v0 => mul_le_mul_right ?_ _
        cases hmH_st : st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          exact couple_blindFastSign_fresh_some sk hp hn tape slot msg B2 c1
            (c1.cacheQuery (qPrfMsg sk msg) v0) st log hinv hrm v0 rfl mHash hmH_st k1 k2 hk
        | none =>
          exact couple_blindFastSign_fresh_none sk hp hn tape slot msg B2 c1
            (c1.cacheQuery (qPrfMsg sk msg) v0) st log hinv hrm v0 rfl hmH_st k1 k2 hk

/-- Coupling `runTapeAdv` on `capSign cap oa` to `blindAdv` on `capSign cap oa` when `slot + cap ≤ LIFETIME`. -/
private theorem couple_blindAdv (sk : SecretKey) (hp : PubTable) (hn : NodeTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (cap slot B : Nat), slot + cap ≤ LIFETIME →
      ∀ (c1 : QueryCache HashSpec) (st : BlindState) (log : SigningLog Params.sizes),
        CoupleInv sk hp hn tape c1 st log →
        ∀ (post1 : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool)
          (post2 : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → BlindState →
            OracleComp (unifSpec + NodeSpec) (Option BlindState)),
          (∀ final log' B' st', AlreadyDoomed sk hn st' →
            Pr[= true | runNodeEager hn (post2 final log' B' st' >>= finalCheckWith sk)] = 1) →
          (∀ final log' B' c1' st', CoupleInv sk hp hn tape c1' st' log' →
            Pr[= true | post1 final log' B' c1'] ≤
              Pr[= true | runNodeEager hn (post2 final log' B' st' >>= finalCheckWith sk)]) →
          Pr[= true | runTapeAdv hp hn sk tape (capSign cap oa) slot B c1 log post1] ≤
            Pr[= true | runNodeEager hn (blindAdv hp tape (capSign cap oa) slot B st log post2 >>= finalCheckWith sk)] := by
  induction oa using OracleComp.inductionOn with
  | pure final =>
    intro cap slot B _ c1 st log hinv post1 post2 _ hpost
    exact hpost final log B c1 st hinv
  | query_bind q cont ih =>
    intro cap slot B hcap c1 st log hinv post1 post2 hdoomed hpost
    cases q with
    | inl w =>
      have hcap_inl : capSign cap (advQuery (Sum.inl w) >>= cont) =
          advQuery (Sum.inl w) >>= fun r => capSign cap (cont r) := rfl
      change Pr[= true | runTapeAdv hp hn sk tape (capSign cap (advQuery (Sum.inl w) >>= cont)) slot B c1 log post1] ≤
        Pr[= true | runNodeEager hn (blindAdv hp tape (capSign cap (advQuery (Sum.inl w) >>= cont)) slot B st log post2 >>= finalCheckWith sk)]
      rw [hcap_inl]
      cases w with
      | inl u =>
        change Pr[= true | (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
            runTapeAdv hp hn sk tape (capSign cap (cont r)) slot B c1 log post1] ≤
          Pr[= true | runNodeEager hn ((unifNodeQuery u >>= fun r =>
            blindAdv hp tape (capSign cap (cont r)) slot B st log post2) >>= finalCheckWith sk)]
        rw [bind_assoc, runNodeEager_unif, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
        exact ih r cap slot B hcap c1 st log hinv post1 post2 hdoomed hpost
      | inr h =>
        cases B with
        | zero =>
          change Pr[= true | pure false] ≤ _
          rw [probOutput_pure]; simp
        | succ B' =>
          change Pr[= true | match c1 h with
            | some v => runTapeAdv hp hn sk tape (capSign cap (cont v)) slot B' c1 log post1
            | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
                runTapeAdv hp hn sk tape (capSign cap (cont v)) slot B' (c1.cacheQuery h v) log post1] ≤
            Pr[= true | runNodeEager hn ((blindQueryStep hp tape h st fun v st' =>
              blindAdv hp tape (capSign cap (cont v)) slot B' st' log post2) >>= finalCheckWith sk)]
          refine couple_blindQueryStep sk hp hn tape h c1 st log hinv
            (fun v c1' => runTapeAdv hp hn sk tape (capSign cap (cont v)) slot B' c1' log post1)
            (fun v st' => blindAdv hp tape (capSign cap (cont v)) slot B' st' log post2)
            (fun v st' hd' => prob_blindAdv_of_doomed sk hp hn tape (capSign cap (cont v)) slot B' st' log hd' post2 hdoomed)
            (fun v c1' st' hinv' _ _ _ => ih v cap slot B' hcap c1' st' log hinv' post1 post2 hdoomed hpost)
    | inr msg =>
      cases cap with
      | zero =>
        have hcap_z : capSign 0 (advQuery (Sum.inr msg) >>= cont) = pure none := rfl
        change Pr[= true | runTapeAdv hp hn sk tape (capSign 0 (advQuery (Sum.inr msg) >>= cont)) slot B c1 log post1] ≤
          Pr[= true | runNodeEager hn (blindAdv hp tape (capSign 0 (advQuery (Sum.inr msg) >>= cont)) slot B st log post2 >>= finalCheckWith sk)]
        rw [hcap_z]
        exact hpost none log B c1 st hinv
      | succ cap' =>
        have hsl : slot < LIFETIME := by omega
        have hcap_inr : capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont) =
            advQuery (Sum.inr msg) >>= fun r => capSign cap' (cont r) := rfl
        change Pr[= true | runTapeAdv hp hn sk tape (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont)) slot B c1 log post1] ≤
          Pr[= true | runNodeEager hn (blindAdv hp tape (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont)) slot B st log post2 >>= finalCheckWith sk)]
        rw [hcap_inr]
        change Pr[= true | runFastSignTape hp hn sk (if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow) msg B c1
            (fun res B' c1' => runTapeAdv hp hn sk tape (capSign cap' (cont res)) (slot + 1) B' c1'
              (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post1)] ≤
          Pr[= true | runNodeEager hn ((blindFastSign hp (if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow) msg B st
            (fun res B' st' => blindAdv hp tape (capSign cap' (cont res)) (slot + 1) B' st'
              (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post2)) >>= finalCheckWith sk)]
        rw [dif_pos hsl]
        refine couple_blindFastSign sk hp hn tape ⟨slot, hsl⟩ msg B c1 st log hinv _ _
          (fun res B' st' hd' => prob_blindAdv_of_doomed sk hp hn tape (capSign cap' (cont res))
            (slot + 1) B' st' _ hd' post2 hdoomed)
          (fun res B' c1' st' hinv' => ih res cap' (slot + 1) B' (by omega) c1' st' _ hinv' post1 post2 hdoomed hpost)

/-- **Main Pointwise Coupling Theorem (`G1 ≤ blindGameEager`):**
For every fixed `(sk, hp, hn, tape)`, adversary computation `oa`, and budget `B`:
the probability that `G1` (`runTapeAdv` + `specCheckForgery`) wins is bounded by
`Pr[= true | blindGameEager sk hp hn tape (capSign LIFETIME oa) B]`! -/
theorem prob_G1_le_blindGameEager (sk : SecretKey) (hp : PubTable) (hn : NodeTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) :
    Pr[= true | runTapeAdv hp hn sk tape (capSign LIFETIME oa) 0 B (honCacheCore hp hn sk) []
      (fun final log B' c =>
        match final with
        | none => pure false
        | some forgery =>
          runWorld c (cutWorld B' (do
            let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
            return decide log.WithinLifetime && forged)))] ≤
    Pr[= true | blindGameEager sk hp hn tape (capSign LIFETIME oa) B] := by
  unfold blindGameEager blindGameBody
  refine couple_blindAdv sk hp hn tape oa LIFETIME 0 B (by omega)
    (honCacheCore hp hn sk) BlindState.empty [] (coupleInv_init sk hp hn tape) _ _ ?_ ?_
  · intro final log' B' st' hd'
    cases final with
    | none => rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st' hd'
    | some forgery =>
      dsimp only; split_ifs
      · exact prob_blindHashComp_of_doomed sk hp hn tape _ B' st' hd' _
          (fun _ _ stEnd hdEnd => by rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn stEnd hdEnd)
      · rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn st' hd'
  · intro final log' B' c1' st' hinv'
    cases final with
    | none => rw [probOutput_pure]; simp
    | some forgery =>
      by_cases hvalid : log'.WithinLifetime ∧ ¬ log'.Contains forgery.message forgery.signature
      · dsimp only; rw [if_pos hvalid]
        have hchk : (do
            let forged ← liftM (specCheckForgery (pubPk hp) log' forgery)
            return decide log'.WithinLifetime && forged) =
            (liftM (verifySpec forgery.message (pubPk hp) (decodeSig forgery.signature)) : OracleComp World Bool) >>=
              fun b => pure b := by
          unfold specCheckForgery
          rw [liftM_bind, bind_assoc]
          refine bind_congr fun ok => ?_
          rw [liftM_pure, pure_bind]
          simp [hvalid.1, hvalid.2]
        rw [hchk]
        refine couple_blindHashComp sk hp hn tape log'
          (verifySpec forgery.message (pubPk hp) (decodeSig forgery.signature)) B' c1' st' hinv'
          (fun b => pure b) (fun _ _ stEnd => pure (some stEnd))
          (fun _ _ stEnd hdEnd => by rw [pure_bind]; exact prob_finalCheckWith_of_doomed sk hn stEnd hdEnd)
          (fun b B'' c1'' st'' hinv'' _ _ hb htr => ?_)
        rw [cutWorld_pure, runWorld_pure]
        cases b with
        | false => rw [probOutput_pure]; simp
        | true =>
          rw [pure_bind]
          by_cases hd'' : AlreadyDoomed sk hn st''
          · rw [prob_finalCheckWith_of_doomed sk hn st'' hd'']; exact probOutput_le_one
          · exfalso
            exact couple_verify_contradiction sk hp hn tape c1'' st'' log' hinv'' hd''
              forgery.message forgery.signature hvalid.2 hb.symm htr
      · dsimp only; rw [if_neg hvalid]
        have hzero : ∀ (B0 : Nat) (c0 : QueryCache HashSpec),
            Pr[= true | runWorld c0 (cutWorld B0 (do
              let forged ← liftM (specCheckForgery (pubPk hp) log' forgery)
              return decide log'.WithinLifetime && forged))] = 0 := by
          intro B0 c0
          have hfalse_eq : (do
              let forged ← liftM (specCheckForgery (pubPk hp) log' forgery)
              return decide log'.WithinLifetime && forged) =
              ((liftM (verifySpec forgery.message (pubPk hp) (decodeSig forgery.signature)) : OracleComp World Bool) >>=
                fun _ => pure false) := by
            unfold specCheckForgery
            rw [liftM_bind, bind_assoc]
            refine bind_congr fun ok => ?_
            rw [liftM_pure, pure_bind]
            by_cases hL : log'.WithinLifetime
            · have hmem : log'.Contains forgery.message forgery.signature := by
                by_contra hnm; exact hvalid ⟨hL, hnm⟩
              simp [hL, hmem]
            · simp [hL]
          rw [hfalse_eq]
          have hgen : ∀ (comp : OracleComp HashSpec Bool) (B1 : Nat) (c : QueryCache HashSpec),
              Pr[= true | runWorld c (cutWorld B1 ((liftM comp : OracleComp World Bool) >>= fun _ => pure false))] = 0 := by
            intro comp
            induction comp using OracleComp.inductionOn with
            | pure _ => intro B1 c; rw [liftM_pure, pure_bind, cutWorld_pure, runWorld_pure, probOutput_pure]; simp
            | query_bind h cont ih =>
              intro B1 c
              have hb : (liftM (liftM (OracleSpec.query h) >>= cont) : OracleComp World Bool) >>= (fun _ => pure false) =
                  worldQuery (Sum.inr h) >>= fun v => (liftM (cont v) : OracleComp World Bool) >>= fun _ => pure false := by
                rw [liftM_bind, bind_assoc]; rfl
              rw [hb]
              cases B1 with
              | zero => rw [cutWorld_query_inr_zero, runWorld_pure, probOutput_pure]; simp
              | succ B1' =>
                rw [cutWorld_query_inr_succ, runWorld_query_inr]
                cases c h with
                | some v => exact ih v B1' c
                | none =>
                  rw [probOutput_bind_eq_tsum]
                  simp only [ih _ B1' _, mul_zero, tsum_zero]
          exact hgen _ B0 c0
        rw [hzero B' c1']; exact bot_le

/-! ### 6. Final EUF-CMA Security Theorem (`SecurityProof.security`) -/

/-- Helper: `Pr[= true]` for `Q = 1` is `0` because `keygenSpec` already makes `≥ 2` hash calls. -/
private theorem prob_specSecurityExperiment_eq_zero_of_lt_two
    (adversary : Adversary Params.sizes) (Q : Nat) (hQ : Q < 2) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] = 0 := by
  unfold specSecurityExperiment
  rw [prob_runCounted_eq_cutWorld]
  unfold specGame
  have hlift : ∀ (oa : ProbComp SecretKey) (f : SecretKey → OracleComp World Bool),
      runWorld ∅ (cutWorld Q (liftM oa >>= f)) = oa >>= fun sk => runWorld ∅ (cutWorld Q (f sk)) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro f; simp
    | query_bind u k ih =>
      intro f
      have hb : (liftM (liftM (OracleSpec.query u) >>= k) : OracleComp World SecretKey) >>= f =
          worldQuery (Sum.inl u) >>= fun r => (liftM (k r) : OracleComp World SecretKey) >>= f := by
        rw [liftM_bind, bind_assoc]; rfl
      rw [hb, cutWorld_query_inl, runWorld_query_inl, bind_assoc]
      exact bind_congr fun r => ih r f
  rw [hlift, probOutput_bind_eq_tsum]
  refine le_antisymm ?_ bot_le
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
        Pr[= true | runWorld ∅ (cutWorld Q (liftM (keygenSpec sk) >>= fun pk => do
          let (final, log) ← specInteract sk adversary pk
          let some forgery := final | return false
          let forged ← liftM (specCheckForgery pk log forgery)
          return decide log.WithinLifetime && forged))]
      ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] * 0 := by
        refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
        have h := prob_cutWorld_liftHash_le (keygenSpec sk) (fun pk => do
          let (final, log) ← specInteract sk adversary pk
          let some forgery := final | return false
          let forged ← liftM (specCheckForgery pk log forgery)
          return decide log.WithinLifetime && forged) 2 Q ∅ (keygenSpec_callsAtLeast_two sk)
        rw [if_pos hQ] at h; exact h
    _ = 0 := by simp

/-- Helper: `($ᵗ Tape : ProbComp Tape)` is definitionally `sampleTape LIFETIME`. -/
private theorem sameDist_uniformTape_eq_sampleTape :
    SameDist ($ᵗ Tape : ProbComp Tape) (sampleTape LIFETIME) :=
  SameDist.refl _

/-- **Main EUF-CMA Security Theorem (`Submission.Security`):**
For any `(layout, image)` satisfying `SpecRefines layout image`, the candidate submission
satisfies `(Submission.mk Params.sizes layout image).Security` with `SECURITY_BITS = 127`! -/
theorem security (layout : Layout) (image : Program → Riscv.Image)
    (href : SpecRefines layout image) :
    (Submission.mk Params.sizes layout image).Security := by
  intro adversary Q hQ1
  rw [specRefines_securityExperiment_eq href adversary]
  by_cases hQ2 : Q < 2
  · rw [prob_specSecurityExperiment_eq_zero_of_lt_two adversary Q hQ2]
    exact bot_le
  · push Not at hQ2
    by_cases hQbig : 2 ^ SECURITY_BITS ≤ Q
    · have h1 : Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤ 1 :=
        probEvent_le_one
      refine le_trans h1 ?_
      have hpos : (2 : ENNReal) ^ SECURITY_BITS ≠ 0 := by positivity
      have htop : (2 : ENNReal) ^ SECURITY_BITS ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), one_mul]
      exact_mod_cast hQbig
    · push Not at hQbig
      have hB_le : Q - 2 ≤ 2 ^ 127 := by dsimp [SECURITY_BITS] at hQbig; omega
      -- Step 1: Reduce `specSecurityExperiment` to `runTapeAdv`
      refine le_trans (prob_specSecurityExperiment_le_tape adversary Q hQ2) ?_
      -- Step 2: Pointwise coupling `G1 ≤ blindGameEager` for every `(sk, hp, hn, tape)`
      have hstep2 :
          Pr[= true | (do
            let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
            let hp ← ($ᵗ PubTable : ProbComp PubTable)
            let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
            let tape ← ($ᵗ Tape : ProbComp Tape)
            runTapeAdv hp hn sk tape (capSign LIFETIME (adversary (pubPk hp))) 0 (Q - 2)
              (honCacheCore hp hn sk) [] (fun final log B c =>
                match final with
                | none => pure false
                | some forgery =>
                  runWorld c (cutWorld B (do
                    let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
                    return decide log.WithinLifetime && forged))))] ≤
          Pr[= true | (do
            let hp ← ($ᵗ PubTable : ProbComp PubTable)
            let tape ← ($ᵗ Tape : ProbComp Tape)
            blindGameLazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2))] := by
        -- First bound inside `(sk, hp, hn, tape)` by `blindGameEager`, then commute `(sk, hn)` inside `(hp, tape)`!
        have hle_eager :
            Pr[= true | (do
              let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
              let hp ← ($ᵗ PubTable : ProbComp PubTable)
              let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
              let tape ← ($ᵗ Tape : ProbComp Tape)
              runTapeAdv hp hn sk tape (capSign LIFETIME (adversary (pubPk hp))) 0 (Q - 2)
                (honCacheCore hp hn sk) [] (fun final log B c =>
                  match final with
                  | none => pure false
                  | some forgery =>
                    runWorld c (cutWorld B (do
                      let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
                      return decide log.WithinLifetime && forged))))] ≤
            Pr[= true | (do
              let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
              let hp ← ($ᵗ PubTable : ProbComp PubTable)
              let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
              let tape ← ($ᵗ Tape : ProbComp Tape)
              blindGameEager sk hp hn tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2))] := by
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun hp => mul_le_mul_right ?_ _
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun hn => mul_le_mul_right ?_ _
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun tape => mul_le_mul_right ?_ _
          exact prob_G1_le_blindGameEager sk hp hn tape (adversary (pubPk hp)) (Q - 2)
        refine le_trans hle_eager (le_of_eq ?_)
        have hcomm : SameDist
            (do
              let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
              let hp ← ($ᵗ PubTable : ProbComp PubTable)
              let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
              let tape ← ($ᵗ Tape : ProbComp Tape)
              blindGameEager sk hp hn tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2))
            (do
              let hp ← ($ᵗ PubTable : ProbComp PubTable)
              let tape ← ($ᵗ Tape : ProbComp Tape)
              blindGameLazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)) := by
          refine (SameDist.bind_comm ($ᵗ SecretKey) ($ᵗ PubTable) _).trans ?_
          refine SameDist.bind_right _ fun hp => ?_
          have h1 : SameDist
              (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
                ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
                  ($ᵗ Tape : ProbComp Tape) >>= fun tape =>
                    blindGameEager sk hp hn tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2))
              (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
                ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
                  ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
                    blindGameEager sk hp hn tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)) := by
            refine (SameDist.bind_right _ fun sk => SameDist.bind_comm ($ᵗ NodeTable) ($ᵗ Tape) _).trans ?_
            exact SameDist.bind_comm ($ᵗ SecretKey) ($ᵗ Tape) _
          refine h1.trans (SameDist.bind_right _ fun tape => ?_)
          exact sameDist_blindGameEager_eq_lazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)
        exact hcomm true
      refine le_trans hstep2 ?_
      -- Step 3: Apply `prob_blindGameLazy_le` and average `surplus tape` via `expected_surplus_le`!
      rw [probOutput_bind_eq_tsum]
      have hper_hp : ∀ hp : PubTable,
          Pr[= true | ($ᵗ Tape : ProbComp Tape) >>= fun tape =>
            blindGameLazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)] ≤
          ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + 1 / (2 : ENNReal) ^ 256) := by
        intro hp
        rw [probOutput_bind_eq_tsum]
        calc ∑' tape : Tape, Pr[= tape | ($ᵗ Tape : ProbComp Tape)] *
              Pr[= true | blindGameLazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)]
            ≤ ∑' tape : Tape, Pr[= tape | ($ᵗ Tape : ProbComp Tape)] *
              (((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + surplus tape)) := by
              refine ENNReal.tsum_le_tsum fun tape => mul_le_mul_right ?_ _
              exact prob_blindGameLazy_le hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2) hB_le
          _ = ((Q - 2 : Nat) : ENNReal) *
              (∑' tape : Tape, Pr[= tape | ($ᵗ Tape : ProbComp Tape)] * (1 / (2 : ENNReal) ^ 127) +
               ∑' tape : Tape, Pr[= tape | ($ᵗ Tape : ProbComp Tape)] * surplus tape) := by
              rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun tape => by ring
          _ ≤ ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + 1 / (2 : ENNReal) ^ 256) := by
              refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
              · rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one', one_mul]
              · have hexp : (∑' tape : Tape, Pr[= tape | ($ᵗ Tape : ProbComp Tape)] * surplus tape) =
                    expectedValue (sampleTape LIFETIME) surplus := by
                  rw [← sameDist_uniformTape_eq_sampleTape.expectedValue_eq surplus]
                  rfl
                rw [hexp]
                exact expected_surplus_le le_rfl
      calc ∑' hp : PubTable, Pr[= hp | ($ᵗ PubTable : ProbComp PubTable)] *
            Pr[= true | ($ᵗ Tape : ProbComp Tape) >>= fun tape =>
              blindGameLazy hp tape (capSign LIFETIME (adversary (pubPk hp))) (Q - 2)]
          ≤ ∑' hp : PubTable, Pr[= hp | ($ᵗ PubTable : ProbComp PubTable)] *
            (((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + 1 / (2 : ENNReal) ^ 256)) :=
            ENNReal.tsum_le_tsum fun hp => mul_le_mul_right (hper_hp hp) _
        _ = ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + 1 / (2 : ENNReal) ^ 256) := by
            rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one', one_mul]
        _ ≤ (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
            have hsec : SECURITY_BITS = 127 := rfl
            rw [hsec]
            have hpow256 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 129 * (2 : ENNReal) ^ 127 := by
              rw [← pow_add]
            have hterm2 : ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 256) ≤
                (2 : ENNReal) / (2 : ENNReal) ^ 127 := by
              have hq_le : ((Q - 2 : Nat) : ENNReal) ≤ (2 : ENNReal) ^ 127 := by exact_mod_cast hB_le
              calc ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 256)
                  ≤ (2 : ENNReal) ^ 127 * (1 / (2 : ENNReal) ^ 256) := mul_le_mul' hq_le le_rfl
                _ = (2 : ENNReal) ^ 127 / ((2 : ENNReal) ^ 127 * (2 : ENNReal) ^ 129) := by
                    rw [mul_one_div, hpow256, mul_comm]
                _ = 1 / (2 : ENNReal) ^ 129 := by
                    have hne : (2 : ENNReal) ^ 127 ≠ 0 := by positivity
                    have hnt : (2 : ENNReal) ^ 127 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
                    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), ← mul_assoc,
                      ENNReal.mul_inv_cancel hne hnt, one_mul, one_div]
                _ ≤ (2 : ENNReal) / (2 : ENNReal) ^ 127 := by
                    have hle : (1 : ENNReal) / (2 : ENNReal) ^ 129 ≤ (1 : ENNReal) / (2 : ENNReal) ^ 127 :=
                      ENNReal.div_le_div_left (by exact_mod_cast (by decide : 2 ^ 127 ≤ 2 ^ 129)) 1
                    exact le_trans hle (ENNReal.div_le_div_right (by norm_num) _)
            calc ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 127 + 1 / (2 : ENNReal) ^ 256)
                = ((Q - 2 : Nat) : ENNReal) / (2 : ENNReal) ^ 127 +
                  ((Q - 2 : Nat) : ENNReal) * (1 / (2 : ENNReal) ^ 256) := by
                  rw [mul_add, mul_one_div]
              _ ≤ ((Q - 2 : Nat) : ENNReal) / (2 : ENNReal) ^ 127 + (2 : ENNReal) / (2 : ENNReal) ^ 127 :=
                  add_le_add le_rfl hterm2
              _ = (((Q - 2 : Nat) : ENNReal) + 2) / (2 : ENNReal) ^ 127 := by
                  rw [ENNReal.add_div]
              _ = (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
                  congr 1; exact_mod_cast Nat.sub_add_cancel hQ2

end ShrincsGolfCandidate.SecurityProof
