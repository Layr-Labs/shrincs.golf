import ShrincsGolfCandidate.SecurityTape

/-!
# Blind Simulator & Amortized Potential Security Bound (`SecurityBlind.lean`)

Defines the secret-blind simulator `blindGame` operating over `OracleComp (unifSpec + NodeSpec)`
for fixed `(hp : PubTable, tape : Tape)`, completely independent of `sk : SecretKey`, and proves:

1. `sameDist_runNodeEager_eq_lazy`: exact `SameDist` equivalence between eager `hn ← $ᵗ NodeTable`
   and lazy `NodeSpec.randomOracle` via abstract `sameDist_presample_all`.
2. `sameDist_blindGameEager_eq_lazy`: exact `SameDist` equivalence between `blindGameEager`
   (averaged over `sk ← $ᵗ SecretKey, hn ← $ᵗ NodeTable`) and `blindGameLazy`.
3. `prob_blindGameLazy_le`: for any fixed `(hp, tape)` and budget `B ≤ 2 ^ 127`,
   `Pr[= true | blindGameLazy hp tape oa B] ≤ B * (1 / 2 ^ 127 + surplus tape)`
   via the amortized potential
   `pot tape B st = B * (1 / 2 ^ 127 + surplus tape) + (|d4Pending| + |skPrfGuesses| + |nodeGuesses|) / 2 ^ 128`.
-/

namespace ShrincsGolfCandidate.SecurityBlind

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness
  ShrincsGolfCandidate.SecurityOccupancy ShrincsGolfCandidate.SecurityContradiction
  ShrincsGolfCandidate.SecurityPreplant ShrincsGolfCandidate.SecurityHypertree
  ShrincsGolfCandidate.SecurityTape

/-! ### 1. `NodeSpec`, Eager vs Lazy Execution, and Abstract Presampling -/

/-- Oracle specification for lazy sampling of `hn : NodeTable = NodeAddr → Node`. -/
abbrev NodeSpec : OracleSpec NodeAddr := NodeAddr →ₒ Node

/-- Lift a `unifSpec` query into `unifSpec + NodeSpec`. -/
def unifNodeQuery (u : unifSpec.Domain) :
    OracleComp (unifSpec + NodeSpec) (unifSpec.Range u) :=
  liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u))

/-- Query `NodeSpec` at `na : NodeAddr`. -/
def nodeQuery (na : NodeAddr) : OracleComp (unifSpec + NodeSpec) Node :=
  liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na))

/-- Eager execution of `OracleComp (unifSpec + NodeSpec)` using a pre-sampled `hn : NodeTable`. -/
def runNodeEager {α : Type} (hn : NodeTable)
    (oa : OracleComp (unifSpec + NodeSpec) α) : ProbComp α :=
  (simulateQ (unifFwdImpl NodeSpec + NodeSpec.randomOracle) oa).run' (fun na => some (hn na))

/-- Lazy execution of `OracleComp (unifSpec + NodeSpec)` starting from cache `nc`. -/
def runNodeLazy {α : Type} (nc : QueryCache NodeSpec)
    (oa : OracleComp (unifSpec + NodeSpec) α) : ProbComp α :=
  (simulateQ (unifFwdImpl NodeSpec + NodeSpec.randomOracle) oa).run' nc

theorem runNodeLazy_pure {α : Type} (nc : QueryCache NodeSpec) (x : α) :
    runNodeLazy nc (pure x) = pure x := by
  unfold runNodeLazy
  change Prod.fst <$> ((simulateQ (unifFwdImpl NodeSpec + NodeSpec.randomOracle) (pure x)).run nc) = _
  simp

theorem runNodeLazy_unif {α : Type} (nc : QueryCache NodeSpec) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → OracleComp (unifSpec + NodeSpec) α) :
    runNodeLazy nc (unifNodeQuery u >>= cont) =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
        runNodeLazy nc (cont r) := by
  unfold runNodeLazy unifNodeQuery
  change Prod.fst <$>
    ((simulateQ (unifFwdImpl NodeSpec + NodeSpec.randomOracle)
      (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u)) >>= cont)).run nc) = _
  rw [simulateQ_bind, StateT.run_bind, simulateQ_query]
  dsimp only [OracleSpec.query]
  rw [id_map, QueryImpl.add_apply_inl]
  change Prod.fst <$>
    (((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r => pure (r, nc)) >>= _) = _
  simp only [StateT.run', map_eq_bind_pure_comp, bind_assoc, pure_bind]
  rfl

theorem runNodeLazy_node {α : Type} (nc : QueryCache NodeSpec) (na : NodeAddr)
    (cont : Node → OracleComp (unifSpec + NodeSpec) α) :
    runNodeLazy nc (nodeQuery na >>= cont) =
      match nc na with
      | some u => runNodeLazy nc (cont u)
      | none => ($ᵗ Node : ProbComp Node) >>= fun u =>
          runNodeLazy (nc.cacheQuery na u) (cont u) := by
  unfold runNodeLazy nodeQuery
  change Prod.fst <$>
    ((simulateQ (unifFwdImpl NodeSpec + NodeSpec.randomOracle)
      (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na)) >>= cont)).run nc) = _
  rw [simulateQ_bind, StateT.run_bind, simulateQ_query]
  dsimp only [OracleSpec.query]
  rw [id_map, QueryImpl.add_apply_inr, randomOracle.run_eq]
  cases hc : nc na with
  | some u => simp only [pure_bind]; rfl
  | none => simp only [bind_assoc, pure_bind, map_bind]; rfl

theorem runNodeEager_pure {α : Type} (hn : NodeTable) (x : α) :
    runNodeEager hn (pure x) = pure x :=
  runNodeLazy_pure (fun na => some (hn na)) x

theorem runNodeEager_unif {α : Type} (hn : NodeTable) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → OracleComp (unifSpec + NodeSpec) α) :
    runNodeEager hn (unifNodeQuery u >>= cont) =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
        runNodeEager hn (cont r) :=
  runNodeLazy_unif (fun na => some (hn na)) u cont

theorem runNodeEager_node {α : Type} (hn : NodeTable) (na : NodeAddr)
    (cont : Node → OracleComp (unifSpec + NodeSpec) α) :
    runNodeEager hn (nodeQuery na >>= cont) = runNodeEager hn (cont (hn na)) := by
  exact runNodeLazy_node (fun na => some (hn na)) na cont

/-- Abstract presampling over all coordinates of a finite function oracle `α →ₒ β`. -/
private theorem sameDist_presample_all {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [SampleableType β] [SampleableType (α → β)]
    (hαβ : ∀ f : α → β, Pr[= f | ($ᵗ (α → β) : ProbComp (α → β))] = (Fintype.card (α → β) : ENNReal)⁻¹)
    (hβ : ∀ x : β, Pr[= x | ($ᵗ β : ProbComp β)] = (Fintype.card β : ENNReal)⁻¹)
    (oa : OracleComp (unifSpec + (α →ₒ β)) γ) :
    SameDist
      (($ᵗ (α → β) : ProbComp (α → β)) >>= fun f =>
        (simulateQ (unifFwdImpl (α →ₒ β) + (α →ₒ β).randomOracle) oa).run' (fun a => some (f a)))
      ((simulateQ (unifFwdImpl (α →ₒ β) + (α →ₒ β).randomOracle) oa).run' ∅) := by
  let cacheOf (S : Finset α) (f : α → β) : (α →ₒ β).QueryCache :=
    fun a => if a ∈ S then some (f a) else none
  have hS : ∀ S : Finset α,
      SameDist
        (($ᵗ (α → β) : ProbComp (α → β)) >>= fun f =>
          (simulateQ (unifFwdImpl (α →ₒ β) + (α →ₒ β).randomOracle) oa).run' (cacheOf S f))
        ((simulateQ (unifFwdImpl (α →ₒ β) + (α →ₒ β).randomOracle) oa).run' ∅) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : ∀ f : α → β, cacheOf ∅ f = (∅ : (α →ₒ β).QueryCache) := fun _ => by
        funext a; simp [cacheOf]
      simp_rw [hemp]
      exact SameDist.bind_const ($ᵗ (α → β)) _
    | @insert q S' hq ih =>
      refine ((sameDist_update_fun hαβ hβ q).symm.bind_left _).trans ?_
      simp only [bind_assoc, pure_bind]
      have hupd : ∀ (f : α → β) (v : β),
          cacheOf (insert q S') (Function.update f q v) = (cacheOf S' f).cacheQuery q v := by
        intro f v; funext a
        by_cases ha : a = q
        · subst ha; simp [cacheOf, QueryCache.cacheQuery]
        · simp [cacheOf, QueryCache.cacheQuery, ha]
      simp_rw [hupd]
      refine (SameDist.bind_right ($ᵗ (α → β)) fun f => ?_).trans ih
      have hnone : cacheOf S' f q = none := by simp [cacheOf, hq]
      exact presample_query_cache oa q (cacheOf S' f) hnone
  have huniv : ∀ f : α → β, cacheOf Finset.univ f = (fun a => some (f a)) := fun _ => by
    funext a; simp [cacheOf]
  simpa only [huniv] using hS Finset.univ

/-- Eager `hn ← $ᵗ NodeTable` and lazy `NodeSpec.randomOracle` have identical distributions. -/
theorem sameDist_runNodeEager_eq_lazy {α : Type}
    (oa : OracleComp (unifSpec + NodeSpec) α) :
    SameDist
      (($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn => runNodeEager hn oa)
      (runNodeLazy ∅ oa) :=
  sameDist_presample_all
    (probOutput_uniformSample NodeTable) (probOutput_uniformSample Node) oa

/-! ### 2. Public Query Classification & `BlindState` -/

/-- Exact classification of a hash query `q` given only the public table `hp : PubTable`. -/
inductive BlindQueryKind where
  | skPrf (cand : Node)
  | dom3
  | dom4 (mHash : BitVec 256) (r : Node)
  | pubHon (ans : BitVec 256)
  | pubOther (tgt : Option Node)
  | dom6 (fa : ForsLeafAddr) (cand : Node) (ans : BitVec 256)
  | dom9 (wc : WotsChainAddr) (step : Fin (wotsMaxDigit wc.2.val)) (cand : Node)
  | other

/-- Classify any query `q : Query` using only `hp : PubTable` (never touching `sk` or `hn`). -/
def classifyQuery (hp : PubTable) (q : Query) : BlindQueryKind :=
  match extractSkPrf q with
  | some cand => .skPrf cand
  | none =>
    if queryDomain q = 3 then .dom3
    else if queryDomain q = 4 then
      let p := extractDom4 q
      .dom4 p.1 p.2
    else
      match queryAddr q with
      | none => .other
      | some (.dom5 l tree leaf) =>
        if hl : l < HT_LAYERS then
          if ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) then
            if hlf : leaf < 2 ^ layerHp l then
              let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
              let c := hdrF3 (queryWord q 0)
              if hc : c < WOTS_MAX_CTR ∧ c ≤ winCtr hp htl ∧
                  q = qWotsDigest l tree leaf c (pubChildRoot hp htl) then
                .pubHon (hp (.dom5 (htl, ⟨c, hc.1⟩)))
              else
                .pubOther ((pubGrindWots hp htl).map Prod.snd)
            else .other
          else .other
        else .other
      | some (.dom6 tree0 leaf0 t idx) =>
        if ht : tree0 < 2 ^ (HT_HEIGHT - 9) then
          if hlf : leaf0 < 512 then
            if hft : t < FORS_TREES then
              if hidx : idx < 2 ^ FORS_HEIGHT then
                let fa : ForsLeafAddr := ((⟨tree0, ht⟩, ⟨leaf0, hlf⟩), ⟨t, hft⟩, ⟨idx, hidx⟩)
                .dom6 fa (extractNode23 q) (hp (.dom6 fa))
              else .other
            else .other
          else .other
        else .other
      | some (.dom7 tree0 leaf0 t h idx) =>
        if ht : tree0 < 2 ^ (HT_HEIGHT - 9) then
          if hlf : leaf0 < 512 then
            if hft : t < FORS_TREES then
              if hh1 : 1 ≤ h then
                if hh2 : h ≤ FORS_HEIGHT then
                  if hidx : idx < 2 ^ (FORS_HEIGHT - h) then
                    let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
                    let t' : Fin FORS_TREES := ⟨t, hft⟩
                    let h' : Fin FORS_HEIGHT := ⟨h - 1, by omega⟩
                    let idx' : Fin (2 ^ (FORS_HEIGHT - 1 - h'.val)) :=
                      ⟨idx, by
                        have heq : FORS_HEIGHT - 1 - h'.val = FORS_HEIGHT - h := by dsimp [h']; omega
                        rwa [heq]⟩
                    have h0 : 2 * idx < 2 ^ (FORS_HEIGHT - h'.val) := by
                      have hexp : FORS_HEIGHT - h'.val = (FORS_HEIGHT - h) + 1 := by dsimp [h']; omega
                      rw [hexp, Nat.pow_succ]; omega
                    have h1 : 2 * idx + 1 < 2 ^ (FORS_HEIGHT - h'.val) := by
                      have hexp : FORS_HEIGHT - h'.val = (FORS_HEIGHT - h) + 1 := by dsimp [h']; omega
                      rw [hexp, Nat.pow_succ]; omega
                    let qh := qForsNode tree0 leaf0 t h idx
                      (pubForsNodeVal hp pos0 t' h'.val (by dsimp [h']; omega) (2 * idx) h0)
                      (pubForsNodeVal hp pos0 t' h'.val (by dsimp [h']; omega) (2 * idx + 1) h1)
                    let ans := hp (.dom7 (pos0, t', ⟨h', idx'⟩))
                    if q = qh then .pubHon ans
                    else .pubOther (some (hashLoNode ans))
                  else .other
                else .other
              else .other
            else .other
          else .other
        else .other
      | some (.dom8 tree0 leaf0) =>
        if ht : tree0 < 2 ^ (HT_HEIGHT - 9) then
          if hlf : leaf0 < 512 then
            let pos0 : ForsPos := (⟨tree0, ht⟩, ⟨leaf0, hlf⟩)
            let qh := qForsCompress tree0 leaf0 fun t =>
              pubForsNodeVal hp pos0 t FORS_HEIGHT le_rfl 0 (by simp)
            let ans := hp (.dom8 pos0)
            if q = qh then .pubHon ans
            else .pubOther (some (hashLoNode ans))
          else .other
        else .other
      | some (.dom9 l tree leaf j step) =>
        if hl : l < HT_LAYERS then
          if ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) then
            if hlf : leaf < 2 ^ layerHp l then
              if hj : j < WOTS_LEN then
                if hstep : step < wotsMaxDigit j then
                  let wc : WotsChainAddr := (⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩, ⟨j, hj⟩)
                  .dom9 wc ⟨step, hstep⟩ (extractNode23 q)
                else .other
              else .other
            else .other
          else .other
        else .other
      | some (.dom10 l tree leaf) =>
        if hl : l < HT_LAYERS then
          if ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) then
            if hlf : leaf < 2 ^ layerHp l then
              let htl : HtLeafAddr := ⟨⟨l, hl⟩, ⟨tree, ht⟩, ⟨leaf, hlf⟩⟩
              let qh := qWotsCompress l tree leaf fun j =>
                hashLoNode (hp (.dom9End (htl, j)))
              let ans := hp (.dom10 htl)
              if q = qh then .pubHon ans
              else .pubOther (some (hashLoNode ans))
            else .other
          else .other
        else .other
      | some (.dom11 l tree h idx) =>
        if hl : l < HT_LAYERS then
          if ht : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) then
            if hh1 : 1 ≤ h then
              if hh2 : h ≤ layerHp l then
                if hidx : idx < 2 ^ (layerHp l - h) then
                  let l' : Fin HT_LAYERS := ⟨l, hl⟩
                  let tree' : Fin (2 ^ (HT_HEIGHT - layerShift l - layerHp l)) := ⟨tree, ht⟩
                  let h' : Fin (layerHp l) := ⟨h - 1, by omega⟩
                  let idx' : Fin (2 ^ (layerHp l - 1 - h'.val)) :=
                    ⟨idx, by
                      have heq : layerHp l - 1 - h'.val = layerHp l - h := by dsimp [h']; omega
                      rwa [heq]⟩
                  have h0 : 2 * idx < 2 ^ (layerHp l - h'.val) := by
                    have hval : h'.val = h - 1 := rfl
                    have hexp : layerHp l - h'.val = (layerHp l - h) + 1 := by rw [hval]; omega
                    rw [hexp, Nat.pow_succ']; omega
                  have h1 : 2 * idx + 1 < 2 ^ (layerHp l - h'.val) := by
                    have hval : h'.val = h - 1 := rfl
                    have hexp : layerHp l - h'.val = (layerHp l - h) + 1 := by rw [hval]; omega
                    rw [hexp, Nat.pow_succ']; omega
                  let qh := qXmssNode l tree h idx
                    (pubXmssNodeVal hp l' tree' h'.val (by dsimp [l', h']; omega) (2 * idx) h0)
                    (pubXmssNodeVal hp l' tree' h'.val (by dsimp [l', h']; omega) (2 * idx + 1) h1)
                  let ans := hp (.dom11 ⟨l', tree', h', idx'⟩)
                  if q = qh then .pubHon ans
                  else .pubOther (some (hashLoNode ans))
                else .other
              else .other
            else .other
          else .other
        else .other

/-- State maintained by the secret-blind simulator `blindGame`. -/
structure BlindState where
  c : QueryCache HashSpec
  nc : QueryCache NodeSpec
  rMap : Message → Option Node
  dom3Vals : Finset (BitVec 256)
  usedMHashes : Finset (BitVec 256)
  d4Pending : Finset (BitVec 256 × Node)
  skPrfGuesses : Finset Node
  nodeGuesses : Finset (NodeAddr × Node)

/-- Initial empty blind state. -/
def BlindState.empty : BlindState where
  c := ∅
  nc := ∅
  rMap := fun _ => none
  dom3Vals := ∅
  usedMHashes := ∅
  d4Pending := ∅
  skPrfGuesses := ∅
  nodeGuesses := ∅

/-- Sample a uniform `BitVec 256` inside `OracleComp (unifSpec + NodeSpec)`. -/
def sampleBV256 : OracleComp (unifSpec + NodeSpec) (BitVec 256) :=
  (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) : OracleComp (unifSpec + NodeSpec) (BitVec 256))

/-- Lazily reveal `na : NodeAddr`, aborting (`pure none`) if `(na, u) ∈ st.nodeGuesses`. -/
def getNode (na : NodeAddr) (st : BlindState)
    (k : Node → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  match st.nc na with
  | some u => k u st
  | none =>
    nodeQuery na >>= fun u =>
      if (na, u) ∈ st.nodeGuesses then pure none
      else
        let st' := { st with
          nc := st.nc.cacheQuery na u
          nodeGuesses := st.nodeGuesses.filter (fun p => p.1 ≠ na) }
        k u st'

open Classical in
/-- Handle one hash query `q` in the blind simulator. Assumes budget was already decremented. -/
noncomputable def blindQueryStep (hp : PubTable) (tape : Tape) (q : Query) (st : BlindState)
    (k : BitVec 256 → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  match st.c q with
  | some v => k v st
  | none =>
    match classifyQuery hp q with
    | .skPrf cand =>
      sampleBV256 >>= fun v =>
        k v { st with
          c := st.c.cacheQuery q v
          skPrfGuesses := insert cand st.skPrfGuesses }
    | .dom3 =>
      sampleBV256 >>= fun v =>
        if v ∈ st.dom3Vals then pure none
        else k v { st with
          c := st.c.cacheQuery q v
          dom3Vals := insert v st.dom3Vals }
    | .dom4 mH r =>
      let d4' := if mH ∈ st.usedMHashes then st.d4Pending else insert (mH, r) st.d4Pending
      sampleBV256 >>= fun v =>
        if tapeCovers tape v then pure none
        else k v { st with
          c := st.c.cacheQuery q v
          d4Pending := d4' }
    | .pubHon ans =>
      k ans { st with c := st.c.cacheQuery q ans }
    | .pubOther tgt =>
      sampleBV256 >>= fun v =>
        match tgt with
        | some t =>
          if hashLoNode v = t then pure none
          else k v { st with c := st.c.cacheQuery q v }
        | none => k v { st with c := st.c.cacheQuery q v }
    | .dom6 fa cand ans =>
      match st.nc (.forsSk fa) with
      | some u =>
        if q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val u then
          k ans { st with c := st.c.cacheQuery q ans }
        else
          sampleBV256 >>= fun v =>
            if hashLoNode v = hashLoNode ans then pure none
            else k v { st with c := st.c.cacheQuery q v }
      | none =>
        let st1 := { st with nodeGuesses := insert (NodeAddr.forsSk fa, cand) st.nodeGuesses }
        sampleBV256 >>= fun v =>
          if hashLoNode v = hashLoNode ans then pure none
          else k v { st1 with c := st1.c.cacheQuery q v }
    | .dom9 wc step cand =>
      let na := NodeAddr.wotsVal ⟨wc, step⟩
      let handleMismatch (st1 : BlindState) : OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
        sampleBV256 >>= fun v =>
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
            else k v { st1 with c := st1.c.cacheQuery q v }
      match st.nc na with
      | some u =>
        if q = qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val u then
          if hs1 : step.val + 1 < wotsMaxDigit wc.2.val then
            getNode (.wotsHi ⟨wc, ⟨step.val, by omega⟩⟩) st fun hi st1 =>
              getNode (.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) st1 fun lo st2 =>
                let ans := hi ++ lo
                k ans { st2 with c := st2.c.cacheQuery q ans }
          else
            let ans := hp (.dom9End wc)
            k ans { st with c := st.c.cacheQuery q ans }
        else
          handleMismatch st
      | none =>
        handleMismatch { st with nodeGuesses := insert (na, cand) st.nodeGuesses }
    | .other =>
      sampleBV256 >>= fun v =>
        k v { st with c := st.c.cacheQuery q v }

/-- Sequentially reveal a list of `NodeAddr`s via `getNode`, returning the resulting map via `st.nc`. -/
def revealNodes : List NodeAddr → BlindState →
    (BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)) →
    OracleComp (unifSpec + NodeSpec) (Option BlindState)
  | [], st, k => k st
  | na :: rest, st, k => getNode na st fun _ st' => revealNodes rest st' k

/-- Exact list of `NodeAddr`s read by `makeSigOpt hp hn r gCtr dig` when all 5 layers succeed. -/
def sigRevealAddrs (hp : PubTable) (dig : BitVec 256) : List NodeAddr :=
  let pos := digestPos dig
  let hpos : pos < 2 ^ HT_HEIGHT := digestPos_lt dig
  let pos0 := pos0OfPos pos hpos
  let htLeaf := htLeafOfPos pos hpos
  let forsAddrs : List NodeAddr :=
    (List.finRange FORS_TREES).map fun t =>
      NodeAddr.forsSk (pos0, t, ⟨digestForsIdx dig t.val, digestForsIdx_lt dig t.val⟩)
  let wotsAddrs : List NodeAddr :=
    (List.finRange HT_LAYERS).flatMap fun l =>
      match pubGrindWots hp (htLeaf l) with
      | none => []
      | some (_, d) =>
        (List.finRange WOTS_LEN).filterMap fun j =>
          let step := wotsDigit d j.val
          if hlt : step < wotsMaxDigit j.val then
            some (NodeAddr.wotsVal ⟨(htLeaf l, j), ⟨step, hlt⟩⟩)
          else none
  forsAddrs ++ wotsAddrs

/-- Construct `makeSigOpt` using `st.nc` (filled in by `revealNodes`). -/
def makeSigOptFromCache (hp : PubTable) (nc : QueryCache NodeSpec)
    (r : Node) (gCtr : BitVec 32) (dig : BitVec 256) : Option Sig :=
  makeSigOpt hp (fun na => (nc na).getD 0) r gCtr dig

/-- Blind version of `makeSigOpt`: reveals the needed nodes via `revealNodes` and constructs `Sig`. -/
def makeSigOptBlind (hp : PubTable) (r : Node) (gCtr : BitVec 32) (dig : BitVec 256)
    (st : BlindState)
    (k : Option (Bytes Params.sizes.signature) → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  let pos := digestPos dig
  let hpos : pos < 2 ^ HT_HEIGHT := digestPos_lt dig
  let htLeaf := htLeafOfPos pos hpos
  match pubGrindWots hp (htLeaf ⟨0, by decide⟩), pubGrindWots hp (htLeaf ⟨1, by decide⟩),
        pubGrindWots hp (htLeaf ⟨2, by decide⟩), pubGrindWots hp (htLeaf ⟨3, by decide⟩),
        pubGrindWots hp (htLeaf ⟨4, by decide⟩) with
  | some _, some _, some _, some _, some _ =>
    revealNodes (sigRevealAddrs hp dig) st fun st' =>
      k ((makeSigOptFromCache hp st'.nc r gCtr dig).map encodeSig) st'
  | _, _, _, _, _ => k none st

/-- Blind version of `runGrindPowTapeAux` (only modifies `st.c`, returns `some st` on `B = 0`). -/
def blindGrindPowAux (row : TapeRow) (r : Node) (mHash : BitVec 256) :
    Nat → Nat → Nat → BlindState →
    (Option (BitVec 32 × BitVec 256) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState)) →
    OracleComp (unifSpec + NodeSpec) (Option BlindState)
  | 0, _, B, st, k => k none B st
  | rem + 1, ctr, B, st, k =>
    match B with
    | 0 => pure (some st)
    | B' + 1 =>
      let q := qMsgDigest ctr r mHash
      match st.c q with
      | some v =>
        if powOk v then k (some (BitVec.ofNat 32 ctr, v)) B' st
        else blindGrindPowAux row r mHash rem (ctr + 1) B' st k
      | none =>
        sampleBV256 >>= fun v =>
          let v' := if powOk v then patchRow v row else v
          let st' := { st with c := st.c.cacheQuery q v' }
          if powOk v' then k (some (BitVec.ofNat 32 ctr, v')) B' st'
          else blindGrindPowAux row r mHash rem (ctr + 1) B' st' k

/-- Continuation wrapper for `blindFastSign`. -/
def wrapBlindSignCont (hp : PubTable) (r : Node)
    (k : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    Option (BitVec 32 × BitVec 256) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  fun gp B3 st3 =>
    match gp with
    | none => k none B3 st3
    | some (gCtr, dig) => makeSigOptBlind hp r gCtr dig st3 fun res st4 => k res B3 st4

/-- Blind version of `runFastSignTape`. -/
def blindFastSign (hp : PubTable) (row : TapeRow) (msg : Message)
    (B : Nat) (st : BlindState)
    (k : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  match B with
  | 0 => pure (some st)
  | B1 + 1 =>
    match st.rMap msg with
    | some r =>
      match B1 with
      | 0 => pure (some st)
      | B2 + 1 =>
        match st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          blindGrindPowAux row r mHash POW_MAX_CTR 0 B2 st (wrapBlindSignCont hp r k)
        | none =>
          sampleBV256 >>= fun mHash =>
            if mHash ∈ st.dom3Vals then pure none
            else
              blindGrindPowAux row r mHash POW_MAX_CTR 0 B2
                { st with
                  c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
                  dom3Vals := insert mHash st.dom3Vals
                  usedMHashes := insert mHash st.usedMHashes }
                (wrapBlindSignCont hp r k)
    | none =>
      match B1 with
      | 0 => pure (some st)
      | B2 + 1 =>
        sampleBV256 >>= fun v0 =>
          match st.c (qPrehash (pubPk hp) msg) with
          | some mHash =>
            if (mHash, hashLoNode v0) ∈ st.d4Pending then pure none
            else
              blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                { st with
                  rMap := Function.update st.rMap msg (some (hashLoNode v0))
                  d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
                  usedMHashes := insert mHash st.usedMHashes }
                (wrapBlindSignCont hp (hashLoNode v0) k)
          | none =>
            sampleBV256 >>= fun mHash =>
              if mHash ∈ st.dom3Vals then pure none
              else if (mHash, hashLoNode v0) ∈ st.d4Pending then pure none
              else
                blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                  { st with
                    c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
                    rMap := Function.update st.rMap msg (some (hashLoNode v0))
                    dom3Vals := insert mHash st.dom3Vals
                    d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
                    usedMHashes := insert mHash st.usedMHashes }
                  (wrapBlindSignCont hp (hashLoNode v0) k)

/-- Blind interpreter for any `OracleComp HashSpec α` (used for `verifySpec`). -/
noncomputable def blindHashComp {α : Type} (hp : PubTable) (tape : Tape) :
    OracleComp HashSpec α → Nat → BlindState →
    (α → Nat → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)) →
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  OracleComp.construct
    (fun a B st k => k a B st)
    (fun h _ ih B st k =>
      match B with
      | 0 => pure (some st)
      | B' + 1 => blindQueryStep hp tape h st fun v st' => ih v B' st' k)

/-- Blind interpreter for an adversary `oa` (mirroring `runTapeAdv`). -/
noncomputable def blindAdv (hp : PubTable) (tape : Tape) :
    OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)) →
    Nat → Nat → BlindState → SigningLog Params.sizes →
    (Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState)) →
    OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  OracleComp.construct
    (fun final _slot B st log post => post final log B st)
    (fun q _ ih slot B st log post =>
      match q with
      | Sum.inl (Sum.inl u) =>
        unifNodeQuery u >>= fun r => ih r slot B st log post
      | Sum.inl (Sum.inr h) =>
        match B with
        | 0 => pure (some st)
        | B' + 1 => blindQueryStep hp tape h st fun v st' => ih v slot B' st' log post
      | Sum.inr msg =>
        let row := if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow
        blindFastSign hp row msg B st fun res B' st' =>
          ih res (slot + 1) B' st'
            (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post)

/-- Check whether any `(na, y) ∈ gs` matches `nodeQuery na` for `na ∈ addrs`. -/
def checkNodeAddrs (gs : Finset (NodeAddr × Node)) :
    List NodeAddr → OracleComp (unifSpec + NodeSpec) Bool
  | [] => pure false
  | na :: rest =>
    nodeQuery na >>= fun u =>
      if (na, u) ∈ gs then pure true else checkNodeAddrs gs rest

/-- Blind body for the entire security experiment (independent of `sk` and `hn`). -/
noncomputable def blindGameBody (hp : PubTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) : OracleComp (unifSpec + NodeSpec) (Option BlindState) :=
  blindAdv hp tape oa 0 B BlindState.empty [] fun final log B' st =>
    match final with
    | none => pure (some st)
    | some forgery =>
      if log.WithinLifetime ∧ ¬ log.Contains forgery.message forgery.signature then
        blindHashComp hp tape
          (verifySpec forgery.message (pubPk hp) (decodeSig forgery.signature))
          B' st (fun _ _ stEnd => pure (some stEnd))
      else
        pure (some st)

/-- Final secret-guess check with fixed `sk` (for `blindGameEager`). -/
noncomputable def finalCheckWith (sk : SecretKey) (res : Option BlindState) :
    OracleComp (unifSpec + NodeSpec) Bool :=
  match res with
  | none => pure true
  | some st =>
    if hashHiNode sk ∈ st.skPrfGuesses then pure true
    else checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList

/-- Final secret-guess check sampling `sk ← $ᵗ SecretKey` (for `blindGameLazy`). -/
noncomputable def finalCheckLazy (res : Option BlindState) :
    OracleComp (unifSpec + NodeSpec) Bool :=
  match res with
  | none => pure true
  | some st =>
    (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
      fun sk =>
        if hashHiNode sk ∈ st.skPrfGuesses then pure true
        else checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList

/-- Eager blind game (fixed `sk, hp, hn, tape`). -/
noncomputable def blindGameEager (sk : SecretKey) (hp : PubTable) (hn : NodeTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) : ProbComp Bool :=
  runNodeEager hn (blindGameBody hp tape oa B >>= finalCheckWith sk)

/-- Lazy blind game (fixed `hp, tape`; `sk` and `hn` sampled lazily). -/
noncomputable def blindGameLazy (hp : PubTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) : ProbComp Bool :=
  runNodeLazy ∅ (blindGameBody hp tape oa B >>= finalCheckLazy)

private theorem prob_runNodeLazy_liftUnif {α β : Type} (nc : QueryCache NodeSpec)
    (p : ProbComp α) (k : α → OracleComp (unifSpec + NodeSpec) β) :
    runNodeLazy nc ((liftM p : OracleComp (unifSpec + NodeSpec) α) >>= k) =
      p >>= fun x => runNodeLazy nc (k x) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [pure_bind]
  | query_bind u cont ih =>
    rw [liftM_bind, bind_assoc]
    change runNodeLazy nc (unifNodeQuery u >>= fun r => (liftM (cont r) : OracleComp _ _) >>= k) = _
    rw [runNodeLazy_unif, bind_assoc]
    exact bind_congr fun r => ih r

/-- Helper: pulling `sk ← $ᵗ SecretKey` past `runNodeEager hn body` preserves `SameDist`. -/
private theorem pull_sk_runNodeEager (hn : NodeTable)
    {α : Type} (body : OracleComp (unifSpec + NodeSpec) α)
    (k : SecretKey → α → OracleComp (unifSpec + NodeSpec) Bool) :
    SameDist
      (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => runNodeEager hn (body >>= k sk))
      (runNodeEager hn (body >>= fun a =>
        (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
          fun sk => k sk a)) := by
  induction body using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    have hlift : runNodeEager hn
        ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
          fun sk => k sk a) =
        ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => runNodeEager hn (k sk a) :=
      prob_runNodeLazy_liftUnif (fun na => some (hn na)) ($ᵗ SecretKey) (fun sk => k sk a)
    rw [hlift]; exact SameDist.refl _
  | query_bind q cont ih =>
    cases q with
    | inl u =>
      have h1 : ∀ sk, (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u)) >>= cont) >>= k sk =
          unifNodeQuery u >>= fun r => cont r >>= k sk := fun _ => bind_assoc _ _ _
      have h2 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u)) >>= cont) >>=
            (fun a => (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
              fun sk => k sk a) =
          unifNodeQuery u >>= fun r => cont r >>= fun a =>
            (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
              fun sk => k sk a := bind_assoc _ _ _
      simp_rw [h1, runNodeEager_unif]
      rw [h2, runNodeEager_unif]
      refine (SameDist.bind_comm ($ᵗ SecretKey) _ _).trans ?_
      exact SameDist.bind_right _ fun r => ih r
    | inr na =>
      have h1 : ∀ sk, (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na)) >>= cont) >>= k sk =
          nodeQuery na >>= fun r => cont r >>= k sk := fun _ => bind_assoc _ _ _
      have h2 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na)) >>= cont) >>=
            (fun a => (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
              fun sk => k sk a) =
          nodeQuery na >>= fun r => cont r >>= fun a =>
            (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
              fun sk => k sk a := bind_assoc _ _ _
      simp_rw [h1, runNodeEager_node]
      rw [h2, runNodeEager_node]
      exact ih (hn na)

private theorem runNodeEager_bind_sameDist (hn : NodeTable) {α β : Type}
    (body : OracleComp (unifSpec + NodeSpec) α)
    (k1 k2 : α → OracleComp (unifSpec + NodeSpec) β)
    (hk : ∀ a, SameDist (runNodeEager hn (k1 a)) (runNodeEager hn (k2 a))) :
    SameDist (runNodeEager hn (body >>= k1)) (runNodeEager hn (body >>= k2)) := by
  induction body using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]; exact hk a
  | query_bind q cont ih =>
    cases q with
    | inl u =>
      have h1 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u)) >>= cont) >>= k1 =
          unifNodeQuery u >>= fun r => cont r >>= k1 := bind_assoc _ _ _
      have h2 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inl u)) >>= cont) >>= k2 =
          unifNodeQuery u >>= fun r => cont r >>= k2 := bind_assoc _ _ _
      rw [h1, h2, runNodeEager_unif, runNodeEager_unif]
      exact SameDist.bind_right _ fun r => ih r
    | inr na =>
      have h1 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na)) >>= cont) >>= k1 =
          nodeQuery na >>= fun r => cont r >>= k1 := bind_assoc _ _ _
      have h2 : (liftM (OracleSpec.query (spec := unifSpec + NodeSpec) (Sum.inr na)) >>= cont) >>= k2 =
          nodeQuery na >>= fun r => cont r >>= k2 := bind_assoc _ _ _
      rw [h1, h2, runNodeEager_node, runNodeEager_node]
      exact ih (hn na)

/-- Exact `SameDist` equivalence between `blindGameEager` (averaged over `sk, hn`) and `blindGameLazy`. -/
theorem sameDist_blindGameEager_eq_lazy (hp : PubTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) :
    SameDist
      (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
        ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
          blindGameEager sk hp hn tape oa B)
      (blindGameLazy hp tape oa B) := by
  unfold blindGameEager blindGameLazy
  refine (SameDist.bind_comm ($ᵗ SecretKey) ($ᵗ NodeTable) _).trans ?_
  have h1 : SameDist
      (($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
        ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          runNodeEager hn (blindGameBody hp tape oa B >>= finalCheckWith sk))
      (($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
        runNodeEager hn (blindGameBody hp tape oa B >>= finalCheckLazy)) := by
    refine SameDist.bind_right _ fun hn => ?_
    refine (pull_sk_runNodeEager hn (blindGameBody hp tape oa B) finalCheckWith).trans ?_
    refine runNodeEager_bind_sameDist hn (blindGameBody hp tape oa B) _ _ fun res => ?_
    cases res with
    | none =>
      have hlift : runNodeEager hn
          ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp (unifSpec + NodeSpec) SecretKey) >>=
            fun sk => finalCheckWith sk none) =
          ($ᵗ SecretKey : ProbComp SecretKey) >>= fun _ => pure true := by
        have hlift_unif : ∀ {β : Type} (p : ProbComp β) (k : β → OracleComp (unifSpec + NodeSpec) Bool),
            runNodeEager hn ((liftM p : OracleComp (unifSpec + NodeSpec) β) >>= k) =
              p >>= fun x => runNodeEager hn (k x) := by
          intro β p k
          induction p using OracleComp.inductionOn with
          | pure x => simp [pure_bind]
          | query_bind u cont ih =>
            rw [liftM_bind, bind_assoc]
            change runNodeEager hn (unifNodeQuery u >>= fun r => (liftM (cont r) : OracleComp _ _) >>= k) = _
            rw [runNodeEager_unif, bind_assoc]
            exact bind_congr fun r => ih r
        rw [hlift_unif]
        exact bind_congr fun _ => runNodeEager_pure hn true
      rw [hlift, finalCheckLazy, runNodeEager_pure]
      exact SameDist.bind_const ($ᵗ SecretKey) (pure true)
    | some st => exact SameDist.refl _
  exact h1.trans (sameDist_runNodeEager_eq_lazy _)

/-! ### 3. Elementary Uniform Probability Lemmas -/

private theorem prob_runNodeLazy_sampleBV256 {α : Type} (nc : QueryCache NodeSpec)
    (k : BitVec 256 → OracleComp (unifSpec + NodeSpec) α) :
    runNodeLazy nc (sampleBV256 >>= k) =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => runNodeLazy nc (k v) :=
  prob_runNodeLazy_liftUnif nc ($ᵗ BitVec 256) k

private theorem runNodeLazy_ite_none (nc : QueryCache NodeSpec) (P : Prop) [Decidable P]
    (m : OracleComp (unifSpec + NodeSpec) (Option BlindState)) :
    runNodeLazy nc ((if P then pure none else m) >>= finalCheckLazy) =
      if P then pure true else runNodeLazy nc (m >>= finalCheckLazy) := by
  split_ifs <;> simp [finalCheckLazy, runNodeLazy_pure]

private theorem prob_bv256_bind_le (f : BitVec 256 → ProbComp Bool) (bound : BitVec 256 → ENNReal)
    (h : ∀ v, Pr[= true | f v] ≤ bound v) :
    Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= f] ≤
      (∑ v : BitVec 256, bound v) / 2 ^ 256 := by
  rw [probOutput_bind_eq_tsum, tsum_fintype]
  have hcard : (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 := by
    rw [card_bitvec 256]; norm_cast
  simp_rw [probOutput_uniformSample, hcard]
  calc ∑ v : BitVec 256, ((2 : ENNReal) ^ 256)⁻¹ * Pr[= true | f v]
      ≤ ∑ v : BitVec 256, ((2 : ENNReal) ^ 256)⁻¹ * bound v :=
        Finset.sum_le_sum fun v _ => mul_le_mul_right (h v) _
    _ = ((2 : ENNReal) ^ 256)⁻¹ * ∑ v : BitVec 256, bound v := by rw [← Finset.mul_sum]
    _ = (∑ v : BitVec 256, bound v) / 2 ^ 256 := by rw [div_eq_mul_inv, mul_comm]

private theorem prob_node_bind_le (f : Node → ProbComp Bool) (bound : Node → ENNReal)
    (h : ∀ u, Pr[= true | f u] ≤ bound u) :
    Pr[= true | ($ᵗ Node : ProbComp Node) >>= f] ≤
      (∑ u : Node, bound u) / 2 ^ 128 := by
  rw [probOutput_bind_eq_tsum, tsum_fintype]
  have hcard : (Fintype.card Node : ENNReal) = 2 ^ 128 := by
    rw [card_bitvec 128]; norm_cast
  simp_rw [probOutput_uniformSample, hcard]
  calc ∑ u : Node, ((2 : ENNReal) ^ 128)⁻¹ * Pr[= true | f u]
      ≤ ∑ u : Node, ((2 : ENNReal) ^ 128)⁻¹ * bound u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_right (h u) _
    _ = ((2 : ENNReal) ^ 128)⁻¹ * ∑ u : Node, bound u := by rw [← Finset.mul_sum]
    _ = (∑ u : Node, bound u) / 2 ^ 128 := by rw [div_eq_mul_inv, mul_comm]

private theorem tsum_probOutput_eq_one {α : Type} (ma : ProbComp α) [NeverFail ma] :
    (∑' a : α, Pr[= a | ma]) = 1 := by
  have htrue : Pr[fun _ => True | ma] = 1 := by simp
  rw [probEvent_eq_tsum_ite] at htrue
  simp only [↓reduceIte] at htrue
  exact htrue

private def bv256_split_equiv : BitVec 256 ≃ Node × Node where
  toFun v := (hashHiNode v, hashLoNode v)
  invFun p := p.1 ++ p.2
  left_inv v := hashHiNode_append_hashLoNode v
  right_inv p := Prod.ext (hashHiNode_append p.1 p.2) (hashLoNode_append p.1 p.2)

set_option linter.constructorNameAsVariable false in
private theorem card_filter_hashLoNode_eq (tgt : Node) :
    (Finset.univ.filter fun v : BitVec 256 => hashLoNode v = tgt).card = 2 ^ 128 := by
  have h1 : (Finset.univ.filter fun v : BitVec 256 => hashLoNode v = tgt).card =
      (Finset.univ.filter fun p : Node × Node => p.2 = tgt).card := by
    refine Finset.card_bij (fun v _ => bv256_split_equiv v) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro a _ b _ h; exact bv256_split_equiv.injective h
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨bv256_split_equiv.symm p, ?_, bv256_split_equiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bv256_split_equiv,
        Equiv.coe_fn_symm_mk, hashLoNode_append, hp]
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Node × Node => p.2 = tgt).card = Fintype.card Node := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.trans hb.symm)
    · intro hi _; exact ⟨(hi, tgt), by simp, rfl⟩
  rw [h2, card_bitvec 128]

set_option linter.constructorNameAsVariable false in
private theorem card_filter_hashLoNode_mem (S : Finset Node) :
    (Finset.univ.filter fun v : BitVec 256 => hashLoNode v ∈ S).card = S.card * 2 ^ 128 := by
  have h1 : (Finset.univ.filter fun v : BitVec 256 => hashLoNode v ∈ S).card =
      (Finset.univ.filter fun p : Node × Node => p.2 ∈ S).card := by
    refine Finset.card_bij (fun v _ => bv256_split_equiv v) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
    · intro a _ b _ h; exact bv256_split_equiv.injective h
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨bv256_split_equiv.symm p, ?_, bv256_split_equiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bv256_split_equiv,
        Equiv.coe_fn_symm_mk, hashLoNode_append, hp]
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Node × Node => p.2 ∈ S) = (Finset.univ : Finset Node) ×ˢ S := by
    ext p; simp
  rw [h2, Finset.card_product, Finset.card_univ, card_bitvec 128, mul_comm]

set_option linter.constructorNameAsVariable false in
private theorem card_filter_hashHiNode_mem (S : Finset Node) :
    (Finset.univ.filter fun v : BitVec 256 => hashHiNode v ∈ S).card = S.card * 2 ^ 128 := by
  have h1 : (Finset.univ.filter fun v : BitVec 256 => hashHiNode v ∈ S).card =
      (Finset.univ.filter fun p : Node × Node => p.1 ∈ S).card := by
    refine Finset.card_bij (fun v _ => bv256_split_equiv v) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
    · intro a _ b _ h; exact bv256_split_equiv.injective h
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨bv256_split_equiv.symm p, ?_, bv256_split_equiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bv256_split_equiv,
        Equiv.coe_fn_symm_mk, hashHiNode_append, hp]
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Node × Node => p.1 ∈ S) = S ×ˢ (Finset.univ : Finset Node) := by
    ext p; simp
  rw [h2, Finset.card_product, Finset.card_univ, card_bitvec 128]

private theorem prob_bv256_if_le (P : BitVec 256 → Prop) [DecidablePred P]
    (f : BitVec 256 → ProbComp Bool) (c : ENNReal)
    (hf : ∀ v, ¬ P v → Pr[= true | f v] ≤ c) :
    Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
      if P v then pure true else f v] ≤
      Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] + c := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  have hle : ∀ v : BitVec 256,
      Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
        Pr[= true | if P v then pure true else f v] ≤
      (if P v then Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) +
        Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * c := by
    intro v
    by_cases hp : P v
    · simp only [hp, ↓reduceIte, probOutput_pure_self, mul_one]
      exact le_self_add
    · simp only [hp, ↓reduceIte, zero_add]
      exact mul_le_mul_right (hf v hp) _
  calc ∑' v : BitVec 256,
        Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
          Pr[= true | if P v then pure true else f v]
      ≤ ∑' v : BitVec 256,
          ((if P v then Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) +
            Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * c) := ENNReal.tsum_le_tsum hle
    _ = (∑' v : BitVec 256, if P v then Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) +
          (∑' v : BitVec 256, Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * c) :=
        ENNReal.tsum_add
    _ = (∑' v : BitVec 256, if P v then Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) + c := by
        rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]

private theorem prob_node_if_le (P : Node → Prop) [DecidablePred P]
    (f : Node → ProbComp Bool) (c : ENNReal)
    (hf : ∀ u, ¬ P u → Pr[= true | f u] ≤ c) :
    Pr[= true | ($ᵗ Node : ProbComp Node) >>= fun u =>
      if P u then pure true else f u] ≤
      Pr[P | ($ᵗ Node : ProbComp Node)] + c := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  have hle : ∀ u : Node,
      Pr[= u | ($ᵗ Node : ProbComp Node)] * Pr[= true | if P u then pure true else f u] ≤
      (if P u then Pr[= u | ($ᵗ Node : ProbComp Node)] else 0) +
        Pr[= u | ($ᵗ Node : ProbComp Node)] * c := by
    intro u
    by_cases hp : P u
    · simp only [hp, ↓reduceIte, probOutput_pure_self, mul_one]; exact le_self_add
    · simp only [hp, ↓reduceIte, zero_add]; exact mul_le_mul_right (hf u hp) _
  calc ∑' u : Node,
        Pr[= u | ($ᵗ Node : ProbComp Node)] * Pr[= true | if P u then pure true else f u]
      ≤ ∑' u : Node,
          ((if P u then Pr[= u | ($ᵗ Node : ProbComp Node)] else 0) +
            Pr[= u | ($ᵗ Node : ProbComp Node)] * c) := ENNReal.tsum_le_tsum hle
    _ = (∑' u : Node, if P u then Pr[= u | ($ᵗ Node : ProbComp Node)] else 0) +
          (∑' u : Node, Pr[= u | ($ᵗ Node : ProbComp Node)] * c) := ENNReal.tsum_add
    _ = (∑' u : Node, if P u then Pr[= u | ($ᵗ Node : ProbComp Node)] else 0) + c := by
        rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]

private theorem prob_bv256_event_eq_card (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((Finset.univ.filter P).card : ENNReal) / 2 ^ 256 := by
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hcard : (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 := by
    rw [card_bitvec 256]; norm_cast
  simp_rw [probOutput_uniformSample, hcard]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem prob_node_event_eq_card (P : Node → Prop) [DecidablePred P] :
    Pr[P | ($ᵗ Node : ProbComp Node)] = ((Finset.univ.filter P).card : ENNReal) / 2 ^ 128 := by
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hcard : (Fintype.card Node : ENNReal) = 2 ^ 128 := by
    rw [card_bitvec 128]; norm_cast
  simp_rw [probOutput_uniformSample, hcard]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem prob_hashLoNode_eq (tgt : Node) :
    Pr[fun v : BitVec 256 => hashLoNode v = tgt | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      1 / 2 ^ 128 := by
  rw [prob_bv256_event_eq_card, card_filter_hashLoNode_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 := by
    rw [← pow_add]
  have hne : (2 : ENNReal) ^ 128 ≠ 0 := by positivity
  have hnt : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), ← mul_assoc,
    ENNReal.mul_inv_cancel hne hnt, one_mul, one_div]

private theorem prob_hashHiNode_mem (S : Finset Node) :
    Pr[fun sk : SecretKey => hashHiNode sk ∈ S | ($ᵗ SecretKey : ProbComp SecretKey)] =
      (S.card : ENNReal) / 2 ^ 128 := by
  rw [prob_bv256_event_eq_card, card_filter_hashHiNode_mem, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 := by
    rw [← pow_add]
  have hne : (2 : ENNReal) ^ 128 ≠ 0 := by positivity
  have hnt : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), mul_assoc,
    ← mul_assoc ((2 : ENNReal) ^ 128), ENNReal.mul_inv_cancel hne hnt, one_mul, div_eq_mul_inv]

private theorem prob_bv256_mem (S : Finset (BitVec 256)) :
    Pr[fun v : BitVec 256 => v ∈ S | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      (S.card : ENNReal) / 2 ^ 256 := by
  rw [prob_bv256_event_eq_card]
  have h : Finset.univ.filter (fun v : BitVec 256 => v ∈ S) = S := by ext v; simp
  rw [h]

private theorem prob_d4Pending_hit (S : Finset (BitVec 256 × Node)) (mHash : BitVec 256) :
    Pr[fun v : BitVec 256 => (mHash, hashLoNode v) ∈ S | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((S.filter (fun p => p.1 = mHash)).card : ENNReal) / 2 ^ 128 := by
  let R : Finset Node := (S.filter (fun p => p.1 = mHash)).image Prod.snd
  have hiff : ∀ v : BitVec 256, (mHash, hashLoNode v) ∈ S ↔ hashLoNode v ∈ R := by
    intro v; simp only [R, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · intro h; exact ⟨mHash, hashLoNode v, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨a, b, ⟨hab, rfl⟩, hb⟩; rwa [← hb]
  have hcardR : R.card = (S.filter (fun p => p.1 = mHash)).card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) h
  rw [prob_bv256_event_eq_card]
  have hfilt : (Finset.univ.filter fun v : BitVec 256 => (mHash, hashLoNode v) ∈ S) =
      (Finset.univ.filter fun v : BitVec 256 => hashLoNode v ∈ R) := by
    ext v; simp [hiff]
  rw [hfilt, card_filter_hashLoNode_mem, hcardR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 := by rw [← pow_add]
  have hne : (2 : ENNReal) ^ 128 ≠ 0 := by positivity
  have hnt : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), mul_assoc,
    ← mul_assoc ((2 : ENNReal) ^ 128), ENNReal.mul_inv_cancel hne hnt, one_mul, div_eq_mul_inv]

private theorem prob_nodeGuesses_hit (S : Finset (NodeAddr × Node)) (na : NodeAddr) :
    Pr[fun u : Node => (na, u) ∈ S | ($ᵗ Node : ProbComp Node)] =
      ((S.filter (fun p => p.1 = na)).card : ENNReal) / 2 ^ 128 := by
  rw [prob_node_event_eq_card]
  have hcard : (Finset.univ.filter fun u : Node => (na, u) ∈ S).card =
      (S.filter (fun p => p.1 = na)).card := by
    refine Finset.card_bij (fun u _ => (na, u)) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨hu, trivial⟩
    · intro a _ b _ h; exact (Prod.mk.inj h).2
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨p.2, by simp [← hp.2, hp.1], Prod.ext hp.2.symm rfl⟩
  rw [hcard]

/-! ### 4. Amortized Potential & `prob_blindGameLazy_le` -/

/-- Per-query amortized rate for a fixed tape: `1 / 2^127 + surplus tape`. -/
noncomputable def stepRate (tape : Tape) : ENNReal :=
  1 / 2 ^ 127 + surplus tape

/-- Amortized potential function for `blindGameLazy`. -/
noncomputable def pot (tape : Tape) (B : Nat) (st : BlindState) : ENNReal :=
  (B : ENNReal) * stepRate tape +
  (st.d4Pending.card : ENNReal) / 2 ^ 128 +
  (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
  (st.nodeGuesses.card : ENNReal) / 2 ^ 128

/-- Lightweight invariant maintained by `blindGameLazy`. -/
def LazyInv (B_init B : Nat) (st : BlindState) (nc : QueryCache NodeSpec) : Prop :=
  st.nc = nc ∧ st.dom3Vals.card + B ≤ B_init ∧ ∀ p ∈ st.nodeGuesses, nc p.1 = none

private theorem inv128_add_inv128 :
    (1 : ENNReal) / 2 ^ 128 + (1 : ENNReal) / 2 ^ 128 = 1 / 2 ^ 127 := by
  rw [← ENNReal.add_div, one_add_one_eq_two]
  have hpow : (2 : ENNReal) ^ 128 = 2 * (2 : ENNReal) ^ 127 := by rw [← pow_succ']
  have hne : (2 : ENNReal) ≠ 0 := by norm_num
  have hnt : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), ← mul_assoc,
    ENNReal.mul_inv_cancel hne hnt, one_mul, one_div]

private theorem inv128_le_stepRate (tape : Tape) : (1 : ENNReal) / 2 ^ 128 ≤ stepRate tape := by
  calc (1 : ENNReal) / 2 ^ 128
      ≤ (1 : ENNReal) / 2 ^ 128 + (1 : ENNReal) / 2 ^ 128 := le_self_add
    _ = 1 / 2 ^ 127 := inv128_add_inv128
    _ ≤ stepRate tape := le_self_add

private theorem inv127_le_stepRate (tape : Tape) : (1 : ENNReal) / 2 ^ 127 ≤ stepRate tape :=
  le_self_add

private theorem dom3_prob_le_stepRate (tape : Tape) (B_init : Nat) (hBi : B_init ≤ 2 ^ 127)
    (k : Nat) (hk : k ≤ B_init) :
    (k : ENNReal) / 2 ^ 256 ≤ stepRate tape := by
  have hk' : (k : ENNReal) ≤ 2 ^ 127 := by exact_mod_cast le_trans hk hBi
  have hpow : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 127 * (2 : ENNReal) ^ 129 := by rw [← pow_add]
  have hne : (2 : ENNReal) ^ 127 ≠ 0 := by positivity
  have hnt : (2 : ENNReal) ^ 127 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc (k : ENNReal) / 2 ^ 256
      ≤ (2 : ENNReal) ^ 127 / 2 ^ 256 := ENNReal.div_le_div_right hk' _
    _ = 1 / 2 ^ 129 := by
        rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne) (Or.inl hnt), ← mul_assoc,
          ENNReal.mul_inv_cancel hne hnt, one_mul, one_div]
    _ ≤ 1 / 2 ^ 127 := by
        apply ENNReal.div_le_div_left
        exact_mod_cast (show 2 ^ 127 ≤ 2 ^ 129 by decide)
    _ ≤ stepRate tape := le_self_add

private theorem card_filter_add_eq {α : Type} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (S.filter P).card + (S.filter fun x => ¬ P x).card = S.card := by
  have hdisj : Disjoint (S.filter P) (S.filter fun x => ¬ P x) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx; by_cases hp : P x <;> [exact Or.inl ⟨hx, hp⟩; exact Or.inr ⟨hx, hp⟩]

private theorem pot_succ_eq (tape : Tape) (B : Nat) (st : BlindState) :
    pot tape (B + 1) st = stepRate tape + pot tape B st := by
  unfold pot
  push_cast
  rw [add_mul, one_mul]
  ring

private theorem pot_mono_B (tape : Tape) {B1 B2 : Nat} (hB : B1 ≤ B2) (st : BlindState) :
    pot tape B1 st ≤ pot tape B2 st := by
  unfold pot
  have h1 : (B1 : ENNReal) * stepRate tape ≤ (B2 : ENNReal) * stepRate tape :=
    mul_le_mul_left (by exact_mod_cast hB) _
  gcongr

private theorem prob_checkNodeAddrs_le (gs : Finset (NodeAddr × Node)) :
    ∀ (addrs : List NodeAddr) (nc : QueryCache NodeSpec),
      addrs.Nodup →
      (∀ a ∈ addrs, nc a = none) →
      Pr[= true | runNodeLazy nc (checkNodeAddrs gs addrs)] ≤
        ((gs.filter fun p => p.1 ∈ addrs).card : ENNReal) / 2 ^ 128 := by
  intro addrs
  induction addrs with
  | nil =>
    intro nc _ _
    simp [checkNodeAddrs, runNodeLazy_pure]
  | cons na rest ih =>
    intro nc hnd hnone
    rw [List.nodup_cons] at hnd
    have hna : nc na = none := hnone na (List.mem_cons_self)
    unfold checkNodeAddrs
    rw [runNodeLazy_node, hna]
    dsimp only
    have hsplit :
        ((gs.filter fun p => p.1 = na).card : ENNReal) / 2 ^ 128 +
        ((gs.filter fun p => p.1 ∈ rest).card : ENNReal) / 2 ^ 128 =
        ((gs.filter fun p => p.1 ∈ na :: rest).card : ENNReal) / 2 ^ 128 := by
      rw [← ENNReal.add_div]
      congr 1
      norm_cast
      have hdisj : Disjoint (gs.filter fun p => p.1 = na) (gs.filter fun p => p.1 ∈ rest) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hnd.1 (hp1.2 ▸ hp2.2)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext p; simp [Finset.mem_union, Finset.mem_filter, List.mem_cons, and_or_left]
    have hif : ∀ u : Node,
        runNodeLazy (nc.cacheQuery na u) (if (na, u) ∈ gs then pure true else checkNodeAddrs gs rest) =
        if (na, u) ∈ gs then pure true else runNodeLazy (nc.cacheQuery na u) (checkNodeAddrs gs rest) := by
      intro u; split_ifs <;> simp [runNodeLazy_pure]
    simp_rw [hif]
    refine le_trans (prob_node_if_le (fun u => (na, u) ∈ gs)
      (fun u => runNodeLazy (nc.cacheQuery na u) (checkNodeAddrs gs rest))
      (((gs.filter fun p => p.1 ∈ rest).card : ENNReal) / 2 ^ 128) ?_) ?_
    · intro u _
      refine ih (nc.cacheQuery na u) hnd.2 fun a ha => ?_
      have hne : a ≠ na := fun he => hnd.1 (he ▸ ha)
      have hnc : nc a = none := hnone a (List.mem_cons_of_mem _ ha)
      simp [QueryCache.cacheQuery, hne, hnc]
    · rw [prob_nodeGuesses_hit, hsplit]

private theorem prob_finalCheckLazy_le (tape : Tape) (B : Nat) (st : BlindState)
    (nc : QueryCache NodeSpec) (hinv : ∀ p ∈ st.nodeGuesses, nc p.1 = none) :
    Pr[= true | runNodeLazy nc (finalCheckLazy (some st))] ≤ pot tape B st := by
  unfold finalCheckLazy
  rw [prob_runNodeLazy_liftUnif]
  have hnodup : (st.nodeGuesses.image Prod.fst).toList.Nodup := Finset.nodup_toList _
  have hnone : ∀ a ∈ (st.nodeGuesses.image Prod.fst).toList, nc a = none := by
    intro a ha
    rw [Finset.mem_toList, Finset.mem_image] at ha
    rcases ha with ⟨p, hp, rfl⟩
    exact hinv p hp
  have hnode_le :
      Pr[= true | runNodeLazy nc (checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList)] ≤
        (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by
    refine le_trans (prob_checkNodeAddrs_le st.nodeGuesses _ nc hnodup hnone) ?_
    apply ENNReal.div_le_div_right
    exact_mod_cast Finset.card_filter_le _ _
  have hif : ∀ sk : SecretKey,
      runNodeLazy nc (if hashHiNode sk ∈ st.skPrfGuesses then pure true
        else checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList) =
      if hashHiNode sk ∈ st.skPrfGuesses then pure true
      else runNodeLazy nc (checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList) := by
    intro sk; split_ifs <;> simp [runNodeLazy_pure]
  simp_rw [hif]
  refine le_trans (prob_bv256_if_le (fun sk : SecretKey => hashHiNode sk ∈ st.skPrfGuesses)
    (fun _ => runNodeLazy nc (checkNodeAddrs st.nodeGuesses (st.nodeGuesses.image Prod.fst).toList))
    ((st.nodeGuesses.card : ENNReal) / 2 ^ 128) (fun _ _ => hnode_le)) ?_
  rw [prob_hashHiNode_mem]
  unfold pot
  have hle : (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128 ≤
      ((B : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128) +
      ((st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128) :=
    le_add_self
  simpa only [add_assoc] using hle

private theorem prob_getNode_le (tape : Tape) (B_init B : Nat) (na : NodeAddr)
    (st : BlindState) (nc : QueryCache NodeSpec) (hinv : LazyInv B_init B st nc)
    (k : Node → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ u st' nc', LazyInv B_init B st' nc' →
      Pr[= true | runNodeLazy nc' (k u st' >>= finalCheckLazy)] ≤ pot tape B st') :
    Pr[= true | runNodeLazy nc (getNode na st k >>= finalCheckLazy)] ≤ pot tape B st := by
  unfold getNode
  have hnc_eq : st.nc na = nc na := congrFun hinv.1 na
  rw [hnc_eq]
  cases hnc : nc na with
  | some u => exact hk u st nc hinv
  | none =>
    rw [bind_assoc, runNodeLazy_node, hnc]
    dsimp only
    let st' (u : Node) : BlindState :=
      { st with
        nc := st.nc.cacheQuery na u
        nodeGuesses := st.nodeGuesses.filter (fun p => p.1 ≠ na) }
    have hpot_split :
        ((st.nodeGuesses.filter fun p => p.1 = na).card : ENNReal) / 2 ^ 128 +
        pot tape B (st' 0) = pot tape B st := by
      unfold pot st'
      dsimp only
      have hcard := card_filter_add_eq st.nodeGuesses (fun p => p.1 = na)
      have hdiv :
          ((st.nodeGuesses.filter fun p => p.1 = na).card : ENNReal) / 2 ^ 128 +
          ((st.nodeGuesses.filter fun p => p.1 ≠ na).card : ENNReal) / 2 ^ 128 =
          (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by
        rw [← ENNReal.add_div]; congr 1; exact_mod_cast hcard
      calc ((st.nodeGuesses.filter fun p => p.1 = na).card : ENNReal) / 2 ^ 128 +
            ((B : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
              ((st.nodeGuesses.filter fun p => p.1 ≠ na).card : ENNReal) / 2 ^ 128)
          = (B : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
              (((st.nodeGuesses.filter fun p => p.1 = na).card : ENNReal) / 2 ^ 128 +
                ((st.nodeGuesses.filter fun p => p.1 ≠ na).card : ENNReal) / 2 ^ 128) := by ring
        _ = (B : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by rw [hdiv]
    simp_rw [runNodeLazy_ite_none]
    refine le_trans (prob_node_if_le (fun u => (na, u) ∈ st.nodeGuesses)
      (fun u => runNodeLazy (nc.cacheQuery na u) (k u (st' u) >>= finalCheckLazy))
      (pot tape B (st' 0)) ?_) ?_
    · intro u _
      have hinv' : LazyInv B_init B (st' u) (nc.cacheQuery na u) := by
        refine ⟨?_, hinv.2.1, ?_⟩
        · dsimp [st']; rw [hinv.1]
        · intro p hp
          simp only [st', Finset.mem_filter] at hp
          simp [QueryCache.cacheQuery, hp.2, hinv.2.2 p hp.1]
      have hpeq : pot tape B (st' u) = pot tape B (st' 0) := rfl
      rw [← hpeq]
      exact hk u (st' u) (nc.cacheQuery na u) hinv'
    · rw [prob_nodeGuesses_hit, hpot_split]

private theorem prob_revealNodes_le (tape : Tape) (B_init B : Nat) :
    ∀ (addrs : List NodeAddr) (st : BlindState) (nc : QueryCache NodeSpec),
      LazyInv B_init B st nc →
      ∀ (k : BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ st' nc', LazyInv B_init B st' nc' →
          Pr[= true | runNodeLazy nc' (k st' >>= finalCheckLazy)] ≤ pot tape B st') →
        Pr[= true | runNodeLazy nc (revealNodes addrs st k >>= finalCheckLazy)] ≤ pot tape B st := by
  intro addrs
  induction addrs with
  | nil => intro st nc hinv k hk; exact hk st nc hinv
  | cons na rest ih =>
    intro st nc hinv k hk
    exact prob_getNode_le tape B_init B na st nc hinv _ fun _ st' nc' hinv' =>
      ih st' nc' hinv' k hk

private theorem prob_makeSigOptBlind_le (hp : PubTable) (tape : Tape) (B_init B : Nat)
    (r : Node) (gCtr : BitVec 32) (dig : BitVec 256)
    (st : BlindState) (nc : QueryCache NodeSpec) (hinv : LazyInv B_init B st nc)
    (k : Option (Bytes Params.sizes.signature) → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res st' nc', LazyInv B_init B st' nc' →
      Pr[= true | runNodeLazy nc' (k res st' >>= finalCheckLazy)] ≤ pot tape B st') :
    Pr[= true | runNodeLazy nc (makeSigOptBlind hp r gCtr dig st k >>= finalCheckLazy)] ≤
      pot tape B st := by
  unfold makeSigOptBlind
  dsimp only
  split
  · exact prob_revealNodes_le tape B_init B _ st nc hinv _ fun st' nc' hinv' =>
      hk _ st' nc' hinv'
  · exact hk none st nc hinv

private theorem card_insert_le_add_one {α : Type} [DecidableEq α] (a : α) (S : Finset α) :
    ((insert a S).card : ENNReal) ≤ (S.card : ENNReal) + 1 := by
  exact_mod_cast Finset.card_insert_le a S

open Classical in
private theorem prob_blindQueryStep_le (hp : PubTable) (tape : Tape) (B_init : Nat)
    (hBi : B_init ≤ 2 ^ 127) (q : Query) (B' : Nat)
    (st : BlindState) (nc : QueryCache NodeSpec) (hinv : LazyInv B_init (B' + 1) st nc)
    (k : BitVec 256 → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ v st' nc', LazyInv B_init B' st' nc' →
      Pr[= true | runNodeLazy nc' (k v st' >>= finalCheckLazy)] ≤ pot tape B' st') :
    Pr[= true | runNodeLazy nc (blindQueryStep hp tape q st k >>= finalCheckLazy)] ≤
      pot tape (B' + 1) st := by
  have hinv_down : LazyInv B_init B' st nc := ⟨hinv.1, by have := hinv.2.1; omega, hinv.2.2⟩
  unfold blindQueryStep
  cases hcq : st.c q with
  | some v =>
    exact le_trans (hk v st nc hinv_down) (pot_mono_B tape (Nat.le_succ B') st)
  | none =>
    cases hcl : classifyQuery hp q with
    | skPrf cand =>
      rw [bind_assoc, prob_runNodeLazy_sampleBV256]
      let st' (v : BitVec 256) : BlindState :=
        { st with c := st.c.cacheQuery q v, skPrfGuesses := insert cand st.skPrfGuesses }
      have hpot' : ∀ v, pot tape B' (st' v) ≤ pot tape (B' + 1) st := by
        intro v
        rw [pot_succ_eq]
        unfold pot st'; dsimp only
        have hc : ((insert cand st.skPrfGuesses).card : ENNReal) / 2 ^ 128 ≤
            (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 := by
          rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (card_insert_le_add_one _ _) _
        have hrate := inv128_le_stepRate tape
        calc (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              ((insert cand st.skPrfGuesses).card : ENNReal) / 2 ^ 128 +
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128
            ≤ (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              ((st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) +
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by gcongr
          _ = 1 / 2 ^ 128 + ((B' : ENNReal) * stepRate tape +
              (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128) := by ring
          _ ≤ stepRate tape + _ := by gcongr
      rw [probOutput_bind_eq_tsum]
      calc ∑' v : BitVec 256,
            Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
              Pr[= true | runNodeLazy nc (k v (st' v) >>= finalCheckLazy)]
          ≤ ∑' v : BitVec 256,
            Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * pot tape (B' + 1) st := by
            refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
            exact le_trans (hk v (st' v) nc hinv_down) (hpot' v)
        _ = pot tape (B' + 1) st := by
            rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]
    | dom3 =>
      rw [bind_assoc, prob_runNodeLazy_sampleBV256]
      let st' (v : BitVec 256) : BlindState :=
        { st with c := st.c.cacheQuery q v, dom3Vals := insert v st.dom3Vals }
      simp_rw [runNodeLazy_ite_none]
      refine le_trans (prob_bv256_if_le (fun v => v ∈ st.dom3Vals)
        (fun v => runNodeLazy nc (k v (st' v) >>= finalCheckLazy))
        (pot tape B' st) ?_) ?_
      · intro v _
        have hinv' : LazyInv B_init B' (st' v) nc := by
          refine ⟨hinv.1, ?_, hinv.2.2⟩
          have hc := Finset.card_insert_le v st.dom3Vals
          have := hinv.2.1; dsimp [st']; omega
        exact hk v (st' v) nc hinv'
      · rw [prob_bv256_mem, pot_succ_eq]
        have hle := dom3_prob_le_stepRate tape B_init hBi st.dom3Vals.card (by have := hinv.2.1; omega)
        gcongr
    | dom4 mH r =>
      dsimp only
      rw [bind_assoc, prob_runNodeLazy_sampleBV256]
      let d4' := if mH ∈ st.usedMHashes then st.d4Pending else insert (mH, r) st.d4Pending
      let st' (v : BitVec 256) : BlindState :=
        { st with c := st.c.cacheQuery q v, d4Pending := d4' }
      simp_rw [runNodeLazy_ite_none]
      have hd4_le : (d4'.card : ENNReal) ≤ (st.d4Pending.card : ENNReal) + 1 := by
        dsimp only [d4']; split_ifs
        · exact le_self_add
        · exact card_insert_le_add_one _ _
      have hpot' : ∀ v, pot tape B' (st' v) ≤ 1 / 2 ^ 128 + pot tape B' st := by
        intro v; unfold pot st'; dsimp only
        have hc : (d4'.card : ENNReal) / 2 ^ 128 ≤
            (st.d4Pending.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 := by
          rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right hd4_le _
        calc (B' : ENNReal) * stepRate tape + (d4'.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128
            ≤ (B' : ENNReal) * stepRate tape +
              ((st.d4Pending.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by gcongr
          _ = 1 / 2 ^ 128 + ((B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
              (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128) := by ring
      refine le_trans (prob_bv256_if_le (fun v => tapeCovers tape v)
        (fun v => runNodeLazy nc (k v (st' v) >>= finalCheckLazy))
        (1 / 2 ^ 128 + pot tape B' st) ?_) ?_
      · intro v _
        exact le_trans (hk v (st' v) nc hinv_down) (hpot' v)
      · have hcov : Pr[tapeCovers tape | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
            1 / 2 ^ 128 + surplus tape :=
          le_trans (prob_tapeCovers_le_forsDensity tape) (forsDensity_le tape)
        rw [pot_succ_eq]
        calc Pr[tapeCovers tape | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] + (1 / 2 ^ 128 + pot tape B' st)
            ≤ (1 / 2 ^ 128 + surplus tape) + (1 / 2 ^ 128 + pot tape B' st) := by gcongr
          _ = ((1 : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 + surplus tape) + pot tape B' st := by ring
          _ = stepRate tape + pot tape B' st := by rw [inv128_add_inv128]; rfl
    | pubHon ans =>
      exact le_trans (hk ans { st with c := st.c.cacheQuery q ans } nc hinv_down)
        (pot_mono_B tape (Nat.le_succ B') st)
    | pubOther tgt =>
      rw [bind_assoc, prob_runNodeLazy_sampleBV256]
      cases tgt with
      | none =>
        rw [probOutput_bind_eq_tsum]
        calc ∑' v : BitVec 256,
              Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
                Pr[= true | runNodeLazy nc (k v { st with c := st.c.cacheQuery q v } >>= finalCheckLazy)]
            ≤ ∑' v : BitVec 256,
              Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * pot tape (B' + 1) st := by
              refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
              exact le_trans (hk v _ nc hinv_down) (pot_mono_B tape (Nat.le_succ B') st)
          _ = pot tape (B' + 1) st := by
              rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]
      | some t =>
        simp_rw [runNodeLazy_ite_none]
        refine le_trans (prob_bv256_if_le (fun v => hashLoNode v = t)
          (fun v => runNodeLazy nc (k v { st with c := st.c.cacheQuery q v } >>= finalCheckLazy))
          (pot tape B' st) (fun v _ => hk v _ nc hinv_down)) ?_
        rw [prob_hashLoNode_eq, pot_succ_eq]
        have hrate := inv128_le_stepRate tape
        gcongr
    | dom6 fa cand ans =>
      dsimp only
      have hnc_st : st.nc (.forsSk fa) = nc (.forsSk fa) := congrFun hinv.1 (.forsSk fa)
      rw [hnc_st]
      cases hnc : nc (.forsSk fa) with
      | some u =>
        dsimp only
        by_cases hqeq : q = qForsLeaf fa.1.1.val fa.1.2.val fa.2.1.val fa.2.2.val u
        · simp only [hqeq, ↓reduceIte]
          exact le_trans (hk ans { st with c := st.c.cacheQuery q ans } nc hinv_down)
            (pot_mono_B tape (Nat.le_succ B') st)
        · simp only [hqeq, ↓reduceIte]
          rw [bind_assoc, prob_runNodeLazy_sampleBV256]
          simp_rw [runNodeLazy_ite_none]
          refine le_trans (prob_bv256_if_le (fun v => hashLoNode v = hashLoNode ans)
            (fun v => runNodeLazy nc (k v { st with c := st.c.cacheQuery q v } >>= finalCheckLazy))
            (pot tape B' st) (fun v _ => hk v _ nc hinv_down)) ?_
          rw [prob_hashLoNode_eq, pot_succ_eq]
          have hrate := inv128_le_stepRate tape
          gcongr
      | none =>
        dsimp only
        rw [bind_assoc, prob_runNodeLazy_sampleBV256]
        let st1 : BlindState := { st with nodeGuesses := insert (NodeAddr.forsSk fa, cand) st.nodeGuesses }
        have hinv1 : LazyInv B_init B' st1 nc := by
          refine ⟨hinv.1, by have := hinv.2.1; dsimp [st1]; omega, ?_⟩
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hnc
          · exact hinv.2.2 p hp'
        have hpot1 : pot tape B' st1 ≤ 1 / 2 ^ 128 + pot tape B' st := by
          unfold pot st1; dsimp only
          have hc : ((insert (NodeAddr.forsSk fa, cand) st.nodeGuesses).card : ENNReal) / 2 ^ 128 ≤
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 := by
            rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (card_insert_le_add_one _ _) _
          calc (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                ((insert (NodeAddr.forsSk fa, cand) st.nodeGuesses).card : ENNReal) / 2 ^ 128
              ≤ (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                ((st.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) := by gcongr
            _ = 1 / 2 ^ 128 + ((B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128) := by ring
        simp_rw [runNodeLazy_ite_none]
        refine le_trans (prob_bv256_if_le (fun v => hashLoNode v = hashLoNode ans)
          (fun v => runNodeLazy nc (k v { st1 with c := st1.c.cacheQuery q v } >>= finalCheckLazy))
          (1 / 2 ^ 128 + pot tape B' st) (fun v _ => le_trans (hk v _ nc hinv1) hpot1)) ?_
        rw [prob_hashLoNode_eq, pot_succ_eq]
        calc (1 : ENNReal) / 2 ^ 128 + (1 / 2 ^ 128 + pot tape B' st)
            = ((1 : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) + pot tape B' st := by ring
          _ = 1 / 2 ^ 127 + pot tape B' st := by rw [inv128_add_inv128]
          _ ≤ stepRate tape + pot tape B' st := by
              have hrate := inv127_le_stepRate tape; gcongr
    | dom9 wc step cand =>
      dsimp only
      -- Helper bounding `handleMismatch st1` by `1 / 2^128 + pot tape B' st1`
      have hmis : ∀ (st1 : BlindState), LazyInv B_init B' st1 nc →
          Pr[= true | runNodeLazy nc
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
                else k v { st1 with c := st1.c.cacheQuery q v }) >>= finalCheckLazy)] ≤
            1 / 2 ^ 128 + pot tape B' st1 := by
        intro st1 hinv1
        rw [bind_assoc, prob_runNodeLazy_sampleBV256]
        by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
        · simp only [hs1, ↓reduceDIte]
          let naNext := NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩
          have hnc_eq : st1.nc (NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) =
              nc (NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) := congrFun hinv1.1 _
          cases hnc2 : nc (NodeAddr.wotsVal ⟨wc, ⟨step.val + 1, hs1⟩⟩) with
          | some uNext =>
            simp only [hnc_eq, hnc2, runNodeLazy_ite_none]
            refine le_trans (prob_bv256_if_le (fun v => hashLoNode v = uNext)
              (fun v => runNodeLazy nc (k v { st1 with c := st1.c.cacheQuery q v } >>= finalCheckLazy))
              (pot tape B' st1) (fun v _ => hk v _ nc hinv1)) ?_
            rw [prob_hashLoNode_eq]
          | none =>
            simp only [hnc_eq, hnc2]
            rw [probOutput_bind_eq_tsum]
            have hle : ∀ v : BitVec 256,
                Pr[= true | runNodeLazy nc
                  (k v { st1 with
                      c := st1.c.cacheQuery q v
                      nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses } >>= finalCheckLazy)] ≤
                  1 / 2 ^ 128 + pot tape B' st1 := by
              intro v
              have hinv2 : LazyInv B_init B'
                  { st1 with
                    c := st1.c.cacheQuery q v
                    nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses } nc := by
                refine ⟨hinv1.1, hinv1.2.1, ?_⟩
                intro p hp
                rcases Finset.mem_insert.mp hp with rfl | hp'
                · exact hnc2
                · exact hinv1.2.2 p hp'
              refine le_trans (hk v _ nc hinv2) ?_
              unfold pot; dsimp only
              have hc : ((insert (naNext, hashLoNode v) st1.nodeGuesses).card : ENNReal) / 2 ^ 128 ≤
                  (st1.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 := by
                rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (card_insert_le_add_one _ _) _
              calc (B' : ENNReal) * stepRate tape + (st1.d4Pending.card : ENNReal) / 2 ^ 128 +
                    (st1.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                    ((insert (naNext, hashLoNode v) st1.nodeGuesses).card : ENNReal) / 2 ^ 128
                  ≤ (B' : ENNReal) * stepRate tape + (st1.d4Pending.card : ENNReal) / 2 ^ 128 +
                    (st1.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                    ((st1.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) := by gcongr
                _ = 1 / 2 ^ 128 + ((B' : ENNReal) * stepRate tape + (st1.d4Pending.card : ENNReal) / 2 ^ 128 +
                    (st1.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st1.nodeGuesses.card : ENNReal) / 2 ^ 128) := by ring
            calc ∑' v : BitVec 256,
                  Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
                    Pr[= true | runNodeLazy nc
                      (k v { st1 with
                          c := st1.c.cacheQuery q v
                          nodeGuesses := insert (naNext, hashLoNode v) st1.nodeGuesses } >>= finalCheckLazy)]
                ≤ ∑' v : BitVec 256,
                  Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * (1 / 2 ^ 128 + pot tape B' st1) :=
                  ENNReal.tsum_le_tsum fun v => mul_le_mul_right (hle v) _
              _ = 1 / 2 ^ 128 + pot tape B' st1 := by
                  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]
        · simp only [hs1, ↓reduceDIte, runNodeLazy_ite_none]
          refine le_trans (prob_bv256_if_le (fun v => hashLoNode v = hashLoNode (hp (.dom9End wc)))
            (fun v => runNodeLazy nc (k v { st1 with c := st1.c.cacheQuery q v } >>= finalCheckLazy))
            (pot tape B' st1) (fun v _ => hk v _ nc hinv1)) ?_
          rw [prob_hashLoNode_eq]
      have hnc_st : st.nc (.wotsVal ⟨wc, step⟩) = nc (.wotsVal ⟨wc, step⟩) :=
        congrFun hinv.1 (.wotsVal ⟨wc, step⟩)
      cases hnc : nc (.wotsVal ⟨wc, step⟩) with
      | some u =>
        simp only [hnc_st, hnc]
        by_cases hqeq : q = qWotsChain wc.1.1.val wc.1.2.1.val wc.1.2.2.val wc.2.val step.val u
        · simp only [hqeq, ↓reduceIte]
          by_cases hs1 : step.val + 1 < wotsMaxDigit wc.2.val
          · simp only [hs1, ↓reduceDIte]
            refine le_trans ?_ (pot_mono_B tape (Nat.le_succ B') st)
            exact prob_getNode_le tape B_init B' _ st nc hinv_down _ fun hi st1 nc1 hinv1 =>
              prob_getNode_le tape B_init B' _ st1 nc1 hinv1 _ fun lo st2 nc2 hinv2 =>
                hk (hi ++ lo) { st2 with c := st2.c.cacheQuery q (hi ++ lo) } nc2 hinv2
          · simp only [hs1, ↓reduceDIte]
            exact le_trans (hk (hp (.dom9End wc)) { st with c := st.c.cacheQuery q (hp (.dom9End wc)) } nc hinv_down)
              (pot_mono_B tape (Nat.le_succ B') st)
        · simp only [hqeq, ↓reduceIte]
          refine le_trans (hmis st hinv_down) ?_
          rw [pot_succ_eq]
          have hrate := inv128_le_stepRate tape; gcongr
      | none =>
        simp only [hnc_st, hnc]
        let st1 : BlindState :=
          { st with nodeGuesses := insert (.wotsVal ⟨wc, step⟩, cand) st.nodeGuesses }
        have hinv1 : LazyInv B_init B' st1 nc := by
          refine ⟨hinv.1, by have := hinv.2.1; dsimp [st1]; omega, ?_⟩
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hnc
          · exact hinv.2.2 p hp'
        have hpot1 : pot tape B' st1 ≤ 1 / 2 ^ 128 + pot tape B' st := by
          unfold pot st1; dsimp only
          have hc : ((insert (.wotsVal ⟨wc, step⟩, cand) st.nodeGuesses).card : ENNReal) / 2 ^ 128 ≤
              (st.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128 := by
            rw [← ENNReal.add_div]; exact ENNReal.div_le_div_right (card_insert_le_add_one _ _) _
          calc (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                ((insert (.wotsVal ⟨wc, step⟩, cand) st.nodeGuesses).card : ENNReal) / 2 ^ 128
              ≤ (B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                ((st.nodeGuesses.card : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) := by gcongr
            _ = 1 / 2 ^ 128 + ((B' : ENNReal) * stepRate tape + (st.d4Pending.card : ENNReal) / 2 ^ 128 +
                (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 + (st.nodeGuesses.card : ENNReal) / 2 ^ 128) := by ring
        refine le_trans (hmis st1 hinv1) ?_
        rw [pot_succ_eq]
        calc (1 : ENNReal) / 2 ^ 128 + pot tape B' st1
            ≤ (1 : ENNReal) / 2 ^ 128 + (1 / 2 ^ 128 + pot tape B' st) := by gcongr
          _ = ((1 : ENNReal) / 2 ^ 128 + 1 / 2 ^ 128) + pot tape B' st := by ring
          _ = 1 / 2 ^ 127 + pot tape B' st := by rw [inv128_add_inv128]
          _ ≤ stepRate tape + pot tape B' st := by
              have hrate := inv127_le_stepRate tape; gcongr
    | other =>
      rw [bind_assoc, prob_runNodeLazy_sampleBV256, probOutput_bind_eq_tsum]
      calc ∑' v : BitVec 256,
            Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
              Pr[= true | runNodeLazy nc (k v { st with c := st.c.cacheQuery q v } >>= finalCheckLazy)]
          ≤ ∑' v : BitVec 256,
            Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * pot tape (B' + 1) st := by
            refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
            exact le_trans (hk v _ nc hinv_down) (pot_mono_B tape (Nat.le_succ B') st)
        _ = pot tape (B' + 1) st := by
            rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]

attribute [local irreducible] blindQueryStep

private theorem prob_blindGrindPowAux_le (tape : Tape) (B_init : Nat)
    (row : TapeRow) (r : Node) (mHash : BitVec 256) :
    ∀ (rem ctr B : Nat) (st : BlindState) (nc : QueryCache NodeSpec),
      LazyInv B_init B st nc →
      ∀ (k : Option (BitVec 32 × BitVec 256) → Nat → BlindState →
          OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ res B' st' nc', LazyInv B_init B' st' nc' →
          Pr[= true | runNodeLazy nc' (k res B' st' >>= finalCheckLazy)] ≤ pot tape B' st') →
        Pr[= true | runNodeLazy nc (blindGrindPowAux row r mHash rem ctr B st k >>= finalCheckLazy)] ≤
          pot tape B st := by
  intro rem
  induction rem with
  | zero => intro ctr B st nc hinv k hk; exact hk none B st nc hinv
  | succ rem ih =>
    intro ctr B st nc hinv k hk
    cases B with
    | zero =>
      simp only [blindGrindPowAux, pure_bind]
      exact prob_finalCheckLazy_le tape 0 st nc hinv.2.2
    | succ B' =>
      have hinv_down : LazyInv B_init B' st nc := ⟨hinv.1, by have := hinv.2.1; omega, hinv.2.2⟩
      rw [blindGrindPowAux.eq_3]
      dsimp only
      cases hc : st.c (qMsgDigest ctr r mHash) with
      | some v =>
        dsimp only
        split_ifs
        · exact le_trans (hk _ B' st nc hinv_down) (pot_mono_B tape (Nat.le_succ B') st)
        · exact le_trans (ih (ctr + 1) B' st nc hinv_down k hk) (pot_mono_B tape (Nat.le_succ B') st)
      | none =>
        dsimp only
        rw [bind_assoc, prob_runNodeLazy_sampleBV256, probOutput_bind_eq_tsum]
        calc ∑' v : BitVec 256,
              Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
                Pr[= true | runNodeLazy nc
                  ((let v' := if powOk v then patchRow v row else v
                    let st' := { st with c := st.c.cacheQuery (qMsgDigest ctr r mHash) v' }
                    if powOk v' then k (some (BitVec.ofNat 32 ctr, v')) B' st'
                    else blindGrindPowAux row r mHash rem (ctr + 1) B' st' k) >>= finalCheckLazy)]
            ≤ ∑' v : BitVec 256,
              Pr[= v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * pot tape (B' + 1) st := by
              refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
              dsimp only
              let v' := if powOk v then patchRow v row else v
              let st' : BlindState := { st with c := st.c.cacheQuery (qMsgDigest ctr r mHash) v' }
              by_cases hp : powOk v' = true
              · simp only [v', hp, ↓reduceIte]
                exact le_trans (hk (some (BitVec.ofNat 32 ctr, v')) B' st' nc hinv_down)
                  (pot_mono_B tape (Nat.le_succ B') st)
              · simp only [v', hp]
                exact le_trans (ih (ctr + 1) B' st' nc hinv_down k hk)
                  (pot_mono_B tape (Nat.le_succ B') st)
          _ = pot tape (B' + 1) st := by
              rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]

attribute [local irreducible] blindGrindPowAux

private theorem prob_blindFastSign_le (hp : PubTable) (tape : Tape) (B_init : Nat)
    (hBi : B_init ≤ 2 ^ 127) (row : TapeRow) (msg : Message) (B : Nat)
    (st : BlindState) (nc : QueryCache NodeSpec) (hinv : LazyInv B_init B st nc)
    (k : Option (Bytes Params.sizes.signature) → Nat → BlindState →
      OracleComp (unifSpec + NodeSpec) (Option BlindState))
    (hk : ∀ res B' st' nc', LazyInv B_init B' st' nc' →
      Pr[= true | runNodeLazy nc' (k res B' st' >>= finalCheckLazy)] ≤ pot tape B' st') :
    Pr[= true | runNodeLazy nc (blindFastSign hp row msg B st k >>= finalCheckLazy)] ≤
      pot tape B st := by
  have hwrap : ∀ r res B3 st3 nc3, LazyInv B_init B3 st3 nc3 →
      Pr[= true | runNodeLazy nc3 (wrapBlindSignCont hp r k res B3 st3 >>= finalCheckLazy)] ≤
        pot tape B3 st3 := by
    intro r res B3 st3 nc3 hinv3
    unfold wrapBlindSignCont
    cases res with
    | none => exact hk none B3 st3 nc3 hinv3
    | some p =>
      exact prob_makeSigOptBlind_le hp tape B_init B3 r p.1 p.2 st3 nc3 hinv3
        (fun sigOpt st4 => k sigOpt B3 st4) (fun sigOpt st4 nc4 hinv4 => hk sigOpt B3 st4 nc4 hinv4)
  cases B with
  | zero =>
    simp only [blindFastSign, pure_bind]
    exact prob_finalCheckLazy_le tape 0 st nc hinv.2.2
  | succ B1 =>
    unfold blindFastSign
    dsimp only
    cases hr : st.rMap msg with
    | some r =>
      cases B1 with
      | zero =>
        simp only [pure_bind]
        exact prob_finalCheckLazy_le tape 1 st nc hinv.2.2
      | succ B2 =>
        dsimp only
        cases hq3 : st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          have hinv2 : LazyInv B_init B2 st nc := ⟨hinv.1, by have := hinv.2.1; omega, hinv.2.2⟩
          refine le_trans (prob_blindGrindPowAux_le tape B_init row r mHash POW_MAX_CTR 0 B2 st nc
            hinv2 _ (hwrap r)) (pot_mono_B tape (by omega) st)
        | none =>
          rw [bind_assoc, prob_runNodeLazy_sampleBV256]
          let st2 (mHash : BitVec 256) : BlindState :=
            { st with
              c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
              dom3Vals := insert mHash st.dom3Vals
              usedMHashes := insert mHash st.usedMHashes }
          simp_rw [runNodeLazy_ite_none]
          refine le_trans (prob_bv256_if_le (fun mHash => mHash ∈ st.dom3Vals)
            (fun mHash => runNodeLazy nc (blindGrindPowAux row r mHash POW_MAX_CTR 0 B2 (st2 mHash)
              (wrapBlindSignCont hp r k) >>= finalCheckLazy))
            (pot tape B2 st) ?_) ?_
          · intro mHash _
            have hinv2 : LazyInv B_init B2 (st2 mHash) nc := by
              refine ⟨hinv.1, ?_, hinv.2.2⟩
              have hc := Finset.card_insert_le mHash st.dom3Vals
              have := hinv.2.1; dsimp [st2]; omega
            exact prob_blindGrindPowAux_le tape B_init row r mHash POW_MAX_CTR 0 B2 (st2 mHash) nc
              hinv2 _ (hwrap r)
          · rw [prob_bv256_mem]
            have hle := dom3_prob_le_stepRate tape B_init hBi st.dom3Vals.card (by have := hinv.2.1; omega)
            calc (st.dom3Vals.card : ENNReal) / 2 ^ 256 + pot tape B2 st
                ≤ stepRate tape + pot tape B2 st := by gcongr
              _ = pot tape (B2 + 1) st := (pot_succ_eq tape B2 st).symm
              _ ≤ pot tape (B2 + 2) st := pot_mono_B tape (Nat.le_succ _) st
    | none =>
      cases B1 with
      | zero =>
        simp only [pure_bind]
        exact prob_finalCheckLazy_le tape 1 st nc hinv.2.2
      | succ B2 =>
        dsimp only
        rw [bind_assoc, prob_runNodeLazy_sampleBV256]
        cases hq3 : st.c (qPrehash (pubPk hp) msg) with
        | some mHash =>
          let st2 (v0 : BitVec 256) : BlindState :=
            { st with
              rMap := Function.update st.rMap msg (some (hashLoNode v0))
              d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
              usedMHashes := insert mHash st.usedMHashes }
          have hpot_split :
              ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
              pot tape B2 (st2 0) = pot tape B2 st := by
            unfold pot st2; dsimp only
            have hcard := card_filter_add_eq st.d4Pending (fun p => p.1 = mHash)
            have hdiv :
                ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128 =
                (st.d4Pending.card : ENNReal) / 2 ^ 128 := by
              rw [← ENNReal.add_div]; congr 1; exact_mod_cast hcard
            calc ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                  ((B2 : ENNReal) * stepRate tape +
                    ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128 +
                    (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                    (st.nodeGuesses.card : ENNReal) / 2 ^ 128)
                = (B2 : ENNReal) * stepRate tape +
                    (((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                      ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128) +
                    (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                    (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by ring
              _ = _ := by rw [hdiv]
          simp only [runNodeLazy_ite_none]
          refine le_trans (prob_bv256_if_le (fun v0 => (mHash, hashLoNode v0) ∈ st.d4Pending)
            (fun v0 => runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
              (st2 v0) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy))
            (pot tape B2 (st2 0)) ?_) ?_
          · intro v0 _
            have hinv2 : LazyInv B_init B2 (st2 v0) nc :=
              ⟨hinv.1, by have := hinv.2.1; dsimp [st2]; omega, hinv.2.2⟩
            exact prob_blindGrindPowAux_le tape B_init row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
              (st2 v0) nc hinv2 _ (hwrap (hashLoNode v0))
          · rw [prob_d4Pending_hit, hpot_split]
            exact pot_mono_B tape (by omega) st
        | none =>
          -- Commute `v0` and `mHash` so for each fixed `mHash` the `d4Pending` filter cancels!
          let st2 (v0 mHash : BitVec 256) : BlindState :=
            { st with
              c := st.c.cacheQuery (qPrehash (pubPk hp) msg) mHash
              rMap := Function.update st.rMap msg (some (hashLoNode v0))
              dom3Vals := insert mHash st.dom3Vals
              d4Pending := st.d4Pending.filter (fun p => p.1 ≠ mHash)
              usedMHashes := insert mHash st.usedMHashes }
          simp only [bind_assoc, prob_runNodeLazy_sampleBV256, runNodeLazy_ite_none]
          have hcomm := SameDist.bind_comm ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            (fun v0 mHash =>
              if mHash ∈ st.dom3Vals then pure true
              else if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
              else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)) true
          rw [hcomm]
          have hinner : ∀ mHash : BitVec 256, mHash ∉ st.dom3Vals →
              Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                  (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)] ≤
                pot tape B2 st := by
            intro mHash _
            have hpot_split :
                ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                pot tape B2 (st2 0 mHash) = pot tape B2 st := by
              unfold pot st2; dsimp only
              have hcard := card_filter_add_eq st.d4Pending (fun p => p.1 = mHash)
              have hdiv :
                  ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                  ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128 =
                  (st.d4Pending.card : ENNReal) / 2 ^ 128 := by
                rw [← ENNReal.add_div]; congr 1; exact_mod_cast hcard
              calc ((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                    ((B2 : ENNReal) * stepRate tape +
                      ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128 +
                      (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                      (st.nodeGuesses.card : ENNReal) / 2 ^ 128)
                  = (B2 : ENNReal) * stepRate tape +
                      (((st.d4Pending.filter fun p => p.1 = mHash).card : ENNReal) / 2 ^ 128 +
                        ((st.d4Pending.filter fun p => p.1 ≠ mHash).card : ENNReal) / 2 ^ 128) +
                      (st.skPrfGuesses.card : ENNReal) / 2 ^ 128 +
                      (st.nodeGuesses.card : ENNReal) / 2 ^ 128 := by ring
                _ = _ := by rw [hdiv]
            refine le_trans (prob_bv256_if_le (fun v0 => (mHash, hashLoNode v0) ∈ st.d4Pending)
              (fun v0 => runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy))
              (pot tape B2 (st2 0 mHash)) ?_) ?_
            · intro v0 _
              have hinv2 : LazyInv B_init B2 (st2 v0 mHash) nc := by
                refine ⟨hinv.1, ?_, hinv.2.2⟩
                have hc := Finset.card_insert_le mHash st.dom3Vals
                have := hinv.2.1; dsimp [st2]; omega
              exact prob_blindGrindPowAux_le tape B_init row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                (st2 v0 mHash) nc hinv2 _ (hwrap (hashLoNode v0))
            · rw [prob_d4Pending_hit, hpot_split]
          have houter :
              (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
                ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if mHash ∈ st.dom3Vals then pure true
                  else if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)) =
              (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
                if mHash ∈ st.dom3Vals then ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure true
                else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)) := by
            refine bind_congr fun mHash => ?_
            by_cases hm : mHash ∈ st.dom3Vals <;> simp [hm]
          rw [houter]
          have hconst : ∀ mHash : BitVec 256,
              Pr[= true | if mHash ∈ st.dom3Vals then
                  ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure true
                else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)] =
              Pr[= true | if mHash ∈ st.dom3Vals then pure true
                else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)] := by
            intro mHash
            by_cases hm : mHash ∈ st.dom3Vals
            · simp only [hm, ↓reduceIte]
              exact (SameDist.bind_const ($ᵗ BitVec 256) (pure true)) true
            · simp [hm]
          have heq_pr : Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
                if mHash ∈ st.dom3Vals then
                  ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure true
                else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)] =
              Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
                if mHash ∈ st.dom3Vals then pure true
                else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
                  if (mHash, hashLoNode v0) ∈ st.d4Pending then pure true
                  else runNodeLazy nc (blindGrindPowAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
                    (st2 v0 mHash) (wrapBlindSignCont hp (hashLoNode v0) k) >>= finalCheckLazy)] := by
            rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
            exact tsum_congr fun mHash => congrArg _ (hconst mHash)
          rw [heq_pr]
          refine le_trans (prob_bv256_if_le (fun mHash => mHash ∈ st.dom3Vals) _ (pot tape B2 st) hinner) ?_
          rw [prob_bv256_mem]
          have hle := dom3_prob_le_stepRate tape B_init hBi st.dom3Vals.card (by have := hinv.2.1; omega)
          calc (st.dom3Vals.card : ENNReal) / 2 ^ 256 + pot tape B2 st
              ≤ stepRate tape + pot tape B2 st := by gcongr
            _ = pot tape (B2 + 1) st := (pot_succ_eq tape B2 st).symm
            _ ≤ pot tape (B2 + 2) st := pot_mono_B tape (Nat.le_succ _) st

attribute [local irreducible] blindFastSign

private theorem prob_blindHashComp_le {α : Type} (hp : PubTable) (tape : Tape) (B_init : Nat)
    (hBi : B_init ≤ 2 ^ 127) (comp : OracleComp HashSpec α) :
    ∀ (B : Nat) (st : BlindState) (nc : QueryCache NodeSpec),
      LazyInv B_init B st nc →
      ∀ (k : α → Nat → BlindState → OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ a B' st' nc', LazyInv B_init B' st' nc' →
          Pr[= true | runNodeLazy nc' (k a B' st' >>= finalCheckLazy)] ≤ pot tape B' st') →
        Pr[= true | runNodeLazy nc (blindHashComp hp tape comp B st k >>= finalCheckLazy)] ≤
          pot tape B st := by
  induction comp using OracleComp.inductionOn with
  | pure a => intro B st nc hinv k hk; exact hk a B st nc hinv
  | query_bind h cont ih =>
    intro B st nc hinv k hk
    cases B with
    | zero =>
      change Pr[= true | runNodeLazy nc (pure (some st) >>= finalCheckLazy)] ≤ pot tape 0 st
      rw [pure_bind]
      exact prob_finalCheckLazy_le tape 0 st nc hinv.2.2
    | succ B' =>
      change Pr[= true | runNodeLazy nc
        ((blindQueryStep hp tape h st fun v st' =>
          blindHashComp hp tape (cont v) B' st' k) >>= finalCheckLazy)] ≤ pot tape (B' + 1) st
      exact prob_blindQueryStep_le hp tape B_init hBi h B' st nc hinv _ fun v st' nc' hinv' =>
        ih v B' st' nc' hinv' k hk

private theorem prob_blindAdv_le (hp : PubTable) (tape : Tape) (B_init : Nat)
    (hBi : B_init ≤ 2 ^ 127)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (slot B : Nat) (st : BlindState) (nc : QueryCache NodeSpec) (log : SigningLog Params.sizes),
      LazyInv B_init B st nc →
      ∀ (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → BlindState →
          OracleComp (unifSpec + NodeSpec) (Option BlindState)),
        (∀ final log' B' st' nc', LazyInv B_init B' st' nc' →
          Pr[= true | runNodeLazy nc' (post final log' B' st' >>= finalCheckLazy)] ≤ pot tape B' st') →
        Pr[= true | runNodeLazy nc (blindAdv hp tape oa slot B st log post >>= finalCheckLazy)] ≤
          pot tape B st := by
  induction oa using OracleComp.inductionOn with
  | pure r => intro slot B st nc log hinv post hpost; exact hpost r log B st nc hinv
  | query_bind q cont ih =>
    intro slot B st nc log hinv post hpost
    cases q with
    | inl w =>
      cases w with
      | inl u =>
        change Pr[= true | runNodeLazy nc
          ((unifNodeQuery u >>= fun r =>
            blindAdv hp tape (cont r) slot B st log post) >>= finalCheckLazy)] ≤ pot tape B st
        rw [bind_assoc, runNodeLazy_unif, probOutput_bind_eq_tsum]
        calc ∑' r, Pr[= r | (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)] *
              Pr[= true | runNodeLazy nc (blindAdv hp tape (cont r) slot B st log post >>= finalCheckLazy)]
            ≤ ∑' r, Pr[= r | (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)] * pot tape B st :=
              ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r slot B st nc log hinv post hpost) _
          _ = pot tape B st := by
              rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one, one_mul]
      | inr h =>
        cases B with
        | zero =>
          change Pr[= true | runNodeLazy nc (pure (some st) >>= finalCheckLazy)] ≤ pot tape 0 st
          rw [pure_bind]
          exact prob_finalCheckLazy_le tape 0 st nc hinv.2.2
        | succ B' =>
          change Pr[= true | runNodeLazy nc
            ((blindQueryStep hp tape h st fun v st' =>
              blindAdv hp tape (cont v) slot B' st' log post) >>= finalCheckLazy)] ≤ pot tape (B' + 1) st
          exact prob_blindQueryStep_le hp tape B_init hBi h B' st nc hinv _ fun v st' nc' hinv' =>
            ih v slot B' st' nc' log hinv' post hpost
    | inr msg =>
      let row := if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow
      change Pr[= true | runNodeLazy nc
        ((blindFastSign hp row msg B st fun res B' st' =>
          blindAdv hp tape (cont res) (slot + 1) B' st'
            (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post) >>=
          finalCheckLazy)] ≤ pot tape B st
      exact prob_blindFastSign_le hp tape B_init hBi row msg B st nc hinv _ fun res B' st' nc' hinv' =>
        ih res (slot + 1) B' st' nc' _ hinv' post hpost

/-- **Main Blind-Simulator Probability Bound:**
For any fixed `(hp, tape)`, any adversary computation `oa`, and budget `B ≤ 2 ^ 127`:
`Pr[= true | blindGameLazy hp tape oa B] ≤ B * (1 / 2 ^ 127 + surplus tape)`. -/
theorem prob_blindGameLazy_le (hp : PubTable) (tape : Tape)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (B : Nat) (hB : B ≤ 2 ^ 127) :
    Pr[= true | blindGameLazy hp tape oa B] ≤ (B : ENNReal) * (1 / 2 ^ 127 + surplus tape) := by
  unfold blindGameLazy blindGameBody
  have hinv0 : LazyInv B B BlindState.empty ∅ := ⟨rfl, by simp [BlindState.empty], by simp [BlindState.empty]⟩
  have hpot0 : pot tape B BlindState.empty = (B : ENNReal) * (1 / 2 ^ 127 + surplus tape) := by
    simp [pot, BlindState.empty, stepRate]
  rw [← hpot0]
  refine prob_blindAdv_le hp tape B hB oa 0 B BlindState.empty ∅ [] hinv0 _ ?_
  intro final log' B' st' nc' hinv'
  cases final with
  | none =>
    rw [pure_bind]
    exact prob_finalCheckLazy_le tape B' st' nc' hinv'.2.2
  | some forgery =>
    dsimp only
    split_ifs
    · exact prob_blindHashComp_le hp tape B hB
        (verifySpec forgery.message (pubPk hp) (decodeSig forgery.signature))
        B' st' nc' hinv' _ fun _ B'' st'' nc'' hinv'' => by
          rw [pure_bind]
          exact prob_finalCheckLazy_le tape B'' st'' nc'' hinv''.2.2
    · rw [pure_bind]
      exact prob_finalCheckLazy_le tape B' st' nc' hinv'.2.2

end ShrincsGolfCandidate.SecurityBlind
