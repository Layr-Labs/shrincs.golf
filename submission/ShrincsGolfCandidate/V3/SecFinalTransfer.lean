import ShrincsGolfCandidate.V3.SecBlindGame
import ShrincsGolfCandidate.V3.Extraction

namespace ShrincsGolfCandidate.V3.SecFinalTransfer

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits BgsCode Extraction SecCodec


private theorem fixed_readPlan_discard {α : Type} (h : Hash) (plan : SecBlindGame.Plan)
    (cache : SecBlindGame.Cache) (p : OracleComp World α) :
    simulateQ (SecTransfer.fixed h) (SecBlindGame.readPlan plan cache >>= fun _ => p) =
      simulateQ (SecTransfer.fixed h) p := by
  induction plan generalizing cache with
  | nil => simp only [SecBlindGame.readPlan, pure_bind]
  | cons next rest ih =>
    simp only [SecBlindGame.readPlan, bind_assoc, simulateQ_bind, simulateQ_spec_query,
      SecTransfer.fixed, pure_bind]
    simpa only [simulateQ_bind] using ih (cache.cacheQuery (next cache) (h (next cache)))

theorem fresh_of_distinct_labels {ι : Type} (label : Query → ι)
    (steps : List (ι × (SecBlindGame.Cache → Query))) (cache : SecBlindGame.Cache)
    (distinct : (steps.map Prod.fst).Nodup)
    (labels : ∀ e ∈ steps, ∀ c, label (e.2 c) = e.1)
    (uncached : ∀ q, label q ∈ steps.map Prod.fst → cache q = none) :
    SecBlindGame.Fresh (steps.map Prod.snd) cache := by
  induction steps generalizing cache with
  | nil => trivial
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct uncached
    change cache (e.2 cache) = none ∧
      ∀ value, SecBlindGame.Fresh (rest.map Prod.snd) (cache.cacheQuery (e.2 cache) value)
    have tag := labels e List.mem_cons_self cache
    refine ⟨uncached _ (by rw [tag]; exact List.mem_cons_self), ?_⟩
    intro value
    refine ih _ distinct.2 (fun u hu => labels u (List.mem_cons_of_mem _ hu)) ?_
    intro q hq
    have ne : q ≠ e.2 cache := by
      intro eq
      rw [eq, tag] at hq
      exact distinct.1 hq
    rw [QueryCache.cacheQuery_of_ne _ _ ne]
    exact uncached q (List.mem_cons_of_mem _ hq)

/-- An adaptively addressed planting plan can draw its rows before the
    experiment runs and supply the resulting cache to the shared oracle. -/
theorem planting_law {α : Type} (plan : SecBlindGame.Plan) (fresh : SecBlindGame.Fresh plan ∅)
    (p : OracleComp World α) :
    𝒮[(simulateQ SecTransfer.shared p).run' ∅] =
      𝒮[SecBlindGame.drawPlan plan ∅ >>= fun cache => (simulateQ SecTransfer.shared p).run' cache] := by
  rw [← SecBlindGame.readPlan_couples plan ∅ fresh (fun _ => p)]
  exact SecTransfer.shared_ext _ _ fun h => congrArg (fun c : ProbComp α => 𝒮[c])
    (fixed_readPlan_discard h plan ∅ p).symm

section PublicPlanting

open SecBlindGame (Frame)

variable {D : Type}

/-- A correct wire decoder makes the fixed monitor's reference hash equal
to the hash obtained by programming the circuit's canonical requests. -/
theorem referenceHash_eq_programmed {S : Type} (E : Finset Query) (C : SecPlanting.Circuit S E)
    (words : SecPlanting.Words S) (base : SecPlanting.Words E)
    (low : BlindCore.Table D) (high : SecBlindGame.HighTable D) (decode : Query → Option (Frame D))
    (outside : ∀ q, q ∉ E → decode q = none)
    (lookup : ∀ q : E, (∃ i, C.request words i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches low)
    (labels : ∀ (q : E) i frame, C.request words i = some q → decode q.val = some frame →
      words i = high frame.site ++ low frame.site) :
    SecBlindGame.reference decode low high (SecTransfer.extend E ∅ base) =
      SecTransfer.extend E ∅ (C.overlay words base) := by
  classical
  let residual := SecTransfer.extend E ∅ base
  funext q
  by_cases mem : q ∈ E
  · let r : E := ⟨q, mem⟩
    have hr : residual q = base r := by
      simp only [residual, SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    have ho : SecTransfer.extend E ∅ (C.overlay words base) q = C.overlay words base r := by
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    change SecBlindGame.reference decode low high residual q = _
    rw [ho, SecBlindGame.reference]
    cases hd : decode q with
    | none =>
      change residual q = C.overlay words base r
      rw [hr]
      symm
      apply C.overlay_off
      intro i h
      obtain ⟨frame, hf, _⟩ := (lookup r).mp ⟨i, h⟩
      rw [show r.val = q by rfl, hd] at hf
      cases hf
    | some frame =>
      change (if frame.Matches low then high frame.site ++ low frame.site else residual q) =
        C.overlay words base r
      by_cases hit : frame.Matches low
      · obtain ⟨i, hi⟩ := (lookup r).mpr ⟨frame, hd, hit⟩
        rw [if_pos hit, C.overlay_at hi, labels r i frame hi hd]
      · rw [if_neg hit, hr]
        symm
        apply C.overlay_off
        intro i h
        obtain ⟨f, hf, known⟩ := (lookup r).mp ⟨i, h⟩
        have eq : frame = f := Option.some.inj (hd.symm.trans hf)
        subst f
        exact hit known
  · simp only [SecBlindGame.reference, outside q mem, SecTransfer.extend, QueryCache.empty_apply,
      Option.getD_none, dif_neg mem]

/-- Local conditions for selecting each canonical request from its
decoded input frame. -/
structure DecoderLaw (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D) : Prop where
  causal : ∀ (g g' : SecPlanting.Words D) (q : E) (frame : Frame D),
    decode q.val = some frame → (∀ d, rank d < rank frame.site → g d = g' d) →
    (frame.Matches (low g) ↔ frame.Matches (low g'))
  unique : ∀ (g : SecPlanting.Words D) (q r : E) (f f' : Frame D),
    decode q.val = some f → decode r.val = some f' → f.site = f'.site →
    f.Matches (low g) → f'.Matches (low g) → q = r

private def Selects (decode : Query → Option (Frame D)) (low : BlindCore.Table D)
    (d : D) (q : Query) : Prop :=
  ∃ frame, decode q = some frame ∧ frame.site = d ∧ frame.Matches low

private noncomputable def chooseRequest {R : Type} (P : R → Prop) : Option R := by
  classical
  exact if h : ∃ q, P q then some (Classical.choose h) else none

private theorem chooseRequest_spec {R : Type} {P : R → Prop} {q : R} :
    chooseRequest P = some q → P q := by
  unfold chooseRequest
  split
  · rename_i h
    intro eq
    exact Option.some.inj eq ▸ Classical.choose_spec h
  · intro eq
    cases eq

private theorem chooseRequest_of_unique {R : Type} {P : R → Prop} {q : R}
    (hit : P q) (uniq : ∀ r, P r → r = q) : chooseRequest P = some q := by
  unfold chooseRequest
  rw [dif_pos ⟨q, hit⟩, uniq _ (Classical.choose_spec ⟨q, hit⟩)]

/-- Select the request whose payload consists of the canonical input
labels at its decoded address. -/
noncomputable def circuitOfDecoder (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) : SecPlanting.Circuit D E where
  rank := rank
  request := fun g d => chooseRequest (fun q : E => Selects decode (low g) d q.val)
  causal := by
    intro g g' d eq
    congr 1
    funext q
    apply propext
    constructor
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mp hm⟩
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mpr hm⟩
  unique := by
    intro g g' d e q h₁ h₂
    obtain ⟨f, hf, hd, _⟩ := chooseRequest_spec h₁
    obtain ⟨f', hf', he, _⟩ := chooseRequest_spec h₂
    have eq := Option.some.inj (hf.symm.trans hf')
    exact hd.symm.trans (eq ▸ he)

theorem circuitOfDecoder_lookup (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) :
    (∃ i, (circuitOfDecoder E decode rank low law).request g i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches (low g) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨frame, hf, _, hit⟩ := chooseRequest_spec hd
    exact ⟨frame, hf, hit⟩
  · rintro ⟨frame, hf, hit⟩
    refine ⟨frame.site, chooseRequest_of_unique ⟨frame, hf, rfl, hit⟩ ?_⟩
    rintro r ⟨other, ho, same, matched⟩
    exact law.unique g r q other frame ho hf same matched hit

theorem circuitOfDecoder_output (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) (i : D)
    (frame : Frame D) (read : (circuitOfDecoder E decode rank low law).request g i = some q)
    (decoded : decode q.val = some frame) : i = frame.site := by
  obtain ⟨f, hf, he, _⟩ := chooseRequest_spec read
  rw [Option.some.inj (hf.symm.trans decoded)] at he
  exact he.symm

end PublicPlanting

private theorem eval_queryH (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryH q) = h q := rfl

def queryNodeHash (q : Query) : OracleComp HashSpec Node := loNode <$> queryH q

theorem eval_queryNodeHash (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryNodeHash q) = loNode (h q) := rfl

def queryNodeHash129 (q : Query) : OracleComp HashSpec Node129 := loNode129 <$> queryH q

theorem eval_queryNodeHash129 (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryNodeHash129 q) = loNode129 (h q) := rfl

def queryStepNode (st : Nat) (q : Query) : OracleComp HashSpec Node129 := stepNode st <$> queryH q

theorem eval_queryStepNode (h : Hash) (st : Nat) (q : Query) :
    evalWithAnswerFn h (queryStepNode st q) = stepNode st (h q) := rfl

def chainOracle (req : Nat → Node129 → Query) (x : Node129) (s : Nat) :
    Nat → OracleComp HashSpec Node129
  | 0 => pure x
  | n + 1 => do
    let y ← queryStepNode (s + 1) (req s x)
    chainOracle req y (s + 1) n

theorem eval_chainOracle (h : Hash) (req : Nat → Node129 → Query) (x : Node129) (s n : Nat) :
    evalWithAnswerFn h (chainOracle req x s n) = chain h req x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    simp only [chainOracle, chain, evalWithAnswerFn_bind, eval_queryStepNode, ih]

def gather {α : Type} : (n : Nat) → (Fin n → OracleComp HashSpec α) → OracleComp HashSpec (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let x ← f 0
    let xs ← gather n (fun i => f i.succ)
    pure (Fin.cases x xs)

theorem eval_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    evalWithAnswerFn h (gather n f) = fun j => evalWithAnswerFn h (f j) := by
  induction n with
  | zero => funext j; exact j.elim0
  | succ n ih =>
    simp only [gather, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
    funext j
    cases j using Fin.cases <;> rfl

def xmssOracle (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) : (k : Nat) → OracleComp HashSpec (Option Node)
  | 0 => pure (some leaf)
  | k + 1 => do
    let some cur ← xmssOracle l tree lf leaf auth k | pure none
    if hk : k < htH l then
      let i := lf / 2 ^ k
      let sib := auth ⟨k, hk⟩
      if i ^^^ 1 < xmssLevelCount (htN l) k then
        some <$> queryNodeHash (mergeRequest (w0XmssNode l.val (k + 1) (i / 2)) tree
          (ordered i cur sib))
      else pure (if sib = (0#64, 0#64) then some cur else none)
    else pure (some cur)

theorem eval_xmssOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) (k : Nat) :
    evalWithAnswerFn h (xmssOracle l tree lf leaf auth k) = xmssClimbOptF h l tree lf leaf auth k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle, evalWithAnswerFn_bind, ih, xmssClimbOptF]
    cases hs : xmssClimbOptF h l tree lf leaf auth k with
    | none => rfl
    | some cur =>
      dsimp only [Bind.bind, Option.bind]
      by_cases hk : k < htH l
      · rw [dif_pos hk, dif_pos hk]
        by_cases present : lf / 2 ^ k ^^^ 1 < xmssLevelCount (htN l) k
        · simp only [if_pos present, evalWithAnswerFn_map, eval_queryNodeHash, ordered_pair]
          rfl
        · simp only [if_neg present, evalWithAnswerFn_pure]
      · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

def htLayerOracle (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    OracleComp HashSpec (Option Node) := do
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let ans ← queryH (reqWotsDigest l.val lf s.ctr.toNat tree cur)
  if !wotsAnswer l ans then pure none
  else
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    if !(decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) then pure none
    else
      let ends ← gather (htL l) fun c =>
        let st := extractDigit l lo hi c
        chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (wotsSig129 l lo hi s c) st (htW l - 1 - st)
      let leaf ← queryNodeHash (reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends)
      xmssOracle l tree lf leaf s.auth (htH l)

theorem eval_htLayerOracle (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    evalWithAnswerFn h (htLayerOracle t l s cur) = v3VerifyHtLayerF h t l s cur := by
  unfold htLayerOracle v3VerifyHtLayerF
  rw [evalWithAnswerFn_bind, eval_queryH]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [evalWithAnswerFn_bind, eval_gather, evalWithAnswerFn_bind, eval_queryNodeHash,
        eval_xmssOracle]
      let lf := htLeafIdx t l
      let tree := htTreeAddr t l
      let answer := h (reqWotsDigest l.val lf s.ctr.toNat tree cur)
      let lo := wotsLoMask (answer.extractLsb' 0 64)
      let hi := answer.extractLsb' 64 64
      let digit (c : Fin (htL l)) := extractDigit l lo hi c
      have endpoints :
          (fun c : Fin (htL l) => evalWithAnswerFn h
            (chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (wotsSig129 l lo hi s c)
              (digit c) (htW l - 1 - digit c))) =
          (fun c : Fin (htL l) => wotsChainF h l lf c.val tree (wotsSig129 l lo hi s c)
            (digit c) (htW l - 1 - digit c)) := by
        funext c
        exact (eval_chainOracle ..).trans (wots_chain ..)
      exact congrArg (fun ends : Fin (htL l) → Node129 =>
        xmssClimbOptF h l tree lf
          (loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends)))
          s.auth (htH l)) endpoints

def queryNodeHash128Lift (q : Query) : OracleComp HashSpec Node129 :=
  (fun ans => node128To129 (loNode ans)) <$> queryH q

theorem eval_queryNodeHash128Lift (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryNodeHash128Lift q) = node128To129 (loNode (h q)) := rfl

def queryMergeNode (wide : Bool) (q : Query) : OracleComp HashSpec Node129 :=
  (fun ans => if wide then loNode129 ans else node128To129 (loNode ans)) <$> queryH q

theorem eval_queryMergeNode (h : Hash) (wide : Bool) (q : Query) :
    evalWithAnswerFn h (queryMergeNode wide q) =
      if wide then loNode129 (h q) else node128To129 (loNode (h q)) := rfl

def bgsEdgeOracle6 (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804)
    (sg : BgsRound6Sig) (leaf : Node129) : (k : Nat) → OracleComp HashSpec Node129
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle6 tree ri ow lf cw sg leaf k
    if hk : k < 6 then
      let d := 5 - k
      let cd := bgsC6 ⟨d, by omega⟩
      let idx := lf / 2 ^ k
      let ed := unrankCw6 cw ⟨d, by omega⟩
      let p ← chainOracle (chainRequest (w0BgsEdge ri.val ow d idx) tree) cur 0 cd
      let s ← chainOracle (chainRequest (w0BgsEdge ri.val ow d (idx ^^^ 1)) tree)
        (bgs6Edge129 cw sg ⟨k, hk⟩) (cd - ed) ed
      queryMergeNode (decide (ri.val ≠ 0 ∧ d = 0 ∧ idx / 2 = 0))
        (mergeRequest129 (w0BgsMerge ri.val ow d (idx / 2)) tree (ordered idx p s))
    else pure cur

theorem eval_bgsEdgeOracle6 (h : Hash) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (sg : BgsRound6Sig) (leaf : Node129) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle6 tree ri ow lf cw sg leaf k) =
      bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle6, evalWithAnswerFn_bind, ih, bgsVerifyClimbEdge6F]
    dsimp only
    by_cases hk : k < 6
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryMergeNode, ordered_pair, edge_chain, edge_chain]
      by_cases hw : ri.val ≠ 0 ∧ 5 - k = 0 ∧ lf / 2 ^ k / 2 = 0 <;>
        simp [hw, mergeRequest129, reqBgsMerge]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

def bgsRoundOracle6 (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804) (sg : BgsRound6Sig)
    (child : Node129) : OracleComp HashSpec Node129 := do
  let e6 := unrankCw6 cw ⟨6, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard ri.val ow lf) tree) (bgs6Guard129 cw sg) (11 - e6) e6
  let leaf ← queryNodeHash128Lift (reqBgsLeaf ri.val ow lf tree g child)
  bgsEdgeOracle6 tree ri ow lf cw sg leaf 6

theorem eval_bgsRoundOracle6 (h : Hash) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804)
    (sg : BgsRound6Sig) (child : Node129) :
    evalWithAnswerFn h (bgsRoundOracle6 tree ri ow lf cw sg child) =
      bgsVerifyRound6F h tree ri ow lf cw sg child := by
  unfold bgsRoundOracle6
  rw [evalWithAnswerFn_bind, eval_chainOracle, guard_chain, evalWithAnswerFn_bind,
    eval_queryNodeHash128Lift, eval_bgsEdgeOracle6]
  rfl

def bgsEdgeOracle5 (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404)
    (sg : BgsRound5Sig) (leaf : Node129) : (k : Nat) → OracleComp HashSpec Node129
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle5 tree ow lf cw sg leaf k
    if hk : k < 5 then
      let d := 4 - k
      let cd := bgsC5 ⟨d, by omega⟩
      let idx := lf / 2 ^ k
      let ed := unrankCw5 cw ⟨d, by omega⟩
      let p ← chainOracle (chainRequest (w0BgsEdge 7 ow d idx) tree) cur 0 cd
      let s ← chainOracle (chainRequest (w0BgsEdge 7 ow d (idx ^^^ 1)) tree)
        (bgs5Edge129 cw sg ⟨k, hk⟩) (cd - ed) ed
      queryMergeNode (decide ((7 : Nat) ≠ 0 ∧ d = 0 ∧ idx / 2 = 0))
        (mergeRequest129 (w0BgsMerge 7 ow d (idx / 2)) tree (ordered idx p s))
    else pure cur

theorem eval_bgsEdgeOracle5 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (sg : BgsRound5Sig) (leaf : Node129) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle5 tree ow lf cw sg leaf k) =
      bgsVerifyClimbEdge5F h tree ow lf cw sg leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle5, evalWithAnswerFn_bind, ih, bgsVerifyClimbEdge5F]
    dsimp only
    by_cases hk : k < 5
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryMergeNode, ordered_pair, edge_chain, edge_chain]
      by_cases hw : (7 : Nat) ≠ 0 ∧ 4 - k = 0 ∧ lf / 2 ^ k / 2 = 0 <;>
        simp [hw, mergeRequest129, reqBgsMerge]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

def bgsRoundOracle5 (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404) (sg : BgsRound5Sig)
    (child : Node129) : OracleComp HashSpec Node129 := do
  let e5 := unrankCw5 cw ⟨5, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard 7 ow lf) tree) (bgs5Guard129 cw sg) (13 - e5) e5
  let leaf ← queryNodeHash128Lift (reqBgsLeaf 7 ow lf tree g child)
  bgsEdgeOracle5 tree ow lf cw sg leaf 5

theorem eval_bgsRoundOracle5 (h : Hash) (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404)
    (sg : BgsRound5Sig) (child : Node129) :
    evalWithAnswerFn h (bgsRoundOracle5 tree ow lf cw sg child) =
      bgsVerifyRound5F h tree ow lf cw sg child := by
  unfold bgsRoundOracle5
  rw [evalWithAnswerFn_bind, eval_chainOracle, guard_chain, evalWithAnswerFn_bind,
    eval_queryNodeHash128Lift, eval_bgsEdgeOracle5]
  rfl


def bgsRoundsOracle (d : HMsgDecoded) (rounds : Fin 7 → BgsRound6Sig) (last : BgsRound5Sig) :
    Nat → OracleComp HashSpec Node129
  | 0 => pure (0#64, 0#64, 0#1)
  | k + 1 => do
    let child ← bgsRoundsOracle d rounds last k
    if hz : k = 0 then
      bgsRoundOracle5 (bgsTree d) (d.leaves6 6).val d.leaf7.val d.cw7 last child
    else if hk : k < 8 then
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      bgsRoundOracle6 (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri) (rounds ri) child
    else pure child

theorem eval_bgsRoundsOracle (h : Hash) (d : HMsgDecoded) (rounds : Fin 7 → BgsRound6Sig)
    (last : BgsRound5Sig) (k : Nat) :
    evalWithAnswerFn h (bgsRoundsOracle d rounds last k) = bgsVerifyRoundsF h d rounds last k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsRoundsOracle, evalWithAnswerFn_bind, ih, bgsVerifyRoundsF]
    by_cases hz : k = 0
    · rw [dif_pos hz, dif_pos hz, eval_bgsRoundOracle5]
      rfl
    · rw [dif_neg hz, dif_neg hz]
      by_cases hk : k < 8
      · rw [dif_pos hk, dif_pos hk, eval_bgsRoundOracle6]
        rfl
      · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

def bgsTopOracle (tree : BitVec 64) (u : Nat) (uPath : Fin 4 → Node) (r0 : Node) :
    (k : Nat) → OracleComp HashSpec Node
  | 0 => pure r0
  | k + 1 => do
    let cur ← bgsTopOracle tree u uPath r0 k
    if hk : k < 4 then
      let idx := u / 2 ^ k
      queryNodeHash (mergeRequest (w0BgsTopMerge (3 - k) (idx / 2)) tree
        (ordered idx cur (uPath ⟨k, hk⟩)))
    else pure cur

theorem eval_bgsTopOracle (h : Hash) (tree : BitVec 64) (u : Nat) (uPath : Fin 4 → Node)
    (r0 : Node) (k : Nat) :
    evalWithAnswerFn h (bgsTopOracle tree u uPath r0 k) = bgsVerifyTopClimbF h tree u uPath r0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsTopOracle, evalWithAnswerFn_bind, ih, bgsVerifyTopClimbF]
    dsimp only
    by_cases hk : k < 4
    · rw [dif_pos hk, dif_pos hk, eval_queryNodeHash, ordered_pair]
      rfl
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

def bgsOracle (d : HMsgDecoded) (uPath : Fin 4 → Node) (rounds : Fin 7 → BgsRound6Sig) (last : BgsRound5Sig) :
    OracleComp HashSpec Node := do
  let r0 ← bgsRoundsOracle d rounds last 8
  bgsTopOracle (bgsTree d) d.uIdx.val uPath (node129To128 r0) 4

theorem eval_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (rounds : Fin 7 → BgsRound6Sig) (last : BgsRound5Sig) :
    evalWithAnswerFn h (bgsOracle d uPath rounds last) = bgsVerifyF h d uPath rounds last := by
  rw [bgsOracle, evalWithAnswerFn_bind, eval_bgsRoundsOracle, eval_bgsTopOracle]
  rfl

def htOracle (t : Nat) (s : Sig) :
    List (Fin 4) → Node → OracleComp HashSpec (Option Node)
  | [], cur => pure (some cur)
  | l :: ls, cur => do
    let some r ← htLayerOracle t l (s.ht l) cur | return none
    htOracle t s ls r

def htVerify (h : Hash) (t : Nat) (s : Sig) : List (Fin 4) → Node → Option Node
  | [], cur => some cur
  | l :: ls, cur =>
    (v3VerifyHtLayerF h t l (s.ht l) cur).bind (htVerify h t s ls)

theorem eval_htOracle (h : Hash) (t : Nat) (s : Sig) (layers : List (Fin 4)) (cur : Node) :
    evalWithAnswerFn h (htOracle t s layers cur) = htVerify h t s layers cur := by
  induction layers generalizing cur with
  | nil => rfl
  | cons l ls ih =>
    rw [htOracle, evalWithAnswerFn_bind, eval_htLayerOracle, htVerify]
    cases v3VerifyHtLayerF h t l (s.ht l) cur with
    | none => rfl
    | some r => exact ih r

def acceptRoot (pk : PublicKey) (r : Option Node) : Bool :=
  match r with
  | none => false
  | some node => decide (node = unpackNode16 pk)

def verifyOracle (msg : Message) (pk : PublicKey) (s : Sig) : OracleComp HashSpec Bool := do
  let ans ← queryH (reqHMsg s.ctrFts.toNat s.rand msg)
  if !hmsgAccept ans then return false
  let d := decodeHMsg ans
  let b ← bgsOracle d s.uPath s.bgs6 s.bgs7
  if !bgsCanonical d s.bgs6 s.bgs7 then return false
  acceptRoot pk <$> htOracle d.treeIdx.val s [0, 1, 2, 3] b

private theorem htVerify_accept_cons (h : Hash) (t : Nat) (s : Sig) (p : PublicKey)
    (l : Fin 4) (ls : List (Fin 4)) (x : Node) :
    acceptRoot p (htVerify h t s (l :: ls) x) =
      match v3VerifyHtLayerF h t l (s.ht l) x with
      | none => false
      | some r => acceptRoot p (htVerify h t s ls r) := by
  rw [htVerify]
  cases v3VerifyHtLayerF h t l (s.ht l) x <;> rfl

private theorem htVerify_accept_nil (h : Hash) (t : Nat) (s : Sig) (p : PublicKey) (x : Node) :
    acceptRoot p (htVerify h t s [] x) = decide (x = unpackNode16 p) := rfl

private theorem htVerify_match (h : Hash) (t : Nat) (s : Sig) (p : PublicKey) (b : Node) :
    acceptRoot p (htVerify h t s [0, 1, 2, 3] b) =
      (match v3VerifyHtLayerF h t 0 (s.ht 0) b with
      | none => false
      | some r0 =>
        match v3VerifyHtLayerF h t 1 (s.ht 1) r0 with
        | none => false
        | some r1 =>
          match v3VerifyHtLayerF h t 2 (s.ht 2) r1 with
          | none => false
          | some r2 =>
            match v3VerifyHtLayerF h t 3 (s.ht 3) r2 with
            | none => false
            | some r3 => decide (r3 = unpackNode16 p)) := by
  simp only [htVerify_accept_cons, htVerify_accept_nil]

theorem eval_verifyOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) :
    evalWithAnswerFn h (verifyOracle msg pk s) = v3VerifyStructF h msg pk s := by
  unfold verifyOracle v3VerifyStructF
  rw [evalWithAnswerFn_bind, eval_queryH]
  dsimp only
  split
  · rfl
  · rw [evalWithAnswerFn_bind, eval_bgsOracle]
    split
    · rfl
    · rw [evalWithAnswerFn_map, eval_htOracle, htVerify_match]
      rfl

private theorem hashCalls_map {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_pure_bind, hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

theorem hashCalls_node (h : Hash) (q : Query) : hashCalls h (queryNodeHash q) = 1 := by
  rw [queryNodeHash, hashCalls_map, hashCalls_queryH]

theorem hashCalls_node129 (h : Hash) (q : Query) : hashCalls h (queryNodeHash129 q) = 1 := by
  rw [queryNodeHash129, hashCalls_map, hashCalls_queryH]

theorem hashCalls_stepNode (h : Hash) (st : Nat) (q : Query) : hashCalls h (queryStepNode st q) = 1 := by
  rw [queryStepNode, hashCalls_map, hashCalls_queryH]

theorem hashCalls_node128Lift (h : Hash) (q : Query) : hashCalls h (queryNodeHash128Lift q) = 1 := by
  rw [queryNodeHash128Lift, hashCalls_map, hashCalls_queryH]

theorem hashCalls_mergeNode (h : Hash) (wide : Bool) (q : Query) : hashCalls h (queryMergeNode wide q) = 1 := by
  rw [queryMergeNode, hashCalls_map, hashCalls_queryH]

theorem hashCalls_chain (h : Hash) (req : Nat → Node129 → Query) (x : Node129) (s n : Nat) :
    hashCalls h (chainOracle req x s n) = n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    rw [chainOracle, hashCalls_bind, hashCalls_stepNode, ih, Nat.add_comm]

theorem hashCalls_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    hashCalls h (gather n f) = ∑ j : Fin n, hashCalls h (f j) := by
  induction n with
  | zero => simp [gather, hashCalls_pure]
  | succ n ih =>
    simp only [gather, hashCalls_bind, hashCalls_pure, Nat.add_zero, Fin.sum_univ_succ, ih]

private def xmssHashes (l : Fin 4) (lf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => xmssHashes l lf k +
      if (lf / 2 ^ k) ^^^ 1 < xmssLevelCount (htN l) k then 1 else 0

theorem hashCalls_xmss_of_some (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) (k : Nat) (hk : k ≤ htH l)
    (out : Node) (ok : xmssClimbOptF h l tree lf leaf auth k = some out) :
    hashCalls h (xmssOracle l tree lf leaf auth k) = xmssHashes l lf k := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    rw [xmssClimbOptF] at ok
    rw [xmssOracle, hashCalls_bind, eval_xmssOracle, xmssHashes]
    cases hs : xmssClimbOptF h l tree lf leaf auth k with
    | none => rw [hs] at ok; cases ok
    | some x =>
      rw [ih (by omega) x hs]
      dsimp only
      rw [dif_pos (show k < htH l by omega)]
      split
      · rw [hashCalls_map, hashCalls_node]
      · rw [hashCalls_pure]

private theorem sibling_lt_of_even {i n : Nat} (hi : i < n) (even : n % 2 = 0) : i ^^^ 1 < n := by
  by_cases parity : i % 2 = 0
  · rw [sibling_even parity]; omega
  · rw [sibling_odd (by omega : i % 2 = 1)]; omega

private theorem xmssHashes_eq_mergeCount (l : Fin 4) (lf : Nat) :
    xmssHashes l lf (htH l) = xmssMergeCount l lf := by
  have gen (k : Nat) : xmssHashes l lf k =
      ∑ j : Fin k, if (lf / 2 ^ j.val) ^^^ 1 < xmssLevelCount (htN l) j.val then 1 else 0 := by
    induction k with
    | zero => simp [xmssHashes]
    | succ k ih =>
      rw [xmssHashes, ih, Fin.sum_univ_castSucc]
      rfl
  exact gen (htH l)

private theorem xmssHashes_actual (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    xmssHashes l (htLeafIdx t.val l) (htH l) =
      if l = 3 then xmssMergeCount 3 (htLeafIdx t.val 3) else htH l := by
  have within := htLeafIdx_lt_htN t l
  let lf := htLeafIdx t.val l
  change lf < htN l at within
  change xmssHashes l lf (htH l) = _
  have count (k : Nat) : lf / 2 ^ k < xmssLevelCount (htN l) k := by
    induction k with
    | zero => simpa [xmssLevelCount] using within
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, xmssLevelCount_succ_right]
      omega
  have full (k : Nat) (even : xmssLevelCount (htN l) k % 2 = 0) :
      lf / 2 ^ k ^^^ 1 < xmssLevelCount (htN l) k := sibling_lt_of_even (count k) even
  have eq (k : Nat) (all : ∀ j < k, xmssLevelCount (htN l) j % 2 = 0) :
      xmssHashes l lf k = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [xmssHashes, ih (fun j hj => all j (by omega)), if_pos (full k (all k (by omega)))]
  fin_cases l
  · exact eq _ (by intro j hj; have : j < 9 := hj; interval_cases j <;> decide)
  · exact eq _ (by intro j hj; have : j < 10 := hj; interval_cases j <;> decide)
  · exact eq _ (by intro j hj; have : j < 9 := hj; interval_cases j <;> decide)
  · exact xmssHashes_eq_mergeCount 3 lf

private def layerCost (t : Nat) (l : Fin 4) : Nat :=
  htL l * (htW l - 1) - htTargetSum l + 2 +
    if l = 3 then xmssMergeCount 3 (htLeafIdx t 3) else htH l

theorem hashCalls_htLayerOracle_of_some (h : Hash) (t : Fin HT_TOTAL_TREES) (l : Fin 4)
    (s : HtLayerSig l) (child root : Node)
    (ok : v3VerifyHtLayerF h t.val l s child = some root) :
    hashCalls h (htLayerOracle t.val l s child) = layerCost t.val l := by
  rw [← eval_htLayerOracle] at ok
  unfold htLayerOracle at ok ⊢
  rw [evalWithAnswerFn_bind, eval_queryH] at ok
  rw [hashCalls_bind, hashCalls_queryH, eval_queryH]
  let ans := h (reqWotsDigest l.val (htLeafIdx t.val l) s.ctr.toNat (htTreeAddr t.val l) child)
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  by_cases ha : wotsAnswer l ans = true
  · have no : ¬(!wotsAnswer l ans) = true := by simp [ha]
    rw [if_neg no] at ok ⊢
    by_cases hcan : decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi)) = true
    · have no2 : ¬(!decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) = true := by simp [hcan]
      rw [if_neg no2] at ok ⊢
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_xmssOracle] at ok
      rw [hashCalls_bind, hashCalls_gather, hashCalls_bind, hashCalls_node,
        hashCalls_xmss_of_some _ _ _ _ _ _ _ le_rfl _ ok, xmssHashes_actual]
      have hacc : wotsAccept l lo hi = true := by
        simp only [wotsAnswer, Bool.and_eq_true] at ha; exact ha.2
      simp only [wotsAccept, Bool.and_eq_true, decide_eq_true_eq] at hacc
      simp only [hashCalls_chain, layerCost]
      rw [verify_steps_sum _ _ _ hacc.1.2]
      omega
    · have yes2 : (!decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) = true := by simpa using hcan
      rw [if_pos yes2] at ok
      cases ok
  · have no : (!wotsAnswer l ans) = true := by simpa using ha
    rw [if_pos no] at ok
    cases ok

private def edgeCost6 (e : Fin 7 → Nat) : (k : Nat) → Nat
  | 0 => 0
  | k + 1 => if hk : k < 6 then
      edgeCost6 e k + bgsC6 ⟨5 - k, by omega⟩ + e ⟨5 - k, by omega⟩ + 1
    else edgeCost6 e k

theorem hashCalls_bgsEdge6 (h : Hash) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804)
    (sg : BgsRound6Sig) (leaf : Node129) (k : Nat) :
    hashCalls h (bgsEdgeOracle6 tree ri ow lf cw sg leaf k) = edgeCost6 (unrankCw6 cw) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle6, edgeCost6, hashCalls_bind, ih]
    by_cases hk : k < 6
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_mergeNode]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

private theorem bgsRoundCost6 (e : Fin 7 → Nat) (sum : (∑ j, e j) = 18) :
    e ⟨6, by decide⟩ + 1 + edgeCost6 e 6 = 59 := by
  have hsum : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 18 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at sum
    change e 0 + (e 1 + (e 2 + (e 3 + (e 4 + (e 5 + e 6))))) = 18 at sum
    omega
  change e 6 + 1 + (0 + 7 + e 5 + 1 + 7 + e 4 + 1 + 5 + e 3 + 1 +
    5 + e 2 + 1 + 5 + e 1 + 1 + 5 + e 0 + 1) = 59
  omega

theorem hashCalls_bgsRound6 (h : Hash) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804)
    (sg : BgsRound6Sig) (child : Node129) :
    hashCalls h (bgsRoundOracle6 tree ri ow lf cw sg child) = 59 := by
  rw [bgsRoundOracle6, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_node128Lift,
    hashCalls_bgsEdge6, ← Nat.add_assoc]
  exact bgsRoundCost6 (unrankCw6 cw) (unrankCw6_sum cw)

private def edgeCost5 (e : Fin 6 → Nat) : (k : Nat) → Nat
  | 0 => 0
  | k + 1 => if hk : k < 5 then
      edgeCost5 e k + bgsC5 ⟨4 - k, by omega⟩ + e ⟨4 - k, by omega⟩ + 1
    else edgeCost5 e k

theorem hashCalls_bgsEdge5 (h : Hash) (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404)
    (sg : BgsRound5Sig) (leaf : Node129) (k : Nat) :
    hashCalls h (bgsEdgeOracle5 tree ow lf cw sg leaf k) = edgeCost5 (unrankCw5 cw) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle5, edgeCost5, hashCalls_bind, ih]
    by_cases hk : k < 5
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_mergeNode]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

private theorem bgsRoundCost5 (e : Fin 6 → Nat) (sum : (∑ j, e j) = 22) :
    e ⟨5, by decide⟩ + 1 + edgeCost5 e 5 = 65 := by
  have hsum : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 = 22 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at sum
    change e 0 + (e 1 + (e 2 + (e 3 + (e 4 + e 5)))) = 22 at sum
    omega
  change e 5 + 1 + (0 + 9 + e 4 + 1 + 7 + e 3 + 1 + 7 + e 2 + 1 +
    7 + e 1 + 1 + 7 + e 0 + 1) = 65
  omega

theorem hashCalls_bgsRound5 (h : Hash) (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404)
    (sg : BgsRound5Sig) (child : Node129) :
    hashCalls h (bgsRoundOracle5 tree ow lf cw sg child) = 65 := by
  rw [bgsRoundOracle5, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_node128Lift,
    hashCalls_bgsEdge5, ← Nat.add_assoc]
  exact bgsRoundCost5 (unrankCw5 cw) (unrankCw5_sum cw)

theorem hashCalls_bgsRounds (h : Hash) (d : HMsgDecoded) (rounds : Fin 7 → BgsRound6Sig)
    (last : BgsRound5Sig) (k : Nat) (hk : k ≤ 8) :
    hashCalls h (bgsRoundsOracle d rounds last k) = if k = 0 then 0 else 65 + 59 * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsRoundsOracle, hashCalls_bind, ih (by omega)]
    by_cases hz : k = 0
    · subst k
      rw [dif_pos rfl, hashCalls_bgsRound5]
      decide
    · rw [dif_neg hz, dif_pos (show k < 8 by omega), hashCalls_bgsRound6, if_neg hz,
        if_neg (Nat.succ_ne_zero _)]
      omega

theorem hashCalls_bgsTop (h : Hash) (tree : BitVec 64) (u : Nat) (uPath : Fin 4 → Node)
    (r0 : Node) (k : Nat) (hk : k ≤ 4) : hashCalls h (bgsTopOracle tree u uPath r0 k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsTopOracle, hashCalls_bind, dif_pos (show k < 4 by omega), hashCalls_node, ih (by omega)]

theorem hashCalls_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (rounds : Fin 7 → BgsRound6Sig) (last : BgsRound5Sig) :
    hashCalls h (bgsOracle d uPath rounds last) = 482 := by
  rw [bgsOracle, hashCalls_bind, hashCalls_bgsRounds _ _ _ _ _ le_rfl,
    hashCalls_bgsTop _ _ _ _ _ _ le_rfl]
  decide

private theorem hashCalls_htOracle_of_some (h : Hash) (t : Fin HT_TOTAL_TREES) (s : Sig)
    (layers : List (Fin 4)) (x root : Node) (ok : htVerify h t.val s layers x = some root) :
    hashCalls h (htOracle t.val s layers x) = (layers.map (layerCost t.val)).sum := by
  induction layers generalizing x with
  | nil => rfl
  | cons l ls ih =>
    rw [htOracle, hashCalls_bind, eval_htLayerOracle]
    cases hs : v3VerifyHtLayerF h t.val l (s.ht l) x with
    | none =>
      rw [htVerify, hs] at ok
      cases ok
    | some r =>
      rw [htVerify, hs] at ok
      rw [hashCalls_htLayerOracle_of_some h t l (s.ht l) x r hs]
      exact congrArg (layerCost t.val l + ·) (ih r ok)

theorem hashCalls_verifyOracle_of_accept (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (ok : v3VerifyStructF h msg (v3KeygenF h sk) s = true) :
    hashCalls h (verifyOracle msg (v3KeygenF h sk) s) = verifyCallsF h msg s := by
  obtain ⟨accept, hcan, r0, r1, r2, path⟩ := verification_path h sk msg s ok
  let d := decipher h msg s
  let rb := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  let root := unpackNode16 (v3KeygenF h sk)
  let t := d.treeIdx
  obtain ⟨h0, h1, h2, h3⟩ := path
  change v3VerifyHtLayerF h t.val 0 (s.ht 0) rb = some r0 at h0
  change v3VerifyHtLayerF h t.val 1 (s.ht 1) r0 = some r1 at h1
  change v3VerifyHtLayerF h t.val 2 (s.ht 2) r1 = some r2 at h2
  change v3VerifyHtLayerF h t.val 3 (s.ht 3) r2 = some root at h3
  have layers : htVerify h t.val s [0, 1, 2, 3] rb = some root := by
    simp only [htVerify, h0, h1, h2, h3, Option.bind]
  have no : ¬(!hmsgAccept (h (reqHMsg s.ctrFts.toNat s.rand msg))) = true := by simp [accept]
  have noCan : ¬(!bgsCanonical d s.bgs6 s.bgs7) = true := by
    change ¬(!bgsCanonical (decipher h msg s) s.bgs6 s.bgs7) = true
    simp [hcan]
  unfold verifyOracle verifyCallsF
  rw [hashCalls_bind, hashCalls_queryH, eval_queryH]
  dsimp only
  rw [if_neg no, if_neg no]
  rw [show decodeHMsg (h (reqHMsg s.ctrFts.toNat s.rand msg)) = d from rfl]
  rw [if_neg noCan, hashCalls_bind, hashCalls_bgsOracle, eval_bgsOracle, if_neg noCan, hashCalls_map]
  rw [hashCalls_htOracle_of_some h t s _ rb root layers]
  change _ = 483 + (match v3VerifyHtLayerF h t.val 0 (s.ht 0) rb with
    | none => 1
    | some a => 464 + match v3VerifyHtLayerF h t.val 1 (s.ht 1) a with
      | none => 1
      | some b => 429 + match v3VerifyHtLayerF h t.val 2 (s.ht 2) b with
        | none => 1
        | some c => 545 + match v3VerifyHtLayerF h t.val 3 (s.ht 3) c with
          | none => 1
          | some _ => 419 + xmssMergeCount ⟨3, by decide⟩ (htLeafIdx t.val ⟨3, by decide⟩))
  simp only [h0, h1, h2, h3]
  have h3eq : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  simp [h3eq, layerCost, htL, htLLo, htLHi, htW, htTargetSum, htH]
  ring

section ResidualMonitor

open BlindCore (Blind Table Record)

variable {D : Type} [DecidableEq D]

abbrev ResidualCache := QueryCache HashSpec
abbrev MonitorState (D : Type) := Record D × Bool

/-- Each residual output test reads the same random oracle as an ordinary
    residual lookup. The private circuit operations are interpreted locally. -/
def worldMonitor (g : Table D) : QueryImpl (Blind D) (StateT (MonitorState D) (OracleComp World))
  | .inl (.inl w) => fun s => (fun x => (x, s)) <$> World.query w
  | .inl (.inr (.inl d)) => fun s => pure (g d, Function.update s.1 d (some (g d)), s.2)
  | .inl (.inr (.inr t)) => fun s => pure ((), s.1, s.2 || decide (t.Hit s.1 g))
  | .inr (q, target) => fun s =>
    (fun y : BitVec 256 => (y, s.1, s.2 || decide ((BlindCore.resolveTarget g target).Hit y))) <$>
      World.query (.inr q)

omit [DecidableEq D] in
/-- Each residual read uses an unassigned cache entry, and the final
    cache and output satisfy the supplied postcondition. -/
def Tracks {α : Type} (p : OracleComp (Blind D) α) (post : α → ResidualCache → Prop) :
    ResidualCache → Prop :=
  OracleComp.construct post (fun q _ k c =>
    match q with
    | .inl (.inl (.inr r)) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inr (r, _) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inl (.inl (.inl _)) => ∀ x, k x c
    | .inl (.inr _) => ∀ x, k x c) p

omit [DecidableEq D] in
abbrev FreshReads {α : Type} (p : OracleComp (Blind D) α) : ResidualCache → Prop :=
  Tracks p (fun _ _ => True)

private theorem monitorFixed {α : Type} (g : Table D) (residual : Hash) (p : OracleComp (Blind D) α)
    (s : MonitorState D) :
    simulateQ (SecTransfer.fixed residual) ((simulateQ (worldMonitor g) p).run s) =
      (simulateQ (BlindCore.fixedMonitor g residual) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind]
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe, bind_map_left]
        apply bind_congr
        intro x
        exact ih x s
      | inr r =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, map_pure, pure_bind]
        exact ih _ _
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
      | inr probe =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
    · obtain ⟨r, target⟩ := test
      simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
        BlindCore.fixedMonitor, map_pure, pure_bind]
      exact ih _ _

private theorem shared_bind {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β)
    (c : ResidualCache) :
    (simulateQ SecTransfer.shared (p >>= k)).run' c =
      (simulateQ SecTransfer.shared p).run c >>= fun x =>
        (simulateQ SecTransfer.shared (k x.1)).run' x.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

private theorem shared_map {α : Type} {q : World.Domain} (f : World.Range q → α) (c : ResidualCache) :
    (simulateQ SecTransfer.shared (f <$> World.query q : OracleComp World α)).run c =
      (fun x => (f x.1, x.2)) <$> (SecTransfer.shared q).run c := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]

/-- Memoizing the residual oracle leaves the blind law unchanged when its own
    cache already prevents repeated residual reads. -/
private theorem monitorShared {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (c : ResidualCache) (fresh : FreshReads p c) :
    (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) p).run s)).run' c =
      (simulateQ (BlindCore.monitor g) p).run s := by
  induction p using OracleComp.inductionOn generalizing s c with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, StateT.run'_eq, map_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, shared_bind]
    simp only [FreshReads, Tracks, construct_query_bind] at fresh
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, BlindCore.monitor, BlindCore.records,
          BlindCore.observe, bind_map_left]
        change (((fun x => (x, c)) <$> query (spec := unifSpec) n) >>= fun x =>
          (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) (k x.1)).run s)).run' x.2) = _
        rw [bind_map_left]
        exact bind_congr (fun x => ih x s c (fresh x))
      | inr r =>
        have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inl (.inl (.inr r)))).run s)).run c =
            (fun x : BitVec 256 × ResidualCache => ((x.1, s), x.2)) <$> (HashSpec.randomOracle r).run c :=
          shared_map (q := .inr r) (fun x => (x, s)) c
        rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
        simp only [BlindCore.monitor, BlindCore.records, BlindCore.observe, StateT.run,
          bind_map_left, bind_assoc, pure_bind]
        exact bind_congr (fun x => ih x s _ (fresh.2 x))
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih (g d) _ c (fresh (g d))
      | inr probe =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih () _ c (fresh ())
    · obtain ⟨r, target⟩ := test
      let next (x : BitVec 256) : MonitorState D := (s.1, s.2 || decide ((BlindCore.resolveTarget g target).Hit x))
      have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inr (r, target))).run s)).run c =
          (fun x : BitVec 256 × ResidualCache => ((x.1, next x.1), x.2)) <$> (HashSpec.randomOracle r).run c :=
        shared_map (q := .inr r) (fun x => (x, next x)) c
      rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
      simp only [BlindCore.monitor, StateT.run, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x (next x) _ (fresh.2 x))

/-- The probability law of a fresh residual execution can be evaluated
    with one fixed table covering every possible residual query. -/
theorem monitorEager {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (fresh : FreshReads p ∅)
    (queries : Finset Query) (covers : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run s) ⊆ queries) :
    𝒮[(simulateQ (BlindCore.monitor g) p).run s] =
      𝒮[($ᵗ (queries → BitVec 256)) >>= fun draws =>
        (simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ draws)) p).run s] := by
  rw [← monitorShared g p s ∅ fresh, SecTransfer.shared_eager _ queries covers ∅]
  exact evalSPMF_bind_congr' _ fun draws => congrArg (fun m => 𝒮[m]) (monitorFixed g _ p s)

end ResidualMonitor

end ShrincsGolfCandidate.V3.SecFinalTransfer
