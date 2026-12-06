import ShrincsGolfCandidate.F139_2846.SecBlindGame
import ShrincsGolfCandidate.F139_2846.Extraction

/-!
# F139_2846 Public Planting, Verifier Oracle Cost, and Residual Monitor

Provides:
- `fresh_of_distinct_labels`, `planting_law`, `referenceHash_eq_programmed`, `circuitOfDecoder`;
- `verifyOracle` matching `verifyStructF` and proving exact `hashCalls` = `verifyCallsF` on
  accepting signatures, including all twelve top merge trials;
- `worldMonitor`, `Tracks`, `FreshReads`, `monitorEager` bridging lazy and eager residual tables.
-/

namespace ShrincsGolfCandidate.F139_2846.SecFinalTransfer

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits DigitsCarry BgsCode Extraction SecCodec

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
      words i = low frame.site) :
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
      change (if frame.Matches low then low frame.site else residual q) =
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

/-- Local conditions for selecting each canonical request from its decoded input frame. -/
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

/-! ### `OracleComp HashSpec` model of `verifyStructF` and exact hash-call accounting -/

def queryH (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

theorem eval_queryH (h : Hash) (q : Query) : evalWithAnswerFn h (queryH q) = h q := rfl

theorem hashCalls_pure {α : Type} (h : Hash) (x : α) : hashCalls h (pure x) = 0 := rfl

theorem hashCalls_queryH (h : Hash) (q : Query) : hashCalls h (queryH q) = 1 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, hashCalls_pure, evalWithAnswerFn_pure, Nat.zero_add]
  | query_bind q f ih =>
    rw [bind_assoc]
    change 1 + hashCalls h (f (h q) >>= k) =
      1 + hashCalls h (f (h q)) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih (h q)]
    omega

private theorem hashCalls_map {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_pure_bind, hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

def queryNodeM (q : Query) : OracleComp HashSpec NodeM := loNodeM <$> queryH q
def queryNodeC (q : Query) : OracleComp HashSpec NodeC := loNodeC <$> queryH q
def queryMerkleWords (q : Query) : OracleComp HashSpec Node := merkleWords <$> queryH q

theorem eval_queryNodeM (h : Hash) (q : Query) : evalWithAnswerFn h (queryNodeM q) = loNodeM (h q) := rfl
theorem eval_queryNodeC (h : Hash) (q : Query) : evalWithAnswerFn h (queryNodeC q) = loNodeC (h q) := rfl
theorem eval_queryMerkleWords (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryMerkleWords q) = merkleWords (h q) := rfl

theorem hashCalls_nodeM (h : Hash) (q : Query) : hashCalls h (queryNodeM q) = 1 := by
  rw [queryNodeM, hashCalls_map, hashCalls_queryH]

theorem hashCalls_nodeC (h : Hash) (q : Query) : hashCalls h (queryNodeC q) = 1 := by
  rw [queryNodeC, hashCalls_map, hashCalls_queryH]

theorem hashCalls_merkleWords (h : Hash) (q : Query) : hashCalls h (queryMerkleWords q) = 1 := by
  rw [queryMerkleWords, hashCalls_map, hashCalls_queryH]

def chainOracle (req : Nat → NodeC → Query) (x : NodeC) (s : Nat) :
    Nat → OracleComp HashSpec NodeC
  | 0 => pure x
  | n + 1 => do
    let y ← queryNodeC (req s x)
    chainOracle req y (s + 1) n

theorem eval_chainOracle (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s n : Nat) :
    evalWithAnswerFn h (chainOracle req x s n) = chain h req x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    simp only [chainOracle, chain, evalWithAnswerFn_bind, eval_queryNodeC, ih]

theorem hashCalls_chain (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s n : Nat) :
    hashCalls h (chainOracle req x s n) = n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    rw [chainOracle, hashCalls_bind, hashCalls_nodeC, ih, Nat.add_comm]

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

theorem hashCalls_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    hashCalls h (gather n f) = ∑ j : Fin n, hashCalls h (f j) := by
  induction n with
  | zero => simp [gather, hashCalls_pure]
  | succ n ih =>
    simp only [gather, hashCalls_bind, hashCalls_pure, Nat.add_zero, Fin.sum_univ_succ, ih]

def xmssOracle (l : Fin 4) (tree : BitVec 64) (lf : Nat) (leaf : NodeM)
    (auth : Fin (htH l) → NodeM) : (k : Nat) → k ≤ htH l → OracleComp HashSpec NodeM
  | 0, _ => pure leaf
  | k + 1, hk => do
    let cur ← xmssOracle l tree lf leaf auth k (by omega)
    let i := lf / 2 ^ k
    let sib := auth ⟨k, by omega⟩
    queryNodeM (mergeRequestM (w0XmssNode l.val (k + 1) (i / 2)) tree (ordered i cur sib))

theorem eval_xmssOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Nat) (hk : k ≤ htH l) :
    evalWithAnswerFn h (xmssOracle l tree lf leaf auth k hk) =
      xmssClimbMF h l lf tree auth leaf k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle, evalWithAnswerFn_bind, ih, eval_queryNodeM]
    unfold xmssClimbMF
    simp only [mergeRequestM, reqXmssNode, ordered]

theorem hashCalls_xmssOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Nat) (hk : k ≤ htH l) :
    hashCalls h (xmssOracle l tree lf leaf auth k hk) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle, hashCalls_bind, ih, hashCalls_nodeM]

def xmssRootOracle (l : Fin 4) (tree : BitVec 64) (lf : Nat) (leaf : NodeM)
    (auth : Fin (htH l) → NodeM) : OracleComp HashSpec (BitVec 256) := do
  let h1 := htH l - 1
  let cur ← xmssOracle l tree lf leaf auth h1 (Nat.sub_le ..)
  let idx := lf / 2 ^ h1
  let sib := auth ⟨h1, by have := htH_pos l; omega⟩
  queryH (mergeRequestM (w0XmssNode l.val (htH l) 0) tree (ordered idx cur sib))

theorem eval_xmssRootOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) :
    evalWithAnswerFn h (xmssRootOracle l tree lf leaf auth) =
      let h1 := htH l - 1
      let cur := xmssClimbMF h l lf tree auth leaf h1 (Nat.sub_le ..)
      let idx := lf / 2 ^ h1
      let sib := auth ⟨h1, by have := htH_pos l; omega⟩
      let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      h (reqXmssNode l.val (htH l) 0 tree p.1 p.2) := by
  unfold xmssRootOracle
  rw [evalWithAnswerFn_bind, eval_xmssOracle, eval_queryH]
  dsimp only
  by_cases hp : lf / 2 ^ (htH l - 1) % 2 = 0 <;> simp [ordered, mergeRequestM, reqXmssNode, hp]

theorem hashCalls_xmssRootOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) :
    hashCalls h (xmssRootOracle l tree lf leaf auth) = htH l := by
  unfold xmssRootOracle
  rw [hashCalls_bind, hashCalls_xmssOracle, hashCalls_queryH]
  have := htH_pos l
  omega

def htPrefixOracle (pos : Nat) (l : Fin 4) (s : HtLayerSig l) (child : BitVec 256) :
    OracleComp HashSpec (Option NodeM) := do
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a ← queryH (reqWotsDigest l.val lf s.ctr tree child)
  if !wotsValidAns l a then return none
  let some auth0 := carrySplice l s.authQuot (wotsPayload l a) | return none
  let digits := unrankWots l (wotsRank l a)
  let ends ← gather (htL l) fun c =>
    chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c)
      (htW l - 1 - digits c) (digits c)
  let leaf ← queryNodeM (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)
  some <$> xmssOracle l tree lf leaf (authFromFirst l s auth0) (htH l - 1) (Nat.sub_le ..)

theorem eval_htPrefixOracle (h : Hash) (pos : Nat) (l : Fin 4) (s : HtLayerSig l) (child : BitVec 256) :
    evalWithAnswerFn h (htPrefixOracle pos l s child) = verifyHtPrefixF h pos l child s := by
  unfold htPrefixOracle verifyHtPrefixF
  dsimp only
  rw [evalWithAnswerFn_bind, eval_queryH]
  split
  · rfl
  · cases hsplice : carrySplice l s.authQuot
      (wotsPayload l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) child))) with
    | none => rfl
    | some auth0 =>
      dsimp only
      simp only [evalWithAnswerFn_bind, eval_gather, eval_chainOracle, wots_chain, eval_queryNodeM,
        evalWithAnswerFn_map, eval_xmssOracle]
      rfl

private theorem htLowerAuthIndex (l : Fin 4) (hl : l ≠ 3) : htH l - 2 < authCount l := by
  fin_cases l <;> first | exact (hl rfl).elim | decide

def htLayerOracle (pos : Nat) (l : Fin 4) (s : HtLayerSig l) (child : BitVec 256) (hl : l ≠ 3) :
    OracleComp HashSpec (Option (BitVec 256)) := do
  let some cur ← htPrefixOracle pos l s child | return none
  let side := htLeafIdx pos l / 2 ^ (htH l - 1)
  let pair := ordered side cur (s.auth ⟨htH l - 2, htLowerAuthIndex l hl⟩)
  some <$> queryH (reqXmssNode l.val (htH l) 0 (htTreeAddr pos l) pair.1 pair.2)

theorem eval_htLayerOracle (h : Hash) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) (hl : l ≠ 3) :
    evalWithAnswerFn h (htLayerOracle pos l s child hl) = verifyHtLayer256F h pos l child s hl := by
  unfold htLayerOracle verifyHtLayer256F
  rw [evalWithAnswerFn_bind, eval_htPrefixOracle]
  cases verifyHtPrefixF h pos l child s <;> rfl

theorem hashCalls_htPrefixOracle_of_some (h : Hash) (pos : Nat) (l : Fin 4)
    (s : HtLayerSig l) (child : BitVec 256) (cur : NodeM)
    (ok : verifyHtPrefixF h pos l child s = some cur) :
    hashCalls h (htPrefixOracle pos l s child) = 1 + htVerifyChains l + 1 + (htH l - 1) := by
  obtain ⟨valid, auth0, splice, _⟩ := verifyHtPrefixF_open h pos l child s cur ok
  unfold htPrefixOracle
  rw [hashCalls_bind, hashCalls_queryH, eval_queryH]
  simp only [valid, Bool.not_true, Bool.false_eq_true, if_false, splice]
  rw [hashCalls_bind, hashCalls_gather, hashCalls_bind, hashCalls_nodeM,
    hashCalls_map, hashCalls_xmssOracle]
  simp only [hashCalls_chain, verify_steps_sumC]
  omega

theorem hashCalls_htLayerOracle_of_some (h : Hash) (pos : Nat) (l : Fin 4)
    (s : HtLayerSig l) (child root : BitVec 256) (hl : l ≠ 3)
    (ok : verifyHtLayer256F h pos l child s hl = some root) :
    hashCalls h (htLayerOracle pos l s child hl) = 1 + htVerifyChains l + 1 + htH l := by
  unfold htLayerOracle verifyHtLayer256F at *
  rw [hashCalls_bind, eval_htPrefixOracle]
  cases hit : verifyHtPrefixF h pos l child s with
  | none => simp [hit] at ok
  | some cur =>
    rw [hashCalls_htPrefixOracle_of_some h pos l s child cur hit]
    simp only [hashCalls_map, hashCalls_queryH]
    have := htH_pos l
    omega

def bgsEdgeOracle4 (tree : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (leaf : NodeC) : Nat → OracleComp HashSpec NodeC
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle4 tree ri ow lf digs edges leaf k
    if hk : k < 4 then
      let d := 3 - k
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let i := lf / 2 ^ k
      let p ← chainOracle (chainRequest (w0BgsEdge ri ow d i) tree) cur 0 cap
      let s ← chainOracle (chainRequest (w0BgsEdge ri ow d (i ^^^ 1)) tree)
        (edges ⟨d, by omega⟩) (cap - dig) dig
      queryNodeC (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i p s))
    else pure cur

theorem eval_bgsEdgeOracle4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle4 tree ri ow lf digs edges leaf k) =
      bgsClimb4From h tree ri ow lf digs edges leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle4, evalWithAnswerFn_bind, ih, bgsClimb4From]
    by_cases hk : k < 4
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryNodeC, edge_chain, edge_chain]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

private def edgeCost4 (ri : Nat) (digs : Fin 4 → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if hk : k < 4 then
      edgeCost4 ri digs k + rowCap ri (3 - k) + digs ⟨3 - k, by omega⟩ + 1
    else edgeCost4 ri digs k

theorem hashCalls_bgsEdge4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC) (k : Nat) :
    hashCalls h (bgsEdgeOracle4 tree ri ow lf digs edges leaf k) = edgeCost4 ri digs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle4, edgeCost4, hashCalls_bind, ih]
    by_cases hk : k < 4
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_nodeC]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

def bgsRoundOracleGL4 (tree : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (child : NodeC) : OracleComp HashSpec NodeC := do
  let leaf ← queryNodeC (reqBgsLeaf ri ow lf tree zeroNodeC child)
  bgsEdgeOracle4 tree ri ow lf digs edges leaf 4

theorem eval_bgsRoundOracleGL4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (child : NodeC) :
    evalWithAnswerFn h (bgsRoundOracleGL4 tree ri ow lf digs edges child) =
      bgsClimbGL4C h tree ri ow lf digs edges child := by
  rw [bgsRoundOracleGL4, evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle4,
    ← bgsClimbGL4C_eq_from]

theorem hashCalls_bgsRoundGL4_0 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_N0) (edges : Fin 4 → NodeC) (child : NodeC) :
    hashCalls h (bgsRoundOracleGL4 tree 0 ow lf (r0Digit rk) edges child) = 52 := by
  rw [bgsRoundOracleGL4, hashCalls_bind, hashCalls_nodeC, hashCalls_bgsEdge4]
  have hsum : r0Digit rk 0 + r0Digit rk 1 + r0Digit rk 2 + r0Digit rk 3 = 14 := by
    simpa only [Fin.sum_univ_four] using r0Digit_sum rk
  change 1 + (0 + 9 + r0Digit rk 3 + 1 + 9 + r0Digit rk 2 + 1 + 8 + r0Digit rk 1 + 1 + 7 + r0Digit rk 0 + 1) = 52
  omega

theorem hashCalls_bgsRoundGL4_mid (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (h0 : ri ≠ 0) (h5 : ri ≠ 5) (h11 : ri ≠ 11)
    (rk : Fin BGS_NGL) (edges : Fin 4 → NodeC) (child : NodeC) :
    hashCalls h (bgsRoundOracleGL4 tree ri ow lf (rglDigit rk) edges child) = 43 := by
  rw [bgsRoundOracleGL4, hashCalls_bind, hashCalls_nodeC, hashCalls_bgsEdge4]
  have hsum : rglDigit rk 0 + rglDigit rk 1 + rglDigit rk 2 + rglDigit rk 3 = 11 := by
    simpa only [Fin.sum_univ_four] using rglDigit_sum rk
  have hrc : ∀ d, rowCap ri d = capListGL d := fun d => by simp [rowCap, h0, h5, h11]
  simp only [edgeCost4, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte, hrc]
  change 1 + (0 + 4 + rglDigit rk 3 + 1 + 8 + rglDigit rk 2 + 1 + 8 + rglDigit rk 1 + 1 + 7 + rglDigit rk 0 + 1) = 43
  omega

def bgsRoundOracleG4 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat)
    (sg : BgsRoundG4Sig) (child : NodeC) : OracleComp HashSpec NodeC := do
  let gDig := digs ⟨4, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard 5 ow lf) tree) sg.guard (capListG 4 - gDig) gDig
  let leaf ← queryNodeC (reqBgsLeaf 5 ow lf tree g child)
  bgsEdgeOracle4 tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leaf 4

theorem eval_bgsRoundOracleG4 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    evalWithAnswerFn h (bgsRoundOracleG4 tree ow lf digs sg child) =
      bgsClimbG4C h tree ow lf digs sg child := by
  rw [bgsRoundOracleG4, evalWithAnswerFn_bind, eval_chainOracle, guard_chain,
    evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle4, ← bgsClimbG4C_eq_from]

theorem hashCalls_bgsRoundG4 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_NG) (sg : BgsRoundG4Sig) (child : NodeC) :
    hashCalls h (bgsRoundOracleG4 tree ow lf (rgDigit rk) sg child) = 49 := by
  rw [bgsRoundOracleG4, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_nodeC,
    hashCalls_bgsEdge4]
  have hsum : rgDigit rk 0 + rgDigit rk 1 + rgDigit rk 2 + rgDigit rk 3 + rgDigit rk 4 = 14 := by
    simpa only [Fin.sum_univ_five] using rgDigit_sum rk
  change rgDigit rk 4 + (1 + (0 + 7 + rgDigit rk 3 + 1 + 8 + rgDigit rk 2 + 1 + 8 + rgDigit rk 1 + 1 + 7 + rgDigit rk 0 + 1)) = 49
  omega

def bgsEdgeOracle3 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 3 → Nat)
    (edges : Fin 3 → NodeC) (leaf : NodeC) : Nat → OracleComp HashSpec NodeC
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle3 tree ow lf digs edges leaf k
    if hk : k < 3 then
      let d := 2 - k
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let i := lf / 2 ^ k
      let p ← chainOracle (chainRequest (w0BgsEdge 11 ow d i) tree) cur 0 cap
      let s ← chainOracle (chainRequest (w0BgsEdge 11 ow d (i ^^^ 1)) tree)
        (edges ⟨d, by omega⟩) (cap - dig) dig
      queryNodeC (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i p s))
    else pure cur

theorem eval_bgsEdgeOracle3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leaf : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle3 tree ow lf digs edges leaf k) =
      bgsClimb3From h tree ow lf digs edges leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle3, evalWithAnswerFn_bind, ih, bgsClimb3From]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryNodeC, edge_chain, edge_chain]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

private def edgeCost3 (digs : Fin 3 → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if hk : k < 3 then
      edgeCost3 digs k + capListL (2 - k) + digs ⟨2 - k, by omega⟩ + 1
    else edgeCost3 digs k

theorem hashCalls_bgsEdge3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leaf : NodeC) (k : Nat) :
    hashCalls h (bgsEdgeOracle3 tree ow lf digs edges leaf k) = edgeCost3 digs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle3, edgeCost3, hashCalls_bind, ih]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_nodeC]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

def bgsRoundOracleG3 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat)
    (sg : BgsRoundG3Sig) : OracleComp HashSpec NodeC := do
  let gDig := digs ⟨3, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard (capListL 3 - gDig) gDig
  let leaf ← queryNodeC (reqBgsLeaf 11 ow lf tree g zeroNodeC)
  bgsEdgeOracle3 tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leaf 3

theorem eval_bgsRoundOracleG3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    evalWithAnswerFn h (bgsRoundOracleG3 tree ow lf digs sg) =
      bgsClimbG3C h tree ow lf digs sg := by
  rw [bgsRoundOracleG3, evalWithAnswerFn_bind, eval_chainOracle, guard_chain,
    evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle3, ← bgsClimbG3C_eq_from]

theorem hashCalls_bgsRoundG3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_NL) (sg : BgsRoundG3Sig) :
    hashCalls h (bgsRoundOracleG3 tree ow lf (rlDigit rk) sg) = 47 := by
  rw [bgsRoundOracleG3, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_nodeC,
    hashCalls_bgsEdge3]
  have hsum : rlDigit rk 0 + rlDigit rk 1 + rlDigit rk 2 + rlDigit rk 3 = 16 := by
    simpa only [Fin.sum_univ_four] using rlDigit_sum rk
  change rlDigit rk 3 + (1 + (0 + 10 + rlDigit rk 2 + 1 + 9 + rlDigit rk 1 + 1 + 8 + rlDigit rk 0 + 1)) = 47
  omega

def bgsTopOracleM (tree : BitVec 64) (u : Nat) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (leaf0 : NodeC) : Nat → OracleComp HashSpec NodeM
  | 0 => queryNodeM (mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree (ordered u leaf0 uPath0))
  | k + 1 => do
    let cur ← bgsTopOracleM tree u uPath0 uPath leaf0 k
    if hk : k < 3 then
      let idx := u / 2 ^ (k + 1)
      queryNodeM (mergeRequestM (w0BgsTopMerge (3 - k) (idx / 2)) tree
        (ordered idx cur (uPath ⟨k, by omega⟩)))
    else pure cur

theorem eval_bgsTopOracleM (h : Hash) (tree : BitVec 64) (u : Nat) (uPath0 : NodeC)
    (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsTopOracleM tree u uPath0 uPath leaf0 k) =
      bgsTopClimbM h tree u uPath0 uPath leaf0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsTopOracleM, evalWithAnswerFn_bind, ih, bgsTopClimbM]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, eval_queryNodeM]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

theorem hashCalls_bgsTopOracleM (h : Hash) (tree : BitVec 64) (u : Nat) (uPath0 : NodeC)
    (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (k : Nat) (hk : k ≤ 3) :
    hashCalls h (bgsTopOracleM tree u uPath0 uPath leaf0 k) = k + 1 := by
  induction k with
  | zero => exact hashCalls_nodeM ..
  | succ k ih =>
    rw [bgsTopOracleM, hashCalls_bind, ih (by omega), dif_pos (by omega), hashCalls_nodeM]

def bgsOracle (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    OracleComp HashSpec (BitVec 256) := do
  let tree := bgsTree d
  let c11 ← bgsRoundOracleG3 tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  let c10 ← bgsRoundOracleGL4 tree 10 (bgsOwner d ⟨10, by decide⟩).addr (d.edges11 ⟨10, by decide⟩).val (rglDigit (d.rkGL ⟨8, by decide⟩)) (bgsLo ⟨4, by decide⟩) c11
  let c9  ← bgsRoundOracleGL4 tree 9  (bgsOwner d ⟨9, by decide⟩).addr  (d.edges11 ⟨9, by decide⟩).val  (rglDigit (d.rkGL ⟨7, by decide⟩)) (bgsLo ⟨3, by decide⟩) c10
  let c8  ← bgsRoundOracleGL4 tree 8  (bgsOwner d ⟨8, by decide⟩).addr  (d.edges11 ⟨8, by decide⟩).val  (rglDigit (d.rkGL ⟨6, by decide⟩)) (bgsLo ⟨2, by decide⟩) c9
  let c7  ← bgsRoundOracleGL4 tree 7  (bgsOwner d ⟨7, by decide⟩).addr  (d.edges11 ⟨7, by decide⟩).val  (rglDigit (d.rkGL ⟨5, by decide⟩)) (bgsLo ⟨1, by decide⟩) c8
  let c6  ← bgsRoundOracleGL4 tree 6  (bgsOwner d ⟨6, by decide⟩).addr  (d.edges11 ⟨6, by decide⟩).val  (rglDigit (d.rkGL ⟨4, by decide⟩)) (bgsLo ⟨0, by decide⟩) c7
  let c5  ← bgsRoundOracleG4  tree    (bgsOwner d ⟨5, by decide⟩).addr  (d.edges11 ⟨5, by decide⟩).val  (rgDigit d.rkG5)                     bgs5                   c6
  let c4  ← bgsRoundOracleGL4 tree 4  (bgsOwner d ⟨4, by decide⟩).addr  (d.edges11 ⟨4, by decide⟩).val  (rglDigit (d.rkGL ⟨3, by decide⟩)) (bgsHi ⟨3, by decide⟩) c5
  let c3  ← bgsRoundOracleGL4 tree 3  (bgsOwner d ⟨3, by decide⟩).addr  (d.edges11 ⟨3, by decide⟩).val  (rglDigit (d.rkGL ⟨2, by decide⟩)) (bgsHi ⟨2, by decide⟩) c4
  let c2  ← bgsRoundOracleGL4 tree 2  (bgsOwner d ⟨2, by decide⟩).addr  (d.edges11 ⟨2, by decide⟩).val  (rglDigit (d.rkGL ⟨1, by decide⟩)) (bgsHi ⟨1, by decide⟩) c3
  let c1  ← bgsRoundOracleGL4 tree 1  (bgsOwner d ⟨1, by decide⟩).addr  (d.edges11 ⟨1, by decide⟩).val  (rglDigit (d.rkGL ⟨0, by decide⟩)) (bgsHi ⟨0, by decide⟩) c2
  let leaf0 ← bgsRoundOracleGL4 tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val (r0Digit d.rk0) bgs0 c1
  let c3top ← bgsTopOracleM tree d.uInit.val uPath0 uPath leaf0 3
  queryH (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (d.uInit.val / 16) c3top (uPath ⟨3, by decide⟩)))

theorem eval_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    evalWithAnswerFn h (bgsOracle d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL) =
      bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL := by
  unfold bgsOracle bgsVerifyF
  simp only [evalWithAnswerFn_bind, eval_bgsRoundOracleG3, eval_bgsRoundOracleGL4,
    eval_bgsRoundOracleG4, eval_bgsTopOracleM, eval_queryH]
  rw [bgsVerifyTopClimbF_eq_topClimbM]
  rfl

theorem hashCalls_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    hashCalls h (bgsOracle d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL) = 540 := by
  unfold bgsOracle
  simp only [hashCalls_bind, hashCalls_bgsRoundG3, hashCalls_bgsRoundG4,
    hashCalls_bgsRoundGL4_0, hashCalls_bgsTopOracleM _ _ _ _ _ _ 3 le_rfl, hashCalls_queryH]
  rw [hashCalls_bgsRoundGL4_mid _ _ 10 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 9 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 8 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 7 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 6 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 4 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 3 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 2 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 1 _ _ (by decide) (by decide) (by decide)]

def verifyTopOracle (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) :
    OracleComp HashSpec Bool := do
  let checks ← gather K_bf fun b => do
    let full := topCandidateNat q b payload
    let sib := nodeMOfNat (if full < M_A then full else 0)
    let pair := ordered (pos / 2 ^ 36) cur sib
    let a ← queryH (reqXmssNode 3 8 0 0#64 pair.1 pair.2)
    pure (decide (full < M_A) && decide (packNode16 (loNode a) = pk))
  pure (((List.finRange K_bf).map checks).any id)

theorem eval_verifyTopOracle (h : Hash) (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap)
    (cur : NodeM) : evalWithAnswerFn h (verifyTopOracle pk pos payload q cur) = verifyTopF h pk pos payload q cur := by
  simp only [verifyTopOracle, verifyTopF, evalWithAnswerFn_bind, eval_gather, eval_queryH, evalWithAnswerFn_pure]
  rfl

theorem hashCalls_verifyTopOracle (h : Hash) (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap)
    (cur : NodeM) : hashCalls h (verifyTopOracle pk pos payload q cur) = K_bf := by
  simp only [verifyTopOracle, hashCalls_bind, hashCalls_gather, hashCalls_queryH, hashCalls_pure, Nat.add_zero]
  simp

def verifyOracle (msg : Message) (pk : PublicKey) (s : Sig) : OracleComp HashSpec Bool := do
  if !s.validTail then return false
  let ans ← queryH (reqHMsgFolded s.salt msg)
  if !hmsgValid ans then return false
  let d := decodeHMsg ans
  let b ← bgsOracle d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  let some r0 ← htLayerOracle d.pos.val 0 (s.ht 0) b (by decide) | return false
  let some r1 ← htLayerOracle d.pos.val 1 (s.ht 1) r0 (by decide) | return false
  let some r2 ← htLayerOracle d.pos.val 2 (s.ht 2) r1 (by decide) | return false
  let some cur ← htPrefixOracle d.pos.val 3 (s.ht 3) r2 | return false
  verifyTopOracle pk d.pos.val (hmsgPayload ans) s.topQuot cur

theorem eval_verifyOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) :
    evalWithAnswerFn h (verifyOracle msg pk s) = verifyStructF h pk msg s := by
  unfold verifyOracle verifyStructF
  dsimp only
  split
  · rfl
  · rw [evalWithAnswerFn_bind, eval_queryH]
    split
    · rfl
    · rw [evalWithAnswerFn_bind, eval_bgsOracle, evalWithAnswerFn_bind, eval_htLayerOracle]
      simp only [bgsVerifySigF]
      set d := decodeHMsg (h (reqHMsgFolded s.salt msg))
      set t := d.pos.val
      set rb := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
      cases h0 : verifyHtLayer256F h t 0 rb (s.ht 0) (by decide) with
      | none => rfl
      | some r0 =>
        dsimp only
        rw [evalWithAnswerFn_bind, eval_htLayerOracle]
        cases h1 : verifyHtLayer256F h t 1 r0 (s.ht 1) (by decide) with
        | none => rfl
        | some r1 =>
          dsimp only
          rw [evalWithAnswerFn_bind, eval_htLayerOracle]
          cases h2 : verifyHtLayer256F h t 2 r1 (s.ht 2) (by decide) with
          | none => rfl
          | some r2 =>
            dsimp only
            rw [evalWithAnswerFn_bind, eval_htPrefixOracle]
            cases h3 : verifyHtPrefixF h t 3 r2 (s.ht 3) with
            | none => rfl
            | some cur => exact eval_verifyTopOracle ..

theorem hashCalls_verifyOracle_of_accept (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (ok : verifyStructF h (keygenF h sk) msg s = true) :
    hashCalls h (verifyOracle msg (keygenF h sk) s) = verifyCallsF h msg s := by
  obtain ⟨hv, valid, r0, r1, r2, cur, path⟩ := verification_path h sk msg s ok
  let ans := h (reqHMsgFolded s.salt msg)
  let d := decodeHMsg ans
  let rb := bgsVerifySigF h d s.toBgsSig
  let t := d.pos.val
  obtain ⟨h0, h1, h2, h3, _⟩ := path
  have hit0 : verifyHtLayer256F h t 0 rb (s.ht 0) (by decide) = some r0 := h0
  have hit1 : verifyHtLayer256F h t 1 r0 (s.ht 1) (by decide) = some r1 := h1
  have hit2 : verifyHtLayer256F h t 2 r1 (s.ht 2) (by decide) = some r2 := h2
  have hit3 : verifyHtPrefixF h t 3 r2 (s.ht 3) = some cur := h3
  have b (l : Fin 4) (sig : HtLayerSig l) (child : BitVec 256) (top : NodeM)
      (ok : verifyHtPrefixF h t l child sig = some top) :
      verifyHtCallsF h t l child sig =
        1 + (htVerifyChains l + 1 + (htH l - 1) + (if l = 3 then 0 else 1)) := by
    obtain ⟨ha, auth0, hs, _⟩ := verifyHtPrefixF_open h t l child sig top ok
    simp [verifyHtCallsF, ha, hs]
  have hasPrefix (l : Fin 4) (sig : HtLayerSig l) (child root : BitVec 256) (hl : l ≠ 3)
      (ok : verifyHtLayer256F h t l child sig hl = some root) :
      ∃ cur, verifyHtPrefixF h t l child sig = some cur := by
    cases hit : verifyHtPrefixF h t l child sig with
    | none => simp [verifyHtLayer256F, hit] at ok
    | some cur => exact ⟨cur, rfl⟩
  unfold verifyOracle verifyCallsF
  simp only [t, rb, d, ans, bgsVerifySigF] at hit0 hit1 hit2 hit3
  simp only [hv, valid, Bool.not_true, Bool.false_eq_true, if_false, hashCalls_bind, hashCalls_queryH,
    eval_queryH, hashCalls_bgsOracle, eval_bgsOracle, eval_htLayerOracle, eval_htPrefixOracle,
    bgsVerifySigF, hit0, hit1, hit2, hit3]
  change 1 + (540 + (hashCalls h (htLayerOracle t 0 (s.ht 0) rb (by decide)) +
    (hashCalls h (htLayerOracle t 1 (s.ht 1) r0 (by decide)) +
    (hashCalls h (htLayerOracle t 2 (s.ht 2) r1 (by decide)) +
      (hashCalls h (htPrefixOracle t 3 (s.ht 3) r2) +
        hashCalls h (verifyTopOracle (keygenF h sk) t (hmsgPayload ans) s.topQuot cur)))))) =
    1 + 540 + verifyHtCallsF h t 0 rb (s.ht 0) + verifyHtCallsF h t 1 r0 (s.ht 1) +
      verifyHtCallsF h t 2 r1 (s.ht 2) + verifyHtCallsF h t 3 r2 (s.ht 3) + K_bf
  rw [hashCalls_htLayerOracle_of_some h t 0 (s.ht 0) rb r0 (by decide) hit0,
    hashCalls_htLayerOracle_of_some h t 1 (s.ht 1) r0 r1 (by decide) hit1,
    hashCalls_htLayerOracle_of_some h t 2 (s.ht 2) r1 r2 (by decide) hit2,
    hashCalls_htPrefixOracle_of_some h t 3 (s.ht 3) r2 cur hit3, hashCalls_verifyTopOracle]
  rw [b 0 (s.ht 0) rb _ (hasPrefix 0 (s.ht 0) rb r0 (by decide) hit0).choose_spec,
    b 1 (s.ht 1) r0 _ (hasPrefix 1 (s.ht 1) r0 r1 (by decide) hit1).choose_spec,
    b 2 (s.ht 2) r1 _ (hasPrefix 2 (s.ht 2) r1 r2 (by decide) hit2).choose_spec,
    b 3 (s.ht 3) r2 cur hit3]
  decide

/-! ### Residual monitor: bridging lazy and eager residual oracle evaluation -/

section ResidualMonitor

open BlindCore (Blind Table Record)

variable {D : Type} [DecidableEq D]

abbrev ResidualCache := QueryCache HashSpec
abbrev MonitorState (D : Type) := Record D × Bool

def worldMonitor (g : Table D) : QueryImpl (Blind D) (StateT (MonitorState D) (OracleComp World))
  | .inl (.inl w) => fun s => (fun x => (x, s)) <$> World.query w
  | .inl (.inr (.inl d)) => fun s => pure (g d, Function.update s.1 d (some (g d)), s.2)
  | .inl (.inr (.inr t)) => fun s => pure ((), s.1, s.2 || decide (t.Hit s.1 g))
  | .inr (q, target) => fun s =>
    (fun y : BitVec 256 => (y, s.1, s.2 || decide ((BlindCore.resolveTarget g target).Matches y))) <$>
      World.query (.inr q)

omit [DecidableEq D] in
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
        apply bind_congr; intro x; exact ih x s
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
      let next (x : BitVec 256) : MonitorState D := (s.1, s.2 || decide ((BlindCore.resolveTarget g target).Matches x))
      have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inr (r, target))).run s)).run c =
          (fun x : BitVec 256 × ResidualCache => ((x.1, next x.1), x.2)) <$> (HashSpec.randomOracle r).run c :=
        shared_map (q := .inr r) (fun x => (x, next x)) c
      rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
      simp only [BlindCore.monitor, StateT.run, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x (next x) _ (fresh.2 x))

theorem monitorEager {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (fresh : FreshReads p ∅)
    (queries : Finset Query) (covers : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run s) ⊆ queries) :
    𝒮[(simulateQ (BlindCore.monitor g) p).run s] =
      𝒮[($ᵗ (queries → BitVec 256)) >>= fun draws =>
        (simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ draws)) p).run s] := by
  rw [← monitorShared g p s ∅ fresh, SecTransfer.shared_eager _ queries covers ∅]
  exact evalSPMF_bind_congr' _ fun draws => congrArg (fun m => 𝒮[m]) (monitorFixed g _ p s)

end ResidualMonitor

end ShrincsGolfCandidate.F139_2846.SecFinalTransfer
