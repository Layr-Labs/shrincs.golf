import ShrincsGolfCandidate.SecurityOccupancy

/-!
# Deterministic Forgery Contradiction (`verifySpec_fresh_contradiction`)

Proves that for ANY fixed total oracle `hash : Hash`, secret key `sk : SecretKey`, consistent
signing log `log`, and fresh `(msg*, sigBytes*) ∉ log` accepted by `verifySpec`, at least one of
the 5 explicit bad events MUST occur on the verifier's query trace `S`:
1. `BadDom3`: a 256-bit `qPrehash` collision against a signed message in `log`.
2. `BadBind`: a 128-bit target collision against a canonical honest query in Domains `{5..11}`.
3. `BadDom6Sec`: querying an unrevealed canonical `qForsLeaf` secret preimage.
4. `BadDom9Sec`: querying an unrevealed canonical `qWotsChain` secret preimage.
5. `BadDom4Cov`: querying a fresh Domain-4 digest with `powOk = true` whose 9 FORS leaves are all
   revealed by signing entries in `log`.
-/

namespace ShrincsGolfCandidate.SecurityContradiction

open ShrincsGolf OracleComp ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries
  ShrincsGolfCandidate.Spec ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.WotsCount

/-! ### Deterministic query trace along a fixed `Hash` -/

/-- The exact finite set of `HashSpec` queries evaluated by `oa` under `hash`. -/
noncomputable def queryTrace {α : Type} (hash : Hash) (oa : OracleComp HashSpec α) : Finset Query :=
  OracleComp.construct (fun _ => ∅) (fun q _ tails => insert q (tails (hash q))) oa

theorem queryTrace_pure {α : Type} (hash : Hash) (a : α) :
    queryTrace hash (pure a) = ∅ := rfl

theorem queryTrace_queryH (hash : Hash) (q : Query) :
    queryTrace hash (queryH q) = {q} := by
  unfold queryTrace queryH
  change insert q ∅ = {q}
  rfl

theorem queryTrace_hashNode (hash : Hash) (q : Query) :
    queryTrace hash (hashNode q) = {q} := by
  unfold hashNode
  change insert q ∅ = {q}
  rfl

theorem queryTrace_bind {α β : Type} (hash : Hash)
    (mx : OracleComp HashSpec α) (my : α → OracleComp HashSpec β) :
    queryTrace hash (mx >>= my) = queryTrace hash mx ∪ queryTrace hash (my (evalWithAnswerFn hash mx)) := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, queryTrace_pure, evalWithAnswerFn_pure, Finset.empty_union]
  | query_bind q k ih =>
    have h1 : queryTrace hash (((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) >>= my) =
        insert q (queryTrace hash (k (hash q) >>= my)) := rfl
    have h2 : queryTrace hash ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        insert q (queryTrace hash (k (hash q))) := rfl
    have h3 : evalWithAnswerFn hash ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        evalWithAnswerFn hash (k (hash q)) := by
      rw [evalWithAnswerFn_bind]; rfl
    rw [h1, h2, h3, ih (hash q), Finset.insert_union]

attribute [local irreducible] queryTrace

/-! ### Query constructor injectivity lemmas (Domains 3..11) -/

private theorem query1_word0_eq {w0 w1 w2 w3 w4 w5 w6 w7 v0 v1 v2 v3 v4 v5 v6 v7 : U64}
    (h : query1 w0 w1 w2 w3 w4 w5 w6 w7 = query1 v0 v1 v2 v3 v4 v5 v6 v7) :
    w0 = v0 ∧ w1 = v1 ∧ w2 = v2 ∧ w3 = v3 ∧ w4 = v4 ∧ w5 = v5 ∧ w6 = v6 ∧ w7 = v7 := by
  have hw : ∀ i : Fin (8 * (0 + 1)), queryWord (query1 w0 w1 w2 w3 w4 w5 w6 w7) i.val =
      queryWord (query1 v0 v1 v2 v3 v4 v5 v6 v7) i.val := fun i => congrArg (fun q => queryWord q i.val) h
  unfold query1 at hw
  simp_rw [queryWord_queryOfWords] at hw
  exact ⟨by simpa using hw ⟨0, by decide⟩, by simpa using hw ⟨1, by decide⟩,
    by simpa using hw ⟨2, by decide⟩, by simpa using hw ⟨3, by decide⟩,
    by simpa using hw ⟨4, by decide⟩, by simpa using hw ⟨5, by decide⟩,
    by simpa using hw ⟨6, by decide⟩, by simpa using hw ⟨7, by decide⟩⟩

private theorem node_eq_of_words {a b : Node} (hlo : nodeLo a = nodeLo b) (hhi : nodeHi a = nodeHi b) :
    a = b := by
  rw [← mkNode_eta a, ← mkNode_eta b, hlo, hhi]

private theorem bv256_eq_of_words {a b : BitVec 256}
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

theorem qMsgDigest_inj {c1 c2 : Nat} {r1 r2 : Node} {m1 m2 : BitVec 256}
    (hc1 : c1 < 2 ^ 32) (hc2 : c2 < 2 ^ 32)
    (h : qMsgDigest c1 r1 m1 = qMsgDigest c2 r2 m2) : c1 = c2 ∧ r1 = r2 ∧ m1 = m2 := by
  obtain ⟨hw0, _, hw2, hw3, hw4, hw5, hw6, hw7⟩ := query1_word0_eq h
  have hc : c1 = c2 := by
    have := congrArg hdrF3 hw0
    rw [hdrF3_hdr0, hdrF3_hdr0, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at this
    exact this
  exact ⟨hc, node_eq_of_words hw2 hw3, bv256_eq_of_words hw4 hw5 hw6 hw7⟩

theorem qWotsDigest_inj {l tree leaf c1 c2 : Nat} {r1 r2 : Node}
    (hc1 : c1 < 2 ^ 32) (hc2 : c2 < 2 ^ 32)
    (h : qWotsDigest l tree leaf c1 r1 = qWotsDigest l tree leaf c2 r2) : c1 = c2 ∧ r1 = r2 := by
  obtain ⟨hw0, _, hw2, hw3, _, _, _, _⟩ := query1_word0_eq h
  have hc : c1 = c2 := by
    have := congrArg hdrF3 hw0
    rw [hdrF3_hdr0, hdrF3_hdr0, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at this
    exact this
  exact ⟨hc, node_eq_of_words hw2 hw3⟩

theorem qForsLeaf_inj {tree0 leaf0 t idx : Nat} {s1 s2 : Node}
    (h : qForsLeaf tree0 leaf0 t idx s1 = qForsLeaf tree0 leaf0 t idx s2) : s1 = s2 := by
  obtain ⟨_, _, hw2, hw3, _, _, _, _⟩ := query1_word0_eq h
  exact node_eq_of_words hw2 hw3

theorem qForsNode_inj {tree0 leaf0 t hh idx : Nat} {l1 r1 l2 r2 : Node}
    (h : qForsNode tree0 leaf0 t hh idx l1 r1 = qForsNode tree0 leaf0 t hh idx l2 r2) :
    l1 = l2 ∧ r1 = r2 := by
  obtain ⟨_, _, hw2, hw3, hw4, hw5, _, _⟩ := query1_word0_eq h
  exact ⟨node_eq_of_words hw2 hw3, node_eq_of_words hw4 hw5⟩

theorem qForsCompress_inj {tree0 leaf0 : Nat} {rs1 rs2 : Fin FORS_TREES → Node}
    (h : qForsCompress tree0 leaf0 rs1 = qForsCompress tree0 leaf0 rs2) : rs1 = rs2 := by
  funext t
  have hlo : nodeLo (rs1 t) = nodeLo (rs2 t) := by
    have hw := congrArg (fun q => queryWord q (2 + 2 * t.val)) h
    unfold qForsCompress at hw
    have hlt : 2 + 2 * t.val < 8 * (2 + 1) := by have := t.isLt; dsimp [FORS_TREES] at this; omega
    rw [queryWord_queryOfWords (i := ⟨2 + 2 * t.val, hlt⟩),
        queryWord_queryOfWords (i := ⟨2 + 2 * t.val, hlt⟩)] at hw
    have hne0 : 2 + 2 * t.val ≠ 0 := by omega
    have hne1 : 2 + 2 * t.val ≠ 1 := by omega
    have hlt20 : 2 + 2 * t.val < 2 + 2 * FORS_TREES := by have := t.isLt; omega
    have hmod : (2 + 2 * t.val - 2) % 2 = 0 := by omega
    have hdiv : (2 + 2 * t.val - 2) / 2 = t.val := by omega
    dsimp only at hw
    simp only [hne0, hne1, hlt20, hmod, ↓reduceIte, ↓reduceDIte] at hw
    have hfin : (⟨(2 + 2 * t.val - 2) / 2, by have := t.isLt; omega⟩ : Fin FORS_TREES) = t := Fin.ext hdiv
    simpa only [hfin] using hw
  have hhi : nodeHi (rs1 t) = nodeHi (rs2 t) := by
    have hw := congrArg (fun q => queryWord q (2 + 2 * t.val + 1)) h
    unfold qForsCompress at hw
    have hlt : 2 + 2 * t.val + 1 < 8 * (2 + 1) := by have := t.isLt; dsimp [FORS_TREES] at this; omega
    rw [queryWord_queryOfWords (i := ⟨2 + 2 * t.val + 1, hlt⟩),
        queryWord_queryOfWords (i := ⟨2 + 2 * t.val + 1, hlt⟩)] at hw
    have hne0 : 2 + 2 * t.val + 1 ≠ 0 := by omega
    have hne1 : 2 + 2 * t.val + 1 ≠ 1 := by omega
    have hlt20 : 2 + 2 * t.val + 1 < 2 + 2 * FORS_TREES := by have := t.isLt; omega
    have hmod : (2 + 2 * t.val + 1 - 2) % 2 ≠ 0 := by omega
    have hdiv : (2 + 2 * t.val + 1 - 2) / 2 = t.val := by omega
    dsimp only at hw
    simp only [hne0, hne1, hlt20, hmod, ↓reduceIte, ↓reduceDIte] at hw
    have hfin : (⟨(2 + 2 * t.val + 1 - 2) / 2, by have := t.isLt; omega⟩ : Fin FORS_TREES) = t := Fin.ext hdiv
    simpa only [hfin] using hw
  exact node_eq_of_words hlo hhi

theorem qWotsChain_inj {l tree leaf chain step : Nat} {x1 x2 : Node}
    (h : qWotsChain l tree leaf chain step x1 = qWotsChain l tree leaf chain step x2) : x1 = x2 := by
  obtain ⟨_, _, hw2, hw3, _, _, _, _⟩ := query1_word0_eq h
  exact node_eq_of_words hw2 hw3

theorem qWotsCompress_inj {l tree leaf : Nat} {es1 es2 : Fin WOTS_LEN → Node}
    (h : qWotsCompress l tree leaf es1 = qWotsCompress l tree leaf es2) : es1 = es2 := by
  funext j
  have hlo : nodeLo (es1 j) = nodeLo (es2 j) := by
    have hw := congrArg (fun q => queryWord q (2 + 2 * j.val)) h
    unfold qWotsCompress at hw
    have hlt : 2 + 2 * j.val < 8 * (5 + 1) := by have := j.isLt; dsimp [WOTS_LEN] at this; omega
    rw [queryWord_queryOfWords (i := ⟨2 + 2 * j.val, hlt⟩),
        queryWord_queryOfWords (i := ⟨2 + 2 * j.val, hlt⟩)] at hw
    have hne0 : 2 + 2 * j.val ≠ 0 := by omega
    have hne1 : 2 + 2 * j.val ≠ 1 := by omega
    have hlt44 : 2 + 2 * j.val < 2 + 2 * WOTS_LEN := by have := j.isLt; omega
    have hmod : (2 + 2 * j.val - 2) % 2 = 0 := by omega
    have hdiv : (2 + 2 * j.val - 2) / 2 = j.val := by omega
    dsimp only at hw
    simp only [hne0, hne1, hlt44, hmod, ↓reduceIte, ↓reduceDIte] at hw
    have hfin : (⟨(2 + 2 * j.val - 2) / 2, by have := j.isLt; omega⟩ : Fin WOTS_LEN) = j := Fin.ext hdiv
    simpa only [hfin] using hw
  have hhi : nodeHi (es1 j) = nodeHi (es2 j) := by
    have hw := congrArg (fun q => queryWord q (2 + 2 * j.val + 1)) h
    unfold qWotsCompress at hw
    have hlt : 2 + 2 * j.val + 1 < 8 * (5 + 1) := by have := j.isLt; dsimp [WOTS_LEN] at this; omega
    rw [queryWord_queryOfWords (i := ⟨2 + 2 * j.val + 1, hlt⟩),
        queryWord_queryOfWords (i := ⟨2 + 2 * j.val + 1, hlt⟩)] at hw
    have hne0 : 2 + 2 * j.val + 1 ≠ 0 := by omega
    have hne1 : 2 + 2 * j.val + 1 ≠ 1 := by omega
    have hlt44 : 2 + 2 * j.val + 1 < 2 + 2 * WOTS_LEN := by have := j.isLt; omega
    have hmod : (2 + 2 * j.val + 1 - 2) % 2 ≠ 0 := by omega
    have hdiv : (2 + 2 * j.val + 1 - 2) / 2 = j.val := by omega
    dsimp only at hw
    simp only [hne0, hne1, hlt44, hmod, ↓reduceIte, ↓reduceDIte] at hw
    have hfin : (⟨(2 + 2 * j.val + 1 - 2) / 2, by have := j.isLt; omega⟩ : Fin WOTS_LEN) = j := Fin.ext hdiv
    simpa only [hfin] using hw
  exact node_eq_of_words hlo hhi

theorem qXmssNode_inj {l tree hh idx : Nat} {l1 r1 l2 r2 : Node}
    (h : qXmssNode l tree hh idx l1 r1 = qXmssNode l tree hh idx l2 r2) :
    l1 = l2 ∧ r1 = r2 := by
  obtain ⟨_, _, hw2, hw3, hw4, hw5, _, _⟩ := query1_word0_eq h
  exact ⟨node_eq_of_words hw2 hw3, node_eq_of_words hw4 hw5⟩

/-! ### Canonical honest values & queries for Domains 5..11 -/

/-- Canonical FORS secret leaf `sk_leaf(tree0, leaf0, t, idx)`. -/
def honForsSk (hash : Hash) (sk : SecretKey) (tree0 leaf0 t idx : Nat) : Node :=
  let ans := hash (qPrfFors tree0 leaf0 t (idx / 2) sk)
  if idx % 2 = 0 then hashLoNode ans else hashHiNode ans

/-- Canonical Domain-6 query for FORS leaf `(tree0, leaf0, t, idx)`. -/
def honForsLeafQ (hash : Hash) (sk : SecretKey) (tree0 leaf0 t idx : Nat) : Query :=
  qForsLeaf tree0 leaf0 t idx (honForsSk hash sk tree0 leaf0 t idx)

/-- Canonical FORS Merkle node at height `h`, index `idx`. -/
def honForsNodeVal (hash : Hash) (sk : SecretKey) (tree0 leaf0 t : Nat) : Nat → Nat → Node
  | 0, idx => hashLoNode (hash (honForsLeafQ hash sk tree0 leaf0 t idx))
  | h + 1, idx =>
      hashLoNode (hash (qForsNode tree0 leaf0 t (h + 1) idx
        (honForsNodeVal hash sk tree0 leaf0 t h (2 * idx))
        (honForsNodeVal hash sk tree0 leaf0 t h (2 * idx + 1))))

/-- Canonical Domain-7 query for FORS internal node at parent height `h + 1`, index `idx`. -/
def honForsNodeQ (hash : Hash) (sk : SecretKey) (tree0 leaf0 t h idx : Nat) : Query :=
  qForsNode tree0 leaf0 t (h + 1) idx
    (honForsNodeVal hash sk tree0 leaf0 t h (2 * idx))
    (honForsNodeVal hash sk tree0 leaf0 t h (2 * idx + 1))

/-- Canonical Domain-8 query for FORS root compression `(tree0, leaf0)`. -/
def honForsCompressQ (hash : Hash) (sk : SecretKey) (tree0 leaf0 : Nat) : Query :=
  qForsCompress tree0 leaf0 (fun t => honForsNodeVal hash sk tree0 leaf0 t.val FORS_HEIGHT 0)

/-- Canonical WOTS chain value at `(layer, tree, leaf, chain, step)`. -/
def honWotsChainVal (hash : Hash) (sk : SecretKey) (layer tree leaf chain : Nat) : Nat → Node
  | 0 =>
      let ans := hash (qPrfWots layer tree leaf (chain / 2) sk)
      if chain % 2 = 0 then hashLoNode ans else hashHiNode ans
  | step + 1 =>
      hashLoNode (hash (qWotsChain layer tree leaf chain step
        (honWotsChainVal hash sk layer tree leaf chain step)))

/-- Canonical Domain-9 query for WOTS chain step `(layer, tree, leaf, chain, step)`. -/
def honWotsChainQ (hash : Hash) (sk : SecretKey) (layer tree leaf chain step : Nat) : Query :=
  qWotsChain layer tree leaf chain step (honWotsChainVal hash sk layer tree leaf chain step)

/-- Canonical Domain-10 query for WOTS public key compression `(layer, tree, leaf)`. -/
def honWotsCompressQ (hash : Hash) (sk : SecretKey) (layer tree leaf : Nat) : Query :=
  qWotsCompress layer tree leaf (fun j => honWotsChainVal hash sk layer tree leaf j.val (wotsMaxDigit j.val))

/-- Canonical XMSS Merkle node at height `h`, index `idx`. -/
def honXmssNodeVal (hash : Hash) (sk : SecretKey) (layer tree : Nat) : Nat → Nat → Node
  | 0, leaf => hashLoNode (hash (honWotsCompressQ hash sk layer tree leaf))
  | h + 1, idx =>
      hashLoNode (hash (qXmssNode layer tree (h + 1) idx
        (honXmssNodeVal hash sk layer tree h (2 * idx))
        (honXmssNodeVal hash sk layer tree h (2 * idx + 1))))

/-- Canonical Domain-11 query for XMSS internal node at parent height `h + 1`, index `idx`. -/
def honXmssNodeQ (hash : Hash) (sk : SecretKey) (layer tree h idx : Nat) : Query :=
  qXmssNode layer tree (h + 1) idx
    (honXmssNodeVal hash sk layer tree h (2 * idx))
    (honXmssNodeVal hash sk layer tree h (2 * idx + 1))

/-- Canonical Domain-5 winning query for `(layer, idx)` when `grindWots` succeeds. -/
def honWotsDigestQ (hash : Hash) (sk : SecretKey) (layer idx : Nat) : Option Query :=
  let tree := idx / 2 ^ layerHp layer
  let leaf := idx % 2 ^ layerHp layer
  let root := canonicalChildRoot hash sk layer idx
  match evalWithAnswerFn hash (grindWots layer tree leaf root) with
  | some (wctr, _) => some (qWotsDigest layer tree leaf wctr.toNat root)
  | none => none

/-- Unified public tree address across Domains `{5, 6, 7, 8, 9, 10, 11}`. -/
inductive TreeAddr where
  | dom5 (layer tree leaf : Nat)
  | dom6 (tree0 leaf0 t idx : Nat)
  | dom7 (tree0 leaf0 t h idx : Nat)
  | dom8 (tree0 leaf0 : Nat)
  | dom9 (layer tree leaf chain step : Nat)
  | dom10 (layer tree leaf : Nat)
  | dom11 (layer tree h idx : Nat)
  deriving DecidableEq

/-- Extract the canonical `TreeAddr` from any query `q` in Domains `{5..11}`. -/
def queryAddr (q : Query) : Option TreeAddr :=
  let w0 := queryWord q 0
  let w1 := (queryWord q 1).toNat
  let d := hdrDom w0
  if d = 5 then some (.dom5 (hdrF1 w0) w1 (hdrF2 w0))
  else if d = 6 then some (.dom6 w1 (hdrF2 w0 % 512) (hdrF2 w0 / 512) (hdrF3 w0))
  else if d = 7 then some (.dom7 w1 (hdrF2 w0 % 512) (hdrF2 w0 / 512) (hdrF1 w0) (hdrF3 w0))
  else if d = 8 then some (.dom8 w1 (hdrF2 w0))
  else if d = 9 then some (.dom9 (hdrF1 w0) w1 (hdrF2 w0) (hdrF3 w0 / 256) (hdrF3 w0 % 256))
  else if d = 10 then some (.dom10 (hdrF1 w0) w1 (hdrF2 w0))
  else if d = 11 then some (.dom11 (hdrF1 w0) w1 (hdrF2 w0) (hdrF3 w0))
  else none

/-- The unique canonical honest query at address `a` (if defined). -/
def honQuery (hash : Hash) (sk : SecretKey) : TreeAddr → Option Query
  | .dom5 layer tree leaf => honWotsDigestQ hash sk layer (tree * 2 ^ layerHp layer + leaf)
  | .dom6 tree0 leaf0 t idx => some (honForsLeafQ hash sk tree0 leaf0 t idx)
  | .dom7 tree0 leaf0 t h idx => if h = 0 then none else some (honForsNodeQ hash sk tree0 leaf0 t (h - 1) idx)
  | .dom8 tree0 leaf0 => some (honForsCompressQ hash sk tree0 leaf0)
  | .dom9 layer tree leaf chain step => some (honWotsChainQ hash sk layer tree leaf chain step)
  | .dom10 layer tree leaf => some (honWotsCompressQ hash sk layer tree leaf)
  | .dom11 layer tree h idx => if h = 0 then none else some (honXmssNodeQ hash sk layer tree (h - 1) idx)

/-! ### `queryAddr` matches every constructor cleanly -/

private theorem queryWord0_query1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    queryWord (query1 w0 w1 w2 w3 w4 w5 w6 w7) 0 = w0 := by
  unfold query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩

private theorem queryWord1_query1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    queryWord (query1 w0 w1 w2 w3 w4 w5 w6 w7) 1 = w1 := by
  unfold query1; exact queryWord_queryOfWords (k := 0) _ ⟨1, by decide⟩

theorem queryAddr_qWotsDigest {l tree leaf c : Nat} {root : Node}
    (hl : l < 256) (ht : tree < 2 ^ 64) (hleaf : leaf < 65536) :
    queryAddr (qWotsDigest l tree leaf c root) = some (.dom5 l tree leaf) := by
  have hw0 : queryWord (qWotsDigest l tree leaf c root) 0 = hdr0 5 l leaf c := queryWord0_query1 ..
  have hw1 : queryWord (qWotsDigest l tree leaf c root) 1 = BitVec.ofNat 64 tree := queryWord1_query1 ..
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF1_hdr0, hdrF2_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 5 < 256), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hleaf]
  simp

theorem queryAddr_qForsLeaf {tree0 leaf0 t idx : Nat} {s : Node}
    (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hidx : idx < 2 ^ 32) :
    queryAddr (qForsLeaf tree0 leaf0 t idx s) = some (.dom6 tree0 leaf0 t idx) := by
  have hw0 : queryWord (qForsLeaf tree0 leaf0 t idx s) 0 = hdr0 6 0 (t * 512 + leaf0) idx := queryWord0_query1 ..
  have hw1 : queryWord (qForsLeaf tree0 leaf0 t idx s) 1 = BitVec.ofNat 64 tree0 := queryWord1_query1 ..
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF2_hdr0, hdrF3_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 6 < 256), Nat.mod_eq_of_lt ht0, Nat.mod_eq_of_lt hidx]
  have hlt : t * 512 + leaf0 < 65536 := by dsimp [FORS_TREES] at ht; omega
  rw [Nat.mod_eq_of_lt hlt]
  have hmod : (t * 512 + leaf0) % 512 = leaf0 := by omega
  have hdiv : (t * 512 + leaf0) / 512 = t := by omega
  simp [hmod, hdiv]

theorem queryAddr_qForsNode {tree0 leaf0 t h idx : Nat} {left right : Node}
    (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hh : h < 256) (hidx : idx < 2 ^ 32) :
    queryAddr (qForsNode tree0 leaf0 t h idx left right) = some (.dom7 tree0 leaf0 t h idx) := by
  have hw0 : queryWord (qForsNode tree0 leaf0 t h idx left right) 0 = hdr0 7 h (t * 512 + leaf0) idx := queryWord0_query1 ..
  have hw1 : queryWord (qForsNode tree0 leaf0 t h idx left right) 1 = BitVec.ofNat 64 tree0 := queryWord1_query1 ..
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF1_hdr0, hdrF2_hdr0, hdrF3_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 7 < 256), Nat.mod_eq_of_lt ht0, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hidx]
  have hlt : t * 512 + leaf0 < 65536 := by dsimp [FORS_TREES] at ht; omega
  rw [Nat.mod_eq_of_lt hlt]
  have hmod : (t * 512 + leaf0) % 512 = leaf0 := by omega
  have hdiv : (t * 512 + leaf0) / 512 = t := by omega
  simp [hmod, hdiv]

theorem queryAddr_qForsCompress {tree0 leaf0 : Nat} {rs : Fin FORS_TREES → Node}
    (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 65536) :
    queryAddr (qForsCompress tree0 leaf0 rs) = some (.dom8 tree0 leaf0) := by
  have hw0 : queryWord (qForsCompress tree0 leaf0 rs) 0 = hdr0 8 0 leaf0 0 := by
    unfold qForsCompress; exact queryWord_queryOfWords (k := 2) _ ⟨0, by decide⟩
  have hw1 : queryWord (qForsCompress tree0 leaf0 rs) 1 = BitVec.ofNat 64 tree0 := by
    unfold qForsCompress; exact queryWord_queryOfWords (k := 2) _ ⟨1, by decide⟩
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF2_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 256), Nat.mod_eq_of_lt ht0, Nat.mod_eq_of_lt hl0]
  simp

theorem queryAddr_qWotsChain {l tree leaf chain step : Nat} {x : Node}
    (hl : l < 256) (ht : tree < 2 ^ 64) (hleaf : leaf < 65536) (hc : chain < 2 ^ 24) (hs : step < 256) :
    queryAddr (qWotsChain l tree leaf chain step x) = some (.dom9 l tree leaf chain step) := by
  have hw0 : queryWord (qWotsChain l tree leaf chain step x) 0 = hdr0 9 l leaf (chain * 256 + step) := queryWord0_query1 ..
  have hw1 : queryWord (qWotsChain l tree leaf chain step x) 1 = BitVec.ofNat 64 tree := queryWord1_query1 ..
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF1_hdr0, hdrF2_hdr0, hdrF3_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 9 < 256), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hleaf]
  have hlt : chain * 256 + step < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (chain * 256 + step) / 256 = chain := by omega
  have hmod : (chain * 256 + step) % 256 = step := by omega
  simp [hdiv, hmod]

theorem queryAddr_qWotsCompress {l tree leaf : Nat} {es : Fin WOTS_LEN → Node}
    (hl : l < 256) (ht : tree < 2 ^ 64) (hleaf : leaf < 65536) :
    queryAddr (qWotsCompress l tree leaf es) = some (.dom10 l tree leaf) := by
  have hw0 : queryWord (qWotsCompress l tree leaf es) 0 = hdr0 10 l leaf 0 := by
    unfold qWotsCompress; exact queryWord_queryOfWords (k := 5) _ ⟨0, by decide⟩
  have hw1 : queryWord (qWotsCompress l tree leaf es) 1 = BitVec.ofNat 64 tree := by
    unfold qWotsCompress; exact queryWord_queryOfWords (k := 5) _ ⟨1, by decide⟩
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF1_hdr0, hdrF2_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 10 < 256), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hleaf]
  simp

theorem queryAddr_qXmssNode {l tree h idx : Nat} {left right : Node}
    (hl : l < 256) (ht : tree < 2 ^ 64) (hh : h < 65536) (hidx : idx < 2 ^ 32) :
    queryAddr (qXmssNode l tree h idx left right) = some (.dom11 l tree h idx) := by
  have hw0 : queryWord (qXmssNode l tree h idx left right) 0 = hdr0 11 l h idx := queryWord0_query1 ..
  have hw1 : queryWord (qXmssNode l tree h idx left right) 1 = BitVec.ofNat 64 tree := queryWord1_query1 ..
  unfold queryAddr; dsimp only
  rw [hw0, hw1, hdrDom_hdr0, hdrF1_hdr0, hdrF2_hdr0, hdrF3_hdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 11 < 256), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hidx]
  simp

attribute [local irreducible] qMsgDigest qWotsDigest qForsLeaf qForsNode qForsCompress
  qWotsChain qWotsCompress qXmssNode qPrehash

/-! ### Alignment between `hon*` definitions and `SpecCounts` canonical roots -/

private theorem nat_xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  cases b with
  | zero =>
    simp only [Nat.testBit_zero]
    split_ifs with h0
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [h0, h1]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n - 1) % 2 = 0 := by omega
      simp [h1, h2]
  | succ b =>
    rw [Nat.testBit_xor]
    have h0_1 : (1 : Nat).testBit (b + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [h0_1, Bool.xor_false]
    split_ifs with h0
    · rw [Nat.testBit_succ, Nat.testBit_succ, show (n + 1) / 2 = n / 2 by omega]
    · rw [Nat.testBit_succ, Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]

theorem honWotsChainVal_eq_evalChain (hash : Hash) (sk : SecretKey) (l tree leaf chain : Nat) :
    ∀ step : Nat,
      honWotsChainVal hash sk l tree leaf chain step =
        evalChain hash l tree leaf chain 0 step (honWotsChainVal hash sk l tree leaf chain 0) := by
  intro step
  induction step with
  | zero => rfl
  | succ step ih =>
    change hashLoNode (hash (qWotsChain l tree leaf chain step (honWotsChainVal hash sk l tree leaf chain step))) =
      evalChain hash l tree leaf chain 0 (step + 1) (honWotsChainVal hash sk l tree leaf chain 0)
    rw [ih, ← evalChain_add_zero hash l tree leaf chain step 1]
    rfl

/-- Generic recursive Merkle node value at height `h`, index `idx`. -/
def merkleNodeVal (hash : Hash) (pairQuery : Nat → Nat → Node → Node → Query)
    (leaves : Nat → Node) : Nat → Nat → Node
  | 0, idx => leaves idx
  | h + 1, idx =>
      hashLoNode (hash (pairQuery (h + 1) idx
        (merkleNodeVal hash pairQuery leaves h (2 * idx))
        (merkleNodeVal hash pairQuery leaves h (2 * idx + 1))))

theorem merkleRoot_eq_merkleNodeVal (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) (leaves : Nat → Node) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node),
      (∀ i : Fin (2 ^ H), nodes i = merkleNodeVal hash pairQuery leaves level i.val) →
      merkleRoot hash pairQuery H level nodes =
        merkleNodeVal hash pairQuery leaves (level + H) 0 := by
  intro H
  induction H with
  | zero =>
    intro level nodes hnodes
    rw [merkleRoot, hnodes ⟨0, by decide⟩, Nat.add_zero]
  | succ H ih =>
    intro level nodes hnodes
    rw [merkleRoot, show level + (H + 1) = (level + 1) + H by omega]
    apply ih (level + 1)
    intro i
    rw [hnodes ⟨2 * i.val, _⟩, hnodes ⟨2 * i.val + 1, _⟩]
    rfl

theorem eval_merkleReduce_auth_eq (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) (leaves : Nat → Node) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node) (target : Nat),
      target < 2 ^ H →
      (∀ i : Fin (2 ^ H), nodes i = merkleNodeVal hash pairQuery leaves level i.val) →
      ∀ k : Fin H,
        (evalWithAnswerFn hash (merkleReduce pairQuery H level nodes target)).2 k =
          merkleNodeVal hash pairQuery leaves (level + k.val) ((target / 2 ^ k.val) ^^^ 1) := by
  intro H
  induction H with
  | zero => intro _ _ _ _ _ k; exact Fin.elim0 k
  | succ H ih =>
    intro level nodes target hlt hnodes k
    have hrow : ∀ (rem idx : Nat) (acc : Fin (2 ^ H) → Node),
        idx + rem = 2 ^ H →
        (∀ j : Fin (2 ^ H), j.val < idx → acc j = merkleNodeVal hash pairQuery leaves (level + 1) j.val) →
        evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes rem idx acc) =
          fun j : Fin (2 ^ H) => merkleNodeVal hash pairQuery leaves (level + 1) j.val := by
      intro rem
      induction rem with
      | zero =>
        intro idx acc hsum hacc
        rw [merkleReduceRow, evalWithAnswerFn_pure]
        funext j; exact hacc j (by have := j.isLt; omega)
      | succ rem ihr =>
        intro idx acc hsum hacc
        have hi : idx < 2 ^ H := by omega
        rw [merkleReduceRow, dif_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        refine ihr (idx + 1) _ (by omega) fun j hj => ?_
        by_cases hji : j = ⟨idx, hi⟩
        · subst hji
          rw [Function.update_self, hnodes ⟨2 * idx, _⟩, hnodes ⟨2 * idx + 1, _⟩]
          rfl
        · rw [Function.update_of_ne hji]
          exact hacc j (by have : j.val ≠ idx := fun h => hji (Fin.ext h); omega)
    rw [merkleReduce, evalWithAnswerFn_bind, hrow (2 ^ H) 0 _ (Nat.zero_add _) (fun _ h => by omega),
      evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    dsimp only
    by_cases hk0 : k.val = 0
    · rw [dif_pos hk0, hnodes]
      dsimp only
      have hsib : (target ^^^ 1) < 2 ^ (H + 1) := by
        rw [nat_xor_one_eq]; split_ifs with h0
        · rw [Nat.pow_succ] at hlt ⊢; omega
        · omega
      rw [Nat.mod_eq_of_lt hsib, hk0, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    · rw [dif_neg hk0]
      have hdiv_lt : target >>> 1 < 2 ^ H := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.pow_succ] at hlt; omega
      have hrec := ih (level + 1) (fun j => merkleNodeVal hash pairQuery leaves (level + 1) j.val)
        (target >>> 1) hdiv_lt (fun _ => rfl) ⟨k.val - 1, by omega⟩
      rw [hrec]
      have hlev : level + 1 + (k.val - 1) = level + k.val := by omega
      have hidx : (target >>> 1) / 2 ^ (k.val - 1) = target / 2 ^ k.val := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_div_eq_div_mul,
          ← Nat.pow_succ', show (k.val - 1).succ = k.val by omega]
      rw [hlev, hidx]

theorem honWotsPk_eq_xmssLeafVal (hash : Hash) (sk : SecretKey) (l tree leaf : Nat) :
    hashLoNode (hash (honWotsCompressQ hash sk l tree leaf)) = xmssLeafVal hash l tree leaf sk := by
  unfold xmssLeafVal honWotsCompressQ
  exact congrArg (fun q => hashLoNode (hash q)) (congrArg (qWotsCompress l tree leaf) (funext fun j => by
    rw [honWotsChainVal_eq_evalChain]; rfl))

theorem honXmssNodeVal_eq_merkleNodeVal (hash : Hash) (sk : SecretKey) (l tree : Nat) :
    ∀ h idx : Nat,
      honXmssNodeVal hash sk l tree h idx =
        merkleNodeVal hash (qXmssNode l tree) (fun i => xmssLeafVal hash l tree i sk) h idx := by
  intro h
  induction h with
  | zero => intro idx; exact honWotsPk_eq_xmssLeafVal hash sk l tree idx
  | succ h ih =>
    intro idx
    rw [honXmssNodeVal, merkleNodeVal, ih, ih]

theorem honXmssRoot_eq_canonical (hash : Hash) (sk : SecretKey) (l tree : Nat) :
    honXmssNodeVal hash sk l tree (layerHp l) 0 = canonicalXmssRoot hash sk l tree := by
  unfold canonicalXmssRoot
  rw [merkleRoot_eq_merkleNodeVal hash (qXmssNode l tree) (fun i => xmssLeafVal hash l tree i sk)
    (layerHp l) 0 (fun i : Fin (2 ^ layerHp l) => xmssLeafVal hash l tree i.val sk) (fun _ => rfl),
    Nat.zero_add, honXmssNodeVal_eq_merkleNodeVal]

theorem honForsNodeVal_eq_merkleNodeVal (hash : Hash) (sk : SecretKey) (tree0 leaf0 t : Nat) :
    ∀ h idx : Nat,
      honForsNodeVal hash sk tree0 leaf0 t h idx =
        merkleNodeVal hash (qForsNode tree0 leaf0 t)
          (fun idx => forsLeafVal hash tree0 leaf0 t idx sk) h idx := by
  intro h
  induction h with
  | zero =>
    intro idx
    unfold honForsNodeVal honForsLeafQ honForsSk forsLeafVal forsSkNode merkleNodeVal
    rfl
  | succ h ih =>
    intro idx
    rw [honForsNodeVal, merkleNodeVal, ih, ih]

theorem honForsRoot_eq_canonical (hash : Hash) (sk : SecretKey) (tree0 leaf0 : Nat) :
    hashLoNode (hash (honForsCompressQ hash sk tree0 leaf0)) = canonicalForsRoot hash sk tree0 leaf0 := by
  unfold honForsCompressQ canonicalForsRoot
  exact congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsCompress tree0 leaf0) (funext fun t => by
    rw [merkleRoot_eq_merkleNodeVal hash (qForsNode tree0 leaf0 t.val)
      (fun idx => forsLeafVal hash tree0 leaf0 t.val idx sk) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t.val i.val sk) (fun _ => rfl),
      Nat.zero_add, honForsNodeVal_eq_merkleNodeVal]))

/-! ### Top-down Merkle climb inversion under `NoBindCollision` -/

/-- No target collision against canonical honest queries on query set `S`. -/
def NoBindCollision (hash : Hash) (sk : SecretKey) (S : Finset Query) : Prop :=
  ∀ q ∈ S, ∀ a : TreeAddr, queryAddr q = some a →
    ∀ qh, honQuery hash sk a = some qh →
      q ≠ qh → hashLoNode (hash q) ≠ hashLoNode (hash qh)

/-- General top-down climb inversion for XMSS Merkle paths (Domain 11). -/
theorem xmss_climb_invert (hash : Hash) (sk : SecretKey) (S : Finset Query)
    (hnb : NoBindCollision hash sk S)
    (l tree : Nat) (hl : l < HT_LAYERS) (ht : tree < 2 ^ 64) :
    ∀ (rem h : Nat) (cur : Node) (idx : Nat) (auth : Fin rem → Node),
      h + rem ≤ 16 →
      idx < 2 ^ (h + rem) →
      queryTrace hash (merkleClimb (qXmssNode l tree) rem h cur idx auth) ⊆ S →
      evalWithAnswerFn hash (merkleClimb (qXmssNode l tree) rem h cur idx auth) =
        honXmssNodeVal hash sk l tree (h + rem) (idx / 2 ^ rem) →
      cur = honXmssNodeVal hash sk l tree h idx ∧
      ∀ k : Fin rem,
        auth k = honXmssNodeVal hash sk l tree (h + k.val) ((idx / 2 ^ k.val) ^^^ 1) := by
  intro rem
  induction rem with
  | zero =>
    intro h cur idx auth _ _ _ heq
    rw [merkleClimb, evalWithAnswerFn_pure, Nat.add_zero, Nat.pow_zero, Nat.div_one] at heq
    exact ⟨heq, fun k => Fin.elim0 k⟩
  | succ rem ih =>
    intro h cur idx auth hmax hidx hsub heq
    rw [merkleClimb, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode] at heq
    rw [merkleClimb, queryTrace_bind, queryTrace_hashNode] at hsub
    have hshr : idx >>> 1 = idx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [hshr] at heq hsub
    let qStep := if idx % 2 = 0 then
        qXmssNode l tree (h + 1) (idx / 2) cur (auth ⟨0, Nat.succ_pos _⟩)
      else
        qXmssNode l tree (h + 1) (idx / 2) (auth ⟨0, Nat.succ_pos _⟩) cur
    have hq_mem : qStep ∈ S := by
      have h1 := hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at h1 ⊢; exact h1
      · rw [if_neg hmod] at h1 ⊢; exact h1
    have htail_sub : queryTrace hash (merkleClimb (qXmssNode l tree) rem (h + 1)
        (hashLoNode (hash qStep)) (idx / 2) (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ⊆ S := by
      have h1 := Finset.Subset.trans Finset.subset_union_right hsub
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at h1 ⊢; exact h1
      · rw [if_neg hmod] at h1 ⊢; exact h1
    have heq' : evalWithAnswerFn hash (merkleClimb (qXmssNode l tree) rem (h + 1)
        (hashLoNode (hash qStep)) (idx / 2) (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        honXmssNodeVal hash sk l tree ((h + 1) + rem) ((idx / 2) / 2 ^ rem) := by
      have hhr : h + (rem + 1) = (h + 1) + rem := by omega
      have hdiv : idx / 2 ^ (rem + 1) = (idx / 2) / 2 ^ rem := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hhr, hdiv] at heq
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at heq ⊢; exact heq
      · rw [if_neg hmod] at heq ⊢; exact heq
    have hidx_div : idx / 2 < 2 ^ (h + 1 + rem) := by
      have h1 : idx < 2 ^ (h + 1 + rem) * 2 := by
        have hpow : 2 ^ (h + 1 + rem) = 2 ^ (h + (rem + 1)) := by congr 1; omega
        rw [hpow]; omega
      exact Nat.div_lt_of_lt_mul (by omega)
    have hih := ih (h + 1) (hashLoNode (hash qStep)) (idx / 2)
      (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (by omega) hidx_div htail_sub heq'
    have hnode_eq : hashLoNode (hash qStep) = hashLoNode (hash (honXmssNodeQ hash sk l tree h (idx / 2))) := hih.1
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
    have hidx32 : idx / 2 < 2 ^ 32 := by
      have h16 : idx < 2 ^ 16 := lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) hmax)
      omega
    have hq_addr : queryAddr qStep = some (.dom11 l tree (h + 1) (idx / 2)) := by
      dsimp only [qStep]
      split_ifs <;> exact queryAddr_qXmssNode hl256 ht (by omega) hidx32
    have hq_hon : honQuery hash sk (.dom11 l tree (h + 1) (idx / 2)) =
        some (honXmssNodeQ hash sk l tree h (idx / 2)) := by
      simp [honQuery]
    have hq_eq : qStep = honXmssNodeQ hash sk l tree h (idx / 2) := by
      by_contra hne
      exact hnb qStep hq_mem (.dom11 l tree (h + 1) (idx / 2)) hq_addr _ hq_hon hne hnode_eq
    have hpair : cur = honXmssNodeVal hash sk l tree h idx ∧
        auth ⟨0, Nat.succ_pos _⟩ = honXmssNodeVal hash sk l tree h (idx ^^^ 1) := by
      by_cases hmod : idx % 2 = 0
      · dsimp only [qStep, honXmssNodeQ] at hq_eq
        rw [if_pos hmod] at hq_eq
        obtain ⟨hl_eq, hr_eq⟩ := qXmssNode_inj hq_eq
        have he0 : 2 * (idx / 2) = idx := by omega
        have he1 : 2 * (idx / 2) + 1 = idx ^^^ 1 := by
          rw [nat_xor_one_eq, if_pos hmod]; omega
        rw [he0] at hl_eq; rw [he1] at hr_eq
        exact ⟨hl_eq, hr_eq⟩
      · dsimp only [qStep, honXmssNodeQ] at hq_eq
        rw [if_neg hmod] at hq_eq
        obtain ⟨hl_eq, hr_eq⟩ := qXmssNode_inj hq_eq
        have he1 : 2 * (idx / 2) + 1 = idx := by omega
        have he0 : 2 * (idx / 2) = idx ^^^ 1 := by
          rw [nat_xor_one_eq, if_neg hmod]; omega
        rw [he0] at hl_eq; rw [he1] at hr_eq
        exact ⟨hr_eq, hl_eq⟩
    refine ⟨hpair.1, fun k => ?_⟩
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
      rw [hk0]; simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]; exact hpair.2
    | succ k' =>
      have hk'_lt : k' < rem := by have := k.isLt; omega
      have h1 := hih.2 ⟨k', hk'_lt⟩
      have hkeq : (⟨k' + 1, Nat.succ_lt_succ hk'_lt⟩ : Fin (rem + 1)) = k := Fin.ext hk.symm
      rw [hkeq] at h1
      have hidx_k : (idx / 2) / 2 ^ k' = idx / 2 ^ (k' + 1) := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      have hhk : h + 1 + k' = h + (k' + 1) := by omega
      rw [hidx_k, hhk] at h1
      exact h1

/-- Top-down climb inversion for FORS Merkle paths (Domain 7). -/
theorem fors_climb_invert (hash : Hash) (sk : SecretKey) (S : Finset Query)
    (hnb : NoBindCollision hash sk S)
    (tree0 leaf0 t : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) :
    ∀ (rem h : Nat) (cur : Node) (idx : Nat) (auth : Fin rem → Node),
      h + rem ≤ 16 →
      idx < 2 ^ (h + rem) →
      queryTrace hash (merkleClimb (qForsNode tree0 leaf0 t) rem h cur idx auth) ⊆ S →
      evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 t) rem h cur idx auth) =
        honForsNodeVal hash sk tree0 leaf0 t (h + rem) (idx / 2 ^ rem) →
      cur = honForsNodeVal hash sk tree0 leaf0 t h idx ∧
      ∀ k : Fin rem,
        auth k = honForsNodeVal hash sk tree0 leaf0 t (h + k.val) ((idx / 2 ^ k.val) ^^^ 1) := by
  intro rem
  induction rem with
  | zero =>
    intro h cur idx auth _ _ _ heq
    rw [merkleClimb, evalWithAnswerFn_pure, Nat.add_zero, Nat.pow_zero, Nat.div_one] at heq
    exact ⟨heq, fun k => Fin.elim0 k⟩
  | succ rem ih =>
    intro h cur idx auth hmax hidx hsub heq
    rw [merkleClimb, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode] at heq
    rw [merkleClimb, queryTrace_bind, queryTrace_hashNode] at hsub
    have hshr : idx >>> 1 = idx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [hshr] at heq hsub
    let qStep := if idx % 2 = 0 then
        qForsNode tree0 leaf0 t (h + 1) (idx / 2) cur (auth ⟨0, Nat.succ_pos _⟩)
      else
        qForsNode tree0 leaf0 t (h + 1) (idx / 2) (auth ⟨0, Nat.succ_pos _⟩) cur
    have hq_mem : qStep ∈ S := by
      have h1 := hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at h1 ⊢; exact h1
      · rw [if_neg hmod] at h1 ⊢; exact h1
    have htail_sub : queryTrace hash (merkleClimb (qForsNode tree0 leaf0 t) rem (h + 1)
        (hashLoNode (hash qStep)) (idx / 2) (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ⊆ S := by
      have h1 := Finset.Subset.trans Finset.subset_union_right hsub
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at h1 ⊢; exact h1
      · rw [if_neg hmod] at h1 ⊢; exact h1
    have heq' : evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 t) rem (h + 1)
        (hashLoNode (hash qStep)) (idx / 2) (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        honForsNodeVal hash sk tree0 leaf0 t ((h + 1) + rem) ((idx / 2) / 2 ^ rem) := by
      have hhr : h + (rem + 1) = (h + 1) + rem := by omega
      have hdiv : idx / 2 ^ (rem + 1) = (idx / 2) / 2 ^ rem := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hhr, hdiv] at heq
      dsimp only [qStep]; by_cases hmod : idx % 2 = 0
      · rw [if_pos hmod] at heq ⊢; exact heq
      · rw [if_neg hmod] at heq ⊢; exact heq
    have hidx_div : idx / 2 < 2 ^ (h + 1 + rem) := by
      have h1 : idx < 2 ^ (h + 1 + rem) * 2 := by
        have hpow : 2 ^ (h + 1 + rem) = 2 ^ (h + (rem + 1)) := by congr 1; omega
        rw [hpow]; omega
      exact Nat.div_lt_of_lt_mul (by omega)
    have hih := ih (h + 1) (hashLoNode (hash qStep)) (idx / 2)
      (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (by omega) hidx_div htail_sub heq'
    have hnode_eq : hashLoNode (hash qStep) = hashLoNode (hash (honForsNodeQ hash sk tree0 leaf0 t h (idx / 2))) := hih.1
    have hidx32 : idx / 2 < 2 ^ 32 := by
      have h16 : idx < 2 ^ 16 := lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) hmax)
      omega
    have hq_addr : queryAddr qStep = some (.dom7 tree0 leaf0 t (h + 1) (idx / 2)) := by
      dsimp only [qStep]
      split_ifs <;> exact queryAddr_qForsNode ht0 hl0 ht (by omega) hidx32
    have hq_hon : honQuery hash sk (.dom7 tree0 leaf0 t (h + 1) (idx / 2)) =
        some (honForsNodeQ hash sk tree0 leaf0 t h (idx / 2)) := by
      simp [honQuery]
    have hq_eq : qStep = honForsNodeQ hash sk tree0 leaf0 t h (idx / 2) := by
      by_contra hne
      exact hnb qStep hq_mem (.dom7 tree0 leaf0 t (h + 1) (idx / 2)) hq_addr _ hq_hon hne hnode_eq
    have hpair : cur = honForsNodeVal hash sk tree0 leaf0 t h idx ∧
        auth ⟨0, Nat.succ_pos _⟩ = honForsNodeVal hash sk tree0 leaf0 t h (idx ^^^ 1) := by
      by_cases hmod : idx % 2 = 0
      · dsimp only [qStep, honForsNodeQ] at hq_eq
        rw [if_pos hmod] at hq_eq
        obtain ⟨hl_eq, hr_eq⟩ := qForsNode_inj hq_eq
        have he0 : 2 * (idx / 2) = idx := by omega
        have he1 : 2 * (idx / 2) + 1 = idx ^^^ 1 := by
          rw [nat_xor_one_eq, if_pos hmod]; omega
        rw [he0] at hl_eq; rw [he1] at hr_eq
        exact ⟨hl_eq, hr_eq⟩
      · dsimp only [qStep, honForsNodeQ] at hq_eq
        rw [if_neg hmod] at hq_eq
        obtain ⟨hl_eq, hr_eq⟩ := qForsNode_inj hq_eq
        have he1 : 2 * (idx / 2) + 1 = idx := by omega
        have he0 : 2 * (idx / 2) = idx ^^^ 1 := by
          rw [nat_xor_one_eq, if_neg hmod]; omega
        rw [he0] at hl_eq; rw [he1] at hr_eq
        exact ⟨hr_eq, hl_eq⟩
    refine ⟨hpair.1, fun k => ?_⟩
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
      rw [hk0]; simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]; exact hpair.2
    | succ k' =>
      have hk'_lt : k' < rem := by have := k.isLt; omega
      have h1 := hih.2 ⟨k', hk'_lt⟩
      have hkeq : (⟨k' + 1, Nat.succ_lt_succ hk'_lt⟩ : Fin (rem + 1)) = k := Fin.ext hk.symm
      rw [hkeq] at h1
      have hidx_k : (idx / 2) / 2 ^ k' = idx / 2 ^ (k' + 1) := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      have hhk : h + 1 + k' = h + (k' + 1) := by omega
      rw [hidx_k, hhk] at h1
      exact h1

/-- Top-down WOTS chain inversion (Domain 9): recovers starting element AND witnesses that the first
step query `honWotsChainQ ... start` was actually made whenever `steps > 0`. -/
theorem wotsChain_invert (hash : Hash) (sk : SecretKey) (S : Finset Query)
    (hnb : NoBindCollision hash sk S)
    (l tree leaf chain : Nat) (hl : l < HT_LAYERS) (ht : tree < 2 ^ 64)
    (hleaf : leaf < 65536) (hc : chain < WOTS_LEN) :
    ∀ (steps start : Nat) (x : Node),
      start + steps < 256 →
      queryTrace hash (wotsChain l tree leaf chain start steps x) ⊆ S →
      evalWithAnswerFn hash (wotsChain l tree leaf chain start steps x) =
        honWotsChainVal hash sk l tree leaf chain (start + steps) →
      x = honWotsChainVal hash sk l tree leaf chain start ∧
      (0 < steps → honWotsChainQ hash sk l tree leaf chain start ∈ S) := by
  intro steps
  induction steps with
  | zero =>
    intro start x _ _ heq
    rw [wotsChain, evalWithAnswerFn_pure, Nat.add_zero] at heq
    exact ⟨heq, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ steps ih =>
    intro start x hmax hsub heq
    rw [wotsChain, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode] at heq
    rw [wotsChain, queryTrace_bind, queryTrace_hashNode] at hsub
    have hq_mem : qWotsChain l tree leaf chain start x ∈ S :=
      hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have htail_sub : queryTrace hash (wotsChain l tree leaf chain (start + 1) steps
        (hashLoNode (hash (qWotsChain l tree leaf chain start x)))) ⊆ S :=
      Finset.Subset.trans Finset.subset_union_right hsub
    have hadd : start + (steps + 1) = (start + 1) + steps := by omega
    rw [hadd] at heq
    have hih := ih (start + 1) (hashLoNode (hash (qWotsChain l tree leaf chain start x)))
      (by omega) htail_sub heq
    have hstep_eq : hashLoNode (hash (qWotsChain l tree leaf chain start x)) =
        hashLoNode (hash (honWotsChainQ hash sk l tree leaf chain start)) := hih.1
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
    have hc24 : chain < 2 ^ 24 := by dsimp [WOTS_LEN] at hc; omega
    have hq_addr : queryAddr (qWotsChain l tree leaf chain start x) =
        some (.dom9 l tree leaf chain start) :=
      queryAddr_qWotsChain hl256 ht hleaf hc24 (by omega)
    have hq_eq : qWotsChain l tree leaf chain start x =
        honWotsChainQ hash sk l tree leaf chain start := by
      by_contra hne
      exact hnb _ hq_mem (.dom9 l tree leaf chain start) hq_addr _ rfl hne hstep_eq
    have hx_eq : x = honWotsChainVal hash sk l tree leaf chain start :=
      qWotsChain_inj hq_eq
    refine ⟨hx_eq, fun _ => ?_⟩
    rwa [hq_eq] at hq_mem

/-! ### Exact canonical characterization of honest `signSpec` outputs -/

/-- Canonical signing digest for `(sk, msg, sig)`. -/
def honSignDig (hash : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) : BitVec 256 :=
  hash (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) msg)))

/-- Exact canonical signature fields produced by `evalWithAnswerFn hash (signSpec sk msg) = some sig`. -/
structure HonestSignWitness (hash : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) : Prop where
  r_eq : sig.r = hashLoNode (hash (qPrfMsg sk msg))
  pow_eq : evalWithAnswerFn hash (grindPow sig.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) msg))) =
    some (sig.gCtr, honSignDig hash sk msg sig)
  pow_ok : powOk (honSignDig hash sk msg sig) = true
  forsSk_eq : ∀ t : Fin FORS_TREES,
    sig.forsSk t = honForsSk hash sk (layerTree (digestPos (honSignDig hash sk msg sig)) 0)
      (layerLeaf (digestPos (honSignDig hash sk msg sig)) 0)
      t.val (digestForsIdx (honSignDig hash sk msg sig) t.val)
  forsAuth_eq : ∀ (t : Fin FORS_TREES) (k : Fin FORS_HEIGHT),
    sig.forsAuth t k = honForsNodeVal hash sk (layerTree (digestPos (honSignDig hash sk msg sig)) 0)
      (layerLeaf (digestPos (honSignDig hash sk msg sig)) 0)
      t.val k.val ((digestForsIdx (honSignDig hash sk msg sig) t.val / 2 ^ k.val) ^^^ 1)
  wots_layer : ∀ l : Fin HT_LAYERS,
    ∃ d_l : Node,
      evalWithAnswerFn hash (grindWots l.val (layerTree (digestPos (honSignDig hash sk msg sig)) l.val)
        (layerLeaf (digestPos (honSignDig hash sk msg sig)) l.val)
        (canonicalChildRoot hash sk l.val (layerGlobalLeaf (digestPos (honSignDig hash sk msg sig)) l.val))) =
          some (sig.wctr l, d_l) ∧
      (∀ j : Fin WOTS_LEN,
        sig.wotsSig l j = honWotsChainVal hash sk l.val (layerTree (digestPos (honSignDig hash sk msg sig)) l.val)
          (layerLeaf (digestPos (honSignDig hash sk msg sig)) l.val) j.val (wotsDigit d_l j.val)) ∧
      (∀ k : Fin (layerHp l.val),
        sig.htAuth l k = honXmssNodeVal hash sk l.val (layerTree (digestPos (honSignDig hash sk msg sig)) l.val)
          k.val ((layerLeaf (digestPos (honSignDig hash sk msg sig)) l.val / 2 ^ k.val) ^^^ 1))

private theorem eval_bind_eq' {α β : Type} (hash : Hash)
    (ma : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) (a : α)
    (ha : evalWithAnswerFn hash ma = a) :
    evalWithAnswerFn hash (ma >>= f) = evalWithAnswerFn hash (f a) := by
  rw [evalWithAnswerFn_bind, ha]

private theorem forsTreeRes_def' (hash : Hash) (tree0 leaf0 t idx : Nat) (sk : SecretKey) :
    forsTreeRes hash tree0 leaf0 t idx sk =
    evalWithAnswerFn hash (merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) idx) := by
  unfold forsTreeRes; rfl

private theorem eval_forsPairsLoop_hon (hash : Hash) (sk : SecretKey) (tree0 leaf0 t target : Nat)
    (htarg : target < 2 ^ FORS_HEIGHT) :
    evalWithAnswerFn hash (forsPairsLoop tree0 leaf0 t target sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0) =
    (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk,
     honForsSk hash sk tree0 leaf0 t target) := by
  have hgo : ∀ (rem p : Nat) (leaves : Fin (2 ^ FORS_HEIGHT) → Node) (chosen : Node),
      p + rem = 2 ^ (FORS_HEIGHT - 1) →
      (∀ i : Fin (2 ^ FORS_HEIGHT), i.val < 2 * p → leaves i = forsLeafVal hash tree0 leaf0 t i.val sk) →
      (target < 2 * p → chosen = honForsSk hash sk tree0 leaf0 t target) →
      evalWithAnswerFn hash (forsPairsLoop tree0 leaf0 t target sk rem p leaves chosen) =
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk,
       honForsSk hash sk tree0 leaf0 t target) := by
    intro rem
    induction rem with
    | zero =>
      intro p leaves chosen hpr hl hc
      have hp2 : 2 * p = 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hpr ⊢; omega
      rw [forsPairsLoop, evalWithAnswerFn_pure]
      exact Prod.ext (funext fun i => hl i (by rw [hp2]; exact i.isLt)) (hc (by rw [hp2]; exact htarg))
    | succ rem ih =>
      intro p leaves chosen hpr hl hc
      have hp : p < 2 ^ (FORS_HEIGHT - 1) := by omega
      rw [forsPairsLoop, dif_pos hp, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
        evalWithAnswerFn_bind, evalWithAnswerFn_hashNode,
        evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
      have hsk0 : hashLoNode (hash (qPrfFors tree0 leaf0 t p sk)) =
          honForsSk hash sk tree0 leaf0 t (2 * p) := by
        unfold honForsSk
        have hdiv : (2 * p) / 2 = p := by omega
        have hmod : (2 * p) % 2 = 0 := by omega
        rw [if_pos hmod, hdiv]
      have hsk1 : hashHiNode (hash (qPrfFors tree0 leaf0 t p sk)) =
          honForsSk hash sk tree0 leaf0 t (2 * p + 1) := by
        unfold honForsSk
        have hdiv : (2 * p + 1) / 2 = p := by omega
        have hmod : (2 * p + 1) % 2 ≠ 0 := by omega
        rw [if_neg hmod, hdiv]
      refine ih (p + 1) _ _ (by omega) (fun i hi => ?_) (fun hlt => ?_)
      · by_cases hi1 : i.val = 2 * p + 1
        · have hfe : i = ⟨2 * p + 1, by dsimp [FORS_HEIGHT] at hp ⊢; omega⟩ := Fin.ext hi1
          rw [hfe, Function.update_self]; unfold forsLeafVal forsSkNode
          exact congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsLeaf tree0 leaf0 t (2 * p + 1)) hsk1)
        · have hne1 : i ≠ ⟨2 * p + 1, by dsimp [FORS_HEIGHT] at hp ⊢; omega⟩ :=
            fun he => hi1 (congrArg Fin.val he)
          rw [Function.update_of_ne hne1]
          by_cases hi0 : i.val = 2 * p
          · have hfe : i = ⟨2 * p, by dsimp [FORS_HEIGHT] at hp ⊢; omega⟩ := Fin.ext hi0
            rw [hfe, Function.update_self]; unfold forsLeafVal forsSkNode
            exact congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsLeaf tree0 leaf0 t (2 * p)) hsk0)
          · have hne0 : i ≠ ⟨2 * p, by dsimp [FORS_HEIGHT] at hp ⊢; omega⟩ :=
              fun he => hi0 (congrArg Fin.val he)
            rw [Function.update_of_ne hne0]
            exact hl i (by omega)
      · by_cases he0 : 2 * p = target
        · rw [if_pos he0, ← he0]; exact hsk0
        · rw [if_neg he0]
          by_cases he1 : 2 * p + 1 = target
          · rw [if_pos he1, ← he1]; exact hsk1
          · rw [if_neg he1]; exact hc (by omega)
  exact hgo (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0 (Nat.zero_add _)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun h => absurd h (Nat.not_lt_zero _))

attribute [local irreducible] merkleReduce forsPairsLoop merkleClimb xmssLeavesLoop
  signTopLeavesLoop grindPow grindWots

private theorem eval_merkleReduce_fors_eq (hash : Hash) (sk : SecretKey) (tree0 leaf0 t idx : Nat)
    (hidx : idx < 2 ^ FORS_HEIGHT) :
    evalWithAnswerFn hash (merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) idx) =
    (honForsNodeVal hash sk tree0 leaf0 t FORS_HEIGHT 0,
     fun k : Fin FORS_HEIGHT => honForsNodeVal hash sk tree0 leaf0 t k.val ((idx / 2 ^ k.val) ^^^ 1)) := by
  apply Prod.ext
  · rw [eval_merkleReduce_fst_eq_merkleRoot,
      merkleRoot_eq_merkleNodeVal hash (qForsNode tree0 leaf0 t)
        (fun i => forsLeafVal hash tree0 leaf0 t i sk) FORS_HEIGHT 0
        (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) (fun _ => rfl),
      Nat.zero_add, ← honForsNodeVal_eq_merkleNodeVal]
  · funext k
    have hm := eval_merkleReduce_auth_eq hash (qForsNode tree0 leaf0 t)
      (fun i => forsLeafVal hash tree0 leaf0 t i sk) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) idx hidx (fun _ => rfl) k
    rw [Nat.zero_add, ← honForsNodeVal_eq_merkleNodeVal] at hm
    exact hm

private theorem eval_forsSign_eq (hash : Hash) (sk : SecretKey) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) :
    evalWithAnswerFn hash (forsSign tree0 leaf0 forsIdx sk) =
    (canonicalForsRoot hash sk tree0 leaf0,
     fun t : Fin FORS_TREES => honForsSk hash sk tree0 leaf0 t.val (forsIdx t),
     fun (t : Fin FORS_TREES) (k : Fin FORS_HEIGHT) =>
       honForsNodeVal hash sk tree0 leaf0 t.val k.val ((forsIdx t / 2 ^ k.val) ^^^ 1)) := by
  have htrees : ∀ (rem t : Nat) (roots sks : Fin FORS_TREES → Node)
      (auths : Fin FORS_TREES → Fin FORS_HEIGHT → Node),
      t + rem = FORS_TREES →
      (∀ i : Fin FORS_TREES, i.val < t →
        roots i = honForsNodeVal hash sk tree0 leaf0 i.val FORS_HEIGHT 0 ∧
        sks i = honForsSk hash sk tree0 leaf0 i.val (forsIdx i) ∧
        auths i = fun k : Fin FORS_HEIGHT =>
          honForsNodeVal hash sk tree0 leaf0 i.val k.val ((forsIdx i / 2 ^ k.val) ^^^ 1)) →
      evalWithAnswerFn hash (forsTreesLoop tree0 leaf0 forsIdx sk rem t roots sks auths) =
        (fun i : Fin FORS_TREES => honForsNodeVal hash sk tree0 leaf0 i.val FORS_HEIGHT 0,
         fun i : Fin FORS_TREES => honForsSk hash sk tree0 leaf0 i.val (forsIdx i),
         fun i : Fin FORS_TREES => fun k : Fin FORS_HEIGHT =>
           honForsNodeVal hash sk tree0 leaf0 i.val k.val ((forsIdx i / 2 ^ k.val) ^^^ 1)) := by
    intro rem
    induction rem with
    | zero =>
      intro t roots sks auths htr hinv
      rw [forsTreesLoop.eq_1, evalWithAnswerFn_pure]
      have ht_eq : t = FORS_TREES := by simpa [Nat.add_zero] using htr
      apply Prod.ext
      · funext i; exact (hinv i (ht_eq ▸ i.isLt)).1
      · apply Prod.ext
        · funext i; exact (hinv i (ht_eq ▸ i.isLt)).2.1
        · funext i; exact (hinv i (ht_eq ▸ i.isLt)).2.2
    | succ rem ih =>
      intro t roots sks auths htr hinv
      have ht : t < FORS_TREES := by omega
      rw [forsTreesLoop.eq_2, dif_pos ht]
      rw [eval_bind_eq' hash _ _ _ (eval_forsPairsLoop_hon hash sk tree0 leaf0 t (forsIdx ⟨t, ht⟩) (hidx ⟨t, ht⟩))]
      dsimp only
      rw [eval_bind_eq' hash _ _ _ (eval_merkleReduce_fors_eq hash sk tree0 leaf0 t (forsIdx ⟨t, ht⟩) (hidx ⟨t, ht⟩))]
      dsimp only
      refine ih (t + 1) _ _ _ (by omega) fun i hi => ?_
      by_cases hit : i = ⟨t, ht⟩
      · subst hit
        rw [Function.update_self, Function.update_self, Function.update_self]
        exact ⟨rfl, rfl, rfl⟩
      · rw [Function.update_of_ne hit, Function.update_of_ne hit, Function.update_of_ne hit]
        exact hinv i (by have : i.val ≠ t := fun h => hit (Fin.ext h); omega)
  have ht0 := htrees FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (Nat.zero_add _)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [forsSign, eval_bind_eq' hash _ _ _ ht0]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_pure]
  apply Prod.ext
  · exact honForsRoot_eq_canonical hash sk tree0 leaf0
  · rfl

private theorem eval_xmssTreeSign_eq (hash : Hash) (sk : SecretKey) (l tree leaf : Nat)
    (hleaf : leaf < 2 ^ layerHp l) (d : Node) :
    evalWithAnswerFn hash (xmssTreeSign l tree leaf d sk) =
    (canonicalXmssRoot hash sk l tree,
     fun k : Fin (layerHp l) => honXmssNodeVal hash sk l tree k.val ((leaf / 2 ^ k.val) ^^^ 1),
     fun j : Fin WOTS_LEN => honWotsChainVal hash sk l tree leaf j.val (wotsDigit d j.val)) := by
  have hx := eval_xmssTreeSign hash l tree leaf hleaf d sk
  apply Prod.ext
  · rw [hx.1, eval_merkleReduce_fst_eq_merkleRoot]; rfl
  · apply Prod.ext
    · rw [hx.2.1]; funext k
      have hm := eval_merkleReduce_auth_eq hash (qXmssNode l tree)
        (fun i => xmssLeafVal hash l tree i sk) (layerHp l) 0
        (fun i : Fin (2 ^ layerHp l) => xmssLeafVal hash l tree i.val sk) leaf hleaf (fun _ => rfl) k
      rw [Nat.zero_add, ← honXmssNodeVal_eq_merkleNodeVal] at hm
      exact hm
    · funext j; dsimp only; rw [hx.2.2 j, honWotsChainVal_eq_evalChain]; rfl

private theorem eval_merkleReduce_top_eq (hash : Hash) (sk : SecretKey) (target : Nat)
    (htarg : target < 2 ^ 7) :
    evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) target) =
    (canonicalXmssRoot hash sk 4 0,
     fun k : Fin 7 => honXmssNodeVal hash sk 4 0 k.val ((target / 2 ^ k.val) ^^^ 1)) := by
  apply Prod.ext
  · rw [eval_merkleReduce_fst_eq_merkleRoot]; rfl
  · funext k
    have hm := eval_merkleReduce_auth_eq hash (qXmssNode 4 0)
      (fun i => xmssLeafVal hash 4 0 i sk) 7 0
      (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) target htarg (fun _ => rfl) k
    rw [Nat.zero_add, ← honXmssNodeVal_eq_merkleNodeVal] at hm
    exact hm

private theorem eval_wotsLeafGen_eq (hash : Hash) (sk : SecretKey) (layer tree leaf : Nat)
    (d : Node) :
    evalWithAnswerFn hash (wotsLeafGen layer tree leaf sk (fun j => wotsDigit d j.val)) =
    (xmssLeafVal hash layer tree leaf sk,
     fun j : Fin WOTS_LEN => honWotsChainVal hash sk layer tree leaf j.val (wotsDigit d j.val)) := by
  have hw := eval_wotsLeafGen hash layer tree leaf sk (fun j => wotsDigit d j.val) (fun j => wotsDigit_le d j.val)
  apply Prod.ext
  · exact hw.1
  · funext j; dsimp only; rw [hw.2 j, honWotsChainVal_eq_evalChain]; rfl

/-- Every `some sig` returned by `signSpec sk msg` satisfies `HonestSignWitness`. -/
theorem signSpec_some_witness (hash : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hsign : evalWithAnswerFn hash (signSpec sk msg) = some sig) :
    HonestSignWitness hash sk msg sig := by
  rw [signSpec, eval_bind_eq' hash _ _ _ (eval_signTopLeaves hash sk)] at hsign
  dsimp only at hsign
  rw [eval_bind_eq' hash _ _ _ (eval_merkleReduce_top_eq hash sk 0 (by decide))] at hsign
  dsimp only at hsign
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hashNode,
    evalWithAnswerFn_bind, evalWithAnswerFn_queryH, evalWithAnswerFn_bind] at hsign
  generalize hpow : evalWithAnswerFn hash (grindPow (hashLoNode (hash (qPrfMsg sk msg)))
      (hash (qPrehash (canonicalXmssRoot hash sk 4 0) msg))) = powOpt at hsign
  cases powOpt with
  | none => rw [evalWithAnswerFn_pure] at hsign; cases hsign
  | some p =>
    rcases p with ⟨gCtr, dig⟩
    have ⟨hdig_eq, hpow_ok⟩ := eval_grindPow_some hash _ _ gCtr dig hpow
    rw [eval_bind_eq' hash _ _ _ (eval_forsSign_eq hash sk (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
      (fun t => digestForsIdx dig t.val) (fun t => digestForsIdx_lt dig t.val))] at hsign
    dsimp only at hsign
    have hfors_child : canonicalForsRoot hash sk (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0) =
        canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0) := by
      unfold canonicalChildRoot
      rw [← layerTree_eq_globalDiv (digestPos dig) 0 (digestPos_lt dig) (by decide),
          ← layerLeaf_eq_globalMod (digestPos dig) 0 (by decide)]
    rw [hfors_child, evalWithAnswerFn_bind] at hsign
    -- Characterize `signLayersLoop` for layers `0..3`
    have hlayers : ∀ (rem l : Nat)
        (ws : Fin HT_LAYERS → Fin WOTS_LEN → Node)
        (au : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
        (wc : Fin HT_LAYERS → BitVec 16) (res : _),
        l + rem = 4 →
        (∀ i : Fin HT_LAYERS, i.val < l →
          ∃ d_i : Node,
            evalWithAnswerFn hash (grindWots i.val (layerTree (digestPos dig) i.val) (layerLeaf (digestPos dig) i.val)
              (canonicalChildRoot hash sk i.val (layerGlobalLeaf (digestPos dig) i.val))) = some (wc i, d_i) ∧
            (∀ j : Fin WOTS_LEN, ws i j = honWotsChainVal hash sk i.val (layerTree (digestPos dig) i.val)
              (layerLeaf (digestPos dig) i.val) j.val (wotsDigit d_i j.val)) ∧
            (∀ k : Fin (layerHp i.val), au i k = honXmssNodeVal hash sk i.val (layerTree (digestPos dig) i.val)
              k.val ((layerLeaf (digestPos dig) i.val / 2 ^ k.val) ^^^ 1))) →
        evalWithAnswerFn hash (signLayersLoop sk (digestPos dig) rem l
          (canonicalChildRoot hash sk l (layerGlobalLeaf (digestPos dig) l)) ws au wc) = some res →
        res.1 = canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4) ∧
        ∀ i : Fin HT_LAYERS, i.val < 4 →
          ∃ d_i : Node,
            evalWithAnswerFn hash (grindWots i.val (layerTree (digestPos dig) i.val) (layerLeaf (digestPos dig) i.val)
              (canonicalChildRoot hash sk i.val (layerGlobalLeaf (digestPos dig) i.val))) = some (res.2.2.2 i, d_i) ∧
            (∀ j : Fin WOTS_LEN, res.2.1 i j = honWotsChainVal hash sk i.val (layerTree (digestPos dig) i.val)
              (layerLeaf (digestPos dig) i.val) j.val (wotsDigit d_i j.val)) ∧
            (∀ k : Fin (layerHp i.val), res.2.2.1 i k = honXmssNodeVal hash sk i.val (layerTree (digestPos dig) i.val)
              k.val ((layerLeaf (digestPos dig) i.val / 2 ^ k.val) ^^^ 1)) := by
      intro rem
      induction rem with
      | zero =>
        intro l ws au wc res hsum hinv heq
        have hl4 : l = 4 := by omega
        subst hl4
        rw [signLayersLoop.eq_1, evalWithAnswerFn_pure] at heq
        cases heq
        exact ⟨rfl, hinv⟩
      | succ rem ih =>
        intro l ws au wc res hsum hinv heq
        have hl4 : l < 4 := by omega
        have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
        rw [signLayersLoop.eq_2, dif_pos hl4, evalWithAnswerFn_bind] at heq
        generalize hgw : evalWithAnswerFn hash (grindWots l (layerTree (digestPos dig) l)
            (layerLeaf (digestPos dig) l) (canonicalChildRoot hash sk l (layerGlobalLeaf (digestPos dig) l))) = gwOpt at heq
        cases gwOpt with
        | none => rw [evalWithAnswerFn_pure] at heq; cases heq
        | some p' =>
          rcases p' with ⟨wctr, d⟩
          rw [eval_bind_eq' hash _ _ _ (eval_xmssTreeSign_eq hash sk l (layerTree (digestPos dig) l)
            (layerLeaf (digestPos dig) l) (layerLeaf_lt (digestPos dig) l) d)] at heq
          dsimp only at heq
          have hxfst : canonicalXmssRoot hash sk l (layerTree (digestPos dig) l) =
              canonicalChildRoot hash sk (l + 1) (layerGlobalLeaf (digestPos dig) (l + 1)) := by
            rw [layerTree_eq_succ_globalLeaf (digestPos dig) l hl4]; rfl
          rw [hxfst] at heq
          refine ih (l + 1) _ _ _ res (by omega) (fun i hi => ?_) heq
          by_cases hil : i.val = l
          · have hfe : i = ⟨l, hl5⟩ := Fin.ext hil; subst hfe
            refine ⟨d, by rw [Function.update_self]; exact hgw,
              fun j => by rw [Function.update_self],
              fun k => by rw [dif_pos rfl]⟩
          · have hne : i ≠ ⟨l, hl5⟩ := fun he => hil (congrArg Fin.val he)
            obtain ⟨d_i, hg_i, hw_i, ha_i⟩ := hinv i (by omega)
            exact ⟨d_i, by rw [Function.update_of_ne hne]; exact hg_i,
              fun j => by rw [Function.update_of_ne hne]; exact hw_i j,
              fun k => by rw [dif_neg hne]; exact ha_i k⟩
    generalize hgl : evalWithAnswerFn hash (signLayersLoop sk (digestPos dig) 4 0
        (canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0))
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)) = glOpt at hsign
    cases glOpt with
    | none => rw [evalWithAnswerFn_pure] at hsign; cases hsign
    | some res =>
      rcases res with ⟨root4, wsigs4, auths4, wctrs4⟩
      have hres := hlayers 4 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
        (root4, wsigs4, auths4, wctrs4) (Nat.zero_add 4) (fun _ h => absurd h (Nat.not_lt_zero _)) hgl
      dsimp only at hres
      rw [evalWithAnswerFn_bind, hres.1] at hsign
      have htree4 : layerTree (digestPos dig) 4 = 0 := layerTree_zero_top (digestPos dig)
      generalize hgw4 : evalWithAnswerFn hash (grindWots 4 0 (layerLeaf (digestPos dig) 4)
          (canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4))) = gw4Opt at hsign
      cases gw4Opt with
      | none => rw [evalWithAnswerFn_pure] at hsign; cases hsign
      | some p4 =>
        rcases p4 with ⟨wctr4, d4⟩
        rw [eval_bind_eq' hash _ _ _ (eval_wotsLeafGen_eq hash sk 4 0 (layerLeaf (digestPos dig) 4) d4)] at hsign
        dsimp only at hsign
        rw [eval_bind_eq' hash _ _ _ (eval_merkleReduce_top_eq hash sk (layerLeaf (digestPos dig) 4)
          (layerLeaf_lt (digestPos dig) 4))] at hsign
        dsimp only at hsign
        rw [evalWithAnswerFn_pure] at hsign
        cases hsign
        have hdig_hon : honSignDig hash sk msg ⟨hashLoNode (hash (qPrfMsg sk msg)),
            fun t => honForsSk hash sk (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
              t.val (digestForsIdx dig t.val),
            fun t k => honForsNodeVal hash sk (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
              t.val k.val ((digestForsIdx dig t.val / 2 ^ k.val) ^^^ 1),
            Function.update wsigs4 ⟨4, by decide⟩
              (fun j => honWotsChainVal hash sk 4 0 (layerLeaf (digestPos dig) 4) j.val (wotsDigit d4 j.val)),
            fun l => if hl : l = ⟨4, by decide⟩ then hl ▸
              (fun k : Fin 7 => honXmssNodeVal hash sk 4 0 k.val ((layerLeaf (digestPos dig) 4 / 2 ^ k.val) ^^^ 1))
              else auths4 l,
            gCtr, Function.update wctrs4 ⟨4, by decide⟩ wctr4⟩ = dig := hdig_eq.symm
        refine ⟨rfl, ?_, ?_, ?_, ?_, fun l => ?_⟩
        · rw [hdig_hon]; exact hpow
        · rw [hdig_hon]; exact hpow_ok
        · intro t; rw [hdig_hon]
        · intro t k; rw [hdig_hon]
        · rw [hdig_hon]
          by_cases hl4 : l.val = 4
          · have hfe : l = ⟨4, by decide⟩ := Fin.ext hl4; subst hfe
            refine ⟨d4, ?_, ?_, ?_⟩
            · dsimp only; rw [Function.update_self, htree4]; exact hgw4
            · intro j; dsimp only; rw [Function.update_self, htree4]
            · intro k; dsimp only; split_ifs with h
              · rw [htree4]; rfl
              · exact absurd (Fin.ext rfl) h
          · have hne : l ≠ ⟨4, by decide⟩ := fun he => hl4 (congrArg Fin.val he)
            have hlt4 : l.val < 4 := by have := l.isLt; dsimp [HT_LAYERS] at this; omega
            obtain ⟨d_l, hg_l, hw_l, ha_l⟩ := hres.2 l hlt4
            exact ⟨d_l, by dsimp only; rw [Function.update_of_ne hne]; exact hg_l,
              fun j => by dsimp only; rw [Function.update_of_ne hne]; exact hw_l j,
              fun k => by dsimp only; rw [dif_neg hne]; exact ha_l k⟩

/-! ### The 5 deterministic bad-event negations and main contradiction theorem -/

/-- A signing entry `(m, some sigBytes)` reveals FORS leaf `(tree0, leaf0, t, idx)` if its signing
digest landed on `(tree0, leaf0)` with `t`-th FORS index `idx`. -/
def LogRevealsForsLeaf (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes)
    (tree0 leaf0 t idx : Nat) : Prop :=
  ∃ m sigBytes, log.Contains m sigBytes ∧
    ∃ sig, evalWithAnswerFn hash (signSpec sk m) = some sig ∧
      let dig := hash (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m)))
      layerTree (digestPos dig) 0 = tree0 ∧ layerLeaf (digestPos dig) 0 = leaf0 ∧
      digestForsIdx dig t = idx

/-- A signing entry `(m, some sigBytes)` reveals WOTS chain element `(l, tree, leaf, j, step)` if
its signing digest landed on `(l, tree, leaf)` AND `d_l[j] ≤ step`. -/
def LogRevealsWotsStep (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes)
    (l : Fin HT_LAYERS) (tree leaf j step : Nat) : Prop :=
  ∃ m sigBytes, log.Contains m sigBytes ∧
    ∃ sig, evalWithAnswerFn hash (signSpec sk m) = some sig ∧
      let dig := hash (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m)))
      layerTree (digestPos dig) l.val = tree ∧ layerLeaf (digestPos dig) l.val = leaf ∧
      ∃ d_l, evalWithAnswerFn hash (grindWots l.val tree leaf
        (canonicalChildRoot hash sk l.val (layerGlobalLeaf (digestPos dig) l.val))) = some (sig.wctr l, d_l) ∧
        wotsDigit d_l j ≤ step

/-- Non-dependent wrapper around `hash : Hash` to avoid dependent `HashSpec.Range` unification. -/
def evalH (hash : Hash) (q : Query) : BitVec 256 := hash q

/-- No Domain-3 prehash collision between `msg*` and any signed message in `log`. -/
def NoDom3Collision (hash : Hash) (pk : PublicKey) (log : SigningLog Params.sizes) (msg : Message) : Prop :=
  ∀ m sigBytes, log.Contains m sigBytes →
    evalH hash (qPrehash pk msg) = evalH hash (qPrehash pk m) → msg = m

/-- No unrevealed Domain-6 secret query in `S`. -/
def NoUnrevealedDom6 (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes) (S : Finset Query) : Prop :=
  ∀ tree0 leaf0 t idx,
    tree0 < 2 ^ (HT_HEIGHT - 9) → leaf0 < 512 → t < FORS_TREES → idx < 2 ^ FORS_HEIGHT →
    honForsLeafQ hash sk tree0 leaf0 t idx ∈ S →
    LogRevealsForsLeaf hash sk log tree0 leaf0 t idx

/-- No unrevealed Domain-9 secret query in `S`. -/
def NoUnrevealedDom9 (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes) (S : Finset Query) : Prop :=
  ∀ (l : Fin HT_LAYERS) (tree leaf j step : Nat),
    tree < 2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val) → leaf < 2 ^ layerHp l.val →
    j < WOTS_LEN → step < wotsMaxDigit j →
    honWotsChainQ hash sk l.val tree leaf j step ∈ S →
    LogRevealsWotsStep hash sk log l tree leaf j step

/-- No fresh Domain-4 query in `S` with `powOk = true` whose 9 FORS leaves are all revealed in `log`. -/
def NoCoveredFreshDom4 (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes) (S : Finset Query) : Prop :=
  ∀ (gCtr : BitVec 32) (r : Node) (mHash : BitVec 256),
    let q := qMsgDigest gCtr.toNat r mHash
    q ∈ S →
    powOk (hash q) = true →
    (∀ t : Fin FORS_TREES,
      LogRevealsForsLeaf hash sk log
        (layerTree (digestPos (hash q)) 0) (layerLeaf (digestPos (hash q)) 0)
        t.val (digestForsIdx (hash q) t.val)) →
    ∃ m sigBytes, log.Contains m sigBytes ∧
      ∃ sig, evalWithAnswerFn hash (signSpec sk m) = some sig ∧
        q = qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m))

/-- Helper: `verifyWotsLoop` evaluates each chain `j` and puts every chain's queries in `S`. -/
private theorem eval_verifyWotsLoop (hash : Hash) (sig : Sig) (l : Nat) (hl : l < HT_LAYERS)
    (tree leaf : Nat) (d : Node) (S : Finset Query) :
    ∀ (rem j : Nat) (ends : Fin WOTS_LEN → Node),
      j + rem = WOTS_LEN →
      queryTrace hash (verifyWotsLoop sig l hl tree leaf d rem j ends) ⊆ S →
      (∀ i : Fin WOTS_LEN, j ≤ i.val →
        evalWithAnswerFn hash (verifyWotsLoop sig l hl tree leaf d rem j ends) i =
          evalWithAnswerFn hash (wotsChain l tree leaf i.val (wotsDigit d i.val)
            (wotsMaxDigit i.val - wotsDigit d i.val) (sig.wotsSig ⟨l, hl⟩ i)) ∧
        queryTrace hash (wotsChain l tree leaf i.val (wotsDigit d i.val)
          (wotsMaxDigit i.val - wotsDigit d i.val) (sig.wotsSig ⟨l, hl⟩ i)) ⊆ S) := by
  intro rem
  induction rem with
  | zero => intro j _ hsum _ i hi; have := i.isLt; omega
  | succ rem ih =>
    intro j ends hsum hsub i hi
    have hj : j < WOTS_LEN := by omega
    rw [verifyWotsLoop.eq_2, dif_pos hj, evalWithAnswerFn_bind]
    rw [verifyWotsLoop.eq_2, dif_pos hj, queryTrace_bind] at hsub
    have hq_sub : queryTrace hash (wotsChain l tree leaf j (wotsDigit d j)
        (wotsMaxDigit j - wotsDigit d j) (sig.wotsSig ⟨l, hl⟩ ⟨j, hj⟩)) ⊆ S :=
      Finset.Subset.trans Finset.subset_union_left hsub
    have htail_sub := Finset.Subset.trans Finset.subset_union_right hsub
    by_cases hij : i.val = j
    · have hfe : i = ⟨j, hj⟩ := Fin.ext hij; subst hfe
      -- Value at `j` is preserved by all subsequent iterations `j+1 .. WOTS_LEN-1`
      have hpres : ∀ (m k : Nat) (es : Fin WOTS_LEN → Node), j < k →
          evalWithAnswerFn hash (verifyWotsLoop sig l hl tree leaf d m k es) ⟨j, hj⟩ = es ⟨j, hj⟩ := by
        intro m
        induction m with
        | zero => intro _ _ _; rw [verifyWotsLoop.eq_1, evalWithAnswerFn_pure]
        | succ m ihm =>
          intro k es hjk
          by_cases hk : k < WOTS_LEN
          · rw [verifyWotsLoop.eq_2, dif_pos hk, evalWithAnswerFn_bind, ihm (k + 1) _ (by omega)]
            rw [Function.update_of_ne (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)]
          · rw [verifyWotsLoop.eq_2, dif_neg hk, evalWithAnswerFn_pure]
      rw [hpres rem (j + 1) _ (by omega), Function.update_self]
      exact ⟨rfl, hq_sub⟩
    · exact ih (j + 1) _ (by omega) htail_sub i (by omega)

/-- Helper: `verifyForsLoop` evaluates each tree `t` and puts every leaf + climb query in `S`. -/
private theorem eval_verifyForsLoop (hash : Hash) (dig : BitVec 256) (tree0 leaf0 : Nat) (sig : Sig)
    (S : Finset Query) :
    ∀ (rem t : Nat) (roots : Fin FORS_TREES → Node),
      t + rem = FORS_TREES →
      queryTrace hash (verifyForsLoop dig tree0 leaf0 sig rem t roots) ⊆ S →
      ∀ i : Fin FORS_TREES, t ≤ i.val →
        let idx := digestForsIdx dig i.val
        let leaf := hashLoNode (hash (qForsLeaf tree0 leaf0 i.val idx (sig.forsSk i)))
        evalWithAnswerFn hash (verifyForsLoop dig tree0 leaf0 sig rem t roots) i =
          evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0 leaf idx (sig.forsAuth i)) ∧
        qForsLeaf tree0 leaf0 i.val idx (sig.forsSk i) ∈ S ∧
        queryTrace hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0 leaf idx (sig.forsAuth i)) ⊆ S := by
  intro rem
  induction rem with
  | zero => intro t _ hsum _ i hi; have := i.isLt; omega
  | succ rem ih =>
    intro t roots hsum hsub i hi
    have ht : t < FORS_TREES := by omega
    rw [verifyForsLoop.eq_2, dif_pos ht, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_bind]
    rw [verifyForsLoop.eq_2, dif_pos ht, queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode,
      queryTrace_bind] at hsub
    have hleaf_mem : qForsLeaf tree0 leaf0 t (digestForsIdx dig t) (sig.forsSk ⟨t, ht⟩) ∈ S :=
      hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hclimb_sub : queryTrace hash (merkleClimb (qForsNode tree0 leaf0 t) FORS_HEIGHT 0
        (hashLoNode (hash (qForsLeaf tree0 leaf0 t (digestForsIdx dig t) (sig.forsSk ⟨t, ht⟩))))
        (digestForsIdx dig t) (sig.forsAuth ⟨t, ht⟩)) ⊆ S :=
      Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_right hsub)
    have htail_sub := Finset.Subset.trans Finset.subset_union_right (Finset.Subset.trans Finset.subset_union_right hsub)
    by_cases hit : i.val = t
    · have hfe : i = ⟨t, ht⟩ := Fin.ext hit; subst hfe
      have hpres : ∀ (m k : Nat) (rs : Fin FORS_TREES → Node), t < k →
          evalWithAnswerFn hash (verifyForsLoop dig tree0 leaf0 sig m k rs) ⟨t, ht⟩ = rs ⟨t, ht⟩ := by
        intro m
        induction m with
        | zero => intro _ _ _; rw [verifyForsLoop.eq_1, evalWithAnswerFn_pure]
        | succ m ihm =>
          intro k rs htk
          by_cases hk : k < FORS_TREES
          · rw [verifyForsLoop.eq_2, dif_pos hk, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode,
              evalWithAnswerFn_bind, ihm (k + 1) _ (by omega)]
            rw [Function.update_of_ne (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)]
          · rw [verifyForsLoop.eq_2, dif_neg hk, evalWithAnswerFn_pure]
      rw [hpres rem (t + 1) _ (by omega), Function.update_self]
      exact ⟨rfl, hleaf_mem, hclimb_sub⟩
    · exact ih (t + 1) _ (by omega) htail_sub i (by omega)

/-- Top-down hypertree inversion across layers `l .. HT_LAYERS - 1` under the bad-event negations. -/
private theorem verifyHtLoop_invert (hash : Hash) (sk : SecretKey) (log : SigningLog Params.sizes)
    (S : Finset Query)
    (hnb : NoBindCollision hash sk S)
    (hsec9 : NoUnrevealedDom9 hash sk log S)
    (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (sig : Sig) :
    ∀ (rem l : Nat) (curRoot : Node),
      l + rem = HT_LAYERS →
      queryTrace hash (verifyHtLoop pos sig rem l curRoot) ⊆ S →
      evalWithAnswerFn hash (verifyHtLoop pos sig rem l curRoot) = some (canonicalXmssRoot hash sk 4 0) →
      (l < HT_LAYERS → curRoot = canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) ∧
      (∀ i : Fin HT_LAYERS, l ≤ i.val →
        ∃ d_i : Node,
          evalWithAnswerFn hash (grindWots i.val (layerTree pos i.val) (layerLeaf pos i.val)
            (canonicalChildRoot hash sk i.val (layerGlobalLeaf pos i.val))) = some (sig.wctr i, d_i) ∧
          (∀ j : Fin WOTS_LEN,
            sig.wotsSig i j = honWotsChainVal hash sk i.val (layerTree pos i.val) (layerLeaf pos i.val)
              j.val (wotsDigit d_i j.val)) ∧
          (∀ k : Fin (layerHp i.val),
            sig.htAuth i k = honXmssNodeVal hash sk i.val (layerTree pos i.val)
              k.val ((layerLeaf pos i.val / 2 ^ k.val) ^^^ 1))) := by
  intro rem
  induction rem with
  | zero =>
    intro l curRoot hsum _ _
    exact ⟨fun hl => absurd hl (by omega), fun i hi => absurd i.isLt (by omega)⟩
  | succ rem ih =>
    intro l curRoot hsum hsub heq
    have hl : l < HT_LAYERS := by omega
    rw [verifyHtLoop.eq_2, dif_pos hl, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode] at heq
    rw [verifyHtLoop.eq_2, dif_pos hl, queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode] at hsub
    set tree := layerTree pos l
    set leaf := layerLeaf pos l
    set d := hashLoNode (hash (qWotsDigest l tree leaf (sig.wctr ⟨l, hl⟩).toNat curRoot))
    have hq5_mem : qWotsDigest l tree leaf (sig.wctr ⟨l, hl⟩).toNat curRoot ∈ S :=
      hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hsub1 := Finset.Subset.trans Finset.subset_union_right hsub
    by_cases hsum_d : wotsDigitSum d = WOTS_TARGET
    · have hne_false : (wotsDigitSum d != WOTS_TARGET) = false := by simp [hsum_d]
      rw [hne_false] at heq hsub1
      rw [if_neg (by decide : false ≠ true)] at heq hsub1
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_bind] at heq
      rw [queryTrace_bind] at hsub1
      have hwots_sub := Finset.Subset.trans Finset.subset_union_left hsub1
      have hsub2 := Finset.Subset.trans Finset.subset_union_right hsub1
      rw [queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode] at hsub2
      set ends := evalWithAnswerFn hash (verifyWotsLoop sig l hl tree leaf d WOTS_LEN 0 (fun _ => 0))
      have hq10_mem : qWotsCompress l tree leaf ends ∈ S :=
        hsub2 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      have hsub3 := Finset.Subset.trans Finset.subset_union_right hsub2
      rw [queryTrace_bind] at hsub3
      have hclimb_sub := Finset.Subset.trans Finset.subset_union_left hsub3
      have htail_sub := Finset.Subset.trans Finset.subset_union_right hsub3
      set nextRoot := evalWithAnswerFn hash (merkleClimb (qXmssNode l tree) (layerHp l) 0
        (hashLoNode (hash (qWotsCompress l tree leaf ends))) leaf (sig.htAuth ⟨l, hl⟩))
      -- By IH on `l + 1`, `nextRoot = canonicalXmssRoot hash sk l tree`!
      have hih := ih (l + 1) nextRoot (by omega) htail_sub heq
      have hnext_eq : nextRoot = canonicalXmssRoot hash sk l tree := by
        by_cases hl4 : l = 4
        · subst hl4
          have hrem0 : rem = 0 := by dsimp [HT_LAYERS] at hsum; omega
          subst hrem0
          rw [verifyHtLoop.eq_1, evalWithAnswerFn_pure] at heq
          have hnr : nextRoot = canonicalXmssRoot hash sk 4 0 := Option.some.inj heq
          have ht0 : tree = 0 := layerTree_zero_top pos
          rw [hnr, ht0]
        · have hl1 : l + 1 < HT_LAYERS := by dsimp [HT_LAYERS] at hl ⊢; omega
          have hchild := hih.1 hl1
          have hl4' : l < 4 := by dsimp [HT_LAYERS] at hl ⊢; omega
          rw [hchild]
          unfold canonicalChildRoot
          rw [← layerTree_eq_succ_globalLeaf pos l hl4']
      -- Invert XMSS Merkle climb (Domain 11)
      have htree_lt : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) := by
        dsimp only [tree]; unfold layerTree layerShift layerHp
        by_cases h4 : l < 4
        · have hne4 : l ≠ 4 := by omega
          simp only [h4, hne4, ↓reduceIte, Nat.shiftRight_eq_div_pow]
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, show 9 * (l + 1) + (HT_HEIGHT - 9 * l - 9) = HT_HEIGHT by dsimp [HT_HEIGHT]; omega]
          exact hpos
        · simp only [h4, ↓reduceIte]
          exact Nat.pow_pos (by decide)
      have htree64 : tree < 2 ^ 64 :=
        lt_of_lt_of_le htree_lt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
      have hhp16 : 0 + layerHp l ≤ 16 := by unfold layerHp; split_ifs <;> decide
      have hleaf_lt : leaf < 2 ^ (0 + layerHp l) := by
        rw [Nat.zero_add]; exact layerLeaf_lt pos l
      have hnext_hon : nextRoot = honXmssNodeVal hash sk l tree (0 + layerHp l) (leaf / 2 ^ layerHp l) := by
        rw [hnext_eq, Nat.zero_add, Nat.div_eq_of_lt (layerLeaf_lt pos l), honXmssRoot_eq_canonical]
      have hxmss := xmss_climb_invert hash sk S hnb l tree hl htree64 (layerHp l) 0
        (hashLoNode (hash (qWotsCompress l tree leaf ends))) leaf (sig.htAuth ⟨l, hl⟩)
        hhp16 hleaf_lt hclimb_sub hnext_hon
      -- Invert WOTS compress (Domain 10)
      have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
      have hleaf65 : leaf < 65536 :=
        lt_of_lt_of_le (layerLeaf_lt pos l)
          (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l ≤ 16)) (by decide))
      have hq10_addr : queryAddr (qWotsCompress l tree leaf ends) = some (.dom10 l tree leaf) :=
        queryAddr_qWotsCompress hl256 htree64 hleaf65
      have hq10_eq : qWotsCompress l tree leaf ends = honWotsCompressQ hash sk l tree leaf := by
        by_contra hne
        exact hnb _ hq10_mem (.dom10 l tree leaf) hq10_addr _ rfl hne hxmss.1
      have hends_eq : ends = fun j => honWotsChainVal hash sk l tree leaf j.val (wotsMaxDigit j.val) :=
        qWotsCompress_inj hq10_eq
      -- Invert every WOTS chain `j ∈ Fin 21` (Domain 9)
      have hwots_inv : ∀ j : Fin WOTS_LEN,
          sig.wotsSig ⟨l, hl⟩ j = honWotsChainVal hash sk l tree leaf j.val (wotsDigit d j.val) ∧
          (wotsDigit d j.val < wotsMaxDigit j.val →
            honWotsChainQ hash sk l tree leaf j.val (wotsDigit d j.val) ∈ S) := by
        intro j
        have hwj := eval_verifyWotsLoop hash sig l hl tree leaf d S WOTS_LEN 0 (fun _ => 0)
          (Nat.zero_add _) hwots_sub j (Nat.zero_le _)
        have hval_eq : evalWithAnswerFn hash (wotsChain l tree leaf j.val (wotsDigit d j.val)
            (wotsMaxDigit j.val - wotsDigit d j.val) (sig.wotsSig ⟨l, hl⟩ j)) =
            honWotsChainVal hash sk l tree leaf j.val (wotsDigit d j.val + (wotsMaxDigit j.val - wotsDigit d j.val)) := by
          rw [Nat.add_sub_of_le (wotsDigit_le d j.val), ← hwj.1]
          exact congrFun hends_eq j
        have hmax256 : wotsDigit d j.val + (wotsMaxDigit j.val - wotsDigit d j.val) < 256 := by
          rw [Nat.add_sub_of_le (wotsDigit_le d j.val)]
          unfold wotsMaxDigit; split_ifs <;> decide
        have hci := wotsChain_invert hash sk S hnb l tree leaf j.val hl htree64 hleaf65 j.isLt
          (wotsMaxDigit j.val - wotsDigit d j.val) (wotsDigit d j.val) (sig.wotsSig ⟨l, hl⟩ j)
          hmax256 hwj.2 hval_eq
        exact ⟨hci.1, fun hlt => hci.2 (by omega)⟩
      -- Since `∑ wotsDigit d j = 674 < 1451 = ∑ wotsMaxDigit j`, some chain `j0` has `wotsDigit d j0 < wotsMaxDigit j0`!
      have hex_lt : ∃ j0 : Fin WOTS_LEN, wotsDigit d j0.val < wotsMaxDigit j0.val := by
        by_contra hall
        push Not at hall
        have hge : ∑ j ∈ Finset.range WOTS_LEN, wotsMaxDigit j ≤ wotsDigitSum d := by
          unfold wotsDigitSum
          refine Finset.sum_le_sum fun j hj => ?_
          exact hall ⟨j, Finset.mem_range.mp hj⟩
        have hmax_sum : ∑ j ∈ Finset.range WOTS_LEN, wotsMaxDigit j = 1451 := by decide
        rw [hmax_sum, hsum_d] at hge
        dsimp [WOTS_TARGET] at hge; omega
      obtain ⟨j0, hj0_lt⟩ := hex_lt
      have hq9_in := (hwots_inv j0).2 hj0_lt
      -- By `NoUnrevealedDom9`, `(l, tree, leaf)` MUST have been signed in `log` with canonical `d_hon`!
      have hrev0 := hsec9 ⟨l, hl⟩ tree leaf j0.val (wotsDigit d j0.val) htree_lt (layerLeaf_lt pos l)
        j0.isLt hj0_lt hq9_in
      obtain ⟨m0, sb0, hlog0, sig0, hsign0, htr0, hlf0, d_hon, hgw_hon, _⟩ := hrev0
      -- Note: `layerGlobalLeaf (digestPos dig0) l = tree * 2^hp + leaf = layerGlobalLeaf pos l`!
      have hglob_eq : layerGlobalLeaf (digestPos (hash (qMsgDigest sig0.gCtr.toNat sig0.r
          (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m0))))) l = layerGlobalLeaf pos l := by
        have hpos0_lt := digestPos_lt (hash (qMsgDigest sig0.gCtr.toNat sig0.r
          (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m0))))
        have h1 := Nat.div_add_mod (layerGlobalLeaf (digestPos (hash (qMsgDigest sig0.gCtr.toNat sig0.r
          (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m0))))) l) (2 ^ layerHp l)
        have h2 := Nat.div_add_mod (layerGlobalLeaf pos l) (2 ^ layerHp l)
        rw [← layerTree_eq_globalDiv _ l hpos0_lt hl, ← layerLeaf_eq_globalMod _ l hl] at h1
        rw [← layerTree_eq_globalDiv pos l hpos hl, ← layerLeaf_eq_globalMod pos l hl] at h2
        rw [htr0, hlf0] at h1
        exact h1.symm.trans h2
      rw [hglob_eq] at hgw_hon
      have ⟨hd_hon_eq, hsum_hon⟩ := eval_grindWots_some hash l tree leaf
        (canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) (sig0.wctr ⟨l, hl⟩) d_hon hgw_hon
      -- By `wots_dominance_free`, we MUST have `d = d_hon`!
      have hd_eq : d = d_hon := by
        by_contra hne
        obtain ⟨j1, hj1_len, hj1_lt⟩ := wots_dominance_free (Ne.symm hne) hsum_hon hsum_d
        have hj1_max : wotsDigit d j1 < wotsMaxDigit j1 :=
          lt_of_lt_of_le hj1_lt (wotsDigit_le d_hon j1)
        have hq9_1 := (hwots_inv ⟨j1, hj1_len⟩).2 hj1_max
        have hrev1 := hsec9 ⟨l, hl⟩ tree leaf j1 (wotsDigit d j1) htree_lt (layerLeaf_lt pos l)
          hj1_len hj1_max hq9_1
        obtain ⟨m1, sb1, hlog1, sig1, hsign1, htr1, hlf1, d_hon1, hgw_hon1, hle1⟩ := hrev1
        have hglob1 : layerGlobalLeaf (digestPos (hash (qMsgDigest sig1.gCtr.toNat sig1.r
            (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m1))))) l = layerGlobalLeaf pos l := by
          have hpos1_lt := digestPos_lt (hash (qMsgDigest sig1.gCtr.toNat sig1.r
            (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m1))))
          have h1 := Nat.div_add_mod (layerGlobalLeaf (digestPos (hash (qMsgDigest sig1.gCtr.toNat sig1.r
            (hash (qPrehash (canonicalXmssRoot hash sk 4 0) m1))))) l) (2 ^ layerHp l)
          have h2 := Nat.div_add_mod (layerGlobalLeaf pos l) (2 ^ layerHp l)
          rw [← layerTree_eq_globalDiv _ l hpos1_lt hl, ← layerLeaf_eq_globalMod _ l hl] at h1
          rw [← layerTree_eq_globalDiv pos l hpos hl, ← layerLeaf_eq_globalMod pos l hl] at h2
          rw [htr1, hlf1] at h1
          exact h1.symm.trans h2
        rw [hglob1] at hgw_hon1
        rw [hgw_hon] at hgw_hon1
        have hd10 : d_hon = d_hon1 := congrArg Prod.snd (Option.some.inj hgw_hon1)
        rw [← hd10] at hle1
        omega
      -- Invert Domain 5 (`qWotsDigest`): `sig.wctr ⟨l, hl⟩ = sig0.wctr ⟨l, hl⟩` and `curRoot = canonicalChildRoot`!
      have hidx_eq : tree * 2 ^ layerHp l + leaf = layerGlobalLeaf pos l := by
        have h2 := Nat.div_add_mod (layerGlobalLeaf pos l) (2 ^ layerHp l)
        rw [← layerTree_eq_globalDiv pos l hpos hl, ← layerLeaf_eq_globalMod pos l hl] at h2
        linarith
      have hq5_hon : honQuery hash sk (.dom5 l tree leaf) =
          some (qWotsDigest l tree leaf (sig0.wctr ⟨l, hl⟩).toNat
            (canonicalChildRoot hash sk l (layerGlobalLeaf pos l))) := by
        dsimp only [honQuery, honWotsDigestQ]
        rw [hidx_eq, ← layerTree_eq_globalDiv pos l hpos hl, ← layerLeaf_eq_globalMod pos l hl]
        dsimp only [tree, leaf] at hgw_hon ⊢
        rw [hgw_hon]
      have hq5_addr : queryAddr (qWotsDigest l tree leaf (sig.wctr ⟨l, hl⟩).toNat curRoot) =
          some (.dom5 l tree leaf) :=
        queryAddr_qWotsDigest hl256 htree64 hleaf65
      have hq5_eq : qWotsDigest l tree leaf (sig.wctr ⟨l, hl⟩).toNat curRoot =
          qWotsDigest l tree leaf (sig0.wctr ⟨l, hl⟩).toNat
            (canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) := by
        by_contra hne
        exact hnb _ hq5_mem (.dom5 l tree leaf) hq5_addr _ hq5_hon hne (hd_eq.trans hd_hon_eq)
      obtain ⟨hwctr_nat, hcur_eq⟩ := qWotsDigest_inj
        (lt_of_lt_of_le (sig.wctr ⟨l, hl⟩).isLt (by decide))
        (lt_of_lt_of_le (sig0.wctr ⟨l, hl⟩).isLt (by decide)) hq5_eq
      have hwctr_eq : sig.wctr ⟨l, hl⟩ = sig0.wctr ⟨l, hl⟩ := BitVec.eq_of_toNat_eq hwctr_nat
      refine ⟨fun _ => hcur_eq, fun i hi => ?_⟩
      by_cases hil : i.val = l
      · have hfe : i = ⟨l, hl⟩ := Fin.ext hil; subst hfe
        refine ⟨d_hon, ?_, fun j => ?_, fun k => ?_⟩
        · rw [hwctr_eq]; exact hgw_hon
        · rw [← hd_eq]; exact (hwots_inv j).1
        · simpa only [Nat.zero_add] using hxmss.2 k
      · exact hih.2 i (by omega)
    · have hne_true : (wotsDigitSum d != WOTS_TARGET) = true := by simp [hsum_d]
      rw [hne_true] at heq
      rw [if_pos rfl] at heq
      rw [evalWithAnswerFn_pure] at heq
      cases heq

/-- **Main Deterministic Contradiction Theorem:**
If `verifySpec msg* pk (decodeSig sigBytes*) = true` for a fresh `(msg*, sigBytes*) ∉ log`,
and none of the 5 bad events occurs on the verifier's query trace `S`, then `False`! -/
theorem verifySpec_fresh_contradiction (hash : Hash) (sk : SecretKey)
    (log : SigningLog Params.sizes) (msg : Message) (sigBytes : Bytes SIG_BYTES)
    (S : Finset Query)
    (hlog_cons : ∀ m sb, log.Contains m sb →
      ∃ sig, evalWithAnswerFn hash (signSpec sk m) = some sig ∧ sb = encodeSig sig)
    (hsub : queryTrace hash (verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) (decodeSig sigBytes)) ⊆ S)
    (hver : evalWithAnswerFn hash (verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) (decodeSig sigBytes)) = true)
    (hfresh : ¬ log.Contains msg sigBytes)
    (hnb : NoBindCollision hash sk S)
    (hdom3 : NoDom3Collision hash (evalWithAnswerFn hash (keygenSpec sk)) log msg)
    (hsec6 : NoUnrevealedDom6 hash sk log S)
    (hsec9 : NoUnrevealedDom9 hash sk log S)
    (hcov4 : NoCoveredFreshDom4 hash sk log S) : False := by
  set sig := decodeSig sigBytes
  set pk := evalWithAnswerFn hash (keygenSpec sk)
  have hpk_eq : pk = canonicalXmssRoot hash sk 4 0 := by
    dsimp only [pk]; unfold keygenSpec
    rw [eval_bind_eq' hash _ _ _ (eval_xmssTreeSign_eq hash sk 4 0 0 (by decide) 0), evalWithAnswerFn_pure]
  rw [verifySpec, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
    evalWithAnswerFn_bind, evalWithAnswerFn_queryH] at hver
  rw [verifySpec, queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH,
    queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH] at hsub
  set mHash := hash (qPrehash pk msg)
  set dig := hash (qMsgDigest sig.gCtr.toNat sig.r mHash)
  have hq4_mem : qMsgDigest sig.gCtr.toNat sig.r mHash ∈ S :=
    hsub (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  have hsub1 := Finset.Subset.trans Finset.subset_union_right (Finset.Subset.trans Finset.subset_union_right hsub)
  by_cases hpow : powOk dig = true
  · have hnpow : (!powOk dig) = false := by simp [hpow]
    rw [hnpow] at hver hsub1
    rw [if_neg (by decide : false ≠ true)] at hver hsub1
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_bind] at hver
    rw [queryTrace_bind] at hsub1
    have hfors_sub := Finset.Subset.trans Finset.subset_union_left hsub1
    have hsub2 := Finset.Subset.trans Finset.subset_union_right hsub1
    rw [queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode] at hsub2
    set pos := digestPos dig
    set tree0 := layerTree pos 0
    set leaf0 := layerLeaf pos 0
    set forsRoots := evalWithAnswerFn hash (verifyForsLoop dig tree0 leaf0 sig FORS_TREES 0 (fun _ => 0))
    have hq8_mem : qForsCompress tree0 leaf0 forsRoots ∈ S :=
      hsub2 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hht_sub : queryTrace hash (verifyHtLoop pos sig HT_LAYERS 0
        (hashLoNode (hash (qForsCompress tree0 leaf0 forsRoots)))) ⊆ S := by
      have hsub3 := Finset.Subset.trans Finset.subset_union_right hsub2
      rw [queryTrace_bind] at hsub3
      exact Finset.Subset.trans Finset.subset_union_left hsub3
    generalize hht : evalWithAnswerFn hash (verifyHtLoop pos sig HT_LAYERS 0
        (hashLoNode (hash (qForsCompress tree0 leaf0 forsRoots)))) = htOpt at hver
    cases htOpt with
    | none => rw [evalWithAnswerFn_pure] at hver; cases hver
    | some topRoot =>
      rw [evalWithAnswerFn_pure] at hver
      have htop_eq : topRoot = canonicalXmssRoot hash sk 4 0 := by
        have := of_decide_eq_true hver; rwa [hpk_eq] at this
      subst htop_eq
      -- Step 1: Invert all 5 hypertree layers!
      have hht_inv := verifyHtLoop_invert hash sk log S hnb hsec9 pos (digestPos_lt dig) sig
        HT_LAYERS 0 (hashLoNode (hash (qForsCompress tree0 leaf0 forsRoots))) (Nat.zero_add _) hht_sub hht
      have hforsRoot_eq : hashLoNode (hash (qForsCompress tree0 leaf0 forsRoots)) =
          canonicalForsRoot hash sk tree0 leaf0 := by
        have h0 := hht_inv.1 (by decide)
        unfold canonicalChildRoot at h0
        rw [← layerTree_eq_globalDiv pos 0 (digestPos_lt dig) (by decide),
            ← layerLeaf_eq_globalMod pos 0 (by decide)] at h0
        exact h0
      -- Step 2: Invert FORS compress (Domain 8)
      have htree0_lt : tree0 < 2 ^ (HT_HEIGHT - 9) := by
        dsimp only [tree0]; unfold layerTree
        simp only [show (0 : Nat) < 4 by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one, Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show 9 + (HT_HEIGHT - 9) = HT_HEIGHT by decide]
        exact digestPos_lt dig
      have htree0_64 : tree0 < 2 ^ 64 :=
        lt_of_lt_of_le htree0_lt (Nat.pow_le_pow_right (by decide) (by decide))
      have hleaf0_512 : leaf0 < 512 := by
        have := layerLeaf_lt pos 0; unfold layerHp at this; simpa using this
      have hq8_addr : queryAddr (qForsCompress tree0 leaf0 forsRoots) = some (.dom8 tree0 leaf0) :=
        queryAddr_qForsCompress htree0_64 (by omega)
      have hq8_eq : qForsCompress tree0 leaf0 forsRoots = honForsCompressQ hash sk tree0 leaf0 := by
        by_contra hne
        exact hnb _ hq8_mem (.dom8 tree0 leaf0) hq8_addr _ rfl hne (hforsRoot_eq.trans (honForsRoot_eq_canonical hash sk tree0 leaf0).symm)
      have hroots_eq : forsRoots = fun t => honForsNodeVal hash sk tree0 leaf0 t.val FORS_HEIGHT 0 :=
        qForsCompress_inj hq8_eq
      -- Step 3: Invert all 9 FORS trees (Domain 7 + Domain 6)
      have hfors_inv : ∀ t : Fin FORS_TREES,
          sig.forsSk t = honForsSk hash sk tree0 leaf0 t.val (digestForsIdx dig t.val) ∧
          (∀ k : Fin FORS_HEIGHT,
            sig.forsAuth t k = honForsNodeVal hash sk tree0 leaf0 t.val k.val ((digestForsIdx dig t.val / 2 ^ k.val) ^^^ 1)) ∧
          LogRevealsForsLeaf hash sk log tree0 leaf0 t.val (digestForsIdx dig t.val) := by
        intro t
        have hft := eval_verifyForsLoop hash dig tree0 leaf0 sig S FORS_TREES 0 (fun _ => 0)
          (Nat.zero_add _) hfors_sub t (Nat.zero_le _)
        have hroot_t : evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
            (hashLoNode (hash (qForsLeaf tree0 leaf0 t.val (digestForsIdx dig t.val) (sig.forsSk t))))
            (digestForsIdx dig t.val) (sig.forsAuth t)) =
            honForsNodeVal hash sk tree0 leaf0 t.val (0 + FORS_HEIGHT) (digestForsIdx dig t.val / 2 ^ FORS_HEIGHT) := by
          rw [Nat.zero_add, Nat.div_eq_of_lt (digestForsIdx_lt dig t.val), ← hft.1]
          exact congrFun hroots_eq t
        have hclimbt := fors_climb_invert hash sk S hnb tree0 leaf0 t.val htree0_64 hleaf0_512 t.isLt
          FORS_HEIGHT 0 _ (digestForsIdx dig t.val) (sig.forsAuth t) (by decide)
          (by rw [Nat.zero_add]; exact digestForsIdx_lt dig t.val) hft.2.2 hroot_t
        have hidx32 : digestForsIdx dig t.val < 2 ^ 32 :=
          lt_of_lt_of_le (digestForsIdx_lt dig t.val) (by decide)
        have hq6_addr : queryAddr (qForsLeaf tree0 leaf0 t.val (digestForsIdx dig t.val) (sig.forsSk t)) =
            some (.dom6 tree0 leaf0 t.val (digestForsIdx dig t.val)) :=
          queryAddr_qForsLeaf htree0_64 hleaf0_512 t.isLt hidx32
        have hq6_eq : qForsLeaf tree0 leaf0 t.val (digestForsIdx dig t.val) (sig.forsSk t) =
            honForsLeafQ hash sk tree0 leaf0 t.val (digestForsIdx dig t.val) := by
          by_contra hne
          exact hnb _ hft.2.1 (.dom6 tree0 leaf0 t.val (digestForsIdx dig t.val)) hq6_addr _ rfl hne hclimbt.1
        have hsk_eq : sig.forsSk t = honForsSk hash sk tree0 leaf0 t.val (digestForsIdx dig t.val) :=
          qForsLeaf_inj hq6_eq
        have hq6_in : honForsLeafQ hash sk tree0 leaf0 t.val (digestForsIdx dig t.val) ∈ S := by
          rw [← hq6_eq]; exact hft.2.1
        have hrev_t := hsec6 tree0 leaf0 t.val (digestForsIdx dig t.val) htree0_lt hleaf0_512 t.isLt
          (digestForsIdx_lt dig t.val) hq6_in
        exact ⟨hsk_eq, fun k => by simpa only [Nat.zero_add] using hclimbt.2 k, hrev_t⟩
      -- Step 4: By `NoCoveredFreshDom4`, `qMsgDigest` MUST match some signing entry `(m_s, some sig_s) ∈ log`!
      obtain ⟨m_s, sb_s, hlog_s, sig_s, hsign_s, hq4_eq⟩ :=
        hcov4 sig.gCtr sig.r mHash hq4_mem hpow (fun t => (hfors_inv t).2.2)
      obtain ⟨hgctr_nat, hr_eq, hmHash_eq⟩ := qMsgDigest_inj sig.gCtr.isLt sig_s.gCtr.isLt hq4_eq
      have hgctr_eq : sig.gCtr = sig_s.gCtr := BitVec.eq_of_toNat_eq hgctr_nat
      -- By `NoDom3Collision`, `msg = m_s`!
      have hmsg_eq : msg = m_s := hdom3 m_s sb_s hlog_s (by
        have h1 : evalH hash (qPrehash pk msg) = mHash := rfl
        rw [h1, hpk_eq]; exact hmHash_eq)
      -- By `HonestSignWitness` for `sig_s`, ALL 7 fields of `sig` equal `sig_s`!
      have hwit_s := signSpec_some_witness hash sk m_s sig_s hsign_s
      have hdig_s_eq : dig = honSignDig hash sk m_s sig_s := by
        unfold honSignDig
        exact congrArg (evalH hash) hq4_eq
      have hsig_ext : ∀ (s1 s2 : Sig),
          s1.r = s2.r → s1.forsSk = s2.forsSk → s1.forsAuth = s2.forsAuth →
          s1.wotsSig = s2.wotsSig → s1.htAuth = s2.htAuth → s1.gCtr = s2.gCtr →
          s1.wctr = s2.wctr → s1 = s2 := by
        rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
      have hsig_eq : sig = sig_s := by
        apply hsig_ext sig sig_s hr_eq
        · funext t
          rw [(hfors_inv t).1, hwit_s.forsSk_eq t]
          dsimp only [tree0, leaf0, pos]; rw [hdig_s_eq]
        · funext t k
          rw [(hfors_inv t).2.1 k, hwit_s.forsAuth_eq t k]
          dsimp only [tree0, leaf0, pos]; rw [hdig_s_eq]
        · funext l j
          obtain ⟨d1, hgw1, hws1, _⟩ := hht_inv.2 l (Nat.zero_le _)
          obtain ⟨d2, hgw2, hws2, _⟩ := hwit_s.wots_layer l
          dsimp only [pos] at hgw1 hws1
          rw [hdig_s_eq] at hgw1 hws1
          have hd12 : (sig.wctr l, d1) = (sig_s.wctr l, d2) := Option.some.inj (hgw1.symm.trans hgw2)
          have hd_eq : d1 = d2 := congrArg Prod.snd hd12
          rw [hws1 j, hws2 j, hd_eq]
        · funext l k
          obtain ⟨_, _, _, hau1_eq⟩ := hht_inv.2 l (Nat.zero_le _)
          obtain ⟨_, _, _, hau2_eq⟩ := hwit_s.wots_layer l
          dsimp only [pos] at hau1_eq
          rw [hdig_s_eq] at hau1_eq
          rw [hau1_eq k, hau2_eq k]
        · exact hgctr_eq
        · funext l
          obtain ⟨d1, hgw1, _, _⟩ := hht_inv.2 l (Nat.zero_le _)
          obtain ⟨d2, hgw2, _, _⟩ := hwit_s.wots_layer l
          dsimp only [pos] at hgw1
          rw [hdig_s_eq] at hgw1
          exact congrArg Prod.fst (Option.some.inj (hgw1.symm.trans hgw2))
      -- Therefore `sigBytes = encodeSig sig = encodeSig sig_s = sb_s`, contradicting `hfresh`!
      obtain ⟨sig_s', hsign_s', hsb_eq⟩ := hlog_cons m_s sb_s hlog_s
      have hss' : sig_s = sig_s' := Option.some.inj (hsign_s.symm.trans hsign_s')
      have hbytes_eq : sigBytes = sb_s := by
        rw [← encodeSig_decodeSig sigBytes, hsb_eq, ← hss']
        exact congrArg encodeSig hsig_eq
      rw [hmsg_eq, hbytes_eq] at hfresh
      exact hfresh hlog_s
  · have hnpow : (!powOk dig) = true := by simp [hpow]
    rw [hnpow] at hver
    rw [if_pos rfl] at hver
    rw [evalWithAnswerFn_pure] at hver
    cases hver

end ShrincsGolfCandidate.SecurityContradiction


