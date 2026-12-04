import ShrincsGolfCandidate.Spec

/-!
# Functional Correctness and Deterministic Compression Counts

Proves:
1. `verifySpec_signSpec`: For every oracle `hash : Hash`, every `sk : SecretKey`, and every
   `msg : Message`, if `signSpec sk msg` returns `some sig`, then `verifySpec msg pk sig = true`
   where `pk = keygenSpec sk`.
-/

namespace ShrincsGolfCandidate.SpecCorrectness

open ShrincsGolf OracleComp ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec

/-- Deterministic `wotsChain` evaluation under a fixed `hash : Hash`. -/
def evalChain (hash : Hash) (layer tree leaf chain start : Nat) : Nat → Node → Node
  | 0, x => x
  | steps + 1, x =>
      evalChain hash layer tree leaf chain (start + 1) steps
        (hashLoNode (hash (qWotsChain layer tree leaf chain start x)))

theorem evalWithAnswerFn_wotsChain (hash : Hash) (layer tree leaf chain start steps : Nat) (x : Node) :
    evalWithAnswerFn hash (wotsChain layer tree leaf chain start steps x) =
      evalChain hash layer tree leaf chain start steps x := by
  induction steps generalizing start x with
  | zero => rfl
  | succ s ih =>
    simp only [wotsChain, evalChain, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
    exact ih (start + 1) _

theorem evalChain_add (hash : Hash) (layer tree leaf chain start s1 s2 : Nat) (x : Node) :
    evalChain hash layer tree leaf chain (start + s1) s2
      (evalChain hash layer tree leaf chain start s1 x) =
    evalChain hash layer tree leaf chain start (s1 + s2) x := by
  have h := congrArg (evalWithAnswerFn hash) (wotsChain_add layer tree leaf chain start s1 s2 x)
  simpa only [evalWithAnswerFn_bind, evalWithAnswerFn_wotsChain] using h

theorem evalChain_add_zero (hash : Hash) (layer tree leaf chain s1 s2 : Nat) (x : Node) :
    evalChain hash layer tree leaf chain s1 s2
      (evalChain hash layer tree leaf chain 0 s1 x) =
    evalChain hash layer tree leaf chain 0 (s1 + s2) x := by
  simpa only [Nat.zero_add] using evalChain_add hash layer tree leaf chain 0 s1 s2 x

/-- The secret seed of WOTS chain `j < 21` at `(layer, tree, leaf)` under `hash`. -/
def wotsSkNode (hash : Hash) (layer tree leaf j : Nat) (sk : SecretKey) : Node :=
  let ans := hash (qPrfWots layer tree leaf (j / 2) sk)
  if j % 2 = 0 then hashLoNode ans else hashHiNode ans

/-- The full WOTS endpoint of chain `j < 21` at `(layer, tree, leaf)`. -/
def wotsEndpoint (hash : Hash) (layer tree leaf j : Nat) (sk : SecretKey) : Node :=
  evalChain hash layer tree leaf j 0 (wotsMaxDigit j) (wotsSkNode hash layer tree leaf j sk)

/-- The XMSS leaf value at `(layer, tree, leaf)`. -/
def xmssLeafVal (hash : Hash) (layer tree leaf : Nat) (sk : SecretKey) : Node :=
  hashLoNode (hash (qWotsCompress layer tree leaf fun j => wotsEndpoint hash layer tree leaf j.val sk))

/-- `wotsLeafGen` always produces the exact same endpoints (`xmssLeafVal`) regardless of `capture`
(assuming `capture j ≤ wotsMaxDigit j`), and captures `evalChain 0 (capture j)` at each chain `j`. -/
theorem eval_wotsLeafGen (hash : Hash) (layer tree leaf : Nat) (sk : SecretKey)
    (capture : Fin WOTS_LEN → Nat) (hcap : ∀ j, capture j ≤ wotsMaxDigit j.val) :
    let res := evalWithAnswerFn hash (wotsLeafGen layer tree leaf sk capture)
    res.1 = xmssLeafVal hash layer tree leaf sk ∧
    ∀ j : Fin WOTS_LEN, res.2 j =
      evalChain hash layer tree leaf j.val 0 (capture j) (wotsSkNode hash layer tree leaf j.val sk) := by
  have hgo : ∀ (rem p : Nat) (ends caps : Fin WOTS_LEN → Node),
      p + rem = 11 →
      (∀ j : Fin WOTS_LEN, j.val < 2 * p →
        ends j = wotsEndpoint hash layer tree leaf j.val sk ∧
        caps j = evalChain hash layer tree leaf j.val 0 (capture j) (wotsSkNode hash layer tree leaf j.val sk)) →
      ∀ j : Fin WOTS_LEN,
        (evalWithAnswerFn hash (wotsLeafPairs layer tree leaf sk capture rem p ends caps)).1 j =
          wotsEndpoint hash layer tree leaf j.val sk ∧
        (evalWithAnswerFn hash (wotsLeafPairs layer tree leaf sk capture rem p ends caps)).2 j =
          evalChain hash layer tree leaf j.val 0 (capture j) (wotsSkNode hash layer tree leaf j.val sk) := by
    intro rem
    induction rem with
    | zero =>
      intro p ends caps hsum hinv j
      simp only [wotsLeafPairs, evalWithAnswerFn_pure]
      have hj : j.val < 2 * p := by have := j.isLt; dsimp [WOTS_LEN] at this; omega
      exact hinv j hj
    | succ rem ih =>
      intro p ends caps hsum hinv
      have hp : p < 11 := by omega
      simp only [wotsLeafPairs, hp, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
        evalWithAnswerFn_wotsChain]
      have hj0 : 2 * p < WOTS_LEN := by dsimp [WOTS_LEN]; omega
      have hsk0 : hashLoNode (hash (qPrfWots layer tree leaf p sk)) =
          wotsSkNode hash layer tree leaf (2 * p) sk := by
        unfold wotsSkNode
        have hdiv : (2 * p) / 2 = p := by omega
        have hmod : (2 * p) % 2 = 0 := by omega
        rw [if_pos hmod]
        exact congrArg (fun q => hashLoNode (hash q)) (by rw [hdiv])
      have h0_eq :
          evalChain hash layer tree leaf (2 * p) (capture ⟨2 * p, hj0⟩)
            (wotsMaxDigit (2 * p) - capture ⟨2 * p, hj0⟩)
            (evalChain hash layer tree leaf (2 * p) 0 (capture ⟨2 * p, hj0⟩)
              (hashLoNode (hash (qPrfWots layer tree leaf p sk)))) =
          wotsEndpoint hash layer tree leaf (2 * p) sk := by
        rw [evalChain_add_zero, Nat.add_sub_of_le (hcap ⟨2 * p, hj0⟩), hsk0]; rfl
      by_cases h1 : 2 * p + 1 < WOTS_LEN
      · simp only [h1, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_wotsChain]
        have hsk1 : hashHiNode (hash (qPrfWots layer tree leaf p sk)) =
            wotsSkNode hash layer tree leaf (2 * p + 1) sk := by
          unfold wotsSkNode
          have hdiv : (2 * p + 1) / 2 = p := by omega
          have hmod : (2 * p + 1) % 2 ≠ 0 := by omega
          rw [if_neg hmod]
          exact congrArg (fun q => hashHiNode (hash q)) (by rw [hdiv])
        have h1_eq :
            evalChain hash layer tree leaf (2 * p + 1) (capture ⟨2 * p + 1, h1⟩)
              (wotsMaxDigit (2 * p + 1) - capture ⟨2 * p + 1, h1⟩)
              (evalChain hash layer tree leaf (2 * p + 1) 0 (capture ⟨2 * p + 1, h1⟩)
                (hashHiNode (hash (qPrfWots layer tree leaf p sk)))) =
            wotsEndpoint hash layer tree leaf (2 * p + 1) sk := by
          rw [evalChain_add_zero, Nat.add_sub_of_le (hcap ⟨2 * p + 1, h1⟩), hsk1]; rfl
        apply ih (p + 1) _ _ (by omega)
        intro j hjlt
        by_cases heq1 : j = ⟨2 * p + 1, h1⟩
        · subst heq1; simp only [Function.update_self]; exact ⟨h1_eq, by rw [hsk1]⟩
        · rw [Function.update_of_ne heq1, Function.update_of_ne heq1]
          by_cases heq0 : j = ⟨2 * p, hj0⟩
          · subst heq0; simp only [Function.update_self]; exact ⟨h0_eq, by rw [hsk0]⟩
          · rw [Function.update_of_ne heq0, Function.update_of_ne heq0]
            have hlt : j.val < 2 * p := by
              have hne0 : j.val ≠ 2 * p := fun h => heq0 (Fin.ext h)
              have hne1 : j.val ≠ 2 * p + 1 := fun h => heq1 (Fin.ext h)
              omega
            exact hinv j hlt
      · simp only [h1, ↓reduceDIte]
        apply ih (p + 1) _ _ (by omega)
        intro j hjlt
        by_cases heq0 : j = ⟨2 * p, hj0⟩
        · subst heq0; simp only [Function.update_self]; exact ⟨h0_eq, by rw [hsk0]⟩
        · rw [Function.update_of_ne heq0, Function.update_of_ne heq0]
          have hlt : j.val < 2 * p := by
            have hne0 : j.val ≠ 2 * p := fun h => heq0 (Fin.ext h)
            have hj21 := j.isLt; dsimp [WOTS_LEN] at h1 hj21; omega
          exact hinv j hlt
  have hall := hgo 11 0 (fun _ => 0) (fun _ => 0) rfl (fun j hj => by omega)
  dsimp only
  simp only [wotsLeafGen, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_pure]
  refine ⟨?_, fun j => (hall j).2⟩
  unfold xmssLeafVal
  exact congrArg (fun q => hashLoNode (hash q))
    (congrArg (qWotsCompress layer tree leaf) (funext fun j => (hall j).1))

theorem eval_merkleClimb_merkleReduce_eq (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query)
    (H level : Nat) (nodes : Fin (2 ^ H) → Node) (target : Nat) (ht : target < 2 ^ H)
    (r : Node × (Fin H → Node))
    (hr : evalWithAnswerFn hash (merkleReduce pairQuery H level nodes target) = r) :
    evalWithAnswerFn hash (merkleClimb pairQuery H level (nodes ⟨target, ht⟩) target r.2) = r.1 := by
  subst hr
  exact eval_merkleClimb_merkleReduce hash pairQuery H level nodes target ht

theorem eval_merkleReduce_height_eq (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query)
    {H1 H2 : Nat} (hH : H1 = H2) (level : Nat)
    (f : Nat → Node) (target : Nat) :
    (evalWithAnswerFn hash (merkleReduce pairQuery H1 level (fun i : Fin (2 ^ H1) => f i.val) target)).1 =
    (evalWithAnswerFn hash (merkleReduce pairQuery H2 level (fun i : Fin (2 ^ H2) => f i.val) target)).1 := by
  subst hH; rfl

/-- `merkleReduce` root does NOT depend on `target`. -/
theorem eval_merkleReduce_root_indep (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node) (t1 t2 : Nat),
      (evalWithAnswerFn hash (merkleReduce pairQuery H level nodes t1)).1 =
      (evalWithAnswerFn hash (merkleReduce pairQuery H level nodes t2)).1 := by
  intro H
  induction H with
  | zero => intro level nodes t1 t2; simp [merkleReduce]
  | succ H ih =>
    intro level nodes t1 t2
    simp only [merkleReduce, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact ih (level + 1) _ (t1 >>> 1) (t2 >>> 1)

/-- `xmssTreeSign` returns the deterministic XMSS root, valid auth path for `targetLeaf`,
and WOTS+C signature values for `d` at `targetLeaf`. -/
theorem eval_xmssTreeSign (hash : Hash) (layer tree targetLeaf : Nat)
    (ht : targetLeaf < 2 ^ layerHp layer) (d : Node) (sk : SecretKey) :
    let res := evalWithAnswerFn hash (xmssTreeSign layer tree targetLeaf d sk)
    let leaves : Fin (2 ^ layerHp layer) → Node := fun i => xmssLeafVal hash layer tree i.val sk
    res.1 = (evalWithAnswerFn hash (merkleReduce (qXmssNode layer tree) (layerHp layer) 0 leaves targetLeaf)).1 ∧
    res.2.1 = (evalWithAnswerFn hash (merkleReduce (qXmssNode layer tree) (layerHp layer) 0 leaves targetLeaf)).2 ∧
    ∀ j : Fin WOTS_LEN, res.2.2 j =
      evalChain hash layer tree targetLeaf j.val 0 (wotsDigit d j.val)
        (wotsSkNode hash layer tree targetLeaf j.val sk) := by
  have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ layerHp layer) → Node) (wsig : Fin WOTS_LEN → Node),
      idx + rem = 2 ^ layerHp layer →
      (∀ i : Fin (2 ^ layerHp layer), i.val < idx → leaves i = xmssLeafVal hash layer tree i.val sk) →
      (targetLeaf < idx → ∀ j : Fin WOTS_LEN,
        wsig j = evalChain hash layer tree targetLeaf j.val 0 (wotsDigit d j.val)
          (wotsSkNode hash layer tree targetLeaf j.val sk)) →
      (evalWithAnswerFn hash (xmssLeavesLoop layer tree targetLeaf d sk rem idx leaves wsig)).1 =
        (fun i : Fin (2 ^ layerHp layer) => xmssLeafVal hash layer tree i.val sk) ∧
      ∀ j : Fin WOTS_LEN, (evalWithAnswerFn hash (xmssLeavesLoop layer tree targetLeaf d sk rem idx leaves wsig)).2 j =
        evalChain hash layer tree targetLeaf j.val 0 (wotsDigit d j.val)
          (wotsSkNode hash layer tree targetLeaf j.val sk) := by
    intro rem
    induction rem with
    | zero =>
      intro idx leaves wsig hsum hinv hw
      simp only [xmssLeavesLoop, evalWithAnswerFn_pure]
      refine ⟨funext fun i => hinv i (by have := i.isLt; omega), hw (by omega)⟩
    | succ rem ih =>
      intro idx leaves wsig hsum hinv hw
      have hlt : idx < 2 ^ layerHp layer := by omega
      simp only [xmssLeavesLoop, hlt, ↓reduceDIte, evalWithAnswerFn_bind]
      let cap : Fin WOTS_LEN → Nat :=
        if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0
      have hcap : ∀ j : Fin WOTS_LEN, cap j ≤ wotsMaxDigit j.val := by
        intro j; dsimp [cap]; split_ifs
        · exact wotsDigit_le d j.val
        · exact Nat.zero_le _
      have hwg := eval_wotsLeafGen hash layer tree idx sk cap hcap
      apply ih (idx + 1) _ _ (by omega)
      · intro i hilt
        by_cases heq : i = ⟨idx, hlt⟩
        · subst heq; simp only [Function.update_self]; exact hwg.1
        · rw [Function.update_of_ne heq]
          have hne : i.val ≠ idx := fun h => heq (Fin.ext h)
          exact hinv i (by omega)
      · intro htlt j
        by_cases heq : idx = targetLeaf
        · subst heq
          simp only [↓reduceIte]
          have hj := hwg.2 j
          dsimp [cap] at hj
          simpa only [↓reduceIte] using hj
        · simp only [heq, ↓reduceIte]
          exact hw (by omega) j
  have hall := hgo (2 ^ layerHp layer) 0 (fun _ => 0) (fun _ => 0) (Nat.zero_add _)
    (fun i hi => by omega) (fun h => by omega)
  dsimp only
  simp only [xmssTreeSign, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [hall.1]
  exact ⟨rfl, rfl, hall.2⟩

theorem eval_xmssTreeSign_fst (hash : Hash) (layer tree targetLeaf : Nat)
    (ht : targetLeaf < 2 ^ layerHp layer) (d : Node) (sk : SecretKey) :
    (evalWithAnswerFn hash (xmssTreeSign layer tree targetLeaf d sk)).1 =
      (evalWithAnswerFn hash (merkleReduce (qXmssNode layer tree) (layerHp layer) 0
        (fun i : Fin (2 ^ layerHp layer) => xmssLeafVal hash layer tree i.val sk) targetLeaf)).1 :=
  (eval_xmssTreeSign hash layer tree targetLeaf ht d sk).1

/-- `grindPow` returns `(gCtr, dig)` with `dig = hash (qMsgDigest gCtr.toNat r mHash)` and `powOk dig = true`. -/
theorem eval_grindPow_some (hash : Hash) (r : Node) (mHash : BitVec 256)
    (gCtr : BitVec 32) (dig : BitVec 256)
    (h : evalWithAnswerFn hash (grindPow r mHash) = some (gCtr, dig)) :
    dig = hash (qMsgDigest gCtr.toNat r mHash) ∧ powOk dig = true := by
  have hgo : ∀ (rem ctr : Nat), ctr + rem ≤ POW_MAX_CTR →
      evalWithAnswerFn hash (grindPowLoop r mHash rem ctr) = some (gCtr, dig) →
      dig = hash (qMsgDigest gCtr.toNat r mHash) ∧ powOk dig = true := by
    intro rem
    induction rem with
    | zero => intro ctr _ heq; simp [grindPowLoop] at heq
    | succ rem ih =>
      intro ctr hle heq
      simp only [grindPowLoop, evalWithAnswerFn_bind, evalWithAnswerFn_queryH] at heq
      by_cases hok : powOk (hash (qMsgDigest ctr r mHash)) = true
      · simp only [hok, ↓reduceIte, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨hgc, hdg⟩
        subst hgc; subst hdg
        have hctr32 : ctr < 2 ^ 32 := by dsimp [POW_MAX_CTR] at hle; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr32]
        exact ⟨rfl, hok⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at heq
        exact ih (ctr + 1) (by omega) heq
  exact hgo POW_MAX_CTR 0 (by omega) h

/-- `grindWots` returns `(wctr, d)` with `d = hashLoNode (hash (qWotsDigest ...))` and `wotsDigitSum d = 830`. -/
theorem eval_grindWots_some (hash : Hash) (layer tree leaf : Nat) (root : Node)
    (wctr : BitVec 16) (d : Node)
    (h : evalWithAnswerFn hash (grindWots layer tree leaf root) = some (wctr, d)) :
    d = hashLoNode (hash (qWotsDigest layer tree leaf wctr.toNat root)) ∧
    wotsDigitSum d = WOTS_TARGET := by
  have hgo : ∀ (rem ctr : Nat), ctr + rem ≤ WOTS_MAX_CTR →
      evalWithAnswerFn hash (grindWotsLoop layer tree leaf root rem ctr) = some (wctr, d) →
      d = hashLoNode (hash (qWotsDigest layer tree leaf wctr.toNat root)) ∧
      wotsDigitSum d = WOTS_TARGET := by
    intro rem
    induction rem with
    | zero => intro ctr _ heq; simp [grindWotsLoop] at heq
    | succ rem ih =>
      intro ctr hle heq
      simp only [grindWotsLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode] at heq
      by_cases hok : wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf ctr root))) = WOTS_TARGET
      · simp only [hok, ↓reduceIte, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨hwc, hd⟩
        subst hwc; subst hd
        have hctr16 : ctr < 2 ^ 16 := by dsimp [WOTS_MAX_CTR] at hle; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr16]
        exact ⟨rfl, hok⟩
      · simp only [hok, ↓reduceIte] at heq
        exact ih (ctr + 1) (by omega) heq
  exact hgo WOTS_MAX_CTR 0 (by omega) h

/-- The secret seed of FORS leaf `idx` in tree `t` at `(tree0, leaf0)` under `hash`. -/
def forsSkNode (hash : Hash) (tree0 leaf0 t idx : Nat) (sk : SecretKey) : Node :=
  let ans := hash (qPrfFors tree0 leaf0 t (idx / 2) sk)
  if idx % 2 = 0 then hashLoNode ans else hashHiNode ans

/-- The FORS leaf value at `(tree0, leaf0, t, idx)` under `hash`. -/
def forsLeafVal (hash : Hash) (tree0 leaf0 t idx : Nat) (sk : SecretKey) : Node :=
  hashLoNode (hash (qForsLeaf tree0 leaf0 t idx (forsSkNode hash tree0 leaf0 t idx sk)))

private theorem eval_forsPairsLoop (hash : Hash) (tree0 leaf0 t target : Nat)
    (htgt : target < 2 ^ FORS_HEIGHT) (sk : SecretKey) :
    ∀ (rem p : Nat) (leaves : Fin (2 ^ FORS_HEIGHT) → Node) (chosen : Node),
      p + rem = 2 ^ (FORS_HEIGHT - 1) →
      (∀ i : Fin (2 ^ FORS_HEIGHT), i.val < 2 * p →
        leaves i = forsLeafVal hash tree0 leaf0 t i.val sk) →
      (target < 2 * p → chosen = forsSkNode hash tree0 leaf0 t target sk) →
      (evalWithAnswerFn hash (forsPairsLoop tree0 leaf0 t target sk rem p leaves chosen)).1 =
        (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) ∧
      (evalWithAnswerFn hash (forsPairsLoop tree0 leaf0 t target sk rem p leaves chosen)).2 =
        forsSkNode hash tree0 leaf0 t target sk := by
  intro rem
  induction rem with
  | zero =>
    intro p leaves chosen hsum hinv hch
    simp only [forsPairsLoop, evalWithAnswerFn_pure]
    refine ⟨funext fun i => hinv i (by have := i.isLt; dsimp [FORS_HEIGHT] at hsum this ⊢; omega),
      hch (by dsimp [FORS_HEIGHT] at hsum htgt ⊢; omega)⟩
  | succ rem ih =>
    intro p leaves chosen hsum hinv hch
    have hp : p < 2 ^ (FORS_HEIGHT - 1) := by omega
    simp only [forsPairsLoop, hp, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
      evalWithAnswerFn_hashNode]
    have hsk0 : hashLoNode (hash (qPrfFors tree0 leaf0 t p sk)) =
        forsSkNode hash tree0 leaf0 t (2 * p) sk := by
      unfold forsSkNode
      have hdiv : (2 * p) / 2 = p := by omega
      have hmod : (2 * p) % 2 = 0 := by omega
      rw [if_pos hmod]
      exact congrArg (fun q => hashLoNode (hash q)) (by rw [hdiv])
    have hsk1 : hashHiNode (hash (qPrfFors tree0 leaf0 t p sk)) =
        forsSkNode hash tree0 leaf0 t (2 * p + 1) sk := by
      unfold forsSkNode
      have hdiv : (2 * p + 1) / 2 = p := by omega
      have hmod : (2 * p + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod]
      exact congrArg (fun q => hashHiNode (hash q)) (by rw [hdiv])
    have h0 : 2 * p < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp ⊢; omega
    have h1 : 2 * p + 1 < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp ⊢; omega
    apply ih (p + 1) _ _ (by omega)
    · intro i hi
      by_cases heq1 : i = ⟨2 * p + 1, h1⟩
      · subst heq1; simp only [Function.update_self]; unfold forsLeafVal
        exact congrArg (fun q => hashLoNode (hash q)) (by rw [hsk1])
      · rw [Function.update_of_ne heq1]
        by_cases heq0 : i = ⟨2 * p, h0⟩
        · subst heq0; simp only [Function.update_self]; unfold forsLeafVal
          exact congrArg (fun q => hashLoNode (hash q)) (by rw [hsk0])
        · rw [Function.update_of_ne heq0]
          have hne0 : i.val ≠ 2 * p := fun h => heq0 (Fin.ext h)
          have hne1 : i.val ≠ 2 * p + 1 := fun h => heq1 (Fin.ext h)
          exact hinv i (by omega)
    · intro htlt
      by_cases heq0 : 2 * p = target
      · subst heq0; simp only [↓reduceIte]; exact hsk0
      · by_cases heq1 : 2 * p + 1 = target
        · subst heq1; simp only [heq0, ↓reduceIte]; exact hsk1
        · simp only [heq0, heq1, ↓reduceIte]; exact hch (by omega)

/-- Deterministic FORS tree result (root, auth path) for tree `t` and target `idx`. -/
@[irreducible] def forsTreeRes (hash : Hash) (tree0 leaf0 t idx : Nat) (sk : SecretKey) :
    Node × (Fin FORS_HEIGHT → Node) :=
  evalWithAnswerFn hash (merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0
    (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) idx)

private theorem forsTreeRes_def (hash : Hash) (tree0 leaf0 t idx : Nat) (sk : SecretKey) :
    forsTreeRes hash tree0 leaf0 t idx sk =
    evalWithAnswerFn hash (merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk) idx) := by
  unfold forsTreeRes; rfl

private theorem eval_bind_eq {α β : Type} (hash : Hash)
    (ma : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) (a : α)
    (ha : evalWithAnswerFn hash ma = a) :
    evalWithAnswerFn hash (ma >>= f) = evalWithAnswerFn hash (f a) := by
  rw [evalWithAnswerFn_bind, ha]

private theorem eval_bind_elim {α β : Type} (hash : Hash)
    (ma : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) (b : β)
    (h : evalWithAnswerFn hash (ma >>= f) = b) :
    ∃ a, evalWithAnswerFn hash ma = a ∧ evalWithAnswerFn hash (f a) = b :=
  ⟨evalWithAnswerFn hash ma, rfl, by rw [← evalWithAnswerFn_bind]; exact h⟩

private theorem eval_forsTreesLoop (hash : Hash) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) (sk : SecretKey) :
    ∀ (rem t : Nat) (roots sks : Fin FORS_TREES → Node)
      (auths : Fin FORS_TREES → Fin FORS_HEIGHT → Node),
      t + rem = FORS_TREES →
      (∀ i : Fin FORS_TREES, i.val < t →
        roots i = (forsTreeRes hash tree0 leaf0 i.val (forsIdx i) sk).1 ∧
        sks i = forsSkNode hash tree0 leaf0 i.val (forsIdx i) sk ∧
        auths i = (forsTreeRes hash tree0 leaf0 i.val (forsIdx i) sk).2) →
      evalWithAnswerFn hash (forsTreesLoop tree0 leaf0 forsIdx sk rem t roots sks auths) =
        (fun i : Fin FORS_TREES => (forsTreeRes hash tree0 leaf0 i.val (forsIdx i) sk).1,
         fun i : Fin FORS_TREES => forsSkNode hash tree0 leaf0 i.val (forsIdx i) sk,
         fun i : Fin FORS_TREES => (forsTreeRes hash tree0 leaf0 i.val (forsIdx i) sk).2) := by
  intro rem
  induction rem with
  | zero =>
    intro t roots sks auths hsum hinv
    simp only [forsTreesLoop, evalWithAnswerFn_pure]
    apply Prod.ext
    · funext i; exact (hinv i (by have := i.isLt; omega)).1
    · apply Prod.ext
      · funext i; exact (hinv i (by have := i.isLt; omega)).2.1
      · funext i; exact (hinv i (by have := i.isLt; omega)).2.2
  | succ rem ih =>
    intro t roots sks auths hsum hinv
    have ht : t < FORS_TREES := by omega
    rw [forsTreesLoop, dif_pos ht]
    have hp := eval_forsPairsLoop hash tree0 leaf0 t (forsIdx ⟨t, ht⟩) (hidx ⟨t, ht⟩) sk
      (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0 (Nat.zero_add _) (fun _ h => by omega) (fun h => by omega)
    rw [eval_bind_eq hash _ _
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t i.val sk,
       forsSkNode hash tree0 leaf0 t (forsIdx ⟨t, ht⟩) sk)
      (Prod.ext hp.1 hp.2)]
    rw [eval_bind_eq hash _ _
      (forsTreeRes hash tree0 leaf0 t (forsIdx ⟨t, ht⟩) sk)
      (forsTreeRes_def hash tree0 leaf0 t (forsIdx ⟨t, ht⟩) sk).symm]
    apply ih (t + 1) _ _ _ (by omega)
    intro i hilt
    by_cases heq : i = ⟨t, ht⟩
    · subst heq
      rw [Function.update_self, Function.update_self, Function.update_self]
      have hv : (⟨t, ht⟩ : Fin FORS_TREES).val = t := rfl
      rw [hv]
      exact ⟨rfl, rfl, rfl⟩
    · rw [Function.update_of_ne heq, Function.update_of_ne heq, Function.update_of_ne heq]
      have hne : i.val ≠ t := fun h => heq (Fin.ext h)
      exact hinv i (by omega)

/-- FORS signing produces leaves, auth paths, and root such that FORS verification recovers the exact `forsRoot`. -/
theorem eval_forsSign_verify (hash : Hash) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) (sk : SecretKey)
    (res : Node × (Fin FORS_TREES → Node) × (Fin FORS_TREES → Fin FORS_HEIGHT → Node))
    (hres : evalWithAnswerFn hash (forsSign tree0 leaf0 forsIdx sk) = res) :
    let roots : Fin FORS_TREES → Node := fun t =>
      let idx := forsIdx t
      let leaf := hashLoNode (hash (qForsLeaf tree0 leaf0 t.val idx (res.2.1 t)))
      evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0 leaf idx (res.2.2 t))
    hashLoNode (hash (qForsCompress tree0 leaf0 roots)) = res.1 := by
  have ht_eq := eval_forsTreesLoop hash tree0 leaf0 forsIdx hidx sk FORS_TREES 0
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (Nat.zero_add _) (fun _ h => by omega)
  have hres_eq : res =
      (hashLoNode (hash (qForsCompress tree0 leaf0 fun t => (forsTreeRes hash tree0 leaf0 t.val (forsIdx t) sk).1)),
       fun t => forsSkNode hash tree0 leaf0 t.val (forsIdx t) sk,
       fun t => (forsTreeRes hash tree0 leaf0 t.val (forsIdx t) sk).2) := by
    rw [← hres, forsSign, evalWithAnswerFn_bind, ht_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode,
      evalWithAnswerFn_pure]
  rw [hres_eq]
  refine congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsCompress tree0 leaf0) (funext fun t => ?_))
  have h := eval_merkleClimb_merkleReduce hash (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
    (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t.val i.val sk) (forsIdx t) (hidx t)
  rw [← forsTreeRes_def] at h
  exact h

/-- `forsSign`'s root equals `qForsCompress` applied to the FORS tree roots (independent of `forsIdx`). -/
theorem eval_forsSign_fst (hash : Hash) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) (sk : SecretKey) :
    (evalWithAnswerFn hash (forsSign tree0 leaf0 forsIdx sk)).1 =
      hashLoNode (hash (qForsCompress tree0 leaf0 fun t =>
        (evalWithAnswerFn hash (merkleReduce (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
          (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t.val i.val sk) (forsIdx t))).1)) := by
  have ht_eq := eval_forsTreesLoop hash tree0 leaf0 forsIdx hidx sk FORS_TREES 0
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (Nat.zero_add _) (fun _ h => by omega)
  rw [forsSign, eval_bind_eq hash _ _ _ ht_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_pure]
  refine congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsCompress tree0 leaf0) (funext fun t => ?_))
  exact congrArg Prod.fst (forsTreeRes_def hash tree0 leaf0 t.val (forsIdx t) sk)

private theorem eval_match_option_some {α β : Type} (hash : Hash)
    (opt : Option α) (f : α → OracleComp HashSpec (Option β)) (b : β)
    (h : evalWithAnswerFn hash (match opt with | some a => f a | none => pure none) = some b) :
    ∃ a, opt = some a ∧ evalWithAnswerFn hash (f a) = some b := by
  cases opt with
  | none => simp only [evalWithAnswerFn_pure] at h; cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem eval_verifyForsLoop (hash : Hash) (dig : BitVec 256) (tree0 leaf0 : Nat) (sig : Sig) :
    evalWithAnswerFn hash (verifyForsLoop dig tree0 leaf0 sig FORS_TREES 0 (fun _ => 0)) =
      fun i : Fin FORS_TREES =>
        let idx := digestForsIdx dig i.val
        evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0
          (hashLoNode (hash (qForsLeaf tree0 leaf0 i.val idx (sig.forsSk i))))
          idx (sig.forsAuth i)) := by
  have hgo : ∀ (rem t : Nat) (acc : Fin FORS_TREES → Node),
      t + rem = FORS_TREES →
      (∀ i : Fin FORS_TREES, i.val < t →
        acc i = evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0
          (hashLoNode (hash (qForsLeaf tree0 leaf0 i.val (digestForsIdx dig i.val) (sig.forsSk i))))
          (digestForsIdx dig i.val) (sig.forsAuth i))) →
      evalWithAnswerFn hash (verifyForsLoop dig tree0 leaf0 sig rem t acc) =
        fun i : Fin FORS_TREES =>
          evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0
            (hashLoNode (hash (qForsLeaf tree0 leaf0 i.val (digestForsIdx dig i.val) (sig.forsSk i))))
            (digestForsIdx dig i.val) (sig.forsAuth i)) := by
    intro rem
    induction rem with
    | zero =>
      intro t acc hsum hinv
      simp only [verifyForsLoop, evalWithAnswerFn_pure]
      funext i; exact hinv i (by have := i.isLt; omega)
    | succ rem ih =>
      intro t acc hsum hinv
      have ht : t < FORS_TREES := by omega
      simp only [verifyForsLoop, ht, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
      apply ih (t + 1) _ (by omega)
      intro i hilt
      by_cases heq : i = ⟨t, ht⟩
      · subst heq; simp only [Function.update_self]
      · rw [Function.update_of_ne heq]
        exact hinv i (by have : i.val ≠ t := fun h => heq (Fin.ext h); omega)
  exact hgo FORS_TREES 0 (fun _ => 0) (Nat.zero_add _) (fun i hi => by omega)

private theorem eval_verifyWotsLoop (hash : Hash) (sk : SecretKey) (sig : Sig)
    (l : Nat) (hl : l < HT_LAYERS) (tree leaf : Nat) (d : Node)
    (hwsig : ∀ j : Fin WOTS_LEN, sig.wotsSig ⟨l, hl⟩ j =
      evalChain hash l tree leaf j.val 0 (wotsDigit d j.val) (wotsSkNode hash l tree leaf j.val sk)) :
    evalWithAnswerFn hash (verifyWotsLoop sig l hl tree leaf d WOTS_LEN 0 (fun _ => 0)) =
      (fun j : Fin WOTS_LEN => wotsEndpoint hash l tree leaf j.val sk) := by
  have hgw : ∀ (rem j : Nat) (ends : Fin WOTS_LEN → Node),
      j + rem = WOTS_LEN →
      (∀ k : Fin WOTS_LEN, k.val < j → ends k = wotsEndpoint hash l tree leaf k.val sk) →
      evalWithAnswerFn hash (verifyWotsLoop sig l hl tree leaf d rem j ends) =
        (fun k : Fin WOTS_LEN => wotsEndpoint hash l tree leaf k.val sk) := by
    intro rem
    induction rem with
    | zero =>
      intro j ends hsum hinv
      simp only [verifyWotsLoop, evalWithAnswerFn_pure]
      funext k; exact hinv k (by have := k.isLt; omega)
    | succ rem ih =>
      intro j ends hsum hinv
      have hj : j < WOTS_LEN := by omega
      simp only [verifyWotsLoop, hj, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_wotsChain]
      apply ih (j + 1) _ (by omega)
      intro k hklt
      by_cases heq : k = ⟨j, hj⟩
      · subst heq
        simp only [Function.update_self]
        rw [hwsig ⟨j, hj⟩]
        dsimp only
        rw [evalChain_add_zero, Nat.add_sub_of_le (wotsDigit_le d j)]
        rfl
      · rw [Function.update_of_ne heq]
        exact hinv k (by have : k.val ≠ j := fun h => heq (Fin.ext h); omega)
  exact hgw WOTS_LEN 0 (fun _ => 0) (Nat.zero_add _) (fun k hk => by omega)

theorem eval_signTopLeaves (hash : Hash) (sk : SecretKey) :
    evalWithAnswerFn hash (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)) =
      (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) := by
  have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ 7) → Node),
      idx + rem = 2 ^ 7 →
      (∀ i : Fin (2 ^ 7), i.val < idx → leaves i = xmssLeafVal hash 4 0 i.val sk) →
      evalWithAnswerFn hash (signTopLeavesLoop sk rem idx leaves) =
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) := by
    intro rem
    induction rem with
    | zero =>
      intro idx leaves hsum hinv
      simp only [signTopLeavesLoop, evalWithAnswerFn_pure]
      funext i; exact hinv i (by have := i.isLt; omega)
    | succ rem ih =>
      intro idx leaves hsum hinv
      have hlt : idx < 2 ^ 7 := by omega
      simp only [signTopLeavesLoop, hlt, ↓reduceDIte, evalWithAnswerFn_bind]
      have hwg := eval_wotsLeafGen hash 4 0 idx sk (fun _ => 0) (fun _ => Nat.zero_le _)
      apply ih (idx + 1) _ (by omega)
      intro i hilt
      by_cases heq : i = ⟨idx, hlt⟩
      · subst heq; simp only [Function.update_self]; exact hwg.1
      · rw [Function.update_of_ne heq]
        exact hinv i (by have : i.val ≠ idx := fun h => heq (Fin.ext h); omega)
  exact hgo (2 ^ 7) 0 (fun _ => 0) (Nat.zero_add _) (fun i hi => by omega)

private theorem eval_signLayers_pres (hash : Hash) (sk : SecretKey) (pos : Nat)
    (l : Nat) (hl5 : l < HT_LAYERS)
    (root4 : Node) (wsigs4 : Fin HT_LAYERS → Fin WOTS_LEN → Node)
    (auths4 : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
    (wctrs4 : Fin HT_LAYERS → BitVec 16) :
    ∀ (m k : Nat) (c' : Node)
      (ws' : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (au' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wc' : Fin HT_LAYERS → BitVec 16),
      k + m = 4 → l < k →
      evalWithAnswerFn hash (signLayersLoop sk pos m k c' ws' au' wc') =
        some (root4, wsigs4, auths4, wctrs4) →
      wsigs4 ⟨l, hl5⟩ = ws' ⟨l, hl5⟩ ∧
      auths4 ⟨l, hl5⟩ = au' ⟨l, hl5⟩ ∧
      wctrs4 ⟨l, hl5⟩ = wc' ⟨l, hl5⟩ := by
  intro m
  induction m with
  | zero =>
    intro k c' ws' au' wc' _ _ hrec
    simp only [signLayersLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hrec
    rcases hrec with ⟨_, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | succ m ihm =>
    intro k c' ws' au' wc' hm hgt hrec
    have hk4 : k < 4 := by omega
    have hk5 : k < HT_LAYERS := by dsimp [HT_LAYERS]; omega
    simp only [signLayersLoop, hk4, ↓reduceDIte, evalWithAnswerFn_bind] at hrec
    generalize hgwk : evalWithAnswerFn hash (grindWots k (layerTree pos k) (layerLeaf pos k) c') = gwOpt at hrec
    rcases gwOpt with _ | ⟨wck, dk⟩
    · simp only [evalWithAnswerFn_pure] at hrec; cases hrec
    rw [evalWithAnswerFn_bind] at hrec
    obtain ⟨h1, h2, h3⟩ := ihm (k + 1) _ _ _ _ (by omega) (by omega) hrec
    have hne : (⟨l, hl5⟩ : Fin HT_LAYERS) ≠ ⟨k, hk5⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    simp only [Function.update_of_ne hne, hne, ↓reduceDIte] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

private theorem eval_signLayers_verify (hash : Hash) (sk : SecretKey) (pos : Nat) (sig : Sig)
    (root4 : Node) (wsigs4 : Fin HT_LAYERS → Fin WOTS_LEN → Node)
    (auths4 : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
    (wctrs4 : Fin HT_LAYERS → BitVec 16)
    (hws_agree : ∀ (l : Nat), l < 4 → ∀ (hl5 : l < HT_LAYERS), sig.wotsSig ⟨l, hl5⟩ = wsigs4 ⟨l, hl5⟩)
    (hau_agree : ∀ (l : Nat), l < 4 → ∀ (hl5 : l < HT_LAYERS), sig.htAuth ⟨l, hl5⟩ = auths4 ⟨l, hl5⟩)
    (hwc_agree : ∀ (l : Nat), l < 4 → ∀ (hl5 : l < HT_LAYERS), sig.wctr ⟨l, hl5⟩ = wctrs4 ⟨l, hl5⟩) :
    ∀ (rem l : Nat) (cur : Node)
      (ws : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (au : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wc : Fin HT_LAYERS → BitVec 16),
      l + rem = 4 →
      evalWithAnswerFn hash (signLayersLoop sk pos rem l cur ws au wc) =
        some (root4, wsigs4, auths4, wctrs4) →
      evalWithAnswerFn hash (verifyHtLoop pos sig (rem + 1) l cur) =
        evalWithAnswerFn hash (verifyHtLoop pos sig 1 4 root4) := by
  intro rem
  induction rem with
  | zero =>
    intro l cur ws au wc hsum hgl'
    have hl4 : l = 4 := by omega
    subst hl4
    simp only [signLayersLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hgl'
    rcases hgl' with ⟨rfl, _, _, _⟩
    rfl
  | succ rem ih =>
    intro l cur ws au wc hsum hgl'
    have hl4 : l < 4 := by omega
    have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
    simp only [signLayersLoop, hl4, ↓reduceDIte, evalWithAnswerFn_bind] at hgl'
    generalize hgw : evalWithAnswerFn hash (grindWots l (layerTree pos l) (layerLeaf pos l) cur) = gwOpt at hgl'
    rcases gwOpt with _ | ⟨wctr_l, d_l⟩
    · simp only [evalWithAnswerFn_pure] at hgl'; cases hgl'
    rw [evalWithAnswerFn_bind] at hgl'
    obtain ⟨hdl_eq, hdl_sum⟩ := eval_grindWots_some hash l (layerTree pos l) (layerLeaf pos l) cur wctr_l d_l hgw
    have hxs := eval_xmssTreeSign hash l (layerTree pos l) (layerLeaf pos l) (layerLeaf_lt pos l) d_l sk
    obtain ⟨hws_eq, hau_eq, hwc_eq⟩ :=
      eval_signLayers_pres hash sk pos l hl5 root4 wsigs4 auths4 wctrs4 rem (l + 1) _ _ _ _ (by omega) (by omega) hgl'
    simp only [Function.update_self, ↓reduceDIte] at hws_eq hau_eq hwc_eq
    have hwc_fin : ∀ h, sig.wctr ⟨l, h⟩ = wctr_l := fun h => (hwc_agree l hl4 h).trans hwc_eq
    have hws_fin : ∀ h, sig.wotsSig ⟨l, h⟩ =
        (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d_l sk)).2.2 :=
      fun h => (hws_agree l hl4 h).trans hws_eq
    have hau_fin : ∀ h, sig.htAuth ⟨l, h⟩ =
        (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d_l sk)).2.1 :=
      fun h => (hau_agree l hl4 h).trans hau_eq
    have hdl_eval : ∀ h,
        hashLoNode (hash (qWotsDigest l (layerTree pos l) (layerLeaf pos l) (sig.wctr ⟨l, h⟩).toNat cur)) = d_l := by
      intro h; rw [hdl_eq]
      exact congrArg (fun q => hashLoNode (hash q)) (by rw [hwc_fin h])
    simp only [verifyHtLoop, hl5, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, hdl_eval]
    have hne_sum : (wotsDigitSum d_l != WOTS_TARGET) = false := by simp [hdl_sum]
    simp only [hne_sum, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
    have hwl := eval_verifyWotsLoop hash sk sig l hl5 (layerTree pos l) (layerLeaf pos l) d_l
      (by rw [hws_fin hl5]; exact hxs.2.2)
    rw [hwl]
    have hclimb := eval_merkleClimb_merkleReduce hash (qXmssNode l (layerTree pos l))
      (layerHp l) 0 (fun i : Fin (2 ^ layerHp l) => xmssLeafVal hash l (layerTree pos l) i.val sk)
      (layerLeaf pos l) (layerLeaf_lt pos l)
    dsimp only at hclimb
    have hnext :
        evalWithAnswerFn hash (merkleClimb (qXmssNode l (layerTree pos l)) (layerHp l) 0
          (hashLoNode (hash (qWotsCompress l (layerTree pos l) (layerLeaf pos l)
            fun j => wotsEndpoint hash l (layerTree pos l) (layerLeaf pos l) j.val sk)))
          (layerLeaf pos l) (sig.htAuth ⟨l, hl5⟩)) =
        (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d_l sk)).1 := by
      rw [hau_fin hl5, hxs.2.1, hxs.1]
      exact hclimb
    rw [hnext]
    exact ih (l + 1) _ _ _ _ (by omega) hgl'

/-- Deterministic extraction of intermediate values from `signSpec sk msg = some sig`. -/
private theorem eval_signSpec_some (hash : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hsign : evalWithAnswerFn hash (signSpec sk msg) = some sig) :
    ∃ (pk r : Node) (mHash : BitVec 256) (gCtr : BitVec 32) (dig : BitVec 256)
      (forsRes : Node × (Fin FORS_TREES → Node) × (Fin FORS_TREES → Fin FORS_HEIGHT → Node))
      (root4 : Node) (wsigs4 : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (auths4 : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wctrs4 : Fin HT_LAYERS → BitVec 16)
      (wctr4 : BitVec 16) (d4 : Node)
      (w4res : Node × (Fin WOTS_LEN → Node))
      (m4res : Node × (Fin 7 → Node)),
      pk = evalWithAnswerFn hash (keygenSpec sk) ∧
      (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) 0)).1 = pk ∧
      mHash = hash (qPrehash pk msg) ∧
      dig = hash (qMsgDigest gCtr.toNat r mHash) ∧
      powOk dig = true ∧
      evalWithAnswerFn hash (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
        (fun t => digestForsIdx dig t.val) sk) = forsRes ∧
      evalWithAnswerFn hash (signLayersLoop sk (digestPos dig) 4 0 forsRes.1
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)) = some (root4, wsigs4, auths4, wctrs4) ∧
      d4 = hashLoNode (hash (qWotsDigest 4 0 (layerLeaf (digestPos dig) 4) wctr4.toNat root4)) ∧
      wotsDigitSum d4 = WOTS_TARGET ∧
      evalWithAnswerFn hash (wotsLeafGen 4 0 (layerLeaf (digestPos dig) 4) sk
        (fun j => wotsDigit d4 j.val)) = w4res ∧
      evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) (layerLeaf (digestPos dig) 4)) = m4res ∧
      sig.r = r ∧
      sig.gCtr = gCtr ∧
      sig.forsSk = forsRes.2.1 ∧
      sig.forsAuth = forsRes.2.2 ∧
      (∀ (l : Nat) (_ : l < 4) (hl5 : l < HT_LAYERS), sig.wotsSig ⟨l, hl5⟩ = wsigs4 ⟨l, hl5⟩) ∧
      (∀ (l : Nat) (_ : l < 4) (hl5 : l < HT_LAYERS), sig.htAuth ⟨l, hl5⟩ = auths4 ⟨l, hl5⟩) ∧
      (∀ (l : Nat) (_ : l < 4) (hl5 : l < HT_LAYERS), sig.wctr ⟨l, hl5⟩ = wctrs4 ⟨l, hl5⟩) ∧
      (∀ h, sig.wctr ⟨4, h⟩ = wctr4) ∧
      (∀ h, sig.wotsSig ⟨4, h⟩ = w4res.2) ∧
      (∀ h, sig.htAuth ⟨4, h⟩ = m4res.2) := by
  have htop := eval_signTopLeaves hash sk
  have hpk_leaves :
      (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) 0)).1 =
      evalWithAnswerFn hash (keygenSpec sk) := by
    rw [keygenSpec, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      eval_xmssTreeSign_fst hash 4 0 0 (by decide) 0 sk]
    exact eval_merkleReduce_height_eq hash (qXmssNode 4 0) (show (7 : Nat) = layerHp 4 by decide) 0
      (fun i => xmssLeafVal hash 4 0 i sk) 0
  rw [signSpec] at hsign
  obtain ⟨topLeaves, htopLeaves, hsign1⟩ := eval_bind_elim hash _ _ _ hsign; clear hsign
  have htl_eq : topLeaves = fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk := by
    rw [← htopLeaves, htop]
  obtain ⟨topTree, htopTree, hsign2⟩ := eval_bind_elim hash _ _ _ hsign1; clear hsign1
  have hpk_eq : topTree.1 = evalWithAnswerFn hash (keygenSpec sk) := by
    rw [← htopTree, htl_eq, hpk_leaves]
  obtain ⟨r, hr, hsign3⟩ := eval_bind_elim hash _ _ _ hsign2; clear hsign2
  rw [evalWithAnswerFn_hashNode] at hr
  obtain ⟨mHash, hmHash, hsign4⟩ := eval_bind_elim hash _ _ _ hsign3; clear hsign3
  rw [evalWithAnswerFn_queryH] at hmHash
  obtain ⟨powOpt, hpow, hsign5⟩ := eval_bind_elim hash _ _ _ hsign4; clear hsign4
  rcases powOpt with _ | ⟨gCtr, dig⟩
  · rw [evalWithAnswerFn_pure] at hsign5; cases hsign5
  obtain ⟨hdig_eq, hpow_ok⟩ := eval_grindPow_some hash r mHash gCtr dig hpow
  obtain ⟨forsRes, hfors, hsign6⟩ := eval_bind_elim hash _ _ _ hsign5; clear hsign5
  obtain ⟨glOpt, hgl, hsign7⟩ := eval_bind_elim hash _ _ _ hsign6; clear hsign6
  rcases glOpt with _ | ⟨root4, wsigs4, auths4, wctrs4⟩
  · rw [evalWithAnswerFn_pure] at hsign7; cases hsign7
  obtain ⟨gw4Opt, hgw4, hsign8⟩ := eval_bind_elim hash _ _ _ hsign7; clear hsign7
  rcases gw4Opt with _ | ⟨wctr4, d4⟩
  · rw [evalWithAnswerFn_pure] at hsign8; cases hsign8
  obtain ⟨w4res, hw4var, hsign9⟩ := eval_bind_elim hash _ _ _ hsign8; clear hsign8
  obtain ⟨m4res, hm4var, hsign⟩ := eval_bind_elim hash _ _ _ hsign9; clear hsign9
  rw [evalWithAnswerFn_pure, Option.some.injEq] at hsign
  obtain ⟨hd4_eq, hd4_sum⟩ := eval_grindWots_some hash 4 0 (layerLeaf (digestPos dig) 4) root4 wctr4 d4 hgw4
  have hm4var' : evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) (layerLeaf (digestPos dig) 4)) = m4res := by
    rw [← htl_eq]; exact hm4var
  refine ⟨topTree.1, r, mHash, gCtr, dig, forsRes, root4, wsigs4, auths4, wctrs4, wctr4, d4, w4res, m4res,
    hpk_eq, ?_, hmHash.symm, hdig_eq, hpow_ok, hfors, hgl, hd4_eq, hd4_sum, hw4var, hm4var',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpk_eq]; exact hpk_leaves
  · rw [← hsign]
  · rw [← hsign]
  · rw [← hsign]
  · rw [← hsign]
  · intro l hl4 hl5; rw [← hsign]
    have hne : (⟨l, hl5⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    exact Function.update_of_ne hne w4res.2 wsigs4
  · intro l hl4 hl5; rw [← hsign]
    have hne : (⟨l, hl5⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    exact dif_neg hne
  · intro l hl4 hl5; rw [← hsign]
    have hne : (⟨l, hl5⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    exact Function.update_of_ne hne wctr4 wctrs4
  · intro h; rw [← hsign]; exact Function.update_self (⟨4, by decide⟩ : Fin HT_LAYERS) wctr4 wctrs4
  · intro h; rw [← hsign]; exact Function.update_self (⟨4, by decide⟩ : Fin HT_LAYERS) w4res.2 wsigs4
  · intro h; rw [← hsign]
    change (if heq : (⟨4, h⟩ : Fin HT_LAYERS) = ⟨4, by decide⟩ then heq ▸ m4res.2 else auths4 ⟨4, h⟩) = m4res.2
    rw [dif_pos rfl]

/-- End-to-end deterministic functional correctness: whenever `signSpec sk msg` returns `some sig`,
`verifySpec msg (keygenSpec sk) sig` returns `true` for the exact same oracle `hash`. -/
theorem verifySpec_signSpec (hash : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hsign : evalWithAnswerFn hash (signSpec sk msg) = some sig) :
    evalWithAnswerFn hash (verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) sig) = true := by
  obtain ⟨pk, r, mHash, gCtr, dig, forsRes, root4, wsigs4, auths4, wctrs4, wctr4, d4, w4res, m4res,
    hpk_eq, hpk_leaves, hmHash, hdig_eq, hpow_ok, hfors, hgl, hd4_eq, hd4_sum, hw4var, hm4var',
    hr_sig, hgCtr_sig, hforsSk_sig, hforsAuth_sig, hws_agree, hau_agree, hwc_agree,
    hwc4, hws4, hau4⟩ := eval_signSpec_some hash sk msg sig hsign
  rw [← hpk_eq]
  set pos := digestPos dig
  set tree0 := layerTree pos 0
  set leaf0 := layerLeaf pos 0
  set leaf4 := layerLeaf pos 4
  rw [verifySpec]
  rw [eval_bind_eq hash _ _ (hash (qPrehash pk msg)) (evalWithAnswerFn_queryH hash _)]
  have hdig_eval : evalWithAnswerFn hash (queryH (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash pk msg)))) = dig := by
    rw [evalWithAnswerFn_queryH, hdig_eq]
    exact congrArg hash (by rw [hgCtr_sig, hr_sig, ← hmHash])
  rw [eval_bind_eq hash _ _ dig hdig_eval]
  rw [hpow_ok, Bool.not_true, if_neg Bool.false_ne_true]
  rw [eval_bind_eq hash _ _ _ (eval_verifyForsLoop hash dig tree0 leaf0 sig)]
  have hfors_eq : evalWithAnswerFn hash (hashNode (qForsCompress tree0 leaf0 fun i =>
      evalWithAnswerFn hash (merkleClimb (qForsNode tree0 leaf0 i.val) FORS_HEIGHT 0
        (hashLoNode (hash (qForsLeaf tree0 leaf0 i.val (digestForsIdx dig i.val) (sig.forsSk i))))
        (digestForsIdx dig i.val) (sig.forsAuth i)))) = forsRes.1 := by
    rw [evalWithAnswerFn_hashNode]
    have hv := eval_forsSign_verify hash tree0 leaf0 (fun t => digestForsIdx dig t.val)
      (fun t => digestForsIdx_lt dig t.val) sk forsRes hfors
    rw [hforsSk_sig, hforsAuth_sig]
    exact hv
  rw [eval_bind_eq hash _ _ forsRes.1 hfors_eq]
  have htop_res : evalWithAnswerFn hash (verifyHtLoop pos sig HT_LAYERS 0 forsRes.1) = some pk := by
    rw [show HT_LAYERS = 4 + 1 from rfl]
    rw [eval_signLayers_verify hash sk pos sig root4 wsigs4 auths4 wctrs4
        hws_agree hau_agree hwc_agree 4 0 forsRes.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
        (Nat.zero_add 4) hgl]
    have hl45 : 4 < HT_LAYERS := by decide
    have ht4 : layerTree pos 4 = 0 := layerTree_zero_top pos
    have hd4_eval : ∀ h,
        evalWithAnswerFn hash (hashNode (qWotsDigest 4 0 (layerLeaf pos 4) (sig.wctr ⟨4, h⟩).toNat root4)) = d4 := by
      intro h
      rw [evalWithAnswerFn_hashNode, hd4_eq]
      exact congrArg (fun q => hashLoNode (hash q)) (by rw [hwc4 h])
    rw [verifyHtLoop, dif_pos hl45, ht4]
    rw [eval_bind_eq hash _ _ d4 (hd4_eval hl45)]
    have hne_sum4 : (wotsDigitSum d4 != WOTS_TARGET) = false := by simp [hd4_sum]
    rw [hne_sum4, if_neg Bool.false_ne_true]
    have hwg4 := eval_wotsLeafGen hash 4 0 leaf4 sk (fun j => wotsDigit d4 j.val)
      (fun j => wotsDigit_le d4 j.val)
    have hwg4_2 : ∀ j : Fin WOTS_LEN, w4res.2 j =
        evalChain hash 4 0 leaf4 j.val 0 (wotsDigit d4 j.val) (wotsSkNode hash 4 0 leaf4 j.val sk) := by
      rw [← hw4var]; exact hwg4.2
    have hwl4 := eval_verifyWotsLoop hash sk sig 4 hl45 0 leaf4 d4 (by rw [hws4 hl45]; exact hwg4_2)
    rw [eval_bind_eq hash _ _ _ hwl4]
    rw [eval_bind_eq hash _ _ (xmssLeafVal hash 4 0 leaf4 sk) (evalWithAnswerFn_hashNode hash _)]
    have hclimb4 := eval_merkleClimb_merkleReduce_eq hash (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) leaf4 (layerLeaf_lt pos 4) m4res hm4var'
    have hstep4 :
        evalWithAnswerFn hash (merkleClimb (qXmssNode 4 0) (layerHp 4) 0
          (xmssLeafVal hash 4 0 leaf4 sk) leaf4 (sig.htAuth ⟨4, hl45⟩)) = pk := by
      rw [hau4 hl45]
      change evalWithAnswerFn hash (merkleClimb (qXmssNode 4 0) 7 0
        (xmssLeafVal hash 4 0 leaf4 sk) leaf4 m4res.2) = pk
      rw [hclimb4, ← hm4var', eval_merkleReduce_root_indep hash (qXmssNode 4 0) 7 0 _ leaf4 0, hpk_leaves]
    rw [eval_bind_eq hash _ _ pk hstep4, verifyHtLoop, evalWithAnswerFn_pure]
  rw [eval_bind_eq hash _ _ (some pk) htop_res, evalWithAnswerFn_pure]
  exact decide_eq_true rfl

end ShrincsGolfCandidate.SpecCorrectness
