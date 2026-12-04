import ShrincsGolfCandidate.SpecCorrectness

/-!
# Deterministic Compression Counts and Canonical Tree Roots

Proves exact deterministic block (64-byte compression) counts for every `Spec` component:
- `keygenSpec`: exactly `188,031` compressions (`≤ BUDGET_KEYGEN = 395,263`)
- `verifySpec`: at most `3,314` compressions on ALL inputs and ALL oracles
  (`5024 * 3314 = 16,649,536 ≤ 18,190,094 = 4121 * 4414`)
- `signSpec`: unconditionally bounded by `BASE_SIGN + grindPowSteps + ∑_{l < 5} grindWotsSteps_l`
  where `BASE_SIGN = 3,382,450`, `grindPowSteps` depends only on domain 4 (given `r, mHash`),
  and each `grindWotsSteps_l` depends only on domain 5 at layer `l` (given `pos` and
  `canonicalChildRoot` which never queries domains 4 or 5).
-/

namespace ShrincsGolfCandidate.SpecCounts

open ShrincsGolf OracleComp ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries
  ShrincsGolfCandidate.Spec ShrincsGolfCandidate.SpecCorrectness

/-- Exact 64-byte compression blocks charged during deterministic evaluation under `hash`. -/
def evalBlocks (hash : Hash) {α : Type} : OracleComp HashSpec α → Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ k => q.blocks + k (hash q))

@[simp] theorem evalBlocks_pure (hash : Hash) {α : Type} (a : α) :
    evalBlocks hash (pure a) = 0 := rfl

@[simp] theorem evalBlocks_query (hash : Hash) (q : Query) :
    evalBlocks hash (HashSpec.query q) = q.blocks := by
  change q.blocks + 0 = q.blocks
  exact Nat.add_zero _

@[simp] theorem evalBlocks_queryH (hash : Hash) (q : Query) :
    evalBlocks hash (queryH q) = q.blocks :=
  evalBlocks_query hash q

theorem evalBlocks_bind (hash : Hash) {α β : Type}
    (ma : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    evalBlocks hash (ma >>= f) = evalBlocks hash ma + evalBlocks hash (f (evalWithAnswerFn hash ma)) := by
  induction ma using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, evalBlocks_pure, evalWithAnswerFn_pure, Nat.zero_add]
  | query_bind q k ih =>
    rw [bind_assoc]
    have hq1 : evalBlocks hash ((liftM (HashSpec.query q) >>= k) >>= f) =
        q.blocks + evalBlocks hash (k (hash q) >>= f) := rfl
    have hq2 : evalBlocks hash (liftM (HashSpec.query q) >>= k) =
        q.blocks + evalBlocks hash (k (hash q)) := rfl
    have hq3 : evalWithAnswerFn hash (liftM (HashSpec.query q) >>= k) =
        evalWithAnswerFn hash (k (hash q)) := by
      rw [evalWithAnswerFn_bind]; rfl
    rw [← bind_assoc, hq1, hq2, hq3, ih (hash q), Nat.add_assoc]

theorem evalBlocks_bind_eq (hash : Hash) {α β : Type}
    (ma : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) (a : α)
    (ha : evalWithAnswerFn hash ma = a) :
    evalBlocks hash (ma >>= f) = evalBlocks hash ma + evalBlocks hash (f a) := by
  rw [evalBlocks_bind, ha]

@[simp] theorem evalBlocks_hashNode (hash : Hash) (q : Query) :
    evalBlocks hash (hashNode q) = q.blocks := by
  unfold hashNode
  change evalBlocks hash (queryH q >>= fun x => pure (hashLoNode x)) = q.blocks
  rw [evalBlocks_bind, evalBlocks_queryH, evalBlocks_pure, Nat.add_zero]

/-! ### Query block sizes -/

@[simp] theorem blocks_queryOfWords {k : Nat} (ws : Fin (8 * (k + 1)) → U64) :
    (queryOfWords k ws).blocks = k + 1 := rfl

@[simp] theorem blocks_query1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    (query1 w0 w1 w2 w3 w4 w5 w6 w7).blocks = 1 := rfl

@[simp] theorem blocks_qPrfMsg (sk : SecretKey) (msg : Message) :
    (qPrfMsg sk msg).blocks = 1 := rfl
@[simp] theorem blocks_qPrfFors (tree0 leaf0 t p : Nat) (sk : SecretKey) :
    (qPrfFors tree0 leaf0 t p sk).blocks = 1 := rfl
@[simp] theorem blocks_qPrfWots (layer tree leaf p : Nat) (sk : SecretKey) :
    (qPrfWots layer tree leaf p sk).blocks = 1 := rfl
@[simp] theorem blocks_qPrehash (pk : PublicKey) (msg : Message) :
    (qPrehash pk msg).blocks = 1 := rfl
@[simp] theorem blocks_qMsgDigest (gCtr : Nat) (r : Node) (mHash : BitVec 256) :
    (qMsgDigest gCtr r mHash).blocks = 1 := rfl
@[simp] theorem blocks_qWotsDigest (layer tree leaf wctr : Nat) (root : Node) :
    (qWotsDigest layer tree leaf wctr root).blocks = 1 := rfl
@[simp] theorem blocks_qForsLeaf (tree0 leaf0 t idx : Nat) (skLeaf : Node) :
    (qForsLeaf tree0 leaf0 t idx skLeaf).blocks = 1 := rfl
@[simp] theorem blocks_qForsNode (tree0 leaf0 t h idx : Nat) (left right : Node) :
    (qForsNode tree0 leaf0 t h idx left right).blocks = 1 := rfl
@[simp] theorem blocks_qForsCompress (tree0 leaf0 : Nat) (roots : Fin FORS_TREES → Node) :
    (qForsCompress tree0 leaf0 roots).blocks = 3 := rfl
@[simp] theorem blocks_qWotsChain (layer tree leaf chain step : Nat) (node : Node) :
    (qWotsChain layer tree leaf chain step node).blocks = 1 := rfl
@[simp] theorem blocks_qWotsCompress (layer tree leaf : Nat) (endpoints : Fin WOTS_LEN → Node) :
    (qWotsCompress layer tree leaf endpoints).blocks = 6 := rfl
@[simp] theorem blocks_qXmssNode (layer tree h idx : Nat) (left right : Node) :
    (qXmssNode layer tree h idx left right).blocks = 1 := rfl

/-! ### Component compression counts -/

theorem evalBlocks_wotsChain (hash : Hash) (layer tree leaf chain start steps : Nat) (x : Node) :
    evalBlocks hash (wotsChain layer tree leaf chain start steps x) = steps := by
  induction steps generalizing start x with
  | zero => rfl
  | succ s ih =>
    rw [wotsChain, evalBlocks_bind, evalBlocks_hashNode, blocks_qWotsChain, ih]
    omega

/-- Exact block count of `wotsLeafGen` when `capture j ≤ wotsMaxDigit j`: always `1468`. -/
def WOTS_LEAF_BLOCKS : Nat := 1468

theorem evalBlocks_wotsLeafGen (hash : Hash) (layer tree leaf : Nat) (sk : SecretKey)
    (capture : Fin WOTS_LEN → Nat) (hcap : ∀ j, capture j ≤ wotsMaxDigit j.val) :
    evalBlocks hash (wotsLeafGen layer tree leaf sk capture) = WOTS_LEAF_BLOCKS := by
  have hgo : ∀ (rem p : Nat) (ends caps : Fin WOTS_LEN → Node),
      p + rem = 11 →
      evalBlocks hash (wotsLeafPairs layer tree leaf sk capture rem p ends caps) =
        rem + ∑ j ∈ Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * p ≤ j.val), wotsMaxDigit j.val := by
    intro rem
    induction rem with
    | zero =>
      intro p ends caps hsum
      rw [wotsLeafPairs, evalBlocks_pure]
      have hemp : Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * p ≤ j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := j.isLt; dsimp [WOTS_LEN] at this; omega
      rw [hemp, Finset.sum_empty]; rfl
    | succ rem ih =>
      intro p ends caps hsum
      have hp : p < 11 := by omega
      have hj0 : 2 * p < WOTS_LEN := by dsimp [WOTS_LEN]; omega
      rw [wotsLeafPairs, dif_pos hp, evalBlocks_bind, evalBlocks_queryH, blocks_qPrfWots,
        evalBlocks_bind, evalBlocks_wotsChain, evalBlocks_bind, evalBlocks_wotsChain]
      have h0 : capture ⟨2 * p, hj0⟩ + (wotsMaxDigit (2 * p) - capture ⟨2 * p, hj0⟩) = wotsMaxDigit (2 * p) :=
        Nat.add_sub_of_le (hcap ⟨2 * p, hj0⟩)
      by_cases h1 : 2 * p + 1 < WOTS_LEN
      · rw [dif_pos h1, evalBlocks_bind, evalBlocks_wotsChain, evalBlocks_bind, evalBlocks_wotsChain,
          ih (p + 1) _ _ (by omega)]
        have h1s : capture ⟨2 * p + 1, h1⟩ + (wotsMaxDigit (2 * p + 1) - capture ⟨2 * p + 1, h1⟩) =
            wotsMaxDigit (2 * p + 1) := Nat.add_sub_of_le (hcap ⟨2 * p + 1, h1⟩)
        have hsplit :
            Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * p ≤ j.val) =
              insert ⟨2 * p, hj0⟩ (insert ⟨2 * p + 1, h1⟩
                (Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * (p + 1) ≤ j.val))) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnm1 : (⟨2 * p + 1, h1⟩ : Fin WOTS_LEN) ∉
            Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * (p + 1) ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hnm0 : (⟨2 * p, hj0⟩ : Fin WOTS_LEN) ∉
            insert ⟨2 * p + 1, h1⟩ (Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * (p + 1) ≤ j.val)) := by
          simp only [Finset.mem_insert, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnm0, Finset.sum_insert hnm1]
        dsimp only
        omega
      · rw [dif_neg h1, ih (p + 1) _ _ (by omega)]
        have hsplit :
            Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * p ≤ j.val) =
              insert ⟨2 * p, hj0⟩ (Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * (p + 1) ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          have := j.isLt; dsimp [WOTS_LEN] at h1 this; omega
        have hnm0 : (⟨2 * p, hj0⟩ : Fin WOTS_LEN) ∉
            Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * (p + 1) ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnm0]
        dsimp only
        omega
  rw [wotsLeafGen, evalBlocks_bind, hgo 11 0 _ _ rfl, evalBlocks_bind, evalBlocks_hashNode,
    blocks_qWotsCompress, evalBlocks_pure]
  have hall : Finset.univ.filter (fun j : Fin WOTS_LEN => 2 * 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hall]
  have hsum : (∑ j : Fin WOTS_LEN, wotsMaxDigit j.val) = WOTS_MAX_SUM := by decide
  rw [hsum]; decide

theorem evalBlocks_merkleReduceRow (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query)
    (h1b : ∀ l i a b, (pairQuery l i a b).blocks = 1)
    (H level : Nat) (nodes : Fin (2 ^ (H + 1)) → Node) :
    ∀ (rem idx : Nat) (acc : Fin (2 ^ H) → Node),
      idx + rem = 2 ^ H →
      evalBlocks hash (merkleReduceRow pairQuery H level nodes rem idx acc) = rem := by
  intro rem
  induction rem with
  | zero => intro idx acc _; rw [merkleReduceRow, evalBlocks_pure]
  | succ rem ih =>
    intro idx acc hsum
    have hlt : idx < 2 ^ H := by omega
    rw [merkleReduceRow, dif_pos hlt, evalBlocks_bind, evalBlocks_hashNode, h1b, ih (idx + 1) _ (by omega)]
    omega

theorem evalBlocks_merkleReduce (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query)
    (h1b : ∀ l i a b, (pairQuery l i a b).blocks = 1) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node) (target : Nat),
      evalBlocks hash (merkleReduce pairQuery H level nodes target) = 2 ^ H - 1 := by
  intro H
  induction H with
  | zero => intro level nodes target; rw [merkleReduce, evalBlocks_pure]; rfl
  | succ H ih =>
    intro level nodes target
    rw [merkleReduce, evalBlocks_bind, evalBlocks_merkleReduceRow hash pairQuery h1b H level nodes (2 ^ H) 0 _ (Nat.zero_add _),
      evalBlocks_bind, ih (level + 1) _ _, evalBlocks_pure]
    have hpos : 1 ≤ 2 ^ H := Nat.one_le_pow H 2 (by decide)
    rw [Nat.pow_succ]; omega

theorem evalBlocks_merkleClimb (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query)
    (h1b : ∀ l i a b, (pairQuery l i a b).blocks = 1) :
    ∀ (H level : Nat) (node : Node) (idx : Nat) (auth : Fin H → Node),
      evalBlocks hash (merkleClimb pairQuery H level node idx auth) = H := by
  intro H
  induction H with
  | zero => intro level node idx auth; rw [merkleClimb, evalBlocks_pure]
  | succ H ih =>
    intro level node idx auth
    rw [merkleClimb, evalBlocks_bind, evalBlocks_hashNode, h1b, ih]
    omega

theorem evalBlocks_xmssTreeSign (hash : Hash) (layer tree targetLeaf : Nat) (d : Node) (sk : SecretKey) :
    evalBlocks hash (xmssTreeSign layer tree targetLeaf d sk) =
      2 ^ layerHp layer * WOTS_LEAF_BLOCKS + (2 ^ layerHp layer - 1) := by
  have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ layerHp layer) → Node) (wsig : Fin WOTS_LEN → Node),
      idx + rem = 2 ^ layerHp layer →
      evalBlocks hash (xmssLeavesLoop layer tree targetLeaf d sk rem idx leaves wsig) =
        rem * WOTS_LEAF_BLOCKS := by
    intro rem
    induction rem with
    | zero => intro idx leaves wsig _; rw [xmssLeavesLoop, evalBlocks_pure]; rfl
    | succ rem ih =>
      intro idx leaves wsig hsum
      have hlt : idx < 2 ^ layerHp layer := by omega
      rw [xmssLeavesLoop, dif_pos hlt, evalBlocks_bind]
      have hcap : ∀ j : Fin WOTS_LEN,
          (if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0) j ≤ wotsMaxDigit j.val := by
        intro j; split_ifs
        · exact wotsDigit_le d j.val
        · exact Nat.zero_le _
      rw [evalBlocks_wotsLeafGen hash layer tree idx sk _ hcap, ih (idx + 1) _ _ (by omega)]
      ring
  rw [xmssTreeSign, evalBlocks_bind, hgo (2 ^ layerHp layer) 0 _ _ (Nat.zero_add _),
    evalBlocks_bind, evalBlocks_merkleReduce hash _ (fun _ _ _ _ => blocks_qXmssNode ..), evalBlocks_pure,
    Nat.add_zero]

/-- `keygenSpec` always uses identically `188,031` compressions (`≤ BUDGET_KEYGEN = 395,263`). -/
def KEYGEN_BLOCKS : Nat := 188031

theorem evalBlocks_keygenSpec (hash : Hash) (sk : SecretKey) :
    evalBlocks hash (keygenSpec sk) = KEYGEN_BLOCKS := by
  rw [keygenSpec, evalBlocks_bind, evalBlocks_xmssTreeSign, evalBlocks_pure]
  decide

theorem evalBlocks_signTopLeaves (hash : Hash) (sk : SecretKey) :
    evalBlocks hash (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)) = 2 ^ 7 * WOTS_LEAF_BLOCKS := by
  have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ 7) → Node),
      idx + rem = 2 ^ 7 →
      evalBlocks hash (signTopLeavesLoop sk rem idx leaves) = rem * WOTS_LEAF_BLOCKS := by
    intro rem
    induction rem with
    | zero => intro idx leaves _; rw [signTopLeavesLoop, evalBlocks_pure]; rfl
    | succ rem ih =>
      intro idx leaves hsum
      have hlt : idx < 2 ^ 7 := by omega
      rw [signTopLeavesLoop, dif_pos hlt, evalBlocks_bind,
        evalBlocks_wotsLeafGen hash 4 0 idx sk _ (fun _ => Nat.zero_le _), ih (idx + 1) _ (by omega)]
      ring
  exact hgo (2 ^ 7) 0 (fun _ => 0) (Nat.zero_add _)

/-- `forsSign` always uses identically `184,314` compressions. -/
def FORS_SIGN_BLOCKS : Nat := 184314

theorem evalBlocks_forsSign (hash : Hash) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (sk : SecretKey) :
    evalBlocks hash (forsSign tree0 leaf0 forsIdx sk) = FORS_SIGN_BLOCKS := by
  have hpairs : ∀ (t target rem p : Nat) (leaves : Fin (2 ^ FORS_HEIGHT) → Node) (ch : Node),
      p + rem = 2 ^ (FORS_HEIGHT - 1) →
      evalBlocks hash (forsPairsLoop tree0 leaf0 t target sk rem p leaves ch) = 3 * rem := by
    intro t target rem
    induction rem with
    | zero => intro p leaves ch _; rw [forsPairsLoop, evalBlocks_pure]
    | succ rem ih =>
      intro p leaves ch hsum
      have hp : p < 2 ^ (FORS_HEIGHT - 1) := by omega
      rw [forsPairsLoop, dif_pos hp, evalBlocks_bind, evalBlocks_queryH, blocks_qPrfFors,
        evalBlocks_bind, evalBlocks_hashNode, blocks_qForsLeaf,
        evalBlocks_bind, evalBlocks_hashNode, blocks_qForsLeaf, ih (p + 1) _ _ (by omega)]
      omega
  have htrees : ∀ (rem t : Nat) (roots sks : Fin FORS_TREES → Node)
      (auths : Fin FORS_TREES → Fin FORS_HEIGHT → Node),
      t + rem = FORS_TREES →
      evalBlocks hash (forsTreesLoop tree0 leaf0 forsIdx sk rem t roots sks auths) =
        rem * (3 * 2 ^ (FORS_HEIGHT - 1) + (2 ^ FORS_HEIGHT - 1)) := by
    intro rem
    induction rem with
    | zero => intro t roots sks auths _; rw [forsTreesLoop, evalBlocks_pure]; rfl
    | succ rem ih =>
      intro t roots sks auths hsum
      have ht : t < FORS_TREES := by omega
      rw [forsTreesLoop, dif_pos ht, evalBlocks_bind,
        hpairs t _ (2 ^ (FORS_HEIGHT - 1)) 0 _ _ (Nat.zero_add _),
        evalBlocks_bind, evalBlocks_merkleReduce hash _ (fun _ _ _ _ => blocks_qForsNode ..),
        ih (t + 1) _ _ _ (by omega)]
      ring
  rw [forsSign, evalBlocks_bind, htrees FORS_TREES 0 _ _ _ (Nat.zero_add _),
    evalBlocks_bind, evalBlocks_hashNode, blocks_qForsCompress, evalBlocks_pure]
  decide

/-! ### Universal `verifySpec` compression ceiling (`≤ 3,314`) -/

def VERIFY_MAX_BLOCKS : Nat := 3314

theorem evalBlocks_verifyForsLoop (hash : Hash) (dig : BitVec 256) (tree0 leaf0 : Nat) (sig : Sig) :
    evalBlocks hash (verifyForsLoop dig tree0 leaf0 sig FORS_TREES 0 (fun _ => 0)) =
      FORS_TREES * (1 + FORS_HEIGHT) := by
  have hgo : ∀ (rem t : Nat) (acc : Fin FORS_TREES → Node),
      t + rem = FORS_TREES →
      evalBlocks hash (verifyForsLoop dig tree0 leaf0 sig rem t acc) = rem * (1 + FORS_HEIGHT) := by
    intro rem
    induction rem with
    | zero => intro t acc _; rw [verifyForsLoop, evalBlocks_pure]; rfl
    | succ rem ih =>
      intro t acc hsum
      have ht : t < FORS_TREES := by omega
      rw [verifyForsLoop, dif_pos ht, evalBlocks_bind, evalBlocks_hashNode, blocks_qForsLeaf,
        evalBlocks_bind, evalBlocks_merkleClimb hash _ (fun _ _ _ _ => blocks_qForsNode ..),
        ih (t + 1) _ (by omega)]
      ring
  exact hgo FORS_TREES 0 _ (Nat.zero_add _)

theorem evalBlocks_verifyWotsLoop (hash : Hash) (sig : Sig)
    (l : Nat) (hl : l < HT_LAYERS) (tree leaf : Nat) (d : Node)
    (hsum : wotsDigitSum d = WOTS_TARGET) :
    evalBlocks hash (verifyWotsLoop sig l hl tree leaf d WOTS_LEN 0 (fun _ => 0)) =
      WOTS_VERIFY_STEPS := by
  have hgo : ∀ (rem j : Nat) (ends : Fin WOTS_LEN → Node),
      j + rem = WOTS_LEN →
      evalBlocks hash (verifyWotsLoop sig l hl tree leaf d rem j ends) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin WOTS_LEN => j ≤ k.val), (wotsMaxDigit k.val - wotsDigit d k.val) := by
    intro rem
    induction rem with
    | zero =>
      intro j ends hs
      rw [verifyWotsLoop, evalBlocks_pure]
      have hemp : Finset.univ.filter (fun k : Fin WOTS_LEN => j ≤ k.val) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := k.isLt; omega
      rw [hemp, Finset.sum_empty]
    | succ rem ih =>
      intro j ends hs
      have hj : j < WOTS_LEN := by omega
      rw [verifyWotsLoop, dif_pos hj, evalBlocks_bind, evalBlocks_wotsChain, ih (j + 1) _ (by omega)]
      have hsplit : Finset.univ.filter (fun k : Fin WOTS_LEN => j ≤ k.val) =
          insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin WOTS_LEN => j + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨j, hj⟩ : Fin WOTS_LEN) ∉ Finset.univ.filter (fun k : Fin WOTS_LEN => j + 1 ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsplit, Finset.sum_insert hnm]
  rw [hgo WOTS_LEN 0 _ (Nat.zero_add _)]
  have hall : Finset.univ.filter (fun k : Fin WOTS_LEN => 0 ≤ k.val) = Finset.univ := by ext k; simp
  rw [hall, Fin.sum_univ_eq_sum_range (fun k => wotsMaxDigit k - wotsDigit d k)]
  exact wotsVerifySteps_sum hsum

/-- Universal verification compression bound: `evalBlocks hash (verifySpec msg pk sig) ≤ 3314`
for EVERY oracle `hash` and EVERY `(msg, pk, sig)` (accepted or rejected). -/
theorem evalBlocks_verifySpec_le (hash : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    evalBlocks hash (verifySpec msg pk sig) ≤ VERIFY_MAX_BLOCKS := by
  have hht : ∀ (pos : Nat) (rem l : Nat) (cur : Node),
      l + rem = HT_LAYERS →
      evalBlocks hash (verifyHtLoop pos sig rem l cur) ≤
        rem * (1 + WOTS_VERIFY_STEPS + 6) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin HT_LAYERS => l ≤ k.val), layerHp k.val := by
    intro pos rem
    induction rem with
    | zero =>
      intro l cur _
      rw [verifyHtLoop, evalBlocks_pure]
      exact Nat.zero_le _
    | succ rem ih =>
      intro l cur hsum
      have hl : l < HT_LAYERS := by omega
      rw [verifyHtLoop, dif_pos hl, evalBlocks_bind, evalBlocks_hashNode, blocks_qWotsDigest]
      set d := evalWithAnswerFn hash (hashNode (qWotsDigest l (layerTree pos l) (layerLeaf pos l) (sig.wctr ⟨l, hl⟩).toNat cur))
      have hsplit : Finset.univ.filter (fun k : Fin HT_LAYERS => l ≤ k.val) =
          insert ⟨l, hl⟩ (Finset.univ.filter (fun k : Fin HT_LAYERS => l + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨l, hl⟩ : Fin HT_LAYERS) ∉ Finset.univ.filter (fun k : Fin HT_LAYERS => l + 1 ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsplit, Finset.sum_insert hnm]
      by_cases hbad : (wotsDigitSum d != WOTS_TARGET) = true
      · rw [if_pos hbad, evalBlocks_pure]; dsimp [WOTS_VERIFY_STEPS]; omega
      · rw [if_neg hbad]
        have hok : wotsDigitSum d = WOTS_TARGET := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hbad; exact hbad
        rw [evalBlocks_bind, evalBlocks_verifyWotsLoop hash sig l hl _ _ d hok,
          evalBlocks_bind, evalBlocks_hashNode, blocks_qWotsCompress,
          evalBlocks_bind, evalBlocks_merkleClimb hash _ (fun _ _ _ _ => blocks_qXmssNode ..)]
        have hrec := ih (l + 1) (evalWithAnswerFn hash (merkleClimb (qXmssNode l (layerTree pos l)) (layerHp l) 0
          (evalWithAnswerFn hash (hashNode (qWotsCompress l (layerTree pos l) (layerLeaf pos l)
            (evalWithAnswerFn hash (verifyWotsLoop sig l hl (layerTree pos l) (layerLeaf pos l) d WOTS_LEN 0 fun _ => 0)))))
          (layerLeaf pos l) (sig.htAuth ⟨l, hl⟩))) (by omega)
        dsimp [WOTS_VERIFY_STEPS] at *
        omega
  rw [verifySpec, evalBlocks_bind, evalBlocks_queryH, blocks_qPrehash,
    evalBlocks_bind, evalBlocks_queryH, blocks_qMsgDigest]
  set dig := evalWithAnswerFn hash (queryH (qMsgDigest sig.gCtr.toNat sig.r (evalWithAnswerFn hash (queryH (qPrehash pk msg)))))
  by_cases hbad : (!powOk dig) = true
  · rw [if_pos hbad, evalBlocks_pure]; decide
  · rw [if_neg hbad, evalBlocks_bind, evalBlocks_verifyForsLoop,
      evalBlocks_bind, evalBlocks_hashNode, blocks_qForsCompress,
      evalBlocks_bind]
    set forsRoot := evalWithAnswerFn hash (hashNode (qForsCompress (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
      (evalWithAnswerFn hash (verifyForsLoop dig (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0) sig FORS_TREES 0 fun _ => 0))))
    have hht5 := hht (digestPos dig) HT_LAYERS 0 forsRoot (Nat.zero_add _)
    have hall : Finset.univ.filter (fun k : Fin HT_LAYERS => 0 ≤ k.val) = Finset.univ := by ext k; simp
    rw [hall] at hht5
    have hsum_hp : (∑ k : Fin HT_LAYERS, layerHp k.val) = 43 := by decide
    rw [hsum_hp] at hht5
    generalize hopt : evalWithAnswerFn hash (verifyHtLoop (digestPos dig) sig HT_LAYERS 0 forsRoot) = opt
    have htail : evalBlocks hash (match opt with | some topRoot => pure (decide (topRoot = pk)) | none => pure false) = 0 := by
      cases opt <;> rfl
    cases opt <;> rw [evalBlocks_pure]
    all_goals
      dsimp [FORS_TREES, FORS_HEIGHT, HT_LAYERS, WOTS_VERIFY_STEPS, VERIFY_MAX_BLOCKS] at hht5 ⊢
      omega

theorem verifyMaxBlocks_satisfies_limit :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

/-! ### Generic grind step counter and deterministic `signSpec` bounds -/

/-- Number of trials made by a bounded counter search `ctr, ctr+1, ..., ctr+rem-1` stopping at the
first `i` with `pred i = true`. Returns `rem` if none succeeds. -/
def grindStepsGo (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, ctr =>
      if pred ctr then 1 else 1 + grindStepsGo pred rem (ctr + 1)

def grindSteps (M : Nat) (pred : Nat → Bool) : Nat :=
  grindStepsGo pred M 0

theorem evalBlocks_grindPow (hash : Hash) (r : Node) (mHash : BitVec 256) :
    evalBlocks hash (grindPow r mHash) =
      grindSteps POW_MAX_CTR (fun ctr => powOk (hash (qMsgDigest ctr r mHash))) := by
  have hgo : ∀ (rem ctr : Nat),
      evalBlocks hash (grindPowLoop r mHash rem ctr) =
        grindStepsGo (fun c => powOk (hash (qMsgDigest c r mHash))) rem ctr := by
    intro rem
    induction rem with
    | zero => intro ctr; rfl
    | succ rem ih =>
      intro ctr
      rw [grindPowLoop, grindStepsGo, evalBlocks_bind, evalBlocks_queryH, blocks_qMsgDigest,
        evalWithAnswerFn_queryH]
      by_cases hok : powOk (hash (qMsgDigest ctr r mHash)) = true
      · rw [if_pos hok, if_pos hok, evalBlocks_pure, Nat.add_zero]
      · rw [if_neg hok, if_neg hok, ih (ctr + 1)]
  exact hgo POW_MAX_CTR 0

theorem evalBlocks_grindWots (hash : Hash) (layer tree leaf : Nat) (root : Node) :
    evalBlocks hash (grindWots layer tree leaf root) =
      grindSteps WOTS_MAX_CTR (fun ctr => decide (wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf ctr root))) = WOTS_TARGET)) := by
  have hgo : ∀ (rem ctr : Nat),
      evalBlocks hash (grindWotsLoop layer tree leaf root rem ctr) =
        grindStepsGo (fun c => decide (wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf c root))) = WOTS_TARGET)) rem ctr := by
    intro rem
    induction rem with
    | zero => intro ctr; rfl
    | succ rem ih =>
      intro ctr
      rw [grindWotsLoop, grindStepsGo, evalBlocks_bind, evalBlocks_hashNode, blocks_qWotsDigest,
        evalWithAnswerFn_hashNode]
      by_cases hok : wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf ctr root))) = WOTS_TARGET
      · rw [if_pos hok, if_pos (decide_eq_true hok), evalBlocks_pure, Nat.add_zero]
      · rw [if_neg hok, if_neg (by simp [hok]), ih (ctr + 1)]
  exact hgo WOTS_MAX_CTR 0

theorem grindPow_isSome_of_exists (hash : Hash) (r : Node) (mHash : BitVec 256)
    (h : ∃ ctr < POW_MAX_CTR, powOk (hash (qMsgDigest ctr r mHash)) = true) :
    (evalWithAnswerFn hash (grindPow r mHash)).isSome = true := by
  have hgo : ∀ (rem ctr : Nat),
      (∃ c, ctr ≤ c ∧ c < ctr + rem ∧ powOk (hash (qMsgDigest c r mHash)) = true) →
      (evalWithAnswerFn hash (grindPowLoop r mHash rem ctr)).isSome = true := by
    intro rem
    induction rem with
    | zero => intro ctr ⟨c, h1, h2, _⟩; omega
    | succ rem ih =>
      intro ctr ⟨c, h1, h2, hok⟩
      rw [grindPowLoop, evalWithAnswerFn_bind, evalWithAnswerFn_queryH]
      by_cases h0 : powOk (hash (qMsgDigest ctr r mHash)) = true
      · rw [if_pos h0, evalWithAnswerFn_pure]; rfl
      · rw [if_neg h0]
        have hne : c ≠ ctr := fun he => h0 (he ▸ hok)
        exact ih (ctr + 1) ⟨c, by omega, by omega, hok⟩
  obtain ⟨c, hlt, hok⟩ := h
  exact hgo POW_MAX_CTR 0 ⟨c, Nat.zero_le _, by omega, hok⟩

theorem grindWots_isSome_of_exists (hash : Hash) (layer tree leaf : Nat) (root : Node)
    (h : ∃ ctr < WOTS_MAX_CTR, wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf ctr root))) = WOTS_TARGET) :
    (evalWithAnswerFn hash (grindWots layer tree leaf root)).isSome = true := by
  have hgo : ∀ (rem ctr : Nat),
      (∃ c, ctr ≤ c ∧ c < ctr + rem ∧ wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf c root))) = WOTS_TARGET) →
      (evalWithAnswerFn hash (grindWotsLoop layer tree leaf root rem ctr)).isSome = true := by
    intro rem
    induction rem with
    | zero => intro ctr ⟨c, h1, h2, _⟩; omega
    | succ rem ih =>
      intro ctr ⟨c, h1, h2, hok⟩
      rw [grindWotsLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
      by_cases h0 : wotsDigitSum (hashLoNode (hash (qWotsDigest layer tree leaf ctr root))) = WOTS_TARGET
      · rw [if_pos h0, evalWithAnswerFn_pure]; rfl
      · rw [if_neg h0]
        have hne : c ≠ ctr := fun he => h0 (he ▸ hok)
        exact ih (ctr + 1) ⟨c, by omega, by omega, hok⟩
  obtain ⟨c, hlt, hok⟩ := h
  exact hgo WOTS_MAX_CTR 0 ⟨c, Nat.zero_le _, by omega, hok⟩

/-! ### Canonical tree roots (independent of FORS leaf indices, WOTS digits, and domains 4 & 5) -/

/-- Canonical Merkle root of a `2^H`-leaf array (independent of `target`). -/
def merkleRoot (hash : Hash) (pairQuery : Nat → Nat → Node → Node → Query) :
    (H : Nat) → (level : Nat) → (Fin (2 ^ H) → Node) → Node
  | 0, _, nodes => nodes ⟨0, by decide⟩
  | H + 1, level, nodes =>
      merkleRoot hash pairQuery H (level + 1) fun i =>
        hashLoNode (hash (pairQuery (level + 1) i.val
          (nodes ⟨2 * i.val, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)
          (nodes ⟨2 * i.val + 1, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)))

theorem eval_merkleReduce_fst_eq_merkleRoot (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node) (target : Nat),
      (evalWithAnswerFn hash (merkleReduce pairQuery H level nodes target)).1 =
        merkleRoot hash pairQuery H level nodes := by
  intro H
  induction H with
  | zero => intro level nodes target; rfl
  | succ H ih =>
    intro level nodes target
    have hrow : ∀ (rem idx : Nat) (acc : Fin (2 ^ H) → Node),
        idx + rem = 2 ^ H →
        (∀ k : Fin (2 ^ H), k.val < idx →
          acc k = hashLoNode (hash (pairQuery (level + 1) k.val
            (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
            (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)))) →
        evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes rem idx acc) =
          fun k : Fin (2 ^ H) => hashLoNode (hash (pairQuery (level + 1) k.val
            (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
            (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩))) := by
      intro rem
      induction rem with
      | zero =>
        intro idx acc hsum hinv
        rw [merkleReduceRow, evalWithAnswerFn_pure]
        funext k; exact hinv k (by have := k.isLt; omega)
      | succ rem ihr =>
        intro idx acc hsum hinv
        have hlt : idx < 2 ^ H := by omega
        rw [merkleReduceRow, dif_pos hlt, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        apply ihr (idx + 1) _ (by omega)
        intro k hklt
        by_cases heq : k = ⟨idx, hlt⟩
        · subst heq; exact Function.update_self _ _ _
        · rw [Function.update_of_ne heq]
          exact hinv k (by have : k.val ≠ idx := fun h => heq (Fin.ext h); omega)
    rw [merkleReduce, evalWithAnswerFn_bind, hrow (2 ^ H) 0 _ (Nat.zero_add _) (fun _ h => by omega),
      evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact ih (level + 1) _ (target >>> 1)

/-- Canonical FORS root for `(tree0, leaf0)` — depends ONLY on `(tree0, leaf0)` and domains 1, 6, 7, 8! -/
def canonicalForsRoot (hash : Hash) (sk : SecretKey) (tree0 leaf0 : Nat) : Node :=
  hashLoNode (hash (qForsCompress tree0 leaf0 fun t : Fin FORS_TREES =>
    merkleRoot hash (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
      (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal hash tree0 leaf0 t.val i.val sk)))

/-- Canonical XMSS root for `(layer, tree)` — depends ONLY on `(layer, tree)` and domains 2, 9, 10, 11! -/
def canonicalXmssRoot (hash : Hash) (sk : SecretKey) (layer tree : Nat) : Node :=
  merkleRoot hash (qXmssNode layer tree) (layerHp layer) 0
    (fun i : Fin (2 ^ layerHp layer) => xmssLeafVal hash layer tree i.val sk)

/-- Canonical child root signed by WOTS at layer `l` and global leaf index `idx = pos >>> layerShift l`:
- For `l = 0`: `canonicalForsRoot hash sk (idx / 512) (idx % 512)`
- For `l > 0`: `canonicalXmssRoot hash sk (l - 1) idx`. -/
def canonicalChildRoot (hash : Hash) (sk : SecretKey) (l idx : Nat) : Node :=
  match l with
  | 0 => canonicalForsRoot hash sk (idx / 2 ^ layerHp 0) (idx % 2 ^ layerHp 0)
  | l' + 1 => canonicalXmssRoot hash sk l' idx

/-- Bit-shift of global leaf index `pos >>> layerShift l` at layer `l`. -/
def layerShift (l : Nat) : Nat := 9 * l

def layerGlobalLeaf (pos l : Nat) : Nat := pos >>> layerShift l

theorem layerTree_eq_globalDiv (pos l : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (hl : l < HT_LAYERS) :
    layerTree pos l = layerGlobalLeaf pos l / 2 ^ layerHp l := by
  unfold layerTree layerGlobalLeaf layerShift layerHp
  by_cases h4 : l < 4
  · have hne4 : l ≠ 4 := by omega
    simp only [h4, hne4, ↓reduceIte]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 9 * (l + 1) = 9 * l + 9 by omega]
  · have hl4 : l = 4 := by dsimp [HT_LAYERS] at hl; omega
    subst hl4
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hlt : pos < 2 ^ (9 * 4 + 7) := by dsimp [HT_HEIGHT] at hpos; exact hpos
    exact (Nat.div_eq_of_lt hlt).symm

theorem layerLeaf_eq_globalMod (pos l : Nat) (hl : l < HT_LAYERS) :
    layerLeaf pos l = layerGlobalLeaf pos l % 2 ^ layerHp l := by
  unfold layerLeaf layerGlobalLeaf layerShift layerHp
  by_cases h4 : l < 4
  · have hne4 : l ≠ 4 := by omega
    simp only [h4, hne4, ↓reduceIte]
    rfl
  · have hl4 : l = 4 := by dsimp [HT_LAYERS] at hl; omega
    subst hl4; simp only [lt_self_iff_false, ↓reduceIte]; rfl

theorem layerTree_eq_succ_globalLeaf (pos l : Nat) (hl : l < 4) :
    layerTree pos l = layerGlobalLeaf pos (l + 1) := by
  unfold layerTree layerGlobalLeaf layerShift
  simp only [hl, ↓reduceIte]

theorem eval_keygenSpec_eq_canonical (hash : Hash) (sk : SecretKey) :
    evalWithAnswerFn hash (keygenSpec sk) = canonicalXmssRoot hash sk 4 0 := by
  rw [keygenSpec, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_xmssTreeSign_fst hash 4 0 0 (by decide) 0 sk,
    eval_merkleReduce_fst_eq_merkleRoot]
  rfl

theorem eval_forsSign_fst_eq_canonical (hash : Hash) (tree0 leaf0 : Nat)
    (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) (sk : SecretKey) :
    (evalWithAnswerFn hash (forsSign tree0 leaf0 forsIdx sk)).1 =
      canonicalForsRoot hash sk tree0 leaf0 := by
  rw [eval_forsSign_fst hash tree0 leaf0 forsIdx hidx sk]
  unfold canonicalForsRoot
  refine congrArg (fun q => hashLoNode (hash q)) (congrArg (qForsCompress tree0 leaf0) (funext fun t => ?_))
  exact eval_merkleReduce_fst_eq_merkleRoot hash (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0 _ (forsIdx t)

/-! ### Domain independence: canonical roots & keygen never read domains 4 or 5 -/

/-- Two oracles agree outside domains 4 and 5. -/
def AgreesOutside45 (h1 h2 : Hash) : Prop :=
  ∀ q : Query, queryDomain q ≠ 4 → queryDomain q ≠ 5 → h1 q = h2 q

theorem evalChain_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (layer tree leaf chain start steps : Nat) (x : Node) :
    evalChain h1 layer tree leaf chain start steps x =
    evalChain h2 layer tree leaf chain start steps x := by
  induction steps generalizing start x with
  | zero => rfl
  | succ s ih =>
    simp only [evalChain]
    rw [hag (qWotsChain layer tree leaf chain start x) (by simp) (by simp)]
    exact ih (start + 1) _

theorem xmssLeafVal_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (layer tree leaf : Nat) (sk : SecretKey) :
    xmssLeafVal h1 layer tree leaf sk = xmssLeafVal h2 layer tree leaf sk := by
  have hsk : ∀ j, wotsSkNode h1 layer tree leaf j sk = wotsSkNode h2 layer tree leaf j sk := fun j => by
    unfold wotsSkNode
    rw [hag (qPrfWots layer tree leaf (j / 2) sk) (by simp) (by simp)]
  have hend : ∀ j, wotsEndpoint h1 layer tree leaf j sk = wotsEndpoint h2 layer tree leaf j sk := fun j => by
    unfold wotsEndpoint
    rw [hsk j, evalChain_congr_outside45 hag]
  unfold xmssLeafVal
  rw [show (fun j : Fin WOTS_LEN => wotsEndpoint h1 layer tree leaf j.val sk) =
          (fun j : Fin WOTS_LEN => wotsEndpoint h2 layer tree leaf j.val sk) from funext fun j => hend j.val]
  rw [hag (qWotsCompress layer tree leaf _) (by simp) (by simp)]

theorem merkleRoot_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (pairQuery : Nat → Nat → Node → Node → Query)
    (hdom : ∀ l i a b, queryDomain (pairQuery l i a b) ≠ 4 ∧ queryDomain (pairQuery l i a b) ≠ 5) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node),
      merkleRoot h1 pairQuery H level nodes = merkleRoot h2 pairQuery H level nodes := by
  intro H
  induction H with
  | zero => intro level nodes; rfl
  | succ H ih =>
    intro level nodes
    simp only [merkleRoot]
    have hfun :
        (fun i : Fin (2 ^ H) => hashLoNode (h1 (pairQuery (level + 1) i.val
          (nodes ⟨2 * i.val, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)
          (nodes ⟨2 * i.val + 1, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)))) =
        (fun i : Fin (2 ^ H) => hashLoNode (h2 (pairQuery (level + 1) i.val
          (nodes ⟨2 * i.val, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)
          (nodes ⟨2 * i.val + 1, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)))) := by
      funext i
      have hd := hdom (level + 1) i.val
        (nodes ⟨2 * i.val, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)
        (nodes ⟨2 * i.val + 1, by rw [Nat.pow_succ]; have := i.isLt; omega⟩)
      rw [hag _ hd.1 hd.2]
    rw [hfun]
    exact ih (level + 1) _

theorem canonicalXmssRoot_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (sk : SecretKey) (layer tree : Nat) :
    canonicalXmssRoot h1 sk layer tree = canonicalXmssRoot h2 sk layer tree := by
  unfold canonicalXmssRoot
  rw [show (fun i : Fin (2 ^ layerHp layer) => xmssLeafVal h1 layer tree i.val sk) =
          (fun i : Fin (2 ^ layerHp layer) => xmssLeafVal h2 layer tree i.val sk)
        from funext fun i => xmssLeafVal_congr_outside45 hag layer tree i.val sk]
  exact merkleRoot_congr_outside45 hag (qXmssNode layer tree) (fun _ _ _ _ => ⟨by simp, by simp⟩) _ 0 _

theorem canonicalForsRoot_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (sk : SecretKey) (tree0 leaf0 : Nat) :
    canonicalForsRoot h1 sk tree0 leaf0 = canonicalForsRoot h2 sk tree0 leaf0 := by
  have hleaf : ∀ t idx, forsLeafVal h1 tree0 leaf0 t idx sk = forsLeafVal h2 tree0 leaf0 t idx sk := fun t idx => by
    unfold forsLeafVal forsSkNode
    rw [hag (qPrfFors tree0 leaf0 t (idx / 2) sk) (by simp) (by simp)]
    rw [hag (qForsLeaf tree0 leaf0 t idx _) (by simp) (by simp)]
  unfold canonicalForsRoot
  have htrees :
      (fun t : Fin FORS_TREES => merkleRoot h1 (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
        (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal h1 tree0 leaf0 t.val i.val sk)) =
      (fun t : Fin FORS_TREES => merkleRoot h2 (qForsNode tree0 leaf0 t.val) FORS_HEIGHT 0
        (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal h2 tree0 leaf0 t.val i.val sk)) := by
    funext t
    rw [show (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal h1 tree0 leaf0 t.val i.val sk) =
            (fun i : Fin (2 ^ FORS_HEIGHT) => forsLeafVal h2 tree0 leaf0 t.val i.val sk)
          from funext fun i => hleaf t.val i.val]
    exact merkleRoot_congr_outside45 hag (qForsNode tree0 leaf0 t.val) (fun _ _ _ _ => ⟨by simp, by simp⟩) _ 0 _
  rw [htrees, hag (qForsCompress tree0 leaf0 _) (by simp) (by simp)]

theorem canonicalChildRoot_congr_outside45 {h1 h2 : Hash} (hag : AgreesOutside45 h1 h2)
    (sk : SecretKey) (l idx : Nat) :
    canonicalChildRoot h1 sk l idx = canonicalChildRoot h2 sk l idx := by
  cases l with
  | zero => exact canonicalForsRoot_congr_outside45 hag sk _ _
  | succ l' => exact canonicalXmssRoot_congr_outside45 hag sk l' idx

/-! ### Base signing compressions and unconditional `signSpec` bound + sufficiency -/

/-- Exact non-grind compressions in `signSpec`: `187904 + 127 + 1 + 1 + 184314 + 4*752127 + 1468 + 127 = 3,382,450`. -/
def BASE_SIGN_BLOCKS : Nat := 3382450

/-- Canonical `pos` selected by `signSpec` (or `0` if PoW fails). -/
def signPos (hash : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let pk := canonicalXmssRoot hash sk 4 0
  let r := hashLoNode (hash (qPrfMsg sk msg))
  let mHash := hash (qPrehash pk msg)
  match evalWithAnswerFn hash (grindPow r mHash) with
  | some (_, dig) => digestPos dig
  | none => 0

/-- `signPos` depends ONLY on domains ≠ 5 (never reads domain 5!). -/
def AgreesOutside5 (h1 h2 : Hash) : Prop :=
  ∀ q : Query, queryDomain q ≠ 5 → h1 q = h2 q

theorem agreesOutside45_of_outside5 {h1 h2 : Hash} (h : AgreesOutside5 h1 h2) :
    AgreesOutside45 h1 h2 := fun q _ h5 => h q h5

theorem grindPow_congr_outside5 {h1 h2 : Hash} (hag : AgreesOutside5 h1 h2)
    (r : Node) (mHash : BitVec 256) :
    evalWithAnswerFn h1 (grindPow r mHash) = evalWithAnswerFn h2 (grindPow r mHash) := by
  have hgo : ∀ (rem ctr : Nat),
      evalWithAnswerFn h1 (grindPowLoop r mHash rem ctr) =
      evalWithAnswerFn h2 (grindPowLoop r mHash rem ctr) := by
    intro rem
    induction rem with
    | zero => intro ctr; rfl
    | succ rem ih =>
      intro ctr
      rw [grindPowLoop, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
        evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
        hag (qMsgDigest ctr r mHash) (by simp)]
      split_ifs
      · rfl
      · exact ih (ctr + 1)
  exact hgo POW_MAX_CTR 0

theorem signPos_congr_outside5 {h1 h2 : Hash} (hag : AgreesOutside5 h1 h2)
    (sk : SecretKey) (msg : Message) :
    signPos h1 sk msg = signPos h2 sk msg := by
  unfold signPos
  dsimp only
  rw [canonicalXmssRoot_congr_outside45 (agreesOutside45_of_outside5 hag) sk 4 0,
    hag (qPrfMsg sk msg) (by simp),
    hag (qPrehash (canonicalXmssRoot h2 sk 4 0) msg) (by simp),
    grindPow_congr_outside5 hag]

/-- Per-layer WOTS grind step count at `(pos, l)` using the canonical child root. -/
def canonicalWotsSteps (hash : Hash) (sk : SecretKey) (pos l : Nat) : Nat :=
  grindSteps WOTS_MAX_CTR fun ctr =>
    decide (wotsDigitSum (hashLoNode (hash (qWotsDigest l (layerTree pos l) (layerLeaf pos l) ctr
      (canonicalChildRoot hash sk l (layerGlobalLeaf pos l))))) = WOTS_TARGET)

/-- PoW grind step count for `(sk, msg)`. -/
def canonicalPowSteps (hash : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let pk := canonicalXmssRoot hash sk 4 0
  let r := hashLoNode (hash (qPrfMsg sk msg))
  let mHash := hash (qPrehash pk msg)
  grindSteps POW_MAX_CTR fun ctr => powOk (hash (qMsgDigest ctr r mHash))

private theorem eval_signLayers_root_and_blocks (hash : Hash) (sk : SecretKey) (pos : Nat) :
    ∀ (rem l : Nat)
      (ws : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (au : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wc : Fin HT_LAYERS → BitVec 16),
      l + rem = 4 →
      evalBlocks hash (signLayersLoop sk pos rem l (canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) ws au wc) ≤
        rem * (2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin HT_LAYERS => l ≤ k.val ∧ k.val < 4),
            canonicalWotsSteps hash sk pos k.val ∧
      ∀ res, evalWithAnswerFn hash (signLayersLoop sk pos rem l (canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) ws au wc) = some res →
        res.1 = canonicalChildRoot hash sk 4 (layerGlobalLeaf pos 4) := by
  intro rem
  induction rem with
  | zero =>
    intro l ws au wc hsum
    have hl4 : l = 4 := by omega
    subst hl4
    rw [signLayersLoop, evalBlocks_pure, evalWithAnswerFn_pure]
    refine ⟨Nat.zero_le _, fun res h => ?_⟩
    cases h; rfl
  | succ rem ih =>
    intro l ws au wc hsum
    have hl4 : l < 4 := by omega
    have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
    have hhp9 : layerHp l = 9 := by interval_cases l <;> decide
    have hsplit : Finset.univ.filter (fun k : Fin HT_LAYERS => l ≤ k.val ∧ k.val < 4) =
        insert ⟨l, hl5⟩ (Finset.univ.filter (fun k : Fin HT_LAYERS => l + 1 ≤ k.val ∧ k.val < 4)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnm : (⟨l, hl5⟩ : Fin HT_LAYERS) ∉
        Finset.univ.filter (fun k : Fin HT_LAYERS => l + 1 ≤ k.val ∧ k.val < 4) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [signLayersLoop, dif_pos hl4]
    rw [evalBlocks_bind, evalWithAnswerFn_bind]
    rw [evalBlocks_grindWots]
    change canonicalWotsSteps hash sk pos l + _ ≤ _ ∧ _
    generalize hgw : evalWithAnswerFn hash (grindWots l (layerTree pos l) (layerLeaf pos l)
        (canonicalChildRoot hash sk l (layerGlobalLeaf pos l))) = gwOpt
    cases gwOpt with
    | none =>
      rw [evalBlocks_pure, evalWithAnswerFn_pure]
      refine ⟨?_, fun res h => by cases h⟩
      rw [hsplit, Finset.sum_insert hnm]
      dsimp only
      omega
    | some p =>
      rcases p with ⟨wctr, d⟩
      rw [evalBlocks_bind, evalWithAnswerFn_bind, evalBlocks_xmssTreeSign]
      have hhp_eq : 2 ^ layerHp l * WOTS_LEAF_BLOCKS + (2 ^ layerHp l - 1) =
          2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1) := by rw [hhp9]
      rw [hhp_eq]
      have hx_fst : (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d sk)).1 =
          canonicalChildRoot hash sk (l + 1) (layerGlobalLeaf pos (l + 1)) := by
        rw [eval_xmssTreeSign_fst hash l (layerTree pos l) (layerLeaf pos l) (layerLeaf_lt pos l) d sk,
          eval_merkleReduce_fst_eq_merkleRoot, layerTree_eq_succ_globalLeaf pos l hl4]
        rfl
      rw [hx_fst]
      refine ⟨?_, (ih (l + 1) _ _ _ (by omega)).2⟩
      rw [hsplit, Finset.sum_insert hnm]
      have h1 := (ih (l + 1)
        (Function.update ws ⟨l, hl5⟩ (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d sk)).2.2)
        (fun i => if heq : i = ⟨l, hl5⟩ then heq ▸ (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d sk)).2.1 else au i)
        (Function.update wc ⟨l, hl5⟩ wctr) (by omega)).1
      have hmul : (rem + 1) * (2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1)) =
          (2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1)) + rem * (2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hv : (⟨l, hl5⟩ : Fin HT_LAYERS).val = l := rfl
      rw [hmul, hv]
      have hle2 := Nat.add_le_add_left h1 (2 ^ 9 * WOTS_LEAF_BLOCKS + (2 ^ 9 - 1))
      have hle3 := Nat.add_le_add_left hle2 (canonicalWotsSteps hash sk pos l)
      refine le_trans hle3 (le_of_eq ?_)
      ring

/-- Unconditional signing compression bound for EVERY oracle `hash`, `sk`, `msg`:
`evalBlocks hash (signSpec sk msg) ≤ BASE_SIGN_BLOCKS + canonicalPowSteps + ∑ l < 5, canonicalWotsSteps`. -/
theorem evalBlocks_signSpec_le (hash : Hash) (sk : SecretKey) (msg : Message) :
    evalBlocks hash (signSpec sk msg) ≤
      BASE_SIGN_BLOCKS + canonicalPowSteps hash sk msg +
        ∑ l : Fin HT_LAYERS, canonicalWotsSteps hash sk (signPos hash sk msg) l.val := by
  have htop_eval := eval_signTopLeaves hash sk
  have hpk_eq :
      (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) 0)).1 =
      canonicalXmssRoot hash sk 4 0 := by
    rw [eval_merkleReduce_fst_eq_merkleRoot]; rfl
  rw [signSpec]
  rw [evalBlocks_bind_eq hash _ _ _ htop_eval, evalBlocks_signTopLeaves]
  rw [evalBlocks_bind, evalBlocks_merkleReduce hash _ (fun _ _ _ _ => blocks_qXmssNode ..)]
  rw [hpk_eq]
  rw [evalBlocks_bind_eq hash _ _ _ (evalWithAnswerFn_hashNode hash _), evalBlocks_hashNode, blocks_qPrfMsg]
  rw [evalBlocks_bind_eq hash _ _ _ (evalWithAnswerFn_queryH hash _), evalBlocks_queryH, blocks_qPrehash]
  rw [evalBlocks_bind, evalBlocks_grindPow]
  change _ + (_ + (_ + (_ + (canonicalPowSteps hash sk msg + _)))) ≤ _
  set pk := canonicalXmssRoot hash sk 4 0
  set r := hashLoNode (hash (qPrfMsg sk msg))
  set mHash := hash (qPrehash pk msg)
  have hpos_def : signPos hash sk msg =
      match evalWithAnswerFn hash (grindPow r mHash) with
      | some (_, dig) => digestPos dig
      | none => 0 := rfl
  generalize hpow : evalWithAnswerFn hash (grindPow r mHash) = powOpt at hpos_def ⊢
  cases powOpt with
  | none =>
    rw [evalBlocks_pure]
    dsimp [WOTS_LEAF_BLOCKS, BASE_SIGN_BLOCKS]
    omega
  | some p =>
    rcases p with ⟨gCtr, dig⟩
    have hpos_eq : signPos hash sk msg = digestPos dig := hpos_def
    rw [hpos_eq]
    rw [evalBlocks_bind, evalBlocks_forsSign]
    have hfors_fst : (evalWithAnswerFn hash (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
        (fun t => digestForsIdx dig t.val) sk)).1 =
        canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0) := by
      rw [eval_forsSign_fst_eq_canonical hash _ _ _ (fun t => digestForsIdx_lt dig t.val) sk]
      unfold canonicalChildRoot
      rw [← layerTree_eq_globalDiv (digestPos dig) 0 (digestPos_lt dig) (by decide),
        ← layerLeaf_eq_globalMod (digestPos dig) 0 (by decide)]
    rw [hfors_fst]
    have hlayers := eval_signLayers_root_and_blocks hash sk (digestPos dig) 4 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (Nat.zero_add 4)
    rw [evalBlocks_bind]
    have hsum_split :
        (∑ l : Fin HT_LAYERS, canonicalWotsSteps hash sk (digestPos dig) l.val) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin HT_LAYERS => 0 ≤ k.val ∧ k.val < 4),
          canonicalWotsSteps hash sk (digestPos dig) k.val) +
        canonicalWotsSteps hash sk (digestPos dig) 4 := by
      have hunion : (Finset.univ : Finset (Fin HT_LAYERS)) =
          insert ⟨4, by decide⟩ (Finset.univ.filter (fun k : Fin HT_LAYERS => 0 ≤ k.val ∧ k.val < 4)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
        have := k.isLt; dsimp [HT_LAYERS] at this; omega
      have hnm : (⟨4, by decide⟩ : Fin HT_LAYERS) ∉
          Finset.univ.filter (fun k : Fin HT_LAYERS => 0 ≤ k.val ∧ k.val < 4) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hnm, Nat.add_comm]
    generalize hgl : evalWithAnswerFn hash (signLayersLoop sk (digestPos dig) 4 0
        (canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0))
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)) = glOpt
    cases glOpt with
    | none =>
      rw [evalBlocks_pure, hsum_split]
      have h1 := hlayers.1
      dsimp [WOTS_LEAF_BLOCKS, FORS_SIGN_BLOCKS, BASE_SIGN_BLOCKS] at h1 ⊢
      omega
    | some res =>
      rcases res with ⟨root4, wsigs4, auths4, wctrs4⟩
      have hroot4 : root4 = canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4) :=
        hlayers.2 _ hgl
      rw [evalBlocks_bind, evalBlocks_grindWots, hroot4]
      have htree4 : layerTree (digestPos dig) 4 = 0 := layerTree_zero_top (digestPos dig)
      have hw4_eq : grindSteps WOTS_MAX_CTR
          (fun ctr => decide (wotsDigitSum (hashLoNode (hash (qWotsDigest 4 0 (layerLeaf (digestPos dig) 4) ctr
            (canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4))))) = WOTS_TARGET)) =
          canonicalWotsSteps hash sk (digestPos dig) 4 := by
        unfold canonicalWotsSteps; rw [htree4]
      rw [hw4_eq]
      generalize hgw4 : evalWithAnswerFn hash (grindWots 4 0 (layerLeaf (digestPos dig) 4)
          (canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4))) = gw4Opt
      cases gw4Opt with
      | none =>
        rw [evalBlocks_pure, hsum_split]
        have h1 := hlayers.1
        dsimp [WOTS_LEAF_BLOCKS, FORS_SIGN_BLOCKS, BASE_SIGN_BLOCKS] at h1 ⊢
        omega
      | some p4 =>
        rcases p4 with ⟨wctr4, d4⟩
        rw [evalBlocks_bind, evalBlocks_wotsLeafGen hash 4 0 _ sk _ (fun j => wotsDigit_le d4 j.val),
          evalBlocks_bind, evalBlocks_merkleReduce hash _ (fun _ _ _ _ => blocks_qXmssNode ..),
          evalBlocks_pure, hsum_split]
        have h1 := hlayers.1
        dsimp [WOTS_LEAF_BLOCKS, FORS_SIGN_BLOCKS, BASE_SIGN_BLOCKS] at h1 ⊢
        omega

/-- Deterministic sufficiency for `signSpec sk msg` to succeed (return `some sig`). -/
theorem eval_signSpec_isSome_of_good (hash : Hash) (sk : SecretKey) (msg : Message)
    (hpow_good : ∃ ctr < POW_MAX_CTR,
      powOk (hash (qMsgDigest ctr (hashLoNode (hash (qPrfMsg sk msg)))
        (hash (qPrehash (canonicalXmssRoot hash sk 4 0) msg)))) = true)
    (hwots_good : ∀ (l : Fin HT_LAYERS) (idx : Nat), idx < 2 ^ (HT_HEIGHT - layerShift l.val) →
      ∃ ctr < WOTS_MAX_CTR,
        wotsDigitSum (hashLoNode (hash (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
          (canonicalChildRoot hash sk l.val idx)))) = WOTS_TARGET) :
    (evalWithAnswerFn hash (signSpec sk msg)).isSome = true := by
  have htop_eval := eval_signTopLeaves hash sk
  have hpk_eq :
      (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
        (fun i : Fin (2 ^ 7) => xmssLeafVal hash 4 0 i.val sk) 0)).1 =
      canonicalXmssRoot hash sk 4 0 := by
    rw [eval_merkleReduce_fst_eq_merkleRoot]; rfl
  have hidx_lt : ∀ (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (l : Fin HT_LAYERS),
      layerGlobalLeaf pos l.val < 2 ^ (HT_HEIGHT - layerShift l.val) := by
    intro pos hpos l
    unfold layerGlobalLeaf
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    have hle : layerShift l.val ≤ HT_HEIGHT := by
      unfold layerShift HT_HEIGHT; have := l.isLt; dsimp [HT_LAYERS] at this; omega
    rw [Nat.add_sub_of_le hle]
    exact hpos
  have hlayers_some : ∀ (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (rem l : Nat)
      (ws : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (au : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wc : Fin HT_LAYERS → BitVec 16),
      l + rem = 4 →
      (evalWithAnswerFn hash (signLayersLoop sk pos rem l
        (canonicalChildRoot hash sk l (layerGlobalLeaf pos l)) ws au wc)).isSome = true := by
    intro pos hpos rem
    induction rem with
    | zero => intro l ws au wc _; rw [signLayersLoop, evalWithAnswerFn_pure]; rfl
    | succ rem ih =>
      intro l ws au wc hsum
      have hl4 : l < 4 := by omega
      have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
      rw [signLayersLoop, dif_pos hl4, evalWithAnswerFn_bind]
      have hwg_ex := hwots_good ⟨l, hl5⟩ (layerGlobalLeaf pos l) (hidx_lt pos hpos ⟨l, hl5⟩)
      rw [← layerTree_eq_globalDiv pos l hpos hl5, ← layerLeaf_eq_globalMod pos l hl5] at hwg_ex
      have hgw_isSome := grindWots_isSome_of_exists hash l (layerTree pos l) (layerLeaf pos l) _ hwg_ex
      generalize hgw : evalWithAnswerFn hash (grindWots l (layerTree pos l) (layerLeaf pos l)
          (canonicalChildRoot hash sk l (layerGlobalLeaf pos l))) = gwOpt at hgw_isSome ⊢
      cases gwOpt with
      | none => simp at hgw_isSome
      | some p =>
        rcases p with ⟨wctr, d⟩
        rw [evalWithAnswerFn_bind]
        have hx_fst : (evalWithAnswerFn hash (xmssTreeSign l (layerTree pos l) (layerLeaf pos l) d sk)).1 =
            canonicalChildRoot hash sk (l + 1) (layerGlobalLeaf pos (l + 1)) := by
          rw [eval_xmssTreeSign_fst hash l (layerTree pos l) (layerLeaf pos l) (layerLeaf_lt pos l) d sk,
            eval_merkleReduce_fst_eq_merkleRoot, layerTree_eq_succ_globalLeaf pos l hl4]
          rfl
        rw [hx_fst]
        exact ih (l + 1) _ _ _ (by omega)
  rw [signSpec]
  rw [evalWithAnswerFn_bind, htop_eval, evalWithAnswerFn_bind, hpk_eq,
    evalWithAnswerFn_bind, evalWithAnswerFn_hashNode,
    evalWithAnswerFn_bind, evalWithAnswerFn_queryH, evalWithAnswerFn_bind]
  have hpow_isSome := grindPow_isSome_of_exists hash _ _ hpow_good
  generalize hpow : evalWithAnswerFn hash (grindPow _ _) = powOpt at hpow_isSome ⊢
  cases powOpt with
  | none => simp at hpow_isSome
  | some p =>
    rcases p with ⟨gCtr, dig⟩
    rw [evalWithAnswerFn_bind]
    have hpos_lt : digestPos dig < 2 ^ HT_HEIGHT := digestPos_lt dig
    have hfors_fst : (evalWithAnswerFn hash (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
        (fun t => digestForsIdx dig t.val) sk)).1 =
        canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0) := by
      rw [eval_forsSign_fst_eq_canonical hash _ _ _ (fun t => digestForsIdx_lt dig t.val) sk]
      unfold canonicalChildRoot
      rw [← layerTree_eq_globalDiv (digestPos dig) 0 (digestPos_lt dig) (by decide),
        ← layerLeaf_eq_globalMod (digestPos dig) 0 (by decide)]
    rw [hfors_fst, evalWithAnswerFn_bind]
    have hl_some := hlayers_some (digestPos dig) hpos_lt 4 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (Nat.zero_add 4)
    have hl_root := (eval_signLayers_root_and_blocks hash sk (digestPos dig) 4 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (Nat.zero_add 4)).2
    generalize hgl : evalWithAnswerFn hash (signLayersLoop sk (digestPos dig) 4 0
        (canonicalChildRoot hash sk 0 (layerGlobalLeaf (digestPos dig) 0))
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)) = glOpt at hl_some hl_root ⊢
    cases glOpt with
    | none => simp at hl_some
    | some res =>
      rcases res with ⟨root4, wsigs4, auths4, wctrs4⟩
      have hr4 : root4 = canonicalChildRoot hash sk 4 (layerGlobalLeaf (digestPos dig) 4) := hl_root _ rfl
      rw [evalWithAnswerFn_bind, hr4]
      have hwg4_ex := hwots_good ⟨4, by decide⟩ (layerGlobalLeaf (digestPos dig) 4) (hidx_lt _ hpos_lt ⟨4, by decide⟩)
      rw [← layerTree_eq_globalDiv _ 4 hpos_lt (by decide), ← layerLeaf_eq_globalMod _ 4 (by decide), layerTree_zero_top] at hwg4_ex
      have hgw4_isSome := grindWots_isSome_of_exists hash 4 0 (layerLeaf (digestPos dig) 4) _ hwg4_ex
      generalize hgw4 : evalWithAnswerFn hash (grindWots 4 0 (layerLeaf (digestPos dig) 4) _) = gw4Opt at hgw4_isSome ⊢
      cases gw4Opt with
      | none => simp at hgw4_isSome
      | some p4 =>
        rcases p4 with ⟨wctr4, d4⟩
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        rfl

/-- Contract-indexed functional specification matching `ShrincsGolf.Program`. -/
def specProgram : (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))
  | .keygen, sk => some <$> keygenSpec sk
  | .sign, (sk, msg) => Option.map encodeSig <$> signSpec sk msg
  | .verify, (msg, pk, sigBytes) =>
      (fun ok => if ok then some () else none) <$> verifySpec msg pk (decodeSig sigBytes)

end ShrincsGolfCandidate.SpecCounts


