import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.Machine.RvPath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.Machine.CompactKeygen

/-!
# `M167_2832` Compact Recursive Keygen Refinement Proof (`CompactKeygenProof.lean`)

Proves bit-exact RV64IM refinement of the `436 B` (`109`-instruction) recursive post-order
`compactKeygenImage` to `M167_2832.Scheme.keygenIdeal`:
1. Defines the recursive post-order ideal `recL3RawM`, `recL3NodeM`, `recKeygenM`.
2. Proves exact equivalence with the level-by-level `keygenIdeal` for EVERY fixed `h : Hash`:
   - `evalWithAnswerFn h (recKeygenM sk) = evalWithAnswerFn h (keygenIdeal sk)`
   - `compBlocks h (recKeygenM sk) = compBlocks h (keygenIdeal sk)` (`= 392,639 = KEYGEN_COMPS`)
   - `hashCalls h (recKeygenM sk) = hashCalls h (keygenIdeal sk)` (`= 390,079`)
3. Proves lockstep `ExecSim` of `compactKeygenImage` against `recKeygenM sk` (`≤ 82,012,504 < CYCLE_LIMIT`).
4. Exports `compactKeygen_byteSize`, `compactKeygen_output`, `compactKeygen_compressions`,
   `compactKeygen_compBlocks`, `compactKeygen_calls`, `compactKeygen_calls_run`,
   `compactKeygen_cycles`, and `compactKeygen_execute_cycles` for any `sub : Submission`
   with `sub.layout = m167Layout`, `sub.sizes = m167Sizes`, and `sub.image .keygen = compactKeygenImage`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.CompactKeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.CompactKeygen
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Recursive Post-Order L3 Ideal & Equivalence with `keygenIdeal`
    ============================================================================ -/

/-- Exact number of SHA-256 oracle calls made by `keygenIdeal` and `recKeygenM`. -/
abbrev KEYGEN_CALLS : Nat := 390079

/-- Recursive post-order L3 tree computation returning the raw 256-bit hash at height `h`, index `b`. -/
def recL3RawM (skSeed : BitVec 128) : Nat → Nat → OracleComp HashSpec (BitVec 256)
  | 0, b =>
      if b < htN 3 then do
        let (raw, _) ← htLeafM skSeed 3 0 b none
        pure raw
      else
        htPadLeafM skSeed 3 0 b
  | h + 1, b => do
      let leftRaw ← recL3RawM skSeed h (2 * b)
      let rightRaw ← recL3RawM skSeed h (2 * b + 1)
      hQuery (wireH 3 0 b h (merkleNodeOf leftRaw) (merkleNodeOf rightRaw))

/-- Recursive post-order L3 tree computation returning the reduced `Node` at height `h`, index `b`. -/
def recL3NodeM (skSeed : BitVec 128) (h b : Nat) : OracleComp HashSpec Node :=
  merkleNodeOf <$> recL3RawM skSeed h b

/-- Recursive post-order keygen returning `pkRootOf` of the top `wireH 3 0 0 8` hash. -/
def recKeygenM (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let raw ← recL3RawM (skSeedOf sk) 9 0
  pure (pkRootOf raw)

private def recNode (h : Hash) (skSeed : BitVec 128) (ht b : Nat) : Node :=
  merkleNodeOf (evalWithAnswerFn h (recL3RawM skSeed ht b))

private def recLevel (h : Hash) (skSeed : BitVec 128) (ht : Nat) : List Node :=
  (List.range (2 ^ (9 - ht))).map (fun j => recNode h skSeed ht j)

private theorem eval_recL3RawM_succ (h : Hash) (skSeed : BitVec 128) (ht b : Nat) :
    evalWithAnswerFn h (recL3RawM skSeed (ht + 1) b) =
      h (wireH 3 0 b ht (recNode h skSeed ht (2 * b)) (recNode h skSeed ht (2 * b + 1))) := by
  rw [recL3RawM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rfl

private theorem recNode_succ (h : Hash) (skSeed : BitVec 128) (ht b : Nat) :
    recNode h skSeed (ht + 1) b =
      merkleNodeOf (h (wireH 3 0 b ht (recNode h skSeed ht (2 * b)) (recNode h skSeed ht (2 * b + 1)))) := by
  conv_lhs => unfold recNode
  rw [eval_recL3RawM_succ]

private theorem list_range_succ' (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]

private theorem eval_buildL3LeavesM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc, rem ≤ 512 →
      evalWithAnswerFn h (buildL3LeavesM skSeed rem acc) =
        acc.reverse ++ (List.range rem).map (fun j => recNode h skSeed 0 (512 - rem + j)) := by
  intro rem
  induction rem with
  | zero => intro acc _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc hrem
    rw [buildL3LeavesM]
    dsimp only
    have hstep :
        evalWithAnswerFn h
          (if 512 - (rem + 1) < htN 3 then do
            let __x ← htLeafM skSeed 3 0 (512 - (rem + 1)) none
            let raw ← pure __x.1
            buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)
          else do
            let raw ← htPadLeafM skSeed 3 0 (512 - (rem + 1))
            buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)) =
        evalWithAnswerFn h (buildL3LeavesM skSeed rem (recNode h skSeed 0 (512 - (rem + 1)) :: acc)) := by
      by_cases hi : 512 - (rem + 1) < htN 3
      · rw [if_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hnd : merkleNodeOf (evalWithAnswerFn h (htLeafM skSeed 3 0 (512 - (rem + 1)) none)).1 =
            recNode h skSeed 0 (512 - (rem + 1)) := by
          unfold recNode; rw [recL3RawM, if_pos hi, evalWithAnswerFn_bind]
          rcases evalWithAnswerFn h (htLeafM skSeed 3 0 (512 - (rem + 1)) none) with ⟨r, _⟩
          rfl
        rw [hnd]
      · rw [if_neg hi, evalWithAnswerFn_bind]
        have hnd : merkleNodeOf (evalWithAnswerFn h (htPadLeafM skSeed 3 0 (512 - (rem + 1)))) =
            recNode h skSeed 0 (512 - (rem + 1)) := by
          unfold recNode; rw [recL3RawM, if_neg hi]
        rw [hnd]
    rw [hstep, ih _ (by omega), List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ', List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_def]
    congr 1
    omega

private theorem eval_htMerklePairL3M (h : Hash) (ht : Nat) (f : Nat → Node) :
    ∀ n idx acc,
      evalWithAnswerFn h
        (htMerklePairL3M ht idx ((List.range (2 * n)).map (fun j => f (2 * idx + j))) acc) =
      acc.reverse ++ (List.range n).map (fun j =>
        merkleNodeOf (h (wireH 3 0 (idx + j) ht (f (2 * (idx + j))) (f (2 * (idx + j) + 1))))) := by
  intro n
  induction n with
  | zero => intro idx acc; simp [htMerklePairL3M]
  | succ n ih =>
    intro idx acc
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, list_range_succ', list_range_succ', List.map_cons, List.map_cons, List.map_cons,
      List.map_map, List.map_map]
    have htail :
        ((List.range (2 * n)).map (((fun j => f (2 * idx + j)) ∘ (· + 1)) ∘ (· + 1))) =
        (List.range (2 * n)).map (fun j => f (2 * (idx + 1) + j)) := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      congr 1
      omega
    rw [htail]
    rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [ih (idx + 1) _, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ', List.map_cons, List.map_map]
    apply congrArg₂ List.cons
    · simp only [Nat.add_zero, Nat.zero_add]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      have hidx : idx + 1 + j = idx + (j + 1) := by omega
      rw [hidx]

private theorem eval_htMerklePairL3M_recLevel (h : Hash) (skSeed : BitVec 128) (ht : Nat) (hht : ht < 9) :
    evalWithAnswerFn h (htMerklePairL3M ht 0 (recLevel h skSeed ht) []) = recLevel h skSeed (ht + 1) := by
  unfold recLevel
  have hpow : 2 ^ (9 - ht) = 2 * 2 ^ (9 - (ht + 1)) := by
    have : 9 - ht = (9 - (ht + 1)) + 1 := by omega
    rw [this, pow_succ']
  rw [hpow]
  have h0 : (List.range (2 * 2 ^ (9 - (ht + 1)))).map (fun j => recNode h skSeed ht j) =
      (List.range (2 * 2 ^ (9 - (ht + 1)))).map (fun j => recNode h skSeed ht (2 * 0 + j)) := by
    simp only [Nat.mul_zero, Nat.zero_add]
  rw [h0, eval_htMerklePairL3M]
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add]
  apply List.map_congr_left
  intro j _
  rw [Nat.zero_add, recNode_succ]

private theorem eval_buildL3LevelsM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem ht acc, ht + rem ≤ 8 →
      evalWithAnswerFn h (buildL3LevelsM rem ht (recLevel h skSeed ht) acc) =
        acc.reverse ++ (List.range rem).map (fun k => recLevel h skSeed (ht + 1 + k)) := by
  intro rem
  induction rem with
  | zero => intro ht acc _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro ht acc hle
    rw [buildL3LevelsM, evalWithAnswerFn_bind, eval_htMerklePairL3M_recLevel h skSeed ht (by omega)]
    rw [ih (ht + 1) _ (by omega), List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ', List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_def]
    congr 1
    omega

private theorem eval_buildL3HeapM_true_snd (h : Hash) (skSeed : BitVec 128) :
    (evalWithAnswerFn h (buildL3HeapM skSeed true)).2 =
      some (evalWithAnswerFn h (recL3RawM skSeed 9 0)) := by
  unfold buildL3HeapM
  have hlvl0 : evalWithAnswerFn h (buildL3LeavesM skSeed 512 []) = recLevel h skSeed 0 := by
    rw [eval_buildL3LeavesM h skSeed 512 [] (by decide)]
    simp only [recLevel, List.reverse_nil, List.nil_append, show 512 - 512 = 0 from rfl,
      Nat.zero_add, show (2 : Nat) ^ (9 - 0) = 512 from rfl]
  have hlvls : evalWithAnswerFn h (buildL3LevelsM 8 0 (recLevel h skSeed 0) [recLevel h skSeed 0]) =
      [recLevel h skSeed 0] ++ (List.range 8).map (fun k => recLevel h skSeed (1 + k)) := by
    have h0 := eval_buildL3LevelsM h skSeed 8 0 [recLevel h skSeed 0] (by decide)
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, Nat.zero_add] using h0
  rw [evalWithAnswerFn_bind, hlvl0, evalWithAnswerFn_bind, hlvls]
  simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hlvl8 : L3Heap.level ⟨[recLevel h skSeed 0] ++
      (List.range 8).map (fun k => recLevel h skSeed (1 + k))⟩ 8 =
      recLevel h skSeed 8 := by
    simp only [L3Heap.level, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by decide : 7 < 8),
      Option.map_some, Option.getD_some]
  have htopL : L3Heap.topLeft ⟨[recLevel h skSeed 0] ++
      (List.range 8).map (fun k => recLevel h skSeed (1 + k))⟩ =
      recNode h skSeed 8 0 := by
    unfold L3Heap.topLeft
    rw [hlvl8]
    simp only [recLevel, show 2 ^ (9 - 8) = 2 from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by decide : 0 < 2), Option.map_some, Option.getD_some]
  have htopR : L3Heap.topRight ⟨[recLevel h skSeed 0] ++
      (List.range 8).map (fun k => recLevel h skSeed (1 + k))⟩ =
      recNode h skSeed 8 1 := by
    unfold L3Heap.topRight
    rw [hlvl8]
    simp only [recLevel, show 2 ^ (9 - 8) = 2 from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by decide : 1 < 2), Option.map_some, Option.getD_some]
  rw [htopL, htopR, eval_recL3RawM_succ h skSeed 8 0]

theorem eval_recKeygenM_eq_keygenIdeal (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (recKeygenM sk) = evalWithAnswerFn h (keygenIdeal sk) := by
  unfold recKeygenM keygenIdeal
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hsnd := eval_buildL3HeapM_true_snd h (skSeedOf sk)
  rcases hres : evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) true) with ⟨hp, pkOpt⟩
  rw [hres] at hsnd
  dsimp only at hsnd
  rw [hsnd, evalWithAnswerFn_pure, Option.getD_some]

private theorem sum_range_512_ite (a b : Nat) :
    (∑ j ∈ Finset.range 512, if j < 416 then a else b) = 416 * a + 96 * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have h1 : (Finset.range 512).filter (fun j => j < 416) = Finset.range 416 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ((Finset.range 512).filter (fun j => ¬ j < 416)).card = 96 := by
    have hdisj : Disjoint ((Finset.range 512).filter (fun j => j < 416))
        ((Finset.range 512).filter (fun j => ¬ j < 416)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion := Finset.filter_union_filter_not_eq (p := fun j => j < 416) (Finset.range 512)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, h1, Finset.card_range, Finset.card_range] at hcard
    omega
  rw [h1, Finset.card_range, h2]

theorem compBlocks_recL3RawM (h : Hash) (skSeed : BitVec 128) :
    ∀ ht b, compBlocks h (recL3RawM skSeed ht b) =
      (∑ j ∈ Finset.range (2 ^ ht), if b * 2 ^ ht + j < htN 3 then 941 else 7) + (2 ^ ht - 1) := by
  intro ht
  induction ht with
  | zero =>
    intro b
    simp only [recL3RawM, pow_zero, Nat.mul_one, Finset.sum_range_one, Nat.add_zero, Nat.sub_self]
    by_cases hb : b < htN 3
    · rw [if_pos hb, if_pos hb, compBlocks_bind, compBlocks_htLeafM_none_3]
      rcases evalWithAnswerFn h (htLeafM skSeed 3 0 b none) with ⟨raw, _⟩
      simp
    · rw [if_neg hb, if_neg hb, compBlocks_htPadLeafM]
  | succ ht ih =>
    intro b
    rw [recL3RawM, compBlocks_bind, ih (2 * b), compBlocks_bind, ih (2 * b + 1),
      compBlocks_hQuery, blocks_wireH]
    have hpow : 2 ^ (ht + 1) = 2 ^ ht + 2 ^ ht := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ ht := Nat.one_le_pow _ _ (by decide)
    rw [hpow, Finset.sum_range_add]
    have hleft :
        (∑ j ∈ Finset.range (2 ^ ht), if b * (2 ^ ht + 2 ^ ht) + j < htN 3 then 941 else 7) =
        ∑ j ∈ Finset.range (2 ^ ht), if 2 * b * 2 ^ ht + j < htN 3 then 941 else 7 := by
      apply Finset.sum_congr rfl; intro j _
      rw [show b * (2 ^ ht + 2 ^ ht) + j = 2 * b * 2 ^ ht + j by ring]
    have hright :
        (∑ j ∈ Finset.range (2 ^ ht), if b * (2 ^ ht + 2 ^ ht) + (2 ^ ht + j) < htN 3 then 941 else 7) =
        ∑ j ∈ Finset.range (2 ^ ht), if (2 * b + 1) * 2 ^ ht + j < htN 3 then 941 else 7 := by
      apply Finset.sum_congr rfl; intro j _
      rw [show b * (2 ^ ht + 2 ^ ht) + (2 ^ ht + j) = (2 * b + 1) * 2 ^ ht + j by ring]
    rw [hleft, hright]
    omega

theorem compBlocks_recKeygenM (h : Hash) (sk : SecretKey) :
    compBlocks h (recKeygenM sk) = KEYGEN_COMPS := by
  unfold recKeygenM
  rw [compBlocks_bind, compBlocks_recL3RawM, compBlocks_pure, Nat.add_zero]
  simp only [Nat.zero_mul, Nat.zero_add, show (2 : Nat) ^ 9 = 512 from rfl, show htN 3 = 416 from rfl]
  rw [sum_range_512_ite]

theorem compBlocks_recKeygenM_eq_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (recKeygenM sk) = compBlocks h (keygenIdeal sk) :=
  (compBlocks_recKeygenM h sk).trans (compBlocks_keygenIdeal h sk).symm

private theorem hashCalls_htChainM (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, hashCalls h (htChainM layer tree lf ch start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    rw [htChainM, hashCalls_bind, hashCalls_hQuery, ih]; omega

private theorem hashCalls_htLeafOneChainM_none (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    hashCalls h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  rw [hashCalls_bind, hashCalls_htChainM, hashCalls_pure, Nat.add_zero]

private theorem hashCalls_htLeafPairsM_none (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      hashCalls h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, hashCalls_bind, hashCalls_hQuery]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, hashCalls_htLeafOneChainM_none, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, hashCalls_htLeafOneChainM_none,
        hashCalls_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, hashCalls_htLeafOneChainM_none,
        hashCalls_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, hashCalls_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

private theorem hashCalls_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    hashCalls h (htLeafM skSeed 3 tree lf none) = 936 := by
  unfold htLeafM
  rw [hashCalls_bind, hashCalls_htLeafPairsM_none]
  rcases evalWithAnswerFn h (htLeafPairsM skSeed 3 tree lf ((htL 3 + 1) / 2) none ((htL 3 + 1) / 2) [] []) with ⟨ends, mids⟩
  dsimp only
  rw [hashCalls_bind, hashCalls_hQuery, hashCalls_pure, Nat.add_zero]
  have hsum : (∑ j ∈ Finset.range ((htL 3 + 1) / 2),
      (1 + (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) < htL 3 then htW 3 - 1 else 0) +
           (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) + 1 < htL 3 then htW 3 - 1 else 0))) = 935 := by
    decide
  rw [hsum]

private theorem hashCalls_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    hashCalls h (htPadLeafM skSeed layer tree lf) = 2 := by
  unfold htPadLeafM
  rw [hashCalls_bind, hashCalls_hQuery, hashCalls_hQuery]

theorem hashCalls_recL3RawM (h : Hash) (skSeed : BitVec 128) :
    ∀ ht b, hashCalls h (recL3RawM skSeed ht b) =
      (∑ j ∈ Finset.range (2 ^ ht), if b * 2 ^ ht + j < htN 3 then 936 else 2) + (2 ^ ht - 1) := by
  intro ht
  induction ht with
  | zero =>
    intro b
    simp only [recL3RawM, pow_zero, Nat.mul_one, Finset.sum_range_one, Nat.add_zero, Nat.sub_self]
    by_cases hb : b < htN 3
    · rw [if_pos hb, if_pos hb, hashCalls_bind, hashCalls_htLeafM_none_3]
      rcases evalWithAnswerFn h (htLeafM skSeed 3 0 b none) with ⟨raw, _⟩
      simp
    · rw [if_neg hb, if_neg hb, hashCalls_htPadLeafM]
  | succ ht ih =>
    intro b
    rw [recL3RawM, hashCalls_bind, ih (2 * b), hashCalls_bind, ih (2 * b + 1), hashCalls_hQuery]
    have hpow : 2 ^ (ht + 1) = 2 ^ ht + 2 ^ ht := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ ht := Nat.one_le_pow _ _ (by decide)
    rw [hpow, Finset.sum_range_add]
    have hleft :
        (∑ j ∈ Finset.range (2 ^ ht), if b * (2 ^ ht + 2 ^ ht) + j < htN 3 then 936 else 2) =
        ∑ j ∈ Finset.range (2 ^ ht), if 2 * b * 2 ^ ht + j < htN 3 then 936 else 2 := by
      apply Finset.sum_congr rfl; intro j _
      rw [show b * (2 ^ ht + 2 ^ ht) + j = 2 * b * 2 ^ ht + j by ring]
    have hright :
        (∑ j ∈ Finset.range (2 ^ ht), if b * (2 ^ ht + 2 ^ ht) + (2 ^ ht + j) < htN 3 then 936 else 2) =
        ∑ j ∈ Finset.range (2 ^ ht), if (2 * b + 1) * 2 ^ ht + j < htN 3 then 936 else 2 := by
      apply Finset.sum_congr rfl; intro j _
      rw [show b * (2 ^ ht + 2 ^ ht) + (2 ^ ht + j) = (2 * b + 1) * 2 ^ ht + j by ring]
    rw [hleft, hright]
    omega

theorem hashCalls_recKeygenM (h : Hash) (sk : SecretKey) :
    hashCalls h (recKeygenM sk) = KEYGEN_CALLS := by
  unfold recKeygenM
  rw [hashCalls_bind, hashCalls_recL3RawM, hashCalls_pure, Nat.add_zero]
  simp only [Nat.zero_mul, Nat.zero_add, show (2 : Nat) ^ 9 = 512 from rfl, show htN 3 = 416 from rfl]
  rw [sum_range_512_ite]

private theorem buildL3LeavesM_calls_len (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc,
      hashCalls h (buildL3LeavesM skSeed rem acc) =
        (∑ j ∈ Finset.range rem, if 512 - (rem - j) < htN 3 then 936 else 2) ∧
      (evalWithAnswerFn h (buildL3LeavesM skSeed rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    by_cases hi : 512 - (rem + 1) < htN 3
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, hashCalls_bind, hashCalls_htLeafM_none_3, hashCalls_bind, hashCalls_pure,
          (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          (ih _).2, List.length_cons]; omega
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, hashCalls_bind, hashCalls_htPadLeafM, (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem htMerklePairL3M_calls_len (h : Hash) (ht : Nat) :
    ∀ (cur : List Node) (idx : Nat) (acc : List Node),
      hashCalls h (htMerklePairL3M ht idx cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (htMerklePairL3M ht idx cur acc)).length = acc.length + cur.length / 2 := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M]
  | singleton x => intro idx acc; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro idx acc
    have hrec := ih (idx + 1) (merkleNodeOf (h (wireH 3 0 idx ht l r)) :: acc)
    constructor
    · rw [htMerklePairL3M, hashCalls_bind, hashCalls_hQuery, evalWithAnswerFn_hQuery,
        hrec.1, List.length_cons, List.length_cons]; omega
    · rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        hrec.2, List.length_cons, List.length_cons, List.length_cons]; omega

private theorem buildL3LevelsM_calls (h : Hash) :
    ∀ rem ht cur acc, cur.length = 2 ^ (rem + 1) →
      hashCalls h (buildL3LevelsM rem ht cur acc) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro ht cur acc _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro ht cur acc hlen
    rw [buildL3LevelsM, hashCalls_bind]
    have hp := htMerklePairL3M_calls_len h ht cur 0 []
    have hlenNxt : (evalWithAnswerFn h (htMerklePairL3M ht 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [hp.1, hlen, ih (ht + 1) _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

private theorem hashCalls_buildL3HeapM_true (h : Hash) (skSeed : BitVec 128) :
    hashCalls h (buildL3HeapM skSeed true) = KEYGEN_CALLS := by
  unfold buildL3HeapM
  have hl := buildL3LeavesM_calls_len h skSeed 512 []
  have hlen0 : (evalWithAnswerFn h (buildL3LeavesM skSeed 512 [])).length = 2 ^ (8 + 1) := by
    rw [hl.2, List.length_nil]; decide
  rw [hashCalls_bind, hl.1, hashCalls_bind, buildL3LevelsM_calls h 8 0 _ _ hlen0]
  simp only [↓reduceIte, hashCalls_bind, hashCalls_hQuery, hashCalls_pure, Nat.add_zero]
  have hrew : (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 936 else 2) =
      ∑ j ∈ Finset.range 512, if j < 416 then 936 else 2 := by
    apply Finset.sum_congr rfl; intro j hj
    have hjlt : j < 512 := Finset.mem_range.mp hj
    rw [show 512 - (512 - j) = j by omega]; rfl
  rw [hrew, sum_range_512_ite]
  decide

theorem hashCalls_keygenIdeal (h : Hash) (sk : SecretKey) :
    hashCalls h (keygenIdeal sk) = KEYGEN_CALLS := by
  unfold keygenIdeal
  rw [hashCalls_bind, hashCalls_buildL3HeapM_true]
  rcases evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) true) with ⟨_, pkOpt⟩
  dsimp only; rw [hashCalls_pure, Nat.add_zero]

theorem hashCalls_recKeygenM_eq_keygenIdeal (h : Hash) (sk : SecretKey) :
    hashCalls h (recKeygenM sk) = hashCalls h (keygenIdeal sk) :=
  (hashCalls_recKeygenM h sk).trans (hashCalls_keygenIdeal h sk).symm

/-! ============================================================================
    SECTION 2: RV64IM Symbolic Execution Infrastructure for `compactKeygenImage`
    ============================================================================ -/

private abbrev image : Image := compactKeygenImage

private theorem codeAt_self : CodeAt image 0x1000#64 compactKeygenCode :=
  CodeAt.self compactKeygenCode (by decide)

private structure Run {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (steps cycles : Nat)
    (Post : MachineState → α → Prop) : Prop where
  sim : SimRun image s p steps (fun t a c => Post t a ∧ c.cycles ≤ cycles)

private theorem Run.weaken {α : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P Q : MachineState → α → Prop} (r : Run s p k c P)
    (hk : k ≤ k') (hc : c ≤ c') (post : ∀ t a, P t a → Q t a) :
    Run s p k' c' Q :=
  ⟨r.sim.conseq hk fun t a _ h _ => ⟨post t a h.1, h.2.trans hc⟩⟩

private theorem Run.bind {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {q : α → OracleComp HashSpec β} {k c k' c' : Nat} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} (r : Run s p k c P)
    (next : ∀ t a, P t a → Run t (q a) k' c' Q) :
    Run s (p >>= q) (k + k') (c + c') Q := by
  refine ⟨(SimRun.bind r.sim (fun t a _ hp _ => (next t a hp.1).sim)).conseq le_rfl ?_⟩
  rintro t b _ ⟨u, a, cost, cost', ⟨_, hc⟩, _, ⟨hp, hc'⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add hc hc'⟩

private theorem Run.pre {α : Type} {s t : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P : MachineState → α → Prop} (h : Steps image s k c t)
    (r : Run t p k' c' P) : Run s p (k + k') (c + c') P := by
  refine ⟨(SimRun.steps_then h r.sim).conseq le_rfl ?_⟩
  rintro u a _ ⟨cost, ⟨hp, hc⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add_left hc c⟩

private theorem Run.done {α : Type} {s t : MachineState} {k c : Nat}
    (a : α) (h : Steps image s k c t) : Run s (pure a) k c (fun u b => u = t ∧ b = a) := by
  refine ⟨(SimRun.of_steps_val a h).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨rfl, rfl⟩, le_rfl⟩

private theorem Run.hash {s : MachineState} {q : Query}
    (fetchCall : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0#64)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) :
    Run s (hQuery q) 1 (130 * q.blocks) (fun t a => t = writeHash s a) := by
  refine ⟨(SimRun.of_hash fetchCall service valid packet).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl⟩ _
  exact ⟨rfl, le_rfl⟩

private def pin (σ : SymState) (r : Reg) (v : Word) : SymState :=
  { σ with regs := σ.regs.set r (.c v) }

private theorem pin_entry {σ : SymState} {s : MachineState} {pc : Word} {r : Reg} {v : Word}
    (he : σ.toState s pc = s) (hr : s.getReg r = v) :
    (pin σ r v).toState s pc = s := by
  unfold pin
  rw [← SymState.toState_setReg, he]
  by_cases zero : r = .x0
  · subst r; rfl
  · rw [setReg_of_ne _ _ zero]
    apply MachineState.ext' <;> try rfl
    funext j
    by_cases h : j = r
    · subst j
      simp only [if_pos rfl]
      rw [← hr]
      cases r <;> simp_all [MachineState.getReg, E.eval]
    · simp [h]

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

private theorem path_steps {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).1

private theorem path_ecall {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (e : r.stop = .ecall) :
    fetch image (r.toState s) = some (.base .ECALL) :=
  (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).2.2 e

private theorem block_steps {image : Image} {cfg : Config} {start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    {code : List (BitVec 32)} (run : symRunAux cfg code start fuel σ = some r)
    (location : CodeAt image start code) (obl : r.obligs s)
    (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (symRunAux_sound cfg image s _ _ _ _ _ run location ((Oblig.all_iff s _).mp obl)).1

private theorem atPC (pc : Word) (i : Nat) (h : pc.toNat = 0x1000 + 4 * i) (hi : i ≤ 109) :
    CodeAt image pc (compactKeygenCode.drop i) := by
  have len : compactKeygenCode.length = 109 := compactKeygen_len
  change _ ∧ _ ∧ _ ∧ compactKeygenCode.drop i <+: compactKeygenCode.drop _
  rw [h, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private def gp := pin SymState.init .x3 0x3000
private def response := pin SymState.init .x12 0x3200

shrincs_block setup := pathRun {} image 0x1028 20 0x1000 SymState.init
shrincs_block finish := pathRun {} image 0 12 0x1018 SymState.init
shrincs_block treeBranch := symRunAux {} (compactKeygenCode.drop 10) 0x1028 1 SymState.init
shrincs_block left := pathRun {} image 0x1028 8 0x102c SymState.init
shrincs_block right := pathRun {} image 0x1028 8 0x103c SymState.init
shrincs_block merge := pathRun {} image 0 32 0x104c gp
shrincs_block leaf := pathRun {} image 0x10a0 8 0x1090 gp
shrincs_block prf := pathRun {} image 0 16 0x10a0 gp
shrincs_block prfBranch := symRunAux {} (compactKeygenCode.drop 47) 0x10bc 1 SymState.init
shrincs_block padAfter := pathRun {} image 0x10e4 8 0x1118 response
shrincs_block prfAfter := pathRun {} image 0x1120 8 0x10c0 response
shrincs_block chain := pathRun {} image 0x112c 16 0x1120 SymState.init
shrincs_block save := pathRun {} image 0x11b0 12 0x118c gp
shrincs_block finishChains := symRunAux {} (compactKeygenCode.drop 56) 0x10e0 1 SymState.init
shrincs_block oddSeed := pathRun {} image 0x1120 8 0x10d4 SymState.init
shrincs_block compressFull := pathRun {} image 0 16 0x10e4 (pin gp .x10 0x400)
shrincs_block compressPad := pathRun {} image 0 16 0x10e4 (pin gp .x10 0x31f0)
shrincs_block pack := pathRun {} image 0x1114 16 0x10f0 response

shrincs_block chainSetup := pathRun {} image 0x113c 16 0x112c gp
shrincs_block chainRequest := pathRun {} image 0 16 0x113c gp
shrincs_block chainReduce := pathRun {} image 0x1188 16 0x115c response
shrincs_block chainTest := symRunAux {} (compactKeygenCode.drop 98) 0x1188 1 SymState.init

private theorem pack_return (pc : Word) (h : pc.toNat % 4 = 0) :
    pc &&& ~~~1#64 = pc :=
  bv_and_not_one_of_even (by omega)

private theorem ret_step (s : MachineState) (pc : s.pc = 0x1114) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) :=
  Steps.of_ret codeAt_self 69 rfl s (by rw [pc]; decide)

private theorem fixedChainRet (s : MachineState) (pc : s.pc = 0x11b0) :
    Steps image s 1 1 (s.setPC (s.getReg .x8 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x8 0#12)) := by
    rw [CodeAt.fetch_at codeAt_self 108 0x00040067#32 rfl s (by rw [pc]; decide)]; rfl
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend12 0#12 = 0#64 by decide]

private abbrev scratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220),(0x400,0x408),(0x410,0x570),
   (0x3600,0x3608),(0x3610,0x3630),(0x31f0,0x31f8),(0,8)]
private abbrev chainScratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220)]
private abbrev prfScratch : List (Nat × Nat) := [(0,8),(0x3200,0x3220)]

private theorem MemEqOutside.grow {s t : MachineState} {small big : List (Nat × Nat)}
    (h : MemEqOutside small s t) (sub : ∀ e ∈ small, e ∈ big) : MemEqOutside big s t :=
  fun addr hc => h addr (fun e he => hc e (sub e he))

private theorem staticFrame (r : Result) (s : MachineState) (ranges : List (Nat × Nat))
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
      ranges.any (fun e => decide (e.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < e.2))) = true) :
    MemEqOutside ranges s (r.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha neq
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h kv hk)
  have hn : kv.1.base = none := by simpa using hb.1
  obtain ⟨e, he, hpos⟩ := List.any_eq_true.mp hb.2
  have hrange := of_decide_eq_true hpos
  have hout := ha e he
  rw [neq] at hout
  simp only [Addr.eval, hn] at hout
  omega

private theorem hashFrame (s : MachineState) (ans : BitVec 256) (addr : Nat)
    (hd : s.getReg .x12 = BitVec.ofNat 64 addr) (fit : addr + 32 < 2 ^ 64) :
    MemEqOutside [(addr, addr + 32)] s (writeHash s ans) := by
  intro a ha
  have ho := ha (addr, addr + 32) (by simp)
  apply writeHash_getMem_ne s ans a <;> intro heq <;> rw [heq, hd] at ho
  · rw [bv_ofNat_toNat_of_lt (by omega)] at ho; omega
  · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ho; omega
  · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ho; omega
  · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (24#64 : Word).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ho; omega

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (by omega)

-- These request words stay zero throughout the tree traversal. The pad packet's
-- first four payload words share the HASH output buffer and are filled by its PRF.
private def zeros : List Word :=
  [0x3008,0x3020,0x3028,0x3030,0x3038,0x408,0x570,0x578,0x3608,0x3630,0x3638,0x31f8,8,32,40,48,56] ++
    (List.range 42).map (fun i => BitVec.ofNat 64 (0x3220 + 8*i))

private structure Env (s : MachineState) (seed : BitVec 128) : Prop where
  gp : s.getReg .x3 = 0x3000#64
  service : s.getReg .x5 = 0#64
  response : s.getReg .x12 = 0x3200#64
  requestLen : s.getReg .x11 = 64#64
  seed0 : s.getMem 16 = seed.extractLsb' 0 64
  seed1 : s.getMem 24 = seed.extractLsb' 64 64
  clean : ∀ a ∈ zeros, s.getMem a = 0#64

private theorem outsideZeros (a : Word) (ha : a ∈ zeros) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with h | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem Env.keep {s t : MachineState} {seed : BitVec 128} (env : Env s seed)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (dst : t.getReg .x12 = 0x3200#64) (len : t.getReg .x11 = 64#64) (m : MemEqOutside scratch s t) : Env t seed :=
  ⟨g.trans env.gp, svc.trans env.service, dst, len,
    (m 16 (by decide)).trans env.seed0, (m 24 (by decide)).trans env.seed1,
    fun a ha => (m a (outsideZeros a ha)).trans (env.clean a ha)⟩

private theorem gp_entry {s : MachineState} {seed : BitVec 128} {pc : Word}
    (env : Env s seed) (hp : s.pc = pc) : gp.toState s pc = s :=
  pin_entry (entry s hp) env.gp

private theorem wordUlt {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = _
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem ofNat64_ne {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000)
    (ne : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at h
  exact ne h

private theorem wordShl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private abbrev leafHdr (leaf : Nat) : Word := (BitVec.ofNat 64 0x3000) ||| (BitVec.ofNat 64 leaf <<< 16)

private theorem prfHdr (leaf pair : Nat) (hl : leaf < 512) (hp : pair < 11) :
    ((BitVec.ofNat 64 (2 * pair) <<< 27) ||| leafHdr leaf) ||| 1#64 =
      packHdr0 TAG_PRF 0 3 leaf pair 0 0 := by
  have hs : BitVec.ofNat 64 (2 * pair) <<< 27 = BitVec.ofNat 64 pair <<< 28 := by
    rw [wordShl, wordShl, Nat.mul_comm 2 pair, Nat.mul_assoc]; rfl
  rw [hs, BitVec.or_comm _ (leafHdr leaf), BitVec.or_comm _ (1#64 : Word)]
  have h := packHdr0_prfHt 3 leaf pair (by decide) (by omega) (by omega)
  simpa only [leafHdr, BitVec.or_assoc, show (BitVec.ofNat 64 3 <<< 12 : Word) = 0x3000#64 by decide] using h

private theorem chainHdr (leaf ci : Nat) (hl : leaf < 512) (hc : ci < 22) :
    (BitVec.ofNat 64 ci <<< 28) ||| leafHdr leaf =
      packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 := by
  rw [BitVec.or_comm _ (leafHdr leaf)]
  have h := packHdr0_fHt 3 leaf ci (by decide) (by omega) (by omega)
  simpa only [leafHdr, TAG_CIRCUIT, show (BitVec.ofNat 64 3 <<< 12 : Word) = 0x3000#64 by decide] using h

private theorem mergeHdr (idx h : Nat) (hi : idx < 512) (hh : h < 9) :
    (((BitVec.ofNat 64 idx <<< 16) ||| 0x3200#64) ||| (BitVec.ofNat 64 h <<< 28)) =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 idx h 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx <<< 16) 0x3200#64]
  exact packHdr0_hHt3 idx h (by omega) (by omega)

private theorem merkle_hi_zero (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 :=
  merkle_hiBit_zero (inMerkle_merkleNodeOf a)

private def ResponseAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem 0x3200 = a.extractLsb' 0 64 ∧
  s.getMem 0x3208 = a.extractLsb' 64 64 ∧
  s.getMem 0x3210 = a.extractLsb' 128 64 ∧
  s.getMem 0x3218 = a.extractLsb' 192 64

private theorem pureReturn (s : MachineState) (raw : BitVec 256) (pc : s.pc = 0x10f0)
    (dst : s.getReg .x12 = 0x3200#64) (hout : ResponseAt s raw) (div : s.getReg .x31 = 133#64) :
    let t := pack.res.toState s
    let u := t.setPC (t.getReg .x1 &&& ~~~1#64)
    Steps image s 10 13 u ∧
    u.getReg .x14 = nodeLo0 (merkleNodeOf raw) ∧ u.getReg .x15 = nodeLo1 (merkleNodeOf raw) ∧
    u.getReg .x14 = raw.extractLsb' 0 64 ∧ u.getReg .x28 = raw.extractLsb' 64 64 := by
  dsimp only
  have prep : Steps image s 9 12 (pack.res.toState s) :=
    path_steps pack trivial (pin_entry (entry s pc) dst)
  refine ⟨prep.trans (ret_step _ rfl), ?_, ?_, ?_, ?_⟩
  · exact hout.1.trans (merkleNodeOf_parts raw).1.symm
  · change ((s.getMem 0x3208 <<< 8) >>> 8) ||| (rv64_remu (s.getMem 0x3210) (s.getReg .x31) <<< 56) = _
    rw [show s.getMem 0x3208 = _ from hout.2.1, show s.getMem 0x3210 = _ from hout.2.2.1, div]
    exact (merkleNodeOf_parts raw).2.1.symm
  · exact hout.1
  · exact hout.2.1

private theorem houtFromHash (s : MachineState) (ans : BitVec 256) (hd : s.getReg .x12 = 0x3200#64) :
    ResponseAt (writeHash s ans) ans := by
  have h := writeHash_getMem_words s ans
  rw [hd] at h
  exact h

/-! ============================================================================
    SECTION 3: WOTS+C Active Leaf & Pad Leaf Simulation (`0x1090..0x11b0`)
    ============================================================================ -/

private structure LeafFixed (s : MachineState) (seed : BitVec 128) (leaf : Nat) (sp ret : Word) : Prop where
  env : Env s seed
  stack : s.getReg .x2 = sp
  height : s.getReg .x18 = 0#64
  index : s.getReg .x19 = BitVec.ofNat 64 leaf
  ret : s.getReg .x1 = ret
  header : s.getReg .x24 = leafHdr leaf

private theorem LeafFixed.keep {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (h : LeafFixed s seed leaf sp ret)
    (regs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t)
    (mem : MemEqOutside scratch s t) : LeafFixed t seed leaf sp ret :=
  ⟨h.env.keep (regs _ (by decide)) (regs _ (by decide))
    ((regs _ (by decide)).trans h.env.response) ((regs _ (by decide)).trans h.env.requestLen) mem,
    (regs _ (by decide)).trans h.stack, (regs _ (by decide)).trans h.height,
    (regs _ (by decide)).trans h.index, (regs _ (by decide)).trans h.ret,
    (regs _ (by decide)).trans h.header⟩

private abbrev payload (s : MachineState) (i : Nat) : Word × Word :=
  (s.getMem (BitVec.ofNat 64 (0x410+16*i)), s.getMem (BitVec.ofNat 64 (0x418+16*i)))

private abbrev nodeWords (a : Node) : Word × Word := (nodeLo0 a, nodeLo1 a)

private def packedLeafMask (ends : List Node) : Word :=
  (BitVec.ofNat 64 (hiMaskOf ends) <<< 40) ||| 256#64

private theorem orSwap (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc a b c, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem packedLeafMask_append (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafMask ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)) =
      packedLeafMask (ends ++ [e]) := by
  let c := ends.length
  have added : (BitVec.ofNat 64 (hiMaskOf ends)) ||| (BitVec.ofNat 64 (nodeHiBit e) <<< c) =
      BitVec.ofNat 64 (hiMaskOf (ends ++ [e])) :=
    hiMaskOf_or_append ends e (by omega)
  unfold packedLeafMask
  rw [BitVec.shiftLeft_add, ← added, BitVec.shiftLeft_or_distrib]
  exact orSwap _ _ _

private def packedLeafHeader (leaf : Nat) (ends : List Node) : Word :=
  packedLeafMask ends ||| leafHdr leaf

private theorem packedLeafHeader_append (leaf : Nat) (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafHeader leaf ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)) =
      packedLeafHeader leaf (ends ++ [e]) := by
  unfold packedLeafHeader
  rw [orSwap (packedLeafMask ends) (leafHdr leaf) (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)),
    packedLeafMask_append ends e hc]

private structure EndTable (s : MachineState) (leaf : Nat) (ends : List Node) : Prop where
  index : s.getReg .x22 = BitVec.ofNat 64 ends.length
  mask : s.getReg .x25 = packedLeafHeader leaf ends
  words : ∀ i < ends.length, payload s i = nodeWords (ends.getD i 0)

private theorem EndTable.keep {s t : MachineState} {leaf : Nat} {ends : List Node} (h : EndTable s leaf ends)
    (hi : ends.length ≤ 22) (idx : t.getReg .x22 = s.getReg .x22) (mask : t.getReg .x25 = s.getReg .x25)
    (mem : ∀ a : Word, 0x410 ≤ a.toNat → a.toNat < 0x570 → t.getMem a = s.getMem a) :
    EndTable t leaf ends := by
  refine ⟨idx.trans h.index, mask.trans h.mask, fun i hlt => ?_⟩
  suffices payload t i = payload s i by rw [this, h.words i hlt]
  refine Prod.ext (mem _ ?_ ?_) (mem _ ?_ ?_) <;>
    rw [bv_ofNat_toNat_small (by omega)] <;> omega

private theorem staticTable {s t : MachineState} (mem : MemEqOutside prfScratch s t)
    (a : Word) (lo : 0x410 ≤ a.toNat) (hi : a.toNat < 0x570) : t.getMem a = s.getMem a := by
  apply mem
  intro e he
  simp only [prfScratch, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> dsimp only <;> omega

private def PrfCall (s : MachineState) : MachineState := prf.res.toState s

private theorem PrfPrefix_steps {s : MachineState} {seed leaf pair sp ret}
    (fixedRegs : LeafFixed s seed leaf sp ret)
    (counter : s.getReg .x22 = BitVec.ofNat 64 (2 * pair)) (pc : s.pc = 0x10a0)
    (hl : leaf < 512) (hp : pair < 11) :
    let call := PrfCall s
    Steps image s 6 6 call ∧ fetch image call = some (.base .ECALL) ∧
    call.getReg .x5 = 0#64 ∧ hashArgumentsValid call = true ∧
    hashInput call = wirePrfHt 3 0 leaf pair seed ∧
    call.getReg .x12 = 0x3200#64 ∧ MemEqOutside [(0,8)] s call := by
  dsimp only
  let call := PrfCall s
  have pre : Steps image s 6 6 call := path_steps prf trivial (gp_entry fixedRegs.env pc)
  have frame := staticFrame prf.res s [(0,8)] (by decide)
  have dest : call.getReg .x12 = 0x3200#64 := fixedRegs.env.response
  have len : call.getReg .x11 = 64#64 := fixedRegs.env.requestLen
  have packet : hashInput call = wirePrfHt 3 0 leaf pair seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery call 0 1 (by decide) _ rfl len (by decide) (by decide)
    intro j hj
    have hh : call.getMem 0 = packHdr0 TAG_PRF 0 3 leaf pair 0 0 := by
      change ((s.getReg .x22 <<< 27) ||| s.getReg .x24) ||| 1#64 = _
      rw [counter, fixedRegs.header]
      exact prfHdr _ _ hl hp
    have zeroWord (j : Word) (hj : j ∈ zeros) (ne : j ≠ 0) : call.getMem j = 0#64 := by
      change (if j = 0 then _ else _) = _
      rw [if_neg ne]
      exact fixedRegs.env.clean j hj
    interval_cases j
    · exact hh
    · exact zeroWord _ (by decide) (by decide)
    · exact fixedRegs.env.seed0
    · exact fixedRegs.env.seed1
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
  exact ⟨pre, path_ecall prf trivial rfl, fixedRegs.env.service,
    hashArgumentsValid_of call 0 0x3200 1 rfl len dest (by decide) (by decide) (by decide) (by decide) (by decide),
    packet, dest, frame⟩

private theorem prfChoose {s : MachineState} {leaf : Nat}
    (pc : s.pc = 0x10bc) (idx : s.getReg .x19 = BitVec.ofNat 64 leaf)
    (bound : s.getReg .x6 = 416#64) (hl : leaf < 512) :
    let t := prfBranch.res.toState s
    Steps image s 1 1 t ∧ t.pc = (if leaf < 416 then 0x10c0 else 0x1118) := by
  dsimp only
  refine ⟨block_steps prfBranch (atPC _ 47 rfl (by decide)) trivial (entry s pc), ?_⟩
  change (if !(BitVec.ult (s.getReg .x19) (s.getReg .x6)) then 0x1118 else 0x10c0) = _
  rw [idx, bound]
  rw [wordUlt (a := leaf) (b := 416) (by omega) (by decide)]
  by_cases h : leaf < 416 <;> simp [h]

private theorem prfActive {s : MachineState} {seed leaf pair sp ret ends}
    (lk : LeafFixed s seed leaf sp ret) (table : EndTable s leaf ends) (size : ends.length = 2*pair)
    (pc : s.pc = 0x10a0) (hl : leaf < 416) (hp : pair < 11) :
    Run s (hQuery (wirePrfHt 3 0 leaf pair seed)) 15 144
      (fun t ans =>
        t.pc = 0x1120 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf ends ∧
        nodeWords (seedNode (ans.extractLsb' 0 128)) = (t.getReg .x14,t.getReg .x15) ∧
        nodeWords (seedNode (ans.extractLsb' 128 128)) = (t.getReg .x20,t.getReg .x21) ∧
        MemEqOutside scratch s t ∧ t.getReg .x8 = 0x10d4) := by
  have hp0 := PrfPrefix_steps lk (by rw [table.index, size]) pc (by omega) hp
  obtain ⟨lead, fetchCall, service, valid, packet, dst, frame⟩ := hp0
  let call := PrfCall s
  let q := wirePrfHt 3 0 leaf pair seed
  have hq : q.blocks = 1 := rfl
  rw [← bind_pure (hQuery q)]
  refine (Run.pre lead ((Run.hash fetchCall service valid packet).bind
    (k' := 6) (c' := 6) (fun u ans eq => ?_))).weaken
    (by decide) (by rw [hq]; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  let v := prfBranch.res.toState u
  let t := prfAfter.res.toState v
  obtain ⟨pick, picked⟩ := prfChoose (s := u) rfl lk.index rfl (by omega)
  have read : Steps image v 5 5 t :=
    path_steps prfAfter trivial (pin_entry (entry _ (picked.trans (if_pos hl))) dst)
  have after : Steps image u 6 6 t := pick.trans read
  have hmem : MemEqOutside prfScratch s t := by
    have f1 := MemEqOutside.grow frame (big := prfScratch) (by decide)
    have f2 := MemEqOutside.grow (hashFrame call ans 0x3200 dst (by decide)) (big := prfScratch) (by decide)
    exact (f1.trans f2).trans (staticFrame _ _ _ (by decide))
  have mem := MemEqOutside.grow hmem (big := scratch) (by decide)
  let changes : List Reg := [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
    .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31]
  have reqRegs : RegsPreserved (.x3 :: changes) s call := SymState.regsPreserved rfl s _
  have brRegs : RegsPreserved changes u v := SymState.regsPreserved rfl u _
  have afterRegs : RegsPreserved (.x12 :: changes) v t := SymState.regsPreserved rfl v _
  have reg : RegsPreserved changes s t := by
    intro r hr
    by_cases g : r = .x3
    · subst r
      exact lk.env.gp.symm
    · by_cases d : r = .x12
      · subst r
        exact lk.env.response.symm
      · have hreq : r ∉ .x3 :: changes := by simp [g, hr]
        have hafter : r ∉ .x12 :: changes := by simp [d, hr]
        exact (afterRegs r hafter).trans ((brRegs r hr).trans
          ((writeHash_getReg call ans r).trans (reqRegs r hreq)))
  have hw := writeHash_getMem_words call ans
  rw [dst] at hw
  obtain ⟨s00, s01, _⟩ := seedNode_extract256_lo ans
  obtain ⟨s10, s11, _⟩ := seedNode_extract256_hi ans
  refine (Run.done ans after).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨rfl, lk.keep reg mem, table.keep (by omega) rfl rfl (staticTable hmem), ?_, ?_, mem, rfl⟩
  · exact Prod.ext (s00.trans hw.1.symm) (s01.trans hw.2.1.symm)
  · exact Prod.ext (s10.trans hw.2.2.1.symm) (s11.trans hw.2.2.2.symm)

private theorem slot_addr (base c : Nat) :
    (BitVec.ofNat 64 c <<< 4) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16*c) := by
  rw [wordShl, bv_ofNat_add]
  congr 1
  omega

private theorem slot_ne (base j c : Nat) (hj : j < 22) (hc : c < 22) (hb : base ≤ 0x418)
    (diff : j ≠ c) :
    (BitVec.ofNat 64 (base + 16*j) : Word) ≠ BitVec.ofNat 64 (base+16*c) :=
  ofNat64_ne (by omega) (by omega) (by omega)

private theorem seed_hi (w : BitVec 128) : nodeHiBit (seedNode w) = 0 :=
  (seedNode_parts w).2.2

private theorem table_append {s t : MachineState} {leaf : Nat} {ends : List Node} (e : Node)
    (ht : EndTable s leaf ends) (hc : ends.length < 22)
    (idx : t.getReg .x22 = BitVec.ofNat 64 (ends.length + 1))
    (mask : t.getReg .x25 = packedLeafHeader leaf (ends ++ [e]))
    (mem : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (0x418 + 16*ends.length) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410+16*ends.length) then nodeLo0 e else s.getMem a) :
    EndTable t leaf (ends ++ [e]) := by
  refine ⟨by simpa using idx, mask, ?_⟩
  intro j hj
  have bound : j ≤ ends.length := by simp only [List.length_append, List.length_singleton] at hj; omega
  by_cases same : j = ends.length
  · subst j
    have ne : (BitVec.ofNat 64 (0x410 + 16*ends.length) : Word) ≠
        BitVec.ofNat 64 (0x418+16*ends.length) := ofNat64_ne (by omega) (by omega) (by omega)
    have hd : (ends ++ [e]).getD ends.length 0 = e := by
      simp [List.getD, List.getElem?_append]
    change (t.getMem _, t.getMem _) = nodeWords _
    rw [mem, mem, if_neg ne, if_pos rfl, if_pos rfl, hd]
  · have hjlt : j < ends.length := by omega
    have hd : (ends ++ [e]).getD j 0 = ends.getD j 0 := by
      simp [List.getD, List.getElem?_append, hjlt]
    rw [hd, ← ht.words j hjlt]
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [mem, if_neg (ofNat64_ne (by omega) (by omega) (by omega)),
        if_neg (slot_ne _ _ _ (by omega) hc (by decide) same)]
    · change t.getMem _ = s.getMem _
      rw [mem, if_neg (slot_ne _ _ _ (by omega) hc (by decide) same),
        if_neg (ofNat64_ne (by omega) (by omega) (by omega))]

private def chainClob : List Reg :=
  [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x28,.x29,.x30,.x31]

-- Round zero uses divisor 139 (`HI_1`). All later rounds use 133 (`HI_A`).
private structure ChainReady (s : MachineState) (seed : BitVec 128)
    (leaf ci k : Nat) (nd : Node) (ret : Word) : Prop where
  env : Env s seed
  link : s.getReg .x8 = ret
  source : s.getReg .x10 = 0x3000#64
  lo : s.getReg .x14 = nodeLo0 nd
  hi : s.getReg .x15 = nodeLo1 nd
  bit : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)
  hdr : s.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0
  step : s.getReg .x29 = BitVec.ofNat 64 k
  limit : s.getReg .x30 = 42#64
  divisor : s.getReg .x31 = if k = 0 then 139#64 else 133#64

private theorem fixedChainStep {s : MachineState} {seed leaf ci k nd ret}
    (pc : s.pc = 0x113c) (ok : ChainReady s seed leaf ci k nd ret)
    (_hl : leaf < 416) (_hc : ci < 22) (hk : k < 42) :
    Run s (hQuery (wireF 3 0 leaf ci k nd)) 20 152
      (fun t a => t.pc = (if k+1 = 42 then 0x118c else 0x113c) ∧
        ChainReady t seed leaf ci (k+1) (chainRed k a) ret ∧
        RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t) := by
  let call := chainRequest.res.toState s
  have pre : Steps image s 7 7 call := path_steps chainRequest trivial (gp_entry ok.env pc)
  have fetchCall := path_ecall chainRequest (s := s) trivial rfl
  have h10 : call.getReg .x10 = 0x3000#64 := ok.source
  have h11 : call.getReg .x11 = 64#64 := ok.env.requestLen
  have h12 : call.getReg .x12 = 0x3200#64 := ok.env.response
  have service : call.getReg .x5 = 0#64 := ok.env.service
  have valid := hashArgumentsValid_of call 0x3000 0x3200 1 h10 h11 h12
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have before := staticFrame chainRequest.res s chainScratch (by decide)
  have packet : hashInput call = wireF 3 0 leaf ci k nd := by
    unfold wireF wireCircuit
    apply hashInput_eq_mkQuery call 0x3000 1 (by decide) _ h10 h11 (by decide) (by decide)
    intro j hj
    interval_cases j
    · change ((s.getReg .x29 <<< 33) ||| s.getReg .x28) ||| (s.getReg .x16 <<< 40) = _
      rw [ok.step, ok.hdr, ok.bit, BitVec.or_comm _ (packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0)]
      rw [packHdr0_or_step KIND_F_HT 3 leaf ci k (by omega), hiMaskOf_singleton,
        packHdr0_or_hiMask KIND_F_HT 3 leaf ci k (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))]
      rfl
    · exact (before 0x3008 (by decide)).trans (ok.env.clean 0x3008 (by decide))
    · exact ok.lo
    · exact ok.hi
    · exact (before 0x3020 (by decide)).trans (ok.env.clean 0x3020 (by decide))
    · exact (before 0x3028 (by decide)).trans (ok.env.clean 0x3028 (by decide))
    · exact (before 0x3030 (by decide)).trans (ok.env.clean 0x3030 (by decide))
    · exact (before 0x3038 (by decide)).trans (ok.env.clean 0x3038 (by decide))
  rw [← bind_pure (hQuery (wireF 3 0 leaf ci k nd))]
  refine Run.pre pre (((Run.hash fetchCall service valid packet).bind (k' := 12) (c' := 15)) ?_)
  intro u a he
  subst u
  let u := writeHash call a
  let v := chainReduce.res.toState u
  let t := chainTest.res.toState v
  have dec : Steps image u 11 14 v := path_steps chainReduce trivial (pin_entry (entry _ rfl) h12)
  have br : Steps image v 1 1 t :=
    block_steps chainTest (atPC _ 98 rfl (by decide)) trivial (entry v rfl)
  have ct : v.getReg .x29 = BitVec.ofNat 64 (k+1) := by
    change s.getReg .x29 + 1#64 = _
    rw [ok.step, bv_ofNat_add]
  have nextPC : t.pc = (if k+1 = 42 then 0x118c else 0x113c) := by
    change (if (v.getReg .x29 != v.getReg .x30) then 0x113c else 0x118c) = _
    rw [ct, show v.getReg .x30 = 42#64 from ok.limit]
    by_cases h : k+1 = 42
    · simp [h]
    · have ne := ofNat64_ne (by omega : k+1 < 0x10000000) (by decide : 42 < 0x10000000) h
      simp only [if_neg h, bne_iff_ne.mpr ne, if_true]
  have hw := writeHash_getMem_words call a
  rw [h12] at hw
  have value : t.getReg .x14 = nodeLo0 (chainRed k a) ∧
      t.getReg .x15 = nodeLo1 (chainRed k a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainRed k a)) := by
    change u.getMem 0x3200 = _ ∧
      (((u.getMem 0x3208 <<< 7) >>> 7) ||| (rv64_remu (u.getMem 0x3210) (s.getReg .x31) <<< 57)) = _ ∧
      (rv64_remu (u.getMem 0x3210) (s.getReg .x31) >>> 7) = _
    rw [show u.getMem 0x3200 = _ from hw.1, show u.getMem 0x3208 = _ from hw.2.1,
      show u.getMem 0x3210 = _ from hw.2.2.1, ok.divisor]
    unfold chainRed
    split
    · obtain ⟨lo, hi, bit⟩ := step1NodeOf_parts a
      exact ⟨lo.symm, hi.symm, bit.symm⟩
    · obtain ⟨lo, hi, bit⟩ := chainNodeOf_parts a
      exact ⟨lo.symm, hi.symm, bit.symm⟩
  have mem : MemEqOutside chainScratch s t :=
    before.trans (MemEqOutside.grow (hashFrame call a 0x3200 h12 (by decide)) (by decide))
  have reqRegs : RegsPreserved (.x3 :: chainClob) s call := SymState.regsPreserved rfl s _
  have redRegs : RegsPreserved (.x12 :: chainClob) u v := SymState.regsPreserved rfl u _
  have testRegs : RegsPreserved chainClob v t := SymState.regsPreserved rfl v _
  have regs : RegsPreserved chainClob s t := by
    intro r hr
    by_cases g : r = .x3
    · subst r
      exact ok.env.gp.symm
    · by_cases d : r = .x12
      · subst r
        exact ok.env.response.symm
      · have hreq : r ∉ .x3 :: chainClob := by simp [g, hr]
        have hred : r ∉ .x12 :: chainClob := by simp [d, hr]
        exact (testRegs r hr).trans ((redRegs r hred).trans
          ((writeHash_getReg call a r).trans (reqRegs r hreq)))
  have env : Env t seed := ok.env.keep (regs _ (by decide)) (regs _ (by decide))
    rfl ((regs _ (by decide)).trans ok.env.requestLen) (MemEqOutside.grow mem (by decide))
  refine (Run.done a (dec.trans br)).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨nextPC, ⟨env, ok.link, ok.source, value.1,
    value.2.1, value.2.2, ok.hdr, ct, ok.limit, (if_neg (show k+1 ≠ 0 by omega)).symm⟩, regs, mem⟩

private def ChainPost (s t : MachineState) (ret : Word) (e : Node) : Prop :=
  t.pc = ret ∧ (t.getReg .x14,t.getReg .x15) = nodeWords e ∧
    t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
    RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t ∧ t.getReg .x31 = 133#64

private theorem fixedChainLoop (seed : BitVec 128) (leaf ci : Nat) (ret : Word)
    (hl : leaf < 416) (hc : ci < 22) :
    ∀ (n k : Nat) (nd : Node) (s : MachineState), k+n = 42 →
      s.pc = (if n = 0 then 0x118c else 0x113c) → ChainReady s seed leaf ci k nd ret →
      Run s (htChainM 3 0 leaf ci k n nd) (20*n+1) (152*n+1)
        (fun t e => ChainPost s t 0x118c e) := by
  intro n
  induction n with
  | zero =>
    intro k nd s total pc ok
    simp only [htChainM]
    refine (Run.done nd (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t e ⟨ht, he⟩
    subst t
    subst e
    have div : s.getReg .x31 = 133#64 :=
      ok.divisor.trans (if_neg (show k ≠ 0 by omega))
    exact ⟨pc,
      Prod.ext ok.lo ok.hi, ok.bit, fun _ _ => rfl, fun _ _ => rfl, div⟩
  | succ n ih =>
    intro k nd s total pc ok
    have hk : k < 42 := by omega
    simp only [htChainM]
    refine ((fixedChainStep pc ok hl hc hk).bind (k' := 20*n+1) (c' := 152*n+1)
      (fun t a post => ?_)).weaken (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨hpc, ready, regs, mem⟩ := post
    have remain : k+1+n = 42 := by omega
    have next : t.pc = (if n = 0 then 0x118c else 0x113c) := by
      simp only [hpc, show (k+1 = 42) ↔ (n = 0) by omega]
    exact (ih (k+1) (chainRed k a) t remain next ready).weaken le_rfl le_rfl
      (fun _ _ h => by
        obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
        exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p),
          mem.trans frame, divisor⟩)

private theorem runFixedChain {s : MachineState} {seed leaf ci ret}
    (pc : s.pc = 0x112c) (env : Env s seed) (hl : leaf < 416) (hc : ci < 22)
    (link : s.getReg .x8 = ret)
    (hdr : s.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0) (nd : Node)
    (lo : s.getReg .x14 = nodeLo0 nd) (hi : s.getReg .x15 = nodeLo1 nd)
    (bit : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    Run s (htChainM 3 0 leaf ci 0 42 nd) 1106 6650 (fun t e => ChainPost s t 0x118c e) := by
  let t := chainSetup.res.toState s
  have pre : Steps image s 4 4 t := path_steps chainSetup trivial (gp_entry env pc)
  have regs : RegsPreserved chainClob s t := by
    intro r hr
    cases r <;> first | rfl | exact env.gp.symm | (exfalso; exact hr (by decide))
  have ready : ChainReady t seed leaf ci 0 nd ret :=
    ⟨env.keep (regs _ (by decide)) (regs _ (by decide)) env.response env.requestLen (fun _ _ => rfl), link,
      rfl, lo, hi, bit, hdr, rfl, rfl, rfl⟩
  have run := fixedChainLoop seed leaf ci ret hl hc 42 0 nd t rfl rfl ready
  exact (Run.pre pre run).weaken (by decide) (by decide) (fun _ _ h => by
    obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
    exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p), frame, divisor⟩)

private theorem runOneChain {s : MachineState} {seed leaf sp ret ends next}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends)
    (pc : s.pc = 0x1120) (hl : leaf < 416) (hc : ends.length < 22) (w : BitVec 128)
    (link : s.getReg .x8 = next) (aligned : next.toNat % 4 = 0)
    (seedRegs : (s.getReg .x14,s.getReg .x15) = nodeWords (seedNode w)) :
    Run s (htChainM 3 0 leaf ends.length 0 42 (seedNode w)) 1122 6671
      (fun t e => t.pc = next ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf (ends ++ [e]) ∧
        t.getReg .x6 = 22#64 ∧ t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧
        MemEqOutside scratch s t ∧ t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 133#64) := by
  let c := ends.length
  let call := chain.res.toState s
  have pre : Steps image s 3 3 call := path_steps chain trivial (entry s pc)
  have env : Env call seed := lk.env.keep rfl rfl lk.env.response lk.env.requestLen (fun _ _ => rfl)
  have header : call.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf c 0 0 := by
    change (s.getReg .x22 <<< 28) ||| s.getReg .x24 = _
    rw [tab.index, lk.header]
    exact chainHdr leaf c (by omega) hc
  have fixedRun := runFixedChain (s := call) (ret := next) rfl env hl hc
    link header (seedNode w) (congrArg Prod.fst seedRegs) (congrArg Prod.snd seedRegs)
    (by rw [seed_hi]; rfl)
  have run : Run call (htChainM 3 0 leaf c 0 42 (seedNode w)) 1106 6650
      (fun u e => u.pc = 0x118c ∧ (u.getReg .x14,u.getReg .x15) = nodeWords e ∧
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧ RegsPreserved (.x17 :: chainClob) s u ∧
        MemEqOutside chainScratch s u ∧ u.getReg .x31 = 133#64) := by
    refine fixedRun.weaken le_rfl le_rfl ?_
    rintro u e ⟨hpc, words, bit, regs, mem, div⟩
    refine ⟨hpc, words, bit, ?_, mem, div⟩
    intro r hr
    rw [regs r (fun h => hr (by simp [h]))]
    cases r <;> first | rfl | (exfalso; exact hr (by decide))
  rw [← bind_pure (htChainM 3 0 leaf c 0 42 (seedNode w))]
  refine (Run.pre pre (run.bind (k' := 10) (c' := 10) fun u e h => ?_)).weaken (by decide) (by decide) (fun _ _ h => h)
  obtain ⟨upc, elo, ebit, regs, hm, div⟩ := h
  let t := save.res.toState u
  have reg : u.getReg .x22 = BitVec.ofNat 64 c := (regs _ (by decide)).trans tab.index
  have lo : (u.getReg .x22 <<< 4) + 0x410 = BitVec.ofNat 64 (0x410+16*c) := by
    rw [reg]; exact slot_addr _ _
  have hi : (u.getReg .x22 <<< 4) + 0x418 = BitVec.ofNat 64 (0x418+16*c) := by
    rw [reg]; exact slot_addr _ _
  have valid : save.res.obligs u := by
    change accessValid ((u.getReg .x22 <<< 4) + 0x418) 8 = true ∧
      accessValid ((u.getReg .x22 <<< 4) + 0x410) 8 = true
    rw [hi, lo]
    constructor <;> (apply accessValid_of_nat _ 8 <;> rw [bv_ofNat_toNat_small (by omega)] <;>
      have hm : MEMORY_BYTES = 16777216 := rfl <;> omega)
  have st : Steps image u 9 9 t :=
    path_steps save valid (pin_entry (entry _ upc) ((regs _ (by decide)).trans lk.env.gp))
  have write (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (0x418+16*c) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410+16*c) then nodeLo0 e else u.getMem a := by
    change (if a = (u.getReg .x22 <<< 4) + 0x418 then u.getReg .x15
      else if a = (u.getReg .x22 <<< 4) + 0x410 then u.getReg .x14 else u.getMem a) = _
    have eLo : u.getReg .x14 = nodeLo0 e := congrArg Prod.fst elo
    have eHi : u.getReg .x15 = nodeLo1 e := congrArg Prod.snd elo
    rw [lo, hi, eLo, eHi]
  have frame : MemEqOutside scratch s t := by
    intro a ha
    have outside := ha (0x410,0x570) (by decide)
    rw [write, if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at outside; omega),
      if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at outside; omega)]
    exact hm a (fun x hx => ha x (by
      simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide))
  have savedRegs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := by
    intro r hr
    have eq := regs r (fun h => hr (by
      simp only [chainClob, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    cases r <;> first | exact eq | exact lk.env.gp.symm | exact lk.env.response.symm | (exfalso; exact hr (by decide))
  have ix : t.getReg .x22 = BitVec.ofNat 64 (c + 1) := by
    change u.getReg .x22 + BitVec.ofNat 64 1 = _
    rw [reg,bv_ofNat_add]
  have mask : t.getReg .x25 = packedLeafHeader leaf (ends ++ [e]) := by
    change u.getReg .x25 ||| BinOp.eval .sll (u.getReg .x16) (u.getReg .x22 + 40#64) = _
    have shift : (u.getReg .x22 + 40#64).toNat % 64 = c + 40 := by
      rw [reg, bv_ofNat_add, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : c+40 < 64)]
    simp only [BinOp.eval, shift, ebit, show u.getReg .x25 = _ from (regs _ (by decide)).trans tab.mask]
    exact packedLeafHeader_append leaf ends e hc
  have oldTable : EndTable u leaf ends :=
    tab.keep (by omega) (regs _ (by decide)) (regs _ (by decide)) (fun addr lower upper =>
      hm addr (fun x hx => by
        simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega))
  have linkAtReturn : t.getReg .x8 = next := (regs _ (by decide)).trans link
  refine (Run.done e (st.trans (fixedChainRet t rfl))).weaken le_rfl le_rfl ?_
  rintro z result ⟨rfl, eq⟩
  subst result
  refine ⟨?_, lk.keep savedRegs frame, table_append e oldTable hc ix mask write, rfl,
    show u.getReg .x20 = _ from regs _ (by decide),
    show u.getReg .x21 = _ from regs _ (by decide), frame, rfl, div⟩
  change t.getReg .x8 &&& ~~~1#64 = next
  rw [linkAtReturn, pack_return next aligned]

private theorem openOdd {s : MachineState} {seed leaf sp ret ends : _}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (pc : s.pc = 0x10d4)
    (c : ends.length < 22) (ans : BitVec 256)
    (seedRegs : (s.getReg .x20,s.getReg .x21) = nodeWords (seedNode (ans.extractLsb' 128 128))) :
    let t := oddSeed.res.toState s
    Steps image s 3 3 t ∧ t.pc = 0x1120 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf ends ∧
      (t.getReg .x14,t.getReg .x15) = nodeWords (seedNode (ans.extractLsb' 128 128)) ∧
      MemEqOutside scratch s t ∧ t.getReg .x8 = 0x10e0 := by
  dsimp only
  let t := oddSeed.res.toState s
  have prep : Steps image s 3 3 t := path_steps oddSeed trivial (entry s pc)
  have hm : MemEqOutside scratch s t := fun _ _ => rfl
  have regs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := SymState.regsPreserved rfl s _
  exact ⟨prep, rfl, lk.keep regs hm, tab.keep (by omega) rfl rfl (fun _ _ _ => rfl), seedRegs, hm, rfl⟩

private theorem closePair {s : MachineState} {seed leaf sp ret ends : _}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (pc : s.pc = 0x10e0)
    (limit : s.getReg .x6 = 22#64) (c : ends.length ≤ 22) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if ends.length = 22 then 0x10e4 else 0x10a0) ∧ LeafFixed t seed leaf sp ret ∧
      EndTable t leaf ends ∧ MemEqOutside scratch s t ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x31 = s.getReg .x31 := by
  let t := finishChains.res.toState s
  have step : Steps image s 1 1 t :=
    block_steps finishChains (atPC _ 56 rfl (by decide)) trivial (entry s pc)
  have next : t.pc = (if ends.length = 22 then 0x10e4 else 0x10a0) := by
    change (if s.getReg .x22 != s.getReg .x6 then (0x10a0 : Word) else 0x10e4) = _
    rw [tab.index, limit]
    by_cases h : ends.length = 22
    · simp [h]
    · have ne := ofNat64_ne (a := ends.length) (b := 22) (by omega) (by decide) h
      simp only [bne_iff_ne.mpr ne, if_true, if_neg h]
  have regs : RegsPreserved [] s t := SymState.regsPreserved rfl s _
  exact ⟨t, step, next, lk.keep (fun r _ => regs r (List.not_mem_nil)) (fun _ _ => rfl),
    tab.keep c rfl rfl (fun _ _ _ => rfl), fun _ _ => rfl, rfl, rfl⟩

private theorem pairLoop (seed : BitVec 128) (leaf : Nat) (sp ret : Word) (hl : leaf < 416) :
    ∀ rem pair (ends : List Node) (s : MachineState), pair + rem = 11 → ends.length = 2*pair →
      s.pc = (if rem = 0 then 0x10e4 else 0x10a0) → (rem = 0 → s.getReg .x10 = 0x400#64 ∧ s.getReg .x31 = 133#64) →
      LeafFixed s seed leaf sp ret → EndTable s leaf ends →
      Run s (htLeafPairsM seed 3 0 leaf 11 none rem ends.reverse [])
        (2400*rem) (14000*rem)
        (fun t res => t.pc = 0x10e4 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf res.1 ∧
          res.1.length = 22 ∧ res.2 = [] ∧ MemEqOutside scratch s t ∧ t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 133#64) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends s hpair hlen hpc src lk tab
    simp only [htLeafPairsM, List.reverse_reverse, List.reverse_nil]
    refine (Run.done (ends, []) (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t result ⟨heq, ansEq⟩
    subst t
    subst result
    exact ⟨hpc,lk,tab,by change ends.length = 22; omega,rfl,MemEqOutside.refl _ s,src rfl⟩
  | succ rem ih =>
    intro pair ends s hpair hlen hpc src lk tab
    have hpEq : 11 - (rem + 1) = pair := by omega
    have bound0 : 2 * pair < 22 := by omega
    have bound1 : 2 * pair + 1 < 22 := by omega
    rw [htLeafPairsM]
    simp only [hpEq, show htL 3 = 22 from rfl, bound0, bound1, ↓reduceIte, htLeafOneChainM,
      show htW 3 - 1 = 42 from rfl, bind_assoc, pure_bind]
    have lead := prfActive lk tab hlen (by simpa using hpc) hl (by omega)
    refine (lead.bind (k' := 2385 + 2400*rem) (c' := 13856 + 14000*rem) fun a ans ha => ?_).weaken
      (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨apc,alk,atab,alo,ahi,amem,alink⟩ := ha
    have first := runOneChain alk atab apc hl (by omega) (ans.extractLsb' 0 128) alink (by decide) alo.symm
    rw [hlen] at first
    refine (first.bind (k' := 1263 + 2400*rem) (c' := 7185 + 14000*rem) fun b even hb => ?_).weaken
      (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨bpc,blk,btab,_,b0,b1,bmem,_,_⟩ := hb
    let ends1 := ends ++ [even]
    have len1 : ends1.length = 2*pair+1 := by simp [ends1,hlen]
    have bo : (b.getReg .x20,b.getReg .x21) = nodeWords (seedNode (ans.extractLsb' 128 128)) := by
      rw [b0,b1,ahi]
    obtain ⟨openPath, opc, olk, otab, oseed, omem, olink⟩ :=
      openOdd (ends := ends1) blk btab bpc (by omega) ans bo
    have second := runOneChain (ends := ends1) olk otab opc hl (by omega) (ans.extractLsb' 128 128) olink (by decide) oseed
    rw [len1] at second
    have chain2 := second.pre openPath
    refine (chain2.bind (k' := 135 + 2400*rem) (c' := 508 + 14000*rem) fun d odd hd => ?_).weaken
      (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨dpc,dlk,dtab,dlim,_,_,dmem,dsrc,ddiv⟩ := hd
    let ends2 := ends1 ++ [odd]
    have len2 : ends2.length = 2*(pair+1) := by simp [ends2,len1]; omega
    obtain ⟨last, lastPath, lpc, llk, ltab, lmem, lsrc, ldiv⟩ :=
      closePair (ends := ends2) dlk dtab dpc dlim (by omega)
    have lpc' : last.pc = if rem = 0 then 0x10e4 else 0x10a0 := by
      simpa only [show ends2.length = 22 ↔ rem = 0 by omega] using lpc
    have after := ih (pair+1) ends2 last (by omega) len2 lpc' (fun _ => ⟨lsrc.trans dsrc, ldiv.trans ddiv⟩) llk ltab
    have reorder : ends2.reverse = odd :: even :: ends.reverse := by simp [ends2, ends1]
    rw [reorder] at after
    refine (after.pre lastPath).weaken (by omega) (by omega) ?_
    intro z result hz
    obtain ⟨zpc, zfixed, ztable, zlen, saved, zframe, zsrc, zdiv⟩ := hz
    exact ⟨zpc, zfixed, ztable, zlen, saved,
      amem.trans (bmem.trans (omem.trans (dmem.trans (lmem.trans zframe)))), zsrc, zdiv⟩

private theorem leafPacketHeader (leaf : Nat) (ends : List Node) (hl : leaf < 512)
    (len : ends.length ≤ 22) :
    packedLeafHeader leaf ends =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
  have hhi : hiMaskOf ends < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow ends) (Nat.pow_le_pow_right (by decide) (by omega))
  have hw := packHdr0_wotsLeaf 3 leaf (hiMaskOf ends) (by decide) (by omega) hhi
  rw [← hw]
  let bits : Word := BitVec.ofNat 64 (hiMaskOf ends) <<< 40
  let loc : Word := BitVec.ofNat 64 leaf <<< 16
  change (bits ||| 256#64) ||| (0x3000#64 ||| loc) = ((256#64 ||| (BitVec.ofNat 64 3 <<< 12)) ||| loc) ||| bits
  rw [show (BitVec.ofNat 64 3 <<< 12 : Word) = 0x3000#64 by decide]
  rw [BitVec.or_comm bits 256#64, orSwap 256#64 bits (0x3000#64 ||| loc),
    ← BitVec.or_assoc 256#64 0x3000#64 loc]

-- The traversal enters a subtree at its first leaf and retains the index of
-- its last leaf on return. Only the transition to a right child advances it.
private def firstLeafIndex (h b : Nat) : Nat := b * 2^h

private def lastLeafIndex (h b : Nat) : Nat := (b+1) * 2^h - 1

private structure TreePost (s t : MachineState) (seed : BitVec 128) (h b : Nat)
    (sp ret : Word) (raw : BitVec 256) : Prop where
  pc : t.pc = ret
  env : Env t seed
  stack : t.getReg .x2 = sp
  height : t.getReg .x18 = BitVec.ofNat 64 h
  index : t.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h b)
  lo : t.getReg .x14 = nodeLo0 (merkleNodeOf raw)
  hi : t.getReg .x15 = nodeLo1 (merkleNodeOf raw)
  raw0 : t.getReg .x14 = raw.extractLsb' 0 64
  raw1 : t.getReg .x28 = raw.extractLsb' 64 64
  divisor : t.getReg .x31 = 133#64
  frame : ∀ a : Word, sp.toNat ≤ a.toNat → t.getMem a = s.getMem a

private theorem scratch_below (sp : Word) (hsp : 0x4000 ≤ sp.toNat) (a : Word) (ha : sp.toNat ≤ a.toNat) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  intro e he
  have bound : ∀ e ∈ scratch, e.2 ≤ 0x4000 := by decide
  exact Or.inr ((bound e he).trans (hsp.trans ha))

private theorem leafFinish {s t : MachineState} {seed leaf sp ret}
    (lk : LeafFixed s seed leaf sp ret) (retAl : ret.toNat % 4 = 0)
    (hsp : 0x4000 ≤ sp.toNat) (hp : t.pc = 0x10f0)
    (dst : t.getReg .x12 = 0x3200#64) (raw : BitVec 256) (hout : ResponseAt t raw)
    (div : t.getReg .x31 = 133#64)
    (mem : MemEqOutside scratch s t)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (st : t.getReg .x2 = s.getReg .x2) (height : t.getReg .x18 = s.getReg .x18)
    (index : t.getReg .x19 = s.getReg .x19) (link : t.getReg .x1 = s.getReg .x1) :
    Run t (pure raw) 11 14 (fun u r => TreePost s u seed 0 leaf sp ret r) := by
  obtain ⟨step, lo, hi, raw0, raw1⟩ := pureReturn t raw hp dst hout div
  refine (Run.done raw step).weaken (by decide) (by decide) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have last : t.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex 0 leaf) := by
    simpa [lastLeafIndex] using index.trans lk.index
  refine ⟨?_, lk.env.keep g svc rfl rfl mem, st.trans lk.stack, height.trans lk.height,
      last, lo, hi, raw0, raw1, div, fun a ha => mem a (scratch_below sp hsp a ha)⟩
  change t.getReg .x1 &&& ~~~1#64 = ret
  rw [link, lk.ret, pack_return ret retAl]

private theorem endpointWord_of_lt {ends : List Node} (j : Nat) (h : j / 2 < ends.length) :
    nodesPayloadWord ends j =
      if j % 2 = 0 then nodeLo0 (ends.getD (j / 2) 0) else nodeLo1 (ends.getD (j / 2) 0) := by
  simp [nodesPayloadWord, List.getD_eq_getElem?_getD, h]

private theorem endpointWord_of_le {ends : List Node} (j : Nat) (h : ends.length ≤ j / 2) :
    nodesPayloadWord ends j = 0 := by
  simp only [nodesPayloadWord, List.getElem?_eq_none h]

private theorem leafHash {s : MachineState} {seed leaf sp ret} {ends : List Node} {src : Word}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 512) (len : ends.length ≤ 22)
    (retAl : ret.toNat % 4 = 0) (hsp : 0x4000 ≤ sp.toNat) (pc : s.pc = 0x10e4)
    (asrc : src = 0x400 ∨ src = 0x31f0) (hs : s.getReg .x10 = src)
    (mask : s.getReg .x25 = packedLeafHeader leaf ends)
    (zero1 : s.getMem (src + 8) = 0#64)
    (data : ∀ j < 46, s.getMem (src + BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j)
    (div : s.getReg .x31 = 133#64) :
    Run s (hQuery (wireWotsLeaf 3 0 leaf ends)) 18 800
      (fun z r => TreePost s z seed 0 leaf sp ret r) := by
  let r := if src = 0x400 then compressFull.res else compressPad.res
  let call := r.toState s
  have lead : Steps image s 2 2 call := by
    rcases asrc with rfl | rfl
    · exact path_steps compressFull trivial (pin_entry (gp_entry lk.env pc) hs)
    · exact path_steps compressPad trivial (pin_entry (gp_entry lk.env pc) hs)
  have fetchCall : fetch image call = some (.base .ECALL) := by
    rcases asrc with rfl | rfl
    · exact path_ecall compressFull trivial rfl
    · exact path_ecall compressPad trivial rfl
  have h10 : call.getReg .x10 = src := by rcases asrc with rfl | rfl <;> rfl
  have h11 : call.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by rcases asrc with rfl | rfl <;> rfl
  have h12 : call.getReg .x12 = 0x3200#64 := by
    rcases asrc with rfl | rfl <;> exact lk.env.response
  have service : call.getReg .x5 = 0#64 := by
    rcases asrc with rfl | rfl <;> exact lk.env.service
  have al : src.toNat % 8 = 0 := by rcases asrc with rfl | rfl <;> decide
  have range : src.toNat + 64 * 6 ≤ MEMORY_BYTES := by rcases asrc with rfl | rfl <;> decide
  have valid := hashArgumentsValid_of call src 0x3200 6 h10 h11 h12 (by decide) al range (by decide) (by decide)
  have word0 : call.getMem src = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
    have eq : call.getMem src = s.getReg .x25 := by
      rcases asrc with rfl | rfl <;> rfl
    rw [eq, mask]
    exact leafPacketHeader leaf ends hl len
  have memOther (a : Word) (ne : a ≠ src) : call.getMem a = s.getMem a := by
    rcases asrc with rfl | rfl
    · change (if a = 0x400 then _ else _) = _
      rw [if_neg ne]
      rfl
    · change (if a = 0x31f0 then _ else _) = _
      rw [if_neg ne]
      rfl
  have srcMem (j : Nat) (hj : j < 48) :
      src + BitVec.ofNat 64 (8*j) = BitVec.ofNat 64 (src.toNat + 8*j) := by
    rcases asrc with rfl | rfl <;> exact bv_ofNat_add _ _
  have packet : hashInput call = wireWotsLeaf 3 0 leaf ends := by
    have fit : src.toNat + 64 * 6 < 2 ^ 64 := by
      have m : MEMORY_BYTES < 2 ^ 64 := by decide
      omega
    unfold wireWotsLeaf wireCircuit
    apply hashInput_eq_mkQuery call src 6 (by decide) _ h10 h11 al fit
    intro j hj
    change j < 48 at hj
    by_cases zero : j = 0
    · subst j
      change call.getMem (src + 0#64) = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends)
      rw [BitVec.add_zero]
      exact word0
    have ne : src + BitVec.ofNat 64 (8*j) ≠ src := by
      intro eq
      have addr := congrArg BitVec.toNat eq
      have size : MEMORY_BYTES = 16777216 := rfl
      have fit' : src.toNat + 8*j < 0x10000000 := by omega
      rw [srcMem _ hj, bv_ofNat_toNat_small fit'] at addr
      omega
    rw [memOther _ ne, if_neg zero]
    by_cases one : j = 1
    · subst j
      exact zero1
    rw [if_neg one, show 8*j = 16 + 8*(j - 2) by omega]
    exact data (j-2) (by omega)
  rw [← bind_pure (hQuery (wireWotsLeaf 3 0 leaf ends))]
  refine (Run.pre lead ((Run.hash fetchCall service valid packet).bind (k' := 11) (c' := 14)
      fun u ans eq => ?_)).weaken (by decide) (by change 2 + (130*6+14) ≤ 800; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  have memS : MemEqOutside scratch s call := by rcases asrc with rfl | rfl <;> exact staticFrame _ _ _ (by decide)
  have frame := memS.trans (MemEqOutside.grow (hashFrame call ans 0x3200 h12 (by decide))
    (big := scratch) (by decide))
  exact leafFinish (t := u) lk retAl hsp (by rcases asrc with rfl | rfl <;> rfl) h12 ans (houtFromHash call ans h12)
    (by rcases asrc with rfl | rfl <;> exact div) frame (by rcases asrc with rfl | rfl <;> exact lk.env.gp.symm)
    (by rcases asrc with rfl | rfl <;> rfl) (by rcases asrc with rfl | rfl <;> rfl)
    (by rcases asrc with rfl | rfl <;> rfl) (by rcases asrc with rfl | rfl <;> rfl)
    (by rcases asrc with rfl | rfl <;> rfl)

private theorem activeLeafHash {s : MachineState} {seed leaf sp ret ends}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (len : ends.length = 22)
    (hl : leaf < 416) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (pc : s.pc = 0x10e4) (src : s.getReg .x10 = 0x400#64) (div : s.getReg .x31 = 133#64) :
    Run s (hQuery (wireWotsLeaf 3 0 leaf ends)) 19 801
      (fun z r => TreePost s z seed 0 leaf sp ret r) := by
  have data (j : Nat) (hj : j < 46) : s.getMem (0x400+BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j := by
    by_cases h : j < 44
    · have ii : j / 2 < ends.length := by omega
      rw [endpointWord_of_lt j ii]
      have m := tab.words (j/2) ii
      change (s.getMem _, s.getMem _) = _ at m
      change s.getMem (BitVec.ofNat 64 0x400 + BitVec.ofNat 64 (16+8*j)) = _
      rw [bv_ofNat_add]
      by_cases even : j % 2 = 0
      · rw [if_pos even, show 0x400 + (16+8*j) = 0x410+16*(j/2) by omega]
        exact congrArg Prod.fst m
      · rw [if_neg even, show 0x400 + (16+8*j) = 0x418+16*(j/2) by omega]
        exact congrArg Prod.snd m
    · rw [endpointWord_of_le j (by omega)]
      have jv : j = 44 ∨ j = 45 := by omega
      rcases jv with rfl | rfl <;> exact lk.env.clean _ (by decide)
  have run := leafHash lk (by omega) (by omega : ends.length ≤ 22) retAl spMin pc
    (Or.inl rfl) src tab.mask (lk.env.clean 0x408 (by decide)) data div
  exact run.weaken (by decide) (by decide) (fun _ _ h => h)

private theorem padLeaf {s : MachineState} {seed leaf sp ret}
    (lk : LeafFixed s seed leaf sp ret) (idx : s.getReg .x22 = 0#64) (mask : s.getReg .x25 = packedLeafHeader leaf [])
    (pc : s.pc = 0x10a0) (lo : 416 ≤ leaf) (hl : leaf < 512)
    (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat) (div : s.getReg .x31 = 133#64) :
    Run s (htPadLeafM seed 3 0 leaf) 31 942
      (fun z r => TreePost s z seed 0 leaf sp ret r) := by
  have pre := PrfPrefix_steps (pair := 0) lk idx pc hl (by decide)
  obtain ⟨lead, fetchCall, service, valid, packet, dst, frame⟩ := pre
  let call := PrfCall s
  unfold htPadLeafM
  refine (Run.pre lead ((Run.hash fetchCall service valid packet).bind (k' := 21) (c' := 803)
      fun u ans eq => ?_)).weaken (by decide) (by change 6 + (130*1+803) ≤ 942; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  let v := prfBranch.res.toState u
  let t := padAfter.res.toState v
  let ends := [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)]
  obtain ⟨pick, picked⟩ := prfChoose (s := u) rfl lk.index rfl hl
  have hpc : v.pc = 0x1118 := picked.trans (if_neg (by omega))
  have prep : Steps image u 3 3 t :=
    pick.trans (path_steps padAfter trivial (pin_entry (entry _ hpc) dst))
  have hm := hashFrame call ans 0x3200 dst (by decide)
  have hm' : MemEqOutside scratch s t :=
    (MemEqOutside.grow frame (by decide)).trans (MemEqOutside.grow hm (by decide))
  have reg : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := by
    intro r hr
    cases r <;> first | rfl | exact lk.env.gp.symm | exact lk.env.response.symm | (exfalso; exact hr (by decide))
  have fixed' := lk.keep reg hm'
  have data (j : Nat) (hj : j < 46) : t.getMem (0x31f0+BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j := by
    have hw := writeHash_getMem_words call ans
    rw [dst] at hw
    obtain ⟨s00, s01, _⟩ := seedNode_extract256_lo ans
    obtain ⟨s10, s11, _⟩ := seedNode_extract256_hi ans
    by_cases h : j < 4
    · interval_cases j
      · exact hw.1.trans s00.symm
      · exact hw.2.1.trans s01.symm
      · exact hw.2.2.1.trans s10.symm
      · exact hw.2.2.2.trans s11.symm
    · rw [endpointWord_of_le j (by change 2 ≤ _; omega)]
      apply fixed'.env.clean
      simp only [zeros, List.mem_append, List.mem_map, List.mem_range]
      right
      refine ⟨j-4, by omega, ?_⟩
      change _ = BitVec.ofNat 64 0x31f0 + BitVec.ofNat 64 (16+8*j)
      rw [bv_ofNat_add]
      congr 1
      omega
  have m : t.getReg .x25 = packedLeafHeader leaf ends := by
    change s.getReg .x25 = packedLeafHeader leaf ends
    have same : packedLeafHeader leaf ends = packedLeafHeader leaf [] := by
      unfold packedLeafHeader packedLeafMask
      have hhi : hiMaskOf ends = 0 := by
        simp only [ends, hiMaskOf_pair, seed_hi]
      rw [hhi]; rfl
    exact mask.trans same.symm
  have run := leafHash fixed' hl (show ends.length ≤ 22 by change 2 ≤ 22; decide) retAl spMin rfl
    (Or.inr rfl) rfl m (fixed'.env.clean 0x31f8 (by decide)) data div
  exact (Run.pre prep run).weaken (by decide) (by decide) (fun z r h =>
    { h with frame := fun a ha => (h.frame a ha).trans (hm' a (scratch_below sp spMin a ha)) })

private theorem leafRun {s : MachineState} {seed : BitVec 128} {b : Nat} {sp ret : Word}
    (env : Env s seed) (pc : s.pc = 0x1090) (stack : s.getReg .x2 = sp)
    (height : s.getReg .x18 = 0#64) (index : s.getReg .x19 = BitVec.ofNat 64 b)
    (ra : s.getReg .x1 = ret) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (bound : b < 512) (div : 0 < b → s.getReg .x31 = 133#64) :
    Run s (recL3RawM seed 0 b) 28000 160000
      (fun z r => TreePost s z seed 0 b sp ret r) := by
  let t := leaf.res.toState s
  have pre : Steps image s 4 4 t := path_steps leaf trivial (gp_entry env pc)
  have fixed' : LeafFixed t seed b sp ret :=
    ⟨env.keep env.gp.symm rfl env.response env.requestLen (fun _ _ => rfl), stack, height, index, ra,
      by change (s.getReg .x19 <<< 16) ||| 0x3000#64 = _; rw [index, BitVec.or_comm]⟩
  have mask : t.getReg .x25 = packedLeafHeader b [] := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 256#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
    exact BitVec.or_comm _ _
  have frame (z : MachineState) (raw : BitVec 256) (r : TreePost t z seed 0 b sp ret raw) :
      TreePost s z seed 0 b sp ret raw :=
    { r with frame := fun a ha => r.frame a ha }
  simp only [recL3RawM, show htN 3 = 416 from rfl]
  by_cases act : b < 416
  · rw [if_pos act]
    simp only [htLeafM, bind_assoc, pure_bind, bind_pure, show (htL 3 + 1) / 2 = 11 from rfl]
    have tab : EndTable t b [] := ⟨rfl, mask, by simp⟩
    have pair := pairLoop seed b sp ret act 11 0 [] t (by decide) rfl rfl (by intro h; omega) fixed' tab
    refine (Run.pre pre (pair.bind (k' := 19) (c' := 801) fun u p hp => ?_)).weaken
      (by decide) (by decide) (fun _ _ h => h)
    rcases p with ⟨ends, saved⟩
    obtain ⟨upc, uf, ut, len, rfl, umem, usrc, udiv⟩ := hp
    have hash := activeLeafHash uf ut len act retAl spMin upc usrc udiv
    refine hash.weaken le_rfl le_rfl ?_
    intro z raw hz
    exact frame z raw { hz with frame := fun a ha => (hz.frame a ha).trans (umem a (scratch_below sp spMin a ha)) }
  · rw [if_neg act]
    have pad := padLeaf fixed' rfl mask rfl (by omega) bound retAl spMin (div (by omega))
    refine (Run.pre pre pad).weaken (by decide) (by decide) ?_
    intro z raw hz
    exact frame z raw hz

/-! ============================================================================
    SECTION 4: Recursive Post-Order Merkle Tree Traversal (`0x1028..0x108c`)
    ============================================================================ -/

private structure Stack (sp : Word) (h : Nat) : Prop where
  lower : 0x4000 + 24*h ≤ sp.toNat
  upper : sp.toNat ≤ MEMORY_BYTES
  aligned : sp.toNat % 8 = 0

private abbrev childStack (sp : Word) : Word := sp + (-24 : Word)

private theorem childStack_toNat {sp : Word} {h : Nat} (stk : Stack sp (h+1)) :
    (childStack sp).toNat = sp.toNat - 24 := by
  have hlo : 24 ≤ sp.toNat := by have := stk.lower; omega
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hneg : (-24 : Word).toNat = 2 ^ 64 - 24 := by decide
  rw [childStack, BitVec.toNat_add, hneg]
  have hsum : sp.toNat + (2 ^ 64 - 24) = (sp.toNat - 24) + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem Stack.child {sp : Word} {h : Nat} (stk : Stack sp (h+1)) : Stack (childStack sp) h := by
  have he := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  exact ⟨by rw [he]; omega, by rw [he]; omega, by rw [he]; omega⟩

private theorem slotAccess {sp : Word} {h offset : Nat} (stk : Stack sp (h+1))
    (hoff : offset = 0 ∨ offset = 8 ∨ offset = 16) :
    accessValid (childStack sp + BitVec.ofNat 64 offset) 8 = true := by
  have stkNat := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  have hoff' : offset < 24 := by omega
  have sz : MEMORY_BYTES = 16777216 := rfl
  have addr : (childStack sp + BitVec.ofNat 64 offset).toNat = sp.toNat - 24 + offset := by
    rw [BitVec.toNat_add, stkNat, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat _ 8 <;> rw [addr] <;> omega

private theorem imm_32 (sp : Word) : childStack sp + 24#64 = sp := by
  simp [childStack, BitVec.add_assoc]

private theorem boundedChild {h b : Nat} (bound : (b+1) * 2^(h+1) ≤ 512) :
    ((2*b+1) * 2^h ≤ 512) ∧ ((2*b+1+1) * 2^h ≤ 512) := by
  have eq : (2*b+1+1)*2^h = (b+1)*2^(h+1) := by rw [Nat.pow_succ]; ring
  have each : (2*b+1+1)*2^h ≤ 512 := by rwa [eq]
  exact ⟨(Nat.mul_le_mul_right _ (by omega)).trans each, each⟩

private theorem nodeIndexBound (h b : Nat) (bound : (b+1)*2^h ≤ 512) : b < 512 := by
  have pos : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  have le := Nat.mul_le_mul_left (b+1) pos
  simp only [Nat.mul_one] at le
  omega

private theorem leftIndex (h b : Nat) :
    firstLeafIndex (h+1) b = firstLeafIndex h (2*b) := by
  unfold firstLeafIndex
  rw [Nat.pow_succ]
  ring

private theorem rightIndex (h b : Nat) :
    BitVec.ofNat 64 (lastLeafIndex h (2*b)) + 1#64 =
      BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) := by
  rw [bv_ofNat_add]
  congr 1
  unfold firstLeafIndex lastLeafIndex
  have pos : 0 < (2*b+1) * 2^h := Nat.mul_pos (by omega) (Nat.two_pow_pos h)
  omega

private theorem rightLastLeaf (h b : Nat) :
    lastLeafIndex h (2*b+1) = lastLeafIndex (h+1) b := by
  unfold lastLeafIndex
  rw [Nat.pow_succ]
  congr 1
  ring

private theorem parentIndex (h b : Nat) (bound : (b+1)*2^(h+1) ≤ 512) :
    BitVec.ofNat 64 (lastLeafIndex (h+1) b) >>> (h+1) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  have lastSmall : lastLeafIndex (h+1) b < 0x10000000 := by
    unfold lastLeafIndex
    omega
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_small lastSmall, bv_ofNat_toNat_small (by omega),
    Nat.shiftRight_eq_div_pow]
  let d := 2^(h+1)
  have pos : 0 < d := Nat.two_pow_pos _
  change ((b+1)*d-1) / d = b
  rw [show (b+1)*d-1 = d*b + (d-1) by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b d]; omega,
    Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem frameFromBeforePush {s t : MachineState} {sp : Word} {h : Nat}
    (stack : Stack sp (h+1))
    (eq : ∀ a, a ≠ childStack sp → t.getMem a = s.getMem a) :
    ∀ a, sp.toNat ≤ (a : Word).toNat → t.getMem a = s.getMem a := by
  intro a ha
  apply eq
  intro ha'
  rw [ha', childStack_toNat stack] at ha
  have := stack.lower
  omega

private theorem frameFromBeforePair {s t : MachineState} {sp : Word} {h : Nat}
    (stack : Stack sp (h+1))
    (eq : ∀ a, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → t.getMem a = s.getMem a) :
    ∀ a, sp.toNat ≤ (a : Word).toNat → t.getMem a = s.getMem a := by
  intro a ha
  have bounds := stack.lower
  have up := stack.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have al (n : Nat) (hn : n ≤ 16) : (childStack sp + BitVec.ofNat 64 n).toNat = sp.toNat - 24 + n := by
    rw [BitVec.toNat_add, childStack_toNat stack, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply eq <;> intro ha'
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 8).toNat at ha
    rw [al 8 (by decide)] at ha
    omega
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 16).toNat at ha
    rw [al 16 (by decide)] at ha
    omega

private theorem childFrameWord {sp : Word} {h n : Nat} (stk : Stack sp (h+1)) (hn : n ≤ 16) :
    (childStack sp).toNat ≤ (childStack sp + BitVec.ofNat 64 n).toNat := by
  have hi := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  rw [childStack_toNat stk, BitVec.toNat_add, childStack_toNat stk, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def treeMergeIdeal (b h : Nat) (left right : BitVec 256) :
    OracleComp HashSpec (BitVec 256) :=
  hQuery (wireH 3 0 b h (merkleNodeOf left) (merkleNodeOf right))

private theorem treeMerge {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (env : Env s seed) (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0)
    (pc : s.pc = 0x104c) (spReg : s.getReg .x2 = childStack sp)
    (height : s.getReg .x18 = BitVec.ofNat 64 h) (index : s.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex (h+1) b))
    (hb : b < 512) (hh : h < 9) (bound : (b+1)*2^(h+1) ≤ 512) (leftRaw rightRaw : BitVec 256)
    (origin : MachineState)
    (earlier : ∀ a : Word, sp.toNat ≤ a.toNat → s.getMem a = origin.getMem a)
    (saved : s.getMem (childStack sp) = ret)
    (left0 : s.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf leftRaw))
    (left1 : s.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf leftRaw))
    (right0 : s.getReg .x14 = nodeLo0 (merkleNodeOf rightRaw))
    (right1 : s.getReg .x15 = nodeLo1 (merkleNodeOf rightRaw)) (div : s.getReg .x31 = 133#64) :
    Run s (treeMergeIdeal b h leftRaw rightRaw) 32 170
      (fun z r => TreePost origin z seed (h+1) b sp ret r) := by
  unfold treeMergeIdeal
  let call := merge.res.toState s
  have obl : merge.res.obligs s := by
    change accessValid (s.getReg .x2 + 16) 8 = true ∧ accessValid (s.getReg .x2 + 8) 8 = true ∧
      accessValid (s.getReg .x2 + 0#64) 8 = true
    rw [spReg]
    exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 8) (by decide),
      slotAccess stk (offset := 0) (by decide)⟩
  have lead : Steps image s 17 17 call := path_steps merge obl (gp_entry env pc)
  have fetchCall := path_ecall merge (s := s) obl rfl
  have dst : call.getReg .x12 = 0x3200#64 := env.response
  have hIdx : BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64) = BitVec.ofNat 64 b := by
    change s.getReg .x19 >>> ((s.getReg .x18 + 1#64).toNat % 64) = _
    rw [index, height, bv_ofNat_add, bv_ofNat_toNat_small (by omega),
      Nat.mod_eq_of_lt (by omega : h+1 < 64)]
    exact parentIndex h b bound
  have head : call.getMem 0x3600 =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 b h 0 (hiMaskOf [merkleNodeOf leftRaw,merkleNodeOf rightRaw]) := by
    have maskZero : hiMaskOf [merkleNodeOf leftRaw,merkleNodeOf rightRaw] = 0 := by
      simp only [hiMaskOf_pair, merkle_hi_zero]
    change (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) ||| (s.getReg .x18 <<< 28) = _
    rw [hIdx, height, maskZero, env.response]
    exact mergeHdr b h hb hh
  have packet : hashInput call = wireH 3 0 b h (merkleNodeOf leftRaw) (merkleNodeOf rightRaw) := by
    unfold wireH wireCircuit
    apply hashInput_eq_mkQuery call 0x3600 1 (by decide) _ rfl env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · exact head
    · exact env.clean 0x3608 (by decide)
    · change s.getMem (s.getReg .x2 + 8) = _
      rw [spReg]; exact left0
    · change s.getMem (s.getReg .x2 + 16) = _
      rw [spReg]; exact left1
    · exact right0
    · exact right1
    · exact env.clean 0x3630 (by decide)
    · exact env.clean 0x3638 (by decide)
  have valid := hashArgumentsValid_of call 0x3600 0x3200 1 rfl env.requestLen dst
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← bind_pure (hQuery (wireH 3 0 b h (merkleNodeOf leftRaw) (merkleNodeOf rightRaw)))]
  refine (Run.pre lead ((Run.hash fetchCall env.service valid packet).bind (k' := 10) (c' := 13)
    fun u ans eq => ?_)).weaken (by decide) (by change 17+(130*1+13) ≤ 170; decide) (fun _ _ hp => hp)
  subst u
  let t := writeHash call ans
  have m1 := staticFrame merge.res s scratch (by decide)
  have m2 := MemEqOutside.grow (hashFrame call ans 0x3200 dst (by decide)) (big := scratch) (by decide)
  have m := m1.trans m2
  have retWord : t.getReg .x1 = ret := by
    change s.getMem (s.getReg .x2) = ret
    rw [spReg]
    exact saved
  have htSp : t.getReg .x2 = sp := by
    change s.getReg .x2 + 24#64 = sp
    rw [spReg, imm_32]
  have htH : t.getReg .x18 = BitVec.ofNat 64 (h+1) := by
    change s.getReg .x18 + 1#64 = _
    rw [height, bv_ofNat_add]
  have hout : ResponseAt t ans := houtFromHash call ans dst
  obtain ⟨rpath, lo, hi, raw0, raw1⟩ := pureReturn t ans rfl dst hout div
  refine (Run.done ans rpath).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨?_, env.keep env.gp.symm rfl rfl rfl m, htSp, htH, index, lo, hi, raw0, raw1, div,
    fun a ha => (m a (scratch_below sp (by have := stk.lower; omega) a ha)).trans (earlier a ha)⟩
  change t.getReg .x1 &&& ~~~1#64 = ret
  rw [retWord, pack_return ret retAl]

private def treeSteps : Nat → Nat
  | 0 => 28001
  | h + 1 => 2 * treeSteps h + 42

private def treeCycles : Nat → Nat
  | 0 => 160001
  | h + 1 => 2 * treeCycles h + 180

/-- Upper bound on cycles spent by `compactKeygenImage` (`82,012,504 << CYCLE_LIMIT`). -/
abbrev COMPACT_KEYGEN_CYCLE_BOUND : Nat := 6 + treeCycles 9 + 5 + 1

private def TreeRunner (seed : BitVec 128) (h : Nat) : Prop :=
    ∀ b (s : MachineState) (sp ret : Word), h ≤ 9 → (b+1)*2^h ≤ 512 → Stack sp h →
      ret.toNat % 4 = 0 → s.pc = 0x1028 → s.getReg .x2 = sp →
      s.getReg .x18 = BitVec.ofNat 64 h → s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h b) →
      s.getReg .x1 = ret → Env s seed → (0 < b → s.getReg .x31 = 133#64) →
      Run s (recL3RawM seed h b) (treeSteps h) (treeCycles h)
        (fun z r => TreePost s z seed h b sp ret r)

private theorem treeRun_zero (seed : BitVec 128) : TreeRunner seed 0 := by
  unfold TreeRunner
  intro b s sp ret hh bound stk retAl pc spReg height idx ra env div
  let t := treeBranch.res.toState s
  have p : Steps image s 1 1 t :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have ht : t.pc = 0x1090 := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height]; rfl
  have e : Env t seed := env.keep rfl rfl env.response env.requestLen (fun _ _ => rfl)
  have leafBound : b < 512 := nodeIndexBound 0 b bound
  have sub : Run t (recL3RawM seed 0 b) 28000 160000
      (fun z r => TreePost t z seed 0 b sp ret r) :=
    leafRun e ht spReg height (by
      change s.getReg .x19 = BitVec.ofNat 64 b
      simpa [firstLeafIndex] using idx) ra retAl stk.lower leafBound div
  refine (Run.pre p sub).weaken (by decide) (by decide) ?_
  intro z r hp
  exact { hp with frame := fun a ha => hp.frame a ha }

private theorem enterLeft {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (stk : Stack sp (h+1)) (pc : s.pc = 0x1028)
    (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 (h+1))
    (idx : s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex (h+1) b)) (ra : s.getReg .x1 = ret) (env : Env s seed) :
    ∃ l, Steps image s 5 5 l ∧ l.pc = 0x1028 ∧ l.getReg .x2 = childStack sp ∧
      l.getReg .x18 = BitVec.ofNat 64 h ∧ l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) ∧
      l.getReg .x1 = 0x103c ∧ Env l seed ∧ l.getMem (childStack sp) = ret ∧
      (∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) ∧ l.getReg .x31 = s.getReg .x31 := by
  let r := treeBranch.res.toState s
  let l := left.res.toState r
  have branch : Steps image s 1 1 r :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have rpc : r.pc = 0x102c := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height]
    simp only [beq_false_of_ne (ofNat64_ne (a := h+1) (b := 0) (by omega) (by decide) (by omega)),
      Bool.false_eq_true, if_false]
  have lObl : left.res.obligs r := by
    change accessValid (s.getReg .x2 + (-24 : Word)) 8 = true
    rw [spReg]
    simpa only [BitVec.add_zero] using slotAccess stk (offset := 0) (by decide)
  have lPre : Steps image r 4 4 l := path_steps left lObl (entry _ rpc)
  have lWord (a : Word) : l.getMem a =
      if a = childStack sp then s.getReg .x1 else s.getMem a := by
    change (if a = s.getReg .x2 + (-24 : Word) then s.getReg .x1 else s.getMem a) = _
    rw [spReg]
  have lFrame : ∀ a, a ≠ childStack sp → l.getMem a = s.getMem a := by
    intro a ne
    rw [lWord, if_neg ne]
  have lSaved : l.getMem (childStack sp) = ret := by
    rw [lWord, if_pos rfl, ra]
  have lStack : l.getReg .x2 = childStack sp := by change s.getReg .x2 + (-24 : Word) = _; rw [spReg]
  have lH : l.getReg .x18 = BitVec.ofNat 64 h := by
    change s.getReg .x18 + 0xffffffffffffffff#64 = _
    rw [height, bv_add_neg_one (by omega)]
  have lIndex : l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) := by
    change s.getReg .x19 = _
    rw [idx, leftIndex]
  have lEnv : Env l seed := by
    refine ⟨env.gp, env.service, env.response, env.requestLen, (lFrame _ ?_).trans env.seed0, (lFrame _ ?_).trans env.seed1, ?_⟩
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 24*h ≤ 16 at low
      omega
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 24*h ≤ 24 at low
      omega
    · intro a ha
      refine (lFrame _ ?_).trans (env.clean a ha)
      intro e
      have low := stk.child.lower
      rw [← e] at low
      have high : a.toNat < 0x4000 := by
        simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
        rcases ha with ha | ⟨i, hi, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [bv_ofNat_toNat_small (by omega)]; omega
      omega
  exact ⟨l, branch.trans lPre, rfl, lStack, lH, lIndex, rfl, lEnv, lSaved, lFrame, rfl⟩

private theorem enterRight {u : MachineState} {seed : BitVec 128} {b h : Nat} {sp : Word}
    (stk : Stack sp (h+1)) (pc : u.pc = 0x103c)
    (spReg : u.getReg .x2 = childStack sp) (height : u.getReg .x18 = BitVec.ofNat 64 h)
    (idx : u.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h (2*b))) (env : Env u seed) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = 0x1028 ∧ v.getReg .x2 = childStack sp ∧
      v.getReg .x18 = BitVec.ofNat 64 h ∧ v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) ∧
      v.getReg .x1 = 0x104c ∧ Env v seed ∧
      (∀ a : Word, v.getMem a =
        if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
          u.getReg .x14 else u.getMem a) ∧
      (∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → v.getMem a = u.getMem a) ∧
      (∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a) ∧ v.getReg .x31 = u.getReg .x31 := by
  let v := right.res.toState u
  have rObl : right.res.obligs u := by
    change accessValid (u.getReg .x2 + 16) 8 = true ∧ accessValid (u.getReg .x2 + 8) 8 = true
    rw [spReg]
    exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 8) (by decide)⟩
  have prep : Steps image u 4 4 v := path_steps right rObl (entry _ pc)
  have rWord (a : Word) : v.getMem a =
      if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
        u.getReg .x14 else u.getMem a := by
    change (if a = u.getReg .x2 + 16 then u.getReg .x15 else if a = u.getReg .x2 + 8 then
      u.getReg .x14 else u.getMem a) = _
    rw [spReg]
  have rFrame (a : Word) (n₁ : a ≠ childStack sp + 8) (n₂ : a ≠ childStack sp + 16) :
      v.getMem a = u.getMem a := by
    rw [rWord, if_neg n₁, if_neg n₂]
  have rIndex : v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) := by
    change u.getReg .x19 + 1#64 = _
    rw [idx, rightIndex]
  have frameV := frameFromBeforePair stk rFrame
  have rEnv : Env v seed := by
    have early (a : Word) (ha : a.toNat < 0x4000) : v.getMem a = u.getMem a := by
      apply rFrame <;> intro e
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 8).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 8) (by decide)
        have := stk.child.lower
        omega
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 16).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 16) (by decide)
        have := stk.child.lower
        omega
    refine ⟨env.gp, env.service, env.response, env.requestLen, (early _ (by decide)).trans env.seed0,
      (early _ (by decide)).trans env.seed1, fun a ha => (early _ ?_).trans (env.clean a ha)⟩
    simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ha | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [bv_ofNat_toNat_small (by omega)]; omega
  exact ⟨v, prep, rfl, spReg, height, rIndex, rfl, rEnv, rWord, rFrame, frameV, rfl⟩

private def treeRightIdeal (seed : BitVec 128) (h b : Nat) (leftRaw : BitVec 256) :
    OracleComp HashSpec (BitVec 256) :=
  recL3RawM seed h (2*b+1) >>= fun rightRaw => treeMergeIdeal b h leftRaw rightRaw

private theorem recL3RawM_unroll (seed : BitVec 128) (h b : Nat) :
    recL3RawM seed (h+1) b = (recL3RawM seed h (2*b) >>= treeRightIdeal seed h b) := rfl

private theorem finishMerge {s l u v w : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (bound : (b+1)*2^(h+1) ≤ 512) (stk : Stack sp (h+1))
    (retAl : ret.toNat % 4 = 0) (rawL rawR : BitVec 256)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x103c rawL)
    (hw : TreePost v w seed h (2*b+1) (childStack sp) 0x104c rawR)
    (rWord : ∀ a : Word, v.getMem a =
        if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
          u.getReg .x14 else u.getMem a)
    (rFrame : ∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → v.getMem a = u.getMem a)
    (frameV : ∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) :
    Run w (treeMergeIdeal b h rawL rawR) 32 170 (fun z r => TreePost s z seed (h+1) b sp ret r) := by
  have keep0 : (childStack sp).toNat ≤ (childStack sp).toNat := le_rfl
  have keep8 : (childStack sp).toNat ≤ (childStack sp + 8).toNat :=
    childFrameWord stk (n := 8) (by decide)
  have keep16 : (childStack sp).toNat ≤ (childStack sp + 16).toNat :=
    childFrameWord stk (n := 16) (by decide)
  have slot_ne (i j : Word) (ne : i ≠ j) : childStack sp + i ≠ childStack sp + j :=
    fun eq => ne ((BitVec.add_right_inj (childStack sp)).mp eq)
  have ne8 : childStack sp ≠ childStack sp + 8 := by
    simpa only [BitVec.add_zero] using slot_ne 0#64 8 (by decide)
  have ne16 : childStack sp ≠ childStack sp + 16 := by
    simpa only [BitVec.add_zero] using slot_ne 0#64 16 (by decide)
  have keepRA : w.getMem (childStack sp) = ret :=
    (hw.frame _ keep0).trans ((rFrame _ ne8 ne16).trans ((hp.frame _ keep0).trans lSaved))
  have got0 : w.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf rawL) := by
    have read := rWord (childStack sp + 8)
    rw [if_neg (slot_ne 8 16 (by decide)), if_pos rfl] at read
    exact (hw.frame _ keep8).trans (read.trans hp.lo)
  have got1 : w.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf rawL) := by
    have read := rWord (childStack sp + 16)
    rw [if_pos rfl] at read
    exact (hw.frame _ keep16).trans (read.trans hp.hi)
  have beforeMerge (x : Word) (hx : sp.toNat ≤ x.toNat) : w.getMem x = s.getMem x := by
    have lower : (childStack sp).toNat ≤ sp.toNat := by
      rw [childStack_toNat stk]
      exact Nat.sub_le _ _
    have hc := lower.trans hx
    have mv : w.getMem x = v.getMem x := hw.frame x hc
    have mu : v.getMem x = u.getMem x := frameV x hx
    have ml : u.getMem x = l.getMem x := hp.frame x hc
    have ms : l.getMem x = s.getMem x := frameFromBeforePush (s := s) (t := l) stk lFrame x hx
    exact mv.trans (mu.trans (ml.trans ms))
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  have hh' : h < 9 := Nat.lt_of_succ_le hh
  exact treeMerge (s := w) (b := b) (h := h) (seed := seed) (sp := sp) (ret := ret)
    hw.env stk retAl hw.pc hw.stack hw.height (by rw [hw.index, rightLastLeaf]) hb hh' bound rawL rawR
    s beforeMerge keepRA got0 got1 hw.lo hw.hi hw.divisor

private theorem runRightSubtree {s l u : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (bound : (b+1)*2^(h+1) ≤ 512) (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0)
    (ih : TreeRunner seed h) (rawL : BitVec 256)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x103c rawL)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) :
    Run u (treeRightIdeal seed h b rawL) (treeSteps h + 36) (treeCycles h + 174)
      (fun z r => TreePost s z seed (h+1) b sp ret r) := by
  unfold TreeRunner at ih
  have cb := boundedChild bound
  obtain ⟨v, prep, vPC, vSP, vH, rIndex, vRA, rEnv, rWord, rFrame, frameV, rDiv⟩ :=
    enterRight stk hp.pc hp.stack hp.height hp.index hp.env
  have other := ih (2*b+1) v (childStack sp) 0x104c (by omega) cb.2 stk.child (by decide)
    vPC vSP vH rIndex vRA rEnv (fun _ => rDiv.trans hp.divisor)
  let next (rightRaw : BitVec 256) := treeMergeIdeal b h rawL rightRaw
  have rightAndMerge :
      Run v (recL3RawM seed h (2*b+1) >>= next) (treeSteps h + 32) (treeCycles h + 170)
        (fun z r => TreePost s z seed (h+1) b sp ret r) := by
    refine other.bind (q := next) (k' := 32) (c' := 170) ?_
    intro w rawR hw
    exact finishMerge hh bound stk retAl rawL rawR hp hw rWord rFrame frameV lSaved lFrame
  unfold treeRightIdeal
  exact (Run.pre prep rightAndMerge).weaken (by omega) (by omega) (fun _ _ hp => hp)

private theorem treeRun_succ (seed : BitVec 128) (h : Nat) (ih : TreeRunner seed h) :
    TreeRunner seed (h+1) := by
  unfold TreeRunner
  have subtree := ih
  unfold TreeRunner at subtree
  intro b s sp ret hh bound stk retAl pc spReg height idx ra env div
  obtain ⟨l, lPre, lPC, lSP, lH, lIndex, lRA, lEnv, lSaved, lFrame, lDiv⟩ :=
    enterLeft hh stk pc spReg height idx ra env
  have cb := boundedChild bound
  have first := subtree (2*b) l (childStack sp) 0x103c (by omega) cb.1 stk.child (by decide) lPC lSP lH lIndex lRA lEnv
    (fun earlier => lDiv.trans (div (by omega)))
  rw [recL3RawM_unroll]
  refine (Run.pre lPre (first.bind (q := treeRightIdeal seed h b) (k' := treeSteps h + 36) (c' := treeCycles h + 174)
    fun u rawL hp => ?_)).weaken (by simp [treeSteps]; omega) (by simp [treeCycles]; omega) (fun _ _ hz => hz)
  exact runRightSubtree hh bound stk retAl ih rawL hp lSaved lFrame

private theorem treeRun_root (seed : BitVec 128) : TreeRunner seed 9 := by
  refine treeRun_succ seed 8 ?_
  refine treeRun_succ seed 7 ?_
  refine treeRun_succ seed 6 ?_
  refine treeRun_succ seed 5 ?_
  refine treeRun_succ seed 4 ?_
  refine treeRun_succ seed 3 ?_
  refine treeRun_succ seed 2 ?_
  refine treeRun_succ seed 1 ?_
  refine treeRun_succ seed 0 ?_
  exact treeRun_zero seed

/-! ============================================================================
    SECTION 5: `initialState`, `readOutput`, Top-Level `ExecSim`, and Exports
    ============================================================================ -/

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; cases r <;> rfl

private theorem initialState_props (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (sk : SecretKey) :
    let s := initialState sub .keygen sk
    s.pc = 0x1000#64 ∧
    s.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    (∀ r : Reg, Reg.x2 ≠ r → s.getReg r = 0#64) ∧
    s.getMem 16 = (skSeedOf sk).extractLsb' 0 64 ∧
    s.getMem 24 = (skSeedOf sk).extractLsb' 64 64 ∧
    (∀ a : Word, 32 ≤ a.toNat → s.getMem a = 0#64) := by
  dsimp only
  set s := initialState sub .keygen sk with hs
  have hseq : s = (Riscv.initialMachine.writeBytesAsWords 0#64 (bytes sk)).setReg .x2
      (BitVec.ofNat 64 MEMORY_BYTES) := by
    unfold s initialState
    dsimp only [inputBuffers, List.foldl]
    rw [himg, hlay]
    change ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase compactKeygenImage)) []).writeBytesAsWords
      0#64 (bytes sk)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase compactKeygenImage)) = _
    rw [compactKeygen_dataBase]
    have hnil : Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 0x1000000) [] = Riscv.initialMachine := by
      unfold MachineState.writeBytesAsWords; rfl
    rw [hnil]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseq, MachineState.pc_setReg, pc_writeBytesAsWords]; rfl
  · rw [hseq, MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    rw [hseq, MachineState.getReg_setReg_ne _ _ _ _ hr, getReg_writeBytesAsWords]
    cases r <;> rfl
  · have hbytes : ∀ i < 32, s.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
      intro i hi
      rw [hseq]; unfold MachineState.getByte; rw [MachineState.getMem_setReg]
      exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
    have hw2 := getMem_of_getByte s 0x0#64 sk (by decide) (by decide) hbytes 2 (by decide)
    have h10 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 16#64 := by decide
    rw [h10] at hw2
    refine hw2.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [skSeedOf, hi, h128]
  · have hbytes : ∀ i < 32, s.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
      intro i hi
      rw [hseq]; unfold MachineState.getByte; rw [MachineState.getMem_setReg]
      exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
    have hw3 := getMem_of_getByte s 0x0#64 sk (by decide) (by decide) hbytes 3 (by decide)
    have h18 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 24#64 := by decide
    rw [h18] at hw3
    refine hw3.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    have h192 : 128 + (64 + i) = 192 + i := by omega
    simp [skSeedOf, hi, h128, h192]
  · intro a ha
    rw [hseq, MachineState.getMem_setReg]
    have frame (j : Nat) (hj : 8*j < (bytes sk).length) : a ≠ (0 : Word) + BitVec.ofNat 64 (8*j) := by
      intro ne
      have size : (bytes sk).length = 32 := by simp [bytes]
      rw [size] at hj
      rw [ne] at ha
      change 32 ≤ (0#64 + BitVec.ofNat 64 (8*j)).toNat at ha
      rw [BitVec.zero_add, bv_ofNat_toNat_small (by omega)] at ha
      omega
    exact getMem_writeBytesAsWords_ne Riscv.initialMachine 0 (bytes sk) a frame

private theorem zeroAddrRange (a : Word) (ha : a ∈ zeros) :
    32 ≤ a.toNat ∨ a = 8 := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ha | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · left
    rw [bv_ofNat_toNat_small (by omega)]
    omega

private theorem readBuffer_pk_eq_pkRoot (t : MachineState) (raw : BitVec 256)
    (lo : t.getMem 32#64 = raw.extractLsb' 0 64)
    (hi : t.getMem 40#64 = raw.extractLsb' 64 64) :
    readBuffer t 32 16 = pkRootOf raw := by
  change readBuffer t (0x20#64).toNat (8 * 2) = pkRootOf raw
  rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  rw [BitVec.getLsbD_cast]
  by_cases h64 : i < 64
  · have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 0 < 2)
    have hbit := congrArg (fun w : Word => w.getLsbD i) hw
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 32#64 from by decide, lo] at hbit
    simpa [pkRootOf, hi_lt, h64] using hbit
  · have hlt64 : i - 64 < 64 := by omega
    have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 1 < 2)
    have hbit := congrArg (fun w : Word => w.getLsbD (i - 64)) hw
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega,
      show (0x20#64 : Word) + BitVec.ofNat 64 (8 * 1) = 40#64 from by decide, hi] at hbit
    simpa [pkRootOf, hi_lt, h64, show 64 + (i - 64) = i by omega] using hbit

/-- Exact lockstep `ExecSim` of `compactKeygenImage` against `recKeygenM sk`. -/
theorem compactKeygen_execSim (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (sk : SecretKey) :
    ExecSim
      (fun exec pk blks _ =>
        exec.exit = .success ∧
        readOutput sub.sizes sub.layout .keygen exec.state = pk ∧
        exec.compressions = blks ∧
        exec.cycles ≤ COMPACT_KEYGEN_CYCLE_BOUND ∧
        exec.cycles < CYCLE_LIMIT)
      (Riscv.execute compactKeygenImage CYCLE_LIMIT (initialState sub .keygen sk))
      (recKeygenM sk) := by
  let s := initialState sub .keygen sk
  let t := setup.res.toState s
  obtain ⟨pc, sp, zreg, sk0, sk1, zmem⟩ := initialState_props sub hlay himg sk
  have pre : Steps image s 6 6 t := path_steps setup trivial (entry s pc)
  have env : Env t (skSeedOf sk) := by
    refine ⟨rfl, zreg .x5 (by decide), rfl, rfl, sk0, sk1, ?_⟩
    intro a ha
    rcases zeroAddrRange a ha with h | rfl
    · have ne : a ≠ 8 := by
        intro eq
        rw [eq] at h
        exact (by decide : ¬32 ≤ (8 : Word).toNat) h
      change (if a = 8 then 0 else s.getMem a) = _
      rw [if_neg ne]
      exact zmem a h
    · rfl
  have stack : Stack (BitVec.ofNat 64 MEMORY_BYTES) 9 := ⟨by decide, by decide, by decide⟩
  have recurse := treeRun_root (skSeedOf sk)
  unfold TreeRunner at recurse
  have run := recurse 0 t (BitVec.ofNat 64 MEMORY_BYTES) 0x1018
    (by decide) (by decide) stack (by decide) rfl sp rfl (zreg .x19 (by decide)) rfl env (by intro h; omega)
  have hs : Run s (recL3RawM (skSeedOf sk) 9 0) (6 + treeSteps 9) (6 + treeCycles 9)
      (fun z r => TreePost t z (skSeedOf sk) 9 0 (BitVec.ofNat 64 MEMORY_BYTES) 0x1018 r) :=
    Run.pre pre run
  have withFinish := SimRun.then_steps hs.sim (f := fun z => finish.res.toState z) (k := 5) (cyc := 5)
    (fun z _ _ hz _ => path_steps finish trivial (entry z hz.1.pc))
  have assembled := withFinish.map pkRootOf
  have ideal : pkRootOf <$> recL3RawM (skSeedOf sk) 9 0 = recKeygenM sk := by
    unfold recKeygenM
    rw [map_eq_bind_pure_comp]
    rfl
  rw [ideal] at assembled
  exact assembled.halt (fuel := CYCLE_LIMIT) (by decide) (by
    rintro z out cost ⟨r, ⟨u, base, ⟨post, bound⟩, _, rfl, rfl⟩, rfl⟩ _
    refine ⟨path_ecall finish trivial rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
    · rfl
    · have lo : (finish.res.toState u).getMem 32#64 = r.extractLsb' 0 64 := post.raw0
      have hi : (finish.res.toState u).getMem 40#64 = r.extractLsb' 64 64 := post.raw1
      simp only [readOutput, hlay, m167Layout, readBuffer_pk_eq_pkRoot _ r lo hi]
    · simp only [ExecCost.add, COMPACT_KEYGEN_CYCLE_BOUND]
      omega
    · have fit : COMPACT_KEYGEN_CYCLE_BOUND < CYCLE_LIMIT := by decide
      simp only [ExecCost.add]
      unfold COMPACT_KEYGEN_CYCLE_BOUND at fit
      omega)

/-! ### Exported Keygen Refinement Theorems (matching `Machine/Refines.lean`) -/

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

theorem compactKeygen_byteSize : compactKeygenImage.byteSize = 436 :=
  CompactKeygen.compactKeygen_byteSize

theorem compactKeygen_output (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).output = some (evalWithAnswerFn h (keygenIdeal sk)) := by
  have h1 := eval_run_output sub .keygen sk h
  rw [himg] at h1
  obtain ⟨hexit, hread, _, _, _⟩ := (compactKeygen_execSim sub hlay himg sk).eval h
  rw [h1]
  simp only [hexit, ↓reduceIte, hread]
  exact congrArg some (eval_recKeygenM_eq_keygenIdeal h sk)

theorem compactKeygen_compressions (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions = KEYGEN_COMPS := by
  have h1 := eval_run_compressions sub .keygen sk h
  rw [himg] at h1
  obtain ⟨_, _, hcomp, _, _⟩ := (compactKeygen_execSim sub hlay himg sk).eval h
  exact h1.trans (hcomp.trans (compBlocks_recKeygenM h sk))

theorem compactKeygen_compBlocks (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions = compBlocks h (some <$> keygenIdeal sk) := by
  rw [compactKeygen_compressions sub hlay himg h sk, compBlocks_map, compBlocks_keygenIdeal]

theorem compactKeygen_calls (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    hashCalls h (Riscv.execute compactKeygenImage CYCLE_LIMIT (initialState sub .keygen sk)) =
      hashCalls h (keygenIdeal sk) :=
  ((compactKeygen_execSim sub hlay himg sk).hashCalls_eq h).trans
    (hashCalls_recKeygenM_eq_keygenIdeal h sk)

theorem compactKeygen_calls_run (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    hashCalls h (sub.run .keygen sk) = hashCalls h (keygenIdeal sk) := by
  have h1 := hashCalls_run sub .keygen sk h
  rw [himg] at h1
  exact h1.trans (compactKeygen_calls sub hlay himg h sk)

theorem compactKeygen_cycles_le (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles ≤ COMPACT_KEYGEN_CYCLE_BOUND := by
  have h1 := eval_run_cycles sub .keygen sk h
  rw [himg] at h1
  exact h1 ▸ ((compactKeygen_execSim sub hlay himg sk).eval h).2.2.2.1

theorem compactKeygen_cycles (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles sub .keygen sk h
  rw [himg] at h1
  exact h1 ▸ ((compactKeygen_execSim sub hlay himg sk).eval h).2.2.2.2

theorem compactKeygen_execute_cycles (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Riscv.execute compactKeygenImage CYCLE_LIMIT (initialState sub .keygen sk))).cycles <
      CYCLE_LIMIT :=
  ((compactKeygen_execSim sub hlay himg sk).eval h).2.2.2.2

theorem compactKeygen_termination (sub : Submission) (hlay : sub.layout = m167Layout)
    (himg : sub.image .keygen = compactKeygenImage) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).exit =
      .success := by
  rw [himg]
  exact ((compactKeygen_execSim sub hlay himg sk).eval h).1

end ShrincsGolfCandidate.M167_2832.Machine.CompactKeygenProof
