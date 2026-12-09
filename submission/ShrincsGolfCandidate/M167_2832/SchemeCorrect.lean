import ShrincsGolfCandidate.M167_2832.SchemeCorrectBgs

/-!
# `M167_2832` Full Ideal Scheme Correctness & `MemoPR` Domination (`SchemeCorrect.lean`)

Proves:
1. `eval_htLeafM_spec`, `eval_htLeafSkipM_eq`, `eval_buildL3HeapM_spec`, `eval_keygenIdeal`
2. `eval_htSubtreeM_spec`, `eval_signHtLayerM_spec`, `eval_signAttemptM_spec`
3. `MemoSound` & `queryTrace_signTryLoopMemo_sublist` → **`compBlocks_signIdeal_le_plain`**
4. **`honest_correct`**: whenever `evalWithAnswerFn h (signIdeal sk msg) = some sig`,
   `evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true`.
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode

/-! ### Small Helpers -/

private theorem nat_xor_one_self_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have hb := congrArg (fun x => x.testBit 0) h
  simp only [Nat.testBit_xor, Nat.testBit_one_zero] at hb
  cases n.testBit 0 <;> simp at hb

private theorem nat_xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.testBit_xor, Nat.testBit_one_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [h, show (n + 1) % 2 = 1 by omega]
    · rw [if_neg h, Nat.testBit_xor, Nat.testBit_one_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [show n % 2 = 1 by omega, show (n - 1) % 2 = 0 by omega]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by rw [Nat.testBit_succ]; simp
    simp only [Nat.testBit_xor, h1, Bool.xor_false]
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.testBit_succ, Nat.testBit_succ, show (n + 1) / 2 = n / 2 by omega]
    · rw [if_neg h, Nat.testBit_succ, Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]

private theorem nat_xor_one_lt_even {n m : Nat} (heven : m % 2 = 0) (hn : n < m) : n ^^^ 1 < m := by
  rw [nat_xor_one_eq]; split_ifs <;> omega

private theorem filterMap_eq_map_of_some {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ l, f x = some (g x)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons_some (h x List.mem_cons_self), List.map_cons,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem getD_cons_cons_sc {α : Type} (a b : α) (xs : List α) (n : Nat) (d : α) :
    (a :: b :: xs).getD (n + 2) d = xs.getD n d := rfl

theorem evalWithAnswerFn_searchLoop_some (h : Hash) {α : Type}
    (mkQ : Nat → Query) (dec : BitVec 256 → Option α) :
    ∀ rem ctr res,
      evalWithAnswerFn h (searchLoop mkQ dec rem ctr) = some res →
      ctr ≤ res.1 ∧ res.1 < ctr + rem ∧ dec (h (mkQ res.1)) = some res.2 := by
  intro rem
  induction rem with
  | zero => intro ctr res heq; simp [searchLoop] at heq
  | succ rem ih =>
    intro ctr res heq
    rw [searchLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : dec (h (mkQ ctr)) with
    | some v =>
      rw [hd, evalWithAnswerFn_pure] at heq
      injection heq with hres; subst hres
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr + 1) res heq
      exact ⟨by omega, by omega, h3⟩

/-- One step of the PIS-2 skip search (unfolding at `fuel + 1`). -/
theorem searchLoopSkip_succ {α : Type} (mkQ : Nat → Query) (dec : BitVec 256 → Option α)
    (ok : α → Bool) (rem ctr k : Nat) :
    WotsSkip.searchLoopSkip mkQ dec ok (rem + 1) ctr k =
      (hQuery (mkQ ctr) >>= fun ans =>
        match dec ans with
        | none => WotsSkip.searchLoopSkip mkQ dec ok rem (ctr + 1) k
        | some v =>
            if ok v then pure (some (ctr, v))
            else match k with
              | 0 => pure none
              | k' + 1 => WotsSkip.searchLoopSkip mkQ dec ok rem (ctr + 1) k') := by
  conv_lhs => rw [WotsSkip.searchLoopSkip.eq_def]
  rfl

/-- PIS-2 skip search: a returned hit lies in the counter window, decodes, and is skip-valid. -/
theorem evalWithAnswerFn_searchLoopSkip_some (h : Hash) {α : Type}
    (mkQ : Nat → Query) (dec : BitVec 256 → Option α) (ok : α → Bool) :
    ∀ rem ctr k res,
      evalWithAnswerFn h (WotsSkip.searchLoopSkip mkQ dec ok rem ctr k) = some res →
      ctr ≤ res.1 ∧ res.1 < ctr + rem ∧ dec (h (mkQ res.1)) = some res.2 ∧ ok res.2 = true := by
  intro rem
  induction rem with
  | zero => intro ctr k res heq; simp [WotsSkip.searchLoopSkip] at heq
  | succ rem ih =>
    intro ctr k res heq
    rw [searchLoopSkip_succ, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : dec (h (mkQ ctr)) with
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3, h4⟩ := ih (ctr + 1) k res heq
      exact ⟨by omega, by omega, h3, h4⟩
    | some v =>
      rw [hd] at heq
      dsimp only at heq
      by_cases hok : ok v = true
      · rw [if_pos hok, evalWithAnswerFn_pure] at heq
        injection heq with hres; subst hres
        exact ⟨le_rfl, by omega, hd, hok⟩
      · rw [if_neg hok] at heq
        cases k with
        | zero => simp [evalWithAnswerFn_pure] at heq
        | succ k' =>
          obtain ⟨h1, h2, h3, h4⟩ := ih (ctr + 1) k' res heq
          exact ⟨by omega, by omega, h3, h4⟩

theorem wotsValidX_ne_step1Slots' {l : Nat} {v : WotsDigits} (hv : wotsValidX l v)
    {c : Nat} (hc : c < htL l) (h1 : c ≠ step1Idx l v) (h2 : c ≠ step1Idx2 l v) :
    wotsNat v c ≠ htW l - 2 :=
  WotsCode.wotsValidX_ne_step1Slots hv hc h1 h2

/-! ### Canonical Deterministic WOTS+C Chain, Leaf & HT Tree Definitions -/

def htChainVal (h : Hash) (layer tree lf ch : Nat) : Nat → Nat → Node → Node
  | _, 0, nd => nd
  | st, rem + 1, nd =>
      let ans := h (wireF layer tree lf ch st nd)
      let nxt := if st = 0 then step1NodeOf ans else chainNodeOf ans
      htChainVal h layer tree lf ch (st + 1) rem nxt

private theorem eval_htChainM (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd,
      evalWithAnswerFn h (htChainM layer tree lf ch start steps nd) =
        htChainVal h layer tree lf ch start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; simp [htChainM, htChainVal]
  | succ steps ih =>
    intro start nd
    rw [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    rfl

private theorem htChainVal_add (h : Hash) (layer tree lf ch : Nat) :
    ∀ a b st nd,
      htChainVal h layer tree lf ch (st + a) b (htChainVal h layer tree lf ch st a nd) =
        htChainVal h layer tree lf ch st (a + b) nd := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainVal]
  | succ a ih =>
    intro b st nd
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [htChainVal]
    rw [show st + (a + 1) = (st + 1) + a by omega]
    exact ih b (st + 1) _

private theorem htChainVal_inChain (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps = 1 → start ≠ 0) →
      InChain (htChainVal h layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd h0 _; exact h0 rfl
  | succ steps ih =>
    intro start nd _ h1
    simp only [htChainVal]
    cases steps with
    | zero =>
      simp only [htChainVal, if_neg (h1 rfl)]
      exact inChain_chainNodeOf _
    | succ k =>
      exact ih (start + 1) _ (by omega) (by intro _; omega)

private theorem htChainVal_inStep1 (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, InStep1 nd → InStep1 (htChainVal h layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _ hnd; exact hnd
  | succ steps ih =>
    intro start nd _
    simp only [htChainVal]
    apply ih
    split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

/-- PIS-2 chain start of chain `ch` of a non-pad WOTS+C leaf: the cubic whose coefficients are the
    halves of PRF answers `0` and `1`, at `x_ch` (`pisStartOf`). Pad leaves use `htPadLeafRaw`. -/
def htSeedVal (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) : Node :=
  seedNode (pisStartOf (h (wirePrfHt layer tree lf 0 skSeed)) (h (wirePrfHt layer tree lf 1 skSeed)) ch)

/-- `htSeedVal` from the four coefficient halves of PRF answers `0` and `1` (for the PIS circuit relation). -/
theorem htSeedVal_eq_pisStart (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat)
    (a0 a1 a2 a3 : BitVec 128)
    (h0 : (h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 0 128 = a0)
    (h1 : (h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 128 128 = a1)
    (h2 : (h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 0 128 = a2)
    (h3 : (h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 128 128 = a3) :
    htSeedVal h skSeed layer tree lf ch = seedNode (pisStart a0 a1 a2 a3 ch) := by
  unfold htSeedVal pisStartOf
  rw [h0, h1, h2, h3]

def htLeafEnd (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) : Node :=
  htChainVal h layer tree lf ch 0 (htW layer - 1) (htSeedVal h skSeed layer tree lf ch)

def htLeafMid (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) (v : WotsDigits) : Node :=
  htChainVal h layer tree lf ch 0 ((htW layer - 1) - wotsNat v ch) (htSeedVal h skSeed layer tree lf ch)

def htLeafRaw (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) : BitVec 256 :=
  htLeafVal h layer tree lf ((List.range (htL layer)).map fun ch => htLeafEnd h skSeed layer tree lf ch)

def htPadLeafRaw (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) : BitVec 256 :=
  let prf := h (wirePrfHt layer tree lf 0 skSeed)
  htPadLeafVal h layer tree lf [seedNode (prf.extractLsb' 0 128), seedNode (prf.extractLsb' 128 128)]

def htTreeNode (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) : Nat → Nat → Node
  | 0, lf =>
      if lf < htN layer then merkleNodeOf (htLeafExtra layer) (htLeafRaw h skSeed layer tree lf)
      else merkleNodeOf (htLeafExtra layer) (htPadLeafRaw h skSeed layer tree lf)
  | k + 1, idx =>
      merkleNodeOf (htNodeExtra layer k) (htNodeVal h layer tree idx k
        (htTreeNode h skSeed layer tree k (2 * idx))
        (htTreeNode h skSeed layer tree k (2 * idx + 1)))

def htRoot3Raw (h : Hash) (skSeed : BitVec 128) : BitVec 256 :=
  h (wireH 3 0 0 8 (htTreeNode h skSeed 3 0 8 0) (htTreeNode h skSeed 3 0 8 1))

/-- Extra calls of the hypertree node at height `k` of layer `ly`. -/
def htHeightExtra (ly : Nat) : Nat → Nat
  | 0 => htLeafExtra ly
  | k + 1 => htNodeExtra ly k

/-- Extra calls of the sent authentication node at height `j + 1` of layer `ly`. -/
theorem wireMerkleExtra_ht {ly j : Nat} (hly : ly < 4) (hj : j < if ly < 3 then htHeight ly - 1 else 7) :
    wireMerkleExtra (htMerkleOff ly + j) = htHeightExtra ly (j + 1) := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [htHeight, Nat.reduceLT, ↓reduceIte, Nat.reduceSub] at hj <;>
    interval_cases j <;> rfl

private theorem htTreeNode_inMerkle (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ k idx, InMerkle (htHeightExtra layer k) (htTreeNode h skSeed layer tree k idx)
  | 0, lf => by unfold htTreeNode; split_ifs <;> exact inMerkle_merkleNodeOf _ _
  | _ + 1, _ => by unfold htTreeNode; exact inMerkle_merkleNodeOf _ _

/-! ### WOTS+C Leaf & `htLeafSkipM` Evaluation -/

private theorem eval_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hdig : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    evalWithAnswerFn h (htLeafOneChainM layer tree lf ch digs sd) =
      (htChainVal h layer tree lf ch 0 (htW layer - 1) sd,
       digs.map fun v => htChainVal h layer tree lf ch 0 ((htW layer - 1) - wotsNat v ch) sd) := by
  cases digs with
  | none => simp [htLeafOneChainM, eval_htChainM]
  | some v =>
    have hle := hdig v rfl
    simp only [htLeafOneChainM, evalWithAnswerFn_bind, eval_htChainM, evalWithAnswerFn_pure, Option.map_some]
    congr 1
    have hadd := htChainVal_add h layer tree lf ch ((htW layer - 1) - wotsNat v ch) (wotsNat v ch) 0 sd
    rw [Nat.zero_add, Nat.sub_add_cancel hle] at hadd
    exact hadd

private theorem map_range_succ_shift {β : Type} (f : Nat → β) (c rem : Nat) :
    (List.range (rem + 1)).map (fun j => f (c + j)) =
      f c :: (List.range rem).map (fun j => f (c + 1 + j)) := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j _
  congr 1; omega

private theorem eval_htLeafChainsM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits)
    (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem c endsAcc midsAcc, c + rem ≤ htL layer →
      evalWithAnswerFn h (htLeafChainsM layer tree lf
          ((h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 0 128)
          ((h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 128 128)
          ((h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 0 128)
          ((h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 128 128)
          digs rem c endsAcc midsAcc) =
        (endsAcc.reverse ++ (List.range rem).map (fun j => htLeafEnd h skSeed layer tree lf (c + j)),
         midsAcc.reverse ++ match digs with
          | none => []
          | some v => (List.range rem).map (fun j => htLeafMid h skSeed layer tree lf (c + j) v)) := by
  intro rem
  induction rem with
  | zero =>
    intro c endsAcc midsAcc _
    simp only [htLeafChainsM, evalWithAnswerFn_pure, List.range_zero, List.map_nil, List.append_nil]
    cases digs <;> simp
  | succ rem ih =>
    intro c endsAcc midsAcc hrem
    have hc : c < htL layer := by omega
    rw [htLeafChainsM, evalWithAnswerFn_bind,
      eval_htLeafOneChainM h _ _ _ _ _ _ (fun v hv => hdig v hv c hc)]
    dsimp only
    rw [ih (c + 1) _ _ (by omega),
      map_range_succ_shift (fun i => htLeafEnd h skSeed layer tree lf i) c rem]
    cases digs with
    | none =>
      simp only [Option.map_none, List.reverse_cons, List.append_assoc, List.singleton_append]
      all_goals rfl
    | some v =>
      simp only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [map_range_succ_shift (fun i => htLeafMid h skSeed layer tree lf i v) c rem]
      try simp only [List.cons_append, List.append_assoc, List.singleton_append]
      all_goals rfl

private theorem filterMap_range_lt {α : Type} (n m : Nat) (h : n ≤ m) (f : Nat → α) :
    (List.range m).filterMap (fun j => if j < n then some (f j) else none) = (List.range n).map f := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    by_cases hlt : m < n
    · have hn : n = m + 1 := by omega
      subst hn
      rw [if_pos (by omega), List.range_succ, List.map_append, List.map_singleton]
      congr 1
      have hfm : (List.range m).filterMap (fun j => if j < m + 1 then some (f j) else none) =
          (List.range m).filterMap (fun j => if j < m then some (f j) else none) := by
        apply List.filterMap_congr; intro j hj
        have hjm := List.mem_range.mp hj
        rw [if_pos (by omega), if_pos hjm]
      rw [hfm, ih m le_rfl]
    · rw [if_neg hlt, List.append_nil]
      exact ih n (by omega)

private theorem eval_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits)
    (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    evalWithAnswerFn h (htLeafPairsM skSeed layer tree lf digs) =
      ((List.range (htL layer)).map (fun c => htLeafEnd h skSeed layer tree lf c),
       match digs with
       | none => []
       | some v => (List.range (htL layer)).map (fun c => htLeafMid h skSeed layer tree lf c v)) := by
  unfold htLeafPairsM
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    eval_htLeafChainsM h skSeed layer tree lf digs hdig (htL layer) 0 [] [] (by omega)]
  cases digs <;> simp

theorem eval_htLeafM_spec (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits)
    (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    evalWithAnswerFn h (htLeafM skSeed layer tree lf digs) =
      (htLeafRaw h skSeed layer tree lf,
       match digs with
       | none => []
       | some v => (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v) := by
  unfold htLeafM
  rw [evalWithAnswerFn_bind, eval_htLeafPairsM h skSeed layer tree lf digs hdig]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_htLeafHashM, evalWithAnswerFn_pure]
  cases digs <;> simp only [htLeafRaw]

private theorem eval_htLeafSkipChainsM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (v : WotsDigits) :
    ∀ rem c midsAcc,
      evalWithAnswerFn h (htLeafSkipChainsM layer tree lf
          ((h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 0 128)
          ((h (wirePrfHt layer tree lf 0 skSeed)).extractLsb' 128 128)
          ((h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 0 128)
          ((h (wirePrfHt layer tree lf 1 skSeed)).extractLsb' 128 128)
          v rem c midsAcc) =
        midsAcc.reverse ++ (List.range rem).map (fun j => htLeafMid h skSeed layer tree lf (c + j) v) := by
  intro rem
  induction rem with
  | zero => intro c midsAcc; simp [htLeafSkipChainsM]
  | succ rem ih =>
    intro c midsAcc
    rw [htLeafSkipChainsM, evalWithAnswerFn_bind, eval_htChainM, ih (c + 1),
      map_range_succ_shift (fun i => htLeafMid h skSeed layer tree lf i v) c rem]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    all_goals rfl

theorem eval_htLeafSkipM_eq (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (v : WotsDigits) :
    evalWithAnswerFn h (htLeafSkipM skSeed layer tree lf v) =
      (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v := by
  unfold htLeafSkipM htLeafSkipPairsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [eval_htLeafSkipChainsM h skSeed layer tree lf v (htL layer) 0 []]
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add]

private theorem eval_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    evalWithAnswerFn h (htPadLeafM skSeed layer tree lf) = htPadLeafRaw h skSeed layer tree lf := by
  simp [htPadLeafM, htPadLeafRaw]

/-! ### `splitStep1Chain` & `htVerifyChainsM` Correctness -/

private def cntInRangeSC (s1a s1b base len : Nat) : Nat :=
  (if base ≤ s1a ∧ s1a < base + len then 1 else 0) +
  (if base ≤ s1b ∧ s1b < base + len then 1 else 0)

private theorem cntInRangeSC_le {s1a s1b : Nat} (hne : s1a ≠ s1b) (base len : Nat) :
    cntInRangeSC s1a s1b base len ≤ len := by
  unfold cntInRangeSC
  by_cases h0 : len = 0
  · subst h0; simp
  · by_cases h1 : len = 1
    · subst h1; split_ifs <;> omega
    · split_ifs <;> omega

private theorem filterMap_zipIdx_len {s1a s1b : Nat} (hne : s1a ≠ s1b) :
    ∀ (xs : List Node) (base : Nat),
      ((xs.zipIdx base).filterMap (fun (nd, c) => if c = s1a ∨ c = s1b then none else some nd)).length =
        xs.length - cntInRangeSC s1a s1b base xs.length := by
  intro xs; induction xs with
  | nil => intro base; simp [cntInRangeSC]
  | cons a tl ih =>
    intro base
    simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons]
    by_cases hb : base = s1a ∨ base = s1b
    · rw [if_pos hb, ih (base + 1)]
      have hcnt : cntInRangeSC s1a s1b base (tl.length + 1) =
          1 + cntInRangeSC s1a s1b (base + 1) tl.length := by
        unfold cntInRangeSC; rcases hb with rfl | rfl <;> (split_ifs <;> omega)
      rw [hcnt]; omega
    · rw [if_neg hb, List.length_cons, ih (base + 1)]
      have hcnt : cntInRangeSC s1a s1b base (tl.length + 1) =
          cntInRangeSC s1a s1b (base + 1) tl.length := by
        unfold cntInRangeSC; split_ifs <;> omega
      have hle := cntInRangeSC_le hne (base + 1) tl.length
      rw [hcnt]; omega

private theorem filterMap_zipIdx_mem {s1a s1b : Nat} :
    ∀ (xs : List Node) (base : Nat) {x : Node},
      x ∈ (xs.zipIdx base).filterMap (fun (nd, c) => if c = s1a ∨ c = s1b then none else some nd) →
      ∃ k < xs.length, base + k ≠ s1a ∧ base + k ≠ s1b ∧ x = xs.getD k 0 := by
  intro xs; induction xs with
  | nil => intro _ _ hx; simp at hx
  | cons a tl ih =>
    intro base x hx
    simp only [List.zipIdx_cons, List.filterMap_cons] at hx
    by_cases hb : base = s1a ∨ base = s1b
    · rw [if_pos hb] at hx
      obtain ⟨k, hk, h1, h2, h3⟩ := ih (base + 1) hx
      exact ⟨k + 1, by simp; omega, by omega, by omega, by simpa using h3⟩
    · rw [if_neg hb] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨0, by simp, fun h => hb (Or.inl (by omega)), fun h => hb (Or.inr (by omega)), by simp⟩
      · obtain ⟨k, hk, h1, h2, h3⟩ := ih (base + 1) hx'
        exact ⟨k + 1, by simp; omega, by omega, by omega, by simpa using h3⟩

private theorem filterMap_zipIdx_getD {s1a s1b : Nat} (hne : s1a ≠ s1b) :
    ∀ (xs : List Node) (base k : Nat),
      k < xs.length → base + k ≠ s1a → base + k ≠ s1b →
      ((xs.zipIdx base).filterMap (fun (nd, c) => if c = s1a ∨ c = s1b then none else some nd)).getD
          (k - cntInRangeSC s1a s1b base k) 0 = xs.getD k 0 := by
  intro xs; induction xs with
  | nil => intro _ _ hk; simp at hk
  | cons a tl ih =>
    intro base k hk hka hkb
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases hb : base = s1a ∨ base = s1b
    · rw [if_pos hb]
      cases k with
      | zero => rcases hb with rfl | rfl <;> omega
      | succ k' =>
        have hcnt : cntInRangeSC s1a s1b base (k' + 1) =
            1 + cntInRangeSC s1a s1b (base + 1) k' := by
          unfold cntInRangeSC; rcases hb with rfl | rfl <;> (split_ifs <;> omega)
        rw [hcnt, show k' + 1 - (1 + cntInRangeSC s1a s1b (base + 1) k') =
            k' - cntInRangeSC s1a s1b (base + 1) k' by omega]
        exact ih (base + 1) k' (by simp at hk; omega) (by omega) (by omega)
    · rw [if_neg hb]
      cases k with
      | zero => simp [cntInRangeSC]
      | succ k' =>
        have hcnt : cntInRangeSC s1a s1b base (k' + 1) =
            cntInRangeSC s1a s1b (base + 1) k' := by
          unfold cntInRangeSC; split_ifs <;> omega
        have hle := cntInRangeSC_le hne (base + 1) k'
        rw [hcnt, show k' + 1 - cntInRangeSC s1a s1b (base + 1) k' =
            (k' - cntInRangeSC s1a s1b (base + 1) k') + 1 by omega,
            List.getD_cons_succ, List.getD_cons_succ]
        exact ih (base + 1) k' (by simp at hk; omega) (by omega) (by omega)

private theorem splitStep1Chain_spec {ly : Nat} {v : WotsDigits} (hv : wotsValidX ly v)
    (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    let chs := (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c v
    let res := splitStep1Chain ly v chs
    let s1a := step1Idx ly v
    let s1b := step1Idx2 ly v
    res.1.length = htC ly ∧
    (∀ x ∈ res.1, InStep1 x) ∧
    res.2.length = htL ly - htC ly ∧
    (∀ x ∈ res.2, InChain x) ∧
    res.1.getD 0 0 = htLeafMid h skSeed ly tree lf s1a v ∧
    (htC ly = 2 → res.1.getD 1 0 = htLeafMid h skSeed ly tree lf s1b v) ∧
    (∀ c < htL ly, c ≠ s1a → c ≠ s1b →
      res.2.getD (c - cntInRangeSC s1a s1b 0 c) 0 = htLeafMid h skSeed ly tree lf c v) := by
  set chs := (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c v
  set s1a := step1Idx ly v
  set s1b := step1Idx2 ly v
  have hs1aLt : s1a < htL ly := step1Idx_lt ly v
  have hne : s1a ≠ s1b := step1Idx_ne_step1Idx2 ly v
  have hchsLen : chs.length = htL ly := by simp [chs]
  have hchsGet : ∀ c < htL ly, chs.getD c 0 = htLeafMid h skSeed ly tree lf c v := by
    intro c hc
    simp only [chs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
      Option.map_some, Option.getD_some]
  have hcntTot : cntInRangeSC s1a s1b 0 (htL ly) = htC ly := by
    unfold cntInRangeSC
    rcases htC_eq_one_or_two ly with hC | hC
    · have hs1bEq : s1b = htL ly := step1Idx2_eq_htL ly v (by omega)
      rw [hC, hs1bEq]; simp [hs1aLt]
    · have hs1bLt : s1b < htL ly := step1Idx2_lt ly v hC
      rw [hC]; simp [hs1aLt, hs1bLt]
  have hInS1 : ∀ c, InStep1 (htLeafMid h skSeed ly tree lf c v) := fun c => by
    unfold htLeafMid; apply htChainVal_inStep1; unfold htSeedVal; exact seedNode_inStep1 _
  have hInCh : ∀ c < htL ly, c ≠ s1a → c ≠ s1b → InChain (htLeafMid h skSeed ly tree lf c v) := by
    intro c hc h1 h2
    unfold htLeafMid
    have hne2 := wotsValidX_ne_step1Slots' hv hc h1 h2
    have hltW : wotsNat v c < htW ly := by
      have hL22 := htL_le_22 ly
      simpa [wotsNat, show c < 22 by omega] using hv.1.1 ⟨c, by omega⟩
    have hW2 := htW_ge_2 ly
    apply htChainVal_inChain
    · intro _; unfold htSeedVal; exact seedNode_inChain _
    · intro hst1; omega
  dsimp only [splitStep1Chain]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htC_eq_one_or_two ly with hC | hC <;> simp [hC]
  · intro x hx
    rcases htC_eq_one_or_two ly with hC | hC
    · rw [if_neg (by omega)] at hx
      have rfl_x : x = chs.getD s1a 0 := List.mem_singleton.mp hx
      rw [rfl_x, hchsGet s1a hs1aLt]; exact hInS1 s1a
    · rw [if_pos hC] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hchsGet s1a hs1aLt]; exact hInS1 s1a
      · rw [hchsGet s1b (step1Idx2_lt ly v hC)]; exact hInS1 s1b
  · rw [filterMap_zipIdx_len hne chs 0, hchsLen, hcntTot]
  · intro x hx
    obtain ⟨k, hk, hka, hkb, rfl⟩ := filterMap_zipIdx_mem chs 0 hx
    rw [hchsLen] at hk; simp only [Nat.zero_add] at hka hkb
    rw [hchsGet k hk]; exact hInCh k hk hka hkb
  · rcases htC_eq_one_or_two ly with hC | hC
    · rw [if_neg (by omega)]; simpa using hchsGet s1a hs1aLt
    · rw [if_pos hC]; simpa using hchsGet s1a hs1aLt
  · intro hC
    rw [if_pos hC]; simpa using hchsGet s1b (step1Idx2_lt ly v hC)
  · intro c hc hca hcb
    rw [filterMap_zipIdx_getD hne chs 0 c (by omega) (by omega) (by omega), hchsGet c hc]

private theorem htStep1Off_lt (ly : Nat) (hly : ly < 4) : htStep1Off ly < N_STEP1 := by
  have : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem htStep1Off_succ_lt (ly : Nat) (hly : ly < 4) : htStep1Off ly + 1 < N_STEP1 := by
  have : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem eval_htVerifyChainsM (h : Hash) (skSeed : BitVec 128) (ly tree lf chainOff : Nat)
    (hly : ly < 4) (v : WotsDigits) (hv : wotsValidX ly v) (p : ParsedSig)
    (hoff : chainOff + (htL ly - htC ly) ≤ N_CHAINS)
    (hs1a : p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩ =
      htLeafMid h skSeed ly tree lf (step1Idx ly v) v)
    (hs1b : htC ly = 2 →
      p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩ =
      htLeafMid h skSeed ly tree lf (step1Idx2 ly v) v)
    (hch : ∀ c < htL ly, c ≠ step1Idx ly v → c ≠ step1Idx2 ly v →
      ∀ hlt : chainOff + (c - cntInRangeSC (step1Idx ly v) (step1Idx2 ly v) 0 c) < N_CHAINS,
      p.chains ⟨chainOff + (c - cntInRangeSC (step1Idx ly v) (step1Idx2 ly v) 0 c), hlt⟩ =
        htLeafMid h skSeed ly tree lf c v) :
    ∀ rem c off acc, c + rem = htL ly →
      off = chainOff + (c - cntInRangeSC (step1Idx ly v) (step1Idx2 ly v) 0 c) →
      evalWithAnswerFn h (htVerifyChainsM ly tree lf (step1Idx ly v) (step1Idx2 ly v) chainOff v p rem c off acc) =
        acc.reverse ++ (List.range rem).map fun j => htLeafEnd h skSeed ly tree lf (c + j) := by
  set s1a := step1Idx ly v
  set s1b := step1Idx2 ly v
  have hne : s1a ≠ s1b := step1Idx_ne_step1Idx2 ly v
  intro rem
  induction rem with
  | zero => intro c off acc _ _; simp [htVerifyChainsM]
  | succ rem ih =>
    intro c off acc hcr hoffEq
    have hcLt : c < htL ly := by omega
    have hL22 := htL_le_22 ly
    have hleW : wotsNat v c ≤ htW ly - 1 := by
      have := hv.1.1 ⟨c, by omega⟩
      simp only [wotsNat, show c < 22 by omega, ↓reduceDIte]; omega
    rw [htVerifyChainsM, evalWithAnswerFn_bind, eval_htChainM]
    simp only [apply_ite Prod.fst, apply_ite Prod.snd]
    have hmidEq : (if c = s1a then
        if h1 : htStep1Off ly < N_STEP1 then p.step1 ⟨htStep1Off ly, h1⟩ else 0
      else if c = s1b then
        if h1 : htStep1Off ly + 1 < N_STEP1 then p.step1 ⟨htStep1Off ly + 1, h1⟩ else 0
      else if h2 : off < N_CHAINS then p.chains ⟨off, h2⟩ else 0) =
        htLeafMid h skSeed ly tree lf c v := by
      by_cases hca : c = s1a
      · rw [if_pos hca, dif_pos (htStep1Off_lt ly hly), hs1a, hca]
      · rw [if_neg hca]
        by_cases hcb : c = s1b
        · have hC2 : htC ly = 2 := by
            by_contra hne2
            have hs1bEq := step1Idx2_eq_htL ly v hne2
            omega
          rw [if_pos hcb, dif_pos (htStep1Off_succ_lt ly hly), hs1b hC2, hcb]
        · rw [if_neg hcb]
          have hremLt : c - cntInRangeSC s1a s1b 0 c < htL ly - htC ly := by
            have hcntTot : cntInRangeSC s1a s1b 0 (htL ly) = htC ly := by
              unfold cntInRangeSC
              rcases htC_eq_one_or_two ly with hC | hC
              · rw [hC, show s1b = htL ly from step1Idx2_eq_htL ly v (by omega)]
                simp [s1a, step1Idx_lt ly v]
              · rw [hC]
                simp [s1a, s1b, step1Idx_lt ly v, step1Idx2_lt ly v hC]
            have hdif : cntInRangeSC s1a s1b 0 (htL ly) - cntInRangeSC s1a s1b 0 c =
                cntInRangeSC s1a s1b c (htL ly - c) := by
              unfold cntInRangeSC; split_ifs <;> omega
            have hleR := cntInRangeSC_le hne c (htL ly - c)
            have hleC := cntInRangeSC_le hne 0 c
            have hgeC : cntInRangeSC s1a s1b 0 c ≤ cntInRangeSC s1a s1b 0 (htL ly) := by
              unfold cntInRangeSC; split_ifs <;> omega
            -- since c ≠ s1a and c ≠ s1b, cntInRangeSC s1a s1b c (htL ly - c) = cntInRangeSC s1a s1b (c+1) (htL ly - c - 1) ≤ htL ly - c - 1
            have hstepR : cntInRangeSC s1a s1b c (htL ly - c) =
                cntInRangeSC s1a s1b (c + 1) (htL ly - c - 1) := by
              unfold cntInRangeSC; split_ifs <;> omega
            have hleR1 := cntInRangeSC_le hne (c + 1) (htL ly - c - 1)
            omega
          have hoffLt : off < N_CHAINS := by omega
          rw [dif_pos hoffLt]
          have hfin : (⟨off, hoffLt⟩ : Fin N_CHAINS) =
              ⟨chainOff + (c - cntInRangeSC s1a s1b 0 c), by omega⟩ := Fin.ext hoffEq
          rw [hfin]
          exact hch c hcLt hca hcb (by omega)
    have hendEq : htChainVal h ly tree lf c (htW ly - 1 - wotsNat v c) (wotsNat v c)
        (htLeafMid h skSeed ly tree lf c v) = htLeafEnd h skSeed ly tree lf c := by
      unfold htLeafMid htLeafEnd
      have hadd := htChainVal_add h ly tree lf c (htW ly - 1 - wotsNat v c) (wotsNat v c) 0
        (htSeedVal h skSeed ly tree lf c)
      rw [Nat.zero_add, Nat.sub_add_cancel hleW] at hadd
      exact hadd
    have hoffNext : (if c = s1a then off else if c = s1b then off else off + 1) =
        chainOff + ((c + 1) - cntInRangeSC s1a s1b 0 (c + 1)) := by
      have hleC := cntInRangeSC_le hne 0 c
      rw [hoffEq]; unfold cntInRangeSC at hleC ⊢
      by_cases ha : c = s1a
      · rw [if_pos ha]; split_ifs <;> omega
      · rw [if_neg ha]
        by_cases hb : c = s1b
        · rw [if_pos hb]; split_ifs <;> omega
        · rw [if_neg hb]; split_ifs <;> omega
    rw [hmidEq, hendEq, ih (c + 1) _ _ (by omega) hoffNext]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rw [Nat.add_zero]
    · apply List.map_congr_left; intro j _
      simp only [Function.comp_def, show c + 1 + j = c + (j + 1) by omega]

/-! ### Upfront L3 Heap & Keygen Correctness -/

private theorem eval_buildL3LeavesM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc, rem ≤ 512 →
      evalWithAnswerFn h (buildL3LeavesM skSeed rem acc) =
        acc.reverse ++ (List.range rem).map fun j => htTreeNode h skSeed 3 0 0 ((512 - rem) + j) := by
  intro rem
  induction rem with
  | zero => intro acc _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc hrem
    rw [buildL3LeavesM]; dsimp only
    have hstep : evalWithAnswerFn h (if 512 - (rem + 1) < htN 3 then do
          let __x ← htLeafM skSeed 3 0 (512 - (rem + 1)) none
          let raw ← pure __x.1
          buildL3LeavesM skSeed rem (merkleNodeOf (htLeafExtra 3) raw :: acc)
        else do
          let raw ← htPadLeafM skSeed 3 0 (512 - (rem + 1))
          buildL3LeavesM skSeed rem (merkleNodeOf (htLeafExtra 3) raw :: acc)) =
        evalWithAnswerFn h (buildL3LeavesM skSeed rem (htTreeNode h skSeed 3 0 0 (512 - (rem + 1)) :: acc)) := by
      by_cases hlt : 512 - (rem + 1) < htN 3
      · rw [if_pos hlt, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed 3 0 _ none (fun _ h => by cases h),
          evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        unfold htTreeNode; rw [if_pos hlt]
      · rw [if_neg hlt, evalWithAnswerFn_bind, eval_htPadLeafM]
        unfold htTreeNode; rw [if_neg hlt]
    rw [hstep, ih _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    simp only [Function.comp_def, show 512 - rem + j = 512 - (rem + 1) + (j + 1) by omega]

private theorem eval_htMerklePairL3M (h : Hash) (k : Nat) :
    ∀ xs idx acc,
      evalWithAnswerFn h (htMerklePairL3M k idx xs acc) =
        acc.reverse ++ (List.range (xs.length / 2)).map fun j =>
          merkleNodeOf (htNodeExtra 3 k) (htNodeVal h 3 0 (idx + j) k (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0)) := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M]
  | singleton x => intro idx acc; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    rw [show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, list_range_succ_zero,
      List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_def]
    rw [show idx + 1 + j = idx + (j + 1) by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
      show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega, getD_cons_cons_sc, getD_cons_cons_sc]

def l3LevelList (h : Hash) (skSeed : BitVec 128) (k : Nat) : List Node :=
  (List.range (2 ^ (9 - k))).map fun idx => htTreeNode h skSeed 3 0 k idx

private theorem eval_buildL3LevelsM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem k acc, k + rem = 8 →
      evalWithAnswerFn h (buildL3LevelsM rem k (l3LevelList h skSeed k) acc) =
        acc.reverse ++ (List.range rem).map fun j => l3LevelList h skSeed (k + 1 + j) := by
  intro rem
  induction rem with
  | zero => intro k acc _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro k acc hk
    rw [buildL3LevelsM, evalWithAnswerFn_bind, eval_htMerklePairL3M]
    have hnxt : ([] : List Node).reverse ++
        (List.range ((l3LevelList h skSeed k).length / 2)).map (fun j =>
          merkleNodeOf (htNodeExtra 3 k) (htNodeVal h 3 0 (0 + j) k
            ((l3LevelList h skSeed k).getD (2 * j) 0)
            ((l3LevelList h skSeed k).getD (2 * j + 1) 0))) =
        l3LevelList h skSeed (k + 1) := by
      have hlen : (l3LevelList h skSeed k).length / 2 = 2 ^ (9 - (k + 1)) := by
        simp only [l3LevelList, List.length_map, List.length_range]
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      simp only [List.reverse_nil, List.nil_append, hlen]
      unfold l3LevelList
      apply List.map_congr_left; intro j hj
      have hjLt := List.mem_range.mp hj
      have h2j0 : 2 * j < 2 ^ (9 - k) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
      have h2j1 : 2 * j + 1 < 2 ^ (9 - k) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, List.getElem?_range h2j0, List.getElem?_range h2j1]
      rfl
    rw [hnxt, ih (k + 1) _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    simp only [Function.comp_def, show k + 1 + 1 + j = k + 1 + (j + 1) by omega]

def canonL3Heap (h : Hash) (skSeed : BitVec 128) : L3Heap :=
  ⟨(List.range 9).map fun k => l3LevelList h skSeed k⟩

theorem canonL3Heap_level_getD (h : Hash) (skSeed : BitVec 128) {k idx : Nat}
    (hk : k ≤ 8) (hidx : idx < 2 ^ (9 - k)) :
    ((canonL3Heap h skSeed).level k).getD idx 0 = htTreeNode h skSeed 3 0 k idx := by
  simp only [L3Heap.level, canonL3Heap, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : k < 9), Option.map_some, Option.getD_some,
    l3LevelList, List.getElem?_range hidx]

theorem eval_buildL3HeapM_spec (h : Hash) (skSeed : BitVec 128) (computeRoot : Bool) :
    evalWithAnswerFn h (buildL3HeapM skSeed computeRoot) =
      (canonL3Heap h skSeed, if computeRoot then some (htRoot3Raw h skSeed) else none) := by
  unfold buildL3HeapM
  rw [evalWithAnswerFn_bind, eval_buildL3LeavesM h skSeed 512 [] le_rfl]
  have hl0 : ([] : List Node).reverse ++ (List.range 512).map (fun j => htTreeNode h skSeed 3 0 0 (512 - 512 + j)) =
      l3LevelList h skSeed 0 := by
    unfold l3LevelList
    rw [show (2 ^ (9 - 0) : Nat) = 512 by decide]
    simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add]
  rw [hl0, evalWithAnswerFn_bind, eval_buildL3LevelsM h skSeed 8 0 [l3LevelList h skSeed 0] rfl]
  have hlvls : [l3LevelList h skSeed 0].reverse ++ (List.range 8).map (fun j => l3LevelList h skSeed (0 + 1 + j)) =
      (canonL3Heap h skSeed).levels := by
    unfold canonL3Heap
    conv_rhs => rw [show (9 : Nat) = 8 + 1 from rfl, list_range_succ_zero, List.map_cons, List.map_map]
    simp only [List.reverse_singleton, List.singleton_append, Nat.zero_add]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp_def, show 1 + j = j + 1 by omega]
  rw [hlvls]
  have htopL : (canonL3Heap h skSeed).topLeft = htTreeNode h skSeed 3 0 8 0 :=
    canonL3Heap_level_getD h skSeed le_rfl (by decide)
  have htopR : (canonL3Heap h skSeed).topRight = htTreeNode h skSeed 3 0 8 1 :=
    canonL3Heap_level_getD h skSeed le_rfl (by decide)
  cases computeRoot
  · simp [evalWithAnswerFn_pure]
  · simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM, htNodeVal_top, evalWithAnswerFn_pure,
      htopL, htopR, htRoot3Raw]

theorem eval_keygenIdeal (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) = pkRootOf (htRoot3Raw h (skSeedOf sk)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind, eval_buildL3HeapM_spec]
  simp [evalWithAnswerFn_pure]

theorem canonL3Heap_topSib (h : Hash) (skSeed : BitVec 128) {lf3 : Nat} (hlf3 : lf3 < 512) :
    (canonL3Heap h skSeed).topSib lf3 = htTreeNode h skSeed 3 0 8 ((lf3 / 2 ^ 8) ^^^ 1) := by
  unfold L3Heap.topSib L3Heap.topLeft L3Heap.topRight
  rw [canonL3Heap_level_getD h skSeed le_rfl (by decide : 0 < 2 ^ (9 - 8)),
    canonL3Heap_level_getD h skSeed le_rfl (by decide : 1 < 2 ^ (9 - 8))]
  have h01 : lf3 / 256 = 0 ∨ lf3 / 256 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### HT Subtree (`htSubtreeM`) & Layer Signing / Verification Correctness -/

theorem eval_htSubtreeM_spec (h : Hash) (skSeed : BitVec 128) (ly tree targetLf : Nat)
    (v : WotsDigits) (hv : wotsValidX ly v) (precompSib : Nat)
    (hnePre : targetLf ≠ precompSib) (htgtN : targetLf < htN ly) :
    ∀ k base, base % 2 ^ k = 0 →
      evalWithAnswerFn h (htSubtreeM skSeed ly tree targetLf v precompSib
          (htTreeNode h skSeed ly tree 0 precompSib) k base) =
        (htTreeNode h skSeed ly tree k (base / 2 ^ k),
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           (List.range k).map fun j => htTreeNode h skSeed ly tree j ((targetLf / 2 ^ j) ^^^ 1)
         else [],
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree targetLf c v)
         else none) := by
  intro k
  induction k with
  | zero =>
    intro base _
    simp only [htSubtreeM, pow_zero, Nat.div_one, List.range_zero, List.map_nil]
    have hdig : ∀ w, some v = some w → ∀ c < htL ly, wotsNat w c ≤ htW ly - 1 := by
      intro w hw c hc; injection hw with hw; subst hw
      have hL22 := htL_le_22 ly; have := hv.1.1 ⟨c, by omega⟩
      simp only [wotsNat, show c < 22 by omega, ↓reduceDIte]; omega
    by_cases hp : base = precompSib
    · rw [if_pos hp, evalWithAnswerFn_pure]
      have hnot : ¬ (base ≤ targetLf ∧ targetLf < base + 1) := by omega
      rw [if_neg hnot, if_neg hnot, hp]
    · rw [if_neg hp]
      by_cases hn : base < htN ly
      · rw [if_pos hn]
        by_cases ht : base = targetLf
        · rw [if_pos ht, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed ly tree base (some v) hdig,
            evalWithAnswerFn_pure, if_pos (by omega), if_pos (by omega)]
          simp only [htTreeNode, ht, htgtN, ↓reduceIte]
        · rw [if_neg ht, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed ly tree base none (fun _ h => by cases h),
            evalWithAnswerFn_pure, if_neg (by omega), if_neg (by omega)]
          simp only [htTreeNode, hn, ↓reduceIte]
      · rw [if_neg hn, evalWithAnswerFn_bind, eval_htPadLeafM, evalWithAnswerFn_pure,
          if_neg (by omega), if_neg (by omega)]
        simp only [htTreeNode, hn, ↓reduceIte]
  | succ k ih =>
    intro base hmod
    have hdiv2 : base / 2 ^ k = 2 * (base / 2 ^ (k + 1)) := by
      rw [pow_succ] at hmod ⊢
      have h1 : base = 2 ^ k * 2 * (base / (2 ^ k * 2)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      conv_lhs => rw [h1, show 2 ^ k * 2 * (base / (2 ^ k * 2)) = 2 ^ k * (2 * (base / (2 ^ k * 2))) by ring]
      exact Nat.mul_div_cancel_left _ (by positivity)
    have hmodL : base % 2 ^ k = 0 := by
      rw [pow_succ] at hmod
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right (2 ^ k) 2) (Nat.dvd_of_mod_eq_zero hmod))
    have hmodR : (base + 2 ^ k) % 2 ^ k = 0 := by
      rw [Nat.add_mod, hmodL, Nat.zero_add, Nat.mod_self, Nat.zero_mod]
    have hdivR : (base + 2 ^ k) / 2 ^ k = 2 * (base / 2 ^ (k + 1)) + 1 := by
      rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ k), hdiv2]
    rw [htSubtreeM, evalWithAnswerFn_bind, ih base hmodL]; dsimp only
    rw [evalWithAnswerFn_bind, ih (base + 2 ^ k) hmodR]; dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM]
    rw [hdiv2, hdivR]
    have hnd : merkleNodeOf (htNodeExtra ly k) (htNodeVal h ly tree (base / 2 ^ (k + 1)) k
        (htTreeNode h skSeed ly tree k (2 * (base / 2 ^ (k + 1))))
        (htTreeNode h skSeed ly tree k (2 * (base / 2 ^ (k + 1)) + 1))) =
        htTreeNode h skSeed ly tree (k + 1) (base / 2 ^ (k + 1)) := rfl
    rw [hnd]
    have hpow2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    by_cases hin : base ≤ targetLf ∧ targetLf < base + 2 * 2 ^ k
    · rw [if_pos hin]
      have hin' : base ≤ targetLf ∧ targetLf < base + 2 ^ (k + 1) := by rwa [← hpow2]
      by_cases hl : targetLf < base + 2 ^ k
      · rw [if_pos hl, evalWithAnswerFn_pure, if_pos ⟨hin.1, hl⟩, if_pos ⟨hin.1, hl⟩, if_pos hin', if_pos hin']
        have hb : base / 2 ^ k * 2 ^ k = base := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmodL)
        have hqt : targetLf / 2 ^ k = 2 * (base / 2 ^ (k + 1)) := by
          have hd : targetLf / 2 ^ k = base / 2 ^ k := by
            apply Nat.div_eq_of_lt_le
            · rw [hb]; exact hin.1
            · rw [Nat.add_mul, Nat.one_mul, hb]; exact hl
          rw [hd, hdiv2]
        have hsib : (targetLf / 2 ^ k) ^^^ 1 = 2 * (base / 2 ^ (k + 1)) + 1 := by
          rw [hqt, nat_xor_one_eq, if_pos (by omega)]
        simp only [List.range_succ, List.map_append, List.map_singleton, hsib]
      · rw [if_neg hl, evalWithAnswerFn_pure, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
          if_pos hin', if_pos hin']
        have hb : (base + 2 ^ k) / 2 ^ k * 2 ^ k = base + 2 ^ k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmodR)
        have hqt : targetLf / 2 ^ k = 2 * (base / 2 ^ (k + 1)) + 1 := by
          have hd : targetLf / 2 ^ k = (base + 2 ^ k) / 2 ^ k := by
            apply Nat.div_eq_of_lt_le
            · rw [hb]; omega
            · rw [Nat.add_mul, Nat.one_mul, hb]; omega
          rw [hd, hdivR]
        have hsib : (targetLf / 2 ^ k) ^^^ 1 = 2 * (base / 2 ^ (k + 1)) := by
          rw [hqt, nat_xor_one_eq, if_neg (by omega)]; omega
        simp only [List.range_succ, List.map_append, List.map_singleton, hsib]
    · rw [if_neg hin, evalWithAnswerFn_pure]
      have hin' : ¬ (base ≤ targetLf ∧ targetLf < base + 2 ^ (k + 1)) := by rwa [← hpow2]
      rw [if_neg hin', if_neg hin']

private theorem eval_htVerifyClimbM (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) :
    ∀ rem k authList lastRaw,
      (∀ j < rem, authList.getD (k + j) 0 = htTreeNode h skSeed ly tree (k + j) ((lf / 2 ^ (k + j)) ^^^ 1)) →
      let res := evalWithAnswerFn h (htVerifyClimbM ly tree authList rem k (lf / 2 ^ k)
        (htTreeNode h skSeed ly tree k (lf / 2 ^ k)) lastRaw)
      res.1 = htTreeNode h skSeed ly tree (k + rem) (lf / 2 ^ (k + rem)) ∧
      (rem > 0 → res.2 = htNodeVal h ly tree (lf / 2 ^ (k + rem)) (k + rem - 1)
        (htTreeNode h skSeed ly tree (k + rem - 1) (2 * (lf / 2 ^ (k + rem))))
        (htTreeNode h skSeed ly tree (k + rem - 1) (2 * (lf / 2 ^ (k + rem)) + 1))) := by
  intro rem
  induction rem with
  | zero => intro k authList lastRaw _; simp [htVerifyClimbM]
  | succ rem ih =>
    intro k authList lastRaw hauth
    rw [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM]
    have h0 := hauth 0 (by omega); rw [Nat.add_zero] at h0
    set idx := lf / 2 ^ k
    have hdiv : idx / 2 = lf / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hpair : (if idx % 2 = 0 then htTreeNode h skSeed ly tree k idx else authList.getD k 0) =
        htTreeNode h skSeed ly tree k (2 * (idx / 2)) ∧
      (if idx % 2 = 0 then authList.getD k 0 else htTreeNode h skSeed ly tree k idx) =
        htTreeNode h skSeed ly tree k (2 * (idx / 2) + 1) := by
      rw [h0, nat_xor_one_eq]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, if_pos he, if_pos he, show 2 * (idx / 2) = idx by omega]; exact ⟨rfl, rfl⟩
      · have hidx1 : 1 ≤ idx := Nat.pos_of_ne_zero (fun h0 => he (by simp [h0]))
        rw [if_neg he, if_neg he, if_neg he, show 2 * (idx / 2) = idx - 1 by omega,
          Nat.sub_add_cancel hidx1]; exact ⟨rfl, rfl⟩
    rw [hpair.1, hpair.2, hdiv]
    have hnxt : merkleNodeOf (htNodeExtra ly k) (htNodeVal h ly tree (lf / 2 ^ (k + 1)) k
        (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1))))
        (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1)) + 1))) =
        htTreeNode h skSeed ly tree (k + 1) (lf / 2 ^ (k + 1)) := rfl
    rw [hnxt]
    cases rem with
    | zero =>
      simp only [htVerifyClimbM, evalWithAnswerFn_pure,
        gt_iff_lt, Nat.zero_lt_succ, forall_const, true_and]
      rfl
    | succ rem' =>
      have hrec := ih (k + 1) authList
        (htNodeVal h ly tree (lf / 2 ^ (k + 1)) k
          (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1))))
          (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1)) + 1)))
        (fun j hj => by
          have := hauth (j + 1) (by omega)
          rwa [show k + (j + 1) = k + 1 + j by omega] at this)
      dsimp only at hrec
      have hidxEq : k + 1 + (rem' + 1) = k + (rem' + 1 + 1) := by omega
      rw [hidxEq] at hrec
      exact ⟨hrec.1, fun _ => hrec.2 (by omega)⟩

/-! ### Canonical HT Layer Search, Signing & Verification Bridge -/

def htCanonCur (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) : Nat → Node × Node
  | 0 => bgsTopPair h skSeed gd.posNat
  | ly + 1 =>
      (htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0,
       htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1)

def htCanonAuth0 (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) : Node :=
  htTreeNode h skSeed ly tree 0 (lf ^^^ 1)

/-- The layer search fails (PIS-2, SKIP SEMANTICS = B): `searchLoopSkip` returns `none`, i.e. the counter
    cap `htMaxCtr ly` is exhausted or the skip budget `SKIP_K` is exceeded. -/
def htLayerFailsAt (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) (curL curR : Node) : Prop :=
  evalWithAnswerFn h (WotsSkip.searchLoopSkip
    (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2)
    (WotsSkip.skipOK ly)
    (htMaxCtr ly) 0 WotsSkip.SKIP_K) = none

def htLayerFails3 (h : Hash) (skSeed : BitVec 128) (lf3 : Nat) : Prop :=
  htLayerFailsAt h skSeed 3 0 lf3
    (htTreeNode h skSeed 2 lf3 8 0) (htTreeNode h skSeed 2 lf3 8 1)

def htLayerFails2 (h : Hash) (skSeed : BitVec 128) (lf3 lf2 : Nat) : Prop :=
  htLayerFailsAt h skSeed 2 lf3 lf2
    (htTreeNode h skSeed 1 (lf2 + 512 * lf3) 9 0) (htTreeNode h skSeed 1 (lf2 + 512 * lf3) 9 1)

theorem gd_htTree_eq (gd : GoodDigest) :
    htTree 3 gd.posNat = 0 ∧
    htTree 2 gd.posNat = gd.lf3.val ∧
    htTree 1 gd.posNat = gd.lf2.val + 512 * gd.lf3.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htTree, htBitOffset, htHeight]
  refine ⟨by omega, by omega, by omega⟩

theorem gd_htLeafAt_lt (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

theorem htN_even (ly : Nat) : htN ly % 2 = 0 := by
  rcases ly with _ | _ | _ | _ | k <;> simp [htN]

theorem htN_le_pow_height {ly : Nat} (hly : ly < 4) : htN ly ≤ 2 ^ htHeight ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem eval_signHtLayerM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest)
    {ly : Nat} (hly : ly < 4) (curL curR : Node) :
    ∀ res, evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd ly curL curR) = res →
    match res with
    | none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
    | some (rCtr, a0Rem, s1Nds, restChs, midAuth, nextL, nextR) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        rCtr < htMaxCtr ly ∧
        a0Rem < htAuth0HiRadix ly * 2 ^ 104 ∧
        s1Nds.length = htC ly ∧
        (∀ x ∈ s1Nds, InStep1 x) ∧
        restChs.length = htL ly - htC ly ∧
        (∀ x ∈ restChs, InChain x) ∧
        midAuth.length = (if ly < 3 then htHeight ly - 1 else 7) ∧
        (∀ j < (if ly < 3 then htHeight ly - 1 else 7), InMerkle (wireMerkleExtra (htMerkleOff ly + j)) (midAuth.getD j 0)) ∧
        (ly < 3 → nextL = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) ∧
        (∀ p : ParsedSig,
          p.rHt ⟨ly, hly⟩ = rCtr →
          p.auth0Rem ⟨ly, hly⟩ = a0Rem →
          sliceStep1 p (htStep1Off ly) (htC ly) = s1Nds →
          sliceChains p (htChainOff ly) (htL ly - htC ly) = restChs →
          sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) = midAuth →
          evalWithAnswerFn h (verifyHtLayerM gd p ((canonL3Heap h skSeed).topSib gd.lf3.val) ly hly curL curR) =
            if ly < 3 then some ((nextL, nextR), 0) else some ((0, 0), htRoot3Raw h skSeed)) := by
  intro res hres; subst hres
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfN : lf < htN ly := gd_htLeafAt_lt gd hly
  have hlfPow : lf < 2 ^ htHeight ly := lt_of_lt_of_le hlfN (htN_le_pow_height hly)
  have hsibN : lf ^^^ 1 < htN ly := nat_xor_one_lt_even (htN_even ly) hlfN
  have hauth0Step : ∀ (jp : Node → OracleComp HashSpec (Option (Nat × Nat × List Node × List Node × List Node × Node × Node))),
      evalWithAnswerFn h (if ly = 3 then (pure ((canonL3Heap h skSeed).auth0 lf) >>= jp) else
        (htLeafM skSeed ly tree (lf ^^^ 1) none >>= fun x => pure (merkleNodeOf (htLeafExtra ly) x.1) >>= jp)) =
      evalWithAnswerFn h (jp (htCanonAuth0 h skSeed ly tree lf)) := by
    intro jp
    by_cases h3 : ly = 3
    · subst h3
      rw [if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold L3Heap.auth0 htCanonAuth0
      have htree3 : tree = 0 := (gd_htTree_eq gd).1
      have hsib512 : lf ^^^ 1 < 2 ^ (9 - 0) := lt_of_lt_of_le hsibN (by decide)
      rw [canonL3Heap_level_getD h skSeed (by decide) hsib512, htree3]
    · rw [if_neg h3, evalWithAnswerFn_bind,
        eval_htLeafM_spec h skSeed ly tree (lf ^^^ 1) none (fun _ h => by cases h),
        evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold htCanonAuth0 htTreeNode; rw [if_pos hsibN]
  have ha0M : InMerkle (htLeafExtra ly) (htCanonAuth0 h skSeed ly tree lf) := htTreeNode_inMerkle h skSeed ly tree 0 (lf ^^^ 1)
  unfold signHtLayerM; dsimp only
  rw [hauth0Step]; rw [evalWithAnswerFn_bind]
  cases hf : evalWithAnswerFn h (WotsSkip.searchLoopSkip
      (fun ctr => wireHWots ly tree lf ctr curL curR)
      (decodeHWotsTarget ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2)
      (WotsSkip.skipOK ly)
      (htMaxCtr ly) 0 WotsSkip.SKIP_K) with
  | none =>
    dsimp only; rw [evalWithAnswerFn_pure]; exact hf
  | some pW =>
    rcases pW with ⟨rCtr, wdigs⟩
    dsimp only
    obtain ⟨_, hrCtrLt, hdecTgt, _⟩ := evalWithAnswerFn_searchLoopSkip_some h _ _ _ _ 0 _ (rCtr, wdigs) hf
    rw [Nat.zero_add] at hrCtrLt
    have hdecCarry : decodeHWotsCarry ly (h (wireHWots ly tree lf rCtr curL curR)) =
        some (wdigs, (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2) :=
      (decodeHWotsTarget_some_iff ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2
        (h (wireHWots ly tree lf rCtr curL curR)) wdigs).mp hdecTgt
    have hv : wotsValidX ly wdigs :=
      ((decodeHWotsCarry_some_iff ly _ _ _).mp hdecCarry).1
    have hsp := splitStep1Chain_spec hv h skSeed tree lf
    dsimp only at hsp
    have hverifyChains : ∀ p : ParsedSig,
        sliceStep1 p (htStep1Off ly) (htC ly) = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs)).1 →
        sliceChains p (htChainOff ly) (htL ly - htC ly) = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs)).2 →
        evalWithAnswerFn h (htVerifyChainsM ly tree lf (step1Idx ly wdigs) (step1Idx2 ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []) =
          (List.range (htL ly)).map fun c => htLeafEnd h skSeed ly tree lf c := by
      intro p hs1P hchP
      have hoff : htChainOff ly + (htL ly - htC ly) ≤ N_CHAINS := by
        have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hs1aEq : p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩ =
          htLeafMid h skSeed ly tree lf (step1Idx ly wdigs) wdigs := by
        have h1 : (sliceStep1 p (htStep1Off ly) (htC ly)).getD 0 0 =
            p.step1 ⟨htStep1Off ly, htStep1Off_lt ly hly⟩ := by
          have hCpos := htC_pos ly
          simp only [sliceStep1, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hCpos, Option.map_some, Option.getD_some, Nat.add_zero,
            htStep1Off_lt ly hly, ↓reduceDIte]
        rw [← h1, hs1P]; exact hsp.2.2.2.2.1
      have hs1bEq : htC ly = 2 →
          p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩ =
          htLeafMid h skSeed ly tree lf (step1Idx2 ly wdigs) wdigs := by
        intro hC2
        have h1 : (sliceStep1 p (htStep1Off ly) (htC ly)).getD 1 0 =
            p.step1 ⟨htStep1Off ly + 1, htStep1Off_succ_lt ly hly⟩ := by
          simp only [sliceStep1, hC2, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by decide : 1 < 2), Option.map_some, Option.getD_some,
            htStep1Off_succ_lt ly hly, ↓reduceDIte]
        rw [← h1, hs1P]; exact hsp.2.2.2.2.2.1 hC2
      have hchEq : ∀ c < htL ly, c ≠ step1Idx ly wdigs → c ≠ step1Idx2 ly wdigs →
          ∀ hlt : htChainOff ly + (c - cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 c) < N_CHAINS,
          p.chains ⟨htChainOff ly + (c - cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 c), hlt⟩ =
            htLeafMid h skSeed ly tree lf c wdigs := by
        intro c hc hca hcb hlt
        set k := c - cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 c
        have hkLt : k < htL ly - htC ly := by
          have hne := step1Idx_ne_step1Idx2 ly wdigs
          have hcntTot : cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 (htL ly) = htC ly := by
            unfold cntInRangeSC
            rcases htC_eq_one_or_two ly with hC | hC
            · rw [hC, step1Idx2_eq_htL ly wdigs (by omega)]; simp [step1Idx_lt ly wdigs]
            · rw [hC]; simp [step1Idx_lt ly wdigs, step1Idx2_lt ly wdigs hC]
          have hdif : cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 (htL ly) -
              cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 c =
              cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) (c + 1) (htL ly - c - 1) := by
            unfold cntInRangeSC; split_ifs <;> omega
          have hleC := cntInRangeSC_le hne 0 c
          have hgeC : cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 c ≤
              cntInRangeSC (step1Idx ly wdigs) (step1Idx2 ly wdigs) 0 (htL ly) := by
            unfold cntInRangeSC; split_ifs <;> omega
          have hleR1 := cntInRangeSC_le hne (c + 1) (htL ly - c - 1)
          omega
        have h1 : (sliceChains p (htChainOff ly) (htL ly - htC ly)).getD k 0 =
            p.chains ⟨htChainOff ly + k, hlt⟩ := by
          simp only [sliceChains, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hkLt, Option.map_some, Option.getD_some, hlt, ↓reduceDIte]
        rw [← h1, hchP]; exact hsp.2.2.2.2.2.2 c hc hca hcb
      have hev := eval_htVerifyChainsM h skSeed ly tree lf (htChainOff ly) hly wdigs hv p hoff hs1aEq hs1bEq hchEq
        (htL ly) 0 (htChainOff ly) [] (Nat.zero_add _) (by simp [cntInRangeSC])
      simpa only [List.reverse_nil, List.nil_append, Nat.zero_add] using hev
    by_cases hlt3 : ly < 3
    · rw [if_pos hlt3]
      have hht2 : 2 ≤ htHeight ly := by
        have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      set hh := htHeight ly
      set half := 2 ^ (hh - 1)
      have hhalf2 : 2 * half = 2 ^ hh := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hca0 : htCanonAuth0 h skSeed ly tree lf = htTreeNode h skSeed ly tree 0 (lf ^^^ 1) := rfl
      rw [evalWithAnswerFn_bind]
      have hsubL := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) 0 (Nat.zero_mod _)
      have hsubR := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) half (Nat.mod_self _)
      rw [← hca0] at hsubL hsubR
      rw [hsubL]; dsimp only
      rw [evalWithAnswerFn_bind, hsubR]; dsimp only
      rw [evalWithAnswerFn_pure]
      have hdiv0 : 0 / half = 0 := Nat.zero_div _
      have hdiv1 : half / half = 1 := Nat.div_self (by positivity)
      rw [hdiv0, hdiv1]
      have hchList : (if lf < half then
            if 0 ≤ lf ∧ lf < 0 + half then some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs) else none
          else
            if half ≤ lf ∧ lf < half + half then some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs) else none).getD [] =
          (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs := by
        split_ifs <;> simp at * <;> omega
      have hauthEq : ((if lf < half then
            if 0 ≤ lf ∧ lf < 0 + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []
          else
            if half ≤ lf ∧ lf < half + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []) ++
            [if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0]).drop 1 =
          ((List.range (hh - 2)).map fun j => htTreeNode h skSeed ly tree (j + 1) ((lf / 2 ^ (j + 1)) ^^^ 1)) ++
            [if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0] := by
        have hif : (if lf < half then
              if 0 ≤ lf ∧ lf < 0 + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []
            else
              if half ≤ lf ∧ lf < half + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []) =
            (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) := by
          split_ifs <;> first | rfl | omega
        rw [hif, show hh - 1 = (hh - 2) + 1 by omega, list_range_succ_zero, List.map_cons, List.map_map,
          List.cons_append, List.drop_succ_cons, List.drop_zero]
        rfl
      rw [hchList, hauthEq]
      refine ⟨by rw [htLayerFailsAt, hf]; simp, hrCtrLt, auth0Strip_rem_lt hly ha0M, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1,
        by simp [hlt3]; omega, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
      · intro j hj
        rw [wireMerkleExtra_ht hly hj]
        rw [if_pos hlt3] at hj
        change j < hh - 1 at hj
        by_cases hjt : j < hh - 2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hjt), List.getElem?_map,
            List.getElem?_range hjt, Option.map_some, Option.getD_some]
          exact htTreeNode_inMerkle _ _ _ _ _ _
        · have hjE : j = hh - 2 := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hjE])]
          simp only [List.length_map, List.length_range, hjE, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [show hh - 2 + 1 = hh - 1 by omega]
          split_ifs <;> exact htTreeNode_inMerkle _ _ _ _ _ _
      · intro p hrP ha0P hs1P hchP hmkP
        simp only [hlt3, ↓reduceIte] at hmkP ⊢
        unfold verifyHtLayerM; dsimp only
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hrP, hdecCarry]
        dsimp only
        rw [ha0P, auth0Reconstruct_strip ly ha0M]
        dsimp only
        rw [evalWithAnswerFn_bind, hverifyChains p hs1P hchP, evalWithAnswerFn_bind, evalWithAnswerFn_htLeafHashM,
          if_pos hlt3]
        have hlfM : merkleNodeOf (htLeafExtra ly) (htLeafVal h ly tree lf ((List.range (htL ly)).map fun c => htLeafEnd h skSeed ly tree lf c)) =
            htTreeNode h skSeed ly tree 0 lf := by
          unfold htTreeNode; rw [if_pos hlfN]; rfl
        rw [hlfM, evalWithAnswerFn_bind]
        have hmkSub : ∀ j < hh - 1,
            (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)).getD (0 + j) 0 =
              htTreeNode h skSeed ly tree (0 + j) ((lf / 2 ^ (0 + j)) ^^^ 1) := by
          intro j hj
          cases j with
          | zero => simp [htCanonAuth0]
          | succ j' =>
            have hj' : j' < hh - 2 := by omega
            have h1 : (sliceMerkle p (htMerkleOff ly) (hh - 2)).getD j' 0 =
                (sliceMerkle p (htMerkleOff ly) (hh - 1)).getD j' 0 := by
              simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj', List.getElem?_range (by omega : j' < hh - 1), Option.map_some, Option.getD_some]
            rw [Nat.zero_add, List.getD_cons_succ, h1, hmkP, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp; exact hj'), List.getElem?_map, List.getElem?_range hj']
            rfl
        have hcl := eval_htVerifyClimbM h skSeed ly tree lf (hh - 1) 0 _ 0 hmkSub
        simp only [pow_zero, Nat.div_one, Nat.zero_add] at hcl
        have hcl1 : (evalWithAnswerFn h (htVerifyClimbM ly tree
              (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)) (hh - 1) 0 lf
              (htTreeNode h skSeed ly tree 0 lf) 0)).1 =
            htTreeNode h skSeed ly tree (hh - 1) (lf / half) := hcl.1
        rcases hclRes : evalWithAnswerFn h (htVerifyClimbM ly tree
            (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)) (hh - 1) 0 lf
            (htTreeNode h skSeed ly tree 0 lf) 0) with ⟨curH, _⟩
        rw [hclRes] at hcl1; simp only [] at hcl1 ⊢
        rw [evalWithAnswerFn_pure, hcl1]
        have htopLt : htMerkleOff ly + (hh - 2) < N_MERKLE_UNCARRY := by
          have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by omega
          rcases hcases with rfl | rfl | rfl <;> decide
        have htopS : (if ht : htMerkleOff ly + (hh - 2) < N_MERKLE_UNCARRY then p.merkle ⟨htMerkleOff ly + (hh - 2), ht⟩ else 0) =
            if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0 := by
          rw [dif_pos htopLt]
          have h2 : (sliceMerkle p (htMerkleOff ly) (hh - 1)).getD (hh - 2) 0 =
              p.merkle ⟨htMerkleOff ly + (hh - 2), htopLt⟩ := by
            simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range (by omega : hh - 2 < hh - 1), Option.map_some, Option.getD_some,
              htopLt, ↓reduceDIte]
          rw [← h2, hmkP, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_singleton,
            ↓reduceIte, Option.getD_some]
        rw [htopS]
        by_cases hlfH : lf < half
        · have hd0 : lf / half = 0 := Nat.div_eq_of_lt hlfH
          have hd0' : gd.htLeafAt ly / 2 ^ (htHeight ly - 1) = 0 := hd0
          simp [hlfH, hd0, hd0']
        · have hd1 : lf / half = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hd1' : gd.htLeafAt ly / 2 ^ (htHeight ly - 1) = 1 := hd1
          simp [hlfH, hd1, hd1']
    · have hly3 : ly = 3 := by omega
      subst hly3
      have htree3 : tree = 0 := (gd_htTree_eq gd).1
      have htree3' : htTree 3 gd.posNat = 0 := htree3
      have hlf3Eq : lf = gd.lf3.val := rfl
      rw [htree3] at hsp hverifyChains
      rw [if_neg (by decide : ¬ (3 < 3)), evalWithAnswerFn_bind, eval_htLeafSkipM_eq, evalWithAnswerFn_pure]
      have hmidLen : ((canonL3Heap h skSeed).authMid lf).length = 7 := by simp [L3Heap.authMid]
      refine ⟨by rw [htLayerFailsAt, hf]; simp, hrCtrLt, auth0Strip_rem_lt (by decide) ha0M,
        hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, by simp [L3Heap.authMid], ?_, fun h => by omega, ?_⟩
      · intro j hj
        rw [wireMerkleExtra_ht (by decide) hj]
        rw [if_neg (by decide)] at hj
        rw [L3Heap.authMid, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
        have hidx : (lf / 2 ^ (j + 1)) ^^^ 1 < 2 ^ (9 - (j + 1)) := by
          have hlt : lf / 2 ^ (j + 1) < 2 ^ (9 - (j + 1)) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j + 1) + (j + 1) = 9 by omega]
            exact hlfPow
          have hev : 2 ^ (9 - (j + 1)) % 2 = 0 := by
            rw [show 9 - (j + 1) = (8 - (j + 1)) + 1 by omega, pow_succ]; omega
          exact nat_xor_one_lt_even hev hlt
        rw [canonL3Heap_level_getD h skSeed (by omega) hidx]
        exact htTreeNode_inMerkle _ _ _ _ _ _
      · intro p hrP ha0P hs1P hchP hmkP
        simp only [show ¬ (3 < 3) by decide, ↓reduceIte] at hmkP ⊢
        unfold verifyHtLayerM; dsimp only
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hrP, hdecCarry]
        dsimp only
        rw [ha0P, auth0Reconstruct_strip 3 ha0M]
        dsimp only
        rw [htree3, htree3']
        rw [evalWithAnswerFn_bind, hverifyChains p hs1P hchP, evalWithAnswerFn_bind, evalWithAnswerFn_htLeafHashM,
          if_neg (by decide : ¬ (3 < 3))]
        have hlfM : merkleNodeOf (htLeafExtra 3) (htLeafVal h 3 0 lf ((List.range (htL 3)).map fun c => htLeafEnd h skSeed 3 0 lf c)) =
            htTreeNode h skSeed 3 0 0 lf := by
          unfold htTreeNode; rw [if_pos hlfN]; rfl
        rw [hlfM, evalWithAnswerFn_bind]
        have hmkSub : ∀ j < 9,
            (htCanonAuth0 h skSeed 3 0 lf :: sliceMerkle p (htMerkleOff 3) 7 ++ [(canonL3Heap h skSeed).topSib gd.lf3.val]).getD (0 + j) 0 =
              htTreeNode h skSeed 3 0 (0 + j) ((lf / 2 ^ (0 + j)) ^^^ 1) := by
          intro j hj
          cases j with
          | zero => simp [htCanonAuth0]
          | succ j' =>
            simp only [Nat.zero_add, List.cons_append, List.getD_cons_succ, hmkP]
            by_cases hj7 : j' < 7
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp only [L3Heap.authMid, List.length_map, List.length_range]; exact hj7)]
              simp only [L3Heap.authMid, List.getElem?_map, List.getElem?_range hj7, Option.map_some, Option.getD_some]
              have hidx : (lf / 2 ^ (j' + 1)) ^^^ 1 < 2 ^ (9 - (j' + 1)) := by
                have hlt : lf / 2 ^ (j' + 1) < 2 ^ (9 - (j' + 1)) := by
                  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j' + 1) + (j' + 1) = 9 by omega]
                  exact hlfPow
                have hev : 2 ^ (9 - (j' + 1)) % 2 = 0 := by
                  rw [show 9 - (j' + 1) = (8 - (j' + 1)) + 1 by omega, pow_succ]; omega
                exact nat_xor_one_lt_even hev hlt
              exact canonL3Heap_level_getD h skSeed (by omega) hidx
            · have hj8 : j' = 7 := by omega
              subst hj8
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp only [L3Heap.authMid, List.length_map, List.length_range]; exact le_rfl)]
              simp only [L3Heap.authMid, List.length_map, List.length_range, Nat.sub_self,
                List.getElem?_singleton, ↓reduceIte, Option.getD_some, ← hlf3Eq]
              exact canonL3Heap_topSib h skSeed hlfPow
        have hcl := eval_htVerifyClimbM h skSeed 3 0 lf 9 0 _ 0 hmkSub
        simp only [pow_zero, Nat.div_one, Nat.zero_add] at hcl
        have hdiv512 : lf / 2 ^ 9 = 0 := Nat.div_eq_of_lt hlfPow
        have hcl2 := hcl.2 (by decide)
        rw [hdiv512] at hcl2
        rcases hclRes : evalWithAnswerFn h (htVerifyClimbM 3 0
            (htCanonAuth0 h skSeed 3 0 lf :: sliceMerkle p (htMerkleOff 3) 7 ++ [(canonL3Heap h skSeed).topSib gd.lf3.val])
            9 0 lf (htTreeNode h skSeed 3 0 0 lf) 0) with ⟨_, finalRaw⟩
        rw [hclRes] at hcl2; simp only [] at hcl2 ⊢
        rw [evalWithAnswerFn_pure, hcl2]; rfl

/-! ### `signAttemptM` Verification & `MemoPR` Failure Soundness -/

private theorem sliceStep1_append_eq {a b c d e : List Node} :
    let all := a ++ b ++ c ++ d ++ e
    let p_step1 : Fin N_STEP1 → Node := fun i => all.getD i.val 0
    (∀ off len (xs : List Node),
      off + len ≤ N_STEP1 →
      xs.length = len →
      (∀ k < len, all.getD (off + k) 0 = xs.getD k 0) →
      (List.range len).map (fun i => if h : off + i < N_STEP1 then p_step1 ⟨off + i, h⟩ else 0) = xs) := by
  intro all p_step1 off len xs hle hlen hget
  apply List.ext_getElem (by simp [hlen])
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range, show off + k < N_STEP1 by omega, ↓reduceDIte, p_step1]
  have hg := hget k hk1
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] using hg

private theorem getD_append5_s1 {a b c d e : List Node}
    (ha : a.length = 1) (hb : b.length = 2) (hc : c.length = 2) (hd : d.length = 1) (he : e.length = 2) :
    let all := a ++ b ++ c ++ d ++ e
    all.length = N_STEP1 ∧
    (∀ k < 1, all.getD (0 + k) 0 = a.getD k 0) ∧
    (∀ k < 2, all.getD (1 + k) 0 = b.getD k 0) ∧
    (∀ k < 2, all.getD (3 + k) 0 = c.getD k 0) ∧
    (∀ k < 1, all.getD (5 + k) 0 = d.getD k 0) ∧
    (∀ k < 2, all.getD (6 + k) 0 = e.getD k 0) := by
  refine ⟨by simp [ha, hb, hc, hd, he, N_STEP1], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 3 + k - 1 = 2 + k by omega,
      List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 5 + k - 1 = 4 + k by omega,
      List.getElem?_append_right (by omega), hb, show 4 + k - 2 = 2 + k by omega,
      List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 6 + k - 1 = 5 + k by omega,
      List.getElem?_append_right (by omega), hb, show 5 + k - 2 = 3 + k by omega,
      List.getElem?_append_right (by omega), hc, show 3 + k - 2 = 1 + k by omega,
      List.getElem?_append_right (by omega), hd, Nat.add_sub_cancel_left]

private theorem sliceChains_append_eq {a b c d e : List Node} :
    let all := a ++ b ++ c ++ d ++ e
    let p_chains : Fin N_CHAINS → Node := fun i => all.getD i.val 0
    (∀ off len (xs : List Node),
      off + len ≤ N_CHAINS →
      xs.length = len →
      (∀ k < len, all.getD (off + k) 0 = xs.getD k 0) →
      (List.range len).map (fun i => if h : off + i < N_CHAINS then p_chains ⟨off + i, h⟩ else 0) = xs) := by
  intro all p_chains off len xs hle hlen hget
  apply List.ext_getElem (by simp [hlen])
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range, show off + k < N_CHAINS by omega, ↓reduceDIte, p_chains]
  have hg := hget k hk1
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] using hg

private theorem getD_append5 {a b c d e : List Node}
    (ha : a.length = 46) (hb : b.length = 20) (hc : c.length = 20) (hd : d.length = 19) (he : e.length = 20) :
    let all := a ++ b ++ c ++ d ++ e
    all.length = N_CHAINS ∧
    (∀ k < 46, all.getD (0 + k) 0 = a.getD k 0) ∧
    (∀ k < 20, all.getD (46 + k) 0 = b.getD k 0) ∧
    (∀ k < 20, all.getD (66 + k) 0 = c.getD k 0) ∧
    (∀ k < 19, all.getD (86 + k) 0 = d.getD k 0) ∧
    (∀ k < 20, all.getD (105 + k) 0 = e.getD k 0) := by
  refine ⟨by simp [ha, hb, hc, hd, he, N_CHAINS], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 66 + k - 46 = 20 + k by omega,
      List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 86 + k - 46 = 40 + k by omega,
      List.getElem?_append_right (by omega), hb, show 40 + k - 20 = 20 + k by omega,
      List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 105 + k - 46 = 59 + k by omega,
      List.getElem?_append_right (by omega), hb, show 59 + k - 20 = 39 + k by omega,
      List.getElem?_append_right (by omega), hc, show 39 + k - 20 = 19 + k by omega,
      List.getElem?_append_right (by omega), hd, Nat.add_sub_cancel_left]

private theorem getD_append5_mk {a b c d e : List Node}
    (ha : a.length = 4) (hb : b.length = 9) (hc : c.length = 9) (hd : d.length = 8) (he : e.length = 7) :
    let all := a ++ b ++ c ++ d ++ e
    all.length = N_MERKLE_UNCARRY ∧
    (∀ k < 4, all.getD (0 + k) 0 = a.getD k 0) ∧
    (∀ k < 9, all.getD (4 + k) 0 = b.getD k 0) ∧
    (∀ k < 9, all.getD (13 + k) 0 = c.getD k 0) ∧
    (∀ k < 8, all.getD (22 + k) 0 = d.getD k 0) ∧
    (∀ k < 7, all.getD (30 + k) 0 = e.getD k 0) := by
  refine ⟨by simp [ha, hb, hc, hd, he, N_MERKLE_UNCARRY], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 13 + k - 4 = 9 + k by omega,
      List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 22 + k - 4 = 18 + k by omega,
      List.getElem?_append_right (by omega), hb, show 18 + k - 9 = 9 + k by omega,
      List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 30 + k - 4 = 26 + k by omega,
      List.getElem?_append_right (by omega), hb, show 26 + k - 9 = 17 + k by omega,
      List.getElem?_append_right (by omega), hc, show 17 + k - 9 = 8 + k by omega,
      List.getElem?_append_right (by omega), hd, Nat.add_sub_cancel_left]

theorem eval_signAttemptM_spec (h : Hash) (skSeed : BitVec 128) (msg : Message) (r : RVal) (gd : GoodDigest) :
    ∀ res, evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = res →
    match res with
    | Sum.inl failedLayer =>
        (failedLayer = 3 → htLayerFails3 h skSeed gd.lf3.val) ∧
        (failedLayer = 2 → htLayerFails2 h skSeed gd.lf3.val gd.lf2.val)
    | Sum.inr sig =>
        (¬ htLayerFails3 h skSeed gd.lf3.val ∧ ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val) ∧
        (decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2) (h (wireHMsg r msg)) = some gd →
          evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true) := by
  intro res hres; subst hres
  obtain ⟨hbgsTop, hbgsS1, hbgsELen, hbgsECh, hbgsMLen, hbgsMMk, hbgsVFn⟩ := eval_bgsSignFtsM_spec h skSeed gd
  unfold signAttemptM; dsimp only
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bgsRes at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rcases bgsRes with ⟨⟨bgsL, bgsR⟩, step1G, bgsEdges, bgsMk⟩
  dsimp only at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rw [evalWithAnswerFn_bind]
  generalize hs0 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 0 bgsL bgsR) = res0
  have hl0 := eval_signHtLayerM_spec h skSeed gd (by decide : 0 < 4) bgsL bgsR res0 hs0
  clear hs0
  cases res0 with
  | none =>
    rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
  | some o0 =>
    rcases o0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    dsimp only at hl0
    have hr0Lt := hl0.2.1; have ha0Lt := hl0.2.2.1; have hs0Len := hl0.2.2.2.1; have hs0S1 := hl0.2.2.2.2.1
    have hc0Len := hl0.2.2.2.2.2.1; have hc0Ch := hl0.2.2.2.2.2.2.1
    have hm0Len := hl0.2.2.2.2.2.2.2.1; have hm0Mk := hl0.2.2.2.2.2.2.2.2.1
    have hv0Fn := hl0.2.2.2.2.2.2.2.2.2.2
    clear hl0
    rw [evalWithAnswerFn_bind]
    generalize hs1 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 1 l0 r0n) = res1
    have hl1 := eval_signHtLayerM_spec h skSeed gd (by decide : 1 < 4) l0 r0n res1 hs1
    clear hs1
    cases res1 with
    | none =>
      rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
    | some o1 =>
      rcases o1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      dsimp only at hl1
      have hr1Lt := hl1.2.1; have ha1Lt := hl1.2.2.1; have hs1Len := hl1.2.2.2.1; have hs1S1 := hl1.2.2.2.2.1
      have hc1Len := hl1.2.2.2.2.2.1; have hc1Ch := hl1.2.2.2.2.2.2.1
      have hm1Len := hl1.2.2.2.2.2.2.2.1; have hm1Mk := hl1.2.2.2.2.2.2.2.2.1
      have hl1Top := hl1.2.2.2.2.2.2.2.2.2.1 (by decide)
      have hv1Fn := hl1.2.2.2.2.2.2.2.2.2.2
      clear hl1
      rw [evalWithAnswerFn_bind]
      generalize hs2 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 2 l1 r1n) = res2
      have hl2 := eval_signHtLayerM_spec h skSeed gd (by decide : 2 < 4) l1 r1n res2 hs2
      clear hs2
      cases res2 with
      | none =>
        rw [evalWithAnswerFn_pure]; dsimp only
        refine ⟨(fun he => by cases he), fun _ => ?_⟩
        unfold htLayerFails2
        rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hl2
        exact hl2
      | some o2 =>
        rcases o2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        dsimp only at hl2
        have hnot2Raw := hl2.1; have hr2Lt := hl2.2.1; have ha2Lt := hl2.2.2.1; have hs2Len := hl2.2.2.2.1; have hs2S1 := hl2.2.2.2.2.1
        have hc2Len := hl2.2.2.2.2.2.1; have hc2Ch := hl2.2.2.2.2.2.2.1
        have hm2Len := hl2.2.2.2.2.2.2.2.1; have hm2Mk := hl2.2.2.2.2.2.2.2.2.1
        have hl2Top := hl2.2.2.2.2.2.2.2.2.2.1 (by decide)
        have hv2Fn := hl2.2.2.2.2.2.2.2.2.2.2
        clear hl2
        rw [evalWithAnswerFn_bind]
        generalize hs3 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 3 l2 r2n) = res3
        have hl3 := eval_signHtLayerM_spec h skSeed gd (by decide : 3 < 4) l2 r2n res3 hs3
        clear hs3
        cases res3 with
        | none =>
          rw [evalWithAnswerFn_pure]; dsimp only
          refine ⟨fun _ => ?_, (fun he => by cases he)⟩
          unfold htLayerFails3
          rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hl3
          exact hl3
        | some o3 =>
          rcases o3 with ⟨r3, a3, s3, c3, m3, _, _⟩
          dsimp only at hl3
          have hnot3Raw := hl3.1; have hr3Lt := hl3.2.1; have ha3Lt := hl3.2.2.1; have hs3Len := hl3.2.2.2.1; have hs3S1 := hl3.2.2.2.2.1
          have hc3Len := hl3.2.2.2.2.2.1; have hc3Ch := hl3.2.2.2.2.2.2.1
          have hm3Len := hl3.2.2.2.2.2.2.2.1; have hm3Mk := hl3.2.2.2.2.2.2.2.2.1
          have hv3Fn := hl3.2.2.2.2.2.2.2.2.2.2
          clear hl3
          rw [evalWithAnswerFn_pure]; dsimp only
          have hnot3 : ¬ htLayerFails3 h skSeed gd.lf3.val := by
            unfold htLayerFails3
            rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hnot3Raw
            exact hnot3Raw
          have hnot2 : ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val := by
            unfold htLayerFails2
            rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hnot2Raw
            exact hnot2Raw
          refine ⟨⟨hnot3, hnot2⟩, fun hmsg => ?_⟩
          set ps := mkParsedSig r [r0, r1, r2, r3] (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1
            [a0, a1, a2, a3] ([step1G] ++ s0 ++ s1 ++ s2 ++ s3)
            (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3) (bgsMk ++ m0 ++ m1 ++ m2 ++ m3)
          have htopM : InMerkle authTopExtra ((canonL3Heap h skSeed).topSib gd.lf3.val) := by
            rw [canonL3Heap_topSib h skSeed (lt_of_lt_of_le gd.lf3.isLt (by decide))]
            exact htTreeNode_inMerkle _ _ _ _ _ _
          have hm0L : m0.length = 9 := by simpa [htHeight] using hm0Len
          have hm1L : m1.length = 9 := by simpa [htHeight] using hm1Len
          have hm2L : m2.length = 8 := by simpa [htHeight] using hm2Len
          have hm3L : m3.length = 7 := by simpa [htHeight] using hm3Len
          have hs15 := getD_append5_s1 (a := [step1G]) rfl hs0Len hs1Len hs2Len hs3Len
          have hch5 := getD_append5 hbgsELen hc0Len hc1Len hc2Len hc3Len
          have hmk5 := getD_append5_mk hbgsMLen hm0L hm1L hm2L hm3L
          have henc : Encodable ps := by
            refine ⟨?_, authTopStrip_rem_lt htopM, ?_, ?_, ?_, ?_⟩
            · intro l; fin_cases l
              · exact hr0Lt
              · exact hr1Lt
              · exact hr2Lt
              · exact hr3Lt
            · intro l; fin_cases l
              · exact ha0Lt
              · exact ha1Lt
              · exact ha2Lt
              · exact ha3Lt
            · intro i
              have hmem : ([step1G] ++ s0 ++ s1 ++ s2 ++ s3).getD i.val 0 ∈ ([step1G] ++ s0 ++ s1 ++ s2 ++ s3) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hs15.1]; exact i.isLt), Option.getD_some]
                exact List.getElem_mem _
              simp only [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with (((h | h) | h) | h) | h
              · change InStep1 (([step1G] ++ s0 ++ s1 ++ s2 ++ s3).getD i.val 0); rw [h]; exact hbgsS1
              · exact hs0S1 _ h
              · exact hs1S1 _ h
              · exact hs2S1 _ h
              · exact hs3S1 _ h
            · intro i
              have hmem : (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3).getD i.val 0 ∈ (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hch5.1]; exact i.isLt), Option.getD_some]
                exact List.getElem_mem _
              simp only [List.mem_append] at hmem
              rcases hmem with (((h | h) | h) | h) | h
              · exact hbgsECh _ h
              · exact hc0Ch _ h
              · exact hc1Ch _ h
              · exact hc2Ch _ h
              · exact hc3Ch _ h
            · intro j
              have hj37 : j.val < 37 := j.isLt
              change InMerkle (wireMerkleExtra j.val) ((bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD j.val 0)
              have key : ∀ (off len : Nat) (xs : List Node), (∀ k < len, (bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD (off + k) 0 =
                    xs.getD k 0) → (∀ k < len, InMerkle (wireMerkleExtra (off + k)) (xs.getD k 0)) →
                  off ≤ j.val → j.val < off + len →
                  InMerkle (wireMerkleExtra j.val) ((bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD j.val 0) := by
                intro off len xs hg hM h1 h2
                have e : off + (j.val - off) = j.val := by omega
                have h := hM (j.val - off) (by omega)
                rwa [← hg _ (by omega), e] at h
              by_cases h4 : j.val < 4
              · exact key 0 4 bgsMk hmk5.2.1 (fun k hk => by rw [Nat.zero_add]; exact hbgsMMk k hk) (by omega) (by omega)
              by_cases h13 : j.val < 13
              · exact key 4 9 m0 hmk5.2.2.1 hm0Mk (by omega) (by omega)
              by_cases h22 : j.val < 22
              · exact key 13 9 m1 hmk5.2.2.2.1 hm1Mk (by omega) (by omega)
              by_cases h30 : j.val < 30
              · exact key 22 8 m2 hmk5.2.2.2.2.1 hm2Mk (by omega) (by omega)
              · exact key 30 7 m3 hmk5.2.2.2.2.2 hm3Mk (by omega) (by omega)
          have hss1 := sliceStep1_append_eq (a := [step1G]) (b := s0) (c := s1) (d := s2) (e := s3)
          have hsc := sliceChains_append_eq (a := bgsEdges) (b := c0) (c := c1) (d := c2) (e := c3)
          have hsm : ∀ off len (xs : List Node),
              off + len ≤ N_MERKLE_UNCARRY → xs.length = len →
              (∀ k < len, (bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD (off + k) 0 = xs.getD k 0) →
              sliceMerkle ps off len = xs := by
            intro off len xs hle hlen hget
            apply List.ext_getElem (by simp [sliceMerkle, hlen])
            intro k hk1 hk2
            simp only [sliceMerkle, List.length_map, List.length_range] at hk1
            simp only [sliceMerkle, List.getElem_map, List.getElem_range, show off + k < N_MERKLE_UNCARRY by omega,
              ↓reduceDIte, ps, mkParsedSig]
            have hg := hget k hk1
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] using hg
          have hbgsV := hbgsVFn ps (by simpa [ps, mkParsedSig] using hs15.2.1 0 (by decide))
            (hsc 0 46 bgsEdges (by decide) hbgsELen hch5.2.1)
            (hsm 0 4 bgsMk (by decide) hbgsMLen hmk5.2.1)
          have hv0 := hv0Fn ps rfl rfl
            (hss1 1 2 s0 (by decide) hs0Len hs15.2.2.1)
            (hsc 46 20 c0 (by decide) hc0Len hch5.2.2.1)
            (hsm 4 9 m0 (by decide) hm0L hmk5.2.2.1)
          have hv1 := hv1Fn ps rfl rfl
            (hss1 3 2 s1 (by decide) hs1Len hs15.2.2.2.1)
            (hsc 66 20 c1 (by decide) hc1Len hch5.2.2.2.1)
            (hsm 13 9 m1 (by decide) hm1L hmk5.2.2.2.1)
          have hv2 := hv2Fn ps rfl rfl
            (hss1 5 1 s2 (by decide) hs2Len hs15.2.2.2.2.1)
            (hsc 86 19 c2 (by decide) hc2Len hch5.2.2.2.2.1)
            (hsm 22 8 m2 (by decide) hm2L hmk5.2.2.2.2.1)
          have hv3 := hv3Fn ps rfl rfl
            (hss1 6 2 s3 (by decide) hs3Len hs15.2.2.2.2.2)
            (hsc 105 20 c3 (by decide) hc3Len hch5.2.2.2.2.2)
            (hsm 30 7 m3 (by decide) hm3L hmk5.2.2.2.2.2)
          simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
            show (2 : Nat) < 3 by decide, show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte] at hv0 hv1 hv2 hv3
          have hmsgCarry : decodeHMsgCarry (h (wireHMsg r msg)) =
              some (gd, (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2) :=
            (decodeHMsgTarget_some_iff (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
              (h (wireHMsg r msg)) gd).mp hmsg
          unfold verifyIdeal; dsimp only
          rw [decodeSig_encodeSig henc]; dsimp only
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
          change evalWithAnswerFn h (match decodeHMsgCarry (h (wireHMsg r msg)) with | none => pure false | some (gd', c') => _) = true
          rw [hmsgCarry]; dsimp only
          change evalWithAnswerFn h (match authTopReconstruct (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1
            (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2 with | none => pure false | some authTop => _) = true
          rw [authTopReconstruct_strip htopM]; dsimp only
          rw [evalWithAnswerFn_bind, hbgsV, ← hbgsTop]; dsimp only
          rw [evalWithAnswerFn_bind, hv0]; dsimp only
          rw [evalWithAnswerFn_bind, hv1]; dsimp only
          rw [evalWithAnswerFn_bind, hv2]; dsimp only
          rw [evalWithAnswerFn_bind, hv3]; dsimp only
          rw [evalWithAnswerFn_pure, beq_self_eq_true]

/-! ### `MemoPR` Soundness, `queryTrace` Sublist Domination & `honest_correct` -/

def MemoSound (h : Hash) (skSeed : BitVec 128) (badL3 : List Nat) (badL2 : List (Nat × Nat)) : Prop :=
  (∀ lf3 ∈ badL3, htLayerFails3 h skSeed lf3) ∧
  (∀ p ∈ badL2, htLayerFails2 h skSeed p.1 p.2)

private theorem memoSound_empty (h : Hash) (skSeed : BitVec 128) : MemoSound h skSeed [] [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

def queryTrace (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

@[simp] theorem queryTrace_pure (h : Hash) {α : Type} (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

theorem queryTrace_hQuery (h : Hash) (q : Query) :
    queryTrace h (hQuery q) = [q] := rfl

theorem queryTrace_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α) (ob : α → OracleComp HashSpec β) :
    queryTrace h (oa >>= ob) = queryTrace h oa ++ queryTrace h (ob (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: queryTrace h (k (h q) >>= ob) =
      q :: (queryTrace h (k (h q)) ++ queryTrace h (ob (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

theorem compBlocks_eq_sum_queryTrace (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = ((queryTrace h p).map Query.blocks).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + ((queryTrace h (k (h q))).map Query.blocks).sum
    rw [ih (h q)]

private theorem sublist_sum_le : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => le_trans (sublist_sum_le h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => Nat.add_le_add_left (sublist_sum_le h) _

theorem eval_signTryLoopMemo_eq_plain (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) =
        evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; exact Or.inr rfl
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 hm
    rw [signTryLoopMemo, signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    dsimp only
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => exact ih (trial + 1) rejCnt badL3 badL2 hm
    | some gd =>
      dsimp only
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ => exact ih (trial + 1) rejCnt badL3 badL2 hm
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · rw [if_neg hskip, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact Or.inr rfl
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · left; simp [hcap]
          · rw [if_neg hcap]
            have hm' : MemoSound h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem
                split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.1 h3
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem
                split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.2 h2
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            exact ih (trial + 1) (rejCnt + 1) _ _ hm'

theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      (queryTrace h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2)).Sublist
        (queryTrace h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; exact List.Sublist.slnil
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 hm
    rw [signTryLoopMemo, signTryLoopPlain, queryTrace_bind, queryTrace_bind, queryTrace_hQuery,
      evalWithAnswerFn_hQuery]
    simp only [List.singleton_append]
    refine List.Sublist.cons_cons _ ?_
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => exact ih (trial + 1) rejCnt badL3 badL2 hm
    | some gd =>
      dsimp only
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, queryTrace_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ =>
          exact (ih (trial + 1) rejCnt badL3 badL2 hm).trans (List.sublist_append_right _ _)
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · rw [if_neg hskip, queryTrace_bind, queryTrace_bind]
        refine (List.Sublist.refl _).append ?_
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact List.Sublist.refl _
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap, queryTrace_pure]; exact List.nil_sublist _
          · rw [if_neg hcap]
            have hm' : MemoSound h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem
                split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.1 h3
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem
                split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.2 h2
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            exact ih (trial + 1) (rejCnt + 1) _ _ hm'

private theorem compBlocks_signIdealWithFuel_le_plain (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat) :
    compBlocks h (signIdealWithFuel fuel sk msg) ≤ compBlocks h (signIdealPlainWithFuel fuel sk msg) := by
  unfold signIdealWithFuel signIdealPlainWithFuel; dsimp only
  conv_lhs =>
    rw [compBlocks_bind, eval_buildL3HeapM_spec]; dsimp only
    rw [compBlocks_bind, evalWithAnswerFn_hQuery]
  conv_rhs =>
    rw [compBlocks_bind, eval_buildL3HeapM_spec]; dsimp only
    rw [compBlocks_bind, evalWithAnswerFn_hQuery]
  refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
  rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
  exact sublist_sum_le ((queryTrace_signTryLoopMemo_sublist h (skSeedOf sk) msg
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] []
    (memoSound_empty h (skSeedOf sk))).map Query.blocks)

theorem compBlocks_signIdeal_le_plain (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (signIdeal sk msg) ≤ compBlocks h (signIdealPlain sk msg) :=
  compBlocks_signIdealWithFuel_le_plain h sk msg M_FTS

private theorem eval_signTryLoopPlain_verify (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) :
    ∀ fuel trial sig,
      evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial) = some sig →
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ heq; simp [signTryLoopPlain] at heq
  | succ fuel ih =>
    intro trial sig heq
    rw [signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    dsimp only at heq
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => rw [hd] at heq; exact ih (trial + 1) sig heq
    | some gd =>
      rw [hd] at heq; dsimp only at heq
      rw [evalWithAnswerFn_bind] at heq
      cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
      | inl _ => rw [ha] at heq; dsimp only at heq; exact ih (trial + 1) sig heq
      | inr sig' =>
        have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
        rw [ha] at heq; dsimp only at heq; rw [evalWithAnswerFn_pure] at heq
        have hsig : sig' = sig := Option.some.inj heq
        rw [← hsig]
        exact hatt.2 hd

private theorem eval_signIdealWithFuel_eq_plain (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = none ∨
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) := by
  unfold signIdealWithFuel signIdealPlainWithFuel; dsimp only
  have hM : evalWithAnswerFn h (do
      let (l3Heap, _) ← buildL3HeapM (skSeedOf sk) false
      let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signTryLoopMemo (skSeedOf sk) msg l3Heap (rOfAns prfR) fuel 0 0 [] []) =
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) msg (canonL3Heap h (skSeedOf sk))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] []) := by
    rw [evalWithAnswerFn_bind, eval_buildL3HeapM_spec]; dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  have hP : evalWithAnswerFn h (do
      let (l3Heap, _) ← buildL3HeapM (skSeedOf sk) false
      let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signTryLoopPlain (skSeedOf sk) msg l3Heap (rOfAns prfR) fuel 0) =
    evalWithAnswerFn h (signTryLoopPlain (skSeedOf sk) msg (canonL3Heap h (skSeedOf sk))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0) := by
    rw [evalWithAnswerFn_bind, eval_buildL3HeapM_spec]; dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [hM, hP]
  exact eval_signTryLoopMemo_eq_plain h (skSeedOf sk) msg
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] [] (memoSound_empty h (skSeedOf sk))

theorem eval_signIdeal_eq_plain (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal sk msg) = none ∨
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signIdealPlain sk msg) :=
  eval_signIdealWithFuel_eq_plain h sk msg M_FTS

private theorem eval_signIdealPlainWithFuel_verify (h : Hash) (sk : SecretKey) (msg : Message)
    (fuel : Nat) (sig : Sig)
    (hpl : evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h (skSeedOf sk))) msg sig) = true := by
  unfold signIdealPlainWithFuel at hpl; dsimp only at hpl
  rw [evalWithAnswerFn_bind, eval_buildL3HeapM_spec] at hpl; dsimp only at hpl
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hpl
  exact eval_signTryLoopPlain_verify h (skSeedOf sk) msg
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 sig hpl

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  rw [eval_keygenIdeal]
  have hpl : evalWithAnswerFn h (signIdealPlain sk msg) = some sig := by
    rcases eval_signIdeal_eq_plain h sk msg with h0 | he
    · rw [h0] at hs; cases hs
    · exact he.symm.trans hs
  exact eval_signIdealPlainWithFuel_verify h sk msg M_FTS sig hpl

end ShrincsGolfCandidate.M167_2832.Scheme
