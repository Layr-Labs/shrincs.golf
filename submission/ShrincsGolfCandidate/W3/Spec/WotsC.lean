import ShrincsGolfCandidate.W3.Spec.Thash

/-!
# Wave 3 (ported from Wave 2) WOTS+C (`w = 64, ℓ = 20, b₀ = 8, S_t = 708`)

* Word-aligned digest extraction (`w0` holds digits `0..9` + `b0Lo`, `w1` holds digits `10..19` +
  `b0Hi`): zero 64-bit word boundary crossings for RV64IM.
* Chain evaluation, single-pass keygen+harvest (`wotsLeafGen`), bounded-retry digest grinding
  (`wotsGrind`), early-rejecting verifier (`wotsVerify`), universal 552-step sum lemma, and
  functional completeness (`wotsVerify_honest`).
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### Constant-sum digest extraction & predicate -/

/-- Extract the `i`-th 6-bit WOTS+C digit from a 256-bit `digestC` output:
digits `0..9` occupy bits `0..59` of word 0; digits `10..19` occupy bits `0..59` of word 1. -/
def wotsDigit (d : BitVec 256) (i : Fin 20) : BitVec 6 :=
  if i.val < 10 then
    d.extractLsb' (6 * i.val) 6
  else
    d.extractLsb' (64 + 6 * (i.val - 10)) 6

/-- Low 4 bits of `b0` (top 4 bits of word 0, bits `60..63`). -/
def wotsB0Lo (d : BitVec 256) : BitVec 4 := d.extractLsb' 60 4

/-- High 4 bits of `b0` (top 4 bits of word 1, bits `124..127`). -/
def wotsB0Hi (d : BitVec 256) : BitVec 4 := d.extractLsb' 124 4

/-- `b0 = 8` zero-bit check: both 4-bit top nibbles of words 0 and 1 are zero. -/
def wotsB0Zero (d : BitVec 256) : Bool :=
  (wotsB0Lo d == 0#4) && (wotsB0Hi d == 0#4)

/-- Sum of the 20 6-bit digits. -/
def wotsDigitSum (d : BitVec 256) : Nat :=
  (List.finRange 20).foldl (fun acc i => acc + (wotsDigit d i).toNat) 0

/-- WOTS+C digest acceptance predicate: `b0 = 0` and digit sum `= 708`. -/
def wotsDigestGood (d : BitVec 256) : Bool :=
  wotsB0Zero d && (wotsDigitSum d == WOTS_TARGET_SUM)

private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem foldl_sub_sum {α : Type} (f : α → Nat) (M : Nat) (l : List α)
    (hle : ∀ x ∈ l, f x ≤ M) :
    l.foldl (fun acc x => acc + (M - f x)) 0 + l.foldl (fun acc x => acc + f x) 0 =
      l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => M - f x) t (M - f a),
        foldl_add_shift f t (f a)]
      have ha : f a ≤ M := hle a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
      rw [Nat.succ_mul]
      omega

/-- Whenever `wotsDigestGood d = true`, the verifier performs exactly `552` chain steps. -/
theorem wotsVerify_sum_steps (d : BitVec 256) (hg : wotsDigestGood d = true) :
    (List.finRange 20).foldl (fun acc i => acc + (WOTS_MAX_STEP - (wotsDigit d i).toNat)) 0 =
      WOTS_VERIFY_CHAIN_STEPS := by
  have hsum : wotsDigitSum d = WOTS_TARGET_SUM := by
    simp only [wotsDigestGood, Bool.and_eq_true, beq_iff_eq] at hg
    exact hg.2
  have hle : ∀ i ∈ List.finRange 20, (wotsDigit d i).toNat ≤ WOTS_MAX_STEP := by
    intro i _
    have := (wotsDigit d i).isLt
    change (wotsDigit d i).toNat ≤ 63
    omega
  have htot := foldl_sub_sum (fun i => (wotsDigit d i).toNat) WOTS_MAX_STEP (List.finRange 20) hle
  simp only [List.length_finRange] at htot
  change _ + wotsDigitSum d = 20 * WOTS_MAX_STEP at htot
  rw [hsum] at htot
  unfold WOTS_VERIFY_CHAIN_STEPS WOTS_ELL WOTS_MAX_STEP WOTS_TARGET_SUM at *
  omega

/-! ### Hash chains and single-pass harvesting -/

/-- Execute `steps` WOTS+C chain steps starting at index `start` on value `x`. -/
def wotsChain (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat) :
    Nat → Nat → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | _, 0, x => pure x
  | start, steps + 1, x => do
      let next ← hashChain layer treeIdx leafIdx chainIdx start x
      wotsChain layer treeIdx leafIdx chainIdx (start + 1) steps next

theorem wotsChain_add (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat) :
    ∀ (start a b : Nat) (x : Bytes 16),
      wotsChain layer treeIdx leafIdx chainIdx start (a + b) x =
        wotsChain layer treeIdx leafIdx chainIdx start a x >>=
          wotsChain layer treeIdx leafIdx chainIdx (start + a) b
  | start, 0, b, x => by simp [wotsChain]
  | start, a + 1, b, x => by
      rw [Nat.succ_add]
      simp only [wotsChain, bind_assoc]
      refine bind_congr fun y => ?_
      have h := wotsChain_add layer treeIdx leafIdx chainIdx (start + 1) a b y
      rwa [show start + 1 + a = start + (a + 1) by omega] at h

/-- Run `steps` chain steps from `start`, harvesting the intermediate value at position `target`. -/
def wotsChainHarvest (layer : Fin 5) (treeIdx leafIdx chainIdx target : Nat) :
    Nat → Nat → Bytes 16 → Bytes 16 → OracleComp HashSpec (Bytes 16 × Bytes 16)
  | start, 0, x, saved => pure (x, if start == target then x else saved)
  | start, steps + 1, x, saved => do
      let saved' := if start == target then x else saved
      let next ← hashChain layer treeIdx leafIdx chainIdx start x
      wotsChainHarvest layer treeIdx leafIdx chainIdx target (start + 1) steps next saved'

theorem wotsChainHarvest_fst (layer : Fin 5) (treeIdx leafIdx chainIdx target : Nat) :
    ∀ (start steps : Nat) (x saved : Bytes 16),
      Prod.fst <$> wotsChainHarvest layer treeIdx leafIdx chainIdx target start steps x saved =
        wotsChain layer treeIdx leafIdx chainIdx start steps x
  | start, 0, x, saved => by simp [wotsChainHarvest, wotsChain]
  | start, steps + 1, x, saved => by
      simp only [wotsChainHarvest, wotsChain, map_bind]
      refine bind_congr fun y => ?_
      exact wotsChainHarvest_fst layer treeIdx leafIdx chainIdx target (start + 1) steps y _

theorem eval_wotsChainHarvest_snd_of_lt (H : Hash) (layer : Fin 5) (treeIdx leafIdx chainIdx target : Nat) :
    ∀ (start steps : Nat) (x saved : Bytes 16),
      target < start →
      (evalWithAnswerFn H (wotsChainHarvest layer treeIdx leafIdx chainIdx target start steps x saved)).2 = saved
  | start, 0, x, saved, hlt => by
      have hne : (start == target) = false := beq_false_of_ne (by omega)
      simp [wotsChainHarvest, hne]
  | start, steps + 1, x, saved, hlt => by
      have hne : (start == target) = false := beq_false_of_ne (by omega)
      simp only [wotsChainHarvest, hne, evalWithAnswerFn_bind]
      exact eval_wotsChainHarvest_snd_of_lt H layer treeIdx leafIdx chainIdx target
        (start + 1) steps _ saved (by omega)

theorem eval_wotsChainHarvest_snd (H : Hash) (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat) :
    ∀ (start d steps : Nat) (x saved : Bytes 16),
      d ≤ steps →
      (evalWithAnswerFn H
        (wotsChainHarvest layer treeIdx leafIdx chainIdx (start + d) start steps x saved)).2 =
        evalWithAnswerFn H (wotsChain layer treeIdx leafIdx chainIdx start d x)
  | start, 0, steps, x, saved, _ => by
      cases steps with
      | zero => simp [wotsChainHarvest, wotsChain]
      | succ s =>
          simp only [Nat.add_zero, wotsChainHarvest, beq_self_eq_true, ite_true,
            evalWithAnswerFn_bind, wotsChain, evalWithAnswerFn_pure]
          exact eval_wotsChainHarvest_snd_of_lt H layer treeIdx leafIdx chainIdx start
            (start + 1) s _ x (by omega)
  | start, d + 1, 0, _, _, hd => by omega
  | start, d + 1, steps + 1, x, saved, hd => by
      have hne : (start == start + (d + 1)) = false := beq_false_of_ne (by omega)
      simp only [wotsChainHarvest, hne, evalWithAnswerFn_bind, wotsChain]
      have h := eval_wotsChainHarvest_snd H layer treeIdx leafIdx chainIdx
        (start + 1) d steps (evalWithAnswerFn H (hashChain layer treeIdx leafIdx chainIdx start x))
        saved (by omega)
      rwa [show start + 1 + d = start + (d + 1) by omega] at h

/-! ### WOTS+C leaf generation (10 PRF2 pairs + 20×63 chains + 6-block pk compression) -/

theorem bind_fst_congr {α β γ : Type} {c₁ c₂ : OracleComp HashSpec (α × β)}
    (f : α → OracleComp HashSpec γ) (h : Prod.fst <$> c₁ = Prod.fst <$> c₂) :
    (c₁ >>= fun p => f p.1) = (c₂ >>= fun p => f p.1) := by
  calc (c₁ >>= fun p => f p.1)
      = (Prod.fst <$> c₁) >>= f := by
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]
    _ = (Prod.fst <$> c₂) >>= f := by rw [h]
    _ = (c₂ >>= fun p => f p.1) := by
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]

def harvestDigit (hd : Option (Fin 20 → BitVec 6)) (c : Nat) : Nat :=
  match hd with
  | some digs => if h : c < 20 then (digs ⟨c, h⟩).toNat else 0
  | none => 0

/-- Run pairs `pairIdx .. 9` of WOTS+C chains, filling `pks` and optionally harvesting `sig`. -/
def wotsLeafPairs (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (harvestDigits : Option (Fin 20 → BitVec 6)) :
    (rem pairIdx : Nat) → (Fin 20 → Bytes 16) → (Fin 20 → Bytes 16) →
    OracleComp HashSpec ((Fin 20 → Bytes 16) × (Fin 20 → Bytes 16))
  | 0, _, pks, sig => pure (pks, sig)
  | rem + 1, pairIdx, pks, sig => do
      let (s0, s1) ← hashPrf2Wots layer treeIdx leafIdx pairIdx sk
      let c0 := 2 * pairIdx
      let c1 := 2 * pairIdx + 1
      let (ep0, hv0) ←
        wotsChainHarvest layer treeIdx leafIdx c0 (harvestDigit harvestDigits c0) 0 WOTS_MAX_STEP s0 0#128
      let (ep1, hv1) ←
        wotsChainHarvest layer treeIdx leafIdx c1 (harvestDigit harvestDigits c1) 0 WOTS_MAX_STEP s1 0#128
      let pks' : Fin 20 → Bytes 16 := fun j =>
        if j.val == c0 then ep0 else if j.val == c1 then ep1 else pks j
      let sig' : Fin 20 → Bytes 16 := fun j =>
        if j.val == c0 then hv0 else if j.val == c1 then hv1 else sig j
      wotsLeafPairs layer treeIdx leafIdx sk harvestDigits rem (pairIdx + 1) pks' sig'

/-- Generate a WOTS+C leaf public key (1,276 compressions), optionally harvesting a signature for
`harvestDigits`. The oracle query trace is completely independent of `harvestDigits`. -/
def wotsLeafGen (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (harvestDigits : Option (Fin 20 → BitVec 6)) :
    OracleComp HashSpec (Bytes 16 × Option (Fin 20 → Bytes 16)) := do
  let (pks, sig) ← wotsLeafPairs layer treeIdx leafIdx sk harvestDigits WOTS_PAIRS 0
    (fun _ => 0#128) (fun _ => 0#128)
  let pk ← hashWotsPk layer treeIdx leafIdx pks
  pure (pk, harvestDigits.map fun _ => sig)

/-- Pure public-key pair loop (using `wotsChain`, no harvesting), for trace-invariance proofs. -/
def wotsLeafPairsPure (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey) :
    (rem pairIdx : Nat) → (Fin 20 → Bytes 16) → OracleComp HashSpec (Fin 20 → Bytes 16)
  | 0, _, pks => pure pks
  | rem + 1, pairIdx, pks => do
      let (s0, s1) ← hashPrf2Wots layer treeIdx leafIdx pairIdx sk
      let c0 := 2 * pairIdx
      let c1 := 2 * pairIdx + 1
      let ep0 ← wotsChain layer treeIdx leafIdx c0 0 WOTS_MAX_STEP s0
      let ep1 ← wotsChain layer treeIdx leafIdx c1 0 WOTS_MAX_STEP s1
      let pks' : Fin 20 → Bytes 16 := fun j =>
        if j.val == c0 then ep0 else if j.val == c1 then ep1 else pks j
      wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1) pks'

private theorem bind_map_fst {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : α → OracleComp HashSpec γ) :
    (c >>= fun p => f p.1) = (Prod.fst <$> c) >>= f := by
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]

theorem wotsLeafPairs_fst_eq_pure (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (hd : Option (Fin 20 → BitVec 6)) (rem : Nat) :
    ∀ (pairIdx : Nat) (pks sig : Fin 20 → Bytes 16),
      Prod.fst <$> wotsLeafPairs layer treeIdx leafIdx sk hd rem pairIdx pks sig =
        wotsLeafPairsPure layer treeIdx leafIdx sk rem pairIdx pks := by
  induction rem with
  | zero => intro _ _ _; simp [wotsLeafPairs, wotsLeafPairsPure]
  | succ rem ih =>
      intro pairIdx pks sig
      simp only [wotsLeafPairs, wotsLeafPairsPure, map_bind]
      refine bind_congr fun s => ?_
      have hinner : ∀ (p0 : Bytes 16 × Bytes 16),
          (wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx + 1)
              (harvestDigit hd (2 * pairIdx + 1)) 0 WOTS_MAX_STEP s.2 0#128 >>= fun p1 =>
            Prod.fst <$> wotsLeafPairs layer treeIdx leafIdx sk hd rem (pairIdx + 1)
              (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then p1.1 else pks j)
              (fun j => if j.val == 2 * pairIdx then p0.2 else if j.val == 2 * pairIdx + 1 then p1.2 else sig j)) =
          (wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s.2 >>= fun ep1 =>
            wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
              (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then ep1 else pks j)) := by
        intro p0
        calc _ = (wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx + 1)
                (harvestDigit hd (2 * pairIdx + 1)) 0 WOTS_MAX_STEP s.2 0#128 >>= fun p1 =>
              wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then p1.1 else pks j)) :=
              bind_congr fun p1 => ih (pairIdx + 1) _ _
          _ = (Prod.fst <$> wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx + 1)
                (harvestDigit hd (2 * pairIdx + 1)) 0 WOTS_MAX_STEP s.2 0#128) >>= fun ep1 =>
              wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then ep1 else pks j) :=
              bind_map_fst _ (fun ep1 => wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then ep1 else pks j))
          _ = _ := by rw [wotsChainHarvest_fst]
      calc _ = (wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx)
              (harvestDigit hd (2 * pairIdx)) 0 WOTS_MAX_STEP s.1 0#128 >>= fun p0 =>
            wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s.2 >>= fun ep1 =>
              wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                (fun j => if j.val == 2 * pairIdx then p0.1 else if j.val == 2 * pairIdx + 1 then ep1 else pks j)) :=
            bind_congr fun p0 => hinner p0
        _ = (Prod.fst <$> wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx)
              (harvestDigit hd (2 * pairIdx)) 0 WOTS_MAX_STEP s.1 0#128) >>= fun ep0 =>
            wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s.2 >>= fun ep1 =>
              wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                (fun j => if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j) :=
            bind_map_fst _ (fun ep0 =>
              wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s.2 >>= fun ep1 =>
                wotsLeafPairsPure layer treeIdx leafIdx sk rem (pairIdx + 1)
                  (fun j => if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j))
        _ = _ := by rw [wotsChainHarvest_fst]

theorem wotsLeafPairs_fst_indep (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (hd₁ hd₂ : Option (Fin 20 → BitVec 6)) (rem pairIdx : Nat) (pks sig₁ sig₂ : Fin 20 → Bytes 16) :
    Prod.fst <$> wotsLeafPairs layer treeIdx leafIdx sk hd₁ rem pairIdx pks sig₁ =
      Prod.fst <$> wotsLeafPairs layer treeIdx leafIdx sk hd₂ rem pairIdx pks sig₂ := by
  rw [wotsLeafPairs_fst_eq_pure, wotsLeafPairs_fst_eq_pure]

theorem wotsLeafGen_fst_indep (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (hd₁ hd₂ : Option (Fin 20 → BitVec 6)) :
    Prod.fst <$> wotsLeafGen layer treeIdx leafIdx sk hd₁ =
      Prod.fst <$> wotsLeafGen layer treeIdx leafIdx sk hd₂ := by
  simp only [wotsLeafGen, map_bind, map_pure]
  exact bind_fst_congr (hashWotsPk layer treeIdx leafIdx)
    (wotsLeafPairs_fst_indep layer treeIdx leafIdx sk hd₁ hd₂ WOTS_PAIRS 0
      (fun _ => 0#128) (fun _ => 0#128) (fun _ => 0#128))

/-! ### WOTS+C bounded-retry digest grinding -/

def wotsGrindLoop (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16) :
    Nat → Nat → OracleComp HashSpec (Option (Bytes 3 × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let ctrBv : Bytes 3 := BitVec.ofNat 24 ctr
      let dig ← hashDigestC layer treeIdx leafIdx msgRoot ctrBv
      if wotsDigestGood dig then
        pure (some (ctrBv, dig), 1)
      else do
        let (res, n) ← wotsGrindLoop layer treeIdx leafIdx msgRoot rem (ctr + 1)
        pure (res, n + 1)

def wotsGrind (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16) :
    OracleComp HashSpec (Option (Bytes 3 × BitVec 256) × Nat) :=
  wotsGrindLoop layer treeIdx leafIdx msgRoot T_WOTS 0

theorem eval_wotsGrindLoop_some (H : Hash) (layer : Fin 5) (treeIdx leafIdx : Nat)
    (msgRoot : Bytes 16) :
    ∀ (rem ctr : Nat) (c : Bytes 3) (d : BitVec 256),
      (evalWithAnswerFn H (wotsGrindLoop layer treeIdx leafIdx msgRoot rem ctr)).1 = some (c, d) →
      evalWithAnswerFn H (hashDigestC layer treeIdx leafIdx msgRoot c) = d ∧
        wotsDigestGood d = true
  | 0, _, _, _, h => by simp [wotsGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [wotsGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hg⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        exact eval_wotsGrindLoop_some H layer treeIdx leafIdx msgRoot rem (ctr + 1) c d h

/-! ### WOTS+C verifier (early-reject on invalid digestC; exact 559 compressions otherwise) -/

def wotsVerifyOneChain (layer : Fin 5) (treeIdx leafIdx idx : Nat) (dig : BitVec 256)
    (sig : Fin 20 → Bytes 16) : OracleComp HashSpec (Bytes 16) :=
  if h : idx < 20 then
    let j : Fin 20 := ⟨idx, h⟩
    let d := (wotsDigit dig j).toNat
    wotsChain layer treeIdx leafIdx idx d (WOTS_MAX_STEP - d) (sig j)
  else
    pure 0#128

def wotsVerifyChains (layer : Fin 5) (treeIdx leafIdx : Nat) (dig : BitVec 256)
    (sig : Fin 20 → Bytes 16) :
    (rem idx : Nat) → (Fin 20 → Bytes 16) → OracleComp HashSpec (Fin 20 → Bytes 16)
  | 0, _, acc => pure acc
  | rem + 1, idx, acc => do
      let ep ← wotsVerifyOneChain layer treeIdx leafIdx idx dig sig
      let acc' : Fin 20 → Bytes 16 := fun j => if j.val == idx then ep else acc j
      wotsVerifyChains layer treeIdx leafIdx dig sig rem (idx + 1) acc'

/-- Verify a WOTS+C signature against `msgRoot`: rejects in `1` compression if `wotsDigestGood`
fails; otherwise executes `552` chain steps + `6`-block pk compression (`559` total). -/
def wotsVerify (layer : Fin 5) (treeIdx leafIdx : Nat) (msgRoot : Bytes 16)
    (wotsCtr : Bytes 3) (wotsSig : Fin 20 → Bytes 16) :
    OracleComp HashSpec (Option (Bytes 16) × Nat) := do
  let dig ← hashDigestC layer treeIdx leafIdx msgRoot wotsCtr
  if !wotsDigestGood dig then
    pure (none, 1)
  else do
    let pks ← wotsVerifyChains layer treeIdx leafIdx dig wotsSig WOTS_ELL 0 (fun _ => 0#128)
    let pk ← hashWotsPk layer treeIdx leafIdx pks
    pure (some pk, WOTS_VERIFY_COMPRESSIONS)

theorem eval_wotsVerify_compressions_le (H : Hash) (layer : Fin 5) (treeIdx leafIdx : Nat)
    (msgRoot : Bytes 16) (wotsCtr : Bytes 3) (wotsSig : Fin 20 → Bytes 16) :
    (evalWithAnswerFn H (wotsVerify layer treeIdx leafIdx msgRoot wotsCtr wotsSig)).2 ≤
      WOTS_VERIFY_COMPRESSIONS := by
  simp only [wotsVerify, evalWithAnswerFn_bind]
  split_ifs
  · simp only [evalWithAnswerFn_pure]; decide
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, le_refl]

/-! ### Functional completeness for one WOTS+C leaf -/

private theorem eval_wotsLeafPairs_spec (H : Hash) (layer : Fin 5) (treeIdx leafIdx : Nat)
    (sk : SecretKey) (digs : Fin 20 → BitVec 6) :
    ∀ (rem pairIdx : Nat) (pks sig : Fin 20 → Bytes 16) (j : Fin 20),
      (j.val < 2 * pairIdx →
        (evalWithAnswerFn H (wotsLeafPairs layer treeIdx leafIdx sk (some digs) rem pairIdx pks sig)).1 j = pks j ∧
        (evalWithAnswerFn H (wotsLeafPairs layer treeIdx leafIdx sk (some digs) rem pairIdx pks sig)).2 j = sig j) ∧
      (2 * pairIdx ≤ j.val → j.val < 2 * (pairIdx + rem) →
        let s := evalWithAnswerFn H (hashPrf2Wots layer treeIdx leafIdx (j.val / 2) sk)
        let seed := if j.val % 2 = 0 then s.1 else s.2
        (evalWithAnswerFn H (wotsLeafPairs layer treeIdx leafIdx sk (some digs) rem pairIdx pks sig)).1 j =
          evalWithAnswerFn H (wotsChain layer treeIdx leafIdx j.val 0 WOTS_MAX_STEP seed) ∧
        (evalWithAnswerFn H (wotsLeafPairs layer treeIdx leafIdx sk (some digs) rem pairIdx pks sig)).2 j =
          evalWithAnswerFn H (wotsChain layer treeIdx leafIdx j.val 0 (digs j).toNat seed))
  | 0, pairIdx, pks, sig, j => by
      constructor
      · intro _; simp [wotsLeafPairs]
      · intro h1 h2; omega
  | rem + 1, pairIdx, pks, sig, j => by
      have ih := eval_wotsLeafPairs_spec H layer treeIdx leafIdx sk digs rem (pairIdx + 1)
      simp only [wotsLeafPairs, evalWithAnswerFn_bind]
      set s := evalWithAnswerFn H (hashPrf2Wots layer treeIdx leafIdx pairIdx sk)
      set d0 := harvestDigit (some digs) (2 * pairIdx)
      set d1 := harvestDigit (some digs) (2 * pairIdx + 1)
      set r0 := evalWithAnswerFn H (wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx) d0 0 WOTS_MAX_STEP s.1 0#128)
      set r1 := evalWithAnswerFn H (wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx + 1) d1 0 WOTS_MAX_STEP s.2 0#128)
      set pks' : Fin 20 → Bytes 16 := fun k => if k.val == 2 * pairIdx then r0.1 else if k.val == 2 * pairIdx + 1 then r1.1 else pks k
      set sig' : Fin 20 → Bytes 16 := fun k => if k.val == 2 * pairIdx then r0.2 else if k.val == 2 * pairIdx + 1 then r1.2 else sig k
      constructor
      · intro hj
        have hlt : j.val < 2 * (pairIdx + 1) := by omega
        have hkeep := (ih pks' sig' j).1 hlt
        have hne0 : (j.val == 2 * pairIdx) = false := beq_false_of_ne (by omega)
        have hne1 : (j.val == 2 * pairIdx + 1) = false := beq_false_of_ne (by omega)
        simp only [pks', sig', hne0, hne1, Bool.false_eq_true, ite_false] at hkeep
        exact hkeep
      · intro hge hlt
        by_cases hj0 : j.val = 2 * pairIdx
        · have hkeep := (ih pks' sig' j).1 (by omega)
          have hdiv : j.val / 2 = pairIdx := by omega
          have hmod : j.val % 2 = 0 := by omega
          have h0lt : 2 * pairIdx < 20 := by omega
          have hj_eq : (⟨2 * pairIdx, h0lt⟩ : Fin 20) = j := Fin.ext hj0.symm
          have hd0 : d0 = (digs j).toNat := by simp [d0, harvestDigit, h0lt, hj_eq]
          have hd_le : (digs j).toNat ≤ WOTS_MAX_STEP := by have := (digs j).isLt; unfold WOTS_MAX_STEP; omega
          have hr0_1 : r0.1 = evalWithAnswerFn H (wotsChain layer treeIdx leafIdx (2 * pairIdx) 0 WOTS_MAX_STEP s.1) := by
            have := congrArg (evalWithAnswerFn H)
              (wotsChainHarvest_fst layer treeIdx leafIdx (2 * pairIdx) d0 0 WOTS_MAX_STEP s.1 0#128)
            simpa [r0] using this
          have hr0_2 : r0.2 = evalWithAnswerFn H (wotsChain layer treeIdx leafIdx (2 * pairIdx) 0 (digs j).toNat s.1) := by
            have := eval_wotsChainHarvest_snd H layer treeIdx leafIdx (2 * pairIdx) 0 (digs j).toNat WOTS_MAX_STEP s.1 0#128 hd_le
            simpa [r0, hd0] using this
          simp only [hdiv, hmod, ite_true]
          rw [hkeep.1, hkeep.2]
          simp only [pks', sig', hj0, beq_self_eq_true, ite_true]
          exact ⟨hr0_1, hr0_2⟩
        · by_cases hj1 : j.val = 2 * pairIdx + 1
          · have hkeep := (ih pks' sig' j).1 (by omega)
            have hdiv : j.val / 2 = pairIdx := by omega
            have hmod : j.val % 2 ≠ 0 := by omega
            have h1lt : 2 * pairIdx + 1 < 20 := by omega
            have hj_eq : (⟨2 * pairIdx + 1, h1lt⟩ : Fin 20) = j := Fin.ext hj1.symm
            have hd1 : d1 = (digs j).toNat := by simp [d1, harvestDigit, h1lt, hj_eq]
            have hd_le : (digs j).toNat ≤ WOTS_MAX_STEP := by have := (digs j).isLt; unfold WOTS_MAX_STEP; omega
            have hr1_1 : r1.1 = evalWithAnswerFn H (wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s.2) := by
              have := congrArg (evalWithAnswerFn H)
                (wotsChainHarvest_fst layer treeIdx leafIdx (2 * pairIdx + 1) d1 0 WOTS_MAX_STEP s.2 0#128)
              simpa [r1] using this
            have hr1_2 : r1.2 = evalWithAnswerFn H (wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 (digs j).toNat s.2) := by
              have := eval_wotsChainHarvest_snd H layer treeIdx leafIdx (2 * pairIdx + 1) 0 (digs j).toNat WOTS_MAX_STEP s.2 0#128 hd_le
              simpa [r1, hd1] using this
            have hne0 : (2 * pairIdx + 1 == 2 * pairIdx) = false := beq_false_of_ne (by omega)
            simp only [hdiv, hmod, ite_false]
            rw [hkeep.1, hkeep.2]
            simp only [pks', sig', hj1, hne0, Bool.false_eq_true, beq_self_eq_true, ite_false, ite_true]
            exact ⟨hr1_1, hr1_2⟩
          · exact (ih pks' sig' j).2 (by omega) (by omega)

private theorem eval_wotsVerifyChains_spec (H : Hash) (layer : Fin 5) (treeIdx leafIdx : Nat)
    (dig : BitVec 256) (sig : Fin 20 → Bytes 16) :
    ∀ (rem idx : Nat) (acc : Fin 20 → Bytes 16) (j : Fin 20),
      (j.val < idx →
        evalWithAnswerFn H (wotsVerifyChains layer treeIdx leafIdx dig sig rem idx acc) j = acc j) ∧
      (idx ≤ j.val → j.val < idx + rem →
        evalWithAnswerFn H (wotsVerifyChains layer treeIdx leafIdx dig sig rem idx acc) j =
          evalWithAnswerFn H (wotsChain layer treeIdx leafIdx j.val
            (wotsDigit dig j).toNat (WOTS_MAX_STEP - (wotsDigit dig j).toNat) (sig j)))
  | 0, idx, acc, j => by
      constructor
      · intro _; simp [wotsVerifyChains]
      · intro h1 h2; omega
  | rem + 1, idx, acc, j => by
      have ih := eval_wotsVerifyChains_spec H layer treeIdx leafIdx dig sig rem (idx + 1)
      simp only [wotsVerifyChains, evalWithAnswerFn_bind]
      set ep := evalWithAnswerFn H (wotsVerifyOneChain layer treeIdx leafIdx idx dig sig)
      set acc' : Fin 20 → Bytes 16 := fun k => if k.val == idx then ep else acc k
      constructor
      · intro hj
        have hkeep := (ih acc' j).1 (by omega)
        have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
        simp only [acc', hne, Bool.false_eq_true, ite_false] at hkeep
        exact hkeep
      · intro hge hlt
        by_cases hjeq : j.val = idx
        · have hkeep := (ih acc' j).1 (by omega)
          have hjlt : idx < 20 := by omega
          have hjfin : (⟨idx, hjlt⟩ : Fin 20) = j := Fin.ext hjeq.symm
          rw [hkeep]
          simp only [acc', hjeq, beq_self_eq_true, ite_true, ep, wotsVerifyOneChain, hjlt,
            dite_true, hjfin]
        · exact (ih acc' j).2 (by omega) (by omega)

/-- **WOTS+C functional completeness:** if `wotsCtr` gives a good digest `dig` for `msgRoot`,
and `wotsLeafGen` harvests a signature using `wotsDigit dig`, then `wotsVerify` recovers the
exact same leaf public key. -/
theorem wotsVerify_honest (H : Hash) (layer : Fin 5) (treeIdx leafIdx : Nat)
    (sk : SecretKey) (msgRoot : Bytes 16) (wotsCtr : Bytes 3) (dig : BitVec 256)
    (hdig : evalWithAnswerFn H (hashDigestC layer treeIdx leafIdx msgRoot wotsCtr) = dig)
    (hgood : wotsDigestGood dig = true) :
    let res := evalWithAnswerFn H (wotsLeafGen layer treeIdx leafIdx sk (some (wotsDigit dig)))
    ∃ sig, res.2 = some sig ∧
      (evalWithAnswerFn H (wotsVerify layer treeIdx leafIdx msgRoot wotsCtr sig)).1 = some res.1 := by
  dsimp only
  simp only [wotsLeafGen, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
  set pairRes := evalWithAnswerFn H
    (wotsLeafPairs layer treeIdx leafIdx sk (some (wotsDigit dig)) WOTS_PAIRS 0
      (fun _ => 0#128) (fun _ => 0#128))
  refine ⟨pairRes.2, rfl, ?_⟩
  simp only [wotsVerify, evalWithAnswerFn_bind, hdig, hgood, Bool.not_true, Bool.false_eq_true,
    ite_false, evalWithAnswerFn_pure, Option.some.injEq]
  apply congrArg (fun pks => evalWithAnswerFn H (hashWotsPk layer treeIdx leafIdx pks))
  funext j
  have hvp := (eval_wotsVerifyChains_spec H layer treeIdx leafIdx dig pairRes.2 WOTS_ELL 0
    (fun _ => 0#128) j).2 (Nat.zero_le _) (by simp [WOTS_ELL])
  have hlp := (eval_wotsLeafPairs_spec H layer treeIdx leafIdx sk (wotsDigit dig) WOTS_PAIRS 0
    (fun _ => 0#128) (fun _ => 0#128) j).2 (Nat.zero_le _) (by simp [WOTS_PAIRS])
  rw [hvp, hlp.2, hlp.1]
  have hd_le : (wotsDigit dig j).toNat ≤ WOTS_MAX_STEP := by
    have := (wotsDigit dig j).isLt; unfold WOTS_MAX_STEP; omega
  have hadd := congrArg (evalWithAnswerFn H)
    (wotsChain_add layer treeIdx leafIdx j.val 0 (wotsDigit dig j).toNat
      (WOTS_MAX_STEP - (wotsDigit dig j).toNat)
      (if j.val % 2 = 0 then (evalWithAnswerFn H (hashPrf2Wots layer treeIdx leafIdx (j.val / 2) sk)).1
       else (evalWithAnswerFn H (hashPrf2Wots layer treeIdx leafIdx (j.val / 2) sk)).2))
  rw [Nat.add_sub_of_le hd_le, Nat.zero_add] at hadd
  rw [evalWithAnswerFn_bind] at hadd
  exact hadd.symm

end ShrincsGolfCandidate.W3.Spec
