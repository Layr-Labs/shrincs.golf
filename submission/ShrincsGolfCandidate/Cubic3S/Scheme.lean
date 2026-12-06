import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Codebook
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Lib.BudgetsInfra

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Ideal Functional Specification (`keygen`, `sign`, `verify`)

Pure `OracleComp HashSpec` ideal programs matching `CUBIC3S_SPEC.md` and the verified RV64IM reference
`cubic3s_ref.py` query-for-query and bit-for-bit:

1. **FTS (`u = 3`, `R_MID = 16` seedless `L = 3` rows `s = 0..15` with `phys_caps_mid = (7, 7, 7)`,
   terminal `s = 16` `SdT2` `L = 2` with `caps_term = (7, 7, 11)` and Tag `5` `H_fts_leaf`, upper
   `u = 3` Merkle at `s = 17` with merged root)**:
   - `ftsGuardRed`: `step1NodeOf` on `(s = 16, j = 2, st = 0)` ONLY; `chainNodeOf` on all other guard steps.
   - Row roots `s = 16..1` reduce with `chainNodeOf`; ONLY `(s = 0, j = 0)` and `s = 17` upper merges use `merkleNodeOf`.
   - Exact block counts: `ftsSignM` = `808,846`, `ftsVerifyM` = `543`.
2. **Hypertree (`d = 4`, `h = (9, 10, 9, 9)`, `N = (512, 1024, 512, 480)`, 2-line hetero WOTS+C)**:
   - Halved 2-for-1 `wireWotsPrf`, `wotsChainRed` (`step1NodeOf` at `st = 0`, `chainNodeOf` at `st ≥ 1`).
   - `EXT-PAD` secret pad leaves (`leaf ∈ [480, 512)` on `L3`): `1` `wireWotsPrf` + `1` 1-block `wirePadLeaf`.
   - Merged roots on `L0..L2`, `skip_top` on `L3`.
   - Exact block counts: `keygenIdeal` = `395,135`, `verifyIdeal` ≤ `2,332`.
3. **All-layer `BAD_LIST` Memoized Path Rejection (`L0..L3`, `REJ_CAP = 11`, `M_FTS = 2^26`)**:
   - `signIdeal` (memoized & capped, matching RV64IM) vs `signIdealPlain` (unmemoized uncapped reference
     for `BlindSim`), with `evalWithAnswerFn_signIdeal_eq_plain`, `evalWithAnswerFn_signIdeal_some`,
     `queryTrace_signTryLoopMemo_sublist`, `compBlocks_signIdeal_le_plain`, and `honest_correct`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.FiniteTable (Programs hQuery)
open ShrincsGolfCandidate.Lib.BudgetsInfra (searchLoop compBlocks compBlocks_pure compBlocks_hQuery
  compBlocks_bind evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open scoped BigOperators

set_option maxHeartbeats 800000

/-! ### 1. Keys, Slot Bases, & Small List Helpers -/

/-- Secret seed `SK_SEED = sk[0..127]` (`ADDR_SK_SEED = 0x0010`). -/
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128

/-- Secret PRF key `SK_PRF = sk[128..255]` (`ADDR_SK_PRF = 0x0020`). -/
def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

/-- Offset of layer `l`'s non-step-1 WOTS chains inside `ParsedSig.chains` (`132` slots). -/
def htChainBase : Nat → Nat
  | 0 => 50
  | 1 => 70
  | 2 => 91
  | _ => 110

/-- Offset of layer `l`'s Merkle auth nodes inside `ParsedSig.merkle` (`40` slots). -/
def htMerkleBase : Nat → Nat
  | 0 => 3
  | 1 => 12
  | 2 => 22
  | _ => 31

/-- Unique step-1 chain index `ci < htL l` with `d[ci] = htBase l ci - 2`, or `0` if none.
    Matches `ref_decode_wots` (`s1_idx`) bit-for-bit. -/
def wotsStep1Idx (l : Nat) (d : WotsDigits l) : Nat :=
  (List.range (htL l)).foldl
    (fun acc ci => if h : ci < htL l then if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else acc else acc) 0

theorem wotsStep1Idx_lt {l : Nat} (hl : l < D_LAYERS) (d : WotsDigits l) : wotsStep1Idx l d < htL l := by
  have hpos : 0 < htL l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  unfold wotsStep1Idx
  suffices ∀ (xs : List Nat) (acc : Nat), acc < htL l →
      xs.foldl (fun a ci => if h : ci < htL l then if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else a else a) acc < htL l by
    exact this _ 0 hpos
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs with h1 _
    · exact h1
    · exact hacc
    · exact hacc

/-- Remove element at index `i` from a list (splits `htL l` chains into step-1 + `htL l - 1` others). -/
def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: removeAt i xs

theorem length_removeAt {α : Type} : ∀ (i : Nat) (xs : List α), i < xs.length →
    (removeAt i xs).length = xs.length - 1
  | _, [], hi => by simp at hi
  | 0, _ :: xs, _ => by simp [removeAt]
  | i + 1, _ :: xs, hi => by
    simp only [removeAt, List.length_cons]
    have h1 := length_removeAt i xs (by simpa using hi)
    have hpos : 1 ≤ xs.length := by simp at hi; omega
    omega

theorem getD_removeAt_lt {α : Type} (d0 : α) : ∀ (i j : Nat) (xs : List α), j < i →
    (removeAt i xs).getD j d0 = xs.getD j d0
  | _, _, [], _ => by simp [removeAt]
  | 0, _, _ :: _, hj => by omega
  | i + 1, 0, _ :: _, _ => by simp [removeAt]
  | i + 1, j + 1, _ :: xs, hj => by
    simpa [removeAt] using getD_removeAt_lt d0 i j xs (by omega)

theorem getD_removeAt_ge {α : Type} (d0 : α) : ∀ (i j : Nat) (xs : List α), i ≤ j →
    (removeAt i xs).getD j d0 = xs.getD (j + 1) d0
  | _, _, [], _ => by simp [removeAt]
  | 0, _, _ :: _, _ => by simp [removeAt]
  | i + 1, 0, _ :: _, hj => by omega
  | i + 1, j + 1, _ :: xs, hj => by
    simpa [removeAt] using getD_removeAt_ge d0 i j xs (by omega)

/-- Reconstruct layer `l`'s `htL l` WOTS chain list from `s1` (at `i1`) and `oths` (`htL l - 1` nodes). -/
def slotChainNode (s1 : Node) (oths : List Node) (i1 ci : Nat) : Node :=
  if ci = i1 then s1 else if ci < i1 then oths.getD ci 0 else oths.getD (ci - 1) 0

theorem slotChainNode_of_list (xs : List Node) (i1 ci : Nat) (_hi1 : i1 < xs.length) :
    slotChainNode (xs.getD i1 0) (removeAt i1 xs) i1 ci = xs.getD ci 0 := by
  unfold slotChainNode
  split_ifs with h1 h2
  · rw [h1]
  · exact getD_removeAt_lt 0 i1 ci xs h2
  · have hge : i1 ≤ ci - 1 := by omega
    rw [getD_removeAt_ge 0 i1 (ci - 1) xs hge, show ci - 1 + 1 = ci by omega]

theorem mem_removeAt {α : Type} : ∀ {i : Nat} {xs : List α} {x : α}, x ∈ removeAt i xs → x ∈ xs
  | _, [], _, hx => by simp [removeAt] at hx
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | i + 1, y :: xs, x, hx => by
    simp only [removeAt, List.mem_cons] at hx ⊢
    rcases hx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_removeAt h)

/-! ### 2. Exact Query Trace (for Memoization Sublist & Compression Bounds) -/

/-- Exact ordered list of `HASH` queries issued by `oa` under deterministic oracle `h`. -/
def queryTrace (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

@[simp] theorem queryTrace_pure (h : Hash) {α : Type} (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

@[simp] theorem queryTrace_hQuery (h : Hash) (q : Query) :
    queryTrace h (hQuery q) = [q] := rfl

theorem queryTrace_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    queryTrace h (oa >>= f) = queryTrace h oa ++ queryTrace h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [queryTrace]
  | query_bind q k ih =>
    change q :: queryTrace h (k (h q) >>= f) = (q :: queryTrace h (k (h q))) ++ _
    rw [ih (h q)]; rfl

theorem compBlocks_eq_sum_queryTrace (h : Hash) {α : Type} (oa : OracleComp HashSpec α) :
    compBlocks h oa = ((queryTrace h oa).map Query.blocks).sum := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + ((queryTrace h (k (h q))).map Query.blocks).sum
    rw [ih (h q)]

private theorem sublist_sum_le : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => le_trans (sublist_sum_le h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => Nat.add_le_add_left (sublist_sum_le h) _

/-! ### 3. FTS Ideal Primitives (`u = 3`, `R_MID = 16`, `SdT2`, `phys_caps_mid = (7, 7, 7)`) -/

/-- FTS guard-step reduction: `step1NodeOf` ONLY at terminal leaf guard step `st = 0`; `chainNodeOf` elsewhere. -/
def ftsGuardRed (isTermLeaf : Bool) (st : Nat) (ans : BitVec 256) : Node :=
  if isTermLeaf ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Run `steps` FTS guard-chain steps starting at step `start` on `nd`. -/
def ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireFtsGuard pos s j who idx start nd)
      ftsGuardChainM pos s j who idx isTermLeaf (start + 1) steps (ftsGuardRed isTermLeaf start ans)

theorem ftsGuardChainM_add (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ s1 s2 start nd,
      (do let mid ← ftsGuardChainM pos s j who idx isTermLeaf start s1 nd
          ftsGuardChainM pos s j who idx isTermLeaf (start + s1) s2 mid) =
      ftsGuardChainM pos s j who idx isTermLeaf start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [ftsGuardChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [ftsGuardChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (ftsGuardRed isTermLeaf start ans)

theorem compBlocks_ftsGuardChainM (h : Hash) (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd, compBlocks h (ftsGuardChainM pos s j who idx isTermLeaf start steps nd) = steps := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; simp [ftsGuardChainM]
  | succ steps ih =>
    intro nd
    simp only [ftsGuardChainM, compBlocks_bind, compBlocks_hQuery, wireFtsGuard_blocks, ih]
    omega

theorem inChain_ftsGuardChainM_of_pos (h : Hash) (pos s j who idx : Nat) :
    ∀ start steps nd, (isTermLeaf : Bool) → (isTermLeaf = false ∨ start + steps ≥ 2) →
      steps ≥ 1 → InChain (evalWithAnswerFn h (ftsGuardChainM pos s j who idx isTermLeaf start steps nd)) := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _ _ _ h1; omega
  | succ steps ih =>
    intro nd isTermLeaf hcond _
    cases steps with
    | zero =>
      rw [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ftsGuardChainM, evalWithAnswerFn_pure, ftsGuardRed]
      have hnot : ¬ (isTermLeaf = true ∧ start = 0) := by
        rcases hcond with hf | hge
        · simp [hf]
        · omega
      rw [if_neg hnot]
      exact inChain_chainNodeOf _
    | succ steps' =>
      rw [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      exact ih (start + 1) _ isTermLeaf (hcond.elim Or.inl fun hge => Or.inr (by omega)) (by omega)

theorem inStep1_ftsGuardChainM (h : Hash) (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd, InStep1 nd →
      InStep1 (evalWithAnswerFn h (ftsGuardChainM pos s j who idx isTermLeaf start steps nd)) := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _ hnd; exact hnd
  | succ steps ih =>
    intro nd _
    rw [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    unfold ftsGuardRed
    split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

theorem inChain_ftsGuardChainM (h : Hash) (pos s j who idx : Nat) :
    ∀ start steps nd, InChain nd →
      InChain (evalWithAnswerFn h (ftsGuardChainM pos s j who idx false start steps nd)) := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _ hnd; exact hnd
  | succ steps ih =>
    intro nd _
    rw [ftsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    simp only [ftsGuardRed, Bool.false_eq_true, false_and, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- Run a guard chain of length `cap`, optionally saving the intermediate node at step `cap - d`. -/
def ftsGuardWithSave (pos s j who idx cap : Nat) (isTermLeaf : Bool)
    (saveD : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveD with
  | none => do
      let e ← ftsGuardChainM pos s j who idx isTermLeaf 0 cap nd
      pure (e, none)
  | some d => do
      let pre := cap - d
      let mid ← ftsGuardChainM pos s j who idx isTermLeaf 0 pre nd
      let e ← ftsGuardChainM pos s j who idx isTermLeaf pre d mid
      pure (e, some mid)

theorem evalWithAnswerFn_ftsGuardWithSave_fst (h : Hash) (pos s j who idx cap : Nat)
    (isTermLeaf : Bool) (saveD : Option Nat) (nd : Node)
    (hle : ∀ d, saveD = some d → d ≤ cap) :
    (evalWithAnswerFn h (ftsGuardWithSave pos s j who idx cap isTermLeaf saveD nd)).1 =
      evalWithAnswerFn h (ftsGuardChainM pos s j who idx isTermLeaf 0 cap nd) := by
  cases saveD with
  | none => simp [ftsGuardWithSave]
  | some d =>
    have hd : d ≤ cap := hle d rfl
    have hadd := congrArg (evalWithAnswerFn h) (ftsGuardChainM_add pos s j who idx isTermLeaf (cap - d) d 0 nd)
    simp only [Nat.zero_add, Nat.sub_add_cancel hd, evalWithAnswerFn_bind] at hadd
    simpa [ftsGuardWithSave, evalWithAnswerFn_bind] using hadd

theorem compBlocks_ftsGuardWithSave (h : Hash) (pos s j who idx cap : Nat)
    (isTermLeaf : Bool) (saveD : Option Nat) (nd : Node)
    (hle : ∀ d, saveD = some d → d ≤ cap) :
    compBlocks h (ftsGuardWithSave pos s j who idx cap isTermLeaf saveD nd) = cap := by
  cases saveD with
  | none => simp only [ftsGuardWithSave, compBlocks_bind, compBlocks_ftsGuardChainM, compBlocks_pure, Nat.add_zero]
  | some d =>
    have hd : d ≤ cap := hle d rfl
    simp only [ftsGuardWithSave, compBlocks_bind, compBlocks_ftsGuardChainM, compBlocks_pure]
    omega

/-- Merge two guarded children at `(pos, s, j, who, pidx)` with guard length `cap`, saving the
    sibling guard node when `saveTarget = some sibIdx` equals `2 * pidx` or `2 * pidx + 1`. -/
def ftsMergePairM (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (left right : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let cl := 2 * pidx
  let cr := 2 * pidx + 1
  let saveL := match saveSib with | some (sib, d) => if cl = sib then some d else none | none => none
  let saveR := match saveSib with | some (sib, d) => if cr = sib then some d else none | none => none
  let (gl, svL) ← ftsGuardWithSave pos s j who cl cap false saveL left
  let (gr, svR) ← ftsGuardWithSave pos s j who cr cap false saveR right
  let ans ← hQuery (wireFtsNode pos s j who pidx gl gr)
  let out := if isRow0Root then merkleNodeOf ans else chainNodeOf ans
  pure (out, svL.or svR)

theorem compBlocks_ftsMergePairM (h : Hash) (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (left right : Node)
    (hle : ∀ sib d, saveSib = some (sib, d) → d ≤ cap) :
    compBlocks h (ftsMergePairM pos s j who pidx cap isRow0Root saveSib left right) = 2 * cap + 1 := by
  unfold ftsMergePairM
  have h1 : ∀ d, (match saveSib with | some (sib, d) => if 2 * pidx = sib then some d else none | none => none) = some d → d ≤ cap := by
    intro d hd; cases saveSib with
    | none => cases hd
    | some p =>
      dsimp only at hd
      by_cases h : 2 * pidx = p.1
      · rw [if_pos h] at hd; cases hd; exact hle p.1 p.2 rfl
      · rw [if_neg h] at hd; cases hd
  have h2 : ∀ d, (match saveSib with | some (sib, d) => if 2 * pidx + 1 = sib then some d else none | none => none) = some d → d ≤ cap := by
    intro d hd; cases saveSib with
    | none => cases hd
    | some p =>
      dsimp only at hd
      by_cases h : 2 * pidx + 1 = p.1
      · rw [if_pos h] at hd; cases hd; exact hle p.1 p.2 rfl
      · rw [if_neg h] at hd; cases hd
  simp only [compBlocks_bind, compBlocks_ftsGuardWithSave _ _ _ _ _ _ _ _ _ _ h1,
    compBlocks_ftsGuardWithSave _ _ _ _ _ _ _ _ _ _ h2, compBlocks_hQuery, wireFtsNode_blocks, compBlocks_pure]
  omega

theorem evalWithAnswerFn_ftsMergePairM_fst (h : Hash) (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (left right : Node)
    (hle : ∀ sib d, saveSib = some (sib, d) → d ≤ cap) :
    (evalWithAnswerFn h (ftsMergePairM pos s j who pidx cap isRow0Root saveSib left right)).1 =
      (evalWithAnswerFn h (ftsMergePairM pos s j who pidx cap isRow0Root none left right)).1 := by
  unfold ftsMergePairM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have h1 : ∀ d, (match saveSib with | some (sib, d) => if 2 * pidx = sib then some d else none | none => none) = some d → d ≤ cap := by
    intro d hd; cases saveSib with
    | none => cases hd
    | some p =>
      dsimp only at hd
      by_cases h : 2 * pidx = p.1
      · rw [if_pos h] at hd; cases hd; exact hle p.1 p.2 rfl
      · rw [if_neg h] at hd; cases hd
  have h2 : ∀ d, (match saveSib with | some (sib, d) => if 2 * pidx + 1 = sib then some d else none | none => none) = some d → d ≤ cap := by
    intro d hd; cases saveSib with
    | none => cases hd
    | some p =>
      dsimp only at hd
      by_cases h : 2 * pidx + 1 = p.1
      · rw [if_pos h] at hd; cases hd; exact hle p.1 p.2 rfl
      · rw [if_neg h] at hd; cases hd
  rw [evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ h1,
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ h2,
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ none _ (by simp),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ none _ (by simp)]

/-- Build one `SdT2` terminal owner (`s = 16`, `4` leaves, halved PRF + Tag `5` leaf hash + `j = 1, 0`).
    Matches `ref_fts_sign` lines 507–564 query-for-query. -/
def ftsTermOwnerM (skSeed : BitVec 128) (pos who : Nat) (targetLeaf : Option Nat) (cw : Cw3) :
    OracleComp HashSpec (Node × Option (Node × Node × Node)) := do
  -- Leaves 0, 1 (PRF pair 0)
  let p0 ← hQuery (wireFtsPrf pos who 0 skSeed)
  let sd0 := seedNode (p0.extractLsb' 0 128)
  let sd1 := seedNode (p0.extractLsb' 128 128)
  let (g0, svL0) ← ftsGuardWithSave pos S_TERM 2 who 0 CAPS_TERM_2 true
    (if targetLeaf = some 0 then some (cw 2) else none) sd0
  let e0 := chainNodeOf (← hQuery (wireFtsLeaf pos who 0 g0))
  let (g1, svL1) ← ftsGuardWithSave pos S_TERM 2 who 1 CAPS_TERM_2 true
    (if targetLeaf = some 1 then some (cw 2) else none) sd1
  let e1 := chainNodeOf (← hQuery (wireFtsLeaf pos who 1 g1))
  -- Leaves 2, 3 (PRF pair 1)
  let p1 ← hQuery (wireFtsPrf pos who 1 skSeed)
  let sd2 := seedNode (p1.extractLsb' 0 128)
  let sd3 := seedNode (p1.extractLsb' 128 128)
  let (g2, svL2) ← ftsGuardWithSave pos S_TERM 2 who 2 CAPS_TERM_2 true
    (if targetLeaf = some 2 then some (cw 2) else none) sd2
  let e2 := chainNodeOf (← hQuery (wireFtsLeaf pos who 2 g2))
  let (g3, svL3) ← ftsGuardWithSave pos S_TERM 2 who 3 CAPS_TERM_2 true
    (if targetLeaf = some 3 then some (cw 2) else none) sd3
  let e3 := chainNodeOf (← hQuery (wireFtsLeaf pos who 3 g3))
  -- j = 1: (e0, e1) -> e4, (e2, e3) -> e5
  let save1 := targetLeaf.map fun tl => (tl ^^^ 1, cw 1)
  let (e4, sv1a) ← ftsMergePairM pos S_TERM 1 who 0 CAPS_TERM_1 false save1 e0 e1
  let (e5, sv1b) ← ftsMergePairM pos S_TERM 1 who 1 CAPS_TERM_1 false save1 e2 e3
  -- j = 0: (e4, e5) -> root (chainNodeOf!)
  let save0 := targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 0)
  let (root, sv0) ← ftsMergePairM pos S_TERM 0 who 0 CAPS_TERM_0 false save0 e4 e5
  let svL := ((svL0.or svL1).or svL2).or svL3
  let sv1 := sv1a.or sv1b
  match svL, sv1, sv0 with
  | some nL, some n1, some n0 => pure (root, some (nL, n1, n0))
  | _, _, _ => pure (root, none)

theorem compBlocks_ftsTermOwnerM (h : Hash) (skSeed : BitVec 128) (pos who : Nat)
    (targetLeaf : Option Nat) (cw : Cw3) (hcw : termCwValid cw) :
    compBlocks h (ftsTermOwnerM skSeed pos who targetLeaf cw) = 95 := by
  have hc0 : cw 0 ≤ CAPS_TERM_0 := hcw.1
  have hc1 : cw 1 ≤ CAPS_TERM_1 := hcw.2.1
  have hc2 : cw 2 ≤ CAPS_TERM_2 := hcw.2.2.1
  unfold ftsTermOwnerM
  have hl : ∀ k d, (if targetLeaf = some k then some (cw 2) else none) = some d → d ≤ CAPS_TERM_2 := by
    intro k d hd
    by_cases hk : targetLeaf = some k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hd; rw [← hd]; exact hc2
    · simp [hk] at hd
  have hm1 : ∀ sib d, (targetLeaf.map fun tl => (tl ^^^ 1, cw 1)) = some (sib, d) → d ≤ CAPS_TERM_1 := by
    intro sib d hd; cases targetLeaf with | none => cases hd | some tl => simp at hd; rw [← hd.2]; exact hc1
  have hm0 : ∀ sib d, (targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 0)) = some (sib, d) → d ≤ CAPS_TERM_0 := by
    intro sib d hd; cases targetLeaf with | none => cases hd | some tl => simp at hd; rw [← hd.2]; exact hc0
  simp only [compBlocks_bind, compBlocks_hQuery, wireFtsPrf_blocks, wireFtsLeaf_blocks,
    compBlocks_ftsGuardWithSave _ _ _ _ _ _ _ _ _ _ (hl _),
    compBlocks_ftsMergePairM _ _ _ _ _ _ _ _ _ _ _ hm1,
    compBlocks_ftsMergePairM _ _ _ _ _ _ _ _ _ _ _ hm0]
  have hmatch : ∀ (a b c : Option Node) (r : Node),
      compBlocks h (match a, b, c with | some x, some y, some z => pure (r, some (x, y, z)) | _, _, _ => pure (r, none)) = 0 := by
    intro a b c r; cases a <;> cases b <;> cases c <;> rfl
  rw [hmatch]
  unfold CAPS_TERM_0 CAPS_TERM_1 CAPS_TERM_2
  omega

/-- Build all `512` owners of terminal `SdT2` row `s = 16` in order `who = 0..511`. -/
def ftsTermRowGo (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    Nat → List Node → Node × Node × Node → OracleComp HashSpec (List Node × (Node × Node × Node))
  | 0, acc, saved => pure (acc.reverse, saved)
  | rem + 1, acc, saved => do
      let who := W_FULL - (rem + 1)
      let (root, sv) ← ftsTermOwnerM skSeed pos who (if who = who15 then some x15 else none) cw
      let saved' := match sv with | some t => t | none => saved
      ftsTermRowGo skSeed pos who15 x15 cw rem (root :: acc) saved'

def ftsTermRowM (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    OracleComp HashSpec (List Node × (Node × Node × Node)) :=
  ftsTermRowGo skSeed pos who15 x15 cw W_FULL [] (0, 0, 0)

theorem compBlocks_ftsTermRowM (h : Hash) (skSeed : BitVec 128) (pos who15 x15 : Nat)
    (cw : Cw3) (hcw : termCwValid cw) :
    compBlocks h (ftsTermRowM skSeed pos who15 x15 cw) = 48640 := by
  unfold ftsTermRowM
  suffices ∀ rem acc saved, compBlocks h (ftsTermRowGo skSeed pos who15 x15 cw rem acc saved) = rem * 95 by
    simpa [W_FULL] using this W_FULL [] (0, 0, 0)
  intro rem
  induction rem with
  | zero => intro _ _; simp [ftsTermRowGo]
  | succ rem ih =>
    intro acc saved
    simp only [ftsTermRowGo, compBlocks_bind, compBlocks_ftsTermOwnerM h skSeed pos _ _ cw hcw, ih]
    omega

/-- Build one seedless `L = 3` middle-row owner `(s, who)` from child row roots `src` (`phys_caps_mid = (7, 7, 7)`).
    Matches `ref_fts_sign` lines 576–637 query-for-query. -/
def ftsMidOwnerM (pos s who : Nat) (src : List Node) (targetLeaf : Option Nat) (cw : Cw3) :
    OracleComp HashSpec (Node × Option (Node × Node × Node)) := do
  let save2 := targetLeaf.map fun tl => (tl ^^^ 1, cw 2)
  let save1 := targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 1)
  let save0 := targetLeaf.map fun tl => ((tl / 4) ^^^ 1, cw 0)
  let c (k : Nat) : Node := src.getD ((who * 8 + k) % W_FULL) 0
  -- j = 2 (8 -> 4, cap = PHYS_MID_2 = 7)
  let (e0, s2a) ← ftsMergePairM pos s 2 who 0 PHYS_MID_2 false save2 (c 0) (c 1)
  let (e1, s2b) ← ftsMergePairM pos s 2 who 1 PHYS_MID_2 false save2 (c 2) (c 3)
  let (e2, s2c) ← ftsMergePairM pos s 2 who 2 PHYS_MID_2 false save2 (c 4) (c 5)
  let (e3, s2d) ← ftsMergePairM pos s 2 who 3 PHYS_MID_2 false save2 (c 6) (c 7)
  -- j = 1 (4 -> 2, cap = PHYS_MID_1 = 7)
  let (e4, s1a) ← ftsMergePairM pos s 1 who 0 PHYS_MID_1 false save1 e0 e1
  let (e5, s1b) ← ftsMergePairM pos s 1 who 1 PHYS_MID_1 false save1 e2 e3
  -- j = 0 (2 -> 1, cap = PHYS_MID_0 = 7; merkleNodeOf ONLY when s = 0!)
  let (root, s0) ← ftsMergePairM pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) save0 e4 e5
  let sv2 := ((s2a.or s2b).or s2c).or s2d
  let sv1 := s1a.or s1b
  match sv2, sv1, s0 with
  | some n2, some n1, some n0 => pure (root, some (n2, n1, n0))
  | _, _, _ => pure (root, none)

theorem compBlocks_ftsMidOwnerM (h : Hash) (pos s who : Nat) (src : List Node)
    (targetLeaf : Option Nat) (cw : Cw3) (hcw : midCwValid cw) :
    compBlocks h (ftsMidOwnerM pos s who src targetLeaf cw) = 105 := by
  have hc0 : cw 0 ≤ PHYS_MID_0 := hcw.1
  have hc1 : cw 1 ≤ PHYS_MID_1 := hcw.2.1
  have hc2 : cw 2 ≤ PHYS_MID_2 := by have := hcw.2.2.1; unfold CAPS_MID_2 at this; unfold PHYS_MID_2; omega
  unfold ftsMidOwnerM
  have hm2 : ∀ sib d, (targetLeaf.map fun tl => (tl ^^^ 1, cw 2)) = some (sib, d) → d ≤ PHYS_MID_2 := by
    intro sib d hd; cases targetLeaf with | none => cases hd | some tl => simp at hd; rw [← hd.2]; exact hc2
  have hm1 : ∀ sib d, (targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 1)) = some (sib, d) → d ≤ PHYS_MID_1 := by
    intro sib d hd; cases targetLeaf with | none => cases hd | some tl => simp at hd; rw [← hd.2]; exact hc1
  have hm0 : ∀ sib d, (targetLeaf.map fun tl => ((tl / 4) ^^^ 1, cw 0)) = some (sib, d) → d ≤ PHYS_MID_0 := by
    intro sib d hd; cases targetLeaf with | none => cases hd | some tl => simp at hd; rw [← hd.2]; exact hc0
  simp only [compBlocks_bind,
    compBlocks_ftsMergePairM _ _ _ _ _ _ _ _ _ _ _ hm2,
    compBlocks_ftsMergePairM _ _ _ _ _ _ _ _ _ _ _ hm1,
    compBlocks_ftsMergePairM _ _ _ _ _ _ _ _ _ _ _ hm0]
  have hmatch : ∀ (a b c : Option Node) (r : Node),
      compBlocks h (match a, b, c with | some x, some y, some z => pure (r, some (x, y, z)) | _, _, _ => pure (r, none)) = 0 := by
    intro a b c r; cases a <;> cases b <;> cases c <;> rfl
  rw [hmatch]
  unfold PHYS_MID_0 PHYS_MID_1 PHYS_MID_2
  omega

/-- Build all `w_s = ftsRowWidth s` owners of middle row `s` in order `who = 0 .. w_s - 1`. -/
def ftsMidRowGo (pos s wS whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    Nat → List Node → Node × Node × Node → OracleComp HashSpec (List Node × (Node × Node × Node))
  | 0, acc, saved => pure (acc.reverse, saved)
  | rem + 1, acc, saved => do
      let who := wS - (rem + 1)
      let (root, sv) ← ftsMidOwnerM pos s who src (if who = whoT then some leafT else none) cw
      let saved' := match sv with | some t => t | none => saved
      ftsMidRowGo pos s wS whoT leafT src cw rem (root :: acc) saved'

def ftsMidRowM (pos s whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    OracleComp HashSpec (List Node × (Node × Node × Node)) :=
  ftsMidRowGo pos s (ftsRowWidth s) whoT leafT src cw (ftsRowWidth s) [] (0, 0, 0)

theorem compBlocks_ftsMidRowM (h : Hash) (pos s whoT leafT : Nat) (src : List Node)
    (cw : Cw3) (hcw : midCwValid cw) :
    compBlocks h (ftsMidRowM pos s whoT leafT src cw) = ftsRowWidth s * 105 := by
  unfold ftsMidRowM
  suffices ∀ rem acc saved, compBlocks h (ftsMidRowGo pos s (ftsRowWidth s) whoT leafT src cw rem acc saved) = rem * 105 by
    exact this (ftsRowWidth s) [] (0, 0, 0)
  intro rem
  induction rem with
  | zero => intro _ _; simp [ftsMidRowGo]
  | succ rem ih =>
    intro acc saved
    simp only [ftsMidRowGo, compBlocks_bind, compBlocks_ftsMidOwnerM h pos s _ src _ cw hcw, ih]
    omega

/-- Path shift helper for row `s` (`s = 15..0`): returns `(leaf_s, who_s)` from `path53`. -/
def ftsMidStep (path53 : Nat) (s : Nat) : Nat × Nat :=
  let curP := path53 / 2 ^ (2 + 3 * (15 - s))
  (curP % 8, (curP / 8) % W_FULL)

/-- Build middle rows `s = 15` down to `0` (`rem = 16` steps, `s = rem - 1`), accumulating the `48` chain nodes. -/
def ftsMidRowsGo (gd : HMsgOut) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, src, saved => pure (src, saved)
  | rem + 1, src, saved => do
      let s := rem
      let (leafT, whoT) := ftsMidStep gd.path53.toNat s
      let cw := if hs : s < R_MID then decodeMidCw (gd.midRanks ⟨s, hs⟩) else decodeMidCw ⟨0, by decide⟩
      let (dst, (n2, n1, n0)) ← ftsMidRowM gd.pos.val s whoT leafT src cw
      ftsMidRowsGo gd rem dst (saved ++ [n2, n1, n0])

/-- Upper `u = 3` Merkle reduction (`8 -> 4 -> 2`, merged root -> `(childL, childR)` + `3` auth nodes).
    Matches `ref_fts_sign` lines 640–652 query-for-query. -/
def ftsUpperSignM (pos u0 : Nat) (lvl0 : List Node) :
    OracleComp HashSpec ((Node × Node) × List Node) := do
  let auth0 := lvl0.getD (u0 ^^^ 1) 0
  let a0 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 0 0 0 (lvl0.getD 0 0) (lvl0.getD 1 0)))
  let a1 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 0 0 1 (lvl0.getD 2 0) (lvl0.getD 3 0)))
  let a2 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 0 0 2 (lvl0.getD 4 0) (lvl0.getD 5 0)))
  let a3 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 0 0 3 (lvl0.getD 6 0) (lvl0.getD 7 0)))
  let lvl1 := [a0, a1, a2, a3]
  let auth1 := lvl1.getD ((u0 / 2) ^^^ 1) 0
  let b0 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 1 0 0 a0 a1))
  let b1 := merkleNodeOf (← hQuery (wireFtsNode pos S_UPPER 1 0 1 a2 a3))
  let lvl2 := [b0, b1]
  let auth2 := lvl2.getD ((u0 / 4) ^^^ 1) 0
  pure ((b0, b1), [auth0, auth1, auth2])

theorem compBlocks_ftsUpperSignM (h : Hash) (pos u0 : Nat) (lvl0 : List Node) :
    compBlocks h (ftsUpperSignM pos u0 lvl0) = 6 := by
  simp only [ftsUpperSignM, compBlocks_bind, compBlocks_hQuery, wireFtsNode_blocks, compBlocks_pure]

/-- Full FTS signer (`ref_fts_sign`): returns `(mergedChildren, ftsStep1, ftsChains50, ftsUpperAuth3)`. -/
def ftsSignM (skSeed : BitVec 128) (gd : HMsgOut) :
    OracleComp HashSpec ((Node × Node) × Node × List Node × List Node) := do
  let x15 := gd.path53.toNat % 4
  let who15 := (gd.path53.toNat / 4) % W_FULL
  let cwT := decodeTermCw gd.termRank
  let (rnext, (nTermL, nTerm1, nTerm0)) ← ftsTermRowM skSeed gd.pos.val who15 x15 cwT
  let (top8, midNodes) ← ftsMidRowsGo gd R_MID rnext []
  let u0 := gd.path53.toNat / 2 ^ 50
  let (children, upperAuth) ← ftsUpperSignM gd.pos.val u0 top8
  pure (children, nTermL, [nTerm1, nTerm0] ++ midNodes, upperAuth)

theorem compBlocks_ftsSignM (h : Hash) (skSeed : BitVec 128) (gd : HMsgOut) :
    compBlocks h (ftsSignM skSeed gd) = FTS_SIGN_BLOCKS := by
  unfold ftsSignM
  have hmid : ∀ rem src saved,
      compBlocks h (ftsMidRowsGo gd rem src saved) =
        (∑ s ∈ Finset.range rem, ftsRowWidth s) * 105 := by
    intro rem
    induction rem with
    | zero => intro _ _; simp [ftsMidRowsGo]
    | succ rem ih =>
      intro src saved
      have hcw : midCwValid (if hs : rem < R_MID then decodeMidCw (gd.midRanks ⟨rem, hs⟩) else decodeMidCw ⟨0, by decide⟩) := by
        split_ifs <;> exact decodeMidCw_valid _
      simp only [ftsMidRowsGo, compBlocks_bind, compBlocks_ftsMidRowM h _ rem _ _ src _ hcw, ih,
        Finset.sum_range_succ, Nat.add_mul]
      omega
  simp only [compBlocks_bind, compBlocks_ftsTermRowM h skSeed _ _ _ _ (decodeTermCw_valid _),
    hmid, compBlocks_ftsUpperSignM, compBlocks_pure]
  have hsum : (∑ s ∈ Finset.range R_MID, ftsRowWidth s) = 7240 := by decide
  rw [hsum]
  unfold FTS_SIGN_BLOCKS
  omega

/-- Full FTS verifier (`ref_fts_verify`): returns the merged root child pair `(childL, childR)`. -/
def ftsVerifyMidGo (gd : HMsgOut) (p : ParsedSig) :
    Nat → Node → OracleComp HashSpec Node
  | 0, cur => pure cur
  | rem + 1, cur => do
      let s := rem
      let step := 15 - s
      let (leaf, who) := ftsMidStep gd.path53.toNat s
      let cw := if hs : s < R_MID then decodeMidCw (gd.midRanks ⟨s, hs⟩) else decodeMidCw ⟨0, by decide⟩
      let cbase := 2 + 3 * step
      let slot (off : Nat) : Node := if h : cbase + off < CHAIN_SLOTS then p.chains ⟨cbase + off, h⟩ else 0
      -- j = 2
      let cur2 ← ftsGuardChainM gd.pos.val s 2 who leaf false 0 PHYS_MID_2 cur
      let sib2 ← ftsGuardChainM gd.pos.val s 2 who (leaf ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
      let (l2, r2) := if leaf % 2 = 0 then (cur2, sib2) else (sib2, cur2)
      let cur ← pure (chainNodeOf (← hQuery (wireFtsNode gd.pos.val s 2 who (leaf / 2) l2 r2)))
      -- j = 1
      let i1 := leaf / 2
      let cur1 ← ftsGuardChainM gd.pos.val s 1 who i1 false 0 PHYS_MID_1 cur
      let sib1 ← ftsGuardChainM gd.pos.val s 1 who (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
      let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur ← pure (chainNodeOf (← hQuery (wireFtsNode gd.pos.val s 1 who (i1 / 2) l1 r1)))
      -- j = 0
      let i0 := i1 / 2
      let cur0 ← ftsGuardChainM gd.pos.val s 0 who i0 false 0 PHYS_MID_0 cur
      let sib0 ← ftsGuardChainM gd.pos.val s 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      let ans0 ← hQuery (wireFtsNode gd.pos.val s 0 who 0 l0 r0)
      let nxt := if s = 0 then merkleNodeOf ans0 else chainNodeOf ans0
      ftsVerifyMidGo gd p rem nxt

def ftsVerifyM (gd : HMsgOut) (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let x15 := gd.path53.toNat % 4
  let who15 := (gd.path53.toNat / 4) % W_FULL
  let cwT := decodeTermCw gd.termRank
  -- Terminal s = 16
  let gtop ← ftsGuardChainM gd.pos.val S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
  let cur := chainNodeOf (← hQuery (wireFtsLeaf gd.pos.val who15 x15 gtop))
  -- j = 1
  let cur1 ← ftsGuardChainM gd.pos.val S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
  let sib1 ← ftsGuardChainM gd.pos.val S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
  let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
  let cur := chainNodeOf (← hQuery (wireFtsNode gd.pos.val S_TERM 1 who15 (x15 / 2) l1 r1))
  -- j = 0
  let i0 := x15 / 2
  let cur0 ← ftsGuardChainM gd.pos.val S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
  let sib0 ← ftsGuardChainM gd.pos.val S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
  let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
  let cur := chainNodeOf (← hQuery (wireFtsNode gd.pos.val S_TERM 0 who15 0 l0 r0))
  -- Mid rows s = 15..0
  let cur ← ftsVerifyMidGo gd p R_MID cur
  -- Upper Merkle u = 3
  let u0 := gd.path53.toNat / 2 ^ 50
  let s0 := p.merkle ⟨0, by decide⟩
  let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0) else (s0, cur)
  let cur := merkleNodeOf (← hQuery (wireFtsNode gd.pos.val S_UPPER 0 0 (u0 / 2) ul0 ur0))
  let s1 := p.merkle ⟨1, by decide⟩
  let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur, s1) else (s1, cur)
  let cur := merkleNodeOf (← hQuery (wireFtsNode gd.pos.val S_UPPER 1 0 (u0 / 4) ul1 ur1))
  let s2 := p.merkle ⟨2, by decide⟩
  pure (if (u0 / 4) % 2 = 0 then (cur, s2) else (s2, cur))

theorem compBlocks_ftsVerifyM (h : Hash) (gd : HMsgOut) (p : ParsedSig) :
    compBlocks h (ftsVerifyM gd p) = FTS_VERIFY_BLOCKS := by
  have hmid : ∀ rem cur, compBlocks h (ftsVerifyMidGo gd p rem cur) = rem * 32 := by
    intro rem
    induction rem with
    | zero => intro _; simp [ftsVerifyMidGo]
    | succ rem ih =>
      intro cur
      have hcw : midCwValid (if hs : rem < R_MID then decodeMidCw (gd.midRanks ⟨rem, hs⟩) else decodeMidCw ⟨0, by decide⟩) := by
        split_ifs <;> exact decodeMidCw_valid _
      have hw := hcw.2.2.2
      unfold ftsVerifyMidGo
      simp only [compBlocks_bind, compBlocks_ftsGuardChainM, compBlocks_hQuery,
        wireFtsNode_blocks, compBlocks_pure, ih]
      unfold W_MID at hw
      unfold PHYS_MID_0 PHYS_MID_1 PHYS_MID_2
      omega
  have hterm := (decodeTermCw_valid gd.termRank).2.2.2
  unfold ftsVerifyM
  simp only [compBlocks_bind, compBlocks_ftsGuardChainM, compBlocks_hQuery,
    wireFtsLeaf_blocks, wireFtsNode_blocks, compBlocks_pure, hmid]
  unfold W_TERM at hterm
  unfold CAPS_TERM_0 CAPS_TERM_1 R_MID FTS_VERIFY_BLOCKS
  omega

/-! ### 4. Hypertree Ideal Primitives (`d = 4`, Hetero WOTS+C, `EXT-PAD` 1-Block, `skip_top`) -/

/-- WOTS chain-step reduction: `step1NodeOf` at `st = 0`, `chainNodeOf` at `st ≥ 1`. -/
def wotsChainRed (st : Nat) (ans : BitVec 256) : Node :=
  if st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Run `steps` HT WOTS chain steps starting at `start` on `nd`. -/
def wotsChainM (l tree leaf ci : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireWotsChain l tree leaf ci start nd)
      wotsChainM l tree leaf ci (start + 1) steps (wotsChainRed start ans)

theorem wotsChainM_add (l tree leaf ci : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← wotsChainM l tree leaf ci start s1 nd
          wotsChainM l tree leaf ci (start + s1) s2 mid) =
      wotsChainM l tree leaf ci start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [wotsChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [wotsChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (wotsChainRed start ans)

theorem compBlocks_wotsChainM (h : Hash) (l tree leaf ci : Nat) :
    ∀ start steps nd, compBlocks h (wotsChainM l tree leaf ci start steps nd) = steps := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; simp [wotsChainM]
  | succ steps ih =>
    intro nd
    simp only [wotsChainM, compBlocks_bind, compBlocks_hQuery, wireWotsChain_blocks, ih]
    omega

theorem inStep1_wotsChainM (h : Hash) (l tree leaf ci : Nat) :
    ∀ start steps nd, InStep1 nd → InStep1 (evalWithAnswerFn h (wotsChainM l tree leaf ci start steps nd)) := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _ hnd; exact hnd
  | succ steps ih =>
    intro nd _
    rw [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih; unfold wotsChainRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

theorem inChain_wotsChainM_ne_one (h : Hash) (l tree leaf ci : Nat) :
    ∀ steps nd, InChain nd → steps ≠ 1 →
      InChain (evalWithAnswerFn h (wotsChainM l tree leaf ci 0 steps nd)) := by
  intro steps nd hnd hne
  match steps with
  | 0 => exact hnd
  | 1 => exact absurd rfl hne
  | steps' + 2 =>
    suffices ∀ k st x, k ≥ 1 → st ≥ 1 → InChain (evalWithAnswerFn h (wotsChainM l tree leaf ci st k x)) by
      rw [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      exact this (steps' + 1) 1 _ (by omega) (by omega)
    intro k
    induction k with
    | zero => intro _ _ h1 _; omega
    | succ k' ih =>
      intro st x _ hst
      cases k' with
      | zero =>
        rw [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, wotsChainM, evalWithAnswerFn_pure,
            wotsChainRed, if_neg (by omega)]
        exact inChain_chainNodeOf _
      | succ k'' =>
        rw [wotsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        exact ih (st + 1) _ (by omega) (by omega)

/-- Build the `htL l` WOTS chains of leaf `(l, tree, leaf)` using halved 2-for-1 `wireWotsPrf`,
    matching `ref_ht_build_leaf` lines 155–180 query-for-query. -/
def wotsLeafChainsGo (skSeed : BitVec 128) (l tree leaf : Nat)
    (targetD : Option (WotsDigits l)) (skipTop : Bool) :
    Nat → Nat → BitVec 128 → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, _, _, eps, sv => pure (eps.reverse, sv.reverse)
  | rem + 1, ci, cached, eps, sv => do
      let (sd, cached') ←
        if ci % 2 = 0 then do
          let ans ← hQuery (wireWotsPrf l tree leaf (ci / 2) skSeed)
          pure (seedNode (ans.extractLsb' 0 128), ans.extractLsb' 128 128)
        else
          pure (seedNode cached, cached)
      let b := htBase l ci
      match targetD with
      | some d =>
          let v := if h : ci < htL l then (d ⟨ci, h⟩).val else 0
          let pre := (b - 1) - v
          let mid ← wotsChainM l tree leaf ci 0 pre sd
          if skipTop then
            wotsLeafChainsGo skSeed l tree leaf targetD skipTop rem (ci + 1) cached' eps (mid :: sv)
          else do
            let top ← wotsChainM l tree leaf ci pre v mid
            wotsLeafChainsGo skSeed l tree leaf targetD skipTop rem (ci + 1) cached' (top :: eps) (mid :: sv)
      | none => do
          let top ← wotsChainM l tree leaf ci 0 (b - 1) sd
          wotsLeafChainsGo skSeed l tree leaf targetD skipTop rem (ci + 1) cached' (top :: eps) sv

/-- Build one normal HT WOTS leaf `(l, tree, leaf)`: chains + 6-block `wireWotsPk` (skipped when `skipTop`). -/
def htBuildLeafM (skSeed : BitVec 128) (l tree leaf : Nat)
    (targetD : Option (WotsDigits l)) (skipTop : Bool) :
    OracleComp HashSpec (Node × List Node) := do
  let (eps, sv) ← wotsLeafChainsGo skSeed l tree leaf targetD skipTop (htL l) 0 0 [] []
  if targetD.isSome && skipTop then
    pure (0, sv)
  else do
    let ans ← hQuery (wireWotsPk l tree leaf eps)
    pure (merkleNodeOf ans, sv)

/-- `EXT-PAD` secret pad leaf on `L3` (`leaf ∈ [480, 512)`): `1` `wireWotsPrf` + `1` 1-block `wirePadLeaf`.
    Exact cost = `2` blocks! -/
def padLeafM (skSeed : BitVec 128) (leaf : Nat) : OracleComp HashSpec Node := do
  let pAns ← hQuery (wireWotsPrf 3 0 leaf 0 skSeed)
  let pkAns ← hQuery (wirePadLeaf leaf (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128))
  pure (merkleNodeOf pkAns)

theorem compBlocks_padLeafM (h : Hash) (skSeed : BitVec 128) (leaf : Nat) :
    compBlocks h (padLeafM skSeed leaf) = 2 := by
  simp only [padLeafM, compBlocks_bind, compBlocks_hQuery, wireWotsPrf_blocks, wirePadLeaf_blocks, compBlocks_pure]

/-- Full HT subtree of height `h` at `(l, tree, base)` (matching `ref_ht_build_tree` for `is_sign = false`
    and sibling subtrees). Returns `(rootNode, rawRootAns, auth, savedChains)`. -/
def htSubtreeM (skSeed : BitVec 128) (l tree : Nat)
    (targetLeaf : Option Nat) (targetD : Option (WotsDigits l)) :
    Nat → Nat → OracleComp HashSpec (Node × BitVec 256 × List Node × List Node)
  | 0, base =>
      if l = 3 ∧ base ≥ htN 3 then do
        let nd ← padLeafM skSeed base
        pure (nd, 0, [], [])
      else do
        let isTgt := targetLeaf = some base
        let (nd, sv) ← htBuildLeafM skSeed l tree base (if isTgt then targetD else none) false
        pure (nd, 0, [], sv)
  | h + 1, base => do
      let (lt, _, authL, svL) ← htSubtreeM skSeed l tree targetLeaf targetD h (2 * base)
      let (rt, _, authR, svR) ← htSubtreeM skSeed l tree targetLeaf targetD h (2 * base + 1)
      let ans ← hQuery (wireHtNode l tree h base lt rt)
      let root := merkleNodeOf ans
      match targetLeaf with
      | none => pure (root, ans, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, ans, authL ++ [rt], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, ans, authR ++ [lt], svR)
          else
            pure (root, ans, [], [])

/-- Merged-root HT signer tree for `l ∈ {0, 1, 2}`: builds left & right halves of height `htHeight l - 1`
    without hashing the root. Returns `((leftHalf, rightHalf), auth, savedChains)`. -/
def htTreeTopM (skSeed : BitVec 128) (l tree leaf : Nat) (d : WotsDigits l) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) := do
  let h1 := htHeight l - 1
  let (lt, _, authL, svL) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 0
  let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 1
  if leaf / 2 ^ h1 = 0 then
    pure ((lt, rt), authL ++ [rt], svL)
  else
    pure ((lt, rt), authR ++ [lt], svR)

/-- `skip_top` HT signer tree for `l = 3`: recurses left-then-right identically to `ref_ht_build_tree`,
    skipping the remaining target-leaf chain steps, target `wireWotsPk`, and all `h` ancestors of `leaf`. -/
def htTreeSkipM (skSeed : BitVec 128) (l tree leaf : Nat) (d : WotsDigits l) :
    Nat → Nat → OracleComp HashSpec (List Node × List Node)
  | 0, base => do
      let (_, sv) ← htBuildLeafM skSeed l tree base (some d) true
      pure ([], sv)
  | h + 1, base =>
      if leaf / 2 ^ h = 2 * base then do
        let (authL, svL) ← htTreeSkipM skSeed l tree leaf d h (2 * base)
        let (rt, _, _, _) ← htSubtreeM skSeed l tree none none h (2 * base + 1)
        pure (authL ++ [rt], svL)
      else do
        let (lt, _, _, _) ← htSubtreeM skSeed l tree none none h (2 * base)
        let (authR, svR) ← htTreeSkipM skSeed l tree leaf d h (2 * base + 1)
        pure (authR ++ [lt], svR)

/-- Layer-`l` HT signer tree (`htTreeTopM` on `0..2`, `htTreeSkipM` on `3`). -/
def htLayerSignM (skSeed : BitVec 128) (l tree leaf : Nat) (d : WotsDigits l) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) :=
  if l < 3 then
    htTreeTopM skSeed l tree leaf d
  else do
    let (auth, sv) ← htTreeSkipM skSeed l tree leaf d (htHeight l) 0
    pure ((0, 0), auth, sv)

/-- Exact compression blocks of one normal WOTS leaf at layer `l`. -/
def htLeafBlocks (l : Nat) : Nat :=
  (htL l + 1) / 2 + (∑ ci ∈ Finset.range (htL l), (htBase l ci - 1)) + 6

theorem htLeafBlocks_eval :
    htLeafBlocks 0 = 1120 ∧ htLeafBlocks 1 = 938 ∧ htLeafBlocks 2 = 1297 ∧ htLeafBlocks 3 = 822 := by
  decide

theorem compBlocks_wotsLeafChainsGo_full (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (targetD : Option (WotsDigits l)) :
    ∀ rem ci cached eps sv, ci + rem = htL l →
      compBlocks h (wotsLeafChainsGo skSeed l tree leaf targetD false rem ci cached eps sv) =
        ((List.range rem).filter fun j => (ci + j) % 2 = 0).length +
          ∑ j ∈ Finset.range rem, (htBase l (ci + j) - 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [wotsLeafChainsGo]
  | succ rem ih =>
    intro ci cached eps sv hsum
    have hci : ci < htL l := by omega
    have hsplit_sum : ∑ j ∈ Finset.range (rem + 1), (htBase l (ci + j) - 1) =
        (htBase l ci - 1) + ∑ j ∈ Finset.range rem, (htBase l (ci + 1 + j) - 1) := by
      rw [Finset.sum_range_succ']; simp [Nat.add_comm, Nat.add_left_comm]
    have hsplit_ev : ((List.range (rem + 1)).filter fun j => (ci + j) % 2 = 0).length =
        (if ci % 2 = 0 then 1 else 0) + ((List.range rem).filter fun j => (ci + 1 + j) % 2 = 0).length := by
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hcomp : ((fun j => decide ((ci + j) % 2 = 0)) ∘ Nat.succ) = (fun j => decide ((ci + 1 + j) % 2 = 0)) := by
        funext j; dsimp only [Function.comp]; congr 2; omega
      rw [hcomp]
      by_cases hev : ci % 2 = 0 <;> simp [hev, Nat.add_comm]
    rw [hsplit_sum, hsplit_ev]
    unfold wotsLeafChainsGo
    cases targetD with
    | none =>
      by_cases hev : ci % 2 = 0
      · simp only [hev, ↓reduceIte, compBlocks_bind, compBlocks_hQuery, wireWotsPrf_blocks,
          compBlocks_pure, compBlocks_wotsChainM, ih (ci + 1) _ _ _ (by omega)]
        omega
      · simp only [hev, ↓reduceIte, compBlocks_bind, compBlocks_pure, compBlocks_wotsChainM,
          ih (ci + 1) _ _ _ (by omega)]
        omega
    | some d =>
      have hv : (d ⟨ci, hci⟩).val ≤ htBase l ci - 1 := Nat.le_pred_of_lt (d ⟨ci, hci⟩).isLt
      by_cases hev : ci % 2 = 0
      · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, Bool.false_eq_true, compBlocks_bind,
          compBlocks_hQuery, wireWotsPrf_blocks, compBlocks_pure, compBlocks_wotsChainM,
          ih (ci + 1) _ _ _ (by omega)]
        omega
      · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, Bool.false_eq_true, compBlocks_bind,
          compBlocks_pure, compBlocks_wotsChainM, ih (ci + 1) _ _ _ (by omega)]
        omega

private theorem count_even_range (n : Nat) :
    ((List.range n).filter fun j => j % 2 = 0).length = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : n % 2 = 0
    · simp [h]; omega
    · simp [h]; omega

theorem compBlocks_htBuildLeafM_full (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (targetD : Option (WotsDigits l)) :
    compBlocks h (htBuildLeafM skSeed l tree leaf targetD false) = htLeafBlocks l := by
  unfold htBuildLeafM htLeafBlocks
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, compBlocks_bind,
    compBlocks_wotsLeafChainsGo_full h skSeed l tree leaf targetD (htL l) 0 0 [] [] (Nat.zero_add _),
    Nat.zero_add, count_even_range, compBlocks_hQuery, wireWotsPk_blocks, compBlocks_pure]

theorem compBlocks_htBuildLeafM_skip (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (d : WotsDigits l) (hd : ValidWots l d) :
    compBlocks h (htBuildLeafM skSeed l tree leaf (some d) true) = htLeafBlocks l - htV l - 6 := by
  have hsum_v : ∑ ci : Fin (htL l), (d ci).val = htV l := hd.1
  have hcongr : ∀ a b, a = b →
      (if h : a < htL l then (d ⟨a, h⟩).val else 0) = (if h : b < htL l then (d ⟨b, h⟩).val else 0) := by
    rintro a _ rfl; rfl
  have hgo : ∀ rem ci cached eps sv, ci + rem = htL l →
      compBlocks h (wotsLeafChainsGo skSeed l tree leaf (some d) true rem ci cached eps sv) =
        ((List.range rem).filter fun j => (ci + j) % 2 = 0).length +
          ∑ j ∈ Finset.range rem, (htBase l (ci + j) - 1 -
            if h : ci + j < htL l then (d ⟨ci + j, h⟩).val else 0) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; simp [wotsLeafChainsGo]
    | succ rem ih =>
      intro ci cached eps sv hsum
      have hci : ci < htL l := by omega
      have hsplit_sum :
          ∑ j ∈ Finset.range (rem + 1),
            (htBase l (ci + j) - 1 - if h : ci + j < htL l then (d ⟨ci + j, h⟩).val else 0) =
          (htBase l ci - 1 - (d ⟨ci, hci⟩).val) +
          ∑ j ∈ Finset.range rem,
            (htBase l (ci + 1 + j) - 1 - if h : ci + 1 + j < htL l then (d ⟨ci + 1 + j, h⟩).val else 0) := by
        rw [Finset.sum_range_succ', Nat.add_comm]
        simp only [Nat.add_zero, hci, ↓reduceDIte]
        apply congrArg ((htBase l ci - 1 - (d ⟨ci, hci⟩).val) + ·)
        apply Finset.sum_congr rfl; intro j _
        have heq : ci + (j + 1) = ci + 1 + j := by omega
        rw [hcongr (ci + (j + 1)) (ci + 1 + j) heq, heq]
      have hsplit_ev : ((List.range (rem + 1)).filter fun j => (ci + j) % 2 = 0).length =
          (if ci % 2 = 0 then 1 else 0) + ((List.range rem).filter fun j => (ci + 1 + j) % 2 = 0).length := by
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have hcomp : ((fun j => decide ((ci + j) % 2 = 0)) ∘ Nat.succ) = (fun j => decide ((ci + 1 + j) % 2 = 0)) := by
          funext j; dsimp only [Function.comp]; congr 2; omega
        rw [hcomp]
        by_cases hev : ci % 2 = 0 <;> simp [hev, Nat.add_comm]
      rw [hsplit_sum, hsplit_ev]
      unfold wotsLeafChainsGo
      by_cases hev : ci % 2 = 0
      · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, compBlocks_bind, compBlocks_hQuery,
          wireWotsPrf_blocks, compBlocks_pure, compBlocks_wotsChainM, ih (ci + 1) _ _ _ (by omega)]
        omega
      · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, compBlocks_bind, compBlocks_pure,
          compBlocks_wotsChainM, ih (ci + 1) _ _ _ (by omega)]
        omega
  unfold htBuildLeafM htLeafBlocks
  simp only [Option.isSome_some, Bool.and_true, ↓reduceIte, compBlocks_bind,
    hgo (htL l) 0 0 [] [] (Nat.zero_add _), compBlocks_pure]
  have hfilt0 : ((List.range (htL l)).filter fun j => (0 + j) % 2 = 0).length = (htL l + 1) / 2 := by
    simpa [Nat.zero_add] using count_even_range (htL l)
  have hsub :
      (∑ j ∈ Finset.range (htL l), (htBase l j - 1 - if h : j < htL l then (d ⟨j, h⟩).val else 0)) +
      (∑ j ∈ Finset.range (htL l), (if h : j < htL l then (d ⟨j, h⟩).val else 0)) =
      ∑ j ∈ Finset.range (htL l), (htBase l j - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hj' : j < htL l := Finset.mem_range.mp hj
    simp only [hj', ↓reduceDIte]
    have hv : (d ⟨j, hj'⟩).val ≤ htBase l j - 1 := Nat.le_sub_one_of_lt (d ⟨j, hj'⟩).isLt
    omega
  have hv_eq : (∑ j ∈ Finset.range (htL l), (if h : j < htL l then (d ⟨j, h⟩).val else 0)) = htV l := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0)]
    simpa [Fin.eta, wotsSum] using hsum_v
  have hsum_0 : (∑ j ∈ Finset.range (htL l), (htBase l (0 + j) - 1 - if h : 0 + j < htL l then (d ⟨0 + j, h⟩).val else 0)) =
      ∑ j ∈ Finset.range (htL l), (htBase l j - 1 - if h : j < htL l then (d ⟨j, h⟩).val else 0) :=
    Finset.sum_congr rfl fun j _ => by rw [hcongr (0 + j) j (Nat.zero_add j), Nat.zero_add]
  rw [hfilt0, hsum_0, ← hsub, hv_eq]
  omega

/-- Exact count of real (non-pad) leaves in subtree `(l, h, base)`. -/
def subtreeRealLeaves (l h base : Nat) : Nat :=
  let lo := base * 2 ^ h
  let hi := (base + 1) * 2 ^ h
  if l = 3 then
    if hi ≤ htN 3 then 2 ^ h else if lo < htN 3 then htN 3 - lo else 0
  else 2 ^ h

theorem compBlocks_htSubtreeM (h : Hash) (skSeed : BitVec 128) (l tree : Nat)
    (targetLeaf : Option Nat) (targetD : Option (WotsDigits l)) :
    ∀ k base,
      compBlocks h (htSubtreeM skSeed l tree targetLeaf targetD k base) =
        subtreeRealLeaves l k base * htLeafBlocks l +
          (2 ^ k - subtreeRealLeaves l k base) * 2 + (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold htSubtreeM subtreeRealLeaves
    simp only [pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    by_cases hl3 : l = 3
    · by_cases hge : base ≥ htN 3
      · simp only [hl3, hge, and_self, ↓reduceIte, compBlocks_bind, compBlocks_padLeafM, compBlocks_pure]
        have h1 : ¬ base + 1 ≤ htN 3 := by omega
        have h2 : ¬ base < htN 3 := by omega
        simp [h1, h2]
      · simp only [hl3, hge, and_false, ↓reduceIte, compBlocks_bind, compBlocks_htBuildLeafM_full, compBlocks_pure]
        have h1 : base + 1 ≤ htN 3 := by omega
        simp [h1]
    · simp only [hl3, false_and, ↓reduceIte, compBlocks_bind, compBlocks_htBuildLeafM_full, compBlocks_pure]
      omega
  | succ k ih =>
    intro base
    unfold htSubtreeM
    have hret : ∀ (a : Node) (ans : BitVec 256) (lt rt : Node) (aL aR sL sR : List Node),
        compBlocks h (match targetLeaf with
          | none => pure (a, ans, [], [])
          | some tl =>
              if tl / 2 ^ k = 2 * base then pure (a, ans, aL ++ [rt], sL)
              else if tl / 2 ^ k = 2 * base + 1 then pure (a, ans, aR ++ [lt], sR)
              else pure (a, ans, [], [])) = 0 := by
      intro a ans lt rt aL aR sL sR
      cases targetLeaf with
      | none => rfl
      | some _ => dsimp only; split_ifs <;> rfl
    simp only [compBlocks_bind, ih (2 * base), ih (2 * base + 1), compBlocks_hQuery, wireHtNode_blocks, hret]
    have hreal : subtreeRealLeaves l (k + 1) base =
        subtreeRealLeaves l k (2 * base) + subtreeRealLeaves l k (2 * base + 1) := by
      unfold subtreeRealLeaves; dsimp only
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      have hlo1 : base * 2 ^ (k + 1) = (2 * base) * 2 ^ k := by rw [hp]; ring
      have hmid : (2 * base + 1) * 2 ^ k = (2 * base) * 2 ^ k + 2 ^ k := by ring
      have hhi : (base + 1) * 2 ^ (k + 1) = (2 * base + 1 + 1) * 2 ^ k := by rw [hp]; ring
      have hhi2 : (2 * base + 1 + 1) * 2 ^ k = (2 * base) * 2 ^ k + 2 * 2 ^ k := by ring
      rw [hlo1, hhi, hp, hmid, hhi2]
      by_cases hl3 : l = 3
      · simp only [hl3, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hl3, ↓reduceIte]; omega
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle_any : ∀ b, subtreeRealLeaves l k b ≤ 2 ^ k := fun b => by
      unfold subtreeRealLeaves; dsimp only
      have h1 : (b + 1) * 2 ^ k = b * 2 ^ k + 2 ^ k := by ring
      rw [h1]; split_ifs <;> omega
    have hleL : subtreeRealLeaves l k (2 * base) ≤ 2 ^ k := hle_any (2 * base)
    have hleR : subtreeRealLeaves l k (2 * base + 1) ≤ 2 ^ k := hle_any (2 * base + 1)
    rw [hreal, pow_succ, Nat.add_mul]
    omega

theorem compBlocks_htTreeTopM (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < 3) (d : WotsDigits l) :
    compBlocks h (htTreeTopM skSeed l tree leaf d) =
      2 ^ htHeight l * htLeafBlocks l + (2 ^ htHeight l - 2) := by
  unfold htTreeTopM
  have hret : ∀ (a b : Node) (aL aR sL sR : List Node),
      compBlocks h (if leaf / 2 ^ (htHeight l - 1) = 0 then pure ((a, b), aL ++ [b], sL)
        else pure ((a, b), aR ++ [a], sR)) = 0 := by
    intro a b aL aR sL sR; split_ifs <;> rfl
  simp only [compBlocks_bind, compBlocks_htSubtreeM, hret, Nat.add_zero]
  have hne3 : l ≠ 3 := by omega
  have hrl0 : subtreeRealLeaves l (htHeight l - 1) 0 = 2 ^ (htHeight l - 1) := by
    simp [subtreeRealLeaves, hne3]
  have hrl1 : subtreeRealLeaves l (htHeight l - 1) 1 = 2 ^ (htHeight l - 1) := by
    simp [subtreeRealLeaves, hne3]
  have hpos : 1 ≤ htHeight l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h2 : 2 ^ htHeight l = 2 ^ (htHeight l - 1) + 2 ^ (htHeight l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    omega
  have hp : 1 ≤ 2 ^ (htHeight l - 1) := Nat.one_le_two_pow
  rw [hrl0, hrl1, h2, Nat.add_mul]
  omega

theorem compBlocks_htTreeSkipM_L3 (h : Hash) (skSeed : BitVec 128) (leaf : Nat)
    (hleaf : leaf < htN 3) (d : WotsDigits 3) (hd : ValidWots 3 d) :
    compBlocks h (htTreeSkipM skSeed 3 0 leaf d (htHeight 3) 0) =
      KEYGEN_BLOCKS - htV 3 - 6 - htHeight 3 := by
  have hlb3 : htLeafBlocks 3 = 822 := htLeafBlocks_eval.2.2.2
  have hv3 : htV 3 = 359 := rfl
  have haux : ∀ k base, base * 2 ^ k ≤ leaf → leaf < (base + 1) * 2 ^ k →
      compBlocks h (htTreeSkipM skSeed 3 0 leaf d k base) =
        (subtreeRealLeaves 3 k base - 1) * 822 + (822 - 359 - 6) +
          (2 ^ k - subtreeRealLeaves 3 k base) * 2 + (2 ^ k - 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro base hlo hhi
      have hbe : base = leaf := by omega
      subst hbe
      have hrl : subtreeRealLeaves 3 0 base = 1 := by
        unfold subtreeRealLeaves; dsimp only
        simp [show base + 1 ≤ htN 3 by omega]
      unfold htTreeSkipM
      simp only [compBlocks_bind, compBlocks_htBuildLeafM_skip h skSeed 3 0 base d hd,
        compBlocks_pure, hrl, hlb3, hv3]
      omega
    | succ k ih =>
      intro base hlo hhi
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      have hstep : ∀ b, (b + 1) * 2 ^ k = b * 2 ^ k + 2 ^ k := fun b => by ring
      have hrl_sum : subtreeRealLeaves 3 (k + 1) base =
          subtreeRealLeaves 3 k (2 * base) + subtreeRealLeaves 3 k (2 * base + 1) := by
        unfold subtreeRealLeaves; dsimp only
        have h1 : base * 2 ^ (k + 1) = (2 * base) * 2 ^ k := by rw [hp]; ring
        have h2 : (base + 1) * 2 ^ (k + 1) = (2 * base + 1 + 1) * 2 ^ k := by rw [hp]; ring
        have hmid : (2 * base + 1) * 2 ^ k = (2 * base) * 2 ^ k + 2 ^ k := by ring
        have hhi2 : (2 * base + 1 + 1) * 2 ^ k = (2 * base) * 2 ^ k + 2 * 2 ^ k := by ring
        rw [h1, h2, hp, hmid, hhi2]; simp only [↓reduceIte]; split_ifs <;> omega
      have hleL : subtreeRealLeaves 3 k (2 * base) ≤ 2 ^ k := by
        unfold subtreeRealLeaves; dsimp only; rw [hstep]; split_ifs <;> omega
      have hleR : subtreeRealLeaves 3 k (2 * base + 1) ≤ 2 ^ k := by
        unfold subtreeRealLeaves; dsimp only; rw [hstep]; split_ifs <;> omega
      have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
      unfold htTreeSkipM
      by_cases hL : leaf / 2 ^ k = 2 * base
      · have hloL : (2 * base) * 2 ^ k ≤ leaf := by rw [← hL]; exact Nat.div_mul_le_self _ _
        have hhiL : leaf < (2 * base + 1) * 2 ^ k := by
          have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
          rw [hL] at this; linarith
        have hrlL_pos : 1 ≤ subtreeRealLeaves 3 k (2 * base) := by
          unfold subtreeRealLeaves; dsimp only; rw [hstep]; have := Nat.one_le_two_pow (n := k); split_ifs <;> omega
        simp only [hL, ↓reduceIte, compBlocks_bind, ih (2 * base) hloL hhiL, compBlocks_htSubtreeM, compBlocks_pure, hlb3]
        rw [hrl_sum, hp]
        omega
      · have hR : leaf / 2 ^ k = 2 * base + 1 := by
          have h1 : 2 * base ≤ leaf / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hp] at hlo; linarith)
          have h2 : leaf / 2 ^ k < 2 * base + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hp] at hhi; linarith)
          omega
        have hloR : (2 * base + 1) * 2 ^ k ≤ leaf := by rw [← hR]; exact Nat.div_mul_le_self _ _
        have hhiR : leaf < (2 * base + 1 + 1) * 2 ^ k := by
          have := Nat.lt_div_mul_add (a := leaf) (b := 2 ^ k) (by positivity)
          rw [hR] at this; linarith
        have hrlR_pos : 1 ≤ subtreeRealLeaves 3 k (2 * base + 1) := by
          unfold subtreeRealLeaves; dsimp only; rw [hstep]; have := Nat.one_le_two_pow (n := k); split_ifs <;> omega
        simp only [hL, ↓reduceIte, compBlocks_bind, compBlocks_htSubtreeM, ih (2 * base + 1) hloR hhiR, compBlocks_pure, hlb3]
        rw [hrl_sum, hp]
        omega
  have h0 := haux (htHeight 3) 0 (by simp) (by
    have : htN 3 ≤ 2 ^ htHeight 3 := by decide
    omega)
  rw [h0]
  have hrl0 : subtreeRealLeaves 3 (htHeight 3) 0 = 480 := by decide
  rw [hrl0]
  decide

/-- Exact fixed blocks of one HT layer `l` build during signing (`htLayerSignM`). -/
def htLayerSignBlocks : Nat → Nat
  | 0 => 573950
  | 1 => 961534
  | 2 => 664574
  | _ => 394761

theorem compBlocks_htLayerSignM (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < D_LAYERS) (hleaf : l = 3 → leaf < htN 3) (htree : l = 3 → tree = 0)
    (d : WotsDigits l) (hd : ValidWots l d) :
    compBlocks h (htLayerSignM skSeed l tree leaf d) = htLayerSignBlocks l := by
  have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hl4 with rfl | rfl | rfl | rfl
  · simp only [htLayerSignM, show 0 < 3 by decide, ↓reduceIte, compBlocks_htTreeTopM h skSeed 0 tree leaf (by decide) d]
    rw [htLeafBlocks_eval.1]; decide
  · simp only [htLayerSignM, show 1 < 3 by decide, ↓reduceIte, compBlocks_htTreeTopM h skSeed 1 tree leaf (by decide) d]
    rw [htLeafBlocks_eval.2.1]; decide
  · simp only [htLayerSignM, show 2 < 3 by decide, ↓reduceIte, compBlocks_htTreeTopM h skSeed 2 tree leaf (by decide) d]
    rw [htLeafBlocks_eval.2.2.1]; decide
  · have ht0 := htree rfl; subst ht0
    simp only [htLayerSignM, show ¬ (3 < 3) by decide, ↓reduceIte, compBlocks_bind,
      compBlocks_htTreeSkipM_L3 h skSeed leaf (hleaf rfl) d hd, compBlocks_pure]
    decide

theorem sign_fixed_blocks_sum :
    1 + FTS_SIGN_BLOCKS + htLayerSignBlocks 0 + htLayerSignBlocks 1 + htLayerSignBlocks 2 + htLayerSignBlocks 3 =
      SIGN_FIXED_BLOCKS := by decide

/-! ### 5. Top-Level Ideal Programs (`keygenIdeal`, `signIdealPlain`, `signIdeal`, `verifyIdeal`) -/

/-- Ideal `keygen`: builds `L3` (`480` normal + `32` 2-block `EXT-PAD` leaves, `511` merges) -> `pkRootOf`. -/
def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (_, rawRoot, _, _) ← htSubtreeM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (pkRootOf rawRoot))

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_BLOCKS := by
  unfold keygenIdeal
  simp only [compBlocks_bind, compBlocks_htSubtreeM, compBlocks_pure]
  have hrl : subtreeRealLeaves 3 (htHeight 3) 0 = 480 := by decide
  rw [hrl, htLeafBlocks_eval.2.2.2]
  decide

/-- Assemble a `ParsedSig` from signer pieces:
    `r97`, `ftsS1` (slot 4), `ftsCh` (`50` slots), `ftsAuth` (`3` slots),
    HT `s1s` (`4` slots), `oths` (`82` slots), `auths` (`37` slots), `ctrs` (`4` counters). -/
def mkParsedSig (r : RVal) (ftsS1 : Node) (ftsCh ftsAuth s1s oths auths : List Node)
    (ctrs : List Nat) : ParsedSig where
  r      := r
  ctrsHt := fun l => ctrs.getD l.val 0
  step1  := fun k => if k.val < D_LAYERS then s1s.getD k.val 0 else ftsS1
  chains := fun k => if k.val < 50 then ftsCh.getD k.val 0 else oths.getD (k.val - 50) 0
  merkle := fun k => if k.val < 3 then ftsAuth.getD k.val 0 else auths.getD (k.val - 3) 0

/-- Hypertree signing loop reporting the failing layer (`Sum.inl l`) or the HT pieces (`Sum.inr ...`). -/
def signHtLoopE (skSeed : BitVec 128) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Sum Nat (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (Sum.inr (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) (htMaxCtr l) 0
      match found with
      | none => pure (Sum.inl l)
      | some (ctrL, d) => do
          let (next, authL, chainsL) ← htLayerSignM skSeed l tree leaf d
          let i1 := wotsStep1Idx l d
          signHtLoopE skSeed rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ authL) (ctrL :: ctrs)

/-- Signer outcome of one accepted `R_i`. -/
abbrev SignRes := RVal × Node × List Node × List Node × (List Node × List Node × List Node × List Nat)

/-- Unmemoized, uncapped `H_msg` trial loop (`BlindSim` reference). -/
def signTryLoopPlain (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    Nat → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _ => pure none
  | fuel + 1, i => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsg ans with
      | none => signTryLoopPlain skSeed r0 msg fuel (i + 1)
      | some gd => do
          let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
          let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
          match htRes with
          | Sum.inl _ => signTryLoopPlain skSeed r0 msg fuel (i + 1)
          | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))

/-- All-layer `BAD_LIST` (`L0..L3`): stores `(l, pos / 2 ^ htBitOffset l)` for every failed layer `l`. -/
abbrev BadList := List (Nat × Nat)

def badSkip (bl : BadList) (pos : Nat) : Bool :=
  bl.any fun p => pos / 2 ^ htBitOffset p.1 == p.2

/-- Memoized & capped `H_msg` trial loop (`REJ_CAP = 11`, monotonically shared `M_FTS = 2^26`),
    matching `ref_sign` lines 664–719 query-for-query. -/
def signTryLoopMemo (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    Nat → Nat → BadList → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _, _, _ => pure none
  | fuel + 1, i, bl, rejCnt => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsg ans with
      | none => signTryLoopMemo skSeed r0 msg fuel (i + 1) bl rejCnt
      | some gd =>
          if badSkip bl gd.pos.val then
            signTryLoopMemo skSeed r0 msg fuel (i + 1) bl rejCnt
          else do
            let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
            let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
            match htRes with
            | Sum.inl fl =>
                let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                if rejCnt + 1 > REJ_CAP then pure none
                else signTryLoopMemo skSeed r0 msg fuel (i + 1) bl' (rejCnt + 1)
            | Sum.inr res => pure (some (rAt r0 i, ftsS1, ftsCh, ftsAuth, res))

/-- Encode `SignRes` into a canonical `2,851`-byte signature. -/
def packSignRes (res : SignRes) : Bytes S_BYTES :=
  let (r, ftsS1, ftsCh, ftsAuth, (s1s, oths, auths, ctrs)) := res
  encodeSig (mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs)

/-- Unmemoized uncapped ideal signer (`BlindSim` reference). -/
def signIdealPlain (inp : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := inp
  let prfAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let r0 := rOfAns prfAns
  let found ← signTryLoopPlain (skSeedOf sk) r0 msg M_FTS 0
  pure (found.map packSignRes)

/-- Memoized & capped ideal signer (exact RV64IM `sign` specification). -/
def signIdeal (inp : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := inp
  let prfAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let r0 := rOfAns prfAns
  let found ← signTryLoopMemo (skSeedOf sk) r0 msg M_FTS 0 [] 0
  pure (found.map packSignRes)

/-- Verify one HT WOTS leaf: reconstruct all `htL l` endpoints and query 6-block `wireWotsPk`. -/
def verifyWotsChainsGo (l tree leaf : Nat) (d : WotsDigits l) (s1 : Node) (oths : List Node)
    (i1 : Nat) : Nat → Nat → List Node → OracleComp HashSpec (List Node)
  | 0, _, acc => pure acc.reverse
  | rem + 1, ci, acc => do
      let b := htBase l ci
      let v := if h : ci < htL l then (d ⟨ci, h⟩).val else 0
      let nd := slotChainNode s1 oths i1 ci
      let top ← wotsChainM l tree leaf ci ((b - 1) - v) v nd
      verifyWotsChainsGo l tree leaf d s1 oths i1 rem (ci + 1) (top :: acc)

def verifyLeafM (l tree leaf : Nat) (d : WotsDigits l) (s1 : Node) (oths : List Node) :
    OracleComp HashSpec Node := do
  let i1 := wotsStep1Idx l d
  let eps ← verifyWotsChainsGo l tree leaf d s1 oths i1 (htL l) 0 []
  let ans ← hQuery (wireWotsPk l tree leaf eps)
  pure (merkleNodeOf ans)

/-- Climb HT Merkle auth path (`k = 0 .. htHeight l - 1`). On `l < 3`, stops at `k = h - 1` returning
    `Sum.inl (childL, childR)`; on `l = 3`, hashes the root returning `Sum.inr rawRootAns`. -/
def verifyAuthGo (l tree : Nat) (p : ParsedSig) :
    Nat → Nat → Nat → Node → OracleComp HashSpec (Sum (Node × Node) (BitVec 256))
  | 0, _, _, _ => pure (Sum.inr 0)
  | rem + 1, k, idx, cur => do
      let ab := htMerkleBase l
      let sib := if h : ab + k < MERKLE_SLOTS then p.merkle ⟨ab + k, h⟩ else 0
      if l < 3 ∧ rem = 0 then
        pure (Sum.inl (if idx % 2 = 0 then (cur, sib) else (sib, cur)))
      else do
        let (lt, rt) := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        let ans ← hQuery (wireHtNode l tree k (idx / 2) lt rt)
        if l = 3 ∧ rem = 0 then
          pure (Sum.inr ans)
        else
          verifyAuthGo l tree p rem (k + 1) (idx / 2) (merkleNodeOf ans)

/-- Extract layer `l`'s `htL l - 1` other chain nodes from `p.chains`. -/
def htOthersOf (p : ParsedSig) (l : Nat) : List Node :=
  let ob := htChainBase l
  (List.range (htL l - 1)).map fun i => if h : ob + i < CHAIN_SLOTS then p.chains ⟨ob + i, h⟩ else 0

/-- Verify all `4` HT layers (`l = 0, 1, 2, 3`), returning `some rawTopRootAns` on valid WOTS decodes. -/
def verifyHtLoop (p : ParsedSig) :
    Nat → Nat → Node × Node → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, _ => pure none
  | rem + 1, remPos, cur => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctr := if h : l < D_LAYERS then p.ctrsHt ⟨l, h⟩ else 0
      let hwAns ← hQuery (wireHWots l tree leaf ctr cur.1 cur.2)
      match decodeHWots l hwAns with
      | none => pure none
      | some d => do
          let s1 := if h : l < STEP1_SLOTS then p.step1 ⟨l, h⟩ else 0
          let leafNd ← verifyLeafM l tree leaf d s1 (htOthersOf p l)
          let climb ← verifyAuthGo l tree p hl 0 leaf leafNd
          match climb with
          | Sum.inl nextChild => verifyHtLoop p rem tree nextChild
          | Sum.inr rawTop => pure (some rawTop)

/-- Ideal `verify` (`ref_verify` lines 426–483): decodes canonical signature, verifies `H_msg`, FTS,
    all `4` HT layers, and checks `pkRootOf rawTop = pk`. -/
def verifyIdeal (inp : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := inp
  match decodeSig sig with
  | none => pure none
  | some p => do
      let dig ← hQuery (wireHMsg p.r msg)
      match decodeHMsg dig with
      | none => pure none
      | some gd => do
          let child ← ftsVerifyM gd p
          let topOpt ← verifyHtLoop p D_LAYERS gd.pos.val child
          match topOpt with
          | none => pure none
          | some rawTop => if pkRootOf rawTop = pk then pure (some ()) else pure none

/-- Ideal `Programs cubicSizes` record for `Lib.FiniteTable.security_of_ideal`. -/
def idealProgram : Programs cubicSizes
  | .keygen, sk => keygenIdeal sk
  | .sign, inp => signIdeal inp
  | .verify, inp => verifyIdeal inp

/-! ### 6. Ideal Verify Compression Upper Bound (`≤ 2,332` blocks!) -/

theorem compBlocks_verifyLeafM (h : Hash) (l tree leaf : Nat) (d : WotsDigits l)
    (hd : ValidWots l d) (s1 : Node) (oths : List Node) :
    compBlocks h (verifyLeafM l tree leaf d s1 oths) = htV l + 6 := by
  have hcongr : ∀ a b, a = b →
      (if h : a < htL l then (d ⟨a, h⟩).val else 0) = (if h : b < htL l then (d ⟨b, h⟩).val else 0) := by
    rintro a _ rfl; rfl
  have hgo : ∀ rem ci acc, ci + rem = htL l →
      compBlocks h (verifyWotsChainsGo l tree leaf d s1 oths (wotsStep1Idx l d) rem ci acc) =
        ∑ j ∈ Finset.range rem, (if h : ci + j < htL l then (d ⟨ci + j, h⟩).val else 0) := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [verifyWotsChainsGo]
    | succ rem ih =>
      intro ci acc hsum
      have hci : ci < htL l := by omega
      unfold verifyWotsChainsGo
      simp only [compBlocks_bind, compBlocks_wotsChainM, ih (ci + 1) _ (by omega)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, hci, ↓reduceDIte]
      rw [Nat.add_comm ((d ⟨ci, hci⟩).val)]
      apply congrArg (· + (d ⟨ci, hci⟩).val)
      apply Finset.sum_congr rfl; intro j _
      exact (hcongr (ci + (j + 1)) (ci + 1 + j) (by omega)).symm
  unfold verifyLeafM
  simp only [compBlocks_bind, hgo (htL l) 0 [] (Nat.zero_add _),
    compBlocks_hQuery, wireWotsPk_blocks, compBlocks_pure]
  have h0 : (∑ j ∈ Finset.range (htL l), if h : 0 + j < htL l then (d ⟨0 + j, h⟩).val else 0) =
      ∑ j ∈ Finset.range (htL l), if h : j < htL l then (d ⟨j, h⟩).val else 0 :=
    Finset.sum_congr rfl fun j _ => hcongr (0 + j) j (Nat.zero_add j)
  have hv : (∑ j ∈ Finset.range (htL l), if h : j < htL l then (d ⟨j, h⟩).val else 0) = htV l := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0)]
    simpa [Fin.eta, wotsSum] using hd.1
  rw [h0, hv]

theorem compBlocks_verifyAuthGo_le (h : Hash) (l tree : Nat) (p : ParsedSig) :
    ∀ rem k idx cur, compBlocks h (verifyAuthGo l tree p rem k idx cur) ≤ if l < 3 then rem - 1 else rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyAuthGo]
  | succ rem ih =>
    intro k idx cur
    unfold verifyAuthGo
    by_cases h1 : l < 3 ∧ rem = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte, compBlocks_bind, compBlocks_hQuery, wireHtNode_blocks]
      by_cases h2 : l = 3 ∧ rem = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        calc
          1 + compBlocks h (verifyAuthGo l tree p rem (k + 1) (idx / 2) _)
              ≤ 1 + (if l < 3 then rem - 1 else rem) := Nat.add_le_add_left (ih _ _ _) 1
          _ ≤ if l < 3 then rem + 1 - 1 else rem + 1 := by
              by_cases hl3 : l < 3 <;> simp only [hl3, ↓reduceIte] <;> omega

theorem compBlocks_verifyIdeal_le (h : Hash) (inp : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal inp) ≤ VERIFY_MAX_BLOCKS := by
  rcases inp with ⟨msg, pk, sig⟩
  unfold verifyIdeal; dsimp only
  cases hdec : decodeSig sig with
  | none => simp only [compBlocks_pure]; exact Nat.zero_le _
  | some p =>
    dsimp only; simp only [compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery, wireHMsg_blocks]
    cases hhm : decodeHMsg (h (wireHMsg p.r msg)) with
    | none => simp only [compBlocks_pure]; unfold VERIFY_MAX_BLOCKS; omega
    | some gd =>
      dsimp only; simp only [compBlocks_bind, compBlocks_ftsVerifyM]
      have hht : ∀ rem remPos cur, rem ≤ D_LAYERS →
          compBlocks h (verifyHtLoop p rem remPos cur) ≤
            ∑ j ∈ Finset.range rem,
              let l := D_LAYERS - rem + j
              1 + htV l + 6 + (if l < 3 then htHeight l - 1 else htHeight l) := by
        intro rem
        induction rem with
        | zero => intro _ _ _; simp [verifyHtLoop]
        | succ rem ih =>
          intro remPos cur hrem
          unfold verifyHtLoop
          have hl_lt : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
          simp only [hl_lt, ↓reduceDIte, compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery, wireHWots_blocks]
          have hsum_split :
              (∑ j ∈ Finset.range (rem + 1),
                let l := D_LAYERS - (rem + 1) + j
                1 + htV l + 6 + (if l < 3 then htHeight l - 1 else htHeight l)) =
              (1 + htV (D_LAYERS - (rem + 1)) + 6 +
                (if D_LAYERS - (rem + 1) < 3 then htHeight (D_LAYERS - (rem + 1)) - 1 else htHeight (D_LAYERS - (rem + 1)))) +
              (∑ j ∈ Finset.range rem,
                let l := D_LAYERS - rem + j
                1 + htV l + 6 + (if l < 3 then htHeight l - 1 else htHeight l)) := by
            rw [Finset.sum_range_succ', Nat.add_comm]
            simp only [Nat.add_zero]
            congr 1; apply Finset.sum_congr rfl; intro j _
            have hl_eq : D_LAYERS - (rem + 1) + (j + 1) = D_LAYERS - rem + j := by omega
            simp only [hl_eq]
          rw [hsum_split]
          cases hdw : decodeHWots (D_LAYERS - (rem + 1)) _ with
          | none => simp; omega
          | some d =>
            have hd : ValidWots (D_LAYERS - (rem + 1)) d := by
              unfold decodeHWots at hdw; dsimp only at hdw
              split_ifs at hdw with _ h2 <;> cases hdw
              exact h2
            simp only [compBlocks_bind, compBlocks_verifyLeafM h _ _ _ d hd]
            set tr' := remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))
            set lf' := remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))
            set cur' := evalWithAnswerFn h (verifyLeafM (D_LAYERS - (rem + 1)) tr' lf' d
              (if h : D_LAYERS - (rem + 1) < STEP1_SLOTS then p.step1 ⟨D_LAYERS - (rem + 1), h⟩ else 0)
              (htOthersOf p (D_LAYERS - (rem + 1))))
            have hcl := compBlocks_verifyAuthGo_le h (D_LAYERS - (rem + 1)) tr' p (htHeight (D_LAYERS - (rem + 1))) 0 lf' cur'
            cases hv : evalWithAnswerFn h (verifyAuthGo (D_LAYERS - (rem + 1)) tr' p (htHeight (D_LAYERS - (rem + 1))) 0 lf' cur') with
            | inl nxt =>
              dsimp only
              have hnext := ih tr' nxt (by omega)
              dsimp only at hnext
              omega
            | inr raw =>
              dsimp only; simp only [compBlocks_pure]; omega
      have htot := hht D_LAYERS gd.pos.val (evalWithAnswerFn h (ftsVerifyM gd p)) le_rfl
      have hfin : ∀ topOpt : Option (BitVec 256),
          compBlocks h (match topOpt with
            | none => pure none
            | some rawTop => if pkRootOf rawTop = pk then pure (some ()) else pure none) = 0 := by
        intro o; cases o with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
      rw [hfin]
      have hval : 1 + FTS_VERIFY_BLOCKS +
          (∑ j ∈ Finset.range D_LAYERS,
            let l := D_LAYERS - D_LAYERS + j
            1 + htV l + 6 + (if l < 3 then htHeight l - 1 else htHeight l)) = VERIFY_MAX_BLOCKS := by
        decide
      omega

/-! ### 7. Canonical Subtree / Forest Independence (`layerFails_congr` & Memo Soundness) -/

/-- Canonical FTS merged root children for `(h, skSeed, pos)`: depends ONLY on `(h, skSeed, pos)`,
    NOT on `path53`, `midRanks`, or `termRank`! -/
def canonFtsChildren (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node × Node :=
  let cw0 : Cw3 := decodeMidCw ⟨0, by decide⟩
  let cwT : Cw3 := decodeTermCw ⟨0, by decide⟩
  let rTerm := (evalWithAnswerFn h (ftsTermRowM skSeed pos W_FULL 0 cwT)).1
  let rec goMid : Nat → List Node → List Node
    | 0, src => src
    | rem + 1, src =>
        let dst := (evalWithAnswerFn h (ftsMidRowM pos rem W_FULL 0 src cw0)).1
        goMid rem dst
  let top8 := goMid R_MID rTerm
  (evalWithAnswerFn h (ftsUpperSignM pos 0 top8)).1

/-- Canonical HT merged children at layer `l ∈ {0, 1, 2}` for `(h, skSeed, l, tree)`. -/
def canonHtChildren (h : Hash) (skSeed : BitVec 128) (l tree : Nat) : Node × Node :=
  let h1 := htHeight l - 1
  let lt := (evalWithAnswerFn h (htSubtreeM skSeed l tree none none h1 0)).1
  let rt := (evalWithAnswerFn h (htSubtreeM skSeed l tree none none h1 1)).1
  (lt, rt)

/-- Canonical child pair entering layer `l` at position `pos`:
    - `l = 0`: `canonFtsChildren h skSeed pos` (depends only on `pos = pos / 2 ^ 0`)
    - `l = 1..3`: `canonHtChildren h skSeed (l - 1) (pos / 2 ^ htBitOffset l)`! -/
def canonLayerInput (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Node × Node :=
  if l = 0 then canonFtsChildren h skSeed pos
  else canonHtChildren h skSeed (l - 1) (pos / 2 ^ htBitOffset l)

/-- Layer `l` fails counter search at `(h, skSeed, pos)` iff `searchLoop` returns `none` on its canonical input. -/
def layerFails (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Prop :=
  let idx := pos / 2 ^ htBitOffset l
  let leaf := idx % 2 ^ htHeight l
  let tree := idx / 2 ^ htHeight l
  let cur := canonLayerInput h skSeed l pos
  evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) (htMaxCtr l) 0) = none

theorem layerFails_congr (h : Hash) (skSeed : BitVec 128) (l p1 p2 : Nat)
    (heq : p1 / 2 ^ htBitOffset l = p2 / 2 ^ htBitOffset l) :
    layerFails h skSeed l p1 ↔ layerFails h skSeed l p2 := by
  unfold layerFails canonLayerInput
  by_cases hl : l = 0
  · subst hl
    simp only [htBitOffset, pow_zero, Nat.div_one] at heq
    subst heq; rfl
  · simp only [hl, ↓reduceIte, heq]

/-- `ftsTermOwnerM` root is independent of `(targetLeaf, cw)`. -/
theorem evalWithAnswerFn_ftsTermOwnerM_fst (h : Hash) (skSeed : BitVec 128) (pos who : Nat)
    (tl1 tl2 : Option Nat) (cw1 cw2 : Cw3) (h1 : termCwValid cw1) (h2 : termCwValid cw2) :
    (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who tl1 cw1)).1 =
      (evalWithAnswerFn h (ftsTermOwnerM skSeed pos who tl2 cw2)).1 := by
  unfold ftsTermOwnerM
  have hl1 : ∀ k d, (if tl1 = some k then some (cw1 2) else none) = some d → d ≤ CAPS_TERM_2 := by
    intro k d hd; by_cases hk : tl1 = some k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hd; rw [← hd]; exact h1.2.2.1
    · simp [hk] at hd
  have hl2 : ∀ k d, (if tl2 = some k then some (cw2 2) else none) = some d → d ≤ CAPS_TERM_2 := by
    intro k d hd; by_cases hk : tl2 = some k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hd; rw [← hd]; exact h2.2.2.1
    · simp [hk] at hd
  have hm11 : ∀ sib d, (tl1.map fun tl => (tl ^^^ 1, cw1 1)) = some (sib, d) → d ≤ CAPS_TERM_1 := by
    intro sib d hd; cases tl1 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h1.2.1
  have hm12 : ∀ sib d, (tl2.map fun tl => (tl ^^^ 1, cw2 1)) = some (sib, d) → d ≤ CAPS_TERM_1 := by
    intro sib d hd; cases tl2 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h2.2.1
  have hm01 : ∀ sib d, (tl1.map fun tl => ((tl / 2) ^^^ 1, cw1 0)) = some (sib, d) → d ≤ CAPS_TERM_0 := by
    intro sib d hd; cases tl1 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h1.1
  have hm02 : ∀ sib d, (tl2.map fun tl => ((tl / 2) ^^^ 1, cw2 0)) = some (sib, d) → d ≤ CAPS_TERM_0 := by
    intro sib d hd; cases tl2 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h2.1
  have hfst : ∀ (a b c : Option Node) (r : Node),
      (evalWithAnswerFn h (match a, b, c with
        | some x, some y, some z => pure (r, some (x, y, z))
        | _, _, _ => pure (r, none))).1 = r := by
    intro a b c r; cases a <;> cases b <;> cases c <;> rfl
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hfst]
  rw [evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl1 0),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl1 1),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl1 2),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl1 3),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl2 0),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl2 1),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl2 2),
      evalWithAnswerFn_ftsGuardWithSave_fst h _ _ _ _ _ _ _ _ _ (hl2 3)]
  rw [evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm11,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm11,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm12,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm12,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm01,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm02]

/-- `ftsMidOwnerM` root is independent of `(targetLeaf, cw)`. -/
theorem evalWithAnswerFn_ftsMidOwnerM_fst (h : Hash) (pos s who : Nat) (src : List Node)
    (tl1 tl2 : Option Nat) (cw1 cw2 : Cw3) (h1 : midCwValid cw1) (h2 : midCwValid cw2) :
    (evalWithAnswerFn h (ftsMidOwnerM pos s who src tl1 cw1)).1 =
      (evalWithAnswerFn h (ftsMidOwnerM pos s who src tl2 cw2)).1 := by
  unfold ftsMidOwnerM
  have hc21 : cw1 2 ≤ PHYS_MID_2 := by have := h1.2.2.1; unfold CAPS_MID_2 at this; unfold PHYS_MID_2; omega
  have hc22 : cw2 2 ≤ PHYS_MID_2 := by have := h2.2.2.1; unfold CAPS_MID_2 at this; unfold PHYS_MID_2; omega
  have hm21 : ∀ sib d, (tl1.map fun tl => (tl ^^^ 1, cw1 2)) = some (sib, d) → d ≤ PHYS_MID_2 := by
    intro sib d hd; cases tl1 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact hc21
  have hm22 : ∀ sib d, (tl2.map fun tl => (tl ^^^ 1, cw2 2)) = some (sib, d) → d ≤ PHYS_MID_2 := by
    intro sib d hd; cases tl2 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact hc22
  have hm11 : ∀ sib d, (tl1.map fun tl => ((tl / 2) ^^^ 1, cw1 1)) = some (sib, d) → d ≤ PHYS_MID_1 := by
    intro sib d hd; cases tl1 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h1.2.1
  have hm12 : ∀ sib d, (tl2.map fun tl => ((tl / 2) ^^^ 1, cw2 1)) = some (sib, d) → d ≤ PHYS_MID_1 := by
    intro sib d hd; cases tl2 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h2.2.1
  have hm01 : ∀ sib d, (tl1.map fun tl => ((tl / 4) ^^^ 1, cw1 0)) = some (sib, d) → d ≤ PHYS_MID_0 := by
    intro sib d hd; cases tl1 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h1.1
  have hm02 : ∀ sib d, (tl2.map fun tl => ((tl / 4) ^^^ 1, cw2 0)) = some (sib, d) → d ≤ PHYS_MID_0 := by
    intro sib d hd; cases tl2 with | none => cases hd | some _ => simp at hd; rw [← hd.2]; exact h2.1
  have hfst : ∀ (a b c : Option Node) (r : Node),
      (evalWithAnswerFn h (match a, b, c with
        | some x, some y, some z => pure (r, some (x, y, z))
        | _, _, _ => pure (r, none))).1 = r := by
    intro a b c r; cases a <;> cases b <;> cases c <;> rfl
  simp only [evalWithAnswerFn_bind, hfst]
  rw [evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm21,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm21,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm21,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm21,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm22,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm22,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm22,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm22,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm11,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm11,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm12,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm12,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm01,
      evalWithAnswerFn_ftsMergePairM_fst h _ _ _ _ _ _ _ _ _ _ hm02]

theorem evalWithAnswerFn_ftsSignM_canon (h : Hash) (skSeed : BitVec 128) (gd : HMsgOut) :
    (evalWithAnswerFn h (ftsSignM skSeed gd)).1 = canonFtsChildren h skSeed gd.pos.val := by
  have hterm : ∀ rem acc sv1 sv2 who1 x1 cw1 who2 x2 cw2,
      termCwValid cw1 → termCwValid cw2 →
      (evalWithAnswerFn h (ftsTermRowGo skSeed gd.pos.val who1 x1 cw1 rem acc sv1)).1 =
        (evalWithAnswerFn h (ftsTermRowGo skSeed gd.pos.val who2 x2 cw2 rem acc sv2)).1 := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _; simp [ftsTermRowGo]
    | succ rem ih =>
      intro acc sv1 sv2 who1 x1 cw1 who2 x2 cw2 h1 h2
      simp only [ftsTermRowGo, evalWithAnswerFn_bind]
      rw [evalWithAnswerFn_ftsTermOwnerM_fst h skSeed gd.pos.val _ _ _ cw1 cw2 h1 h2]
      exact ih _ _ _ who1 x1 cw1 who2 x2 cw2 h1 h2
  have hmidRow : ∀ s src rem acc sv1 sv2 who1 l1 cw1 who2 l2 cw2,
      midCwValid cw1 → midCwValid cw2 →
      (evalWithAnswerFn h (ftsMidRowGo gd.pos.val s (ftsRowWidth s) who1 l1 src cw1 rem acc sv1)).1 =
        (evalWithAnswerFn h (ftsMidRowGo gd.pos.val s (ftsRowWidth s) who2 l2 src cw2 rem acc sv2)).1 := by
    intro s src rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _; simp [ftsMidRowGo]
    | succ rem ih =>
      intro acc sv1 sv2 who1 l1 cw1 who2 l2 cw2 h1 h2
      simp only [ftsMidRowGo, evalWithAnswerFn_bind]
      rw [evalWithAnswerFn_ftsMidOwnerM_fst h gd.pos.val s _ src _ _ cw1 cw2 h1 h2]
      exact ih _ _ _ who1 l1 cw1 who2 l2 cw2 h1 h2
  have hmid : ∀ rem src saved,
      (evalWithAnswerFn h (ftsMidRowsGo gd rem src saved)).1 =
        canonFtsChildren.goMid h gd.pos.val (decodeMidCw ⟨0, by decide⟩) rem src := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro src saved
      simp only [ftsMidRowsGo, canonFtsChildren.goMid, evalWithAnswerFn_bind]
      have hcw1 : midCwValid (if hs : rem < R_MID then decodeMidCw (gd.midRanks ⟨rem, hs⟩) else decodeMidCw ⟨0, by decide⟩) := by
        split_ifs <;> exact decodeMidCw_valid _
      unfold ftsMidRowM
      rw [hmidRow rem src (ftsRowWidth rem) [] (0, 0, 0) (0, 0, 0) _ _ _ W_FULL 0 _ hcw1 (decodeMidCw_valid _)]
      exact ih _ _
  have hup : ∀ u1 u2 lvl,
      (evalWithAnswerFn h (ftsUpperSignM gd.pos.val u1 lvl)).1 =
        (evalWithAnswerFn h (ftsUpperSignM gd.pos.val u2 lvl)).1 := by
    intro u1 u2 lvl; simp [ftsUpperSignM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  unfold ftsSignM canonFtsChildren
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  unfold ftsTermRowM
  rw [hterm W_FULL [] (0, 0, 0) (0, 0, 0) _ _ _ W_FULL 0 _ (decodeTermCw_valid _) (decodeTermCw_valid _)]
  rw [hmid R_MID _ []]
  exact hup _ 0 _

/-- `htBuildLeafM ... false` node output is independent of `targetD` (since `pre + v = b - 1`). -/
theorem evalWithAnswerFn_htBuildLeafM_fst (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (targetD : Option (WotsDigits l)) :
    (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf targetD false)).1 =
      (evalWithAnswerFn h (htBuildLeafM skSeed l tree leaf none false)).1 := by
  have hgo : ∀ rem ci cached eps sv1 sv2, ci + rem = htL l →
      (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf targetD false rem ci cached eps sv1)).1 =
        (evalWithAnswerFn h (wotsLeafChainsGo skSeed l tree leaf none false rem ci cached eps sv2)).1 := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _; simp [wotsLeafChainsGo]
    | succ rem ih =>
      intro ci cached eps sv1 sv2 hsum
      have hci : ci < htL l := by omega
      cases targetD with
      | none =>
        unfold wotsLeafChainsGo
        by_cases hev : ci % 2 = 0 <;> simp only [hev, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] <;>
          exact ih (ci + 1) _ _ _ _ (by omega)
      | some d =>
        have hv : (d ⟨ci, hci⟩).val ≤ htBase l ci - 1 := Nat.le_pred_of_lt (d ⟨ci, hci⟩).isLt
        have hch : ∀ sd,
            evalWithAnswerFn h (wotsChainM l tree leaf ci ((htBase l ci - 1) - (d ⟨ci, hci⟩).val) (d ⟨ci, hci⟩).val
              (evalWithAnswerFn h (wotsChainM l tree leaf ci 0 ((htBase l ci - 1) - (d ⟨ci, hci⟩).val) sd))) =
            evalWithAnswerFn h (wotsChainM l tree leaf ci 0 (htBase l ci - 1) sd) := fun sd => by
          have hadd := congrArg (evalWithAnswerFn h)
            (wotsChainM_add l tree leaf ci ((htBase l ci - 1) - (d ⟨ci, hci⟩).val) (d ⟨ci, hci⟩).val 0 sd)
          simp only [Nat.zero_add, Nat.sub_add_cancel hv, evalWithAnswerFn_bind] at hadd
          exact hadd
        unfold wotsLeafChainsGo
        by_cases hev : ci % 2 = 0
        · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, Bool.false_eq_true, evalWithAnswerFn_bind,
            evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hch]
          exact ih (ci + 1) _ _ _ _ (by omega)
        · simp only [hev, ↓reduceIte, hci, ↓reduceDIte, Bool.false_eq_true, evalWithAnswerFn_bind,
            evalWithAnswerFn_pure, hch]
          exact ih (ci + 1) _ _ _ _ (by omega)
  unfold htBuildLeafM
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rw [hgo (htL l) 0 0 [] [] [] (Nat.zero_add _)]

theorem evalWithAnswerFn_htSubtreeM_fst (h : Hash) (skSeed : BitVec 128) (l tree : Nat)
    (targetLeaf : Option Nat) (targetD : Option (WotsDigits l)) :
    ∀ k base,
      (evalWithAnswerFn h (htSubtreeM skSeed l tree targetLeaf targetD k base)).1 =
        (evalWithAnswerFn h (htSubtreeM skSeed l tree none none k base)).1 := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold htSubtreeM
    by_cases hpad : l = 3 ∧ base ≥ htN 3
    · simp [hpad]
    · simp only [hpad, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact evalWithAnswerFn_htBuildLeafM_fst h skSeed l tree base _
  | succ k ih =>
    intro base
    unfold htSubtreeM
    have hret : ∀ (r : Node) (ans : BitVec 256) (lt rt : Node) (aL aR sL sR : List Node),
        (evalWithAnswerFn h (match targetLeaf with
          | none => pure (r, ans, [], [])
          | some tl =>
              if tl / 2 ^ k = 2 * base then pure (r, ans, aL ++ [rt], sL)
              else if tl / 2 ^ k = 2 * base + 1 then pure (r, ans, aR ++ [lt], sR)
              else pure (r, ans, [], []))).1 = r := by
      intro r ans lt rt aL aR sL sR
      cases targetLeaf with
      | none => rfl
      | some _ => dsimp only; split_ifs <;> rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hret, evalWithAnswerFn_pure]
    rw [ih (2 * base), ih (2 * base + 1)]

theorem evalWithAnswerFn_htTreeTopM_fst (h : Hash) (skSeed : BitVec 128) (l tree leaf : Nat)
    (d : WotsDigits l) :
    (evalWithAnswerFn h (htTreeTopM skSeed l tree leaf d)).1 = canonHtChildren h skSeed l tree := by
  unfold htTreeTopM canonHtChildren
  simp only [evalWithAnswerFn_bind]
  have hret : ∀ (lt rt : Node) (aL aR sL sR : List Node),
      (evalWithAnswerFn h (if leaf / 2 ^ (htHeight l - 1) = 0 then pure ((lt, rt), aL ++ [rt], sL)
        else pure ((lt, rt), aR ++ [lt], sR))).1 = (lt, rt) := by
    intro lt rt aL aR sL sR; split_ifs <;> rfl
  rw [hret, evalWithAnswerFn_htSubtreeM_fst h skSeed l tree (some leaf) (some d) (htHeight l - 1) 0,
      evalWithAnswerFn_htSubtreeM_fst h skSeed l tree (some leaf) (some d) (htHeight l - 1) 1]

/-- Key canonicality invariant of `signHtLoopE`:
    - If `signHtLoopE` returns `Sum.inl fl`, then `fl < D_LAYERS` and `layerFails h skSeed fl pos`.
    - If `signHtLoopE` returns `Sum.inr _`, then `∀ l < D_LAYERS, ¬ layerFails h skSeed l pos`. -/
theorem signHtLoopE_canon (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    ∀ rem s1s oths auths ctrs, rem ≤ D_LAYERS →
      let cur := canonLayerInput h skSeed (D_LAYERS - rem) pos
      match evalWithAnswerFn h (signHtLoopE skSeed rem (pos / 2 ^ htBitOffset (D_LAYERS - rem)) cur s1s oths auths ctrs) with
      | Sum.inl fl => D_LAYERS - rem ≤ fl ∧ fl < D_LAYERS ∧ layerFails h skSeed fl pos
      | Sum.inr _  => ∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → ¬ layerFails h skSeed l pos := by
  intro rem
  induction rem with
  | zero =>
    intro s1s oths auths ctrs _
    dsimp only [signHtLoopE, evalWithAnswerFn_pure]
    intro l h1 h2; omega
  | succ rem ih =>
    intro s1s oths auths ctrs hrem
    set l0 := D_LAYERS - (rem + 1)
    have hl0 : l0 < D_LAYERS := by omega
    have hl_succ : D_LAYERS - rem = l0 + 1 := by omega
    unfold signHtLoopE
    simp only [evalWithAnswerFn_bind]
    cases hs : evalWithAnswerFn h (searchLoop
        (fun c => wireHWots l0 (pos / 2 ^ htBitOffset l0 / 2 ^ htHeight l0)
          (pos / 2 ^ htBitOffset l0 % 2 ^ htHeight l0) c
          (canonLayerInput h skSeed l0 pos).1 (canonLayerInput h skSeed l0 pos).2)
        (decodeHWots l0) (htMaxCtr l0) 0) with
    | none =>
      simp only [evalWithAnswerFn_pure]
      exact ⟨le_rfl, hl0, hs⟩
    | some p =>
      rcases p with ⟨ctrL, d⟩
      dsimp only
      rw [evalWithAnswerFn_bind]
      have hdiv : pos / 2 ^ htBitOffset l0 / 2 ^ htHeight l0 = pos / 2 ^ htBitOffset (l0 + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        have heq : htBitOffset l0 + htHeight l0 = htBitOffset (l0 + 1) := by
          have : l0 = 0 ∨ l0 = 1 ∨ l0 = 2 ∨ l0 = 3 := by unfold D_LAYERS at hl0; omega
          rcases this with h' | h' | h' | h' <;> simp [h', htBitOffset, htHeight]
        rw [heq]
      by_cases hrem0 : rem = 0
      · subst hrem0
        simp only [signHtLoopE, evalWithAnswerFn_pure]
        intro l h1 h2
        have hle : l = l0 := by omega
        subst hle
        rw [layerFails, hs]; simp
      · have hl03 : l0 < 3 := by dsimp only [l0]; unfold D_LAYERS at hrem ⊢; omega
        set tr0 := pos / 2 ^ htBitOffset l0 / 2 ^ htHeight l0
        set lf0 := pos / 2 ^ htBitOffset l0 % 2 ^ htHeight l0
        set hres_val := evalWithAnswerFn h (htLayerSignM skSeed l0 tr0 lf0 d)
        have hnext : hres_val.1 = canonLayerInput h skSeed (l0 + 1) pos := by
          dsimp only [hres_val]
          simp only [htLayerSignM, hl03, ↓reduceIte, evalWithAnswerFn_htTreeTopM_fst, tr0, hdiv]
          unfold canonLayerInput
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change match evalWithAnswerFn h (signHtLoopE skSeed rem tr0 hres_val.1
            (s1s ++ [hres_val.2.2.getD (wotsStep1Idx l0 d) 0])
            (oths ++ removeAt (wotsStep1Idx l0 d) hres_val.2.2)
            (auths ++ hres_val.2.1) (ctrL :: ctrs)) with
          | Sum.inl fl => l0 ≤ fl ∧ fl < D_LAYERS ∧ layerFails h skSeed fl pos
          | Sum.inr _ => ∀ l, l0 ≤ l → l < D_LAYERS → ¬ layerFails h skSeed l pos
        rw [hnext, show tr0 = pos / 2 ^ htBitOffset (l0 + 1) from hdiv, ← hl_succ]
        have hih := ih (s1s ++ [hres_val.2.2.getD (wotsStep1Idx l0 d) 0])
          (oths ++ removeAt (wotsStep1Idx l0 d) hres_val.2.2)
          (auths ++ hres_val.2.1) (ctrL :: ctrs) (by omega)
        dsimp only at hih
        cases hres : evalWithAnswerFn h (signHtLoopE skSeed rem (pos / 2 ^ htBitOffset (D_LAYERS - rem))
            (canonLayerInput h skSeed (D_LAYERS - rem) pos) _ _ _ _) with
        | inl fl =>
          rw [hres] at hih
          exact ⟨by omega, hih.2.1, hih.2.2⟩
        | inr r =>
          rw [hres] at hih
          intro l h1 h2
          by_cases heq : l = l0
          · subst heq; rw [layerFails, hs]; simp
          · exact hih l (by omega) h2

/-- Soundness of a `BadList`: every recorded `(l, idx)` genuinely fails layer `l`. -/
def BadSound (h : Hash) (skSeed : BitVec 128) (bl : BadList) : Prop :=
  ∀ p ∈ bl, p.1 < D_LAYERS ∧ ∀ pos, pos / 2 ^ htBitOffset p.1 = p.2 → layerFails h skSeed p.1 pos

theorem badSound_nil (h : Hash) (skSeed : BitVec 128) : BadSound h skSeed [] := by
  intro _ hp; cases hp

theorem badSound_append {h : Hash} {skSeed : BitVec 128} {bl : BadList}
    (hb : BadSound h skSeed bl) {fl pos : Nat} (hfl : fl < D_LAYERS) (hf : layerFails h skSeed fl pos) :
    BadSound h skSeed (bl ++ [(fl, pos / 2 ^ htBitOffset fl)]) := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hb p hp
  · exact ⟨hfl, fun pos' heq => (layerFails_congr h skSeed fl pos' pos heq).mpr hf⟩

/-- **Memo Equivalence Theorem (`evalWithAnswerFn_signTryLoopMemo_eq`)**:
    Under any sound `BadList`, `signTryLoopMemo` returns either `none` (hit `REJ_CAP`) or the
    EXACT same `Option SignRes` as `signTryLoopPlain`! -/
theorem evalWithAnswerFn_signTryLoopMemo_eq (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i bl rejCnt, BadSound h skSeed bl →
      evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt) =
        evalWithAnswerFn h (signTryLoopPlain skSeed r0 msg fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; right; rfl
  | succ fuel ih =>
    intro i bl rejCnt hb
    unfold signTryLoopMemo signTryLoopPlain
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) bl rejCnt hb
    | some gd =>
      dsimp only
      have hfts := evalWithAnswerFn_ftsSignM_canon h skSeed gd
      have hcan := signHtLoopE_canon h skSeed gd.pos.val D_LAYERS [] [] [] [] le_rfl
      simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, canonLayerInput, ↓reduceIte] at hcan
      rw [← hfts] at hcan
      by_cases hskip : badSkip bl gd.pos.val = true
      · rw [if_pos hskip]
        simp only [badSkip, List.any_eq_true, beq_iff_eq] at hskip
        rcases hskip with ⟨p, hp, hpeq⟩
        obtain ⟨hpl, hpf⟩ := hb p hp
        have hfail := hpf gd.pos.val hpeq
        simp only [evalWithAnswerFn_bind]
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
            (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
        | inl _ => exact ih (i + 1) bl rejCnt hb
        | inr r =>
          rw [hht] at hcan
          exact absurd hfail (hcan p.1 (Nat.zero_le _) hpl)
      · rw [if_neg hskip]
        simp only [evalWithAnswerFn_bind]
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
            (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
        | inl fl =>
          rw [hht] at hcan; dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · left; simp [hcap]
          · rw [if_neg hcap]
            exact ih (i + 1) _ (rejCnt + 1) (badSound_append hb hcan.2.1 hcan.2.2)
        | inr r => right; rfl

theorem evalWithAnswerFn_signIdeal_eq_plain (h : Hash) (inp : SecretKey × Message) :
    evalWithAnswerFn h (signIdeal inp) = none ∨
      evalWithAnswerFn h (signIdeal inp) = evalWithAnswerFn h (signIdealPlain inp) := by
  rcases inp with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rcases evalWithAnswerFn_signTryLoopMemo_eq h (skSeedOf sk)
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 [] 0 (badSound_nil h _) with h0 | he
  · left; rw [h0]; rfl
  · right; rw [he]

theorem evalWithAnswerFn_signIdeal_some (h : Hash) (inp : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal inp) = some sig) :
    evalWithAnswerFn h (signIdealPlain inp) = some sig := by
  rcases evalWithAnswerFn_signIdeal_eq_plain h inp with h0 | he
  · rw [h0] at hs; cases hs
  · rw [← he]; exact hs

private theorem queryTrace_bind2_sublist {α β γ : Type} (h : Hash)
    (m1 : OracleComp HashSpec α) (m2 : α → OracleComp HashSpec β)
    (k1 k2 : α → β → OracleComp HashSpec γ)
    (hk : (queryTrace h (k1 (evalWithAnswerFn h m1) (evalWithAnswerFn h (m2 (evalWithAnswerFn h m1))))).Sublist
          (queryTrace h (k2 (evalWithAnswerFn h m1) (evalWithAnswerFn h (m2 (evalWithAnswerFn h m1)))))) :
    (queryTrace h (do let a ← m1; let b ← m2 a; k1 a b)).Sublist
    (queryTrace h (do let a ← m1; let b ← m2 a; k2 a b)) := by
  simp only [queryTrace_bind]
  exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.append (List.Sublist.refl _) hk)

private theorem queryTrace_sublist_bind2_right {α β γ : Type} (h : Hash)
    (m1 : OracleComp HashSpec α) (m2 : α → OracleComp HashSpec β)
    (k2 : α → β → OracleComp HashSpec γ) (lhs : List Query)
    (hk : lhs.Sublist (queryTrace h (k2 (evalWithAnswerFn h m1) (evalWithAnswerFn h (m2 (evalWithAnswerFn h m1)))))) :
    lhs.Sublist (queryTrace h (do let a ← m1; let b ← m2 a; k2 a b)) := by
  simp only [queryTrace_bind]
  exact List.Sublist.trans hk (List.Sublist.trans (List.sublist_append_right _ _) (List.sublist_append_right _ _))

/-- **Query-Trace Sublist**: every query of `signTryLoopMemo` is a sublist of `signTryLoopPlain`'s trace. -/
theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i bl rejCnt, BadSound h skSeed bl →
      (queryTrace h (signTryLoopMemo skSeed r0 msg fuel i bl rejCnt)).Sublist
        (queryTrace h (signTryLoopPlain skSeed r0 msg fuel i)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact List.Sublist.slnil
  | succ fuel ih =>
    intro i bl rejCnt hb
    unfold signTryLoopMemo signTryLoopPlain
    rw [queryTrace_bind, queryTrace_bind, queryTrace_hQuery, evalWithAnswerFn_hQuery]
    refine List.Sublist.cons_cons _ ?_
    cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) bl rejCnt hb
    | some gd =>
      dsimp only
      have hfts := evalWithAnswerFn_ftsSignM_canon h skSeed gd
      have hcan := signHtLoopE_canon h skSeed gd.pos.val D_LAYERS [] [] [] [] le_rfl
      simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, canonLayerInput, ↓reduceIte] at hcan
      rw [← hfts] at hcan
      by_cases hskip : badSkip bl gd.pos.val = true
      · rw [if_pos hskip]
        simp only [badSkip, List.any_eq_true, beq_iff_eq] at hskip
        rcases hskip with ⟨p, hp, hpeq⟩
        obtain ⟨hpl, hpf⟩ := hb p hp
        have hfail := hpf gd.pos.val hpeq
        apply queryTrace_sublist_bind2_right h (ftsSignM skSeed gd)
          (fun x => signHtLoopE skSeed D_LAYERS gd.pos.val x.1 [] [] [] [])
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
            (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
        | inl _ => exact ih (i + 1) bl rejCnt hb
        | inr _ =>
          rw [hht] at hcan; exact absurd hfail (hcan p.1 (Nat.zero_le _) hpl)
      · rw [if_neg hskip]
        apply queryTrace_bind2_sublist h (ftsSignM skSeed gd)
          (fun x => signHtLoopE skSeed D_LAYERS gd.pos.val x.1 [] [] [] [])
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.val
            (evalWithAnswerFn h (ftsSignM skSeed gd)).1 [] [] [] []) with
        | inl fl =>
          rw [hht] at hcan; dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap, queryTrace_pure]; exact List.nil_sublist _
          · rw [if_neg hcap]
            exact ih (i + 1) _ (rejCnt + 1) (badSound_append hb hcan.2.1 hcan.2.2)
        | inr _ => exact List.Sublist.slnil

theorem compBlocks_signIdeal_le_plain (h : Hash) (inp : SecretKey × Message) :
    compBlocks h (signIdeal inp) ≤ compBlocks h (signIdealPlain inp) := by
  rcases inp with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [compBlocks_bind, compBlocks_hQuery, compBlocks_pure, Nat.add_zero]
  rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
  exact Nat.add_le_add_left
    (sublist_sum_le ((queryTrace_signTryLoopMemo_sublist h (skSeedOf sk) _ msg M_FTS 0 [] 0 (badSound_nil h _)).map _)) _


end ShrincsGolfCandidate.Cubic3S.Scheme
