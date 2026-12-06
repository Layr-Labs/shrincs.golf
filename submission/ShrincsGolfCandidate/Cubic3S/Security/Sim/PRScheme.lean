import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Security.Sim.PRLayerBound

/-!
# Cubic3S Track S3: Deterministic Scheme Side of Path Rejection (`Sim/PRScheme.lean`)

Port of `Bgs4/Ext2899/Ext16b/PRScheme2899.lean` onto `Cubic3S/Scheme.lean`:
1. `DepOn T01` (`2 ≤ queryTag q ≤ 9`, i.e., all circuit & PRF tags, excluding `PRF_msg = 0`,
   `H_msg = 1`, `H_wots = 10`): proved compositionally for every HT and FTS builder in `Scheme.lean`,
   yielding `canonHtChildren_congr`, `canonFtsChildren_congr`, `curX_congr`, `canonLayerInput_congr`.
2. `wQ h skSeed l x c`, `leafFail h skSeed l x`, `wireHWots_prefix_inj`, `wQ_inj`, and
   `layerFails_iff_leafFail` connecting `Scheme.layerFails` to `leafFail`.
3. `layerFails_congr_hash` (invariance of `layerFails` under changes to `H_msg` queries) and
   `prLeaves` / `kFail` (`[51, 16, 9, 6]`) / `survivors` definitions for `PRTail` and `CapReduce`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable (hQuery)
open ShrincsGolfCandidate.Lib.BudgetsInfra (searchLoop evalWithAnswerFn_hQuery)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Oracle Dependency Predicate `DepOn T01` -/

/-- `oa` reads only answers at queries satisfying `P`: two oracles agreeing on `P` evaluate identically. -/
def DepOn (P : Query → Prop) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  ∀ h h' : Hash, (∀ q, P q → h q = h' q) → evalWithAnswerFn h oa = evalWithAnswerFn h' oa

namespace DepOn

variable {P : Query → Prop}

theorem ret {α : Type} (a : α) : DepOn P (pure a : OracleComp HashSpec α) := fun _ _ _ => rfl

theorem qry {q : Query} (hq : P q) : DepOn P (hQuery q) := fun h h' hh => by
  rw [evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery]; exact hh q hq

theorem bnd {α β : Type} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h1 : DepOn P oa) (h2 : ∀ a, DepOn P (f a)) : DepOn P (oa >>= f) := fun h h' hh => by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, h1 h h' hh]; exact h2 _ h h' hh

theorem mp {α β : Type} {oa : OracleComp HashSpec α} (f : α → β) (h1 : DepOn P oa) :
    DepOn P (f <$> oa) := fun h h' hh => by
  rw [evalWithAnswerFn_map, evalWithAnswerFn_map, h1 h h' hh]

theorem mono {Q : Query → Prop} (hPQ : ∀ q, P q → Q q) {α : Type} {oa : OracleComp HashSpec α}
    (h : DepOn P oa) : DepOn Q oa := fun h1 h2 hh => h h1 h2 fun q hq => hh q (hPQ q hq)

end DepOn

/-- Circuit and PRF queries (`Tags 2..9`): the only queries read by canonical FTS/HT builders. -/
def T01 (q : Query) : Prop := 2 ≤ queryTag q ∧ queryTag q ≤ 9

theorem t01_wireFtsPrf (pos who pair : Nat) (sk : BitVec 128) : T01 (wireFtsPrf pos who pair sk) := by
  simp [T01, TAG_FTS_PRF]
theorem t01_wireFtsGuard (pos s j who idx st : Nat) (nd : Node) :
    T01 (wireFtsGuard pos s j who idx st nd) := by
  simp [T01, TAG_FTS_GUARD]
theorem t01_wireFtsNode (pos s j who pidx : Nat) (lt rt : Node) :
    T01 (wireFtsNode pos s j who pidx lt rt) := by
  simp [T01, TAG_FTS_NODE]
theorem t01_wireFtsLeaf (pos who leaf : Nat) (nd : Node) : T01 (wireFtsLeaf pos who leaf nd) := by
  simp [T01, TAG_FTS_LEAF]
theorem t01_wireWotsPrf (l tr lf pair : Nat) (sk : BitVec 128) : T01 (wireWotsPrf l tr lf pair sk) := by
  simp [T01, TAG_WOTS_PRF]
theorem t01_wireWotsChain (l tr lf ci st : Nat) (nd : Node) : T01 (wireWotsChain l tr lf ci st nd) := by
  simp [T01, TAG_WOTS_CH]
theorem t01_wireWotsPk (l tr lf : Nat) (eps : List Node) : T01 (wireWotsPk l tr lf eps) := by
  simp [T01, TAG_WOTS_PK]
theorem t01_wirePadLeaf (lf : Nat) (s0 s1 : BitVec 128) : T01 (wirePadLeaf lf s0 s1) := by
  simp [T01, TAG_WOTS_PK]
theorem t01_wireHtNode (l tr h nd : Nat) (lt rt : Node) : T01 (wireHtNode l tr h nd lt rt) := by
  simp [T01, TAG_HT_NODE]

theorem t01_ne_wots {q : Query} (hq : T01 q) : queryTag q ≠ TAG_H_WOTS := by
  unfold T01 at hq; unfold TAG_H_WOTS; omega

theorem t01_ne_hmsg {q : Query} (hq : T01 q) : queryTag q ≠ TAG_H_MSG := by
  unfold T01 at hq; unfold TAG_H_MSG; omega

theorem t01_ne_prfMsg {q : Query} (hq : T01 q) : queryTag q ≠ TAG_PRF_MSG := by
  unfold T01 at hq; unfold TAG_PRF_MSG; omega

/-! ### 2. HT Builders Read Only `T01` (`Tags 2..9`) -/

theorem dep_wotsChainM (l tr lf ci : Nat) :
    ∀ steps start nd, DepOn T01 (wotsChainM l tr lf ci start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [wotsChainM]; exact DepOn.ret nd
  | succ s ih =>
    intro start nd
    simp only [wotsChainM]
    exact DepOn.bnd (DepOn.qry (t01_wireWotsChain _ _ _ _ _ _)) fun _ => ih _ _

theorem dep_wotsLeafChainsGo (skSeed : BitVec 128) (l tr lf : Nat)
    (targetD : Option (WotsDigits l)) (skipTop : Bool) :
    ∀ rem ci cached eps sv,
      DepOn T01 (wotsLeafChainsGo skSeed l tr lf targetD skipTop rem ci cached eps sv) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp only [wotsLeafChainsGo]; exact DepOn.ret _
  | succ rem ih =>
    intro ci cached eps sv
    simp only [wotsLeafChainsGo]
    have hcont : ∀ (p : Node × BitVec 128), DepOn T01 (match targetD with
        | some d => do
            let mid ← wotsChainM l tr lf ci 0 (htBase l ci - 1 - if h : ci < htL l then (d ⟨ci, h⟩).val else 0) p.1
            if skipTop = true then wotsLeafChainsGo skSeed l tr lf targetD skipTop rem (ci + 1) p.2 eps (mid :: sv)
            else do
              let top ← wotsChainM l tr lf ci (htBase l ci - 1 - if h : ci < htL l then (d ⟨ci, h⟩).val else 0)
                  (if h : ci < htL l then (d ⟨ci, h⟩).val else 0) mid
              wotsLeafChainsGo skSeed l tr lf targetD skipTop rem (ci + 1) p.2 (top :: eps) (mid :: sv)
        | none => do
            let top ← wotsChainM l tr lf ci 0 (htBase l ci - 1) p.1
            wotsLeafChainsGo skSeed l tr lf targetD skipTop rem (ci + 1) p.2 (top :: eps) sv) := by
      intro p
      cases targetD with
      | none => exact DepOn.bnd (dep_wotsChainM _ _ _ _ _ _ _) fun _ => ih _ _ _ _
      | some d =>
        refine DepOn.bnd (dep_wotsChainM _ _ _ _ _ _ _) fun _ => ?_
        by_cases hskip : skipTop = true
        · rw [if_pos hskip]; exact ih _ _ _ _
        · rw [if_neg hskip]
          exact DepOn.bnd (dep_wotsChainM _ _ _ _ _ _ _) fun _ => ih _ _ _ _
    by_cases hmod : ci % 2 = 0
    · simp only [hmod, ↓reduceIte]
      exact DepOn.bnd (DepOn.qry (t01_wireWotsPrf _ _ _ _ _)) fun _ =>
        DepOn.bnd (DepOn.ret _) hcont
    · simp only [hmod, ↓reduceIte]
      exact DepOn.bnd (DepOn.ret _) hcont

theorem dep_htBuildLeafM (skSeed : BitVec 128) (l tr lf : Nat)
    (targetD : Option (WotsDigits l)) (skipTop : Bool) :
    DepOn T01 (htBuildLeafM skSeed l tr lf targetD skipTop) := by
  unfold htBuildLeafM
  refine DepOn.bnd (dep_wotsLeafChainsGo _ _ _ _ _ _ _ _ _ _ _) fun p => ?_
  rcases p with ⟨eps, sv⟩
  dsimp only
  split_ifs
  · exact DepOn.ret _
  · exact DepOn.bnd (DepOn.qry (t01_wireWotsPk _ _ _ _)) fun _ => DepOn.ret _

theorem dep_padLeafM (skSeed : BitVec 128) (lf : Nat) : DepOn T01 (padLeafM skSeed lf) := by
  unfold padLeafM
  exact DepOn.bnd (DepOn.qry (t01_wireWotsPrf _ _ _ _ _)) fun _ =>
    DepOn.bnd (DepOn.qry (t01_wirePadLeaf _ _ _)) fun _ => DepOn.ret _

theorem dep_htSubtreeM (skSeed : BitVec 128) (l tr : Nat)
    (targetLeaf : Option Nat) (targetD : Option (WotsDigits l)) :
    ∀ hgt base, DepOn T01 (htSubtreeM skSeed l tr targetLeaf targetD hgt base) := by
  intro hgt
  induction hgt with
  | zero =>
    intro base
    simp only [htSubtreeM]
    split_ifs
    · exact DepOn.bnd (dep_padLeafM _ _) fun _ => DepOn.ret _
    · exact DepOn.bnd (dep_htBuildLeafM _ _ _ _ _ _) fun _ => DepOn.ret _
    · exact DepOn.bnd (dep_htBuildLeafM _ _ _ _ _ _) fun _ => DepOn.ret _
  | succ hgt ih =>
    intro base
    simp only [htSubtreeM]
    refine DepOn.bnd (ih _) fun x => ?_
    rcases x with ⟨lt, _, authL, svL⟩
    dsimp only
    refine DepOn.bnd (ih _) fun y => ?_
    rcases y with ⟨rt, _, authR, svR⟩
    dsimp only
    refine DepOn.bnd (DepOn.qry (t01_wireHtNode _ _ _ _ _ _)) fun _ => ?_
    cases targetLeaf with
    | none => exact DepOn.ret _
    | some tl => dsimp only; split_ifs <;> exact DepOn.ret _

theorem canonHtChildren_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q)
    (skSeed : BitVec 128) (l tr : Nat) :
    canonHtChildren h skSeed l tr = canonHtChildren h' skSeed l tr := by
  unfold canonHtChildren
  dsimp only
  rw [dep_htSubtreeM skSeed l tr none none _ 0 h h' hh,
      dep_htSubtreeM skSeed l tr none none _ 1 h h' hh]

/-! ### 3. FTS Builders Read Only `T01` (`Tags 2..9`) -/

theorem dep_ftsGuardChainM (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ steps start nd, DepOn T01 (ftsGuardChainM pos s j who idx isTermLeaf start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [ftsGuardChainM]; exact DepOn.ret nd
  | succ st ih =>
    intro start nd
    simp only [ftsGuardChainM]
    exact DepOn.bnd (DepOn.qry (t01_wireFtsGuard _ _ _ _ _ _ _)) fun _ => ih _ _

theorem dep_ftsGuardWithSave (pos s j who idx cap : Nat) (isTermLeaf : Bool)
    (saveD : Option Nat) (nd : Node) :
    DepOn T01 (ftsGuardWithSave pos s j who idx cap isTermLeaf saveD nd) := by
  cases saveD with
  | none =>
    simp only [ftsGuardWithSave]
    exact DepOn.bnd (dep_ftsGuardChainM _ _ _ _ _ _ _ _ _) fun _ => DepOn.ret _
  | some d =>
    simp only [ftsGuardWithSave]
    exact DepOn.bnd (dep_ftsGuardChainM _ _ _ _ _ _ _ _ _) fun _ =>
      DepOn.bnd (dep_ftsGuardChainM _ _ _ _ _ _ _ _ _) fun _ => DepOn.ret _

theorem dep_ftsMergePairM (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (lt rt : Node) :
    DepOn T01 (ftsMergePairM pos s j who pidx cap isRow0Root saveSib lt rt) := by
  unfold ftsMergePairM
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  exact DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => DepOn.ret _

theorem dep_ftsTermOwnerM (skSeed : BitVec 128) (pos who : Nat) (tl : Option Nat) (cw : Cw3) :
    DepOn T01 (ftsTermOwnerM skSeed pos who tl cw) := by
  unfold ftsTermOwnerM
  refine DepOn.bnd (DepOn.qry (t01_wireFtsPrf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsLeaf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsLeaf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsPrf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsLeaf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (dep_ftsGuardWithSave _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsLeaf _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  dsimp only
  split <;> exact DepOn.ret _

theorem dep_ftsTermRowGo (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    ∀ rem acc saved, DepOn T01 (ftsTermRowGo skSeed pos who15 x15 cw rem acc saved) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp only [ftsTermRowGo]; exact DepOn.ret _
  | succ rem ih =>
    intro acc saved
    simp only [ftsTermRowGo]
    exact DepOn.bnd (dep_ftsTermOwnerM _ _ _ _ _) fun _ => ih _ _

theorem dep_ftsTermRowM (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    DepOn T01 (ftsTermRowM skSeed pos who15 x15 cw) :=
  dep_ftsTermRowGo skSeed pos who15 x15 cw W_FULL [] (0, 0, 0)

theorem dep_ftsMidOwnerM (pos s who : Nat) (src : List Node) (tl : Option Nat) (cw : Cw3) :
    DepOn T01 (ftsMidOwnerM pos s who src tl cw) := by
  unfold ftsMidOwnerM
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine DepOn.bnd (dep_ftsMergePairM _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  dsimp only
  split <;> exact DepOn.ret _

theorem dep_ftsMidRowGo (pos s wS whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    ∀ rem acc saved, DepOn T01 (ftsMidRowGo pos s wS whoT leafT src cw rem acc saved) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp only [ftsMidRowGo]; exact DepOn.ret _
  | succ rem ih =>
    intro acc saved
    simp only [ftsMidRowGo]
    exact DepOn.bnd (dep_ftsMidOwnerM _ _ _ _ _ _) fun _ => ih _ _

theorem dep_ftsMidRowM (pos s whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    DepOn T01 (ftsMidRowM pos s whoT leafT src cw) :=
  dep_ftsMidRowGo pos s (ftsRowWidth s) whoT leafT src cw (ftsRowWidth s) [] (0, 0, 0)

theorem dep_ftsUpperSignM (pos u0 : Nat) (lvl0 : List Node) :
    DepOn T01 (ftsUpperSignM pos u0 lvl0) := by
  unfold ftsUpperSignM
  refine DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => ?_
  refine DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => ?_
  exact DepOn.bnd (DepOn.qry (t01_wireFtsNode _ _ _ _ _ _ _)) fun _ => DepOn.ret _

theorem canonFtsChildren_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q)
    (skSeed : BitVec 128) (pos : Nat) :
    canonFtsChildren h skSeed pos = canonFtsChildren h' skSeed pos := by
  unfold canonFtsChildren
  have hterm : evalWithAnswerFn h (ftsTermRowM skSeed pos W_FULL 0 (decodeTermCw ⟨0, by decide⟩)) =
      evalWithAnswerFn h' (ftsTermRowM skSeed pos W_FULL 0 (decodeTermCw ⟨0, by decide⟩)) :=
    dep_ftsTermRowM skSeed pos W_FULL 0 _ h h' hh
  have hgo : ∀ rem src,
      canonFtsChildren.goMid h pos (decodeMidCw ⟨0, by decide⟩) rem src =
      canonFtsChildren.goMid h' pos (decodeMidCw ⟨0, by decide⟩) rem src := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ rem ih =>
      intro src
      simp only [canonFtsChildren.goMid]
      rw [dep_ftsMidRowM pos rem W_FULL 0 src _ h h' hh]
      exact ih _
  dsimp only
  rw [hterm, hgo]
  exact congrArg Prod.fst (dep_ftsUpperSignM pos 0 _ h h' hh)

/-! ### 4. Merged `H_wots` Input, Per-Leaf Failure, & Prefix Injectivity -/

/-- The merged `H_wots` input children of leaf `x` of HT layer `l` (`x = pos / 2 ^ htBitOffset l`). -/
def curX (h : Hash) (skSeed : BitVec 128) (l x : Nat) : Node × Node :=
  if l = 0 then canonFtsChildren h skSeed x else canonHtChildren h skSeed (l - 1) x

/-- The merged input children read only `T01` (`Tags 2..9`) answers. -/
theorem curX_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (l x : Nat) :
    curX h skSeed l x = curX h' skSeed l x := by
  unfold curX
  split_ifs
  · exact canonFtsChildren_congr hh skSeed x
  · exact canonHtChildren_congr hh skSeed (l - 1) x

theorem canonLayerInput_eq_curX (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    canonLayerInput h skSeed l pos = curX h skSeed l (pos / 2 ^ htBitOffset l) := by
  unfold canonLayerInput curX
  by_cases hl : l = 0
  · subst hl; simp [htBitOffset]
  · simp [hl]

theorem canonLayerInput_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q)
    (skSeed : BitVec 128) (l pos : Nat) :
    canonLayerInput h skSeed l pos = canonLayerInput h' skSeed l pos := by
  rw [canonLayerInput_eq_curX, canonLayerInput_eq_curX]
  exact curX_congr hh skSeed l (pos / 2 ^ htBitOffset l)

/-- The `c`-th counter-search query of leaf `x` of layer `l`. -/
def wQ (h : Hash) (skSeed : BitVec 128) (l x c : Nat) : Query :=
  wireHWots l (x / 2 ^ htHeight l) (x % 2 ^ htHeight l) c (curX h skSeed l x).1 (curX h skSeed l x).2

theorem queryTag_wQ (h : Hash) (skSeed : BitVec 128) (l x c : Nat) :
    queryTag (wQ h skSeed l x c) = TAG_H_WOTS :=
  queryTag_wireHWots _ _ _ _ _ _

theorem wQ_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (l x c : Nat) :
    wQ h skSeed l x c = wQ h' skSeed l x c := by
  unfold wQ; rw [curX_congr hh skSeed l x]

/-- **Leaf failure**: all `R_l = htRadix l` counters of leaf `x` of layer `l` are rejected. -/
def leafFail (h : Hash) (skSeed : BitVec 128) (l x : Nat) : Prop :=
  ∀ c < htRadix l, decodeHWots l (h (wQ h skSeed l x c)) = none

/-- **Prefix injectivity**: distinct `(x, c)` give distinct `wireHWots` queries regardless of node values. -/
theorem wireHWots_prefix_inj {l : Nat} (hl : l < D_LAYERS) {x1 x2 c1 c2 : Nat}
    (hx1 : x1 < 2 ^ 60) (hx2 : x2 < 2 ^ 60) (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    {a1 b1 a2 b2 : Node}
    (heq : wireHWots l (x1 / 2 ^ htHeight l) (x1 % 2 ^ htHeight l) c1 a1 b1 =
      wireHWots l (x2 / 2 ^ htHeight l) (x2 % 2 ^ htHeight l) c2 a2 b2) :
    x1 = x2 ∧ c1 = c2 := by
  have hh : 2 ^ htHeight l ≤ 2 ^ 12 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hpos : 0 < 2 ^ htHeight l := by positivity
  obtain ⟨_, ht, hlf, hc, _, _⟩ := wireHWots_inj (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS at hl; omega)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx1 (by decide)))
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx2 (by decide)))
    (lt_of_lt_of_le (Nat.mod_lt _ hpos) hh) (lt_of_lt_of_le (Nat.mod_lt _ hpos) hh) hc1 hc2 heq
  refine ⟨?_, hc⟩
  rw [← Nat.div_add_mod x1 (2 ^ htHeight l), ← Nat.div_add_mod x2 (2 ^ htHeight l), ht, hlf]

theorem wQ_inj {h : Hash} {skSeed : BitVec 128} {l : Nat} (hl : l < D_LAYERS)
    {x1 x2 c1 c2 : Nat} (hx1 : x1 < 2 ^ 60) (hx2 : x2 < 2 ^ 60)
    (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    (heq : wQ h skSeed l x1 c1 = wQ h skSeed l x2 c2) : x1 = x2 ∧ c1 = c2 :=
  wireHWots_prefix_inj hl hx1 hx2 hc1 hc2 heq

theorem searchLoop_none_iff {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0, evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = none ↔
      ∀ i < fuel, decode (h (inputs (ctr0 + i))) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr0; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v =>
      simp only [evalWithAnswerFn_pure, reduceCtorEq, false_iff, not_forall]
      exact ⟨0, Nat.succ_pos _, by rw [Nat.add_zero, hd]; simp⟩
    | none =>
      dsimp only
      rw [ih (ctr0 + 1)]
      constructor
      · intro H i hi
        cases i with
        | zero => rw [Nat.add_zero]; exact hd
        | succ i => rw [show ctr0 + (i + 1) = ctr0 + 1 + i by omega]; exact H i (by omega)
      · intro H i hi
        rw [show ctr0 + 1 + i = ctr0 + (i + 1) by omega]; exact H (i + 1) (by omega)

theorem searchLoop_none_iff0 {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (fuel : Nat) :
    evalWithAnswerFn h (searchLoop inputs decode fuel 0) = none ↔
      ∀ i < fuel, decode (h (inputs i)) = none := by
  refine (searchLoop_none_iff h inputs decode fuel 0).trans ?_
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [Nat.zero_add]

/-- `Scheme.layerFails` is `leafFail` at the layer-`l` prefix `pos / 2 ^ htBitOffset l`. -/
theorem layerFails_iff_leafFail (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    layerFails h skSeed l pos ↔ leafFail h skSeed l (pos / 2 ^ htBitOffset l) := by
  unfold layerFails leafFail
  rw [searchLoop_none_iff0, canonLayerInput_eq_curX]
  rfl

/-- `layerFails` depends only on non-`H_msg` queries (`T01` and `TAG_H_WOTS`). -/
theorem layerFails_congr_hash {h h' : Hash}
    (hh : ∀ q, queryTag q ≠ TAG_H_MSG → h q = h' q) (skSeed : BitVec 128) (l pos : Nat) :
    layerFails h skSeed l pos ↔ layerFails h' skSeed l pos := by
  have ht01 : ∀ q, T01 q → h q = h' q := fun q hq => hh q (t01_ne_hmsg hq)
  rw [layerFails_iff_leafFail, layerFails_iff_leafFail]
  unfold leafFail
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [wQ_congr ht01 skSeed l (pos / 2 ^ htBitOffset l) c]
  have hne : queryTag (wQ h' skSeed l (pos / 2 ^ htBitOffset l) c) ≠ TAG_H_MSG := by
    rw [queryTag_wQ]; decide
  rw [hh _ hne]

/-! ### 5. All-Layer `Cubic3S` Leaf Counts & Concentration Thresholds (`k_fail = [51, 16, 9, 6]`) -/

/-- Number of active leaves at layer `l ∈ {0, 1, 2, 3}` (`HT_INST / 2 ^ htBitOffset l`):
    `[128849018880, 251658240, 245760, 480]`. -/
def prLeaves (l : Fin D_LAYERS) : ℕ := HT_INST / 2 ^ htBitOffset l.val

theorem prLeaves_lt (l : Fin D_LAYERS) : prLeaves l < 2 ^ 60 := by
  fin_cases l <;> decide

theorem htRadix_lt (l : Fin D_LAYERS) : htRadix l.val < 2 ^ 24 := by
  fin_cases l <;> decide

theorem div_htBitOffset_lt_prLeaves (l : Fin D_LAYERS) {pos : Nat} (hpos : pos < HT_INST) :
    pos / 2 ^ htBitOffset l.val < prLeaves l := by
  unfold prLeaves
  have hdvd : 2 ^ htBitOffset l.val ∣ HT_INST := by fin_cases l <;> decide
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [Nat.div_mul_cancel hdvd])

/-- Good-key concentration thresholds `k_fail = [51, 16, 9, 6]` across layers `L0..L3`. -/
def kFail : Fin D_LAYERS → ℕ
  | ⟨0, _⟩ => 51
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 6

/-- Number of failed active leaves on layer `l` under boolean indicator `F`. -/
def failCount (F : Fin D_LAYERS → ℕ → Bool) (l : Fin D_LAYERS) : ℕ :=
  ((Finset.range (prLeaves l)).filter fun x => F l x = true).card

/-- Surviving global positions `< HT_INST` whose path has no failed leaf on any layer `l < 4`. -/
def survivors (F : Fin D_LAYERS → ℕ → Bool) : Finset (Fin HT_INST) :=
  Finset.univ.filter fun pos => ∀ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = false

end ShrincsGolfCandidate.Cubic3S.Security.Sim
