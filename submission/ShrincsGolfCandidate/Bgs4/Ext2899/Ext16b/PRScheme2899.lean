import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PosOnlyPR2899

/-!
# EXT-16B · `PRScheme2899`: the scheme side of path rejection (EXT-6 `Scheme.lean`, SHA-256 `fae8303d…`)

Everything here is deterministic: it holds for every hash function `h : Hash`.

1. **What the canonical children read** (`DepOn`).  The merged `H_wots` input of HT layer `l` at path prefix `x` is
   `curX h skSeed l x`: the forest root's children (`canonForestChildren`, layer `0`) or the children of the
   layer-`(l-1)` tree `x` (`canonTreeChildren`).  `curX_congr` proves they depend on `h` **only through its answers at
   tag-0 (circuit) and tag-1 (PRF) queries**: never through an `H_wots` (tag 4), `H_msg` (tag 3) or `PRF_msg` (tag 2)
   answer.  The proof is compositional (`DepOn.ret` / `DepOn.qry` / `DepOn.bnd`) over every helper of `treehashM`
   and of the BGS forest (`bgsOwnerTreeM`, `bgsMerkleReduceM`, …).
2. **The per-leaf failure event** `leafFail h skSeed l x`: all `R_l = htRadix l` counters of leaf `x` of layer `l`
   are rejected by `decodeHWots l`, on the queries `wQ h skSeed l x c = wireHWots l (x / 2^hl) (x % 2^hl) c (curX …)`.
   `layerFails_iff_leafFail` identifies it with EXT-11's `layerFails` (the signer's own counter search, `searchLoop`).
3. **Survivor identification** (`pathOK_iff_leafFail`): EXT-12's `PosOnly.pathOK h skSeed gd = true` iff no layer
   `l < 4` fails at the prefix `gd.pos / 2^{htBitOffset l}`.  Proved against `signHtLoop` (a port of EXT-11's
   `evalWithAnswerFn_signHtLoopE_canon` to the plain `signHtLoop`).
4. **Prefix injectivity** (`wQ_inj`, correction 3): for `l < 4`, leaves `x < 2^60`, counters `c < 2^24`, the search
   queries of distinct `(x, c)` are distinct **whatever the node values are** (EXT-6 `Wire.wireHWots_inj` reads only
   words 0 and 1: tag, `layer % 16`, `leaf % 4096`, `ctr % 2^24`, `tree`).

No `sorry`, `admit`, `native_decide` or `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme

/-! ### 1. Which oracle answers a computation reads -/

/-- `oa` reads only answers at queries satisfying `P`: two oracles agreeing on `P` evaluate it identically. -/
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

/-- Circuit (tag `0`) or `PRF` (tag `1`) queries: the only queries the canonical trees and forest make. -/
def T01 (q : Query) : Prop := queryTag q = TAG_CIRCUIT ∨ queryTag q = TAG_PRF

theorem t01_circuit (b : Nat) (hb : 1 ≤ b) (kind layer w1 i1 i2 st : Nat) (ns : List Node) :
    T01 (wireCircuit b hb kind layer w1 i1 i2 st ns) := Or.inl (queryTag_wireCircuit b hb kind layer w1 i1 i2 st ns)

theorem t01_prf (isBgs : Bool) (l w1 i1 i2 : Nat) (sk : BitVec 128) : T01 (wirePrf isBgs l w1 i1 i2 sk) :=
  Or.inr (queryTag_wirePrf isBgs l w1 i1 i2 sk)

theorem t01_wireF (layer tree leaf chain step : Nat) (nd : Node) : T01 (wireF layer tree leaf chain step nd) :=
  t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireH (layer tree nodeIdx height : Nat) (left right : Node) : T01 (wireH layer tree nodeIdx height left right) :=
  t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireWotsLeaf (layer tree leaf : Nat) (eps : List Node) : T01 (wireWotsLeaf layer tree leaf eps) :=
  t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireBgsGuard (pos bkt layer owner depth nodeIdx step : Nat) (nd : Node) :
    T01 (wireBgsGuard pos bkt layer owner depth nodeIdx step nd) := t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireBgsLeaf (pos bkt layer owner leaf : Nat) (g : Node) (nr : Option Node) :
    T01 (wireBgsLeaf pos bkt layer owner leaf g nr) := t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireBgsNode (pos bkt layer owner depth nodeIdx : Nat) (left right : Node) :
    T01 (wireBgsNode pos bkt layer owner depth nodeIdx left right) := t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wireBgsMerkle (pos bkt height nodeIdx : Nat) (left right : Node) :
    T01 (wireBgsMerkle pos bkt height nodeIdx left right) := t01_circuit _ _ _ _ _ _ _ _ _
theorem t01_wirePrfHt (layer tree leaf pairIdx : Nat) (sk : BitVec 128) : T01 (wirePrfHt layer tree leaf pairIdx sk) :=
  t01_prf _ _ _ _ _ _
theorem t01_wireBgsPrf (pos bkt layer owner pairIdx : Nat) (sk : BitVec 128) :
    T01 (wireBgsPrf pos bkt layer owner pairIdx sk) := t01_prf _ _ _ _ _ _

theorem t01_ne_wots {q : Query} (hq : T01 q) : queryTag q ≠ TAG_H_WOTS := by
  rcases hq with h | h <;> rw [h] <;> decide

theorem t01_ne_hmsg {q : Query} (hq : T01 q) : queryTag q ≠ TAG_H_MSG := by
  rcases hq with h | h <;> rw [h] <;> decide

/-! ### 2. The HT trees read only tags 0 and 1 -/

theorem dep_chainM (layer tree leaf chain : Nat) :
    ∀ steps start nd, DepOn T01 (chainM layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [chainM]; exact DepOn.ret nd
  | succ s ih =>
    intro start nd
    simp only [chainM]
    exact DepOn.bnd (DepOn.qry (t01_wireF _ _ _ _ _ _)) fun _ => ih _ _

theorem dep_chainWithSave (layer tree leaf ci maxStep : Nat) (saveV : Option (Nat → Nat)) (s : Node) :
    DepOn T01 (chainWithSave layer tree leaf ci maxStep saveV s) := by
  cases saveV with
  | none =>
    simp only [chainWithSave]
    exact DepOn.bnd (dep_chainM _ _ _ _ _ _ _) fun _ => DepOn.ret _
  | some vf =>
    simp only [chainWithSave]
    exact DepOn.bnd (dep_chainM _ _ _ _ _ _ _) fun _ => DepOn.bnd (dep_chainM _ _ _ _ _ _ _) fun _ => DepOn.ret _

theorem dep_goPairs (skSeed : BitVec 128) (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (L maxStep : Nat) :
    ∀ rem pair ends saved,
      DepOn T01 (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved) := by
  intro rem
  induction rem with
  | zero => intro pair ends saved; simp only [leafM.goPairs]; exact DepOn.ret _
  | succ rem ih =>
    intro pair ends saved
    simp only [leafM.goPairs]
    refine DepOn.bnd (DepOn.qry (t01_wirePrfHt _ _ _ _ _)) fun ans => ?_
    refine DepOn.bnd (dep_chainWithSave _ _ _ _ _ _ _) fun x => ?_
    rcases x with ⟨e0, sv0⟩
    dsimp only
    split
    · refine DepOn.bnd (dep_chainWithSave _ _ _ _ _ _ _) fun y => ?_
      rcases y with ⟨e1, sv1⟩
      dsimp only
      exact ih _ _ _
    · exact ih _ _ _

theorem dep_leafM (skSeed : BitVec 128) (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) :
    DepOn T01 (leafM skSeed layer tree leaf saveV) := by
  unfold leafM
  refine DepOn.bnd (dep_goPairs _ _ _ _ _ _ _ _ _ _ _) fun x => ?_
  rcases x with ⟨endpoints, saved⟩
  dsimp only
  exact DepOn.bnd (DepOn.qry (t01_wireWotsLeaf _ _ _ _)) fun _ => DepOn.ret _

theorem dep_treehashM (skSeed : BitVec 128) (layer tree : Nat) (tl : Option Nat) (saveV : Option (Nat → Nat)) :
    ∀ hgt base, DepOn T01 (treehashM skSeed layer tree tl saveV hgt base) := by
  intro hgt
  induction hgt with
  | zero =>
    intro base
    simp only [treehashM]
    by_cases hb : base < htN layer
    · rw [if_pos hb]
      refine DepOn.bnd (dep_leafM _ _ _ _ _) fun x => ?_
      rcases x with ⟨nd, saved⟩
      exact DepOn.ret _
    · rw [if_neg hb]
      unfold padLeafM
      exact DepOn.bnd (DepOn.bnd (DepOn.qry (t01_wirePrfHt _ _ _ _ _)) fun _ =>
        DepOn.qry (t01_wireWotsLeaf _ _ _ _)) fun _ => DepOn.ret _
  | succ hgt ih =>
    intro base
    simp only [treehashM]
    refine DepOn.bnd (ih _) fun x => ?_
    rcases x with ⟨left, authL, svL⟩
    dsimp only
    refine DepOn.bnd (ih _) fun y => ?_
    rcases y with ⟨right, authR, svR⟩
    dsimp only
    refine DepOn.bnd (DepOn.qry (t01_wireH _ _ _ _ _ _)) fun ans => ?_
    cases tl with
    | none => exact DepOn.ret _
    | some t =>
      dsimp only
      split_ifs <;> exact DepOn.ret _

theorem canonTreeChildren_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128)
    (layer tree : Nat) : canonTreeChildren h skSeed layer tree = canonTreeChildren h' skSeed layer tree := by
  unfold canonTreeChildren
  rw [dep_treehashM skSeed layer tree none none _ 0 h h' hh, dep_treehashM skSeed layer tree none none _ 1 h h' hh]

/-! ### 3. The BGS forest reads only tags 0 and 1 -/

theorem dep_bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, DepOn T01 (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd; simp only [bgsGuardChainM]; exact DepOn.ret nd
  | succ s ih =>
    intro start nd
    simp only [bgsGuardChainM]
    exact DepOn.bnd (DepOn.qry (t01_wireBgsGuard _ _ _ _ _ _ _ _)) fun _ => ih _ _

theorem dep_bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat) (saveE : Option Nat) (nd : Node) :
    DepOn T01 (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) := by
  cases saveE with
  | none =>
    simp only [bgsGuardWithSave]
    exact DepOn.bnd (dep_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => DepOn.ret _
  | some v =>
    simp only [bgsGuardWithSave]
    exact DepOn.bnd (dep_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      DepOn.bnd (dep_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => DepOn.ret _

theorem dep_bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (tl : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    DepOn T01 (bgsLeafOneM pos layer owner leaf rNext tl cw sd) := by
  unfold bgsLeafOneM
  refine DepOn.bnd (dep_bgsGuardWithSave _ _ _ _ _ _ _ _) fun x => ?_
  rcases x with ⟨gEnd, sv⟩
  dsimp only
  cases rNext with
  | none => exact DepOn.ret _
  | some rs =>
    dsimp only
    exact DepOn.bnd (DepOn.qry (t01_wireBgsLeaf _ _ _ _ _ _ _)) fun _ => DepOn.ret _

theorem dep_bgsMergeEdgeM (pos layer owner hh base : Nat) (tl : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) :
    DepOn T01 (bgsMergeEdgeM pos layer owner hh base tl cw left right svL svR) := by
  unfold bgsMergeEdgeM
  refine DepOn.bnd (dep_bgsGuardWithSave _ _ _ _ _ _ _ _) fun x => ?_
  rcases x with ⟨gL, midL⟩
  dsimp only
  refine DepOn.bnd (dep_bgsGuardWithSave _ _ _ _ _ _ _ _) fun y => ?_
  rcases y with ⟨gR, midR⟩
  dsimp only
  refine DepOn.bnd (DepOn.qry (t01_wireBgsNode _ _ _ _ _ _ _ _)) fun ans => ?_
  cases tl with
  | none => exact DepOn.ret _
  | some t =>
    dsimp only
    split_ifs <;> exact DepOn.ret _

theorem dep_bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (tl : Option Nat) (cw : Option BgsDigits) :
    ∀ k base, DepOn T01 (bgsOwnerSubtreeM skSeed pos layer owner rNext tl cw k base) := by
  intro k
  induction k with
  | zero =>
    intro base
    simp only [bgsOwnerSubtreeM]
    refine DepOn.bnd (DepOn.qry (t01_wireBgsPrf _ _ _ _ _ _)) fun ans => ?_
    refine DepOn.bnd (dep_bgsLeafOneM _ _ _ _ _ _ _ _) fun x => ?_
    rcases x with ⟨lNd, lSv⟩
    dsimp only
    refine DepOn.bnd (dep_bgsLeafOneM _ _ _ _ _ _ _ _) fun y => ?_
    rcases y with ⟨rNd, rSv⟩
    dsimp only
    exact dep_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _
  | succ k ih =>
    intro base
    simp only [bgsOwnerSubtreeM]
    refine DepOn.bnd (ih _) fun x => ?_
    rcases x with ⟨lNd, svL⟩
    dsimp only
    refine DepOn.bnd (ih _) fun y => ?_
    rcases y with ⟨rNd, svR⟩
    dsimp only
    exact dep_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _

theorem dep_bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (tl : Option Nat) (cw : Option BgsDigits) :
    DepOn T01 (bgsOwnerTreeM skSeed pos layer owner rNext tl cw) :=
  dep_bgsOwnerSubtreeM skSeed pos layer owner rNext tl cw 5 0

theorem dep_bgsMerklePairM (pos hgt : Nat) :
    ∀ n (cur : List (BitVec 256)), cur.length ≤ n → ∀ idx acc, DepOn T01 (bgsMerklePairM pos hgt idx cur acc) := by
  intro n
  induction n with
  | zero =>
    intro cur hc idx acc
    match cur, hc with
    | [], _ => simp only [bgsMerklePairM]; exact DepOn.ret _
  | succ n ih =>
    intro cur hc idx acc
    match cur, hc with
    | [], _ => simp only [bgsMerklePairM]; exact DepOn.ret _
    | [_], _ => simp only [bgsMerklePairM]; exact DepOn.ret _
    | a :: b :: rest, hc =>
      simp only [bgsMerklePairM]
      exact DepOn.bnd (DepOn.qry (t01_wireBgsMerkle _ _ _ _ _ _)) fun _ =>
        ih rest (by simp only [List.length_cons] at hc; omega) _ _

theorem dep_bgsMerkleReduceM (pos : Nat) :
    ∀ rem hgt idx (cur : List (BitVec 256)) (auth : List Node), DepOn T01 (bgsMerkleReduceM pos rem hgt idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro hgt idx cur auth; simp only [bgsMerkleReduceM]; exact DepOn.ret _
  | succ rem ih =>
    intro hgt idx cur auth
    simp only [bgsMerkleReduceM]
    exact DepOn.bnd (dep_bgsMerklePairM pos hgt cur.length cur le_rfl 0 []) fun _ => ih _ _ _ _

theorem canonBgsLayerRoots_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (pos : Nat) :
    ∀ k, canonBgsLayerRoots h skSeed pos k = canonBgsLayerRoots h' skSeed pos k := by
  intro k
  induction k with
  | zero =>
    simp only [canonBgsLayerRoots]
    refine List.map_congr_left fun owner _ => ?_
    rw [dep_bgsOwnerTreeM skSeed pos 7 owner none none none h h' hh]
  | succ k ih =>
    simp only [canonBgsLayerRoots]
    rw [ih]
    refine List.map_congr_left fun owner _ => ?_
    rw [dep_bgsOwnerTreeM _ _ _ _ _ _ _ h h' hh]

theorem canonForestChildren_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (pos : Nat) :
    canonForestChildren h skSeed pos = canonForestChildren h' skSeed pos := by
  have htop : canonForestTop h skSeed pos = canonForestTop h' skSeed pos := by
    unfold canonForestTop
    rw [canonBgsLayerRoots_congr hh skSeed pos 7, dep_bgsMerkleReduceM _ _ _ _ _ _ h h' hh]
  unfold canonForestChildren
  rw [htop]

/-! ### 4. The merged `H_wots` input and the per-leaf failure event -/

/-- The merged `H_wots` input children of leaf `x` of HT layer `l` (`x = pos >> htBitOffset l`). -/
def curX (h : Hash) (skSeed : BitVec 128) (l x : Nat) : Node × Node :=
  if l = 0 then canonForestChildren h skSeed x else canonTreeChildren h skSeed (l - 1) x

/-- **The merged input children read only tag-0/1 answers** (never `H_wots`, `H_msg`, `PRF_msg`). -/
theorem curX_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (l x : Nat) :
    curX h skSeed l x = curX h' skSeed l x := by
  unfold curX
  split_ifs
  · exact canonForestChildren_congr hh skSeed x
  · exact canonTreeChildren_congr hh skSeed (l - 1) x

/-- The `c`-th counter-search query of leaf `x` of layer `l`. -/
def wQ (h : Hash) (skSeed : BitVec 128) (l x c : Nat) : Query :=
  wireHWots l (x / 2 ^ htHeight l) (x % 2 ^ htHeight l) c (curX h skSeed l x).1 (curX h skSeed l x).2

theorem queryTag_wQ (h : Hash) (skSeed : BitVec 128) (l x c : Nat) : queryTag (wQ h skSeed l x c) = TAG_H_WOTS :=
  queryTag_wireHWots _ _ _ _ _ _

theorem wQ_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (l x c : Nat) :
    wQ h skSeed l x c = wQ h' skSeed l x c := by
  unfold wQ; rw [curX_congr hh skSeed l x]

/-- The `H_wots` carry target of leaf `x` of layer `l`: its sibling leaf's Merkle node `mod htCarryP l`
    (`Scheme.canonWotsTarget` at the prefix `x`). -/
def tgtX (h : Hash) (skSeed : BitVec 128) (l x : Nat) : Nat :=
  (merkleNodeOf (evalWithAnswerFn h
    (treehashM skSeed l (x / 2 ^ htHeight l) none none 0 ((x % 2 ^ htHeight l) ^^^ 1))).1).toNat % htCarryP l

/-- **The carry target reads only tag-0/1 answers.** -/
theorem tgtX_congr {h h' : Hash} (hh : ∀ q, T01 q → h q = h' q) (skSeed : BitVec 128) (l x : Nat) :
    tgtX h skSeed l x = tgtX h' skSeed l x := by
  unfold tgtX; rw [dep_treehashM skSeed l _ none none 0 _ h h' hh]

/-- **Leaf failure**: every one of the `R_l = htRadix l` counters of leaf `x` of layer `l` is rejected by the
    carry decoder at the leaf's target. -/
def leafFail (h : Hash) (skSeed : BitVec 128) (l x : Nat) : Prop :=
  ∀ c < htRadix l, decodeHWotsFor l (tgtX h skSeed l x) (h (wQ h skSeed l x c)) = none

/-- **Prefix injectivity (correction 3).**  Distinct `(x, c)` give distinct search queries, whatever the node values
in words 2–5 are: words 0 and 1 already separate `(layer, tree, leaf, ctr)`. -/
theorem wireHWots_prefix_inj {l : Nat} (hl : l < 4) {x1 x2 c1 c2 : Nat} (hx1 : x1 < 2 ^ 60) (hx2 : x2 < 2 ^ 60)
    (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24) {a1 b1 a2 b2 : Node}
    (heq : wireHWots l (x1 / 2 ^ htHeight l) (x1 % 2 ^ htHeight l) c1 a1 b1 =
      wireHWots l (x2 / 2 ^ htHeight l) (x2 % 2 ^ htHeight l) c2 a2 b2) : x1 = x2 ∧ c1 = c2 := by
  have hh : 2 ^ htHeight l ≤ 4096 := by interval_cases l <;> decide
  have hpos : 0 < 2 ^ htHeight l := by positivity
  obtain ⟨_, ht, hlf, hc, _, _⟩ := wireHWots_inj (by omega) (by omega)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx1 (by norm_num)))
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hx2 (by norm_num)))
    (lt_of_lt_of_le (Nat.mod_lt _ hpos) hh) (lt_of_lt_of_le (Nat.mod_lt _ hpos) hh) hc1 hc2 heq
  refine ⟨?_, hc⟩
  rw [← Nat.div_add_mod x1 (2 ^ htHeight l), ← Nat.div_add_mod x2 (2 ^ htHeight l), ht, hlf]

theorem wQ_inj {h : Hash} {skSeed : BitVec 128} {l : Nat} (hl : l < 4) {x1 x2 c1 c2 : Nat}
    (hx1 : x1 < 2 ^ 60) (hx2 : x2 < 2 ^ 60) (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    (heq : wQ h skSeed l x1 c1 = wQ h skSeed l x2 c2) : x1 = x2 ∧ c1 = c2 :=
  wireHWots_prefix_inj hl hx1 hx2 hc1 hc2 heq

/-! ### 5. `Scheme.layerFails` and the survivor identification against `signHtLoop` -/

/-- A counter search returns `none` iff every answer in its range is rejected. -/
theorem searchLoop_none_iff {β : Type} (h : Hash) (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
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

theorem searchLoop_none_iff0 {β : Type} (h : Hash) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel : Nat) : evalWithAnswerFn h (searchLoop inputs decode fuel 0) = none ↔
      ∀ i < fuel, decode (h (inputs i)) = none := by
  refine (searchLoop_none_iff h inputs decode fuel 0).trans ?_
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  first | rw [Nat.zero_add] | simp

theorem htBitOffset_zero : htBitOffset 0 = 0 := rfl

/-- `layerFails` (the signer's counter search on the honest path of `pos`) is `leafFail` at the layer-`l` prefix. -/
theorem layerFails_iff_leafFail (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    layerFails h skSeed l pos ↔ leafFail h skSeed l (pos / 2 ^ htBitOffset l) := by
  have htree : htTree l pos = pos / 2 ^ htBitOffset l / 2 ^ htHeight l := by
    unfold htTree; rw [pow_add, Nat.div_div_eq_div_mul]
  have hleaf : htLeaf l pos = pos / 2 ^ htBitOffset l % 2 ^ htHeight l := rfl
  have hcur : canonCur h skSeed l pos = curX h skSeed l (pos / 2 ^ htBitOffset l) := by
    unfold canonCur curX
    by_cases hl : l = 0
    · subst hl; simp [htBitOffset_zero]
    · simp only [hl, ↓reduceIte]
  have htgt : canonWotsTarget h skSeed l pos = tgtX h skSeed l (pos / 2 ^ htBitOffset l) := by
    unfold canonWotsTarget tgtX; rw [htree, hleaf]
  unfold layerFails canonSearchM leafFail
  rw [searchLoop_none_iff0]
  unfold wQ
  rw [htree, hleaf, hcur, htgt]
  exact Iff.rfl

/-- **Survivor identification (scheme side).**  EXT-12's path-rejection verdict (with the signer's precomputed
`T_3 = canonT3`) accepts a decoded digest iff no HT layer's counter search fails on its path. -/
theorem pathOK_iff_layerFails (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    Ext12.PosOnly.pathOK h skSeed (canonT3 h skSeed) gd = true ↔
      ∀ l, l < D_LAYERS → ¬ layerFails h skSeed l gd.pos.toNat := by
  unfold Ext12.PosOnly.pathOK
  rw [(evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1, ← signHtLoopE_map, evalWithAnswerFn_map]
  have hc := signHtLoopE_root_canon h skSeed gd.pos.toNat gd.inRange _ rfl
  revert hc
  cases evalWithAnswerFn h (signHtLoopE skSeed (canonT3 h skSeed) D_LAYERS gd.pos.toNat
    (canonForestChildren h skSeed gd.pos.toNat) [] [] [] []) with
  | inl l =>
    intro hc
    constructor
    · intro hh; simp [sumRight] at hh
    · intro H; exact absurd hc.2 (H l hc.1)
  | inr r =>
    intro hc
    constructor
    · intro _; exact hc
    · intro _; simp [sumRight]

/-- The same, in terms of the per-leaf event at the layer prefixes `gd.pos >> htBitOffset l`. -/
theorem pathOK_iff_leafFail (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    Ext12.PosOnly.pathOK h skSeed (canonT3 h skSeed) gd = true ↔
      ∀ l, l < D_LAYERS → ¬ leafFail h skSeed l (gd.pos.toNat / 2 ^ htBitOffset l) := by
  rw [pathOK_iff_layerFails]
  simp only [layerFails_iff_leafFail]

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b
