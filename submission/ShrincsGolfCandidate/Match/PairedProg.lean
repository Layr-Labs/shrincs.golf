-- Added 2026-12-18 by Kasimir. Compose the paired signer, its encoding,
-- the indexed program and the matching verifier. Controller adapted from
-- BudSearch, BudGen and HtSignStep at public PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974). Lower-layer and prefix caching logic retained.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Bind2Dec
set_option debug.skipKernelTC true

-- Adapted 2026-12-18 by Kasimir from BudHard and UnsentBudCost
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure
  compBlocks_hQuery compBlocks_seqM)
open ShrincsGolfCandidate.S2795.Wire (blocks_wirePrfHt)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure)
open ShrincsGolfCandidate.S2769.BudU (Plain pl_prf pl_seq pl_circ)

private theorem walk_blocks (h : Hash) (r : Row) (a : Address) (v : Table) (c n st : Nat) (x : Node) :
    compBlocks h (r.walkM a v c n st x) = n := by
  induction n generalizing st x with
  | zero => rfl
  | succ n ih =>
    have hq : (r.query a v c st x).blocks = 1 := by unfold Row.query; split <;> rfl
    rw [Row.walkM, compBlocks_bind, compBlocks_hQuery, hq, compBlocks_bind, ih, compBlocks_pure]
    omega

private theorem run_blocks (h : Hash) (r : Row) (a : Address) (x : Sends) (n : Nat) :
    compBlocks h (r.runM a r.top x n) = ∑ c ∈ Finset.range n, r.top c := by
  induction n with
  | zero => rw [Row.runM, compBlocks_pure, Finset.sum_range_zero]
  | succ n ih =>
    rw [Row.runM, compBlocks_bind, ih, compBlocks_bind, walk_blocks, compBlocks_pure,
      Nat.add_zero, Finset.sum_range_succ]

def leafBlocks (l : Nat) := ∑ c ∈ Finset.range (row l).size, (row l).top c

theorem leafBlocks_eq : ∀ l < 4, leafBlocks l = htL l * (htW l - 1) - (row l).cuts := by
  decide +kernel

theorem cost_htLeaf (h : Hash) (l tree lf : Nat) (co : List Nat) (save : Bool) :
    compBlocks h (htLeafM l tree lf co save) = leafBlocks l := by
  rw [htLeafM, compBlocks_bind, run_blocks, compBlocks_pure, Nat.add_zero]
  rfl

theorem coef_blocks (h : Hash) (seed : BitVec 128) (l tree : Nat) :
    compBlocks h (coefsM seed l tree) = calls l := by
  simp only [coefsM, compBlocks_bind, compBlocks_seqM, compBlocks_pure, compBlocks_hQuery,
    wireHtCall, blocks_wirePrfHt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_zero]

theorem cost_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    compBlocks h (htLeavesM seed l tree active) = calls l + htN l * leafBlocks l := by
  simp only [htLeavesM, compBlocks_bind, compBlocks_seqM, coef_blocks, cost_htLeaf, compBlocks_pure,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero]

def tree (l : Nat) := if l = 0 then 512 * 1101 + 154 else Match2769.tree l
def sibC (l : Nat) := leafBlocks l + calls l

theorem tree_nums : ∀ l < 4, calls l + htN l * leafBlocks l = tree l := by
  intro l hl
  rw [leafBlocks_eq l hl]
  interval_cases l <;> decide

theorem savings : tree 0 + 5625 = Match2769.tree 0 ∧ sibC 0 + 4 = BudU.sibC 0 ∧
    sibC 0 = 1255 ∧ tree 0 = 563866 := by decide +kernel

theorem cost_leaves (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (tr : Nat) (active : Option Nat) : compBlocks h (htLeavesM seed l tr active) = tree l :=
  (cost_htLeaves _ _ _ _ _).trans (tree_nums l hl)

theorem cost_sib (h : Hash) (seed : BitVec 128) (l tr lf : Nat) (co : List Nat) :
    compBlocks h (coefsM seed l tr) + compBlocks h (htLeafM l tr lf co true) = sibC l := by
  rw [coef_blocks, cost_htLeaf, Nat.add_comm]
  rfl

theorem pl_coefs (seed : BitVec 128) (l tree : Nat) : OnlyQueries Plain (coefsM seed l tree) :=
  onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _

private theorem pl_walk (r : Row) (a : Address) (v : Table) (c : Nat) :
    ∀ n st x, OnlyQueries Plain (r.walkM a v c n st x)
  | 0, _, _ => trivial
  | n+1, st, x => by
    rw [Row.walkM]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_walk r a v c n _ _) fun _ =>
      onlyQueries_pure _ _
    unfold Row.query
    split <;> exact pl_circ (.inl rfl)

private theorem pl_run (r : Row) (a : Address) (x : Sends) :
    ∀ n, OnlyQueries Plain (r.runM a r.top x n)
  | 0 => trivial
  | n+1 => onlyQueries_bind (pl_run r a x n) fun _ =>
      onlyQueries_bind (pl_walk _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaf (l tree lf : Nat) (co : List Nat) (save : Bool) :
    OnlyQueries Plain (htLeafM l tree lf co save) :=
  onlyQueries_bind (pl_run _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaves (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    OnlyQueries Plain (htLeavesM seed l tree active) :=
  onlyQueries_bind (pl_coefs seed l tree) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => pl_leaf _ _ _ _ _) _ _) fun _ => onlyQueries_pure _ _

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

namespace ShrincsGolfCandidate.S2769.Bud
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire
set_option maxRecDepth 8000

def pairedTreeU (U : WordFn) (seed : BitVec 128) (l tree lf tr parent cr : Nat) :
    OracleComp HashSpec TreeU := do
  let lv ← PairedVerify.NewRow.htLeavesM seed l tree (some lf)
  let ctx := upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) tr parent
  let t ← U ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨lv.2, t⟩

def pairedTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    OracleComp HashSpec (Option (Selected × Active × PrefixCache)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  match c.wins.lookup (l, tree) with
  | some win =>
    let co ← PairedVerify.NewRow.coefsM seed l tree
    let lv ← PairedVerify.NewRow.htLeafM l tree lf co true
    pure (some (win, lv.2, c))
  | none =>
    let cr := (auth0Strip (l + 1) up).2
    let t ← pairedTreeU U seed l tree lf (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
    match t.top with
    | none => pure none
    | some (q, a) =>
      let win : Selected := ⟨q, (decodeHWotsTarget (l + 1) cr a).getD []⟩
      pure (some (win, t.active, { c with wins := ((l,tree), win) :: c.wins }))

theorem payload_checked (t : Nat) (a : BitVec 256) :
    PairedVerify.payload t a = (HT0.checked t a).getD [] := by
  rw [PairedVerify.payload,HT0.offer_words]
  cases HT0.checked t a <;> rfl

def pairedOffer (U : WordFn) (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← PairedVerify.signRounds seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat tops (PairedVerify.digits PairedVerify.books gd 0)
  let t ← U (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape gd.pos.uLog) k
  pure (t.map fun x => (openFts (PairedVerify.old gd) x.1 g eds, (HT0.checked cr x.2).getD []))

/-- Cached attempts use joint offers below the fixed top tree. -/
def pairedAttempt (_S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : PairedVerify.Item) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let p := gd.pos
  if c.failed p then return .inl c
  let some (w2, a2, c2) ← pairedTreeS U seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1, a1, c1) ← pairedTreeS U seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0, a0, c0) ← pairedTreeS U seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  let some (f, d0) ← pairedOffer U seed gd (sibling p 0 w0.pair)
    | return .inl (c0.mark p 0)
  let o3 ← signTopM seed t3 p w2.word
  let os := [PairedVerify.NewRow.openLayer p 0 w0 a0 d0, PairedVerify.NewRow.openLayer p 1 w1 a1 w0.word, PairedVerify.NewRow.openLayer p 2 w2 a2 w1.word, o3]
  return .inr (encodeSig (mkSig r p f fun l => os.getD l o3))

def pairedLoop (S : SearchFn) (U : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : SaltSeed) :
    Nat → Nat → Nat → PrefixCache → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | fuel + 1, trial, rej, c => do
      let ans ← hQuery (wireHMsg (widen (saltAt r0 trial)) msg)
      match PairedVerify.target (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => pairedLoop S U seed msg t3 r0 fuel (trial + 1) rej c
      | some gd =>
          if c.banned gd.pos then pairedLoop S U seed msg t3 r0 fuel (trial + 1) rej c
          else match ← pairedAttempt S U seed t3 (saltAt r0 trial) gd c with
            | .inr sig => pure (some sig)
            | .inl c' =>
                if rej + 1 > REJ_CAP then pure none
                else pairedLoop S U seed msg t3 r0 fuel (trial + 1) (rej + 1) c'

def pairedFuel (S : SearchFn) (U : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let tc ← Sparse.treeM S (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      pairedLoop S U (skSeedOf sk) msg ⟨p, tc.2⟩ (saltSeed a) fuel 0 0 {}

def pairedIdeal (S : SearchFn) (U : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := pairedFuel S U M_FTS sk msg

theorem pairedOffer_self (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) : pairedOffer (askU fullU) seed gd sib = PairedVerify.tryFts seed gd sib := by
  simp only [pairedOffer, PairedVerify.tryFts, askU, bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tops, g, eds⟩ := x
  dsimp only
  refine bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind, Option.map_none]
  · simp only [bind_assoc, pure_bind, Option.map_some, upCtx, if_true, payload_checked]

/-- The last WOTS packet is read again only for an accepted F pair.
The original answer determines the digits even for inconsistent replies. -/
def askFts (gd : PairedVerify.Item) (y : Option (FtsOut × List Nat)) :
    OracleComp HashSpec (Option (FtsOut × List Nat)) :=
  match y with
  | none => pure none
  | some (f,_) => do
    let _ ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 f.top.1 f.top.2)
    pure y

theorem fts_again (U : WordFn) (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) :
    pairedOffer (againU U) seed gd sib = pairedOffer U seed gd sib >>= askFts gd := by
  simp only [pairedOffer,againU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => bind_congr fun r => ?_
  rcases r with _ | ⟨q,a⟩
  · simp only [pure_bind]; rfl
  · simp only [pure_bind,bind_assoc,upCtx,if_true]; rfl

end ShrincsGolfCandidate.S2769.Bud

-- Adapted 2026-12-18 by Kasimir from SkelScheme, SparseCorrect and SparseEquiv
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range)
open ShrincsGolfCandidate.S2769.Scheme (Active Selected LayerOut authPath nodesOf)

variable (h : Hash)

def coef (seed : BitVec 128) (l tree : Nat) : List Nat := evalWithAnswerFn h (coefsM seed l tree)

def cval (seed : BitVec 128) (l tree lf : Nat) : S54F.Table :=
  let r := row l
  evalWithAnswerFn h (r.runM (Scheme.Fold.address tree lf) r.top
    (startOf l (coef h seed l tree) lf) r.size)

def leafEnds (seed : BitVec 128) (l tree lf : Nat) : List Node :=
  (row l).roots (cval h seed l tree lf)
def opened (seed : BitVec 128) (l tree : Nat) (ds : List Nat) (lf : Nat) : List Node :=
  (List.range (htL l)).map fun c => cval h seed l tree lf c ((row l).width c - 1 - ds.getD c 0)
def activeAt (seed : BitVec 128) (l tree lf : Nat) : Active :=
  saved l (cval h seed l tree lf)

def nodesL (seed : BitVec 128) (l tree : Nat) : List (List Node) :=
  (List.range (htN l)).map (leafEnds h seed l tree)

theorem active_open (seed : BitVec 128) (l tree lf : Nat) (ds : List Nat) :
    ((List.range (htL l)).map fun c =>
      ((activeAt h seed l tree lf).getD c []).getD ((row l).width c - 1 - ds.getD c 0) 0) =
      opened h seed l tree ds lf := by
  refine List.map_congr_left fun c hc => ?_
  have hw : 0 < (row l).width c := by
    have := (row l).shape.2.2.1
    unfold S54F.Row.width
    split <;> omega
  rw [activeAt, saved, getD_map_range _ _ (List.mem_range.mp hc), getD_map_range _ _ (by omega)]

theorem eval_leaf (seed : BitVec 128) (l tree lf : Nat) (save : Bool) :
    evalWithAnswerFn h (htLeafM l tree lf (coef h seed l tree) save) =
    (leafEnds h seed l tree lf, if save then activeAt h seed l tree lf else []) := by
  simp only [htLeafM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

/-- Exactly one leaf contributes a trace on an active run. -/
theorem eval_leaves (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (a : Option Nat)
    (ha : ∀ i, a = some i → i < htN l) :
    evalWithAnswerFn h (htLeavesM seed l tree a) =
      (nodesL h seed l tree, (a.map (activeAt h seed l tree)).getD []) := by
  let out := fun lf => (leafEnds h seed l tree lf,
    if a == some lf then activeAt h seed l tree lf else [])
  have rows : ((List.range (htN l)).map fun lf =>
      evalWithAnswerFn h (htLeafM l tree lf (evalWithAnswerFn h (coefsM seed l tree)) (a == some lf))) =
      (List.range (htN l)).map out := List.map_congr_left fun i _ => eval_leaf h seed l tree i _
  rw [htLeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, rows]
  refine Prod.ext List.map_map ?_
  change ((List.range (htN l)).map out).flatMap Prod.snd = _
  rw [List.flatMap_map]
  cases a with
  | none => exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  | some i =>
    have hi := ha i rfl
    have split : List.range (htN l) = List.range i ++ [i] ++ List.range' (i+1) (htN l - (i+1)) := by
      rw [← List.range_succ, List.range_eq_range' (n := i.succ), show i + 1 = 0 + i.succ by omega, List.range'_append_1]
      rw [Nat.zero_add, Nat.add_sub_of_le hi, List.range_eq_range']
    have empty (xs : List Nat) (hx : i ∉ xs) : xs.flatMap (fun x => (out x).2) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun j hj => ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      simp [out, ne]
    rw [split, List.flatMap_append, List.flatMap_append, empty _ (by simp),
      empty (List.range' (i+1) (htN l - (i+1))) (by simp [List.mem_range']; omega)]
    simp [out]

theorem eval_openLayer (seed : BitVec 128) (p : HTPos) (l : Nat) (w : Selected) (ds : List Nat) :
    (openLayer p l w (activeAt h seed l (htTree l p.nat) (p.leafAt l)) ds).chains =
      opened h seed l (htTree l p.nat) ds (p.leafAt l) := active_open h seed l _ _ ds

private theorem run_congr (r : S54F.Row) (a : S54F.Address) (d : S54F.Digits)
    {x y : S54F.Sends} (n : Nat) (hx : ∀ i < n, x i = y i) :
    r.runM a d x n = r.runM a d y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S54F.Row.runM, S54F.Row.runM, ih (fun i hi => hx i (by omega)), hx n (by omega)]

/-- Applying the fold to a cached opening yields the generated leaf, even
when some digits are zero and the cache directly supplies the endpoints. -/
theorem fold_opened (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree lf n : Nat)
    (hn : n < mNonce l) {ds : List Nat} (hv : WotsOK l ds) (hs : FoldOK l ds)
    {x : Nat → Node} (hx : ∀ i < htL l, x i = (opened h seed l tree ds lf).getD i 0) :
    evalWithAnswerFn h (foldLeafM l tree lf n ds x) =
    evalWithAnswerFn h ((row l).leafM (Scheme.Fold.address tree lf) n (cval h seed l tree lf)) := by
  let r := row l
  let a := Scheme.Fold.address tree lf
  let d := fun c => ds.getD c 0
  let z := startOf l (coef h seed l tree) lf
  have hd : r.Admissible d := ⟨hv.2, hs⟩
  have hn' : n < mNonce r.layer := by rw [show r.layer.val = l from row_layer hl]; exact hn
  have e := (S54F.Row.honest hd a n h z hn').2
  rw [S54F.Row.verifyM, if_pos (And.intro hn' hd), evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Option.some.injEq] at e
  have eq : r.foldM a n d x = r.foldM a n d (r.reveal (cval h seed l tree lf) d) := by
    unfold S54F.Row.foldM
    refine congrArg (fun m => m >>= fun v => r.leafM a n v) (run_congr r a d _ ?_)
    intro i hi
    have hc : i < htL l := hi.trans_eq (row_size hl)
    rw [hx i hc, opened, getD_map_range _ _ hc, S54F.Row.reveal, S54F.Row.start, S54F.Row.top]
  change evalWithAnswerFn h (r.foldM a n d x) = _
  rw [eq]
  simp only [S54F.Row.keygenM, S54F.Row.generateM, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  exact e

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from Bind and SkelCorrOut
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff climbM pkChainM
  LayerOut sibling htCtx htShape authPath nodesOf leafAtIdx leafRoute openPair route)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM)
open Corr

/-- Second half of `verifyLayerM`, from the word `ds` and the sibling leaf `a0`. -/
def restM (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (ds : List Nat) (a0 : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) :=
  foldLeafM l (htTree l p.nat) (p.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun la =>
  hQuery (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 (order (leafIdx l (p.leafAt l)) la a0).1
    (order (leafIdx l (p.leafAt l)) la a0).2) >>= fun ans =>
  climbM (fun k i => wireHN l (htTree l p.nat) i k 0) (fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) (lvls l (p.leafAt l))
    (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2) (merkleNodeOf ans) >>= topM p sg pkSum authTop l

theorem verifyLayerM_eq (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) : verifyLayerM p sg pkSum authTop l msg =
    (hQuery (wireHWots l (htTree l p.nat) (p.leafAt l) (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2) >>= fun a => match decodeHWots l a with
      | none => pure none
      | some (ds, c) => if ¬ FoldOK l ds then pure none else match auth0Join l (sg.carried l) c with
        | none => pure none
        | some a0 => restM p sg pkSum authTop l ds a0) := by
  unfold verifyLayerM
  apply congrArg (fun f : BitVec 256 → OracleComp HashSpec (Option ((Node × Node) × PublicKey)) =>
    hQuery (wireHWots l (htTree l p.nat) (p.leafAt l)
      (if h : l < 4 then sg.ctr ⟨l,h⟩ else 0) msg.1 msg.2) >>= f)
  funext a
  cases decodeHWots l a with
  | none => rfl
  | some v =>
    rcases v with ⟨ds,c⟩
    dsimp only
    split
    · rfl
    · cases auth0Join l (sg.carried l) c <;> rfl

variable (h : Hash)

/-- Output of a successful layer. -/
structure Made (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (o : LayerOut) (ds : List Nat) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) o.ctr msg.1 msg.2)) = some (ds, (auth0Strip l (sibling p l q)).2)
  chains : o.chains = opened h seed l (htTree l p.nat) ds (p.leafAt l)
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = (authPath l (p.leafAt l) q).1
  nonce : o.nonce = (authPath l (p.leafAt l) q).2
  top : l ≠ 3 → o.top = nodesOf q

def folded (seed : BitVec 128) (l tree lf n : Nat) :=
  merkleNodeOf (h (Scheme.Fold.wireFoldLeaf l tree lf n (leafEnds h seed l tree lf)))

theorem leaf_ask (seed : BitVec 128) (l tree lf : Nat) (hf : lf < htN l) (n : Nat) :
    let c := htCtx l tree (nodesL h seed l tree)
    let s := shallow l lf
    let i := leafIdx l lf
    merkleNodeOf (h (c.ask s i n (c.lv s i).1 (c.lv s i).2)) = folded h seed l tree lf n ∧
    c.ask (s+1) (i/2) 0 = wireHN l tree (i/2) s 0 := by
  dsimp only
  have he : leafAtIdx l (shallow l lf) (leafIdx l lf) = lf := by
    by_cases h : htDeep l ≤ lf <;> simp [leafAtIdx, leafIdx, shallow, h]
  have hc : shallow l lf = 0 ∨ shallow l lf = 1 ∧ htDeep l ≤ 2 * leafIdx l lf := by
    have hd : htDeep l % 2 = 0 := by unfold htDeep; split <;> decide
    by_cases h : htDeep l ≤ lf <;> simp [shallow, leafIdx, h]; omega
  have hn : ¬ (shallow l lf + 1 = 0 ∨ shallow l lf + 1 = 1 ∧ htDeep l ≤ 2 * (leafIdx l lf / 2)) := by
    by_cases h : htDeep l ≤ lf <;> simp [shallow, leafIdx, h]; omega
  constructor
  · simp only [htCtx]
    rw [if_pos hc, he, nodesL, getD_map_range _ _ hf]; rfl
  · funext a b
    simp only [htCtx, if_neg hn, Nat.add_sub_cancel]

attribute [local irreducible] evalWithAnswerFn merkleNodeOf wireHN in
set_option maxHeartbeats 600000 in
theorem path_fwd {seed : BitVec 128} {l tree lf : Nat} (hl : l < 4) (hf : lf < htN l) {q : VT × VT}
    (hp : PairGood h (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l) q) :
    let P := authPath l lf q
    P.1.length = lvls l lf + 2 ∧ P.2 < mNonce l ∧ (∀ x ∈ P.1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j ≤ lvls l lf, ∀ cur, agree (layMod l lf (j+1)) cur (P.1.getD (j+1) 0) = true →
        (j = lvls l lf → pkSumOf cur (P.1.getD (j+1) 0) = pkSumOf q.1.val q.2.val) →
        sib j cur = P.1.getD (j+1) 0) →
      let t := order (leafIdx l lf) (folded h seed l tree lf P.2) (P.1.getD 0 0)
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) 0 t.1 t.2)))) = nd ∧
        order (leafIdx l lf / 2 ^ (lvls l lf + 1)) nd (sib (lvls l lf) nd) = nodesOf q := by
  obtain ⟨hi, hk⟩ := leafIdx_top l hl _ hf
  have hB := bits_ht l hl _ hf
  have hL : pathLen l lf = lvls l lf + 2 := by have := Bind2.lvls_len l lf; omega
  have hH : htHeight l = shallow l lf + (lvls l lf + 1) + 1 := by
    have : 0 < htHeight l := by interval_cases l <;> decide
    omega
  have ha := leaf_ask h seed l tree lf hf (authPath l lf q).2
  unfold authPath leafRoute at ha ⊢
  rw [leafRoute, hL] at hB
  rw [hL] at ha ⊢
  rw [hH] at hp
  generalize lvls l lf = m at *
  generalize shallow l lf = s at *
  generalize leafIdx l lf = i at *
  have hidx : i < 2 ^ (m + 1 + 1) := by
    rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact hi
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h _ (fun _ _ _ => rfl) hp hB hidx
  refine ⟨t1, t2, t3, fun sib hs => ?_⟩
  let a := (openPair q (route (m+2) i)).1.getD 0 0
  obtain ⟨nd, n1, n2⟩ := t4 (fun k => if k = s then fun _ => a else sib (k-s-1)) (by
    intro j hj cur x hag hsum
    cases j with
    | zero => simp only [Nat.add_zero, if_true]; rfl
    | succ j =>
      rw [getD_map_range _ _ hj] at hag
      rw [if_neg (by omega), show s + j.succ - s - 1 = j by omega]
      exact hs j (by omega) cur hag (fun e => hsum (by omega)))
  rw [ha.1, climbM, if_pos rfl, ha.2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    climb_ht _ _ s _ a sib _ _ _ _ (by omega)] at n1
  rw [if_neg (by omega), show s + (m+1) - s - 1 = m by omega] at n2
  exact ⟨nd,n1,n2⟩

theorem ends_fwd (seed : BitVec 128) (l tree lf n : Nat)
    (hl : l < 4) (ht : tree < 2 ^ 64) (hf : lf < htN l) (hn : n < mNonce l)
    {ds : List Nat} (hds : WotsOK l ds) (hs : FoldOK l ds) {x : Nat → Node}
    (hx : ∀ c < htL l, x c = (opened h seed l tree ds lf).getD c 0) :
    evalWithAnswerFn h (foldLeafM l tree lf n ds x) = folded h seed l tree lf n := by
  have hf' : lf < 4096 := hf.trans_le (by unfold htN; split <;> decide)
  rw [fold_opened h seed hl tree lf n hn hds hs hx, S54F.Row.leafM,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, S54F.Row.finish,
    row_layer hl, show (Scheme.Fold.address tree lf).tree.val = tree from Nat.mod_eq_of_lt ht,
    show (Scheme.Fold.address tree lf).leaf.val = lf from Nat.mod_eq_of_lt hf']
  rfl

attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
/-- The verifier's two checks pass. -/
theorem layer_run {p : HTPos} {sg : ParsedSig} {pkSum authTop l ctr c : Nat} {msg : Node × Node} {ds : List Nat} {a0 : Node} (hc : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = ctr)
    (hd : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, c)) (hr : FoldOK l ds) (hj : auth0Join l (sg.carried l) c = some a0) :
    evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) = evalWithAnswerFn h (restM p sg pkSum authTop l ds a0) := by
  subst hc
  rw [verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  generalize decodeHWots l _ = x at hd ⊢
  subst hd
  dsimp only
  rw [if_neg (not_not.2 hr)]
  generalize auth0Join l (sg.carried l) c = y at hj ⊢
  subst hj
  rfl

attribute [local irreducible] wireHN wireHWots merkleNodeOf decodeHWots in
/-- **One verified layer.** -/
theorem layer_fwd {seed : BitVec 128} {p : HTPos} {l : Nat} (hl : l < 4) {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT} (hm : Made h seed p l msg o ds q)
    {sg : ParsedSig} {pkSum authTop : Nat} (hs : Sent p sg pkSum authTop l o)
    (hsum : l = 3 → pkSum % PK_R = pkSumOf q.1.val q.2.val) : evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) =
      some (if l = 3 then ((0, 0), evalWithAnswerFn h (pkChainM (nodesOf q))) else (nodesOf q, 0)) := by
  have hds := (decode_spec hl hm.dec).1
  have hp := path_fwd h hl (leafAt_lt p l hl) hm.pair
  have hjoin : auth0Join l (sg.carried l) (auth0Strip l (sibling p l q)).2 = some (sibling p l q) := by
    rw [hs.rem, hm.path]; exact auth0_join l (inLeaf_of_single rfl (getD_in (by decide) hp.2.2.1 _))
  have ht : htTree l p.nat < 2 ^ 64 := by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 992 := p.lf1.isLt
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    have h3 : p.lf3.val < 412 := p.lf3.isLt
    refine (Nat.div_le_self _ _).trans_lt ?_
    unfold HTPos.nat; omega
  have hn : sg.non l < mNonce l := by rw [hs.non, hm.nonce]; exact hp.2.1
  have hends := ends_fwd h seed l (htTree l p.nat) (p.leafAt l) (sg.non l) hl ht (leafAt_lt p l hl) hn hds hm.rule (x := fun c => sg.chainLike (1 + htChainOff l + c)) fun c hc => by rw [← hm.chains]; exact hs.chain c hc
  obtain ⟨nd, n1, n2⟩ := (path_fwd h hl (leafAt_lt p l hl) hm.pair).2.2.2 (sibOf p sg pkSum authTop l) (fun j hj cur ha htop => by
    have e := hs.sib j hj cur
    rw [hm.path] at e
    exact e ha (fun h3 hj => (hsum h3).trans (htop hj).symm))
  rw [climb_congr _ (s2 := fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) _ _ _ _ (fun j hj => by
    funext cur
    rw [sibOf, if_neg (by omega)])] at n1
  rw [layer_run h hs.ctr hm.dec hm.rule hjoin, restM, evalWithAnswerFn_bind, hends, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hs.non, hm.nonce, sibling, n1]
  exact topM_fwd h n2

/-- Layers one through three keep the previous opening, fold and node tables. -/
theorem made_upper {seed : BitVec 128} {p : HTPos} {l : Nat} (hl : l < 4) (hz : l ≠ 0)
    {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT}
    (m : Corr.Made h seed p l msg o ds q) : Made h seed p l msg o ds q := by
  interval_cases l
  · exact (hz rfl).elim
  all_goals exact ⟨m.ctr,m.rule,m.dec,m.chains,m.pair,m.path,m.nonce,m.top⟩

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from SkelCodec, SignFacts, SkelScheme and SkelCorrOut
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)
open Corr

abbrev topHigh : Nat := 612

def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin 4, p.ctr l < htMaxCtr l.val) ∧ (∀ t : Fin 5, p.nonce t < mNonce t.val) ∧ p.authTopRem < topHigh * 2 ^ 80 ∧
  (∀ l : Fin 4, p.auth0Rem l < htAuth0HiRadix l.val * 2 ^ AUTH0_LO) ∧ InStep1 p.guard ∧ (∀ i, InChain (p.chains i)) ∧ (∀ j, p.hi j < pathRad.getD j.val 0) ∧ p.r.toNat < SALT_P

def authTopStrip (nd : Node) : Nat × Nat :=
  let u := nd.toNat / 2 ^ mBit 3 1 / PK_R
  (u / T, u % T)

theorem authTop_join {x : Node} (hx : InMerkle x) :
    authTopJoin (authTopStrip x).1 (authTopStrip x).2 =
      some (x.toNat / 2 ^ mBit 3 1 / PK_R) := by
  unfold authTopJoin authTopStrip
  dsimp only
  rw [Nat.div_add_mod']
  have h1 : x.toNat / 2 ^ mBit 3 1 / PK_R * PK_R ≤ x.toNat / 2 ^ mBit 3 1 :=
    Nat.div_mul_le_self _ _
  have h2 : x.toNat / 2 ^ mBit 3 1 * 2 ^ mBit 3 1 ≤ x.toNat :=
    Nat.div_mul_le_self _ _
  have hlt : x.toNat / 2 ^ mBit 3 1 / PK_R * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX := by
    calc x.toNat / 2 ^ mBit 3 1 / PK_R * (PK_R * 2 ^ mBit 3 1)
        = (x.toNat / 2 ^ mBit 3 1 / PK_R * PK_R) * 2 ^ mBit 3 1 := by rw [Nat.mul_assoc]
      _ ≤ x.toNat / 2 ^ mBit 3 1 * 2 ^ mBit 3 1 := Nat.mul_le_mul_right _ h1
      _ ≤ x.toNat := h2
      _ < MERKLE_RADIX := hx
  rw [if_pos hlt]

theorem authTop_rem {x : Node} (hx : InMerkle x) :
    (authTopStrip x).1 < topHigh * 2 ^ 80 := by
  have h : MERKLE_RADIX ≤ 2 ^ mBit 3 1 * (PK_R * (T * (topHigh * 2 ^ 80))) := by
    decide +kernel
  unfold authTopStrip
  dsimp only
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx h)))

def mkSig (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : ParsedSig where
  r := r
  ctr l := (o l.val).ctr
  nonce t := if t.val < 4 then (o t.val).nonce else f.nonce
  authTopRem := (authTopStrip ((o 3).path.getLastD 0)).1
  auth0Rem l := (auth0Strip l.val ((o l.val).path.getD 0 0)).1
  guard := f.guard
  chains i := (f.edges ++ (o 0).chains ++ (o 1).chains ++ (o 2).chains ++ (o 3).chains).getD i.val 0
  hi j := highOf p (sentNodes f o) j.val
  stream := streamOf p (sentNodes f o)

theorem out_hi (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).hi = fun j => highOf p (sentNodes f o) j.val := by rw [mkSig]
theorem out_stream (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).stream = streamOf p (sentNodes f o) := by rw [mkSig]

private theorem walk_in (h : Hash) (r : S54F.Row) (a : S54F.Address) (v : S54F.Table)
    (c : Nat) : ∀ n st x, InChain x → ∀ i, InChain (evalWithAnswerFn h (r.walkM a v c n st x) i)
  | 0, _, _, hx, _ => hx
  | n+1, st, x, hx, i => by
    rw [S54F.Row.walkM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    split
    · exact hx
    · exact walk_in h r a v c n _ _ (inChain_chainNodeOf _) i

private theorem run_in (h : Hash) (r : S54F.Row) (a : S54F.Address)
    (z : S54F.Sends) (hz : ∀ c, InChain (z c)) :
    ∀ n c i, InChain (evalWithAnswerFn h (r.runM a r.top z n) c i)
  | 0, _, _ => zero_chain
  | n+1, c, i => by
    rw [S54F.Row.runM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    by_cases hc : c = n
    · rw [hc, Function.update_self]; exact walk_in h r a _ n _ _ _ (hz n) i
    · rw [Function.update_of_ne hc]; exact run_in h r a z hz n c i

theorem cval_in (h : Hash) (seed : BitVec 128) (l tree lf c : Nat) : ∀ n, InChain (cval h seed l tree lf c n) :=
  run_in h (row l) (Scheme.Fold.address tree lf) (startOf l (coef h seed l tree) lf)
    (fun j => start_in _ _ _ j) _ c

structure Emitted (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (o : LayerOut) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  length : o.chains.length = htL l
  inside : ∀ x ∈ o.chains, InChain x
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = (authPath l (p.leafAt l) q).1
  nonce : o.nonce = (authPath l (p.leafAt l) q).2
  top : l ≠ 3 → o.top = nodesOf q

theorem emit_of_made {h : Hash} {seed : BitVec 128} {p : HTPos}
    {l : Nat} {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT}
    (m : Made h seed p l msg o ds q) : Emitted h seed p l o q := by
  refine ⟨m.ctr, by rw [m.chains,opened,List.length_map,List.length_range],?_,
    m.pair,m.path,m.nonce,m.top⟩
  intro x hx
  rw [m.chains] at hx
  obtain ⟨c,-,rfl⟩ := List.mem_map.mp hx
  exact cval_in h seed _ _ _ _ _

section
variable {h : Hash} {seed : BitVec 128} {gd : Item} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {w : Nat → VT × VT} (hm : ∀ l < 4, Emitted h seed gd.pos l (o l) (w l))
include hm

theorem path_len {l : Nat} (hl : l < 4) : (o l).path.length = lvls l (gd.pos.leafAt l) + 2 := by
  rw [(hm l hl).path]; exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).1
theorem path_in {l : Nat} (hl : l < 4) : ∀ x ∈ (o l).path, InMerkle x := by
  intro x hx
  rw [(hm l hl).path] at hx
  exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.2.1 x hx
/-- The sibling leaf at the head of the path is in the leaf range of its layer. -/
theorem path_head_in {l : Nat} (hl : l < 4) : InLeaf l ((o l).path.getD 0 0) := by
  exact inLeaf_of_single rfl (getD_in (by decide) (path_in hm hl) _)

theorem blk_len {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := path_len hm hl
  unfold blk layLen
  rw [lvls_len]
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]; omega
  · rw [List.length_drop, e]; omega
theorem blk_getD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blk_len hm hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD]

include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath_spec h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath_spec h hf).1]; exact hj)

omit hf in
theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
omit hf in
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hm]; exact getD_in (by decide) (path_in hm (by decide)) _

omit hm in
theorem edges_len : f.edges.length = 46 := by
  obtain ⟨a,b,c,_,_,_,he⟩ := (fpath_spec h hf).2.2.2.1
  rw [he, List.length_append, rounds_length h seed gd 15 le_rfl]; rfl

theorem chain_lay {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have hlen : ∀ l < 4, (o l).chains.length = htL l := fun l hl => (hm l hl).length
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL (edges_len hf) (fun _ _ => rfl) hlen hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

theorem sib_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) (cur : Node) (ha : agree (layMod l (gd.pos.leafAt l) (j + 1)) cur ((o l).path.getD (j + 1) 0) = true) :
    sibAt gd.pos (mkSig r gd.pos f o) (laySlot gd.pos l + j) cur = (o l).path.getD (j + 1) 0 := by
  rw [← slotMod_lay gd.pos hl hj, ← sent_lay hf hm hl hj] at ha
  rw [← sent_lay hf hm hl hj]
  exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (slot_lt _ hl hj) cur ha

theorem out_sent (pkSum : Nat) {l : Nat} (hl : l < 4) : Sent gd.pos (mkSig r gd.pos f o) pkSum (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1 / PK_R) l (o l) where
  ctr := by rw [dif_pos hl]; rfl
  non := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact if_pos hl
  rem := by unfold ParsedSig.carried; rw [dif_pos hl]; rfl
  chain := fun c hc => chain_lay r hf hm hl hc
  sib := fun j hj cur ha hsum => by
    unfold sibOf
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb : layMod 3 (gd.pos.leafAt 3) (lvls 3 (gd.pos.leafAt 3) + 1) = mMod 3 1 := by
        have e1 := lvls_len 3 (gd.pos.leafAt 3)
        have e2 : pathLen 3 (gd.pos.leafAt 3) = lvls 3 (gd.pos.leafAt 3) + 2 := by omega
        have e3 : 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by have := Bind2.shallow_lt 3 (gd.pos.leafAt 3); unfold pathLen; rw [show htHeight 3 = 9 from rfl]; omega
        unfold layMod; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
      rw [hb] at ha
      rw [top_last hm]; exact topJoin_fwd ha (hsum rfl rfl)
    · have hlt : j < layLen gd.pos l := by
        unfold layLen; rw [lvls_len]; split_ifs <;> omega
      exact sib_lay r hf hm hl hlt cur ha

omit hm in
theorem out_fts : evalWithAnswerFn h (verifyM books gd (mkSig r gd.pos f o)) = f.top := by
  refine (fpath_spec h hf).2.2.2.2 _ ?_ rfl (fun i hi => ?_) (fun j hj cur ha => ?_)
  · unfold ParsedSig.non; rw [dif_pos (by decide)]; rfl
  · have hn : i < N_CHAINS := hi.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold mkSig
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ (by rw [edges_len hf]; exact hi)
  · rw [← slotMod_fts _ hj, ← sent_fts (o := o) hf hj] at ha
    rw [← sent_fts (o := o) hf hj]
    exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (fts_lt _ hj) cur ha

theorem out_encodable (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f o) := by
  have hR := rounds_in h seed gd 15 le_rfl []
  refine ⟨fun l => (hm l.val l.isLt).ctr, fun t => ?_, authTop_rem (top_in hm), fun l => ?_, ?_, fun i => ?_, fun j => ?_, hr⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · rw [(hm _ ht).nonce]; exact (path_fwd h ht (leafAt_lt _ _ ht) (hm _ ht).pair).2.1
    · rw [show t.val = 4 by omega]; exact (fpath_spec h hf).2.1
  · exact auth0_rem l.isLt (path_head_in hm l.isLt)
  · change InStep1 f.guard; rw [hf.guard]; exact hR.1
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l < 4, ∀ x ∈ (o l).chains, InChain x := fun l hl => (hm l hl).inside
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨a,b,c,ha,hb,hc,he⟩ := (fpath_spec h hf).2.2.2.1
      rw [he] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | hx
      · exact ha
      · exact hb
      · exact hc
      · exact hR.2 x hx
    · exact hc 0 (by decide) x hx
    · exact hc 1 (by decide) x hx
    · exact hc 2 (by decide) x hx
    · exact hc 3 (by decide) x hx
  · have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
      unfold blk at hx
      split_ifs at hx with h3
      · exact path_in hm (l := 3) (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
      · exact path_in hm hl x (List.mem_of_mem_drop hx)
    have : InMerkle ((sentNodes f o).getD (slotBack gd.pos j.val) 0) := getD_in (by decide) (fun x hx => by
      rw [sent_eq] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (fpath_spec h hf).2.2.1 x hx
      · exact hb 0 (by decide) x hx
      · exact hb 1 (by decide) x hx
      · exact hb 2 (by decide) x hx
      · exact hb 3 (by decide) x hx) _
    exact Bind2.highOf_lt gd.pos (sentNodes f o) j this

end

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open Corr (pad_fwd)

attribute [local irreducible] read authTopJoin decodeSig wireHMsg verifyLayerM verifyM padOK

/-- A signed parsed record, independent of the selected byte representation. -/
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : Item) (r : MRVal) (sig : ParsedSig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = mkSig r gd.pos f o

theorem verify_run {h : Hash} {pk pk' : PublicKey} {msg : Message} {sg : ParsedSig} {r : MRVal} {gd : Item} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey} (h2 : sg.r = r) (h3 : read (h (wireHMsg (widen r) msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c = some t) (hp : padOK gd.pos sg = true) (h5 : evalWithAnswerFn h (verifyM books gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 0 m0) = some (m1, a0)) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 2 m2) = some (m3, a2)) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyParsedM pk msg sg) = (pk' == pk) := by

  subst h2
  unfold verifyParsedM
  generalize wireHMsg = query, read = digest, authTopJoin = join, padOK = pad,
    books = B, pkUnpackSum pk = ps at *
  as_aux_lemma =>
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3]
    dsimp only
    rw [h4]
    dsimp only
    rw [hp, Bool.not_true, if_neg Bool.false_ne_true, evalWithAnswerFn_bind,
      h5, evalWithAnswerFn_bind]
    have hl : evalWithAnswerFn h (layersM gd.pos sg ps t 3 0 m0) = some pk' := by
      simp only [layersM, Nat.reduceAdd, evalWithAnswerFn_bind,
        l0, l1, l2, l3, evalWithAnswerFn_pure]
    rw [hl, evalWithAnswerFn_pure]

theorem out_top (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).authTopRem = (authTopStrip ((o 3).path.getLastD 0)).1 := by rw [mkSig]

/-- The leaf, chain and path hypotheses suffice before a parser is chosen. -/
theorem verify_parsed {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
    (msg : Message) (r : MRVal) (gd : Item) (sg : ParsedSig) (hr : r.toNat < SALT_P)
    (hd : read (h (wireHMsg (widen r) msg)) =
      some (gd, (authTopStrip ((authPath 3 gd.pos.lf3.val q3).1.getLastD 0)).2))
    (hs : Signed h seed q3 gd r sg) :
    Encodable sg ∧ evalWithAnswerFn h (verifyParsedM (evalWithAnswerFn h (pkChainM (nodesOf q3))) msg sg) = true := by
  obtain ⟨f, q, o, m, ds, w, hf, hm, hw, e0, e1, e2, e3, rfl⟩ := hs
  have he := fun l hl => emit_of_made (hm l hl)
  refine ⟨out_encodable r hf he hr, ?_⟩
  let pk := evalWithAnswerFn h (pkChainM (nodesOf q3))
  have hl := fun l hl => layer_fwd h hl (hm l hl) (out_sent r hf he (pkUnpackSum pk) hl) (by
    rintro rfl
    rw [hw, show pkUnpackSum pk = _ from pkChainM_sum h (nodesOf q3), Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
    rfl)
  have l0 := hl 0 (by decide); have l1 := hl 1 (by decide); have l2 := hl 2 (by decide); have l3 := hl 3 (by decide)
  rw [if_neg (by decide), ← (hm 0 (by decide)).top (by decide), e0] at l0
  rw [if_neg (by decide), ← (hm 1 (by decide)).top (by decide), e1] at l1
  rw [if_neg (by decide), ← (hm 2 (by decide)).top (by decide), e2] at l2
  rw [if_pos rfl, hw, e3] at l3
  have ht : (authPath 3 gd.pos.lf3.val q3).1.getLastD 0 = (o 3).path.getLastD 0 := by
    rw [(hm 3 (by decide)).path, hw]
    rfl
  rw [ht] at hd

  rw [verify_run (sg := mkSig r gd.pos f o) rfl hd
      (by rw [out_top]; exact authTop_join (top_in he))
      (pad_fwd (out_stream r gd.pos f o)) (out_fts (o := o) r hf) l0 l1 l2 l3]
  exact beq_self_eq_true _

/-- Apply parser correctness only to the record produced by the signer. -/
theorem verify_signed {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
    (msg : Message) (r : MRVal) (gd : Item) (sg : ParsedSig) (hr : r.toNat < SALT_P)
    (hd : read (h (wireHMsg (widen r) msg)) =
      some (gd, (authTopStrip ((authPath 3 gd.pos.lf3.val q3).1.getLastD 0)).2))
    (hs : Signed h seed q3 gd r sg) (sig : Sig)
    (parse : Encodable sg → decodeSig sig = some sg) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (pkChainM (nodesOf q3))) msg sig) = true := by
  obtain ⟨inside, accepted⟩ := verify_parsed msg r gd sg hr hd hs
  rw [verifyIdeal_eq, parse inside]
  exact accepted

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum PrefixCache
  Selected Active accU upCtx Top signTopM)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)
open Corr (Wins WordAt parent parent_keep same_parent)

attribute [local irreducible] decodeHWotsTarget wireHWots evalWithAnswerFn fullU

def signTreeM (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    OracleComp HashSpec (Option (Selected × Active × PrefixCache)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  match c.wins.lookup (l, tree) with
  | some win =>
    let co ← coefsM seed l tree
    let lv ← htLeafM l tree lf co true
    pure (some (win, lv.2, c))
  | none =>
    let lv ← htLeavesM seed l tree (some lf)
    let cr := (auth0Strip (l + 1) up).2
    let ctx := upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))
    let t ← fullU ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
    match t with
    | none => pure none
    | some q =>
      let a ← hQuery (ctx.ask (htHeight l) 0 0 q.1.val q.2.val)
      let win : Selected := ⟨q, (decodeHWotsTarget (l + 1) cr a).getD []⟩
      pure (some (win, lv.2, { c with wins := ((l,tree), win) :: c.wins }))

def GoodWin (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (w : Selected) : Prop :=
  PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) w.pair

/-- Every stored pair has a valid word tied to the parent actually in the cache. -/
def CacheOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (ws : Wins) : Prop :=
  ∀ (p : HTPos) (l : Nat), l < 3 → ∀ w, ws.lookup (l,htTree l p.nat) = some w →
    GoodWin h seed p l w ∧ ∃ up, parent q3 ws p (l+1) = some up ∧ WordAt h p (l+1) up (nodesOf w.pair) 0 w.word

theorem cache_add {h : Hash} {seed : BitVec 128} {q3 up : VT × VT} {ws : Wins} {l : Nat}
    {p : HTPos} {w : Selected} (hc : CacheOK h seed q3 ws) (hl : l < 3)
    (miss : ws.lookup (l,htTree l p.nat) = none) (hp : parent q3 ws p (l+1) = some up)
    (g : GoodWin h seed p l w) (hw : WordAt h p (l+1) up (nodesOf w.pair) 0 w.word) :
    CacheOK h seed q3 (((l,htTree l p.nat),w)::ws) := by
  intro r j hj v hv
  rw [List.lookup_cons] at hv
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false =>
    rw [he] at hv
    obtain ⟨g',u,hu,hw'⟩ := hc r j hj v hv
    exact ⟨g',u,parent_keep miss w hu,hw'⟩
  | true =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    obtain ⟨et',ef⟩ := same_parent hj et
    refine ⟨?_,up,parent_keep miss w ?_,hw.lim,hw.rule,?_⟩
    · unfold GoodWin; rw [et]; exact g
    · unfold parent; rw [et']; exact hp
    · unfold sibling; rw [et',ef]; exact hw.dec

theorem signTreeM_made {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
    (p : HTPos) {l : Nat} (hl : l < 3) {c c' : PrefixCache} (hc : CacheOK h seed q3 c.wins)
    {up : VT × VT} (hp : parent q3 c.wins p (l+1) = some up) {w : Selected} {a : Active}
    (e : evalWithAnswerFn h (signTreeM seed p l (sibling p (l+1) up) c) = some (w,a,c')) :
    CacheOK h seed q3 c'.wins ∧ parent q3 c'.wins p l = some w.pair ∧ GoodWin h seed p l w ∧
      WordAt h p (l+1) up (nodesOf w.pair) 0 w.word ∧ a = activeAt h seed l (htTree l p.nat) (p.leafAt l) := by
  have hl4 : l < 4 := by omega
  rw [signTreeM] at e
  dsimp only at e
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, ← coef, eval_leaf, evalWithAnswerFn_pure] at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e) |>.imp_right Prod.mk.inj
    obtain ⟨g,u,hu,hw⟩ := hc p l hl v hit
    rw [hp] at hu
    cases hu
    exact ⟨hc,by rw [parent, if_neg hl.ne, hit]; rfl,g,hw,rfl⟩
  | none =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, eval_leaves h seed hl4 _ _ (by rintro i ⟨⟩; exact leafAt_lt p l hl4),
      evalWithAnswerFn_bind] at e
    dsimp only at e
    generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
    rcases s with _ | q
    · rw [evalWithAnswerFn_pure] at e; cases e
    obtain ⟨g,hw⟩ := Corr.offer_good h _ _ (htHeight l) (by interval_cases l <;> decide) p (l := l+1) (by omega) up q hq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at e
    rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    refine ⟨cache_add hc hl hit hp g ?_, ?_, g, ?_, rfl⟩
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw
    · simp [parent, hl.ne]
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw

/-- An ordinary parent word only occurs above layer zero. -/
theorem open_upper {h : Hash} {seed : BitVec 128} {p : HTPos} {l : Nat}
    (hl : l ≠ 0) {w : Selected} {a : Active}
    {ds : List Nat} {msg : Node × Node} (g : GoodWin h seed p l w)
    (ha : a = activeAt h seed l (htTree l p.nat) (p.leafAt l)) (hw : WordAt h p l w.pair msg 0 ds) :
    Made h seed p l msg (openLayer p l w a ds) ds w.pair := by
  subst a
  refine ⟨hw.lim,?_,?_,eval_openLayer h seed p l w ds,g,rfl,rfl,fun _ => rfl⟩
  · rw [FoldOK,row,if_neg hl]
    exact hw.rule
  · rw [decodeHWots_tail hl]
    exact hw.dec

theorem open_zero {h : Hash} {seed : BitVec 128} {p : HTPos} {w : Selected} {a : Active}
    {ds : List Nat} {msg : Node × Node} (g : GoodWin h seed p 0 w)
    (ha : a = activeAt h seed 0 (htTree 0 p.nat) (p.leafAt 0))
    (hw : carried (h (parentAsk p msg)) (auth0Strip 0 (sibling p 0 w.pair)).2 ds) :
    Made h seed p 0 msg (openLayer p 0 w a ds) ds w.pair := by
  subst a
  exact ⟨show 0 < htMaxCtr 0 from by decide,hw.2,hw.1,eval_openLayer h seed p 0 w ds,g,rfl,rfl,fun _ => rfl⟩

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff LayerOut FtsOut sibling
  htCtx htShape authPath nodesOf sentNodes pkChainM pkChainM_sum PrefixCache
  Selected Active accU upCtx Top signTopM)
open Corr (cache3 signTopM_made)

def signAttemptM (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : Item) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ ParsedSig) := do
  let p := gd.pos
  if c.failed p then return .inl c
  let some (w2, a2, c2) ← signTreeM seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1, a1, c1) ← signTreeM seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0, a0, c0) ← signTreeM seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  let some (f, d0) ← tryFts seed gd (sibling p 0 w0.pair)
    | return .inl (c0.mark p 0)
  let o3 ← signTopM seed t3 p w2.word
  let os := [openLayer p 0 w0 a0 d0, openLayer p 1 w1 a1 w0.word, openLayer p 2 w2 a2 w1.word, o3]
  return .inr (mkSig r p f fun l => os.getD l o3)

def AttemptOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : Item) (r : MRVal) :
    PrefixCache ⊕ ParsedSig → Prop
  | .inl c => CacheOK h seed q3 c.wins
  | .inr sig => Signed h seed q3 gd r sig

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

attribute [local irreducible] signTreeM tryFts signTopM openLayer in
set_option maxHeartbeats 1600000 in
theorem attempt_signed (r : MRVal) (gd : Item) (c : PrefixCache) (hc : CacheOK h seed q3 c.wins) :
    AttemptOK h seed q3 gd r (evalWithAnswerFn h (signAttemptM seed ⟨q3, cache3 h seed⟩ r gd c)) := by
  unfold signAttemptM
  dsimp only
  split
  · rw [evalWithAnswerFn_pure]; exact hc
  rw [evalWithAnswerFn_bind]
  rcases e2 : evalWithAnswerFn h (signTreeM seed gd.pos 2 (sibling gd.pos 3 q3) c) with _ | ⟨w2,a2,c2⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc
  obtain ⟨hc2,hp2,g2,hw3,ha2⟩ := signTreeM_made gd.pos (l := 2) (by decide) hc (up := q3) rfl e2
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e1 : evalWithAnswerFn h (signTreeM seed gd.pos 1 (sibling gd.pos 2 w2.pair) c2) with _ | ⟨w1,a1,c1⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc2
  obtain ⟨hc1,hp1,g1,hw2,ha1⟩ := signTreeM_made gd.pos (l := 1) (by decide) hc2 hp2 e1
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e0 : evalWithAnswerFn h (signTreeM seed gd.pos 0 (sibling gd.pos 1 w1.pair) c1) with _ | ⟨w0,a0,c0⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc1
  obtain ⟨hc0,_,g0,hw1,ha0⟩ := signTreeM_made gd.pos (l := 0) (by decide) hc1 hp1 e0
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases ef : evalWithAnswerFn h (tryFts seed gd (sibling gd.pos 0 w0.pair)) with _ | ⟨f,d0⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc0
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, AttemptOK]
  obtain ⟨⟨q,hq⟩,hw0⟩ := tryFts_made h seed gd (sibling gd.pos 0 w0.pair) ef
  let o3 := evalWithAnswerFn h (signTopM seed ⟨q3, cache3 h seed⟩ gd.pos w2.word)
  let os := [openLayer gd.pos 0 w0 a0 d0, openLayer gd.pos 1 w1 a1 w0.word, openLayer gd.pos 2 w2 a2 w1.word, o3]
  refine ⟨f,q,fun l => os.getD l o3,fun l => [f.top,nodesOf w0.pair,nodesOf w1.pair,nodesOf w2.pair].getD l 0,
    fun l => [d0,w0.word,w1.word,w2.word].getD l [],fun l => [w0.pair,w1.pair,w2.pair,q3].getD l q3,
    hq,fun l hl => ?_,rfl,rfl,?_,?_,?_,rfl⟩
  · interval_cases l
    · exact open_zero g0 ha0 hw0
    · exact open_upper (l := 1) (by decide) g1 ha1 hw1
    · exact open_upper (l := 2) (by decide) g2 ha2 hw2
    · exact made_upper h (l := 3) (by decide) (by decide) (signTopM_made h seed gd.pos q3 h3 hw3)
  all_goals unfold os openLayer; rfl

end

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from SkelScheme and SkelCorrect
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open ShrincsGolfCandidate.S2769.Scheme (PrefixCache Top topSib TreeOut htTreeM htCtx htShape
  keygenIdeal)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)
open Corr (cache3 eval_sparse_tree eval_tree keygen_eq)

def signLoopM (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : SaltSeed) :
    Nat → Nat → Nat → PrefixCache → OracleComp HashSpec (Option ParsedSig)
  | 0, _, _, _ => pure none
  | fuel + 1, trial, rej, c => do
      let ans ← hQuery (wireHMsg (widen (saltAt r0 trial)) msg)
      match target (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopM seed msg t3 r0 fuel (trial + 1) rej c
      | some gd =>
          if c.banned gd.pos then signLoopM seed msg t3 r0 fuel (trial + 1) rej c
          else match ← signAttemptM seed t3 (saltAt r0 trial) gd c with
            | .inr sig => pure (some sig)
            | .inl c' =>
                if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg t3 r0 fuel (trial + 1) (rej + 1) c'

def signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option ParsedSig) := do
  let tc ← Scheme.Sparse.treeM searchM (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopM (skSeedOf sk) msg ⟨p, tc.2⟩ (saltSeed a) fuel 0 0 {}

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option ParsedSig) := signWithFuel M_FTS sk msg

attribute [local irreducible] read target authTopStrip wireHMsg signAttemptM

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
  (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

theorem loop_signed (msg : Message) (r0 : SaltSeed) (sig : ParsedSig) : ∀ fuel trial rej c, CacheOK h seed q3 c.wins →
    evalWithAnswerFn h (signLoopM seed msg ⟨q3, cache3 h seed⟩ r0 fuel trial rej c) = some sig →
    ∃ r : MRVal, ∃ gd, r.toNat < SALT_P ∧ read (h (wireHMsg (widen r) msg)) = some (gd, (authTopStrip (topSib ⟨q3, cache3 h seed⟩ gd.pos.lf3.val)).2) ∧ Signed h seed q3 gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej c hc e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej c hc e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : target (fun lf3 => (authTopStrip (topSib ⟨q3, cache3 h seed⟩ lf3)).2) (h (wireHMsg (widen (saltAt r0 trial)) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ hc e
    rw [hd] at e
    dsimp only at e
    by_cases hb : c.banned gd.pos = true
    · rw [if_pos hb] at e; exact ih _ _ _ hc e
    rw [if_neg hb, evalWithAnswerFn_bind] at e
    have hs := attempt_signed h3 (saltAt r0 trial) gd c hc
    generalize evalWithAnswerFn h (signAttemptM _ _ _ _ _) = res at hs e
    rcases res with c' | s
    · dsimp only at e
      split_ifs at e
      · rw [evalWithAnswerFn_pure] at e; cases e
      · exact ih _ _ _ hs e
    · dsimp only at e
      rw [evalWithAnswerFn_pure, Option.some.injEq] at e
      subst s
      exact ⟨_,gd,saltAt_lt r0 trial,(target_spec _ _ _).mp hd,hs⟩

end

private theorem same_top (h : Hash) (seed : BitVec 128) :
    nodesL h seed 3 0 = Corr.nodesL h seed 3 0 := rfl

section
attribute [local irreducible] htShape searchM signLoopM htTreeM Corr.nodesL nodesL verifyParsedM

theorem sign_inv {h : Hash} {sk : SecretKey} {t : TreeOut} {msg : Message} {sig : ParsedSig} {fuel : Nat} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    ∃ q3 r0, t.top = some q3 ∧ evalWithAnswerFn h (signLoopM (skSeedOf sk) msg ⟨q3, cache3 h (skSeedOf sk)⟩ r0 fuel 0 0 {}) = some sig := by
  unfold signWithFuel at hs
  rw [evalWithAnswerFn_bind, eval_sparse_tree, ht] at hs
  obtain ⟨_ | q3⟩ := t
  · dsimp only at hs; rw [evalWithAnswerFn_pure] at hs; cases hs
  · dsimp only at hs; rw [evalWithAnswerFn_bind] at hs; exact ⟨q3, _, rfl, hs⟩

theorem verify_fuel (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : ParsedSig)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    Encodable sig ∧ evalWithAnswerFn h (verifyParsedM (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ht := eval_tree h (skSeedOf sk) (l := 3) (by decide) 0
  obtain ⟨q3, r0, hq, hs⟩ := sign_inv ht hs
  rw [keygen_eq ht hq]
  have hempty : CacheOK h (skSeedOf sk) q3 [] := by intro p l hl w e; cases e
  have top : PairGood h (htCtx 3 0 (nodesL h (skSeedOf sk) 3 0)) (htShape 3) (htHeight 3) q3 := by
    rw [same_top]
    exact Signer.search2M_good h _ _ _ _ hq
  obtain ⟨r, gd, hr, hd, hsig⟩ := loop_signed top msg r0 sig fuel 0 0 {} hempty hs

  exact verify_parsed msg r gd sig hr hd hsig

end

theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : ParsedSig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    Encodable sig ∧ evalWithAnswerFn h (verifyParsedM (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  verify_fuel M_FTS h sk msg sig hs

section
variable {α : Type} (encode : ParsedSig → α) (parse : α → Option ParsedSig)

def signEncoded (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option α) :=
  Option.map encode <$> signIdeal sk msg

def verifyEncoded (pk : PublicKey) (msg : Message) (sig : α) : OracleComp HashSpec Bool :=
  match parse sig with
  | none => pure false
  | some sg => verifyParsedM pk msg sg

/-- Only the round trip of valid records depends on the wire representation. -/
theorem verify_encoded (roundtrip : ∀ sg, Encodable sg → parse (encode sg) = some sg)
    (h : Hash) (sk : SecretKey) (msg : Message) (sig : α)
    (hs : evalWithAnswerFn h (signEncoded encode sk msg) = some sig) :
    evalWithAnswerFn h (verifyEncoded parse (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  rw [signEncoded, evalWithAnswerFn_map] at hs
  obtain ⟨sg, good, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨inside, accepted⟩ := verify_sign h sk msg sg good
  rw [verifyEncoded,roundtrip sg inside]
  exact accepted

end

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

-- Adapted 2026-12-18 by Kasimir from BudGen in Sikloon-btc PR 1008,
-- 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester PR
-- 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Scheme (PrefixCache Top keygenIdeal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private theorem sameStrip : ShrincsGolfCandidate.S2769.authTopStrip = authTopStrip := rfl
private theorem sameRecord : Scheme.mkSig = mkSig := rfl

theorem pairedTree_self (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    pairedTreeS (askU fullU) seed p l up c = signTreeM seed p l up c := by
  unfold pairedTreeS signTreeM
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat)
  case some => rfl
  simp only [pairedTreeU, askU, bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  cases t <;> simp only [bind_assoc, pure_bind]

def encodeResult : PrefixCache ⊕ ParsedSig → PrefixCache ⊕ Sig
  | .inl c => .inl c
  | .inr sg => .inr (encodeSig sg)

attribute [local irreducible] tryFts signTreeM encodeSig

theorem pairedAttempt_self (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : Item) (c : PrefixCache) :
    pairedAttempt searchM (askU fullU) seed t3 r gd c =
      (signAttemptM seed t3 r gd c >>= pure ∘ encodeResult) := by
  simp only [pairedAttempt,signAttemptM,pairedTree_self,pairedOffer_self,sameRecord]
  split
  · simp only [pure_bind,Function.comp_apply,encodeResult]
  rw [bind_assoc]
  refine bind_congr ?_
  rintro (_ | ⟨w2,a2,c2⟩)
  · simp only [pure_bind,Function.comp_apply,encodeResult]
  rw [bind_assoc]
  refine bind_congr ?_
  rintro (_ | ⟨w1,a1,c1⟩)
  · simp only [pure_bind,Function.comp_apply,encodeResult]
  rw [bind_assoc]
  refine bind_congr ?_
  rintro (_ | ⟨w0,a0,c0⟩)
  · simp only [pure_bind,Function.comp_apply,encodeResult]
  rw [bind_assoc]
  refine bind_congr ?_
  rintro (_ | ⟨f,d0⟩)
  · simp only [pure_bind,Function.comp_apply,encodeResult]
  rw [bind_assoc]
  refine bind_congr fun o => ?_
  simp only [pure_bind,Function.comp_apply,encodeResult]

attribute [local irreducible] target signAttemptM

theorem pairedLoop_self (seed : BitVec 128) (msg : Message) (t3 : Top) (r : SaltSeed) :
    ∀ fuel trial rej c, pairedLoop searchM (askU fullU) seed msg t3 r fuel trial rej c =
      (signLoopM seed msg t3 r fuel trial rej c >>= pure ∘ Option.map encodeSig)
  | 0, _, _, _ => by simp only [pairedLoop, signLoopM, pure_bind, Function.comp_apply, Option.map_none]
  | fuel+1, trial, rej, c => by
    rw [pairedLoop,signLoopM,sameStrip,bind_assoc]
    refine bind_congr fun ans => ?_
    have ih := pairedLoop_self seed msg t3 r fuel
    cases target (fun lf3 => (authTopStrip (Scheme.topSib t3 lf3)).2) ans
    · exact ih _ _ _
    rename_i gd
    by_cases b : c.banned gd.pos = true
    · simp only [if_pos b]; exact ih _ _ _
    simp only [if_neg b]
    rw [pairedAttempt_self,bind_assoc,bind_assoc]
    refine bind_congr ?_
    rintro (c' | sig)
    · simp only [Function.comp_apply,encodeResult,pure_bind]
      by_cases over : rej + 1 > REJ_CAP
      · simp only [if_pos over,pure_bind,Function.comp_apply,Option.map_none]
      simp only [if_neg over]
      exact ih _ _ _
    · simp only [Function.comp_apply,encodeResult,pure_bind,Option.map_some]

theorem pairedIdeal_self (sk : SecretKey) (msg : Message) :
    pairedIdeal searchM (askU fullU) sk msg = signEncoded encodeSig sk msg := by
  rw [pairedIdeal,pairedFuel,signEncoded,signIdeal,signWithFuel,map_eq_bind_pure_comp,bind_assoc]
  refine bind_congr fun tc => ?_
  dsimp only
  cases tc.1.top
  · simp only [pure_bind,Function.comp_apply,Option.map_none]
  rw [bind_assoc]
  exact bind_congr fun _ => pairedLoop_self _ _ _ _ _ _ _ _

theorem pairedIdeal_correct (roundtrip : ∀ sg, Encodable sg → decodeSig (encodeSig sg) = some sg)
    (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (pairedIdeal searchM (askU fullU) sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  rw [pairedIdeal_self] at hs
  rw [verifyIdeal_eq]
  exact verify_encoded encodeSig decodeSig roundtrip h sk msg sig hs

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow

namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Bud

theorem wire_roundtrip (sg : ParsedSig) (h : Encodable sg) :
    decodeSig (encodeSig sg) = some sg := Bind2.decode_encode h

theorem reference_correct (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (pairedIdeal searchM (askU fullU) sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (Scheme.keygenIdeal sk)) msg sig) = true :=
  pairedIdeal_correct wire_roundtrip h sk msg sig hs

end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
