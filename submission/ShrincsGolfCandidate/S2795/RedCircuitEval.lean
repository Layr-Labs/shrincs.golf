import ShrincsGolfCandidate.S2795.RedFrame

/-!
# The circuit is the scheme: hypertree (`RedCircuitEval.lean`)

`circuitOf h gs st` runs the circuit under the hash `h` from any guard starts `gs` and chain starts `st`; it is the only assignment with
these starts that `h` agrees with. `eval_htTreeM` and `eval_keygenIdeal` show that the scheme computes exactly its nodes.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Running the circuit -/

/-- Last answer of site `s` under `h`, from the starts `sd`. -/
def siteAns (h : Hash) (sd : Seed → Node) (s : Site) : BitVec 256 :=
  repVal h (siteRepQuery s) (siteExtra s) (h (siteQuery s ((parents s).attach.map fun u => match hu : u.1 with
    | .inl x => sd x
    | .inr t =>
      have : labelDepth (.inr t) < labelDepth (.inr s) := labelDepth_parent_lt s (hu ▸ u.2)
      siteRed t (siteAns h sd t))))
termination_by labelDepth (.inr s)

/-- Values of the seeds. -/
def seedVal (gs : GuardSeed → BitVec 128) (st : ChainSeed → Node) : Seed → Node
  | .inl g => seedNode (gs g)
  | .inr c => st c

/-- **Value of the whole circuit** under `h`, from the starts `gs` and `st`. -/
def circuitOf (h : Hash) (gs : GuardSeed → BitVec 128) (st : ChainSeed → Node) : CircuitVals where
  gs := gs
  st := st
  av := siteAns h (seedVal gs st)
  mv x := repVal h (siteRepQuery x.1) x.2 (h (canonicalQuery ⟨gs, st, siteAns h (seedVal gs st), fun _ => 0⟩ x.1))

theorem siteAns_eq (h : Hash) (v : CircuitVals) (hv : v.av = siteAns h (seedVal v.gs v.st)) (s : Site) :
    v.av s = repVal h (siteRepQuery s) (siteExtra s) (h (canonicalQuery v s)) := by
  rw [hv, siteAns, canonicalQuery, ← List.attach_map_val (l := parents s)]
  congr 4
  funext u
  obtain ⟨u, hu⟩ := u
  rcases u with (g | c) | t
  · rfl
  · rfl
  · simp only [Function.comp, labelNode, hv]

theorem circuitOf_agrees (h : Hash) (gs : GuardSeed → BitVec 128) (st : ChainSeed → Node) : SiteAgrees h (circuitOf h gs st) := by
  have key : ∀ s i, i ≤ siteExtra s → callAns (circuitOf h gs st) s i = repVal h (siteRepQuery s) i (h (canonicalQuery (circuitOf h gs st) s)) := by
    intro s i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [callAns_last]; exact siteAns_eq h _ rfl s
    · rw [callAns_of_lt _ hi]; rfl
  exact ⟨fun s => (key s 0 (Nat.zero_le _)).symm, fun s i hi => by rw [key s (i + 1) hi, key s i hi.le]; rfl⟩

/-- A hash fixes the circuit, once the starts are given. -/
theorem SiteAgrees.av_eq {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) : v.av = siteAns h (seedVal v.gs v.st) := by
  funext s
  induction s using isInput_wf.induction with
  | _ s ih =>
  rw [← ha.siteVal s, siteAns, canonicalQuery, ← List.attach_map_val (l := parents s)]
  congr 4
  funext u
  obtain ⟨u, hu⟩ := u
  rcases u with (g | c) | t
  · rfl
  · rfl
  · simp only [Function.comp, labelNode, ih t hu]

/-! ### Starts from the PRF, as the scheme makes them today -/

/-- Coefficients of group `g`. -/
def coefsAt (h : Hash) (sk : BitVec 128) (l tree g : Nat) : List Nat :=
  coefsOf (grpCoefs l g) (joinAns ((List.range (grpCalls l g)).map fun c => h (wirePrfHt l tree g c sk)))
def prfStarts (h : Hash) (sk : BitVec 128) (c : ChainSeed) : Node := startOf (coefsAt h sk c.l.val c.tree.val (c.leaf.val / 4)) c.leaf.val c.ci.val
/-- Half `leaf % 2` of answer `leaf / 2`. -/
def prfGuards (h : Hash) (sk : BitVec 128) (g : GuardSeed) : BitVec 128 :=
  (h (wireBgsPrf g.pos.val 14 g.owner.val (g.leaf.val / 2) sk)).extractLsb' (128 * (g.leaf.val % 2)) 128

/-- Circuit of the honest signer with seed `sk`. -/
def honestVals (h : Hash) (sk : BitVec 128) : CircuitVals := circuitOf h (prfGuards h sk) (prfStarts h sk)

/-! ### Lists -/

theorem eval_seqM_range (h : Hash) {α : Type} (f : Nat → OracleComp HashSpec α) (n : Nat) :
    evalWithAnswerFn h (seqM f n 0) = (List.range n).map fun j => evalWithAnswerFn h (f j) := by
  rw [eval_seqM, List.range_eq_range']

theorem getD_map_range {α : Type} (f : Nat → α) (d : α) {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem map_finRange {α : Type} (n : Nat) (f : Nat → α) : (List.finRange n).map (fun c => f c.val) = (List.range n).map f := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-! ### One WOTS+C leaf -/

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_htChainM (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) :
    ∀ n st (hn : st + n ≤ htW l.val - 1),
      evalWithAnswerFn h (htChainM l.val tree.val lf.val ci.val st n (labelNode v (chainLabel l tree lf ci st (by omega)))) =
        labelNode v (chainLabel l tree lf ci (st + n) hn)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    rw [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have e : h (wireF l.val tree.val lf.val ci.val st (labelNode v (chainLabel l tree lf ci st (by omega)))) = v.av (.htF l tree lf ci ⟨st, by omega⟩) :=
      ha.single (s := .htF l tree lf ci ⟨st, by omega⟩) rfl
    rw [e]
    have ih := eval_htChainM l tree lf ci n (st + 1) (by omega)
    simp only [show st + (n + 1) = st + 1 + n by omega]
    exact ih

/-- Chain values that the word `ds` opens. -/
def openedAt (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ds : List Nat) : List Node :=
  (List.finRange (htL l.val)).map fun c => labelNode v (chainLabel l tree lf c (htW l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _))

theorem eval_htLeafM (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (coefs ds : List Nat)
    (hs : ∀ c : Fin (htL l.val), startOf coefs lf.val c.val = v.st ⟨l, tree, lf, c⟩) (hd : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1) :
    evalWithAnswerFn h (htLeafM l.val tree.val lf.val coefs ds) = (labelNode v (.inr (.htLeaf l tree lf)), openedAt v l tree lf ds) := by
  have hc : evalWithAnswerFn h (seqM (fun c => do
      let mid ← htChainM l.val tree.val lf.val c 0 (htW l.val - 1 - ds.getD c 0) (startOf coefs lf.val c)
      let fin ← htChainM l.val tree.val lf.val c (htW l.val - 1 - ds.getD c 0) (ds.getD c 0) mid
      pure (fin, mid)) (htL l.val) 0) = (List.finRange (htL l.val)).map fun c =>
        (labelNode v (chainLabel l tree lf c (htW l.val - 1) le_rfl),
         labelNode v (chainLabel l tree lf c (htW l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _))) := by
    rw [eval_seqM_range, ← map_finRange]
    refine List.map_congr_left fun c _ => ?_
    have hdc := hd c.val c.isLt
    have e1 := eval_htChainM ha l tree lf c (htW l.val - 1 - ds.getD c.val 0) 0 (by omega)
    have e2 := eval_htChainM ha l tree lf c (ds.getD c.val 0) (htW l.val - 1 - ds.getD c.val 0) (by omega)
    simp only [Nat.zero_add] at e1
    simp only [Nat.sub_add_cancel hdc] at e2
    have e0 : startOf coefs lf.val c.val = labelNode v (chainLabel l tree lf c 0 (Nat.zero_le _)) := hs c
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, e0, e1, e2]; rfl
  rw [htLeafM, evalWithAnswerFn_bind, hc, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.map_map, List.map_map]
  have e := ha.single (s := .htLeaf l tree lf) rfl
  have q : canonicalQuery v (.htLeaf l tree lf) = wireWotsLeaf l.val tree.val lf.val
      ((List.finRange (htL l.val)).map fun c => labelNode v (chainLabel l tree lf c (htW l.val - 1) le_rfl)) := by
    unfold canonicalQuery parents; rw [List.map_map]; rfl
  rw [q] at e
  exact Prod.ext (congrArg (merkleNodeOf 0) e) rfl

/-! ### A whole tree -/

/-- Node `i` at height `k`. -/
def htVal (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : Node :=
  if hk : k ≤ htHeight l.val ∧ i < htWidth l.val k then labelNode v (.inr (htNode l tree k i hk.1 hk.2)) else 0
/-- Node of leaf `lf`, deep or shallow. -/
def leafVal (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (lf : Nat) : Node :=
  if hf : lf < htN l.val then labelNode v (.inr (.htLeaf l tree ⟨lf, hf⟩)) else 0
/-- All nodes at height `k`. -/
def htRow (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k : Nat) : List Node := (List.range (htWidth l.val k)).map (htVal v l tree k)

omit ha in
theorem htVal_leaf (l : Fin 4) (tree : TreeN l.val) {lf : Nat} (hf : lf < htN l.val) :
    htVal v l tree (shallow l.val lf) (leafIdx l.val lf) = leafVal v l tree lf := by
  by_cases hd : htDeep l.val ≤ lf
  · have hc : ¬ htDeep l.val / 2 + (lf - htDeep l.val) < htCalls l.val 0 := by change ¬ _ < htDeep l.val / 2; omega
    have hi := leafIdx_lt hf
    rw [show shallow l.val lf = 1 from if_pos hd, show leafIdx l.val lf = htDeep l.val / 2 + (lf - htDeep l.val) from if_pos hd] at hi ⊢
    unfold htVal leafVal
    rw [dif_pos ⟨by have := htHeight_cases l.val; omega, hi⟩, dif_pos hf]
    simp only [htNode, dif_neg hc, Nat.add_sub_cancel_left, Nat.add_sub_cancel' hd]
  · rw [show shallow l.val lf = 0 from if_neg hd, show leafIdx l.val lf = lf from if_neg hd]
    unfold htVal leafVal
    rw [dif_pos ⟨Nat.zero_le _, Nat.lt_of_not_le hd⟩, dif_pos hf]; rfl

theorem eval_htNodeHashM (l : Fin 4) (tree : TreeN l.val) (k : Fin (htHeight l.val)) (i : Fin (htCalls l.val k.val)) :
    evalWithAnswerFn h (htNodeHashM l.val tree.val i.val k.val (htVal v l tree k.val (2 * i.val)) (htVal v l tree k.val (2 * i.val + 1))) =
      v.av (.htH l tree k i) := by
  have hw := htWidth_eq k.isLt; have hi := i.isLt
  rw [htNodeHashM, evalWithAnswerFn_repHashM, ← ha.siteVal]
  unfold htVal
  rw [dif_pos ⟨k.isLt.le, by omega⟩, dif_pos ⟨k.isLt.le, by omega⟩]; rfl

/-- One level of hashing gives the next row; the shallow leaves complete row 1. -/
theorem htRow_succ (l : Fin 4) (tree : TreeN l.val) (k : Nat) (hk : k < htHeight l.val) :
    htRow v l tree (k + 1) = ((List.range (htCalls l.val k)).map fun i => merkleNodeOf (htNodeExtra l.val k)
      (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1))))) ++
      if k = 0 then (List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j) else [] := by
  have hcall : ∀ i, i < htCalls l.val k → htVal v l tree (k + 1) i = merkleNodeOf (htNodeExtra l.val k)
      (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1)))) := by
    intro i hi
    have hw : i < htWidth l.val (k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [htWidth_one]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
      · rwa [htWidth_succ (by omega)]
    rw [eval_htNodeHashM ha l tree ⟨k, hk⟩ ⟨i, hi⟩]
    unfold htVal; rw [dif_pos ⟨hk, hw⟩]; simp only [htNode, dif_pos hi]; rfl
  unfold htRow
  split_ifs with h0
  · subst h0
    rw [htWidth_one, List.range_add, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun i hi => hcall i (List.mem_range.1 hi)
    · refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.1 hj
      rw [← htVal_leaf l tree (by omega : htDeep l.val + j < htN l.val)]
      simp only [Function.comp, shallow, leafIdx, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · rw [List.append_nil, htWidth_succ h0]
    exact List.map_congr_left fun i hi => hcall i (List.mem_range.1 hi)

theorem eval_htLevelsM (l : Fin 4) (tree : TreeN l.val) : ∀ n k, k + n ≤ htHeight l.val →
    evalWithAnswerFn h (htLevelsM l.val tree.val ((List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j))
      n k (htRow v l tree k)) = (List.range' (k + 1) n).map (htRow v l tree)
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    have hlen : (htRow v l tree k).length / 2 = htCalls l.val k := by
      unfold htRow; rw [List.length_map, List.length_range, htWidth_eq (by omega)]; omega
    have hps : evalWithAnswerFn h (seqM (fun i => do
        let ans ← htNodeHashM l.val tree.val i k ((htRow v l tree k).getD (2 * i) 0) ((htRow v l tree k).getD (2 * i + 1) 0)
        pure (merkleNodeOf (htNodeExtra l.val k) ans)) ((htRow v l tree k).length / 2) 0) =
        (List.range (htCalls l.val k)).map fun i => merkleNodeOf (htNodeExtra l.val k)
          (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1)))) := by
      rw [eval_seqM_range, hlen]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi; have hw := htWidth_eq (l := l.val) (k := k) (by omega)
      unfold htRow
      rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega), evalWithAnswerFn_bind]; rfl
    rw [htLevelsM, evalWithAnswerFn_bind, hps]
    have hrow := htRow_succ ha l tree k (by omega)
    have hn : (if k = 0 then ((List.range (htCalls l.val k)).map fun i => merkleNodeOf (htNodeExtra l.val k)
          (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1))))) ++
          (List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j)
        else (List.range (htCalls l.val k)).map fun i => merkleNodeOf (htNodeExtra l.val k)
          (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1))))) =
        htRow v l tree (k + 1) := by
      rw [hrow]; split_ifs
      · rfl
      · rw [List.append_nil]
    simp only [hn]
    rw [evalWithAnswerFn_bind, eval_htLevelsM l tree n (k + 1) (by omega), List.range'_succ]; rfl

omit ha in
theorem eval_coefsM (sk : BitVec 128) (l tree g : Nat) : evalWithAnswerFn h (coefsM sk l tree g) = coefsAt h sk l tree g := by
  rw [coefsM, evalWithAnswerFn_bind, eval_seqM_range]; rfl

/-- Chain starts of one tree are the ones that the scheme derives from the PRF. -/
def TreeStarts (h : Hash) (sk : BitVec 128) (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) : Prop :=
  ∀ lf ci, v.st ⟨l, tree, lf, ci⟩ = prfStarts h sk ⟨l, tree, lf, ci⟩

omit ha in
/-- The groups of a tree hold its leaves in order. -/
theorem groups_flatten : ∀ l < 4, ((List.range (nGrps l)).map fun g => (List.range (grpLeaves l g)).map fun j => 4 * g + j).flatten = List.range (htN l) := by
  decide +kernel

/-- Chain values that `ds` opens at leaf `lf`. -/
def openedVal (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (ds : List Nat) (lf : Nat) : List Node :=
  if hf : lf < htN l.val then openedAt v l tree ⟨lf, hf⟩ ds else []
/-- What `htLeavesM` returns for leaf `lf`; nothing is opened at the leaf that was computed before. -/
def leafOut (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (pre : Option Pre) (ds : List Nat) (lf : Nat) : Node × List Node :=
  (leafVal v l tree lf, if pre.map Pre.lf = some lf then [] else openedVal v l tree ds lf)

/-- A leaf that was computed before is right. -/
def PreOk (h : Hash) (sk : BitVec 128) (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (pre : Option Pre) : Prop :=
  ∀ p, pre = some p → p.coefs = coefsAt h sk l.val tree.val (p.lf / 4) ∧ p.nd = leafVal v l tree p.lf

theorem eval_htLeavesM (sk : BitVec 128) (l : Fin 4) (tree : TreeN l.val) (pre : Option Pre) (ds : List Nat) (hst : TreeStarts h sk v l tree)
    (hd : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1) (hp : PreOk h sk v l tree pre) :
    evalWithAnswerFn h (htLeavesM sk l.val tree.val pre ds) = (List.range (htN l.val)).map (leafOut v l tree pre ds) := by
  have hleaf : ∀ lf (hf : lf < htN l.val), evalWithAnswerFn h (htLeafM l.val tree.val lf (coefsAt h sk l.val tree.val (lf / 4)) ds) =
      (leafVal v l tree lf, openedVal v l tree ds lf) := by
    intro lf hf
    have e := eval_htLeafM ha l tree ⟨lf, hf⟩ (coefsAt h sk l.val tree.val (lf / 4)) ds (fun c => (hst ⟨lf, hf⟩ c).symm) hd
    unfold leafVal openedVal; rw [dif_pos hf, dif_pos hf]; exact e
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure, ← groups_flatten l.val l.isLt, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  have hmap : (List.map (leafOut v l tree pre ds) ∘ fun g => (List.range (grpLeaves l.val g)).map fun j => 4 * g + j) g =
      (List.range (grpLeaves l.val g)).map fun j => leafOut v l tree pre ds (4 * g + j) := List.map_map
  rw [hmap]
  rcases pre with _ | p
  · change evalWithAnswerFn h (coefsM sk l.val tree.val g >>= fun co => seqM (fun j => htLeafM l.val tree.val (4 * g + j) co ds) (grpLeaves l.val g) 0) = _
    rw [evalWithAnswerFn_bind, eval_coefsM, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    unfold grpLeaves at hj
    have e := hleaf (4 * g + j) (by omega)
    rw [show (4 * g + j) / 4 = g by omega] at e
    rw [e]; rfl
  · obtain ⟨h1, h2⟩ := hp p rfl
    have hco : evalWithAnswerFn h (if p.lf / 4 = g then pure p.coefs else coefsM sk l.val tree.val g) = coefsAt h sk l.val tree.val g := by
      split_ifs with hg
      · rw [evalWithAnswerFn_pure, h1, hg]
      · exact eval_coefsM sk _ _ _
    trans evalWithAnswerFn h ((if p.lf / 4 = g then pure p.coefs else coefsM sk l.val tree.val g) >>= fun co =>
      seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l.val tree.val (4 * g + j) co ds) (grpLeaves l.val g) 0)
    · dsimp only; split_ifs <;> rfl
    rw [evalWithAnswerFn_bind, hco, eval_seqM_range]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    unfold grpLeaves at hj
    have e := hleaf (4 * g + j) (by omega)
    rw [show (4 * g + j) / 4 = g by omega] at e
    unfold leafOut
    simp only [Option.map_some, Option.some.injEq]
    split_ifs with hlf
    · rw [evalWithAnswerFn_pure, h2, hlf]
    · exact e

/-- **The scheme builds the circuit's tree**: all rows below the root, and the opened chain values of every leaf. -/
theorem eval_htTreeM (sk : BitVec 128) (l : Fin 4) (tree : TreeN l.val) (pre : Option Pre) (ds : List Nat) (hst : TreeStarts h sk v l tree)
    (hd : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1) (hp : PreOk h sk v l tree pre) :
    evalWithAnswerFn h (htTreeM sk l.val tree.val pre ds) =
      ((List.range (htHeight l.val)).map (htRow v l tree), (List.range (htN l.val)).map fun lf => (leafOut v l tree pre ds lf).2) := by
  have hN := htDeep_le l.val
  have hH := htHeight_cases l.val
  have hfst : ((List.range (htN l.val)).map (leafOut v l tree pre ds)).map Prod.fst = (List.range (htN l.val)).map (leafVal v l tree) := List.map_map
  have hsnd : ((List.range (htN l.val)).map (leafOut v l tree pre ds)).map Prod.snd =
    (List.range (htN l.val)).map fun lf => (leafOut v l tree pre ds lf).2 := List.map_map
  have hsplit : (List.range (htN l.val)).map (leafVal v l tree) = htRow v l tree 0 ++
      (List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hN, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have e := htVal_leaf (v := v) l tree (by omega : i < htN l.val)
    rw [show shallow l.val i = 0 from if_neg (by omega), show leafIdx l.val i = i from if_neg (by omega)] at e
    exact e.symm
  have hlen : (htRow v l tree 0).length = htDeep l.val := by unfold htRow; rw [List.length_map, List.length_range]; rfl
  have htake := List.take_left' (l₂ := (List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j)) hlen
  have hdrop := List.drop_left' (l₂ := (List.range (htN l.val - htDeep l.val)).map fun j => leafVal v l tree (htDeep l.val + j)) hlen
  rw [htTreeM, evalWithAnswerFn_bind, eval_htLeavesM ha sk l tree pre ds hst hd hp]
  simp only [hfst, hsnd, hsplit, htake, hdrop]
  rw [evalWithAnswerFn_bind, eval_htLevelsM ha l tree _ 0 (by omega), evalWithAnswerFn_pure]
  have hr : (List.range (htHeight l.val)) = 0 :: List.range' (0 + 1) (htHeight l.val - 1) := by
    rw [List.range_eq_range']; conv_lhs => rw [show htHeight l.val = htHeight l.val - 1 + 1 by omega, List.range'_succ]
  rw [hr]; rfl

omit ha in
/-- Reading a node of a finished tree. -/
theorem getD_rows (l : Fin 4) (tree : TreeN l.val) {k i : Nat} (hk : k < htHeight l.val) (hi : i < htWidth l.val k) :
    (((List.range (htHeight l.val)).map (htRow v l tree)).getD k []).getD i 0 = htVal v l tree k i := by
  rw [getD_map_range _ _ hk]; exact getD_map_range _ _ hi

omit ha in
theorem htWidth_top (l : Nat) : htWidth l (htHeight l - 1) = 2 := by
  have := htHeight_cases l
  unfold htWidth; rw [if_neg (by omega), show htHeight l - (htHeight l - 1) = 1 by omega]; rfl

omit ha in
theorem topPair_rows (l : Fin 4) (tree : TreeN l.val) : topPair ((List.range (htHeight l.val)).map (htRow v l tree)) l.val =
    (htVal v l tree (htHeight l.val - 1) 0, htVal v l tree (htHeight l.val - 1) 1) := by
  have hH := htHeight_cases l.val
  have hw := htWidth_top l.val
  exact Prod.ext (getD_rows l tree (by omega) (by omega)) (getD_rows l tree (by omega) (by omega))

/-- **The public key is the circuit's top root.** -/
theorem eval_keygenIdeal (sk : SecretKey) (hst : TreeStarts h (skSeedOf sk) v 3 ⟨0, by decide⟩) :
    evalWithAnswerFn h (keygenIdeal sk) = pkRootOf (v.av topRootSite) := by
  have ht := eval_htTreeM ha (skSeedOf sk) 3 ⟨0, by decide⟩ none [] hst (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  have hp := topPair_rows (v := v) 3 ⟨0, by decide⟩
  have hr : evalWithAnswerFn h (htNodeHashM 3 0 0 8 (htVal v 3 ⟨0, by decide⟩ 8 0) (htVal v 3 ⟨0, by decide⟩ 8 1)) = v.av topRootSite :=
    eval_htNodeHashM ha 3 ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩
  have hk : keygenIdeal sk = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun x =>
    htNodeHashM 3 0 0 8 (topPair x.1 (3 : Fin 4).val).1 (topPair x.1 (3 : Fin 4).val).2 >>= fun a => pure (pkRootOf a) := rfl
  rw [hk, evalWithAnswerFn_bind, ht, evalWithAnswerFn_bind, hp]
  exact congrArg pkRootOf hr

end

/-- **For every hash and key, `keygenIdeal` returns the top root of the honest circuit.** -/
theorem keygenIdeal_eq_circuit (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) = pkRootOf ((honestVals h (skSeedOf sk)).av topRootSite) :=
  eval_keygenIdeal (circuitOf_agrees h _ _) sk fun _ _ => rfl

end ShrincsGolfCandidate.S2795.Red
