import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedPkHTree
import ShrincsGolfCandidate.Match.RedPlantOver3
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.BudCode

/-!
# Binding when three counters are not sent (`UnsentBind.lean`)

`extract` of `RedBillDet5.lean`: the proof of package H (`PkH*.lean`) for the searches of `RedPlantUp.lean`. An accepted message call ends the search (`accepted`), so a signed
leaf has one open call with its word. A tree without a pair has no honest inner node: `ndOf` is a value that no hash gives (`never`).

**2,760**: the signer no longer searches a counter in layer 0; its few-time top offers pairs as trees 0 to 2 do (`ftsOfferM`), so every tree but the
top tree hangs below a leaf (`STree.up`). A few-time top may fail, so `AllFound` asks only for the top tree, and a few-time top that is hit has a pair:
its honest values are `BitVec.allOnes 129` where it has none (`tr`, as `ndOf`).
-/

namespace ShrincsGolfCandidate.S2769.Red.UBind

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.PkH
open ShrincsGolfCandidate.S2769.Red.Unsent4 ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs lvls leafIdx_top)
open ShrincsGolfCandidate.S2769.Bind2 (Vals Strike signedAt EOk TopOk lowEnds highEnds honestLayer honestFts honestSig carryOf lvls_len own_lt verify_extract tree_three)
open ShrincsGolfCandidate.S2769.Fold ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Red.PkE (posU_nat hist_nat nat_inj disclosed_edge disclosed_edgeEnd disclosed_guard disclosed_chain htLeaf_nat below_zero
  below_succ edgeEnd_eq htL_pos disclosed_iff discK_end)
open ShrincsGolfCandidate.S2769.Security (covL)
open ShrincsGolfCandidate.S2795 (TAG_H_MSG TAG_CIRCUIT TAG_H_WOTS TAG_PRF)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg queryTag queryTag_wireCircuit queryTag_wireHWots queryTag_wirePrf wireCircuit_inj)
open ShrincsGolfCandidate.S2795.Red (EdgeK GuardK cap_pos roundL_pos prfMsgFrame queryTag_of_prfMsgFrame decodeBy decodeBy_spec decodeBy_eq ReadsFrom searchV searchV_some)

/-! ### An accepted message call -/

/-- An accepted message call has the chosen pair. -/
theorem accepted {ok : List Nat → Bool} (v : CircuitVals) {f : Nat → BitVec 256} {w : WotsLeaf} {j : Nat} {a b : Node} (hq : (callsU ok v f w)[j]? = some (msgQ w a b))
    (ha : accU ok w.l.val 0 (f j) = true) : (pairU ok f w).map nodesOf = some (a, b) := by
  obtain ⟨m, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, hp, u⟩ := full_spec (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) m n tl tr w.sub.height f 0
  have ec : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join m n tl tr) w.sub.height) 0).2 = callsU ok v f w := by unfold callsU; rw [hs]
  have ep : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join m n tl tr) w.sub.height) 0).1 = pairU ok f w := by
    unfold pairU; rw [hs]; exact (sim_full _ _ _ _ _ f 0).1
  rw [ec] at hp
  rw [ep, List.nil_append, List.nil_append] at u
  have hm : (msgQ w a b, f j) ∈ lr f 0 (callsU ok v f w) := List.mem_of_getElem? (i := j) (by rw [lr_get, hq, Option.map_some, Nat.zero_add])
  rcases List.mem_append.1 (hp.mem_iff.1 hm) with h | h
  · exfalso
    have h1 := u.node.mem_iff.2 (List.mem_map_of_mem (f := nv) h)
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨z, hz, ez⟩ := List.mem_map.1 h1
      exact node_ne_msg _ _ _ _ ((ask_rec (recs_ok _ gl u.wl z hz).1).symm.trans (Prod.mk.inj ez).1)
    · obtain ⟨z, hz, ez⟩ := List.mem_map.1 h1
      exact node_ne_msg _ _ _ _ ((ask_rec (recs_ok _ gr u.wr z hz).1).symm.trans (Prod.mk.inj ez).1)
  · obtain ⟨g, hg, eg⟩ := List.mem_map.1 h
    obtain ⟨e1, e2⟩ := Prod.mk.inj eg
    have e3 := u.acc g hg (by rw [e2]; exact ha)
    rw [ask_root] at e1
    obtain ⟨-, e4, e5⟩ := msgQ_inj e1
    rw [show (nodesOf : VT × VT → Node × Node) = key from rfl, e3, ← e4, ← e5]

/-! ### Values -/

/-- No hash gives this value. -/
theorem never (y : BitVec 256) : merkleNodeOf y ≠ BitVec.allOnes 129 := fun h => by
  have h1 := congrArg BitVec.toNat h
  have h2 := (y.extractLsb' 0 120).isLt
  have h3 : (y.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h4 : HI_A < 512 := by decide
  rw [merkleNodeOf, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- A leaf, or a chosen node. A tree without a pair has no nodes. -/
noncomputable def ndOf (w : Plant) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : Node :=
  open Classical in if (STree.ht l tree).HasNode k i then ((chosenA (w.sr (.ht l tree)) (.ht l tree) k i).map VT.val).getD (BitVec.allOnes 129)
  else (leafVals w.vals l tree).getD (leafAtIdx l.val k i) 0

/-- Honest values, by plain numbers; 0 at places that do not exist. -/
noncomputable def hval (w : Plant) : Vals where
  cv l tree lf c st := if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l ∧ c < htL l ∧ st ≤ htW l - 1 then
    labelNode w.vals (chainLabel ⟨l, h.1⟩ ⟨tree, h.2.1⟩ ⟨lf, h.2.2.1⟩ ⟨c, h.2.2.2.1⟩ st h.2.2.2.2) else 0
  nd l tree k i := if h : l < 4 ∧ tree < 2 ^ htTreeBits l then ndOf w ⟨l, h.1⟩ ⟨tree, h.2⟩ k i else 0
  nc l tree k i := if h : l < 4 ∧ tree < 2 ^ htTreeBits l then
    ((chosenA (w.sr (.ht ⟨l, h.1⟩ ⟨tree, h.2⟩)) (.ht ⟨l, h.1⟩ ⟨tree, h.2⟩) (k + 1) i).map nonceOf).getD 0 else 0
  ed pos r o d i st := if h : pos < 2 ^ 37 ∧ r < 15 ∧ o < nOwners (posU pos) r ∧ d < roundL r ∧ i < 2 ^ (d + 1) ∧ st ≤ cap r d then
    labelNode w.vals (edgeLabel ⟨pos, h.1⟩ ⟨r, h.2.1⟩ ⟨o, h.2.2.1⟩ ⟨d, h.2.2.2.1⟩ ⟨i, h.2.2.2.2.1⟩ st h.2.2.2.2.2) else 0
  gd pos o x st := if h : pos < 2 ^ 37 ∧ o < 512 ∧ x < 4 ∧ st ≤ 19 then labelNode w.vals (guardLabel ⟨pos, h.1⟩ ⟨o, h.2.1⟩ ⟨x, h.2.2.1⟩ st h.2.2.2) else 0
  tr pos k i := if h : pos < 2 ^ 37 then ((chosenA (w.sr (.fts ⟨pos, h⟩)) (.fts ⟨pos, h⟩) k i).map VT.val).getD (BitVec.allOnes 129) else 0
  rn pos o := if h : pos < 2 ^ 37 then ((chosenA (w.sr (.fts ⟨pos, h⟩)) (.fts ⟨pos, h⟩) 0 o).map nonceOf).getD 0 else 0
  pk := w.pk

def swOf (sw : Words) : SWords := fun l tree lf =>
  if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l then sw ⟨⟨l, h.1⟩, ⟨tree, h.2.1⟩, ⟨lf, h.2.2⟩⟩ else none
def scOf (W : WotsLeaf → Option (Nat × List Nat)) : SCtrs := fun l tree lf =>
  if h : l < 4 ∧ tree < 2 ^ htTreeBits l ∧ lf < htN l then ((W ⟨⟨l, h.1⟩, ⟨tree, h.2.1⟩, ⟨lf, h.2.2⟩⟩).map Prod.fst).getD 0 else 0

section
variable (w : Plant) (p : HTPos) {l : Nat} (hl : l < 4)

include hl in
theorem route_ok : l < 4 ∧ htTree l p.nat < 2 ^ htTreeBits l ∧ p.leafAt l < htN l := ⟨hl, htTree_lt hl (HTPos.nat_lt p), Red.leafAt_lt p hl⟩
/-- Tree of layer `l` on the route of `p`. -/
abbrev tAt : STree := .ht ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩
theorem swOf_at (sw : Words) : swOf sw l (htTree l p.nat) (p.leafAt l) = sw (wotsLeafAt ⟨l, hl⟩ p) := dif_pos (route_ok p hl)
theorem scOf_at (W : WotsLeaf → Option (Nat × List Nat)) : scOf W l (htTree l p.nat) (p.leafAt l) = ((W (wotsLeafAt ⟨l, hl⟩ p)).map Prod.fst).getD 0 :=
  dif_pos (route_ok p hl)
theorem nd_at (k i : Nat) : (hval w).nd l (htTree l p.nat) k i = ndOf w ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ k i :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p)⟩
theorem nc_at (k i : Nat) : (hval w).nc l (htTree l p.nat) k i = ((chosenA (w.sr (tAt p hl)) (tAt p hl) (k + 1) i).map nonceOf).getD 0 :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p)⟩
theorem cv_at {c st : Nat} (hc : c < htL l) (hst : st ≤ htW l - 1) : (hval w).cv l (htTree l p.nat) (p.leafAt l) c st =
    labelNode w.vals (chainLabel ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨c, hc⟩ st hst) :=
  dif_pos ⟨hl, htTree_lt hl (HTPos.nat_lt p), Red.leafAt_lt p hl, hc, hst⟩
theorem ed_at {r o d i st : Nat} (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) (hst : st ≤ cap r d) :
    (hval w).ed p.nat r o d i st = labelNode w.vals (edgeLabel (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ st hst) :=
  dif_pos ⟨HTPos.nat_lt p, hr, ho, hd, hi, hst⟩
theorem tr_at (k i : Nat) : (hval w).tr p.nat k i = ((chosenA (w.sr (.fts (posFin p))) (.fts (posFin p)) k i).map VT.val).getD (BitVec.allOnes 129) :=
  dif_pos (HTPos.nat_lt p)
theorem rn_at (o : Nat) : (hval w).rn p.nat o = ((chosenA (w.sr (.fts (posFin p))) (.fts (posFin p)) 0 o).map nonceOf).getD 0 := dif_pos (HTPos.nat_lt p)

/-- The guard chain; its end is the leaf node. -/
theorem gv_at {o x st : Nat} (ho : o < 512) (hx : x < 4) (hst : st ≤ 19) :
    (hval w).gv p.nat o x st = labelNode w.vals (guardLabel (posFin p) ⟨o, ho⟩ ⟨x, hx⟩ st hst) := by
  unfold Vals.gv
  split_ifs with h
  · subst h
    have hn : o < nOwners (posU p.nat) 14 := ho
    rw [ed_at w p (r := 14) (d := 1) (by decide) hn (by decide) hx (Nat.zero_le _)]; rfl
  · exact dif_pos ⟨HTPos.nat_lt p, ho, hx, hst⟩
end

/-! ### Numbers of a route -/

theorem leaf_nums : ∀ l < 4, ∀ lf < htN l, leafAtIdx l (shallow l lf) (leafIdx l lf) = lf ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 ∧
    lf ^^^ 1 < htN l ∧ leafIdx l lf < 2 ^ (htHeight l - shallow l lf) ∧
    ((shallow l lf = 0 ∧ leafIdx l lf < htDeep l) ∨ (shallow l lf = 1 ∧ htDeep l / 2 ≤ leafIdx l lf)) := by decide +kernel

/-! ### Chosen nodes of a route -/

/-- The search in `t` has a result of the right shape. -/
def Found (w : Plant) (t : STree) : Prop := ∃ q, pairA (w.sr t) t = some q ∧ FitsPair t.shape q

theorem chosen_eq {w : Plant} {t : STree} {q : VT × VT} (e : pairA (w.sr t) t = some q) (k i : Nat) : chosenA (w.sr t) t k i = subAt t.height q k i := by
  unfold chosenA; rw [e]; rfl
theorem Found.node {w : Plant} {t : STree} (hf : Found w t) {k i : Nat} (hn : t.HasNode k i) : ∃ x, chosenA (w.sr t) t k i = some x ∧
    ((t.inputs k i).isSome → ∃ v n, x = .low v n) ∧ (t.inputs k i = none → ∃ v l r, x = .up v l r) := by
  obtain ⟨q, e, hq⟩ := hf
  obtain ⟨x, hx, h⟩ := node_fit hq hn
  exact ⟨x, (chosen_eq e k i).trans hx, h⟩
theorem Found.kids {w : Plant} {t : STree} (hf : Found w t) {k i : Nat} {v : Node} {l r : VT} (hk : k + 1 < t.height)
    (e : chosenA (w.sr t) t (k + 1) i = some (.up v l r)) : chosenA (w.sr t) t k (2 * i) = some l ∧ chosenA (w.sr t) t k (2 * i + 1) = some r := by
  obtain ⟨q, e', _⟩ := hf
  rw [chosen_eq e'] at e ⊢
  rw [chosen_eq e']; exact sub_child hk e

theorem leafVals_getD (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) {i : Nat} (h : i < htN l.val) :
    (leafVals v l tree).getD i 0 = labelNode v (.inr (.htLeaf l tree ⟨i, h⟩)) := by
  unfold leafVals
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_finRange]; rfl

/-! ### What single calls give -/

/-- A call of `Q` that hits an honest value is the honest call and open, or `B` holds. -/
structure Hits (h : Hash) (w : Plant) (W : WotsLeaf → Option (Nat × List Nat)) (sd : List GoodDigest) (sw : Words) (B : Prop) (Q : Query → Prop) : Prop where
  site : ∀ s xs, xs.length = (parents s).length → Q (siteQuery s xs) → siteRed s (h (siteQuery s xs)) = labelNode w.vals (.inr s) →
    s.dbl = false → s.virtual = false → B ∨ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s)
  /-- A virtual label uses two physical calls on one ordered pair. -/
  syn : ∀ (s a b : Site) (tp : Node × Node), s.sources = some (a, b) → [tp.1, tp.2].length = (parents s).length →
    Q (siteQuery a [tp.1, tp.2]) → Q (siteQuery b [tp.1, tp.2]) →
    smSyn (smA s.lane) (h (siteQuery a [tp.1, tp.2])) (h (siteQuery b [tp.1, tp.2])) = labelNode w.vals (.inr s) →
    B ∨ ([tp.1, tp.2] = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s)
  /-- A doubled leaf: the first call and the second call on its answer. -/
  dleaf : ∀ (m : MidN) xs, xs.length = (parents m.site).length → Q (siteQuery m.site xs) →
    Q (Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val (h (siteQuery m.site xs))) →
    siteRed m.site (h (Scheme.Fold.wireLeaf2 m.1.1.val m.2.1.val m.2.2.val (h (siteQuery m.site xs)))) = labelNode w.vals (.inr m.site) →
    B ∨ (xs = (parents m.site).map (labelNode w.vals) ∧ InOpen sd sw m.site)
  node : ∀ (c : NodeCall) x, c.Ok → Q c.q → chosenA (w.sr c.t) c.t c.k c.i = some x → merkleNodeOf (h c.q) = x.val →
    B ∨ (LowOpen sd sw c.t c.k c.i ∧ madeOf w.vals c.t c.k c.i x = some (c.n, c.a, c.b))
  root : ∀ p, S2795.Red.Within h Q (pkChainM p) → evalWithAnswerFn h (pkChainM p) = w.pk → B ∨ p = rootPair w.sr
  ctr : ∀ f c m ds, c < 2 ^ 24 → Q (wotsQuery f c m.1 m.2) → sw f = some ds →
    decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) (h (wotsQuery f c m.1 m.2)) = some ds → B ∨ (c = ((W f).map Prod.fst).getD 0 ∧ msgPair w.sr f = some m)

/-- The tree whose first pair counts: the top tree (a few-time top may fail, as the trees of layers 0 to 2). -/
structure AllFound (w : Plant) : Prop where
  top : Found w topTree

theorem uLog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  unfold posULog; rw [htLeaf_nat p 1 (by decide), htLeaf_nat p 3 (by decide)]; rfl

section
variable {w : Plant} {h : Hash} {W : WotsLeaf → Option (Nat × List Nat)} {sd : List GoodDigest} {sw : Words} {B : Prop} {Q : Query → Prop}

/-! ### Few-time layer -/

theorem eok_of (p : HTPos) {r o d i st : Nat} (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) (hst : st ≤ cap r d)
    {x : Node} (e : x = labelNode w.vals (edgeLabel (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ st hst))
    (k : Disclosed sd sw (edgeLabel (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ st hst)) : EOk (hval w) sd p r o d i st x := by
  refine ⟨e.trans (ed_at w p hr ho hd hi hst).symm, ?_⟩
  have := (disclosed_edge ..).1 k
  change EdgeK (posU p.nat) (hist sd p.nat) _ _ _ _ _ at this
  rwa [posU_nat, hist_nat] at this
theorem eok_end (p : HTPos) {r o d i : Nat} (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1))
    {x : Node} (e : x = labelNode w.vals (edgeEnd (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩))
    (k : Disclosed sd sw (edgeEnd (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩)) : EOk (hval w) sd p r o d i (cap r d) x := by
  have q := edgeEnd_eq (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩
  exact eok_of p hr ho hd hi le_rfl (e.trans (congrArg _ q.symm)) (q ▸ k)

theorem ed_merge (p : HTPos) {r o x : Nat} (hr : r < 14) (ho : o < nOwners (posU p.nat) r) (hx : x < 2 ^ roundL r) :
    (hval w).ed p.nat r o (roundL r - 1) x 0 = labelNode w.vals (.inr (.bgsMerge (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨x, hx⟩)) := by
  have h0 := roundL_pos r
  have e : roundL r - 1 + 1 = roundL r := by omega
  rw [ed_at w p (by omega) ho (by omega) (by rw [e]; exact hx) (Nat.zero_le _), edgeLabel, dif_pos e, dif_neg (by dsimp only; omega)]
theorem ed_inner (p : HTPos) {r o d i : Nat} (hr : r < 15) (ho : o < nOwners (posU p.nat) r) (hd : d + 1 < roundL r) (hi : i < 2 ^ (d + 1)) :
    (hval w).ed p.nat r o d i 0 = labelNode w.vals (.inr (.bgsNode (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d + 1, hd⟩ ⟨i, hi⟩ (Nat.succ_ne_zero _))) := by
  rw [ed_at w p hr ho (by omega) hi (Nat.zero_le _), edgeLabel, dif_neg (by dsimp only; omega)]

theorem mem_two {p : Label → Prop} {a b : Label} (h : ∀ u ∈ [a, b], p u) : p a ∧ p b := ⟨h a (by simp), h b (by simp)⟩

/-! ### Hypertree nodes -/

theorem nd_leaf (p : HTPos) {l k i : Nat} (hl : l < 4) (hn : ¬ (tAt p hl).HasNode k i) (hi : leafAtIdx l k i < htN l) :
    (hval w).nd l (htTree l p.nat) k i = labelNode w.vals (.inr (.htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨leafAtIdx l k i, hi⟩)) := by
  rw [nd_at w p hl, ndOf, if_neg hn]; exact leafVals_getD _ ⟨l, hl⟩ _ hi
theorem nd_node (p : HTPos) {l k i : Nat} (hl : l < 4) (hn : (tAt p hl).HasNode k i) {x : VT} (e : chosenA (w.sr (tAt p hl)) (tAt p hl) k i = some x) :
    (hval w).nd l (htTree l p.nat) k i = x.val := by
  rw [nd_at w p hl, ndOf, if_pos hn, e]; rfl

/-- A node of a tree that is hit exists. -/
theorem hit_found (p : HTPos) {l k i : Nat} (hl : l < 4) (hn : (tAt p hl).HasNode k i) (hF : ∀ t, (pairA (w.sr t) t).isSome → Found w t) {y : BitVec 256}
    (hit : merkleNodeOf y = (hval w).nd l (htTree l p.nat) k i) : Found w (tAt p hl) := by
  refine hF _ (Option.isSome_iff_ne_none.2 fun e => ?_)
  rw [nd_at w p hl, ndOf, if_pos hn, chosenA, e] at hit
  exact never y hit

/-- Places on the route of a leaf: the leaf, its sibling, the nonce node above them, and the nodes above. -/
theorem route_nums : ∀ l < 4, ∀ lf < htN l,
    2 * (leafIdx l lf / 2) + 1 < 2 ^ (htHeight l - shallow l lf) ∧ shallow l lf + 1 < htHeight l ∧
    ((shallow l lf = 0 ∧ 2 * (leafIdx l lf / 2) + 1 < htDeep l) ∨ (shallow l lf = 1 ∧ htDeep l / 2 ≤ 2 * (leafIdx l lf / 2))) ∧
    leafAtIdx l (shallow l lf) (2 * (leafIdx l lf / 2)) < htN l ∧ leafAtIdx l (shallow l lf) (2 * (leafIdx l lf / 2) + 1) < htN l := by decide +kernel

theorem leaf_not (p : HTPos) {l i : Nat} (hl : l < 4) (hi : (shallow l (p.leafAt l) = 0) ∨ (shallow l (p.leafAt l) = 1 ∧ htDeep l / 2 ≤ i)) :
    ¬ (tAt p hl).HasNode (shallow l (p.leafAt l)) i := by
  rintro ⟨_, _, h⟩
  have := (tree_nums l hl).1
  change 2 ≤ _ ∨ _ ∧ 2 * i + 1 < htDeep l at h
  omega

/-- The nonce node above leaf `p.leafAt l`. -/
theorem low_place (p : HTPos) {l : Nat} (hl : l < 4) : (tAt p hl).HasNode (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2) ∧
    ∃ u, (tAt p hl).inputs (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2) = some u ∧
      labelNode w.vals u.1 = (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2)) ∧
      labelNode w.vals u.2 = (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (2 * (leafIdx l (p.leafAt l) / 2) + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := route_nums l hl _ (Red.leafAt_lt p hl)
  refine ⟨⟨h2, ?_, ?_⟩, ?_⟩
  · change _ < 2 ^ (htHeight l - _)
    rw [show htHeight l - shallow l (p.leafAt l) = htHeight l - (shallow l (p.leafAt l) + 1) + 1 by omega, pow_succ] at h1
    omega
  · change 2 ≤ _ ∨ _ ∧ _ < htDeep l
    omega
  · have hc : ((shallow l (p.leafAt l) + 1 = 1 ∧ 2 * (leafIdx l (p.leafAt l) / 2) + 1 < htDeep l) ∨
        (shallow l (p.leafAt l) + 1 = 2 ∧ htDeep l / 2 ≤ 2 * (leafIdx l (p.leafAt l) / 2))) := by omega
    refine ⟨_, dif_pos ⟨hc, h4, h5⟩, ?_, ?_⟩
    · exact (nd_leaf p hl (leaf_not p hl (by omega)) h4).symm
    · exact (nd_leaf p hl (leaf_not p hl (by omega)) h5).symm

/-- The sibling leaf and its carry. -/
theorem auth0_at (p : HTPos) {l : Nat} (hl : l < 4) : (hval w).auth0 p l = labelNode w.vals (.inr (auth0Site (wotsLeafAt ⟨l, hl⟩ p))) := by
  obtain ⟨_, h2, h3, _, h5⟩ := leaf_nums l hl _ (Red.leafAt_lt p hl)
  have hb : shallow l (p.leafAt l) = 0 ∨ (shallow l (p.leafAt l) = 1 ∧ htDeep l / 2 ≤ leafIdx l (p.leafAt l) ^^^ 1) := by
    have := (tree_nums l hl).1
    rw [S2795.Red.sib_eq]; split_ifs <;> omega
  have e := nd_leaf (w := w) p hl (leaf_not p hl hb) (by rw [h2]; exact h3)
  have e' : auth0Site (wotsLeafAt ⟨l, hl⟩ p) = .htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l ^^^ 1, h3⟩ := dif_pos h3
  simp only [h2] at e
  rw [e']; exact e

/-! ### Signed pairs -/

theorem sub_zero' (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  refine (dif_pos rfl).trans ?_
  exact congrArg STree.fts (Fin.ext (below_zero p))
theorem sub_succ' (p : HTPos) {l : Nat} (hl : l + 1 < 4) : (wotsLeafAt ⟨l + 1, hl⟩ p).sub = tAt p (by omega : l < 4) := by
  refine (dif_neg (Nat.succ_ne_zero l)).trans ?_
  exact congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (below_succ p (by omega)))

theorem top_pair {t : STree} (hf : Found w t) : ∃ q, topA (w.sr t) t = some (nodesOf q) ∧ pairA (w.sr t) t = some q ∧
    chosenA (w.sr t) t (t.height - 1) 0 = some q.1 ∧ chosenA (w.sr t) t (t.height - 1) 1 = some q.2 := by
  obtain ⟨q, e, _⟩ := hf
  have hb := height_big t
  refine ⟨q, by rw [topA, e]; rfl, e, ?_, ?_⟩
  · rw [chosen_eq e, sub_top q (by omega)]; rfl
  · rw [chosen_eq e, sub_top q (by omega)]; rfl
theorem top_has (l : Fin 4) (tree : TreeN l.val) {i : Nat} (hi : i < 2) : (STree.ht l tree).HasNode (htHeight l.val - 1) i := by
  have hb := height_big (.ht l tree)
  change 1 + 2 < htHeight l.val at hb
  refine ⟨by omega, ?_, .inl (by omega)⟩
  rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; exact hi

theorem msg_at (_hA : AllFound w) (p : HTPos) {l : Nat} (hl : l < 4) (hf : Found w (wotsLeafAt ⟨l, hl⟩ p).sub) : msgPair w.sr (wotsLeafAt ⟨l, hl⟩ p) = some ((hval w).msg p l) := by
  unfold msgPair
  cases l with
  | zero =>
    rw [show (⟨0, hl⟩ : Fin 4) = 0 from rfl, sub_zero'] at hf ⊢
    obtain ⟨q, e, _, e0, e1⟩ := top_pair hf
    change chosenA _ _ (posULog p.nat - 1) _ = _ at e0 e1
    rw [uLog_nat] at e0 e1
    rw [e, Vals.msg, tr_at, tr_at, e0, e1]; rfl
  | succ l =>
    have hl' : l < 4 := by omega
    rw [sub_succ' p hl] at hf ⊢
    obtain ⟨q, e, _, e0, e1⟩ := top_pair hf
    rw [e, Vals.msg, nd_node p hl' (top_has ⟨l, hl'⟩ _ (by decide)) e0, nd_node p hl' (top_has ⟨l, hl'⟩ _ (by decide)) e1]; rfl

theorem nd_any {l tree k i : Nat} (hl : l < 4) (ht : tree < 2 ^ htTreeBits l) (hk : k = htHeight l - 1) (hi : i < 2) {x : VT}
    (e : chosenA (w.sr (.ht ⟨l, hl⟩ ⟨tree, ht⟩)) (.ht ⟨l, hl⟩ ⟨tree, ht⟩) k i = some x) : (hval w).nd l tree k i = x.val := by
  subst hk
  have a : (hval w).nd l tree (htHeight l - 1) i = ndOf w ⟨l, hl⟩ ⟨tree, ht⟩ (htHeight l - 1) i := dif_pos ⟨hl, ht⟩
  rw [a, ndOf, if_pos (top_has ⟨l, hl⟩ ⟨tree, ht⟩ hi), e]; rfl
theorem root_at (hA : AllFound w) : rootPair w.sr = ((hval w).nd 3 0 8 0, (hval w).nd 3 0 8 1) := by
  obtain ⟨q, e, _, e0, e1⟩ := top_pair hA.top
  have h8 : topTree.height - 1 = 8 := by decide
  rw [h8] at e0 e1
  rw [nd_any (by decide) (by decide) (by decide) (by decide) e0, nd_any (by decide) (by decide) (by decide) (by decide) e1]
  rw [topA, pairA_none up_top] at e
  unfold rootPair topPair
  rw [e, Option.getD_some, nodesOf]

theorem own_zero (U : Nat) : nOwners U 0 = U := rfl
theorem owner_has (pos : PosN) {o : Nat} (ho : o < nOwners (posU pos.val) 0) : (STree.fts pos).HasNode 0 o := ⟨by unfold posULog; omega, ho⟩
theorem owner_in (pos : PosN) {o : Nat} (ho : o < nOwners (posU pos.val) 0) :
    (STree.fts pos).inputs 0 o = some (topEdge pos 0 ⟨o, ho⟩ 0, topEdge pos 0 ⟨o, ho⟩ 1) := by
  have ho' : o < posU pos.val := ho
  simp only [STree.inputs, ho', true_and, dite_true]

theorem top_has' (pos : PosN) {k i : Nat} (hk : k + 1 < posULog pos.val) (hi : i < 2 ^ (posULog pos.val - 1 - k)) : (STree.fts pos).HasNode (k + 1) i :=
  ⟨hk, by rw [show posULog pos.val - (k + 1) = posULog pos.val - 1 - k by omega]; exact hi⟩
theorem top_in (pos : PosN) (k i : Nat) : (STree.fts pos).inputs (k + 1) i = none := by
  simp only [STree.inputs, Nat.succ_ne_zero, false_and, dite_false]
theorem ask_top (pos : PosN) (k i n : Nat) (a b : Node) : NodeCall.q ⟨.fts pos, k + 1, i, n, a, b⟩ = S2795.Wire.wireBgsMerkle pos.val k i a b := by
  simp only [NodeCall.q, STree.ask, ftsCtx, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
theorem ask_owner (pos : PosN) (i n : Nat) (a b : Node) : NodeCall.q ⟨.fts pos, 0, i, n, a, b⟩ = wireRootN pos.val i n a b := by
  simp only [NodeCall.q, STree.ask, ftsCtx, if_true]
theorem ask_ht (l : Fin 4) (tree : TreeN l.val) (k i n : Nat) (a b : Node) : NodeCall.q ⟨.ht l tree, k + 1, i, n, a, b⟩ = wireHN l.val tree.val i k n a b := by
  simp only [NodeCall.q, STree.ask, htCtx, Nat.add_sub_cancel]

/-! ### All strikes -/

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire in
/-- A missing end and a zero node give the same bytes. -/
theorem fold_pad (l tree lf c st : Nat) (x a : Node) : wireFold l tree lf c st x (a, 0) = wireCircuit 1 (by decide) S2795.KIND_F_HT l tree lf c st [x, a] := by
  have h0 : hiMaskOf [x, a, 0] = hiMaskOf [x, a] := by simp [hiMaskOf, List.zipIdx, nodeHiBit]
  have h1 : ∀ j, nodesPayloadWord [x, a, 0] j = nodesPayloadWord [x, a] j := fun j => by
    unfold nodesPayloadWord
    rcases hj : j / 2 with _ | _ | _ | k <;> simp [nodeLo0, nodeLo1]
  unfold wireFold wireCircuit
  simp only [h0, h1]

theorem Hits.merge (H : Hits h w W sd sw B Q) (s : Site) (tp : Node × Node)
    (hx : [tp.1, tp.2].length = (parents s).length) (hd : s.dbl = false)
    (hq : ∀ q ∈ mergeQueries s tp, Q q) (hit : mergeEval h s tp = labelNode w.vals (.inr s)) :
    B ∨ ([tp.1, tp.2] = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s) := by
  unfold mergeQueries Site.readSites at hq
  unfold mergeEval siteValue at hit
  rcases hs : s.sources with _ | ⟨a, b⟩
  · rw [hs] at hq hit
    have hv := (readSites_depth (s := s) (a := s) (by simp [Site.readSites, hs])).1
    exact H.site s _ hx (hq _ (by simp)) hit hd hv
  · rw [hs] at hq hit
    exact H.syn s a b tp hs hx (hq _ (by simp)) (hq _ (by simp)) hit

theorem no_strike (hA : AllFound w) (hF : ∀ t, (pairA (w.sr t) t).isSome → Found w t) (hW : ∀ l p, (sw (wotsLeafAt l p)).isSome → Found w (wotsLeafAt l p).sub) (H : Hits h w W sd sw B Q) (hs : Strike h (hval w) sd (swOf sw) (scOf W) Q) : B := by
  cases hs with
  | chain l p c st x hl hc hst hq hit bad =>
    have hc' : c < htL l := hc.trans_le (Nat.sub_le _ _)
    have hit := hit.trans (cv_at w p hl hc' (st := st + 1) hst)
    rcases H.site (.htF ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨c, hc'⟩ ⟨st, hst⟩) [x] (by simp [parents, hc]) hq hit rfl rfl with hb | ⟨e, o⟩
    · exact hb
    · refine absurd ⟨?_, ?_⟩ bad
      · exact (List.cons.inj e).1.trans (cv_at w p hl hc' (st := st) hst.le).symm
      · obtain ⟨ds, e1, e2⟩ := (disclosed_chain ..).1 (o _ List.mem_cons_self)
        exact ⟨ds, (swOf_at p hl sw).trans e1, e2⟩
  | fold l p c st x t hl ha hc hst hz hq hit bad =>
    obtain ⟨a, b⟩ := t
    have hit := hit.trans (cv_at w p hl hc (st := st + 1) hst)
    have hA' : foldA l ≤ htL l := Nat.sub_le _ _
    have h0 : 2 * foldIx l c st < foldA l := foldIx_lt ⟨l, hl⟩ c st
    have hn : ¬ c < foldA l := by omega
    have low : ∀ {j} (hj : j < foldA l), (lowEnds (hval w) l (htTree l p.nat) (p.leafAt l)).getD j 0 =
        labelNode w.vals (endLabel ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨j, hj.trans_le hA'⟩) := fun {j} hj => by
      rw [lowEnds, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]; exact cv_at w p hl (hj.trans_le hA') le_rfl
    by_cases h1 : 2 * foldIx l c st + 1 < foldA l
    · rcases H.site (.htF ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨c, hc⟩ ⟨st, hst⟩) [x, a, b]
        (by simp [parents, foldEnds, hn, h1]) hq hit rfl rfl with hb | ⟨e, o⟩
      · exact hb
      · simp only [parents, foldEnds, hn, h1, if_false, dite_true, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
        obtain ⟨ds, e1, e2⟩ := (disclosed_chain ..).1 (o _ List.mem_cons_self)
        exact absurd ⟨e.1.trans (cv_at w p hl hc (st := st) hst.le).symm, Prod.ext (e.2.1.trans (low h0).symm) (e.2.2.trans (low h1).symm), ds, (swOf_at p hl sw).trans e1, e2⟩ bad
    · obtain rfl : b = 0 := hz (by omega)
      rw [fold_pad] at hq hit
      rcases H.site (.htF ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩ ⟨c, hc⟩ ⟨st, hst⟩) [x, a]
        (by simp [parents, foldEnds, hn, h1]) hq hit rfl rfl with hb | ⟨e, o⟩
      · exact hb
      · simp only [parents, foldEnds, hn, h1, if_false, dite_false, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
        obtain ⟨ds, e1, e2⟩ := (disclosed_chain ..).1 (o _ List.mem_cons_self)
        refine absurd ⟨e.1.trans (cv_at w p hl hc (st := st) hst.le).symm, Prod.ext (e.2.trans (low h0).symm) ?_, ds, (swOf_at p hl sw).trans e1, e2⟩ bad
        exact (List.getD_eq_default _ _ (by simp only [lowEnds, List.length_map, List.length_range]; omega)).symm
  | leaf l p xs hl hn hq rep hit bad =>
    obtain ⟨h1, _, _, _, h5⟩ := leaf_nums l hl _ (Red.leafAt_lt p hl)
    have e := nd_leaf (w := w) p hl (leaf_not p hl (i := leafIdx l (p.leafAt l)) (by omega)) (by rw [h1]; exact Red.leafAt_lt p hl)
    simp only [h1] at e
    rw [e] at hit
    have h7 : foldA l + 3 = htL l := (foldShape ⟨l, hl⟩).1
    have fin : xs = (parents (.htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩)).map (labelNode w.vals) ∧
        InOpen sd sw (.htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩) → B := fun ⟨e, o⟩ => by
      refine absurd ⟨?_, ?_⟩ bad
      · rw [e]
        refine List.ext_getElem (by simp [parents, highEnds]) fun i g1 g2 => ?_
        have hi : i < 3 := by simpa [highEnds] using g2
        simp only [parents, highEnds, List.getElem_map, List.getElem_finRange, List.getElem_range]
        exact (cv_at w p hl (c := foldA l + i) (by omega) le_rfl).symm
      · rw [swOf_at p hl sw]
        exact (discK_end ..).1 ((disclosed_iff _).1 (o _ (List.mem_map_of_mem (List.mem_finRange 0))))
    cases hd : DBL l
    · simp only [Scheme.Fold.leafVal, hd, cond_false] at hit
      rcases H.site (.htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l, Red.leafAt_lt p hl⟩) xs (by simp [parents, hn]) hq hit hd rfl
        with hb | ho
      · exact hb
      · exact fin ho
    · simp only [Scheme.Fold.leafVal, hd, cond_true] at hit
      let m : MidN := ⟨⟨⟨l, hl⟩, hd⟩, ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩, ⟨p.leafAt l, Red.leafAt_lt p hl⟩⟩
      rcases H.dleaf m xs (by simp [m, MidN.site, parents, hn]) hq (rep hd) hit with hb | ho
      · exact hb
      · exact fin ho
  | low l p n a b hl hn hq hit bad =>
    obtain ⟨hp, u, hu, e1, e2⟩ := low_place (w := w) p hl
    obtain ⟨x, ex, hx, _⟩ := (hit_found p hl hp hF hit).node hp
    obtain ⟨v, n', rfl⟩ := hx (by rw [hu]; rfl)
    rw [nd_node p hl hp ex] at hit
    rcases H.node ⟨tAt p hl, _, _, n, a, b⟩ _ ⟨hp, hn, fun a => by rw [hu] at a; cases a⟩ hq ex hit with hb | ⟨_, e⟩
    · exact hb
    · simp only [madeOf, hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      refine absurd ⟨?_, ?_, ?_⟩ bad
      · rw [nc_at w p hl, ex]; exact e.1.symm
      · rw [← e1]; exact e.2.1.symm
      · rw [← e2]; exact e.2.2.symm
  | node l p j k i a b hl hj hk hi hq hit bad =>
    obtain ⟨_, _, _, h4, h5⟩ := leaf_nums l hl _ (Red.leafAt_lt p hl)
    have h6 := (leafIdx_top l hl _ (Red.leafAt_lt p hl)).2
    have h7 := (tree_nums l hl).1
    have hlt : 2 * i + 1 < 2 ^ (htHeight l - k) := by
      have : leafIdx l (p.leafAt l) / 2 ^ (j + 2) < 2 ^ (htHeight l - (k + 1)) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, show j + 2 + (htHeight l - (k + 1)) = htHeight l - shallow l (p.leafAt l) by omega]; exact h4
      rw [show htHeight l - k = htHeight l - (k + 1) + 1 by omega, pow_succ]; omega
    have hlow : k = 1 → 4 * i + 3 < htDeep l := fun hk1 => by
      obtain rfl : j = 0 := by omega
      have : i = leafIdx l (p.leafAt l) / 4 := hi
      omega
    have hp : (tAt p hl).HasNode (k + 1) i := by
      refine ⟨by change k + 1 < htHeight l; omega, ?_, .inl (by omega)⟩
      change i < 2 ^ (htHeight l - (k + 1))
      rw [show htHeight l - k = htHeight l - (k + 1) + 1 by omega, pow_succ] at hlt; omega
    have hn : (tAt p hl).inputs (k + 1) i = none := dif_neg fun a => by
      have := a.1
      change (_ ∧ _ < htDeep l) ∨ (_ ∧ htDeep l / 2 ≤ _) at this
      omega
    have hk0 : ∀ b < 2, (tAt p hl).HasNode k (2 * i + b) := fun b hb => by
      refine ⟨by change k < htHeight l; omega, by change _ < 2 ^ (htHeight l - k); omega, ?_⟩
      change 2 ≤ k ∨ k = 1 ∧ _ < htDeep l
      omega
    obtain ⟨x, ex, _, hx⟩ := (hit_found p hl hp hF hit).node hp
    obtain ⟨v, x1, x2, rfl⟩ := hx hn
    obtain ⟨c1, c2⟩ := (hit_found p hl hp hF hit).kids (by change k + 1 < htHeight l; omega) ex
    rw [nd_node p hl hp ex] at hit
    rcases H.node ⟨tAt p hl, k + 1, i, 0, a, b⟩ _ ⟨hp, Nat.succ_pos 127, fun _ => rfl⟩ hq ex hit with hb | ⟨_, e⟩
    · exact hb
    · simp only [madeOf, Option.some.injEq, Prod.mk.injEq] at e
      refine absurd ⟨?_, ?_⟩ bad
      · exact e.2.1.symm.trans (nd_node p hl (hk0 0 (by decide)) c1).symm
      · exact e.2.2.symm.trans (nd_node p hl (hk0 1 (by decide)) c2).symm
  | root p hq hit bad =>
    rcases H.root p hq hit with hb | e
    · exact hb
    · rw [root_at hA] at e; exact absurd (Prod.ext_iff.mp e) bad
  | ctr l p c m hl hc hq other hit =>
    obtain ⟨ds, e, hd⟩ := hit
    rw [swOf_at p hl] at e
    rw [auth0_at p hl] at hd
    have hc' : c < 2 ^ 24 := hc.trans ((by decide : ∀ l < 4, htMaxCtr l < 2 ^ 24) l hl)
    rcases H.ctr (wotsLeafAt ⟨l, hl⟩ p) c m ds hc' hq e hd with hb | ⟨e1, e2⟩
    · exact hb
    · rw [msg_at hA p hl (hW _ _ (by rw [e]; rfl))] at e2
      exact absurd ⟨e1.trans (scOf_at p hl W).symm, (Option.some.inj e2).symm⟩ other
  | guard p o i st x ho hi hst hq hit bad =>
    rw [gv_at w p ho hi (st := st + 1) hst] at hit
    have hit' : siteRed (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩) (h (S2795.Wire.wireBgsGuard p.nat 14 o 2 i st x)) =
        labelNode w.vals (.inr (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩)) := by
      refine Eq.trans ?_ hit
      simp only [siteRed, ftsRed, true_and]
      split_ifs <;> rfl
    rcases H.site (.bgsGuard (posFin p) ⟨o, ho⟩ ⟨i, hi⟩ ⟨st, hst⟩) [x] rfl hq hit' rfl rfl with hb | ⟨e, k⟩
    · exact hb
    · refine absurd ⟨?_, ?_⟩ bad
      · rw [gv_at w p ho hi hst.le]; exact (List.cons.inj e).1
      · have := (disclosed_guard ..).1 (k _ (List.mem_singleton.2 rfl))
        change GuardK (posU p.nat) (hist sd p.nat) _ _ _ at this
        rwa [posU_nat, hist_nat] at this
  | edge p r o d i st x hr ho hd hi hst hq hit bad =>
    rw [← posU_nat] at ho
    rw [ed_at w p hr ho hd hi (st := st + 1) hst] at hit
    rcases H.site (.bgsEdge (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d, hd⟩ ⟨i, hi⟩ ⟨st, hst⟩) [x] rfl hq hit rfl rfl with hb | ⟨e, k⟩
    · exact hb
    · exact absurd (eok_of p hr ho hd hi hst.le (List.cons.inj e).1 (k _ (List.mem_singleton.2 rfl))) bad
  | merge p r o x t hr ho hx hq hit bad =>
    have ho' : o < nOwners (posU p.nat) r := by rw [posU_nat]; exact ho
    rw [ed_merge p hr ho' hx] at hit
    rcases H.merge (Bind2.mergeSite p hr ho hx) t rfl rfl hq hit with hb | ⟨e, k⟩
    · exact hb
    · obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨k1, k2⟩ := mem_two k
      exact absurd ⟨eok_end p (by omega) (Red.child_lt ho' hx) (roundL_pos _) (by decide) e1 k1,
        eok_end p (by omega) (Red.child_lt ho' hx) (roundL_pos _) (by decide) (List.cons.inj e2).1 k2⟩ bad
  | inner p r o d i a b hr ho hd hi hq hit bad =>
    rw [← posU_nat] at ho
    rw [ed_inner p hr ho hd hi] at hit
    rcases H.site (.bgsNode (posFin p) ⟨r, hr⟩ ⟨o, ho⟩ ⟨d + 1, hd⟩ ⟨i, hi⟩ (Nat.succ_ne_zero _)) [a, b] rfl hq hit rfl rfl with hb | ⟨e, k⟩
    · exact hb
    · obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨k1, k2⟩ := mem_two k
      exact absurd ⟨eok_end p hr ho hd (by rw [pow_succ]; omega) e1 k1, eok_end p hr ho hd (by rw [pow_succ]; omega) (List.cons.inj e2).1 k2⟩ bad
  | owner p o n t ho hn hq hit bad =>
    have ho' : o < nOwners (posU p.nat) 0 := by rw [own_zero, posU_nat]; exact ho
    have hp := owner_has (posFin p) ho'
    have hu := owner_in (posFin p) ho'
    have hf : Found w (.fts (posFin p)) := by
      refine hF _ (Option.isSome_iff_ne_none.2 fun e => ?_)
      have hit' := hit
      rw [tr_at, chosenA, e] at hit'
      exact never _ hit'
    obtain ⟨x, ex, hx, _⟩ := hf.node hp
    obtain ⟨v, n', rfl⟩ := hx (by rw [hu]; rfl)
    rw [tr_at, ex] at hit
    rcases H.node ⟨.fts (posFin p), 0, o, n, t.1, t.2⟩ _ ⟨hp, (show n < 512 by omega), fun a => by rw [hu] at a; cases a⟩ (ask_owner .. ▸ hq) ex (ask_owner .. ▸ hit) with hb | ⟨k, e⟩
    · exact hb
    · rw [madeOf, hu, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
      obtain ⟨k1, k2⟩ := k _ hu
      refine absurd ⟨?_, ?_, ?_⟩ bad
      · rw [rn_at, ex]; exact e.1.symm
      · exact eok_end (r := 0) (d := 0) (i := 0) p _ ho' _ _ e.2.1.symm k1
      · exact eok_end (r := 0) (d := 0) (i := 1) p _ ho' _ _ e.2.2.symm k2
  | top p k i a b hk hi hq hit bad =>
    rw [← uLog_nat] at hk hi
    have hp := top_has' (posFin p) hk hi
    have hn := top_in (posFin p) k i
    have hf : Found w (.fts (posFin p)) := by
      refine hF _ (Option.isSome_iff_ne_none.2 fun e => ?_)
      have hit' := hit
      rw [tr_at, chosenA, e] at hit'
      exact never _ hit'
    obtain ⟨x, ex, _, hx⟩ := hf.node hp
    obtain ⟨v, x1, x2, rfl⟩ := hx hn
    obtain ⟨c1, c2⟩ := hf.kids hp.1 ex
    rw [tr_at, ex] at hit
    rcases H.node ⟨.fts (posFin p), k + 1, i, 0, a, b⟩ _ ⟨hp, (show 0 < 512 by decide), fun _ => rfl⟩ (ask_top .. ▸ hq) ex (ask_top .. ▸ hit) with hb | ⟨_, e⟩
    · exact hb
    · simp only [madeOf, Option.some.injEq, Prod.mk.injEq] at e
      refine absurd ⟨?_, ?_⟩ bad
      · rw [tr_at, c1]; exact e.2.1.symm
      · rw [tr_at, c2]; exact e.2.2.symm
end


section
variable {w : Plant}

/-! ### Paths -/

theorem valAt_chosen {t : STree} {q : VT × VT} (e : pairA (w.sr t) t = some q) (k i : Nat) :
    valAt t.height q k i = ((chosenA (w.sr t) t k i).map VT.val).getD 0 := by rw [chosen_eq e]; rfl
theorem nonAt_chosen {t : STree} {q : VT × VT} (e : pairA (w.sr t) t = some q) (k i : Nat) :
    nonAt t.height q k i = ((chosenA (w.sr t) t k i).map nonceOf).getD 0 := by rw [chosen_eq e]; rfl

theorem xor_lt {i n : Nat} (h : i < 2 ^ (n + 1)) : i ^^^ 1 < 2 ^ (n + 1) := by
  rw [pow_succ, Nat.mul_comm] at h ⊢; exact S2795.Red.xor_one_lt h

/-- Path and nonce of leaf `lf`, above its sibling. -/
theorem ht_open {l tree lf : Nat} (hl : l < 4) (ht : tree < 2 ^ htTreeBits l) (hlf : lf < htN l) {q : VT × VT}
    (e : pairA (w.sr (.ht ⟨l, hl⟩ ⟨tree, ht⟩)) (.ht ⟨l, hl⟩ ⟨tree, ht⟩) = some q) (hq : FitsPair (STree.ht ⟨l, hl⟩ ⟨tree, ht⟩).shape q) :
    openPair q (leafRoute l lf) = ((List.range (lvls l lf + 1)).map fun j => (hval w).nd l tree (shallow l lf + 1 + j) (leafIdx l lf / 2 ^ (j + 1) ^^^ 1),
      (hval w).nc l tree (shallow l lf) (leafIdx l lf / 2)) := by
  obtain ⟨_, _, _, h4, h5⟩ := leaf_nums l hl lf hlf
  have h6 := (leafIdx_top l hl lf hlf).2
  have h7 := (tree_nums l hl).1
  have h8 : 9 ≤ htHeight l := by unfold htHeight; split <;> decide
  have ed : ∀ j, leafIdx l lf / 2 / 2 ^ j = leafIdx l lf / 2 ^ (j + 1) := fun j => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hlt : ∀ j ≤ lvls l lf, leafIdx l lf / 2 ^ (j + 1) < 2 ^ (htHeight l - (shallow l lf + 1 + j)) := fun j hj => by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, show j + 1 + (htHeight l - (shallow l lf + 1 + j)) = htHeight l - shallow l lf by omega]; exact h4
  unfold leafRoute
  rw [lvls_len]
  refine (open_path (H := htHeight l) (k := shallow l lf + 1) (by omega) fun j hj => ?_).trans ?_
  · rw [ed (j + 1)]
    have hj2 := hlt (j + 1) (by omega)
    have hh : (STree.ht ⟨l, hl⟩ ⟨tree, ht⟩).HasNode (shallow l lf + 1 + 1 + j) (leafIdx l lf / 2 ^ (j + 1 + 1)) :=
      ⟨by change _ < htHeight l; omega, by rw [show shallow l lf + 1 + 1 + j = shallow l lf + 1 + (j + 1) by omega]; exact hj2, .inl (by omega)⟩
    obtain ⟨x, ex, _, hx⟩ := node_fit hq hh
    obtain ⟨v, a, b, rfl⟩ := hx (dif_neg fun a => by
      have := a.1
      change (_ ∧ _ < htDeep l) ∨ (_ ∧ htDeep l / 2 ≤ _) at this
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have e4 : leafIdx l lf / 2 ^ (0 + 1 + 1) = leafIdx l lf / 4 := rfl
        rw [e4] at this; omega
      · omega)
    exact ⟨v, a, b, ex⟩
  · refine Prod.ext (List.map_congr_left fun j hj => ?_) ?_
    · have hj : j ≤ lvls l lf := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
      have hh : (STree.ht ⟨l, hl⟩ ⟨tree, ht⟩).HasNode (shallow l lf + 1 + j) (leafIdx l lf / 2 ^ (j + 1) ^^^ 1) := by
        refine ⟨by change _ < htHeight l; omega, ?_, ?_⟩
        · change _ < 2 ^ (htHeight l - _)
          have := hlt j hj
          rw [show htHeight l - (shallow l lf + 1 + j) = htHeight l - (shallow l lf + 1 + j) - 1 + 1 by omega] at this ⊢
          exact xor_lt this
        · change 2 ≤ _ ∨ _ ∧ _ < htDeep l
          by_cases h : shallow l lf + 1 + j = 1
          · obtain rfl : j = 0 := by omega
            refine .inr ⟨h, ?_⟩
            rw [S2795.Red.sib_eq, Nat.zero_add, pow_one]; split_ifs <;> omega
          · exact .inl (by omega)
      have a : (hval w).nd l tree (shallow l lf + 1 + j) (leafIdx l lf / 2 ^ (j + 1) ^^^ 1) = ndOf w ⟨l, hl⟩ ⟨tree, ht⟩ _ _ := dif_pos ⟨hl, ht⟩
      obtain ⟨x, ex, _⟩ := node_fit hq hh
      rw [a, ndOf, if_pos hh, ed, chosen_eq e, ex, valAt]
      change ((subAt (STree.ht ⟨l, hl⟩ ⟨tree, ht⟩).height q _ _).map VT.val).getD 0 = _
      rw [ex]; rfl
    · have a : (hval w).nc l tree (shallow l lf) (leafIdx l lf / 2) = _ := dif_pos ⟨hl, ht⟩
      rw [a]; exact nonAt_chosen e _ _

/-- Path and nonce of a round-0 owner. -/
theorem fts_open (pos : PosN) {o : Nat} (ho' : o < nOwners (posU pos.val) 0) {q : VT × VT} (e : pairA (w.sr (.fts pos)) (.fts pos) = some q)
    (hq : FitsPair (STree.fts pos).shape q) : openPair q (route (posULog pos.val) o) =
      ((List.range (posULog pos.val)).map fun j => ((chosenA (w.sr (.fts pos)) (.fts pos) j (o / 2 ^ j ^^^ 1)).map VT.val).getD 0,
        ((chosenA (w.sr (.fts pos)) (.fts pos) 0 o).map nonceOf).getD 0) := by
  have ho : o < 2 ^ posULog pos.val := ho'
  obtain ⟨m, hm⟩ : ∃ m, posULog pos.val = m + 1 := ⟨posULog pos.val - 1, by unfold posULog; omega⟩
  have key := open_path (H := posULog pos.val) (p := q) (m := m) (k := 0) (i := o) (by omega) fun j hj => by
    have hh : (STree.fts pos).HasNode (0 + 1 + j) (o / 2 ^ (j + 1)) := by
      refine ⟨by omega, Nat.div_lt_of_lt_mul ?_⟩
      rw [← pow_add, show j + 1 + (posULog pos.val - (0 + 1 + j)) = posULog pos.val by omega]; exact ho
    obtain ⟨x, ex, _, hx⟩ := node_fit hq hh
    obtain ⟨v, a, b, rfl⟩ := hx (by rw [show 0 + 1 + j = j + 1 by omega]; exact top_in pos j _)
    exact ⟨v, a, b, ex⟩
  rw [← hm] at key
  rw [key]
  refine Prod.ext (List.map_congr_left fun j _ => ?_) (nonAt_chosen e 0 o)
  rw [Nat.zero_add]; exact valAt_chosen e _ _

/-- The sibling of a round-0 owner's path at height `j` is a node of the few-time tree. -/
theorem fts_sib (pos : PosN) {o j : Nat} (ho' : o < nOwners (posU pos.val) 0) (hj : j < posULog pos.val) :
    (STree.fts pos).HasNode j (o / 2 ^ j ^^^ 1) := by
  have ho : o < 2 ^ posULog pos.val := ho'
  obtain ⟨n, hn⟩ : ∃ n, posULog pos.val - j = n + 1 := ⟨posULog pos.val - j - 1, by omega⟩
  refine ⟨hj, ?_⟩
  rw [hn]
  refine xor_lt (Nat.div_lt_of_lt_mul ?_)
  rw [← pow_add, show j + (n + 1) = posULog pos.val by omega]; exact ho

/-! ### Parts of a signature -/

theorem mkSig_congr (r : MRVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
  have hs : sentNodes f o = sentNodes f o' := by
    unfold sentNodes; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold mkSig
  rw [hs, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  congr 1
  · exact funext fun l => by rw [h l.val l.isLt]
  · exact funext fun t => by
      split_ifs with ht
      · rw [h t.val ht]
      · rfl
  · exact funext fun l => by rw [h l.val l.isLt]

theorem layer_plant {W : CWords} {sw : Words} (hA : AllFound w) (hW : ∀ l p, (W (wotsLeafAt l p)).isSome → Found w (wotsLeafAt l p).sub) (p : HTPos) {l : Nat} (hl : l < 4)
    (hs : sw (wotsLeafAt ⟨l, hl⟩ p) = (W (wotsLeafAt ⟨l, hl⟩ p)).map Prod.snd) (ha : AliveAt W p) :
    layerOut w (wotsLeafAt ⟨l, hl⟩ p) ((W (wotsLeafAt ⟨l, hl⟩ p)).getD (0, [])) = honestLayer (hval w) (swOf sw) (scOf W) p l := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ha ⟨l, hl⟩)
  have hf : Found w (tAt p hl) := by
    by_cases h3 : l = 3
    · subst h3
      rw [show tAt p hl = topTree from congrArg (STree.ht 3) (Fin.ext (tree_three p))]; exact hA.top
    · have := hW _ _ (ha ⟨l + 1, by omega⟩)
      rwa [sub_succ' p (by omega)] at this
  obtain ⟨q, e, hq⟩ := hf
  obtain ⟨_, h2, h3, _, _⟩ := leaf_nums l hl _ (Red.leafAt_lt p hl)
  have hp := ht_open hl (htTree_lt hl (HTPos.nat_lt p)) (Red.leafAt_lt p hl) e hq
  have hsib : (leafVals w.vals ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩).getD (leafAtIdx l (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) ^^^ 1)) 0 =
      (hval w).auth0 p l := by
    have e' : auth0Site (wotsLeafAt ⟨l, hl⟩ p) = .htLeaf ⟨l, hl⟩ ⟨htTree l p.nat, htTree_lt hl (HTPos.nat_lt p)⟩ ⟨p.leafAt l ^^^ 1, h3⟩ := dif_pos h3
    rw [auth0_at p hl, h2, e']; exact leafVals_getD _ ⟨l, hl⟩ _ h3
  have e1 : pairA (w.sr (.ht (wotsLeafAt ⟨l, hl⟩ p).l (wotsLeafAt ⟨l, hl⟩ p).tree)) (.ht (wotsLeafAt ⟨l, hl⟩ p).l (wotsLeafAt ⟨l, hl⟩ p).tree) = some q := e
  unfold layerOut honestLayer
  dsimp only
  rw [hx, e1, scOf_at p hl, swOf_at p hl, hs, hx]
  simp only [Option.getD_some, Option.map_some, LayerOut.mk.injEq]
  refine ⟨trivial, congrArg Prod.snd hp, ?_, ?_, ?_⟩
  · refine List.ext_getElem (by simp [wotsLeafAt]) fun c h1 h2 => ?_
    have hc : c < htL l := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact (cv_at w p hl hc (Nat.sub_le _ _)).symm
  · exact congrArg₂ List.cons hsib (congrArg Prod.fst hp)
  · by_cases h : l = 3
    · rw [if_pos h]; exact if_pos h
    · rw [if_neg h]
      refine (if_neg h).trans ?_
      have := msg_at hA p (l := l + 1) (by omega) (hW _ _ (ha _))
      unfold msgPair at this
      rw [sub_succ' p (by omega), topA, e] at this
      exact Option.some.inj this

theorem fts_plant (hA : AllFound w) (g : GoodDigest) (hf : Found w (.fts (posFin g.pos))) : ftsOut w g = honestFts (hval w) g := by
  obtain ⟨q, e, hq⟩ := id hf
  have ho : ∀ r < 15, g.owner r < nOwners (posU g.pos.nat) r := fun r hr => by rw [posU_nat]; exact own_lt g hr
  have hp := fts_open (posFin g.pos) (o := g.owner 0) (ho 0 (by decide)) e hq
  have hu : posULog (posFin g.pos).val = g.pos.uLog := uLog_nat g.pos
  rw [hu] at hp
  have hm := msg_at hA g.pos (l := 0) (by decide) (by rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, sub_zero']; exact hf)
  unfold msgPair at hm
  rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, sub_zero', topA, e] at hm
  unfold ftsOut honestFts
  dsimp only
  rw [e]
  simp only [Option.getD_some, FtsOut.mk.injEq]
  refine ⟨Option.some.inj hm, ?_, ?_, ?_, ?_⟩
  · have h1 : g.owner 14 < 512 := lt_of_lt_of_le (ho 14 (by decide)) (nOwners_posU_le _ _)
    have h2 : g.ch.leaf 14 < 4 := CodeW.Mean.leaf_lt g.ch 14
    rw [gv_at w g.pos h1 h2 (Nat.sub_le _ _)]; exact dif_pos ⟨h1, h2, Nat.sub_le _ _⟩
  · simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun r hr => List.map_congr_left fun d hd => ?_)
    have hr := List.mem_range.1 hr
    have hd := List.mem_range.1 hd
    have hi : g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
      refine xor_lt (Nat.div_lt_of_lt_mul ?_)
      rw [← pow_add, show roundL r - 1 - d + (d + 1) = roundL r by omega]; exact CodeW.Mean.leaf_lt g.ch r
    rw [ed_at w g.pos hr (ho r hr) hd hi (Nat.sub_le _ _)]; exact dif_pos ⟨hr, ho r hr, hd, hi⟩
  · rw [hp]
    refine List.map_congr_left fun j hj => ?_
    rw [tr_at w g.pos]
    obtain ⟨x, ex, -⟩ := hf.node (fts_sib (posFin g.pos) (ho 0 (by decide)) (by rw [hu]; exact List.mem_range.1 hj))
    rw [ex]; rfl
  · rw [hp]; exact (rn_at w g.pos _).symm

/-- **The signature of the plant is the honest one.** -/
theorem sig_plant {W : CWords} {sw : Words} (hA : AllFound w) (hW : ∀ l p, (W (wotsLeafAt l p)).isSome → Found w (wotsLeafAt l p).sub) (r : MRVal) (g : GoodDigest)
    (hs : ∀ l, sw (wotsLeafAt l g.pos) = (W (wotsLeafAt l g.pos)).map Prod.snd) (ha : AliveAt W g.pos) :
    sigOf w W r g = encodeSig (honestSig (hval w) (swOf sw) (scOf W) r g) := by
  unfold sigOf honestSig
  rw [fts_plant hA g (sub_zero' g.pos ▸ hW 0 g.pos (ha 0))]
  refine congrArg encodeSig (mkSig_congr _ _ _ fun l hl => ?_)
  rw [dif_pos hl, layer_plant hA hW g.pos hl (hs _) ha]
  interval_cases l <;> rfl

/-- The carry of the top sibling. -/
theorem carry_plant (hA : AllFound w) {lf3 : Nat} (h : lf3 < htN 3) : carryOf (hval w) lf3 = l3CarryOf w.sr lf3 := by
  obtain ⟨q, e, hq⟩ := hA.top
  have hp := ht_open (by decide) (by decide) h e hq
  unfold l3CarryOf carryOf
  rw [← pairA_none up_top, e, Option.getD_some, topSib, authPath]
  dsimp only
  rw [hp, List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, List.getLastD_concat, (leafIdx_top 3 (by decide) _ h).2]
  rfl

theorem digest_congr {f f' : Nat → Nat} (h : ∀ i < htN 3, f i = f' i) (a : BitVec 256) : decodeHMsgTarget f a = decodeHMsgTarget f' a := by
  unfold decodeHMsgTarget
  rcases decodeHMsg a with _ | ⟨gd, c⟩
  · rfl
  · dsimp only; rw [h _ gd.pos.lf3.isLt]
end

/-! ### Frames -/

theorem rootQuery_inj {a b a' b' : Node} (h : rootQuery a b = rootQuery a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, -, -, -, -, -, -, e⟩ := wireCircuit_inj (hb1 := by decide) (hb2 := by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp) h
  simpa using e
theorem rootFrame_rootQuery (p : Node × Node) : rootFrame (rootQuery p.1 p.2) = some p :=
  decodeBy_eq (f := fun a : Node × Node => rootQuery a.1 a.2) (a := p) (fun _ _ _ _ e => Prod.ext_iff.2 (rootQuery_inj e)) trivial
theorem nodeFrame_q {c : NodeCall} (h : c.Ok) : nodeFrame c.q = some c := decodeBy_eq (fun _ _ ha hb e => nodeCall_inj ha hb e) h
theorem frame_siteQuery (s : Site) (xs : List Node) (h : xs.length = (parents s).length)
    (hv : s.virtual = false) : frame (siteQuery s xs) = some (s, xs) := by
  rw [frame_site s xs h, hv]
  rfl
theorem wotsFrame_wotsQuery (w : WotsLeaf) {c : Nat} (hc : c < 2 ^ 24) (lt rt : Node) : wotsFrame (wotsQuery w c lt rt) = some (w, c, lt, rt) :=
  decodeBy_eq (f := fun a : WotsLeaf × Nat × Node × Node => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2) (a := (w, c, lt, rt))
    (fun _ _ ha hb e => Prod.ext_iff.2 ((wotsQuery_inj ha hb e).imp_right fun h => Prod.ext_iff.2 (h.imp_right Prod.ext_iff.2))) hc

/-! ### Tags -/

theorem tag_site (s : Site) (xs : List Node) : queryTag (siteQuery s xs) = TAG_CIRCUIT := by cases s <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_node (c : NodeCall) : queryTag c.q = TAG_CIRCUIT := by
  obtain ⟨t, k, i, n, a, b⟩ := c
  cases t with
  | ht l tree => exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
  | fts pos =>
    change queryTag (if k = 0 then _ else _) = _
    split_ifs <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_root (a b : Node) : queryTag (rootQuery a b) = TAG_CIRCUIT := queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem tag_wots (w : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery w c a b) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _
theorem tag_prf (sk : BitVec 128) (a : PrfCall) : queryTag (prfQuery sk a) = TAG_PRF := by cases a <;> exact queryTag_wirePrf _ _ _ _ _ _


/-! ### The counter of the signer -/

/-- Every word before the one that the search returns is skipped. -/
theorem search_first {β : Type} {dec : BitVec 256 → Option β} {ok : β → Bool} {f : Nat → BitVec 256} {c : Nat} {v : β} : ∀ {fuel ctr k},
    searchV dec ok f fuel ctr k = some (c, v) → ∀ j, ctr ≤ j → j < c → ∀ u, dec (f j) = some u → ok u = false
  | 0, _, _, h => by cases h
  | fuel + 1, ctr, k, h => by
    intro j h1 h2 u hu
    unfold searchV at h
    rcases hd : dec (f ctr) with _ | w
    · rw [hd] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [hd] at hu; cases hu
      · exact search_first h j h1 h2 u hu
    · rw [hd] at h
      dsimp only at h
      split_ifs at h with hw
      · have := congrArg Prod.fst (Option.some.inj h); dsimp only at this; omega
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [hd] at hu; rw [← Option.some.inj hu]; simpa using hw
        · rcases k with _ | k
          · cases h
          · exact search_first h j h1 h2 u hu

/-- A counter that the signer reads and that gives the signed word is the signed counter. -/
theorem ctr_alone {l c c' : Nat} {f : Nat → BitVec 256} {ds : List Nat} (hs : searchRaw l f = some (c', ds)) (hr : Reads l f c)
    (hd : decodeHWotsTarget l 0 (f c) = some ds) : c = c' := by
  unfold searchRaw at hs
  obtain ⟨n, _, e, _, _, hk, hn⟩ := searchV_some hs
  rcases Nat.lt_trichotomy c c' with h | h | h
  · have := search_first hs c (Nat.zero_le _) h ds hd
    rw [hk] at this; cases this
  · exact h
  · exact absurd hr.2 (hn c (by omega))

theorem words_ok {w : Plant} {raw : CtrTab} {f : WotsLeaf} {ds : List Nat} (e : (wordsOf w.sr raw).words f = some ds) : WotsOK f.l.val ds := by
  obtain ⟨⟨c, ds'⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ds, e2, e3⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨-, _, _, _, _, hd⟩ := wordU_spec w.vals e2
  rw [← (Prod.mk.inj e3).2]; exact Bud.target_ok f.l.isLt hd

theorem signed_some {T : Words} {sd : List GoodDigest} {f : WotsLeaf} {ds : List Nat} (h : signedWords T sd f = some ds) : T f = some ds := by
  unfold signedWords at h; split_ifs at h; exact h
theorem signed_at {T : Words} {sd : List GoodDigest} {g : GoodDigest} (hg : g ∈ sd) (l : Fin 4) : signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) :=
  if_pos ⟨g, hg, rfl⟩

/-! ### Single calls -/

theorem not_hMsg {q : Query} (h : queryTag q ≠ TAG_H_MSG) : ¬ (hMsgFrameM q).isSome := fun a => by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 a
  exact h (queryTag_of_hMsgFrameM e)
theorem wots_frames (f : WotsLeaf) {c : Nat} (hc : c < 2 ^ 24) (a b : Node) : frame (wotsQuery f c a b) = none ∧ nodeFrame (wotsQuery f c a b) = none ∧
    rootFrame (wotsQuery f c a b) = none ∧ prfAny (wotsQuery f c a b) = none ∧ prfMsgFrame (wotsQuery f c a b) = none := by
  have e := wotsFrame_wotsQuery f hc a b
  obtain ⟨h1, h2, h3⟩ := frames_apart (wotsQuery f c a b)
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_, Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_,
    Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_, Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_, Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_⟩
  · have := (h1 (by rw [hx]; rfl)).2.2; rw [e] at this; cases this
  · have := (h2 (by rw [hx]; rfl)).2; rw [e] at this; cases this
  · have := h3 (by rw [hx]; rfl); rw [e] at this; cases this
  · have := (decodeBy_spec hx).2
    exact absurd ((congrArg queryTag this).symm.trans (tag_prf _ _)) (by rw [tag_wots]; decide)
  · exact absurd (queryTag_of_prfMsgFrame hx) (by rw [tag_wots]; decide)

/-- An open source must use the common canonical pair and disclose both parents. -/
private theorem source_open {w : Plant} {raw : CtrTab} {sd : List GoodDigest} {sw : Words}
    {s a : Site} {xs : List Node} (hx : xs.length = (parents s).length)
    (hv : a.virtual = false) (hp : parents a = parents s)
    (ho : (openAns w raw sd sw (siteQuery a xs)).isSome) :
    xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s := by
  unfold openAns at ho
  rw [frame_siteQuery a xs (by rw [hp, hx]) hv] at ho
  dsimp only at ho
  split_ifs at ho with hcanon
  · simpa only [InOpen, hp] using hcanon
  · cases ho

theorem _root_.ShrincsGolfCandidate.S2769.Red.syn_checked (w : Plant) (raw : CtrTab) (st : DetSt) (h : Hash)
    (s a b : Site) (hs : s.sources = some (a, b)) (tp : Node × Node)
    (hne : [tp.1, tp.2] ≠ (parents s).map (labelNode w.vals))
    (hk : ∀ q ∈ mergeQueries s tp,
      (openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q).isSome ∨
      ∃ ch ∈ st.checks, ch.2.2.1 = q ∧ ch.2.2.2 = h q) :
    ∀ q ∈ mergeQueries s tp, ∃ ch ∈ st.checks, ch.2.2.1 = q ∧ ch.2.2.2 = h q := by
  have hx : [tp.1, tp.2].length = (parents s).length := by
    cases s with
    | bgsMerge => rfl
    | _ => cases hs
  obtain ⟨va, vb, _, ha, hb, _⟩ := Site.sources_ok hs
  intro q hq
  refine (hk q hq).resolve_left fun ho => hne ?_
  simp only [mergeQueries, Site.readSites, hs, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (source_open hx va ha ho).1
  · exact (source_open hx vb hb ho).1

theorem _root_.ShrincsGolfCandidate.S2769.Red.struck_syn (w : Plant) (checks : List Check) (h : Hash)
    (s a b : Site) (hs : s.sources = some (a, b)) (tp : Node × Node)
    (hc : ∀ q ∈ mergeQueries s tp, ∃ ch ∈ checks, ch.2.2.1 = q ∧ ch.2.2.2 = h q)
    (he : mergeEval h s tp = labelNode w.vals (.inr s)) : SynHit w checks := by
  obtain ⟨ca, ma, qa, ea⟩ := hc (siteQuery a [tp.1, tp.2]) (by simp [mergeQueries, Site.readSites, hs])
  obtain ⟨cb, mb, qb, eb⟩ := hc (siteQuery b [tp.1, tp.2]) (by simp [mergeQueries, Site.readSites, hs])
  refine ⟨s, a, b, tp, hs, ca, ma, cb, mb, qa, qb, ?_⟩
  rw [ea, eb]
  simpa only [mergeEval, siteValue, hs] using he

/-- If the common pair is not an open canonical input, each source is recorded with its answer. -/
theorem syn_recorded (h : Hash) (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words)
    (checks : List Check) (s a : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (hv : a.virtual = false) (hp : parents a = parents s)
    (hn : ¬ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd sw s))
    (hc : ∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1)
    (hk : (openAns w raw sd sw (siteQuery a xs)).isSome ∨ (hMsgFrameM (siteQuery a xs)).isSome ∨
      ∃ ch ∈ checks, ch.2.2.1 = siteQuery a xs) :
    ∃ ch ∈ checks, ch.2.2.1 = siteQuery a xs ∧ ch.2.2.2 = h (siteQuery a xs) := by
  rcases hk with ho | hm | ⟨ch, hm, he⟩
  · exact (hn (source_open hx hv hp ho)).elim
  · exact absurd hm (not_hMsg (by rw [tag_site]; decide))
  · exact ⟨ch, hm, he, by rw [hc ch hm, he]⟩

section
variable {w : Plant} {raw : CtrTab} {pa : PrfTab} (pm : MsgTab) (base : Hash) {sd : List GoodDigest} {checks : List Check} {Q : Query → Prop}

/-- **A call that hits an honest value is the honest open call, or a bad check.** -/
theorem hits_plant (hO : ∀ sd sw q a, openAns w raw sd sw q = some a → planted w.key (w.tab pa pm raw) base q = a)
    (hc : ∀ ch ∈ checks, ch.2.2.2 = planted w.key (w.tab pa pm raw) base ch.2.2.1)
    (hQ : ∀ q, Q q → (openAns w raw sd (signedWords (wordsOf w.sr raw).words sd) q).isSome ∨ (hMsgFrameM q).isSome ∨ ∃ ch ∈ checks, ch.2.2.1 = q) :
    Hits (planted w.key (w.tab pa pm raw) base) w (wordsOf w.sr raw) sd (signedWords (wordsOf w.sr raw).words sd)
      ((((∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks) ∨ J8.RootHit w checks) ∨ SynHit w checks) Q where
  site s xs hx hq hit hd hv := by
    have hf := frame_siteQuery s xs hx hv
    rcases hQ _ hq with ho | hm | ⟨ch, hch, e⟩
    · refine .inr ?_
      unfold openAns at ho
      rw [hf] at ho
      dsimp only at ho
      split_ifs at ho with h
      · exact h
      · cases ho
    · exact absurd hm (not_hMsg (by rw [tag_site]; decide))
    · refine .inl (.inl (.inl (.inl ⟨ch, hch, ?_⟩)))
      unfold Check.bad queryBad
      rw [hc ch hch, e, hf]; exact .inr ⟨hd, hit⟩
  syn s a b tp hs hx hqa hqb hit := by
    by_cases ho : [tp.1, tp.2] = (parents s).map (labelNode w.vals) ∧
        InOpen sd (signedWords (wordsOf w.sr raw).words sd) s
    · exact .inr ho
    obtain ⟨va, vb, _, ha, hb, _⟩ := Site.sources_ok hs
    refine .inl (.inr (struck_syn w checks (planted w.key (w.tab pa pm raw) base) s a b hs tp ?_ ?_))
    · intro q hq
      simp only [mergeQueries, Site.readSites, hs, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact syn_recorded _ w raw sd _ checks s a _ hx va ha ho hc (hQ _ hqa)
      · exact syn_recorded _ w raw sd _ checks s b _ hx vb hb ho hc (hQ _ hqb)
    · simpa only [mergeEval, siteValue, hs] using hit
  dleaf m xs hx hq hq2 hit := by
    have hf := frame_siteQuery m.site xs hx rfl
    rcases hQ _ hq with ho | hm | ⟨ch, hch, e⟩
    · refine .inr ?_
      unfold openAns at ho
      rw [hf] at ho
      dsimp only at ho
      split_ifs at ho with h
      · exact h
      · cases ho
    · exact absurd hm (not_hMsg (by rw [tag_site]; decide))
    · have ey : ch.2.2.2 = planted w.key (w.tab pa pm raw) base (siteQuery m.site xs) := by rw [hc ch hch, e]
      refine .inl (.inl (.inl (.inr ⟨m, ch, hch, ?_, ?_⟩)))
      · unfold repFirstStep; rw [e, hf]; dsimp only; rw [MidN.ofSite_site]; rfl
      rcases hQ _ hq2 with ho2 | hm2 | ⟨ch', hch', e'⟩
      · left
        have hl := PkACD.leafFrame_wireLeaf2 m (planted w.key (w.tab pa pm raw) base (siteQuery m.site xs))
        obtain ⟨n1, n2, n3, n4, -, -⟩ := PkACD.leafFrame_apart hl
        unfold openAns at ho2
        rw [n1, n2, n3, n4, hl] at ho2
        dsimp only at ho2
        split_ifs at ho2 with h2
        · rw [ey]; exact h2.1
        · cases ho2
      · exact absurd hm2 (not_hMsg (by rw [PkACD.queryTag_wireLeaf2]; decide))
      · right
        refine ⟨ch', hch', by rw [e', ← ey]; exact PkACD.leafFrame_wireLeaf2 m _, ?_⟩
        rw [hc ch' hch', e']; exact hit
  node c x hk hq hx hit := by
    have hn := nodeFrame_q hk
    have hf : frame c.q = none := Option.eq_none_iff_forall_ne_some.2 fun y hy => by
      have := ((frames_apart c.q).1 (by rw [hy]; rfl)).1; rw [hn] at this; cases this
    rcases hQ _ hq with ho | hm | ⟨ch, hch, e⟩
    · refine .inr ?_
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ho
      have he := hO _ _ _ _ ha
      unfold openAns at ha
      rw [hf, hn] at ha
      dsimp only at ha
      split_ifs at ha with h
      refine ⟨h.1.2, chosenA_alone hk hx h.2.choose_spec ?_⟩
      rw [Option.some.inj ha, ← he]; exact hit
    · exact absurd hm (not_hMsg (by rw [tag_node]; decide))
    · refine .inl (.inl (.inl (.inl ⟨ch, hch, ?_⟩)))
      unfold Check.bad queryBad
      rw [hc ch hch, e, hf, hn]; exact .inr ⟨x, hx, hit⟩
  root p hq hit := by
    by_cases he : p = rootPair w.sr
    · exact .inr he
    · exact .inl (.inl (.inr (J8.rootHit_of_recorded_chain w raw checks sd
        (signedWords (wordsOf w.sr raw).words sd) _ p hc (fun q hmem => hQ q (hq q hmem)) hit he)))
  ctr f c m ds hc24 hq hs hit := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := wots_frames f hc24 m.1 m.2
    have h6 := wotsFrame_wotsQuery f hc24 m.1 m.2
    have hT := signed_some hs
    rcases hQ _ hq with ho | hm | ⟨ch, hch, e⟩
    · refine .inr ?_
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ho
      have he := hO _ _ _ _ ha
      unfold openAns at ha
      rw [h1, h2, h3, h6] at ha
      dsimp only at ha
      have hl : auth0CarryOf w.vals f < htCarryT f.l.val := Nat.mod_lt _ ((by decide : ∀ l : Fin 4, 0 < htCarryT l.val) f.l)
      split_ifs at ha with h
      rw [he, ← Option.some.inj ha, decode_shiftAns f.l hl] at hit
      have hj := h.2.choose_spec
      generalize h.2.choose = j at hj hit
      obtain ⟨⟨c', ds'⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 hT
      rw [e1]
      unfold wordsOf at e1
      obtain ⟨ds, e2, e3⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
      rcases callsOf_ok (List.mem_of_getElem? hj) with ⟨d, -, -, hd⟩ | ⟨w', a', b', hu, e⟩
      · exact absurd ((tag_node d).symm.trans ((congrArg queryTag hd).trans (tag_wots f c _ _))) (by decide)
      · obtain ⟨-, rfl, -, -⟩ := wotsQuery_inj hc24 (by decide) e
        refine ⟨rfl, ?_⟩
        rw [callsOf_some (sub_up f)] at hj
        rw [msgPair, topA, pairA_some (sub_up f)]
        exact accepted w.vals hj (by change Option.any _ _ = true; rw [hit]; exact (wordU_spec w.vals e2).1)
    · exact absurd hm (not_hMsg (by rw [tag_wots]; decide))
    · refine .inl (.inl (.inl (.inl ⟨ch, hch, ?_⟩)))
      unfold Check.bad queryBad
      rw [hc ch hch, e, h1, h2, h3, h4, h5, h6]; exact .inr ⟨ds, hT, hit⟩

end

section
variable {w : Plant}

open Classical in
theorem found_plant (t : STree) (h : (pairA (w.sr t) t).isSome) : Found w t := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 h
  refine ⟨q, e, fitsPair_good (pairA_good w.vals (h := fun q => stream (w.sr t) ((callsOf w.vals (w.sr t) t).idxOf q)) e fun i q c hq _ _ => ?_)⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  rw [(callsOf_once w.vals (w.sr t) t).idxOf_getElem]
theorem allFound (hT : TreesOk w.sr) : AllFound w where
  top := found_plant _ (by rw [pairA_none up_top]; exact hT)
/-- A leaf with a word signs a pair. -/
theorem word_found {raw : CtrTab} (_hA : AllFound w) (l : Fin 4) (p : HTPos) (h : (wordsOf w.sr raw (wotsLeafAt l p)).isSome) : Found w (wotsLeafAt l p).sub := by
  unfold wordsOf at h
  rw [Option.isSome_map, wordU_isSome, ← pairA_some (sub_up _)] at h
  exact found_plant _ h
end

/-! ### X1 -/

/-- X1. **A verifying pair that the signer did not send** gives a bad check or a covered new digest. -/
theorem extract {w : Plant} {raw : CtrTab} {pa : PrfTab} (pm : MsgTab) (base : Hash)
    (hO : ∀ sd sw q a, openAns w raw sd sw q = some a → planted w.key (w.tab pa pm raw) base q = a) (hT : TreesOk w.sr) (sigs : List Signed)
    (checks : List Check) (msg : Message) (sig : Sig) :
    let h := planted w.key (w.tab pa pm raw) base
    let sd := digests sigs
    let sw := signedWords (wordsOf w.sr raw).words sd
    let V := verifyIdeal (w.pk) msg sig
    (∀ x ∈ sigs, AliveAt (wordsOf w.sr raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) →
    (∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords (wordsOf w.sr raw).words ch.1) →
    evalWithAnswerFn h V = true → (∀ x ∈ sigs, (x.1, sigOf w (wordsOf w.sr raw) x.2.1 x.2.2) ≠ (msg, sig)) →
    (∀ q ∈ S2795.Red.asked h V, (openAns w raw sd sw q).isSome ∨ (hMsgFrameM q).isSome ∨ ∃ ch ∈ checks, ch.2.2.1 = q) →
    ((((∃ ch ∈ checks, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w checks) ∨ J8.RootHit w checks) ∨ SynHit w checks) ∨ ∃ r g, wireHMsg (widen r) msg ∈ S2795.Red.asked h V ∧
      decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen r) msg)) = some g ∧ covL sd g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧ ∀ x ∈ sigs, ¬ (x.1 = msg ∧ x.2.1 = r) := by
  intro h sd sw V hsig hch hver hne hq
  have hA := allFound hT
  have hcar : ∀ a, decodeHMsgTarget (carryOf (hval w)) a = decodeHMsgTarget (l3CarryOf w.sr) a := digest_congr fun i hi => carry_plant hA hi
  have hok : ∀ l tree lf ds, swOf sw l tree lf = some ds → WotsOK l ds := fun l tree lf ds e => by
    unfold swOf at e
    split_ifs at e with hl
    exact words_ok (signed_some e)
  rcases verify_extract (v := hval w) (sd := sd) (sw := swOf sw) (sc := scOf (wordsOf w.sr raw)) hok hver with hs | ⟨r, g, hr, hd, hcov, hal, _, hse⟩
  · refine .inl (no_strike hA found_plant (fun l p hs => word_found (raw := raw) hA l p ?_) (hits_plant pm base hO (fun ch hc => (hch ch hc).1) hq) hs)
    obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨x, e1, _⟩ := Option.map_eq_some_iff.1 (signed_some e)
    rw [e1]; rfl
  · rw [hcar] at hd
    have ha : AliveAt (wordsOf w.sr raw) g.pos := fun l => by
      have := hal l.val l.isLt
      rw [swOf_at g.pos l.isLt] at this
      obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 this
      obtain ⟨x, e1, _⟩ := Option.map_eq_some_iff.1 (signed_some e)
      rw [e1]; rfl
    refine .inr ⟨r, g, hr, hd, hcov, ha, fun x hx => ?_⟩
    rintro ⟨rfl, rfl⟩
    obtain ⟨_, hd'⟩ := hsig x hx
    obtain rfl : x.2.2 = g := Option.some.inj (hd'.symm.trans hd)
    refine hne x hx (Prod.ext rfl ?_)
    exact (sig_plant hA (word_found hA) x.2.1 x.2.2 (fun l => signed_at (List.mem_map.2 ⟨x, hx, rfl⟩) l) ha).trans hse.symm

end ShrincsGolfCandidate.S2769.Red.UBind
