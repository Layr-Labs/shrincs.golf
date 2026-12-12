import ShrincsGolfCandidate.Match.RedPlantOver3
import ShrincsGolfCandidate.Match.RedPkD

/-! # Programs on the planted hash when three counters are not sent (`UnsentPlantEval.lean`): P2 to P4 for `RedPlantOver4.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.PlantU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkACD
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (BIAS gameSk map_finRange)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_key {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : planted sk t base q = keyEnc t k (t k) := (plan sk).plant_some h base

/-- Call number `i` of the search in `x`, by the two kinds of trees. -/
theorem planted_srch {x : STree} {i : Nat} {q : Query} (hq : (callsOf t.vals (t.sr x) x)[i]? = some q) :
    (x.up = none → planted sk t base q = stream (t.sr x) i) ∧ ∀ w, x.up = some w → planted sk t base q = Unsent4.encU t.vals w q (stream (t.sr x) i) := by
  have hi : i < TIMES := (List.getElem?_eq_some_iff.1 hq).1.trans_le (callsOf_len t.vals (t.sr x) x)
  have hk : keyLoc sk t (.srch x ⟨i, hi⟩) = some q := hq
  have hs : stream (t.sr x) i = t (.srch x ⟨i, hi⟩) := stream_val _ hi
  rw [hs, planted_key sk t base hk]
  refine ⟨fun hu => ?_, fun w hu => ?_⟩ <;> simp only [keyEnc, hu, hq, Equiv.refl_apply]

theorem sites : SiteAgrees (planted sk t base) t.vals := fun s => by
  by_cases hv : s.virtual = true
  · cases s with
    | bgsMerge p r o x => simp only [siteAns, if_pos hv]
    | _ => cases hv
  have loc : keyLoc sk t (.site s) = some (t.siteQ s) := by
    rw [keyLoc_site, if_neg hv]
  rcases siteQ_cases t s with ⟨hq, hn⟩ | ⟨m, rfl, hq⟩
  · rw [siteAns_of_single _ _ _ (Bool.eq_false_iff.mpr hv) fun l tree lf e => by
      subst e
      cases hd : DBL l.val
      · rfl
      · exact (hn ⟨⟨l, hd⟩, tree, lf⟩ rfl).elim]
    exact planted_key sk t base (k := .site s) (loc.trans (congrArg some hq))
  · obtain ⟨⟨l, hd⟩, tree, lf⟩ := m
    have e1 : planted sk t base (canonicalQuery t.vals (.htLeaf l tree lf)) = t (.mid ⟨⟨l, hd⟩, tree, lf⟩) := planted_key sk t base (k := .mid _) rfl
    show Scheme.Fold.leafAns (planted sk t base) l.val tree.val lf.val (planted sk t base (canonicalQuery t.vals (.htLeaf l tree lf))) = t (.site (.htLeaf l tree lf))
    rw [e1]
    simp only [Scheme.Fold.leafAns, hd, cond_true]
    exact planted_key sk t base (k := .site _) (loc.trans (congrArg some hq))

theorem search (x : STree) (hx : x.up = none) : evalWithAnswerFn (planted sk t base) (srchM (ctxOf t.vals x) x) = pairOf (t.sr x) x := by
  refine (PkB.eval_runS _ fun i q hq => ?_).trans (PkB.search_ctx _ _ _ _ (stream (t.sr x)))
  exact (planted_srch sk t base (x := x) (i := i) (q := q) (by rw [callsOf_none hx]; exact hq)).1 hx

theorem planted_U {w : WotsLeaf} (h0 : w.l.val ≠ 0) (j : Nat) (q : Query) (hq : (callsU (skipOK w.l.val) t.vals (stream (t.sr w.sub)) w)[j]? = some q) :
    planted sk t base q = Unsent4.encU t.vals w q (stream (t.sr w.sub) j) := by
  exact (planted_srch sk t base (x := w.sub) (i := j) (q := q) (by rw [callsOf_some (up_sub h0)]; exact hq)).2 w (up_sub h0)

theorem unsent (w : WotsLeaf) (h0 : w.l.val ≠ 0) :
    evalWithAnswerFn (planted sk t base) (realU (skipOK w.l.val) t.vals w) = pairU (skipOK w.l.val) (stream (t.sr w.sub)) w :=
  Unsent4.evalU (planted_U sk t base h0)

theorem word (w : WotsLeaf) (h0 : w.l.val ≠ 0) {p : VT × VT} (hp : pairU (skipOK w.l.val) (stream (t.sr w.sub)) w = some p) :
    decodeHWotsTarget w.l.val (auth0CarryOf t.vals w) (planted sk t base (msgQ w p.1.val p.2.val)) = wordU (skipOK w.l.val) (stream (t.sr w.sub)) w := by
  have e : Unsent4.encU t.vals w (msgQ w p.1.val p.2.val) = shiftAns w.l (auth0CarryOf t.vals w) := if_pos ⟨_, _, rfl⟩
  rw [planted_U sk t base h0 _ _ (Unsent4.last_call t.vals hp).1, e, Red.decode_shiftAns w.l (Unsent4.carry_lt t.vals w), Unsent4.wordU_eq t.vals hp]

theorem starts (l : Fin 4) (tree : TreeN l.val) : TreeStarts (planted sk t base) (skSeedOf sk) t.vals l tree := fun lf ci => by
  have hg : lf.val / 12 < nGrps l.val := by have := lf.isLt; unfold nGrps; omega
  change startOf (List.ofFn fun j : Fin (grpCoefs l.val (lf.val / 12)) => (coefsOf (grpCoefs l.val (lf.val / 12))
    (joinAns (List.ofFn fun c : Fin (grpCalls l.val (lf.val / 12)) => t (.prf (.ht l tree ⟨lf.val / 12, hg⟩ c))))).getD j.val 0 % P_F) lf.val ci.val = _
  rw [ofFn_coefsOf, coefsAt, ← map_finRange, List.ofFn_eq_map]
  congr 3
  exact List.map_congr_left fun c _ => (planted_key sk t base (k := .prf (.ht l tree ⟨lf.val / 12, hg⟩ c)) rfl).symm

/-- A whole tree that takes its first pair. -/
theorem tree (l : Fin 4) (tree : TreeN l.val) (hx : (STree.ht l tree).up = none) (pre : Option Pre) (ds : List Nat) (hd : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1)
    (hp : PreOk (planted sk t base) (skSeedOf sk) t.vals l tree pre) : evalWithAnswerFn (planted sk t base) (htTreeM (skSeedOf sk) l.val tree.val pre ds) =
      ⟨leafVals t.vals l tree, (List.range (htN l.val)).map fun lf => (leafOut t.vals l tree pre ds lf).2, pairOf (t.sr (.ht l tree)) (.ht l tree)⟩ := by
  have h1 : ((List.range (htN l.val)).map (leafOut t.vals l tree pre ds)).map Prod.fst = leafVals t.vals l tree := by rw [leafVals_eq, List.map_map]; rfl
  have h2 : evalWithAnswerFn (planted sk t base) (searchM (htCtx l.val tree.val (leafVals t.vals l tree)) (htShape l.val) (htHeight l.val)) = _ := search sk t base (.ht l tree) hx
  rw [htTreeM, evalWithAnswerFn_bind, eval_htLeavesM (sites sk t base) (skSeedOf sk) l tree pre ds (starts sk t base l tree) hd hp, evalWithAnswerFn_bind, h1, h2,
    evalWithAnswerFn_pure, List.map_map]
  rfl

theorem keygen : evalWithAnswerFn (planted sk t base) (keygenIdeal sk) =
    pkRootOf (rootPair t.sr) (t (.rootRep 1)) := by
  have hk : keygenIdeal sk = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun o =>
    pkChainM ((o.top.map nodesOf).getD (0, 0)) := rfl
  rw [hk, evalWithAnswerFn_bind, tree sk t base 3 ⟨0, by decide⟩ up_top none [] (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp), PkACD.pkChainM_eval]
  have e : planted sk t base (rootQuery (rootPair t.sr).1 (rootPair t.sr).2) = t .root := planted_key sk t base (k := .root) rfl
  have e1 : planted sk t base (rootRepQuery 0 (t .root)) = t (.rootRep 0) := planted_key sk t base (k := .rootRep 0) rfl
  have e2 : planted sk t base (rootRepQuery 1 (t (.rootRep 0))) = t (.rootRep 1) := planted_key sk t base (k := .rootRep 1) rfl
  unfold rootPair topPair topTree at e ⊢
  dsimp only at e ⊢
  rw [e, e1, e2]
end

theorem tab_vals {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) : (w.tab pa pm raw).vals = w.vals := by
  have := PkACD.finite_prfTab
  have e : prfPlant pa = (w.gs, w.co) := S2795.Red.Gen.fib_spec Red.prfPlant_surj h
  change valsOf (prfPlant pa) w.av = valsOf (w.gs, w.co) w.av
  rw [e]

end ShrincsGolfCandidate.S2769.Red.PlantU

namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf

theorem siteAns_planted (sk : SecretKey) (t : HTab) (base : Hash) (s : Site) :
    siteAns (planted sk t base) t.vals s = t (.site s) :=
  PlantU.sites sk t base s

end ShrincsGolfCandidate.S2769.Red
