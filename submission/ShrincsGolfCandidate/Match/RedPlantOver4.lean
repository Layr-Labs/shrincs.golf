import ShrincsGolfCandidate.Match.RedPlantMerge
import ShrincsGolfCandidate.Match.UnsentPlantEval
import ShrincsGolfCandidate.S2795.RedOverLaw

/-! # `PlantOver.lean`, part 4 (`RedPlantOver4.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

/-- The signer lookup and the verifier on the same pair both return the
planted label. Only rounds 2 through 13 use the signer's table. -/
theorem eval_merge_planted (sk : SecretKey) (t : HTab) (base : Hash)
    (p : PosN) (r : Fin 14) (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val))
    (tops : List (Node × Node)) (tp : Node × Node)
    (hp : (parents (.bgsMerge p r o x)).map (labelNode t.vals) = [tp.1, tp.2]) :
    let h := planted sk t base
    let value := labelNode t.vals (.inr (.bgsMerge p r o x))
    evalWithAnswerFn h (ftsVerifyMergeM p.val r.val o.val x.val tp) = value ∧
      (2 ≤ r.val → tops.getD (child r.val o.val x.val) 0 = tp →
        ((evalWithAnswerFn h (ftsMergeRowM p.val r.val tops)).getD
          (child r.val o.val x.val) []).getD (smLane o.val) 0 = value) := by
  intro h value
  have ha := PlantU.sites sk t base
  refine ⟨(eval_verify_merge h p r o x tp).trans
    (eval_merge_canonical h t.vals ha p r o x tp hp), fun hr ht => ?_⟩
  exact eval_merge_row h t.vals ha p r hr o x tops (by rw [ht]; exact hp)

/-- P2. The real search of a tree that takes its first pair, on the planted hash. -/
theorem eval_search_planted (sk : SecretKey) (t : HTab) (base : Hash) (x : STree) (hx : x.up = none) :
    evalWithAnswerFn (planted sk t base) (srchM (ctxOf t.vals x) x) = pairOf (t.sr x) x :=
  PlantU.search sk t base x hx

/-- P2. **The real search below a leaf**, with the real carry. From `evalU`. -/
theorem eval_unsent_planted (sk : SecretKey) (t : HTab) (base : Hash) (w : WotsLeaf) :
    evalWithAnswerFn (planted sk t base) (realU (skipOK w.l.val) t.vals w) = pairU (skipOK w.l.val) (stream (t.sr w.sub)) w :=
  Unsent4.evalU fun j q hq => (PlantU.planted_srch sk t base (x := w.sub) (i := j) (q := q) (by rw [callsOf_some (sub_up w)]; exact hq)).2 w (sub_up w)

/-- P2. The accepted message call, asked once more, gives the word. -/
theorem eval_word_planted (sk : SecretKey) (t : HTab) (base : Hash) (w : WotsLeaf) {p : VT × VT}
    (hp : pairU (skipOK w.l.val) (stream (t.sr w.sub)) w = some p) :
    decodeHWotsTarget w.l.val (auth0CarryOf t.vals w) (planted sk t base (msgQ w p.1.val p.2.val)) = wordU (skipOK w.l.val) (stream (t.sr w.sub)) w := by
  have e : Unsent4.encU t.vals w (msgQ w p.1.val p.2.val) = shiftAns w.l (auth0CarryOf t.vals w) := if_pos ⟨_, _, rfl⟩
  have hq := (Unsent4.last_call t.vals hp).1
  rw [(PlantU.planted_srch sk t base (x := w.sub) (by rw [callsOf_some (sub_up w)]; exact hq)).2 w (sub_up w), e,
    Red.decode_shiftAns w.l (Unsent4.carry_lt t.vals w), Unsent4.wordU_eq t.vals hp]

/-- P2. The whole top tree: its leaves, and the chosen nodes. -/
theorem eval_htTreeM_planted (sk : SecretKey) (t : HTab) (base : Hash) (l : Fin 4) (tree : TreeN l.val) (hx : (STree.ht l tree).up = none) :
    let o := evalWithAnswerFn (planted sk t base) (htTreeM (skSeedOf sk) l.val tree.val none [])
    o.nds = leafVals t.vals l tree ∧ o.top = pairOf (t.sr (.ht l tree)) (.ht l tree) := by
  intro o
  have e : o = _ := PlantU.tree sk t base l tree hx none [] (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  rw [e]; exact ⟨rfl, rfl⟩

/-- P2. The public key. -/
theorem eval_keygen_planted (sk : SecretKey) (t : HTab) (base : Hash) : evalWithAnswerFn (planted sk t base) (keygenIdeal sk) = pkRootOf (rootPair t.sr) (t (.rootRep 1)) :=
  PlantU.keygen sk t base

theorem Plant.tab_vals {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) : (w.tab pa pm raw).vals = w.vals :=
  PlantU.tab_vals h pm raw

/-- P4. **The real experiment against the planted game.** The factor is the bias of the coefficients; planting by time loses nothing. -/
theorem experiment_le_planted {sizes : ShrincsGolf.Sizes} (programs : Programs sizes) (adv : Adversary sizes) (D : Finset Query)
    (hD : ∀ sk, footprint (count (gameSk programs adv sk) 0) ⊆ D) (E : Bool × Nat → Prop) :
    Pr[E | experiment programs adv] ≤ BIAS * Pr[E | do
      let w ← $ᵗ Plant
      let pa ← prfGiven w
      let pm ← $ᵗ MsgTab
      let raw ← $ᵗ CtrTab
      let g ← tableDraw D
      simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (count (gameSk programs adv w.key) 0)] :=
  have := PkACD.finite_prfTab
  PkACD.experiment_le_plan prfPlant_surj plan programs adv D hD E

end ShrincsGolfCandidate.S2769.Red
