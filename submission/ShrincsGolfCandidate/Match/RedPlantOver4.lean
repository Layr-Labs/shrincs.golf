-- Modified 2026-12-18 by Kasimir for paired digest acceptance and the revised leaf row.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantMerge
import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.S2795.RedOverLaw
set_option debug.skipKernelTC true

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
planted label. Only rounds 1 through 13 use the signer's table. -/
theorem eval_merge_planted (sk : SecretKey) (t : HTab) (base : Hash)
    (p : PosN) (r : Fin 14) (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val))
    (tops : List (Node × Node)) (tp : Node × Node)
    (hp : (parents (.bgsMerge p r o x)).map (labelNode t.vals) = [tp.1, tp.2]) :
    let h := planted sk t base
    let value := labelNode t.vals (.inr (.bgsMerge p r o x))
    evalWithAnswerFn h (ftsVerifyMergeM (posU p.val) p.val r.val o.val x.val tp) = value ∧
      (1 ≤ r.val → tops.getD (child r.val o.val x.val) 0 = tp →
        ((evalWithAnswerFn h (ftsMergeRowM p.val (posU p.val) r.val tops)).getD
          (smGroup r.val o.val x.val) []).getD (smLaneAt r.val o.val) 0 = value) := by
  intro h value
  have ha := PlantU.sites sk t base
  refine ⟨(eval_verify_merge h p r o x tp).trans
    (eval_merge_canonical h t.vals ha p r o x tp hp), fun hr ht => ?_⟩
  exact eval_merge_row h t.vals ha p r hr o x tops (by rw [ht]; exact hp)

/-- P2. The real search of a tree that takes its first pair, on the planted hash. -/
theorem eval_search_planted (sk : SecretKey) (t : HTab) (base : Hash) (x : STree) (hx : x.up = none) :
    evalWithAnswerFn (planted sk t base) (srchM (ctxOf t.vals x) x) = pairOf t.vals (t.sr x) x :=
  (PlantU.search sk t base x hx).trans (pairA_none hx)

theorem eval_unsent_planted (sk : SecretKey) (t : HTab) (base : Hash) (w : WotsLeaf) :
    evalWithAnswerFn (planted sk t base)
      (realU (skipOK w.l.val) t.vals w (parentCarry t.vals t.sr w)) =
    pairU (skipOK w.l.val) t.vals (stream (t.sr w.sub)) w :=
  (PlantU.unsent sk t base w).trans (pairA_some (sub_up w))

open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

def testU (ok : List Nat → Bool) (l : Nat) :=
  if l = 0 then HT0.accepted else ok

theorem decodeU_zero (t : Nat) (a : BitVec 256) : decodeU 0 t a = HT0.checked t a := by
  rw [decodeU, if_pos rfl, HT0.offer_words]
  cases HT0.checked t a <;> rfl

set_option maxRecDepth 8192 in
attribute [local irreducible] HT0.accepted HT0.checked PairedVerify.choose0 in
theorem judgeU_word (ok : List Nat → Bool) (l t : Nat) (a : BitVec 256) :
    (judgeU ok l t).ok a = (decodeU l t a).any (testU ok l) ∧
    (judgeU ok l t).bad a = (decodeU l t a).any (fun ds => !testU ok l ds) := by
  by_cases z : l = 0
  · subst l
    rw [judgeU, if_pos (rfl : (0 : Nat) = 0), decodeU_zero, testU, if_pos (rfl : (0 : Nat) = 0)]
    exact HT0.judge_word t a
  rw [judgeU, if_neg z, decodeU, if_neg z, testU, if_neg z]
  exact ⟨rfl,rfl⟩

namespace Memo

theorem on_tape {α : Type} (fixed : Fixed) (f : Nat → Raw)
    (p : OracleComp HashSpec α) (ks : List Query) (q : Query) (e : fixed q = none) :
    q ∈ (run fixed f p ks).tape → q ∈ (run fixed f p ks).keys := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact fun hm => nomatch hm
  | query_bind x g ih =>
    erw [query]
    intro hm
    rcases List.mem_cons.1 hm with rfl | hm
    · apply (extends_keys ..).subset
      by_cases h : q ∈ ks <;> simp [insert, e, h]
    · exact ih _ _ hm

theorem try_asked (h : Hash) (c : Ctx) (A : Judge) (b : Nat) (l r : Tr) (k : Nat)
    (p : VT × VT) : ∀ n j H, evalWithAnswerFn h (tryM c A restU b l r k n j H) = some p →
      c.ask k 0 0 p.1.val p.2.val ∈ asked h (tryM c A restU b l r k n j H) := by
  intro n
  induction n with
  | zero => intro j H he; cases he
  | succ n ih =>
    intro j H he
    rw [tryM, evalWithAnswerFn_bind] at he
    rw [tryM, asked_bind]
    refine List.mem_append.mpr (.inr ?_)
    generalize evalWithAnswerFn _ (fillM _ _ _ _ _) = res at he ⊢
    rcases res with ⟨_,_,_,_,_,_ | ⟨x,qs⟩⟩
    · cases he
    dsimp only at he ⊢
    rw [evalWithAnswerFn_bind] at he
    rw [asked_bind, asked_hQuery]
    split at he
    · rw [evalWithAnswerFn_pure] at he
      obtain rfl := Option.some.inj he
      exact List.mem_cons_self
    · rename_i hn
      rw [if_neg hn]
      split at he
      · cases he
      · rename_i hm
        rw [if_neg hm]
        exact List.mem_cons_of_mem _ (ih _ _ he)

/-- An accepted root may be read more than once. Its first-read index
is still the position used by the final word lookup. -/
theorem accepted {v : CircuitVals} {f : Nat → Raw} {w : WotsLeaf}
    {ok : List Nat → Bool} {p : VT × VT} (hp : pairU ok v f w = some p) :
    msgQ w p.1.val p.2.val ∈ callsU ok v f w ∧
    testU ok w.l.val <$> wordU ok v f w = some true := by
  let c := ctxU w (ctxOf v w.sub)
  let A := judgeU ok w.l.val 0
  let h := oracle (fixedLeaf v) f (callsU ok v f w)
  have he := realizes (fixedLeaf v) f (realU ok v w 0)
  have ev : evalWithAnswerFn h (fullU c A w.sub.shape w.sub.height) = some p := he.1.trans hp
  have ha := (Signer.fullU_good h c A _ _ _ ev).2
  have hq : c.ask w.sub.height 0 0 p.1.val p.2.val = msgQ w p.1.val p.2.val := Unsent4.ask_root ..
  rw [hq] at ha
  constructor
  · have hn : fixedLeaf v (msgQ w p.1.val p.2.val) = none := by
      cases eq : fixedLeaf v (msgQ w p.1.val p.2.val) with
      | none => rfl
      | some a => exact absurd ((Unsent4.msg_tag _ _ _).symm.trans (fixed_tag eq)) (by decide)
    apply on_tape (fixedLeaf v) f (realU ok v w 0) [] _ hn
    rw [← he.2]
    change msgQ w p.1.val p.2.val ∈ asked h (fullU c A w.sub.shape w.sub.height)
    rw [← hq]
    generalize w.sub.shape = sh at ev ⊢
    cases sh with
    | tip => simp [fullU, searchU] at ev
    | join => exact try_asked h c A _ _ _ _ p _ _ _ ev
  · rw [wordU, hp]
    change testU ok w.l.val <$> decodeU w.l.val 0 (h (msgQ w p.1.val p.2.val)) = some true
    change (judgeU ok w.l.val 0).ok (h (msgQ w p.1.val p.2.val)) = true at ha
    rw [(judgeU_word ..).1] at ha
    generalize decodeU w.l.val 0 (h (msgQ w p.1.val p.2.val)) = ans at ha ⊢
    cases ans with
    | none => cases ha
    | some ds => exact congrArg some (show testU ok w.l.val ds = true from ha)

end Memo

theorem wordU_isSome (w : WotsLeaf) (v : CircuitVals) (f : Nat → BitVec 256) :
    (wordU (skipOK w.l.val) v f w).isSome = (pairU (skipOK w.l.val) v f w).isSome := by
  cases hp : pairU (skipOK w.l.val) v f w with
  | none => rw [wordU, hp]; rfl
  | some p =>
    have he := (Memo.accepted hp).2
    cases hw : wordU (skipOK w.l.val) v f w with
    | none => rw [hw] at he; cases he
    | some => rfl

theorem wordU_spec {w : WotsLeaf} {v : CircuitVals} {f : Nat → BitVec 256} {ds : List Nat}
    (h : wordU (skipOK w.l.val) v f w = some ds) : testU (skipOK w.l.val) w.l.val ds = true := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.1
    ((wordU_isSome w v f).symm.trans (by rw [h]; rfl))
  have he := (Memo.accepted hp).2
  rw [h] at he
  exact Option.some.inj he

theorem eval_word_planted (sk : SecretKey) (t : HTab) (base : Hash) (w : WotsLeaf) {p : VT × VT}
    (hp : pairU (skipOK w.l.val) t.vals (stream (t.sr w.sub)) w = some p) :
    decodeU w.l.val (parentCarry t.vals t.sr w)
      (planted sk t base (msgQ w p.1.val p.2.val)) =
    wordU (skipOK w.l.val) t.vals (stream (t.sr w.sub)) w := by
  have hq : msgQ w p.1.val p.2.val ∈ callsOf t.vals (t.sr w.sub) w.sub := by
    rw [callsOf_some (sub_up w)]
    exact (Memo.accepted hp).1
  have hj := List.idxOf_lt_length_iff.mpr hq
  have hi := List.getElem?_eq_some_iff.2 ⟨hj, List.getElem_idxOf hj⟩
  have he := (PlantU.planted_srch sk t base (x := w.sub) hi).2 w (sub_up w)
  rw [wordU, hp, ← callsOf_some (sub_up w)]
  dsimp only [Option.bind, Memo.answer]
  rw [he, Memo.callsOf_fresh hq, Option.getD_none]
  exact encOffer_word t.vals t.sr w p.1.val p.2.val _

theorem eval_htTreeM_planted (sk : SecretKey) (t : HTab) (base : Hash) :
    (evalWithAnswerFn (planted sk t base) (htTreeM (skSeedOf sk) 3 0)).top =
      pairOf t.vals (t.sr topTree) topTree :=
  (SignU.inputs sk t base).top.trans (pairA_none up_top)

theorem pkChainM_eval (H : Hash) (p : Node × Node) :
    evalWithAnswerFn H (pkChainM p) =
      pkRootOf p (H (rootRepQuery 1 (H (rootRepQuery 0 (H (rootQuery p.1 p.2)))))) := by
  simp only [pkChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rfl

theorem eval_keygen_planted (sk : SecretKey) (t : HTab) (base : Hash) :
    evalWithAnswerFn (planted sk t base) (keygenIdeal sk) =
      pkRootOf (rootPair t.vals t.sr) (t (.rootRep 1)) := by
  rw [keygenIdeal, evalWithAnswerFn_bind, eval_htTreeM_planted, pkChainM_eval]
  have e : planted sk t base (rootQuery (rootPair t.vals t.sr).1 (rootPair t.vals t.sr).2) = t .root :=
    PlantU.planted_key sk t base (k := .root) rfl
  have e1 : planted sk t base (rootRepQuery 0 (t .root)) = t (.rootRep 0) :=
    PlantU.planted_key sk t base (k := .rootRep 0) rfl
  have e2 : planted sk t base (rootRepQuery 1 (t (.rootRep 0))) = t (.rootRep 1) :=
    PlantU.planted_key sk t base (k := .rootRep 1) rfl
  unfold rootPair topPair at e ⊢
  rw [e, e1, e2]

theorem Plant.tab_vals {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w))
    (pm : MsgTab) (raw : CtrTab) : (w.tab pa pm raw).vals = w.vals :=
  tab_vals_of_given h pm raw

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
