import ShrincsGolfCandidate.Match.UnsentSignTree

/-!
# The signer on the planted hash when three counters are not sent (`UnsentSign.lean`)

`eval_sign_planted` is E2 of `RedBillDet7.lean`. `eval_attempt`: an attempt fails at the first leaf, from below, that has no word. The lists of failed leaves hold only leaves
without a word, so a skipped digest is not alive.
-/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (coefsAt eval_coefsM eval_htLeafM openedAt)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_searchSkipM)

theorem mkSig_congr (r : RVal) (p : HTPos) (f : FtsOut) {o o' : Nat → LayerOut} (h : ∀ l < 4, o l = o' l) : mkSig r p f o = mkSig r p f o' := by
  have hs : sentNodes f o = sentNodes f o' := by
    unfold sentNodes; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  have hc : (fun l : Fin 4 => (o l.val).ctr) = fun l => (o' l.val).ctr := funext fun l => by rw [h _ l.isLt]
  have ha : (fun l : Fin 4 => (auth0Strip l.val ((o l.val).path.getD 0 0)).1) = fun l => (auth0Strip l.val ((o' l.val).path.getD 0 0)).1 :=
    funext fun l => by rw [h _ l.isLt]
  unfold mkSig
  rw [hs, hc, ha, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  congr 1
  funext t
  split_ifs with ht
  · rw [h _ ht]
  · rfl

theorem leaf3_eq {p q : HTPos} (h : p.lf3.val = q.lf3.val) : wotsLeafAt 3 p = wotsLeafAt 3 q := by
  have e : (wotsLeafAt 3 p).tree = (wotsLeafAt 3 q).tree :=
    Fin.ext ((Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt).trans (Nat.lt_one_iff.1 (wotsLeafAt 3 q).tree.isLt).symm)
  have e' : (wotsLeafAt 3 p).leaf = (wotsLeafAt 3 q).leaf := Fin.ext h
  exact congrArg₂ (fun t l => (⟨3, t, l⟩ : WotsLeaf)) e e'
theorem leaf2_eq {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) (h2 : p.lf2.val = q.lf2.val) : wotsLeafAt 2 p = wotsLeafAt 2 q := by
  have ht : ∀ p : HTPos, htTree 2 p.nat = p.lf3.val := fun p => by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 960 := p.lf1.isLt
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    simp only [htTree, HTPos.nat, htBitOffset, htHeight]; omega
  have e : (wotsLeafAt 2 p).tree = (wotsLeafAt 2 q).tree := Fin.ext ((ht p).trans (h3.trans (ht q).symm))
  have e' : (wotsLeafAt 2 p).leaf = (wotsLeafAt 2 q).leaf := Fin.ext h2
  exact congrArg₂ (fun t l => (⟨2, t, l⟩ : WotsLeaf)) e e'

theorem carry_top (w : Plant) : (fun lf3 => (authTopStrip (topSib (topOf w) lf3)).2) = l3CarryOf w.sr := funext fun lf3 =>
  congrArg (fun x => (authTopStrip x).2) (topSib_nds _ _ _ lf3)


/-- The first layer, from below, whose leaf on the route of `p` has no word. -/
def failAt (W : CWords) (p : HTPos) : Option (Fin 4) := (List.finRange 4).find? fun l => (W (wotsLeafAt l p)).isNone
theorem failAt_some {W : CWords} {p : HTPos} {l : Fin 4} (h : failAt W p = some l) : W (wotsLeafAt l p) = none := by
  have := List.find?_some h; simpa using this
theorem failAt_none {W : CWords} {p : HTPos} (h : failAt W p = none) : AliveAt W p := fun l => by
  have := List.find?_eq_none.1 h l (List.mem_finRange l); simpa [Option.isSome_iff_ne_none] using this
theorem failAt_eq (W : CWords) (p : HTPos) : failAt W p = if (W (wotsLeafAt 0 p)).isNone then some 0 else if (W (wotsLeafAt 1 p)).isNone then some 1 else
    if (W (wotsLeafAt 2 p)).isNone then some 2 else if (W (wotsLeafAt 3 p)).isNone then some 3 else none := by
  change [(0 : Fin 4), 1, 2, 3].find? _ = _
  simp only [List.find?_cons, List.find?_nil]
  split_ifs with h0 h1 h2 h3 <;> simp [*]

/-- What a tree returns, if the leaf above has the word `X`. -/
def stepOut (c : Nat) (L : LayerOut) (X : Option (Nat × List Nat)) : Nat ⊕ (LayerOut × List Nat) := match X with | none => .inl c | some y => .inr (L, y.2)
/-- The layer of leaf `l` on the route of `p`. -/
noncomputable def lay (w : Plant) (p : HTPos) (l : Nat) (x : Nat × List Nat) : LayerOut := if h : l < 4 then layerOut w (wotsLeafAt ⟨l, h⟩ p) x else ⟨0, 0, [], [], 0⟩

theorem lay_eq (w : Plant) (p : HTPos) (l : Fin 4) (x : Nat × List Nat) : lay w p l.val x = layerOut w (wotsLeafAt l p) x := dif_pos l.isLt

/-- The branches of an attempt. -/
theorem attempt_run (h : Hash) (seed : BitVec 128) (t3 : Top) (r : RVal) (g : GoodDigest) (f : FtsOut) (s0 s1 s2 s3 : Pre) (X0 X1 X2 X3 : Option (Nat × List Nat))
    (L : Nat → Nat × List Nat → LayerOut) (hf : evalWithAnswerFn h (ftsSignM seed g) = some f) (e0 : evalWithAnswerFn h (sibM seed t3 g.pos 0) = s0)
    (e1 : evalWithAnswerFn h (sibM seed t3 g.pos 1) = s1) (e2 : evalWithAnswerFn h (sibM seed t3 g.pos 2) = s2) (e3 : evalWithAnswerFn h (sibM seed t3 g.pos 3) = s3)
    (hc : evalWithAnswerFn h (ctrM g.pos s0.nd f.top) = X0)
    (t0 : ∀ x, X0 = some x → evalWithAnswerFn h (signTreeM seed g.pos 0 x.1 s0 s1 x.2) = stepOut 1 (L 0 x) X1)
    (t1 : ∀ x, X1 = some x → evalWithAnswerFn h (signTreeM seed g.pos 1 0 s1 s2 x.2) = stepOut 2 (L 1 x) X2)
    (t2 : ∀ x, X2 = some x → evalWithAnswerFn h (signTreeM seed g.pos 2 0 s2 s3 x.2) = stepOut 3 (L 2 x) X3)
    (h3 : ∀ x, X3 = some x → evalWithAnswerFn h (signTopM seed t3 g.pos x.2) = L 3 x) :
    evalWithAnswerFn h (signAttemptM seed t3 r g) = if X0.isNone then .inl 0 else if X1.isNone then .inl 1 else if X2.isNone then .inl 2 else if X3.isNone then .inl 3 else
      .inr (encodeSig (mkSig r g.pos f fun l => [L 0 (X0.getD (0, [])), L 1 (X1.getD (0, [])), L 2 (X2.getD (0, [])), L 3 (X3.getD (0, []))].getD l (L 3 (X3.getD (0, []))))) := by
  unfold signAttemptM
  simp only [evalWithAnswerFn_bind, hf, e0, hc]
  rcases X0 with _ | x0
  · simp
  simp only [evalWithAnswerFn_bind, e1, t0 x0 rfl]
  rcases X1 with _ | x1
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, e2, t1 x1 rfl]
  rcases X2 with _ | x2
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, e3, t2 x2 rfl]
  rcases X3 with _ | x3
  · simp [stepOut]
  dsimp only [stepOut]
  simp only [evalWithAnswerFn_bind, h3 x3 rfl, evalWithAnswerFn_pure, Option.isNone_some, Bool.false_eq_true, if_false, Option.getD_some]

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash)

attribute [local irreducible] leafVals pairOf in
theorem layerOut_top (p : HTPos) (x : Nat × List Nat) : layerOut w (wotsLeafAt 3 p) x =
    ⟨x.1, (authPath 3 (p.leafAt 3) (topOf w).nds (topOf w).pair).2, openedAt w.vals 3 ⟨0, by decide⟩ (wotsLeafAt 3 p).leaf x.2,
      (authPath 3 (p.leafAt 3) (topOf w).nds (topOf w).pair).1, (0, 0)⟩ := by
  have etr : (wotsLeafAt 3 p).tree = (⟨0, by decide⟩ : TreeN (3 : Fin 4).val) := Fin.ext (Nat.lt_one_iff.1 (wotsLeafAt 3 p).tree.isLt)
  have e : (⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf) = ⟨3, ⟨0, by decide⟩, (wotsLeafAt 3 p).leaf⟩ := congrArg (fun t => (⟨3, t, (wotsLeafAt 3 p).leaf⟩ : WotsLeaf)) etr
  change layerOut w ⟨3, (wotsLeafAt 3 p).tree, (wotsLeafAt 3 p).leaf⟩ x = _
  rw [e]
  have ep : pairA (w.sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = pairOf (w.sr topTree) topTree := pairA_none up_top
  unfold layerOut
  dsimp only
  rw [ep, if_pos (show (3 : Fin 4).val = 3 from rfl)]
  rfl

/-- Counter 0 at layers 1 to 3. -/
theorem words_ctr {sr : SrchTab} {f : WotsLeaf} (h0 : f.l.val ≠ 0) {x : Nat × List Nat} (hx : wordsOf sr raw f = some x) : x = (0, x.2) := by
  rw [wordsOf_up _ _ h0] at hx
  obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl

include hpa

/-- **Layer 3.** -/
theorem eval_signTop (p : HTPos) {x : Nat × List Nat} (hx : wordsOf w.sr raw (wotsLeafAt 3 p) = some x) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signTopM (skSeedOf w.key) (topOf w) p x.2) = layerOut w (wotsLeafAt 3 p) x := by
  have hv := PlantU.tab_vals hpa pm raw
  have S := PlantU.sites w.key (w.tab pa pm raw) base
  have hst := PlantU.starts w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩
  rw [hv] at S hst
  generalize planted w.key (w.tab pa pm raw) base = h at S hst ⊢
  have h0 : x.1 = 0 := by
    rw [wordsOf_up _ _ (show (3 : Nat) ≠ 0 by decide)] at hx
    obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
  have hc : evalWithAnswerFn h (htLeafM 3 0 (p.leafAt 3) (coefsAt h (skSeedOf w.key) 3 0 (p.leafAt 3 / 4)) x.2) = _ :=
    eval_htLeafM S 3 ⟨0, by decide⟩ (wotsLeafAt 3 p).leaf (coefsAt h (skSeedOf w.key) 3 0 (p.leafAt 3 / 4)) x.2 (fun c => (hst (wotsLeafAt 3 p).leaf c).symm) (fun c _ => words_digit hx c)
  rw [layerOut_top, signTopM, evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure, h0]

/-- **The counter search of layer 0.** -/
theorem eval_ctr (hT : TreesOk w.sr) (g : GoodDigest) : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base)
    (ctrM g.pos (labelNode w.vals (.inr (auth0Site (wotsLeafAt 0 g.pos)))) (ftsOut w g).top) = wordsOf w.sr raw (wotsLeafAt 0 g.pos) := by
  have hw := search_word pm raw base (pa := pa) (wotsLeafAt 0 g.pos) rfl (msgPair_zero g hT) w.key
  rw [PlantU.tab_vals hpa pm raw] at hw
  rw [ctrM, eval_searchSkipM]
  exact hw

/-- `eval_signTree`, with the counter that the table holds. -/
theorem eval_tree_ctr (p : HTPos) (l l' : Fin 4) (hl : l'.val = l.val + 1) (up : Pre) (hu : up.nd = labelNode w.vals (.inr (auth0Site (wotsLeafAt l' p)))) {x : Nat × List Nat}
    (hx : wordsOf w.sr raw (wotsLeafAt l p) = some x) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signTreeM (skSeedOf w.key) p l.val x.1 (preOf w (planted w.key (w.tab pa pm raw) base) p l) up x.2) =
      stepOut l'.val (lay w p l.val x) (wordsOf w.sr raw (wotsLeafAt l' p)) := by
  obtain ⟨l, h4⟩ := l
  obtain ⟨l', h4'⟩ := l'
  obtain rfl : l' = l + 1 := hl
  have e : lay w p l x = layerOut w (wotsLeafAt ⟨l, h4⟩ p) x := dif_pos h4
  have E := eval_signTree hpa pm raw base p (by omega) x.1 up hu x.2 (words_digit hx)
  dsimp only
  rw [e]
  rcases h : wordsOf w.sr raw (wotsLeafAt ⟨l + 1, h4'⟩ p) with _ | y
  · rw [h] at E; exact E
  · rw [h] at E; exact E

/-- **One attempt**: the signature of the plant, or the first layer without a word. -/
theorem eval_attempt (hT : TreesOk w.sr) (r : RVal) (g : GoodDigest) :
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signAttemptM (skSeedOf w.key) (topOf w) r g) =
      match failAt (wordsOf w.sr raw) g.pos with
      | none => .inr (sigOf w (wordsOf w.sr raw) r g)
      | some l => .inl l.val := by
  have c := fun (l : Fin 4) (h0 : l.val ≠ 0) (x : Nat × List Nat) (hx : wordsOf w.sr raw (wotsLeafAt l g.pos) = some x) => congrArg Prod.fst (words_ctr raw h0 hx)
  have T1 := fun x (hx : wordsOf w.sr raw (wotsLeafAt 1 g.pos) = some x) => eval_tree_ctr hpa pm raw base g.pos 1 2 rfl (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 2) rfl hx
  have T2 := fun x (hx : wordsOf w.sr raw (wotsLeafAt 2 g.pos) = some x) => eval_tree_ctr hpa pm raw base g.pos 2 3 rfl _ (eval_sib_top (w := w) (planted w.key (w.tab pa pm raw) base) g.pos) hx
  have R := attempt_run (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) (topOf w) r g (ftsOut w g) (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 0)
    (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 1) (preOf w (planted w.key (w.tab pa pm raw) base) g.pos 2) _
    (wordsOf w.sr raw (wotsLeafAt 0 g.pos)) (wordsOf w.sr raw (wotsLeafAt 1 g.pos)) (wordsOf w.sr raw (wotsLeafAt 2 g.pos)) (wordsOf w.sr raw (wotsLeafAt 3 g.pos)) (lay w g.pos)
    (eval_fts hpa pm raw base hT g) (eval_sib hpa pm raw base g.pos 0 (by decide) _) (eval_sib hpa pm raw base g.pos 1 (by decide) _)
    (eval_sib hpa pm raw base g.pos 2 (by decide) _) rfl (eval_ctr hpa pm raw base hT g)
    (fun x hx => eval_tree_ctr hpa pm raw base g.pos 0 1 rfl _ rfl hx) (fun x hx => by have := T1 x hx; rw [c 1 (by decide) x hx] at this; exact this)
    (fun x hx => by have := T2 x hx; rw [c 2 (by decide) x hx] at this; exact this) (fun x hx => eval_signTop hpa pm raw base g.pos hx)
  have M : sigOf w (wordsOf w.sr raw) r g = encodeSig (mkSig r g.pos (ftsOut w g) fun l => [lay w g.pos 0 ((wordsOf w.sr raw (wotsLeafAt 0 g.pos)).getD (0, [])),
      lay w g.pos 1 ((wordsOf w.sr raw (wotsLeafAt 1 g.pos)).getD (0, [])), lay w g.pos 2 ((wordsOf w.sr raw (wotsLeafAt 2 g.pos)).getD (0, [])),
      lay w g.pos 3 ((wordsOf w.sr raw (wotsLeafAt 3 g.pos)).getD (0, []))].getD l (lay w g.pos 3 ((wordsOf w.sr raw (wotsLeafAt 3 g.pos)).getD (0, [])))) := by
    refine congrArg encodeSig (mkSig_congr r g.pos _ fun l hl => ?_)
    rw [dif_pos hl]
    rcases l with _ | _ | _ | _ | l
    · exact (lay_eq w g.pos 0 _).symm
    · exact (lay_eq w g.pos 1 _).symm
    · exact (lay_eq w g.pos 2 _).symm
    · exact (lay_eq w g.pos 3 _).symm
    · omega
  rw [R, failAt_eq, M]
  split_ifs <;> rfl

/-- **The loop** returns the signature of the first usable digest. -/
theorem eval_loop (hT : TreesOk w.sr) (m : Message) (r0 : RVal) (s : Sig) : ∀ fuel trial rej b3 b2,
    (∀ p : HTPos, p.lf3.val ∈ b3 → wordsOf w.sr raw (wotsLeafAt 3 p) = none) → (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2 → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
    evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel trial rej b3 b2) = some s →
    ∃ i g, trial ≤ i ∧ i < trial + fuel ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAt r0 i) g ∧
      ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, trial, rej, b3, b2, h3, h2, h => by
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_hMsg, carry_top] at h
    have next : ∀ rej' b3' b2', (∀ p : HTPos, p.lf3.val ∈ b3' → wordsOf w.sr raw (wotsLeafAt 3 p) = none) →
        (∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ b2' → wordsOf w.sr raw (wotsLeafAt 2 p) = none) →
        (∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 trial) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos) →
        evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) m (topOf w) r0 fuel (trial + 1) rej' b3' b2') = some s →
        ∃ i g, trial ≤ i ∧ i < trial + (fuel + 1) ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
          s = sigOf w (wordsOf w.sr raw) (rAt r0 i) g ∧
          ∀ j, trial ≤ j → j < i → ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
      intro rej' b3' b2' h3' h2' hn h'
      obtain ⟨i, g, a1, a2, a3, a4, a5, a6⟩ := eval_loop hT m r0 s fuel (trial + 1) rej' b3' b2' h3' h2' h'
      refine ⟨i, g, by omega, by omega, a3, a4, a5, fun j j1 j2 => ?_⟩
      rcases Nat.eq_or_lt_of_le j1 with rfl | j1
      exacts [hn, a6 j j1 j2]
    have dead : ∀ {g : GoodDigest} {l : Fin 4}, wordsOf w.sr raw (wotsLeafAt l g.pos) = none → ¬ AliveAt (wordsOf w.sr raw) g.pos := fun {_ l} e a => by
      have := a l; rw [e] at this; cases this
    rcases hd : decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 trial) m)) with _ | g
    · rw [hd] at h
      exact next rej b3 b2 h3 h2 (fun g' e => by rw [hd] at e; cases e) h
    rw [hd] at h
    have only : ¬ AliveAt (wordsOf w.sr raw) g.pos →
        ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt r0 trial) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := fun a g' e => by
      rw [hd] at e; exact Option.some.inj e ▸ a
    dsimp only at h
    by_cases hb : (b3.contains g.pos.lf3.val || b2.contains (g.pos.lf3.val, g.pos.lf2.val)) = true
    · rw [if_pos hb] at h
      refine next rej b3 b2 h3 h2 (only ?_) h
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hb
      exact hb.elim (fun a => dead (h3 _ a)) fun a => dead (h2 _ a)
    · have ha := eval_attempt hpa pm raw base hT (rAt r0 trial) g
      rw [if_neg hb, evalWithAnswerFn_bind] at h
      rw [ha] at h
      rcases hz : failAt (wordsOf w.sr raw) g.pos with _ | l
      swap
      · rw [hz] at h
        have hl := failAt_some hz
        dsimp only at h
        rw [if_neg (show ¬ 3 < l.val by omega)] at h
        by_cases hc : rej + 1 > REJ_CAP
        · rw [if_pos hc] at h; cases h
        rw [if_neg hc] at h
        refine next _ _ _ (fun p hp => ?_) (fun p hp => ?_) (only (dead hl)) h
        · split_ifs at hp with h3l
          · rcases List.mem_cons.1 hp with e | hp
            · obtain rfl : l = 3 := Fin.ext h3l
              rw [leaf3_eq e]; exact hl
            · exact h3 p hp
          · exact h3 p hp
        · split_ifs at hp with h2l
          · rcases List.mem_cons.1 hp with e | hp
            · obtain rfl : l = 2 := Fin.ext h2l
              rw [leaf2_eq (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2]; exact hl
            · exact h2 p hp
          · exact h2 p hp
      · rw [hz] at h
        obtain rfl := Option.some.inj h
        exact ⟨trial, g, le_rfl, by omega, hd, failAt_none hz, rfl, fun j j1 j2 => by omega⟩

attribute [local irreducible] leafVals pairOf in
/-- E2. **The real signer** sends `sigOf` of the first usable digest, if every search succeeds. -/
theorem eval_sign_planted (hT : TreesOk w.sr) {m : Message} {s : Sig} (h : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m) = some s) :
    ∃ i g, i < M_FTS ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt (rOfAns (pm m)) i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAt (rOfAns (pm m)) i) g ∧
      ∀ j < i, ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt (rOfAns (pm m)) j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
  have ht := PlantU.tree w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩ up_top none [] (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hT.1
  have hq' : pairOf ((w.tab pa pm raw).sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = some q := hq
  rw [hq', PlantU.tab_vals hpa pm raw] at ht
  have e3 : (⟨leafVals w.vals 3 ⟨0, by decide⟩, q⟩ : Top) = topOf w := by unfold topOf; rw [hq]; rfl
  rw [signIdeal, signWithFuel, evalWithAnswerFn_bind,
    show evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (htTreeM (skSeedOf w.key) 3 0 none []) = _ from ht] at h
  dsimp only at h
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_msg, e3] at h
  obtain ⟨i, g, -, a2, a3, a4, a5, a6⟩ := eval_loop hpa pm raw base hT m (rOfAns (pm m)) s M_FTS 0 0 [] [] (fun _ h => by cases h) (fun _ h => by cases h) h
  exact ⟨i, g, by omega, a3, a4, a5, fun j hj => a6 j (Nat.zero_le _) hj⟩

end

end ShrincsGolfCandidate.S2769.Red.SignU
