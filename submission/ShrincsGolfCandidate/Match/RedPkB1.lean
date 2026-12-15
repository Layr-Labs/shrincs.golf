import ShrincsGolfCandidate.Match.RedPlantOver4

/-! Inlined from `ShrincsGolfCandidate.Match.SparsePlant` (entry-count cut, TOP-C). -/
section
/-! The active traces and the sparse top resume the same planted chains.
Neither the lookup path nor the trace storage changes the bytes opened. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (map_finRange)

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
  (pm : MsgTab) (raw : CtrTab) (base : Hash)
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base
local notation "seed" => skSeedOf w.key

include hpa

theorem opened (f : WotsLeaf) (ds : List Nat) :
    Corr.opened oracle seed f.l.val f.tree.val ds f.leaf.val =
      (List.finRange (htL f.l.val)).map fun c =>
        labelNode w.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _)) := by
  rw [Corr.opened, ← map_finRange]
  refine List.map_congr_left fun c _ => ?_
  rw [PkACD.chain_val w.key tab base f.l f.tree f.leaf c _ (Nat.sub_le _ _), Plant.tab_vals hpa]

theorem layer_open (p : HTPos) {l : Nat} (hl : l < 3) (win : Selected) (ds : List Nat)
    (hp : selected w.vals w.sr (here p ⟨l, by omega⟩) = some win.pair) :
    openLayer p l win (Corr.activeAt oracle seed l (htTree l p.nat) (p.leafAt l)) ds =
      layerOut w (wotsLeafAt ⟨l, by omega⟩ p) (0,ds) := by
  have he := opened hpa pm raw base (wotsLeafAt ⟨l, by omega⟩ p) ds
  unfold selected here at hp
  rw [openLayer, layerOut]
  dsimp only
  erw [hp, Option.getD_some, Corr.active_open, ← he, if_neg (show (wotsLeafAt ⟨l, by omega⟩ p).l.val ≠ 3 from hl.ne)]
  rfl

theorem top_open (p : HTPos) {q : VT × VT} (ds : List Nat)
    (hp : selected w.vals w.sr topTree = some q) :
    evalWithAnswerFn oracle (signTopM seed ⟨q, Corr.cache3 oracle seed⟩ p ds) =
      layerOut w (wotsLeafAt 3 p) (0,ds) := by
  have he := opened hpa pm raw base (wotsLeafAt 3 p) ds
  have ht : (wotsLeafAt 3 p).tree.val = 0 := by
    have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
    omega
  have hp' : selected w.vals w.sr (here p 3) = some q :=
    (congrArg (selected w.vals w.sr) (top_tree p)).trans hp
  unfold selected here at hp'
  rw [ht] at he
  rw [Corr.eval_signTopM _ _ _ _ (Red.leafAt_lt p (by decide)), layerOut]
  dsimp only
  erw [hp', Option.getD_some, ← he, if_pos (show (wotsLeafAt 3 p).l.val = 3 from rfl)]
  rfl

end ShrincsGolfCandidate.S2769.Red.SignU
end


/-! Winning words and the signed prefix cache. The pair below a leaf
determines its word, including when a later digest uses the cached win. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
  (pm : MsgTab) (raw : CtrTab) (base : Hash)
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base
local notation "seed" => skSeedOf w.key
local notation "P" => selected w.vals w.sr
local notation "W" => wordsOf w.vals w.sr raw

theorem word_some (w : Plant) (raw : CtrTab) (f : WotsLeaf) :
    (wordsOf w.vals w.sr raw f).isSome = (selected w.vals w.sr f.sub).isSome := by
  rw [wordsOf, Option.isSome_map, wordU_isSome, selected, pairA_some (sub_up f)]

include hpa in
theorem replay : Replay oracle seed w.vals w.sr := by
  have E := (inputs w.key tab base).replay
  rw [Plant.tab_vals hpa] at E
  exact E

include hpa in
theorem word_eq {p : HTPos} {l : Fin 4} {up q : VT × VT}
    (hu : P (here p l) = some up) (hq : P (wotsLeafAt l p).sub = some q) :
    W (wotsLeafAt l p) = some (0, (decodeHWotsTarget l.val (auth0Strip l.val (sibling p l.val up)).2
      (oracle (wireHWots l.val (htTree l.val p.nat) (p.leafAt l.val) 0 q.1.val q.2.val))).getD []) := by
  let f := wotsLeafAt l p
  have he : pairU (skipOK f.l.val) (tab).vals (stream ((tab).sr f.sub)) f = some q := by
    rw [Plant.tab_vals hpa, ← pairA_some (sub_up f)]
    exact hq
  have hd := eval_word_planted w.key tab base f he
  rw [Plant.tab_vals hpa, show (tab).sr = w.sr from rfl] at hd
  erw [carry hu] at hd
  have hs := (word_some w raw f).trans (show (P f.sub).isSome from by rw [show P f.sub = some q from hq]; rfl)
  change W f = some (0,(decodeHWotsTarget l.val (auth0Strip l.val (sibling p l.val up)).2 (oracle (msgQ f q.1.val q.2.val))).getD [])
  erw [hd]
  unfold wordsOf at *
  cases e : wordU (skipOK f.l.val) w.vals (stream (w.sr f.sub)) f
  · rw [e] at hs; cases hs
  · rfl

/-- A hit preserves the parent word as well as the child pair. Each
failed prefix refers to a leaf with no word on this same table. -/
structure Ready (w : Plant) (raw : CtrTab) (c : PrefixCache) : Prop where
  win : ∀ (p : HTPos) (l : Nat) (hl : l < 3) (v : Selected),
    c.wins.lookup (l,htTree l p.nat) = some v →
      selected w.vals w.sr (here p ⟨l,by omega⟩) = some v.pair ∧
      wordsOf w.vals w.sr raw (wotsLeafAt ⟨l+1,by omega⟩ p) = some (0,v.word)
  ban3 : ∀ p : HTPos, p.lf3.val ∈ c.bad3 → ¬ AliveAt (wordsOf w.vals w.sr raw) p
  ban2 : ∀ p : HTPos, (p.lf3.val,p.lf2.val) ∈ c.bad2 → ¬ AliveAt (wordsOf w.vals w.sr raw) p
  low : ∀ p : HTPos, htTree 0 p.nat ∈ c.bad1 → ¬ AliveAt (wordsOf w.vals w.sr raw) p
  last : ∀ p : HTPos, p.nat ∈ c.bad0 → ¬ AliveAt (wordsOf w.vals w.sr raw) p

variable {c : PrefixCache}
variable {raw}

theorem Ready.init (w : Plant) (raw : CtrTab) : Ready w raw {} := by constructor <;> simp

theorem Ready.add (hc : Ready w raw c) (p : HTPos) {l : Nat} (hl : l < 3)
    (v : Selected) (hv : P (here p ⟨l, by omega⟩) = some v.pair)
    (hw : W (wotsLeafAt ⟨l+1,by omega⟩ p) = some (0,v.word)) :
    Ready w raw { c with wins := ((l,htTree l p.nat),v) :: c.wins } := by
  refine ⟨?_,hc.ban3,hc.ban2,hc.low,hc.last⟩
  intro r j hj u hu
  dsimp only at hu
  rw [List.lookup_cons] at hu
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false => rw [he] at hu; exact hc.win r j hj u hu
  | true =>
    rw [he] at hu
    obtain rfl := Option.some.inj hu
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    have e := here_eq (p := r) (r := p) (l := ⟨j,by omega⟩) et
    have ep : wotsLeafAt ⟨j+1,by omega⟩ r = wotsLeafAt ⟨j+1,by omega⟩ p :=
      sub_injA (by rw [sub_succ r hj, sub_succ p hj]; exact e)
    rw [ep,e]; exact ⟨hv,hw⟩

theorem Ready.banned (hc : Ready w raw c) {p : HTPos} (e : c.banned p = true) : ¬ AliveAt W p := by
  rcases Bool.or_eq_true_iff.1 e with h|h
  · exact hc.ban3 p (List.contains_iff_mem.1 h)
  · exact hc.ban2 p (List.contains_iff_mem.1 h)

theorem Ready.failed (hc : Ready w raw c) {p : HTPos} (e : c.failed p = true) : ¬ AliveAt W p := by
  rcases Bool.or_eq_true_iff.1 e with h|h
  · exact hc.low p (List.contains_iff_mem.1 h)
  · exact hc.last p (List.contains_iff_mem.1 h)

theorem not_alive {p : HTPos} {l : Fin 4} (e : P (wotsLeafAt l p).sub = none) : ¬ AliveAt W p := by
  intro a
  have h := a l
  rw [word_some,e] at h; cases h

theorem Ready.mark (hc : Ready w raw c) {p : HTPos} (l : Fin 4)
    (e : P (wotsLeafAt l p).sub = none) : Ready w raw (c.mark p l.val) := by
  fin_cases l
  · refine ⟨hc.win,hc.ban3,hc.ban2,hc.low,fun r h => ?_⟩
    rcases List.mem_cons.1 h with h|h
    · exact not_alive (l := 0) (by rw [CapU.leaf_congr (p := r) (q := p) (l := 0) (by rw [h])]; exact e)
    · exact hc.last r h
  · refine ⟨hc.win,hc.ban3,hc.ban2,fun r h => ?_,hc.last⟩
    rcases List.mem_cons.1 h with h|h
    · exact not_alive (l := 1) (by rw [CapU.leaf_congr (p := r) (q := p) (l := 1) h]; exact e)
    · exact hc.low r h
  · refine ⟨hc.win,hc.ban3,fun r h => ?_,hc.low,hc.last⟩
    rcases List.mem_cons.1 h with h|h
    · obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact not_alive (l := 2) (by rw [CapU.wotsLeafAt_two_congr h1 h2]; exact e)
    · exact hc.ban2 r h
  · refine ⟨hc.win,fun r h => ?_,hc.ban2,hc.low,hc.last⟩
    rcases List.mem_cons.1 h with h|h
    · exact not_alive (l := 3) (by rw [CapU.wotsLeafAt_three_congr h]; exact e)
    · exact hc.ban3 r h

variable (raw)
def StepResult (w : Plant) (raw : CtrTab) (h : Hash) (p : HTPos) (l : Nat) (hl : l < 3) :
    Option (Selected × Active × PrefixCache) → Prop
  | none => selected w.vals w.sr (wotsLeafAt ⟨l+1, by omega⟩ p).sub = none
  | some (v,a,c') =>
      selected w.vals w.sr (here p ⟨l,by omega⟩) = some v.pair ∧
      wordsOf w.vals w.sr raw (wotsLeafAt ⟨l+1,by omega⟩ p) = some (0,v.word) ∧
      a = Corr.activeAt h (skSeedOf w.key) l (htTree l p.nat) (p.leafAt l) ∧ Ready w raw c'

include hpa in
theorem tree_step {p : HTPos} {l : Nat} (hl : l < 3) {up : VT × VT}
    (hu : P (here p ⟨l+1, by omega⟩) = some up) (hc : Ready w raw c) :
    StepResult w raw oracle p l hl
      (evalWithAnswerFn oracle (signTreeM seed p l (sibling p (l+1) up) c)) := by
  rw [signTreeM]
  dsimp only
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, ← Corr.coef, Corr.eval_leaf, evalWithAnswerFn_pure]
    exact ⟨(hc.win p l hl v hit).1, (hc.win p l hl v hit).2, rfl, hc⟩
  | none =>
    have key := (replay hpa pm raw base).layer_eq p l hl up hu
    unfold layer at key
    dsimp only at key ⊢
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, key]
    cases he : P (here p ⟨l, by omega⟩) with
    | none =>
      rw [evalWithAnswerFn_pure, StepResult, sub_succ p hl]
      exact he
    | some q =>
      have hw := word_eq hpa pm raw base hu (q := q) (by rw [sub_succ p hl]; exact he)
      dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, StepResult]
      dsimp only [upCtx]
      rw [if_pos rfl, Corr.eval_leaves _ _ (by omega) _ _ (by
        rintro i ⟨⟩; exact Red.leafAt_lt p (by omega))]
      exact ⟨he,hw,rfl,hc.add p hl _ he hw⟩

end ShrincsGolfCandidate.S2769.Red.SignU
