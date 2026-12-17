import ShrincsGolfCandidate.Match.RedPkFCalls

/-!
# Signatures of the detached game show disclosed values only (`PkGSig.lean`)

Second half of E3 (`sigOf_seen`) of `BillDet.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkG

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red

section
open S2795.Red (decodeBy_spec)
variable {sd : List GoodDigest} {sw : Words} {a b : Plant}

theorem openAns_seen (_hc : SignedConsistent sd sw) (h : Seen sd sw a b) (raw : CtrTab) (q : Query) :
    openAns b raw sd sw q = openAns a raw sd sw q := by
  unfold openAns
  rcases hf : frame q with _ | ⟨s,xs⟩
  swap
  · dsimp only
    by_cases ho : InOpen sd sw s
    · have he : (parents s).map (labelNode b.vals) = (parents s).map (labelNode a.vals) :=
        List.map_congr_left fun u hu => h.label (ho u hu)
      rw [he,PkF.examined_seen h ho,h.open_raw (decodeBy_spec hf).1.2.1 ho]
    · simp [ho]
  dsimp only
  cases hn : nodeFrame q with
  | some c =>
    have eq : c.q = q := (decodeBy_spec hn).2
    rw [← eq]; exact node_seen h (decodeBy_spec hn).1
  | none =>
    dsimp only
    cases hr : rootFrame q with
    | some p => simp only [h.top,h.rt]
    | none =>
      dsimp only
      rcases hw : wotsFrame q with _ | ⟨f,c,x,y⟩
      swap
      · exact offer_seen h hw
      dsimp only
      rcases he : rootRepFrame q with _ | ⟨j,x⟩
      swap
      · simp only [h.rt]
      dsimp only
      cases hg : guardFrame q with
      | none => rfl
      | some g =>
        have eq : g.q = q := (decodeBy_spec hg).2
        rw [← eq]; exact guard_seen h g

end

section
variable {T : Words} {sd : List GoodDigest}
theorem signedWords_at {g : GoodDigest} (hg : g ∈ sd) (l : Fin 4) : signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) := if_pos ⟨g, hg, rfl⟩
theorem signedWords_some {w : WotsLeaf} {ds : List Nat} (h : signedWords T sd w = some ds) : T w = some ds ∧ ∃ g ∈ sd, w = wotsLeafAt w.l g.pos := by
  unfold signedWords at h
  split_ifs at h with hg
  exact ⟨h, hg⟩
theorem signedWords_mono {sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') (w : WotsLeaf) (ds : List Nat) (h : signedWords T sd w = some ds) :
    signedWords T sd' w = some ds := by
  obtain ⟨e, g, hg, hw⟩ := signedWords_some h
  exact (if_pos ⟨g, hd g hg, hw⟩).trans e
end

section
variable {sd : List GoodDigest} {sw : Words} {a b : Plant} (h : Seen sd sw a b)
include h

theorem l3CarryOf_seen : l3CarryOf b.vals b.sr = l3CarryOf a.vals a.sr := by
  have ht : pairA b.vals (b.sr topTree) topTree = pairA a.vals (a.sr topTree) topTree :=
    h.htPair 3 _ (.inl rfl)
  rw [pairA_none up_top,pairA_none up_top] at ht
  unfold l3CarryOf
  rw [ht]

theorem ftsOut_seen {g : GoodDigest} (hg : g ∈ sd) : ftsOut b g = ftsOut a g := h.ftsOut_eq hg

theorem layerOut_seen {f : WotsLeaf} {x : Nat × List Nat} (hp : Pub sd sw (.ht f.l f.tree))
    (hx : sw f = some x.2) : layerOut b f x = layerOut a f x := by
  have he : ∀ c : Fin (htL f.l.val),
      labelNode b.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)) =
      labelNode a.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)) :=
    fun c => h.label (.sent (.chain f c _ _ ⟨x.2,hx,rfl⟩))
  unfold layerOut
  dsimp only
  rw [h.htPair _ _ hp,funext he]
end

/-- At a signed digest all four parent words and all four underlying
searches are public. This needs only that digest to be live. -/
theorem words_at {sd : List GoodDigest} (raw : CtrTab) {a b : Plant}
    (h : Seen sd (signedWords (wordsOf a.vals a.sr raw).words sd) a b)
    {g : GoodDigest} (hg : g ∈ sd) (hW : AliveAt (wordsOf a.vals a.sr raw) g.pos) (l : Fin 4) :
    wordsOf b.vals b.sr raw (wotsLeafAt l g.pos) = wordsOf a.vals a.sr raw (wotsLeafAt l g.pos) := by
  have hs (j : Fin 4) : (signedWords (wordsOf a.vals a.sr raw).words sd (wotsLeafAt j g.pos)).isSome := by
    rw [signedWords_at hg,CWords.words,Option.isSome_map]; exact hW j
  apply signed_word h raw (hs l)
  obtain ⟨k,hk⟩ := l
  cases k with
  | zero =>
    rw [show (⟨0,hk⟩ : Fin 4) = 0 from rfl, SignU.sub_zero]
    exact ⟨g.ch,g.pos,rfl,hg⟩
  | succ k =>
    rw [SignU.sub_succ g.pos (by omega)]
    exact .inr ⟨(wotsLeafAt ⟨k,by omega⟩ g.pos).leaf,hs _⟩

/-- E3. A signature depends on shown values only, once its digest is signed. -/
theorem sigOf_seen {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (h : Seen sd (signedWords (wordsOf a.vals a.sr raw).words sd) a b) {g : GoodDigest} (hg : g ∈ sd)
    (hW : AliveAt (wordsOf a.vals a.sr raw) g.pos) (r : MRVal) : sigOf b (wordsOf b.vals b.sr raw) r g = sigOf a (wordsOf a.vals a.sr raw) r g := by
  have hs : ∀ l, signedWords (wordsOf a.vals a.sr raw).words sd (wotsLeafAt l g.pos) = some ((wordsOf a.vals a.sr raw (wotsLeafAt l g.pos)).getD (0, [])).2 := fun l => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hW l)
    rw [signedWords_at hg]; unfold CWords.words; rw [hx]; rfl
  unfold sigOf
  rw [ftsOut_seen h hg]
  apply congrArg encodeSig
  apply SignU.mkSig_congr
  intro l hl
  rw [dif_pos hl,dif_pos hl,words_at raw h hg hW]
  exact layerOut_seen h (.inr ⟨(wotsLeafAt ⟨l,hl⟩ g.pos).leaf,by rw [hs];rfl⟩) (hs _)

/-- **A skipped digest shows nothing that `Seen` does not fix.** -/
theorem alive_seen {sd : List GoodDigest} {sw : Words} (raw : CtrTab) {a b : Plant} (h : Seen sd sw a b) (p : HTPos) : AliveAt (wordsOf b.vals b.sr raw) p ↔ AliveAt (wordsOf a.vals a.sr raw) p :=
  forall_congr' fun _ => by rw [(words_seen raw h _).1]

/-- The words of the signed leaves are shown. -/
theorem signed_seen {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (hs : ∀ g ∈ sd, AliveAt (wordsOf a.vals a.sr raw) g.pos)
    (h : Seen sd (signedWords (wordsOf a.vals a.sr raw).words sd) a b) : signedWords (wordsOf b.vals b.sr raw).words sd = signedWords (wordsOf a.vals a.sr raw).words sd := by
  funext w
  unfold signedWords
  split_ifs with hw
  · obtain ⟨g, hg, e⟩ := hw
    unfold CWords.words
    rw [e, words_at raw h hg (hs g hg)]
  · rfl

end ShrincsGolfCandidate.S2769.Red.PkG
