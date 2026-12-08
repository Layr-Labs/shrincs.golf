import ShrincsGolfCandidate.S2795.RedSignRun
import ShrincsGolfCandidate.S2795.RedDiscUse
import ShrincsGolfCandidate.S2795.RedBillLaw

/-!
# A signature sends only `Sent` values, and signed words are consistent (`RedSignSent.lean`)

`sigVals_labels`: every value in a signature is the circuit's value at a label that depends only on the digest and the words.
`sent_chainLabs`, `sent_nodeLabs` and others: these labels are `Sent`. `sigVals_congr`: two circuits that agree on everything disclosed give
the same signature.

`signedWords T sd` holds the words of the leaves on the routes of `sd`. A leaf's word comes from one fixed table `T`, so the order of the
messages does not matter. `signer_requests`: `SignedConsistent` and `SkipOk` hold for every list of requests.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Labels of a signature -/

def edgeLabs (g : GoodDigest) : List Label := (List.finRange 15).flatMap fun r => (List.finRange (roundL r.val)).map (needEdge g r)

theorem ownerSib_lt (g : GoodDigest) (k : Fin g.pos.uLog) :
    k.val ≤ posULog (posFin g.pos).val - 1 ∧ g.owner 0 / 2 ^ k.val ^^^ 1 < 2 ^ (posULog (posFin g.pos).val - k.val) := by
  have eL : posULog (posFin g.pos).val = g.pos.uLog := posULog_nat g.pos
  have hk := k.isLt
  have ho : g.owner 0 < 2 ^ posULog (posFin g.pos).val := gd_owner_zero g
  refine ⟨by omega, ?_⟩
  have e : 2 ^ (posULog (posFin g.pos).val - k.val) = 2 * 2 ^ (posULog (posFin g.pos).val - k.val - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : g.owner 0 / 2 ^ k.val < 2 ^ (posULog (posFin g.pos).val - k.val) := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; rwa [show k.val + (posULog (posFin g.pos).val - k.val) = posULog (posFin g.pos).val by omega]
  rw [e] at h1 ⊢; exact xor_one_lt h1

def ownerLabs (g : GoodDigest) : List Label :=
  (List.finRange g.pos.uLog).map fun k => .inr (ownerNode (posFin g.pos) k.val (g.owner 0 / 2 ^ k.val ^^^ 1) (ownerSib_lt g k).1 (ownerSib_lt g k).2)

/-- Chain values that leaf `w` opens for the word `ds`, and its path. -/
def openLabs (w : WotsLeaf) (ds : List Nat) : List Label :=
  (List.finRange (htL w.l.val)).map fun c => chainLabel w.l w.tree w.leaf c (htW w.l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _)

theorem pathSib_lt (w : WotsLeaf) (j : Fin (htHeight w.l.val - shallow w.l.val w.leaf.val)) : shallow w.l.val w.leaf.val + j.val < htHeight w.l.val ∧
    leafIdx w.l.val w.leaf.val / 2 ^ j.val ^^^ 1 < htWidth w.l.val (shallow w.l.val w.leaf.val + j.val) := by
  have hj := j.isLt
  have := leafIdx_div_lt w.leaf.isLt j.val (by omega)
  refine ⟨by omega, ?_⟩
  rw [htWidth_eq (by omega)] at this ⊢; exact xor_one_lt this

def pathLabs (w : WotsLeaf) : List Label :=
  (List.finRange (htHeight w.l.val - shallow w.l.val w.leaf.val)).map fun j =>
    .inr (htNode w.l w.tree (shallow w.l.val w.leaf.val + j.val) (leafIdx w.l.val w.leaf.val / 2 ^ j.val ^^^ 1) (pathSib_lt w j).1.le (pathSib_lt w j).2)

section
variable (v : CircuitVals)

theorem ftsEdges_labs (g : GoodDigest) : ftsEdges v g = (edgeLabs g).map (labelNode v) := by
  unfold ftsEdges edgeLabs
  rw [List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun r _ => ?_
  rw [List.map_map, ← map_finRange]
  refine List.map_congr_left fun d _ => ?_
  unfold edgeOut; rw [dif_pos ⟨r.isLt, gd_owner_lt g r.isLt, d.isLt⟩]
  unfold edgeVal; rw [dif_pos ⟨sib_lt d.isLt (choice_leaf_lt g.ch r.isLt), Nat.sub_le _ _⟩]; rfl

theorem ftsPath_labs (g : GoodDigest) : ftsPath v g = (ownerLabs g).map (labelNode v) := by
  unfold ftsPath ownerLabs
  rw [List.map_map, ← map_finRange]
  refine List.map_congr_left fun k _ => ?_
  unfold ownerVal; rw [dif_pos (ownerSib_lt g k)]; rfl

theorem guard_labs (g : GoodDigest) :
    guardVal v (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0) = labelNode v (needGuard g) := by
  unfold guardVal; rw [dif_pos ⟨gd_owner_last g, choice_leaf_lt g.ch (by decide), Nat.sub_le _ _⟩]; rfl

theorem opened_labs (w : WotsLeaf) (ds : List Nat) : openedAt v w.l w.tree w.leaf ds = (openLabs w ds).map (labelNode v) := by
  unfold openedAt openLabs; rw [List.map_map]; rfl

theorem path_labs (w : WotsLeaf) : authPath (rowsOf v w) w.l.val w.leaf.val = (pathLabs w).map (labelNode v) := by
  unfold pathLabs
  rw [List.map_map]
  refine List.ext_getElem (by simp [authPath]) fun j h1 h2 => ?_
  have hj : j < htHeight w.l.val - shallow w.l.val w.leaf.val := by simpa [authPath] using h1
  have e : (authPath (rowsOf v w) w.l.val w.leaf.val).getD j 0 = _ := authPath_getD (v := v) w.l w.tree w.leaf.isLt hj
  rw [List.getD_eq_getElem _ _ h1] at e
  rw [List.getElem_map, List.getElem_finRange]
  exact e.trans (htVal_eq _ _ _ (pathSib_lt w ⟨j, hj⟩).2)
end

/-- The other half of the top tree. -/
def topSibLab (lf3 : Nat) : Label := .inr (topChild (if topHalf lf3 = 0 then 1 else 0))

/-- All 132 chain values of a signature. -/
def chainLabs (g : GoodDigest) (x : Fin 4 → Nat × List Nat) : List Label :=
  edgeLabs g ++ openLabs (wotsLeafAt 0 g.pos) (x 0).2 ++ openLabs (wotsLeafAt 1 g.pos) (x 1).2 ++ openLabs (wotsLeafAt 2 g.pos) (x 2).2 ++
    openLabs (wotsLeafAt 3 g.pos) (x 3).2

def singleLabs (w : WotsLeaf) : List Label := ((pathLabs w).drop 1).take ((pathLabs w).length - 1 - htDbl w.l.val)
def doubleLabs (w : WotsLeaf) : List Label := (pathLabs w).drop ((pathLabs w).length - htDbl w.l.val)
/-- All 36 Merkle nodes of a signature. -/
def nodeLabs (g : GoodDigest) : List Label :=
  (ownerLabs g).take g.pos.sh ++ singleLabs (wotsLeafAt 0 g.pos) ++ singleLabs (wotsLeafAt 1 g.pos) ++ singleLabs (wotsLeafAt 2 g.pos) ++ singleLabs (wotsLeafAt 3 g.pos) ++
    (ownerLabs g).drop g.pos.sh ++ doubleLabs (wotsLeafAt 0 g.pos) ++ doubleLabs (wotsLeafAt 1 g.pos) ++ doubleLabs (wotsLeafAt 2 g.pos) ++ (doubleLabs (wotsLeafAt 3 g.pos)).take (htDbl 3 - 1)

theorem chainLabs_length (g : GoodDigest) (x : Fin 4 → Nat × List Nat) : (chainLabs g x).length = N_CHAINS := by
  have e : (edgeLabs g).length = 46 := by
    unfold edgeLabs; rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange]
    decide
  have o : ∀ w ds, (openLabs w ds).length = htL w.l.val := fun w ds => by unfold openLabs; rw [List.length_map, List.length_finRange]
  unfold chainLabs
  simp only [List.length_append, e, o]; rfl

theorem pathLabs_length (w : WotsLeaf) : (pathLabs w).length = htHeight w.l.val - shallow w.l.val w.leaf.val := by
  unfold pathLabs; rw [List.length_map, List.length_finRange]

theorem nodeLabs_length (g : GoodDigest) : (nodeLabs g).length = N_MERKLE := by
  have h : singleOff g.pos 4 = 2 := singleOff_four g.pos
  have o : (ownerLabs g).length = g.pos.uLog := by unfold ownerLabs; rw [List.length_map, List.length_finRange]
  have s : ∀ l : Fin 4, (singleLabs (wotsLeafAt l g.pos)).length = singleLen g.pos l.val := fun l => by
    unfold singleLabs; rw [List.length_take, List.length_drop, pathLabs_length]; exact min_eq_left (Nat.sub_le _ _)
  have d : ∀ l : Fin 4, (doubleLabs (wotsLeafAt l g.pos)).length = htDbl l.val := fun l => by
    have hs := shallow_le l.val (g.pos.leafAt l.val)
    have : ∀ l < 4, htDbl l + 1 ≤ htHeight l := by decide
    have := this _ l.isLt
    unfold doubleLabs; rw [List.length_drop, pathLabs_length]
    change htHeight l.val - shallow l.val (g.pos.leafAt l.val) - (htHeight l.val - shallow l.val (g.pos.leafAt l.val) - htDbl l.val) = _
    omega
  unfold nodeLabs
  simp only [List.length_append, List.length_take, List.length_drop, o, s, d]
  simp only [singleOff] at h
  have hu : g.pos.uLog = 4 + g.pos.sh := rfl
  change min g.pos.sh g.pos.uLog + singleLen g.pos 0 + singleLen g.pos 1 + singleLen g.pos 2 + singleLen g.pos 3 + (g.pos.uLog - g.pos.sh) + 8 + 8 + 8 + 6 = 36
  omega

/-- **Every value in a signature is the circuit's value at a label** that depends only on the digest and the words. -/
theorem sigVals_labels (v : CircuitVals) (r : RVal) (g : GoodDigest) (x : Fin 4 → Nat × List Nat) : sigVals v r g x =
    { r := r
      ctr := fun l => (x l).1
      authTopRem := (authTopStrip (labelNode v (topSibLab g.pos.lf3.val))).1
      auth0Rem := fun l => (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l g.pos))))).1
      guard := labelNode v (needGuard g)
      chains := fun i => labelNode v ((chainLabs g x)[i.val]'(by rw [chainLabs_length]; exact i.isLt))
      merkle := fun j => labelNode v ((nodeLabs g)[j.val]'(by rw [nodeLabs_length]; exact j.isLt)) } := by
  have get : ∀ (L : List Label) (i : Nat) (hi : i < L.length), (L.map (labelNode v)).getD i 0 = labelNode v L[i] := fun L i hi => by
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
  have sg : ∀ l : Fin 4, ∀ y, singles l.val (layerOut v (wotsLeafAt l g.pos) y).path = (singleLabs (wotsLeafAt l g.pos)).map (labelNode v) := fun l y => by
    unfold layerOut singles singleLabs; dsimp only; rw [path_labs, ← List.map_drop, ← List.map_take, List.length_map]; rfl
  have db : ∀ l : Fin 4, ∀ y, doubles l.val (layerOut v (wotsLeafAt l g.pos) y).path = (doubleLabs (wotsLeafAt l g.pos)).map (labelNode v) := fun l y => by
    unfold layerOut doubles doubleLabs; dsimp only; rw [path_labs, ← List.map_drop, List.length_map]; rfl
  have op : ∀ l : Fin 4, ∀ y, (layerOut v (wotsLeafAt l g.pos) y).chains = (openLabs (wotsLeafAt l g.pos) y.2).map (labelNode v) := fun l y => opened_labs v _ _
  unfold sigVals mkSig
  rw [ParsedSig.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, guard_labs v g, ?_, ?_⟩
  · funext l; fin_cases l <;> rfl
  · rw [show topSib (topRows v) g.pos.lf3.val = _ from topSib_rows g.pos.lf3.isLt]; rfl
  · funext l; fin_cases l <;> rfl
  · funext i
    rw [← get, chainLabs, List.map_append, List.map_append, List.map_append, List.map_append, ← ftsEdges_labs, ← op, ← op, ← op, ← op]; rfl
  · funext j
    rw [← get, nodeLabs]
    simp only [List.map_append, List.map_take, List.map_drop]
    have hfl : (ftsPath v g).length - 4 = g.pos.sh := by unfold ftsPath HTPos.uLog; simp
    rw [← ftsPath_labs, ← hfl, ← sg 0 (x 0), ← sg 1 (x 1), ← sg 2 (x 2), ← sg 3 (x 3), ← db 0 (x 0), ← db 1 (x 1), ← db 2 (x 2), ← db 3 (x 3)]; rfl

/-! ### These labels are sent -/

section
variable {sd : List GoodDigest} {sw : Words} {g : GoodDigest} {x : Fin 4 → Nat × List Nat}

theorem sent_topSibLab (lf3 : Nat) : Sent sd sw (topSibLab lf3) := .top _

theorem sent_pathLabs {w : WotsLeaf} (hw : (sw w).isSome) : ∀ u ∈ pathLabs w, Sent sd sw u := by
  intro u hu
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
  exact .path w.l w.tree _ _ (pathSib_lt w j).1 (pathSib_lt w j).2 ⟨w.leaf, hw, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]⟩

theorem sent_openLabs {w : WotsLeaf} {ds : List Nat} (hw : sw w = some ds) : ∀ u ∈ openLabs w ds, Sent sd sw u := by
  intro u hu
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
  exact .chain w.l w.tree w.leaf c _ _ ⟨ds, hw, rfl⟩

theorem sent_auth0 {w : WotsLeaf} (hw : (sw w).isSome) : Sent sd sw (.inr (auth0Site w)) := by
  have h := leafIdx_lt w.leaf.isLt
  rw [htWidth_eq (shallow_lt _ _)] at h
  exact .path w.l w.tree _ _ (shallow_lt _ _) (by rw [htWidth_eq (shallow_lt _ _)]; exact xor_one_lt h)
    ⟨w.leaf, hw, le_rfl, by rw [Nat.sub_self, pow_zero, Nat.div_one]⟩

theorem sent_chainLabs (hg : g ∈ sd) (hw : ∀ l, sw (wotsLeafAt l g.pos) = some (x l).2) : ∀ u ∈ chainLabs g x, Sent sd sw u := by
  intro u hu
  simp only [chainLabs, List.mem_append] at hu
  rcases hu with (((hu | hu) | hu) | hu) | hu
  · obtain ⟨r, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hu
    exact sent_needEdge hg r d
  · exact sent_openLabs (hw 0) u hu
  · exact sent_openLabs (hw 1) u hu
  · exact sent_openLabs (hw 2) u hu
  · exact sent_openLabs (hw 3) u hu

theorem sent_nodeLabs (hg : g ∈ sd) (hw : ∀ l, (sw (wotsLeafAt l g.pos)).isSome) : ∀ u ∈ nodeLabs g, Sent sd sw u := by
  have o : ∀ u ∈ ownerLabs g, Sent sd sw u := fun u hu => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    exact .tree (posFin g.pos) k.val _ _ _ ⟨g.ch, ⟨g.pos, rfl, hg⟩, by rw [gd_owner_eq]⟩
  have s : ∀ l, ∀ u ∈ singleLabs (wotsLeafAt l g.pos), Sent sd sw u := fun l u hu => sent_pathLabs (hw l) u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have d : ∀ l, ∀ u ∈ doubleLabs (wotsLeafAt l g.pos), Sent sd sw u := fun l u hu => sent_pathLabs (hw l) u (List.mem_of_mem_drop hu)
  intro u hu
  simp only [nodeLabs, List.mem_append] at hu
  rcases hu with ((((((((hu | hu) | hu) | hu) | hu) | hu) | hu) | hu) | hu) | hu
  exacts [o u (List.mem_of_mem_take hu), s 0 u hu, s 1 u hu, s 2 u hu, s 3 u hu,
    o u (List.mem_of_mem_drop hu), d 0 u hu, d 1 u hu, d 2 u hu, d 3 u (List.mem_of_mem_take hu)]

/-- **Two circuits that agree on everything disclosed give the same signature.** -/
theorem sigVals_congr {v v' : CircuitVals} (hg : g ∈ sd) (hw : ∀ l, sw (wotsLeafAt l g.pos) = some (x l).2)
    (hv : ∀ u, Disclosed sd sw u → labelNode v u = labelNode v' u) (r : RVal) : sigVals v r g x = sigVals v' r g x := by
  have hs : ∀ l, (sw (wotsLeafAt l g.pos)).isSome := fun l => by rw [hw l]; rfl
  rw [sigVals_labels, sigVals_labels, ParsedSig.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, hv _ (.sent (sent_needGuard hg)), ?_, ?_⟩
  · rw [hv _ (.sent (sent_topSibLab _))]
  · funext l; rw [hv _ (.sent (sent_auth0 (hs l)))]
  · funext i; exact hv _ (.sent (sent_chainLabs hg hw _ (List.getElem_mem _)))
  · funext j; exact hv _ (.sent (sent_nodeLabs hg hs _ (List.getElem_mem _)))
end

/-! ### Signed words -/

/-- Words without their counters. -/
def CWords.words (W : CWords) : Words := fun w => (W w).map Prod.snd

open Classical in
/-- Words of the leaves on the routes of `sd`. -/
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

theorem signedWords_at {T : Words} {sd : List GoodDigest} {g : GoodDigest} (hg : g ∈ sd) (l : Fin 4) :
    signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) := if_pos ⟨g, hg, rfl⟩
/-- **Every leaf opens its one word of the table.** -/
theorem signedWords_some {T : Words} {sd : List GoodDigest} {w : WotsLeaf} {ds : List Nat} (h : signedWords T sd w = some ds) :
    T w = some ds ∧ ∃ g ∈ sd, w = wotsLeafAt w.l g.pos := by
  unfold signedWords at h
  split_ifs at h with hg
  exact ⟨h, hg⟩
theorem signedWords_mono {T : Words} {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') (w : WotsLeaf) (ds : List Nat) (h : signedWords T sd w = some ds) :
    signedWords T sd' w = some ds := by
  obtain ⟨e, g, hg, hw⟩ := signedWords_some h
  exact (if_pos ⟨g, hd g hg, hw⟩).trans e
/-- The order of the signatures does not matter. -/
theorem signedWords_congr {T : Words} {sd sd' : List GoodDigest} (hd : ∀ g, g ∈ sd ↔ g ∈ sd') : signedWords T sd = signedWords T sd' := by
  funext w; unfold signedWords; simp only [hd]

/-- Words of the table are words and obey the skip rule. -/
def TabOk (T : Words) : Prop := ∀ w ds, T w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX

theorem skipOk_signed {T : Words} (hT : TabOk T) (sd : List GoodDigest) : SkipOk (signedWords T sd) := fun w ds h => hT w ds (signedWords_some h).1

theorem consistent_signed {T : Words} (hT : TabOk T) {sd : List GoodDigest} (hs : ∀ g ∈ sd, ∀ l, (T (wotsLeafAt l g.pos)).isSome) :
    SignedConsistent sd (signedWords T sd) where
  ofDigest g hg l := by rw [signedWords_at hg]; exact hs g hg l
  toDigest w hw := by obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw; exact (signedWords_some e).2
  valid w ds h := (hT w ds (signedWords_some h).1).1

/-- Words of all leaves under the hash `h`. -/
theorem tabOk_leafWord (h : Hash) (v : CircuitVals) : TabOk (CWords.words (leafWord h v)) := fun w ds e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (leafWord_spec hx).2.2

/-- What the signer signs for `msg`: trial, digest, counters and words. -/
def signedAt (h : Hash) (v : CircuitVals) (sk : SecretKey) (msg : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) :=
  signRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) M_FTS 0 0 [] []
/-- Digests signed for a list of requests. -/
def signedList (h : Hash) (v : CircuitVals) (sk : SecretKey) (ms : List Message) : List GoodDigest := ms.filterMap fun m => (signedAt h v sk m).map fun y => y.2.1

theorem signedAt_spec {h : Hash} {v : CircuitVals} {sk : SecretKey} {msg : Message} {y : Nat × GoodDigest × (Fin 4 → Nat × List Nat)}
    (e : signedAt h v sk msg = some y) : y.1 < M_FTS ∧ trialDigest h v (saltOf h sk msg) msg y.1 = some y.2.1 ∧
      ∀ l, leafWord h v (wotsLeafAt l y.2.1.pos) = some (y.2.2 l) := by
  unfold signedAt at e
  generalize M_FTS = n at e ⊢
  obtain ⟨-, b, c⟩ := signRun_some e; exact ⟨by omega, c⟩

/-- **Every list of signing requests**: the signed digests and opened words are consistent and obey the skip rule, and each signature is
`sigVals` of one of these digests with these words, so `sent_chainLabs`, `sent_nodeLabs` and `sigVals_congr` apply to it. -/
theorem signer_requests {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (sk : SecretKey) (hst : Starts h (skSeedOf sk) v) (ms : List Message) :
    SignedConsistent (signedList h v sk ms) (signedWords (CWords.words (leafWord h v)) (signedList h v sk ms)) ∧
    SkipOk (signedWords (CWords.words (leafWord h v)) (signedList h v sk ms)) ∧
    ∀ m ∈ ms, ∀ sig, evalWithAnswerFn h (signIdeal sk m) = some sig → ∃ i g x, signedAt h v sk m = some (i, g, x) ∧ g ∈ signedList h v sk ms ∧
      sig = encodeSig (sigVals v (rAt (saltOf h sk m) i) g x) ∧
      ∀ l, signedWords (CWords.words (leafWord h v)) (signedList h v sk ms) (wotsLeafAt l g.pos) = some (x l).2 := by
  refine ⟨consistent_signed (tabOk_leafWord h v) fun g hg l => ?_, skipOk_signed (tabOk_leafWord h v) _, fun m hm sig e => ?_⟩
  · obtain ⟨m, -, e⟩ := List.mem_filterMap.1 hg
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold CWords.words; rw [(signedAt_spec hy).2.2 l]; rfl
  · have e' := (eval_signIdeal_run ha sk m hst).symm.trans e
    obtain ⟨⟨i, g, x⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 e'
    have hg : g ∈ signedList h v sk ms := List.mem_filterMap.2 ⟨m, hm, Option.map_eq_some_iff.2 ⟨_, hy, rfl⟩⟩
    refine ⟨i, g, x, hy, hg, rfl, fun l => ?_⟩
    rw [signedWords_at hg]; unfold CWords.words; rw [(signedAt_spec hy).2.2 l]; rfl

end ShrincsGolfCandidate.S2795.Red
