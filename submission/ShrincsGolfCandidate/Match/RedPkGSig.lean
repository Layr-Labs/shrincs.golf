import ShrincsGolfCandidate.Match.RedBillLaw4
import ShrincsGolfCandidate.Match.RedPkGAns

/-!
# Signatures of the detached game show disclosed values only (`PkGSig.lean`)

Second half of E3 (`sigOf_seen`) of `BillDet.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkG

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red

theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  obtain ⟨h0, h1, h2, h3⟩ := HTPos.lt p
  have e1 : htLeaf 1 p.nat = p.lf1.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 9 % 2 ^ 10 = _; omega
  have e3 : htLeaf 3 p.nat = p.lf3.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 28 % 2 ^ 9 = _; omega
  unfold posULog; rw [e1, e3]; rfl
theorem posU_nat (p : HTPos) : posU (posFin p).val = p.U := by unfold posU; rw [show (posFin p).val = p.nat from rfl, posULog_nat]; rfl

theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h]; exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · rw [if_neg (by omega)]; exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)

/-- The sibling leaf, by its number and by its index in the tree. -/
theorem sibLeaf {l lf : Nat} (hl : l < 4) (h : lf < htN l) : lf ^^^ 1 < htN l ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 := by
  have e : htDeep l % 4 = 0 ∧ htN l % 2 = 0 ∧ htDeep l ≤ htN l := by interval_cases l <;> decide
  unfold leafAtIdx shallow leafIdx
  rw [xor_one lf]
  split_ifs <;> first | omega | (exfalso; assumption) | (rw [xor_one]; split_ifs <;> omega)

theorem auth0Site_eq (w : WotsLeaf) : auth0Site w = .htLeaf w.l w.tree ⟨w.leaf.val ^^^ 1, (sibLeaf w.l.isLt w.leaf.isLt).1⟩ := dif_pos _

theorem leafVals_sib (v : CircuitVals) (w : WotsLeaf) :
    (leafVals v w.l w.tree).getD (leafAtIdx w.l.val (shallow w.l.val w.leaf.val) (leafIdx w.l.val w.leaf.val ^^^ 1)) 0 = labelNode v (.inr (auth0Site w)) := by
  obtain ⟨h1, h2⟩ := sibLeaf w.l.isLt w.leaf.isLt
  rw [h2, auth0Site_eq, leafVals_getD v w.l w.tree h1]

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

theorem l3CarryOf_seen : l3CarryOf b.sr = l3CarryOf a.sr := by unfold l3CarryOf; rw [h.sr _ pub_top]

theorem ftsOut_seen {g : GoodDigest} (hg : g ∈ sd) : ftsOut b g = ftsOut a g := by
  have hh : g.ch ∈ hist sd (posFin g.pos).val := ⟨g.pos, rfl, hg⟩
  have es : b.sr (.fts (posFin g.pos)) = a.sr (.fts (posFin g.pos)) := h.sr _ ⟨_, hh⟩
  have e1 : guardVal b.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0) =
      guardVal a.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0) := by
    unfold guardVal
    split_ifs with hx
    · exact h.labels _ (.sent (.guard _ _ _ _ _ ⟨g.ch, hh, by rw [posU_nat]; rfl, rfl, rfl⟩))
    · rfl
  have e2 : ∀ r d, edgeOut b.vals g r d = edgeOut a.vals g r d := fun r d => by
    unfold edgeOut
    dsimp only
    split_ifs with hx
    · refine h.labels _ (.sent (.edge _ _ _ _ _ _ _ ⟨g.ch, hh, congrArg (fun U => CodeW.owner U g.ch r) (posU_nat g.pos), ?_, rfl⟩))
      have := hx.2.2.1
      dsimp only
      rw [show roundL r - (d + 1) = roundL r - 1 - d by omega]
    · rfl
  unfold ftsOut
  dsimp only
  rw [es, e1, funext fun r => congrArg (fun f => (List.range (roundL r)).map f) (funext (e2 r))]

theorem layerOut_seen {f : WotsLeaf} {x : Nat × List Nat} (hp : Pub sd sw (.ht f.l f.tree)) (hx : sw f = some x.2) : layerOut b f x = layerOut a f x := by
  have e1 : ∀ p, authPath f.l.val f.leaf.val (leafVals b.vals f.l f.tree) p = authPath f.l.val f.leaf.val (leafVals a.vals f.l f.tree) p := fun p => by
    unfold authPath
    rw [leafVals_sib, leafVals_sib, h.labels _ (.sent (.sib f (by rw [hx]; rfl)))]
  have e2 : ∀ c : Fin (htL f.l.val), labelNode b.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)) =
      labelNode a.vals (chainLabel f.l f.tree f.leaf c (htW f.l.val - 1 - x.2.getD c.val 0) (Nat.sub_le _ _)) := fun c =>
    h.labels _ (.sent (.chain f c _ _ ⟨x.2, hx, rfl⟩))
  unfold layerOut
  dsimp only
  rw [h.sr _ hp, e1, funext e2]
end

theorem sub_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).sub = .ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree := by
  exact (dif_neg (Nat.succ_ne_zero l)).trans (congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (PkE.below_succ p hl)))

/-- Words on the route of a signed digest are shown. -/
theorem words_at {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (h : Seen sd (signedWords (wordsOf a.sr raw).words sd) a b) {g : GoodDigest} (hg : g ∈ sd)
    (hW : AliveAt (wordsOf a.sr raw) g.pos) (l : Fin 4) : wordsOf b.sr raw (wotsLeafAt l g.pos) = wordsOf a.sr raw (wotsLeafAt l g.pos) := by
  obtain ⟨l, hl⟩ := l
  have e : b.sr (wotsLeafAt ⟨l, hl⟩ g.pos).sub = a.sr (wotsLeafAt ⟨l, hl⟩ g.pos).sub := by
    refine h.sr _ ?_
    cases l with
    | zero =>
      unfold WotsLeaf.sub
      split_ifs with h0
      · exact ⟨g.ch, g.pos, (PkE.below_zero g.pos).symm, hg⟩
      · exact absurd rfl h0
    | succ l =>
      rw [sub_succ g.pos (by omega)]
      refine .inr ⟨(wotsLeafAt ⟨l, by omega⟩ g.pos).leaf, ?_⟩
      have := signedWords_at (T := (wordsOf a.sr raw).words) hg ⟨l, by omega⟩
      refine (congrArg Option.isSome this).trans ?_
      unfold CWords.words; rw [Option.isSome_map]; exact hW _
  unfold wordsOf
  rw [e]

/-- E3. A signature depends on shown values only, once its digest is signed. -/
theorem sigOf_seen {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (h : Seen sd (signedWords (wordsOf a.sr raw).words sd) a b) {g : GoodDigest} (hg : g ∈ sd)
    (hW : AliveAt (wordsOf a.sr raw) g.pos) (r : RVal) : sigOf b (wordsOf b.sr raw) r g = sigOf a (wordsOf a.sr raw) r g := by
  have hs : ∀ l, signedWords (wordsOf a.sr raw).words sd (wotsLeafAt l g.pos) = some ((wordsOf a.sr raw (wotsLeafAt l g.pos)).getD (0, [])).2 := fun l => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hW l)
    rw [signedWords_at hg]; unfold CWords.words; rw [hx]; rfl
  unfold sigOf
  rw [ftsOut_seen h hg]
  congr 2
  funext l
  split_ifs with hl
  · rw [words_at raw h hg hW]
    exact layerOut_seen h (.inr ⟨(wotsLeafAt ⟨l, hl⟩ g.pos).leaf, by rw [hs]; rfl⟩) (hs _)
  · rfl

/-- **A skipped digest shows nothing that `Seen` does not fix.** -/
theorem alive_seen {sd : List GoodDigest} {sw : Words} (raw : CtrTab) {a b : Plant} (h : Seen sd sw a b) (p : HTPos) : AliveAt (wordsOf b.sr raw) p ↔ AliveAt (wordsOf a.sr raw) p :=
  forall_congr' fun _ => by rw [(words_seen raw h _).1]

/-- The words of the signed leaves are shown. -/
theorem signed_seen {sd : List GoodDigest} (raw : CtrTab) {a b : Plant} (hs : ∀ g ∈ sd, AliveAt (wordsOf a.sr raw) g.pos)
    (h : Seen sd (signedWords (wordsOf a.sr raw).words sd) a b) : signedWords (wordsOf b.sr raw).words sd = signedWords (wordsOf a.sr raw).words sd := by
  funext w
  unfold signedWords
  split_ifs with hw
  · obtain ⟨g, hg, e⟩ := hw
    unfold CWords.words
    rw [e, words_at raw h hg (hs g hg)]
  · rfl

end ShrincsGolfCandidate.S2769.Red.PkG
