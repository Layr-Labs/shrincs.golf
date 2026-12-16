-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedHtMain

/-!
# The signer in the form of the hypertree extraction (`RedSignHt.lean`)

`signer_ht`: for every list of requests, with the opened words `sw` and the counters `sc`, every signature is `encodeSig (honestSig v sw sc r g)`.
`ctrs_lt` is the hypothesis `hsc` of `verify_extract`, `ctrs_first` the hypothesis of `IsWotsStrike.later`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Counters without their words. -/
def CWords.ctrs (W : CWords) : Ctrs := fun w => ((W w).map Prod.fst).getD 0

theorem words_some {W : CWords} {w : WotsLeaf} {ds : List Nat} (h : W.words w = some ds) : W w = some (W.ctrs w, ds) := by
  obtain ⟨⟨c, u⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold CWords.ctrs; rw [hx]; rfl

/-- The two forms of the honest signature agree. -/
theorem sigVals_eq (v : CircuitVals) {sw : Words} {sc : Ctrs} (r : RVal) {g : GoodDigest} {x : Fin 4 → Nat × List Nat}
    (hw : ∀ l, sw (wotsLeafAt l g.pos) = some (x l).2) (hc : ∀ l, sc (wotsLeafAt l g.pos) = (x l).1) : sigVals v r g x = honestSig v sw sc r g := by
  have e : ∀ l, layerOut v (wotsLeafAt l g.pos) (x l) = honestLayer v sw sc g.pos l := fun l => by
    unfold layerOut honestLayer
    rw [hw l, hc l, LayerOut.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [← topPair_rows]; rfl
  unfold sigVals honestSig
  rw [e 0, e 1, e 2, e 3, show topSib (topRows v) g.pos.lf3.val = honestTopSib v g.pos from topSib_rows g.pos.lf3.isLt]; rfl

/-- **Every signed counter is below `2 ^ 24`.** -/
theorem ctrs_lt (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (w : WotsLeaf)
    (hw : (signedWords (CWords.words (leafWord h v)) sd w).isSome) : CWords.ctrs (leafWord h v) w < 2 ^ 24 := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw
  exact (leafWord_spec (words_some (signedWords_some e).1)).1.trans (by unfold htMaxCtr; split <;> decide)

/-- **The search stops at the first hit**: no counter before the signed one gives the signed word. -/
theorem ctrs_first (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (w : WotsLeaf)
    (hw : (signedWords (CWords.words (leafWord h v)) sd w).isSome) : ∀ c < CWords.ctrs (leafWord h v) w,
      decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w c (msgPair v w).1 (msgPair v w).2)) ≠ signedWords (CWords.words (leafWord h v)) sd w := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw
  have hx := words_some (signedWords_some e).1
  obtain ⟨n, -, -, -, -, hok, -⟩ := searchV_some hx
  intro c hc hd
  rw [e] at hd
  rw [searchV_first hx c (Nat.zero_le _) hc ds hd] at hok; cases hok

/-- **The signer for the extraction.** `sd`, `sw`, `sc`: signed digests, opened words, counters. Each signature is `honestSig` of the digest that
its salt gives; the last two facts are what `forge_extract` asks of the log. -/
theorem signer_ht {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (sk : SecretKey) (hst : Starts h (skSeedOf sk) v) (ms : List Message) :
    let sd := signedList h v sk ms
    let sw := signedWords (CWords.words (leafWord h v)) sd
    let sc := CWords.ctrs (leafWord h v)
    SignedConsistent sd sw ∧ SkipOk sw ∧ (∀ w, (sw w).isSome → sc w < 2 ^ 24) ∧
    ∀ m ∈ ms, ∀ sig, evalWithAnswerFn h (signIdeal sk m) = some sig → ∃ i < M_FTS, ∃ g ∈ sd, sig = encodeSig (honestSig v sw sc (rAt (saltOf h sk m) i) g) ∧
      decodeHMsgTarget (l3CarryOf v) (h (wireHMsg (rAt (saltOf h sk m) i) m)) = some g := by
  intro sd sw sc
  obtain ⟨h1, h2, h3⟩ := signer_requests ha sk hst ms
  refine ⟨h1, h2, ctrs_lt h v sd, fun m hm sig e => ?_⟩
  obtain ⟨i, g, x, hy, hg, rfl, hw⟩ := h3 m hm sig e
  obtain ⟨hi, hd, hx⟩ := signedAt_spec hy
  refine ⟨i, hi, g, hg, ?_, hd⟩
  rw [sigVals_eq v (sw := sw) (sc := sc) _ hw fun l => ?_]
  change ((leafWord h v (wotsLeafAt l g.pos)).map Prod.fst).getD 0 = _
  rw [hx l]; rfl

end ShrincsGolfCandidate.S2795.Red
