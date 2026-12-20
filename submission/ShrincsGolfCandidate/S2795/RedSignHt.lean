-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedHtMain

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

def CWords.ctrs (W : CWords) : Ctrs := fun w => ((W w).map Prod.fst).getD 0

theorem words_some {W : CWords} {w : WotsLeaf} {ds : List Nat} (h : W.words w = some ds) : W w = some (W.ctrs w, ds) := by
  obtain ⟨⟨c, u⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold CWords.ctrs; rw [hx]; rfl

theorem sigVals_eq (v : CircuitVals) {sw : Words} {sc : Ctrs} (r : RVal) {g : GoodDigest} {x : Fin 4 → Nat × List Nat}
    (hw : ∀ l, sw (wotsLeafAt l g.pos) = some (x l).2) (hc : ∀ l, sc (wotsLeafAt l g.pos) = (x l).1) : sigVals v r g x = honestSig v sw sc r g := by
  have e : ∀ l, layerOut v (wotsLeafAt l g.pos) (x l) = honestLayer v sw sc g.pos l := fun l => by
    unfold layerOut honestLayer
    rw [hw l, hc l, LayerOut.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [← topPair_rows]; rfl
  unfold sigVals honestSig
  rw [e 0, e 1, e 2, e 3, show topSib (topRows v) g.pos.lf3.val = honestTopSib v g.pos from topSib_rows g.pos.lf3.isLt]; rfl

theorem ctrs_lt (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (w : WotsLeaf)
    (hw : (signedWords (CWords.words (leafWord h v)) sd w).isSome) : CWords.ctrs (leafWord h v) w < 2 ^ 24 := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw
  exact (leafWord_spec (words_some (signedWords_some e).1)).1.trans (by unfold htMaxCtr; split <;> decide)

theorem ctrs_first (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (w : WotsLeaf)
    (hw : (signedWords (CWords.words (leafWord h v)) sd w).isSome) : ∀ c < CWords.ctrs (leafWord h v) w,
      decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w c (msgPair v w).1 (msgPair v w).2)) ≠ signedWords (CWords.words (leafWord h v)) sd w := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw
  have hx := words_some (signedWords_some e).1
  obtain ⟨n, -, -, -, -, hok, -⟩ := searchV_some hx
  intro c hc hd
  rw [e] at hd
  rw [searchV_first hx c (Nat.zero_le _) hc ds hd] at hok; cases hok

end ShrincsGolfCandidate.S2795.Red
