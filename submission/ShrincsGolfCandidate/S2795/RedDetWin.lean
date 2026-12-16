-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedDetFact
import ShrincsGolfCandidate.S2795.RedHtBill
import ShrincsGolfCandidate.S2795.RedSignHt

/-!
# A forgery strikes or uses a new digest (`RedDetWin.lean`)

`extractFact`: proof of `ExtractFact` from `verify_extract` and `strike_billed`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Fewer calls carry the same strike, if all its calls are among them. -/
theorem Strike.restrict {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q Q' : Query → Prop} (a : Strike h v sd sw sc Q)
    (h1 : ∀ s xs, Q (siteQuery s xs) → Q' (siteQuery s xs)) (h2 : ∀ s i x, Q (siteRepQuery s i x) → Q' (siteRepQuery s i x))
    (h3 : ∀ f c m, IsWotsStrike h v sw sc Q f c m → Q' (wotsQuery f c m.1 m.2)) : Strike h v sd sw sc Q' := by
  rcases a with ⟨s, xs, a⟩ | ⟨f, c, m, a⟩
  · exact .inl ⟨s, xs, a.len, h1 _ _ a.first, fun i hi => h2 _ _ _ (a.rep i hi), a.hit, a.bad⟩
  · exact .inr ⟨f, c, m, h3 _ _ _ a, a.other, a.hit⟩

theorem getD_word {W : CWords} {f : WotsLeaf} (h : (W f).isSome) : W f = some ((W f).getD (0, [])) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h
  rw [e]; rfl

/-- The signature of a signed digest, in both forms. -/
theorem sigOf_eq (v : CircuitVals) {W : CWords} {sd : List GoodDigest} {g : GoodDigest} (hg : g ∈ sd) (ha : AliveAt W g.pos) (r : RVal) :
    sigOf v W r g = encodeSig (honestSig v (signedWords W.words sd) W.ctrs r g) := by
  unfold sigOf
  rw [sigVals_eq v r (fun l => ?_) fun l => ?_]
  · rw [signedWords_at hg]; unfold CWords.words; rw [getD_word (ha l)]; rfl
  · unfold CWords.ctrs; rw [getD_word (ha l)]; rfl

theorem tag_wots (f : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery f c a b) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _

/-- A counter strike is never one of the signer's own counter calls. -/
theorem not_open_of_strike {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {Q : Query → Prop} {f : WotsLeaf} {c : Nat} {m : Node × Node}
    (a : IsWotsStrike h v (signedWords (CWords.words (leafWord h v)) sd) (CWords.ctrs (leafWord h v)) Q f c m) :
    ¬ OpenCall v (leafWord h v) sd (signedWords (CWords.words (leafWord h v)) sd) (wotsQuery f c m.1 m.2) := by
  intro o
  have ho := a.other
  obtain ⟨ds, hw, hit⟩ := a.hit
  generalize hq : wotsQuery f c m.1 m.2 = q at o ho hit
  have ht := congrArg queryTag hq
  rw [tag_wots] at ht
  cases o with
  | site s hd => rw [canonicalQuery, queryTag_siteQuery] at ht; exact absurd ht (by decide)
  | rep s i hi hd => rw [queryTag_siteRepQuery] at ht; exact absurd ht (by decide)
  | wots f' c' x hs hx hc =>
    have e := congrArg wotsFrame hq
    rw [wotsFrame_wotsQuery, wotsFrame_wotsQuery] at e
    obtain rfl : f = f' := congrArg Prod.fst (Option.some.inj e)
    have hx1 : CWords.ctrs (leafWord h v) f = x.1 := by unfold CWords.ctrs; rw [hx]; rfl
    rcases Nat.eq_or_lt_of_le hc with rfl | hc
    · exact ho (by unfold signedCall; rw [hx1])
    · exact ctrs_first h v sd f hs c' (by omega) (hit.trans hw.symm)

/-- **Extraction**, with the bookkeeping of the detached game. -/
theorem extractFact : ExtractFact := by
  intro h w sigs checks msg sig W V sd hsig hch hver hnew hck
  have hT : TabOk W.words := tabOk_leafWord h w.vals
  have hcons : SignedConsistent sd (signedWords W.words sd) := consistent_signed hT fun g hg l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    unfold CWords.words; rw [Option.isSome_map]; exact (hsig x hx).1 l
  have hsc : ∀ f, (signedWords W.words sd f).isSome → W.ctrs f < 2 ^ 24 := fun f hf => ctrs_lt h w.vals sd f hf
  rcases verify_extract (h := h) (v := w.vals) (sc := W.ctrs) hcons hsc hver with a | ⟨r, g, hq, hd, hcov, hal, -, e⟩
  · have circ : ∀ q ∈ asked h V, queryTag q = TAG_CIRCUIT → ¬ HonestCall w.vals sd (signedWords W.words sd) W.ctrs q → ∃ ch ∈ checks, ch.2.2.1 = q := by
      intro q hq ht hn
      rcases hck q hq with o | o | o
      · cases o with
        | site s hd => exact absurd (.site s hd) hn
        | rep s i hi hd => exact absurd (.rep s i hi hd) hn
        | wots f c x hs hx hc => rw [tag_wots] at ht; exact absurd ht (by decide)
      · rw [o] at ht; exact absurd ht (by decide)
      · exact o
    have b : Strike h w.vals sd (signedWords W.words sd) W.ctrs (fun q => q ∈ asked h V ∧
        (¬ HonestCall w.vals sd (signedWords W.words sd) W.ctrs q → ∃ ch ∈ checks, ch.2.2.1 = q)) := by
      refine a.restrict (fun s xs hq => ⟨hq, circ _ hq (queryTag_siteQuery _ _)⟩) (fun s i x hq => ⟨hq, circ _ hq (queryTag_siteRepQuery _ _ _)⟩)
        fun f c m a => ⟨a.call, fun _ => ?_⟩
      rcases hck _ a.call with o | o | o
      · exact absurd o (not_open_of_strike a)
      · rw [tag_wots] at o; exact absurd o (by decide)
      · exact o
    rcases strike_billed (tgt := W.words) (fun f ds e => (signedWords_some e).1) hsc (checks := checks) (fun ch hm => (hch ch hm).1) (fun q hq => hq.2) b with
      ⟨q, hq, hn, hb⟩ | hb
    · obtain ⟨ch, hm, rfl⟩ := hq.2 hn
      obtain ⟨h1, h2, h3⟩ := hch ch hm
      refine .inl ⟨ch, hm, ?_⟩
      rw [h1]
      exact hb _ _ h2 fun f ds e => signedWords_mono h2 f ds (by rwa [h3] at e)
    · exact .inr (.inl hb)
  · refine .inr (.inr ⟨r, g, hq, hd, hcov, fun l => ?_, fun x hx ⟨e1, e2⟩ => hnew x hx ?_⟩)
    · obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 (hal l)
      have := (signedWords_some e).1
      rw [← Option.isSome_map (f := Prod.snd), show (W (wotsLeafAt l g.pos)).map Prod.snd = some ds from this]; rfl
    · obtain ⟨h1, h2⟩ := hsig x hx
      rw [e1, e2, hd] at h2
      rw [sigOf_eq w.vals (sd := sd) (List.mem_map.2 ⟨x, hx, rfl⟩) h1, e, e1, e2, Option.some.inj h2]

end ShrincsGolfCandidate.S2795.Red
