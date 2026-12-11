import ShrincsGolfCandidate.S2795.RedHtMain
import ShrincsGolfCandidate.S2795.RedBillRep

/-!
# The site bill pays for every strike (`RedHtBill.lean`)

`strike_billed`: a strike contains a call that is not honest and is bad (`queryBad`, priced by `query_price`), also for any earlier state of the
signer; or it is a pair of calls at a doubled node that completes `RepWin`, which the potential `repPot` pays (`repCost`, also in `query_price`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832

variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}

/-- Calls that anybody can repeat from the signatures: sites with disclosed inputs, the second calls of doubled nodes on the honest first
answer, and the counter calls of the signed leaves. -/
inductive HonestCall (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (sc : Ctrs) : Query → Prop
  | site (s : Site) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (canonicalQuery v s)
  | rep (s : Site) (i : Nat) (hi : i < siteExtra s) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (siteRepQuery s i (callAns v s i))
  | wots (w : WotsLeaf) (hs : (sw w).isSome) : HonestCall v sd sw sc (signedCall v sc w)

theorem queryTag_wotsCall (w : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery w c a b) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _

theorem not_honest_site {s : Site} {xs : List Node} (hl : xs.length = (parents s).length)
    (hb : ¬ (xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)) : ¬ HonestCall v sd sw sc (siteQuery s xs) := by
  intro a
  generalize hq : siteQuery s xs = q at a
  cases a with
  | site t hd =>
    obtain ⟨rfl, e⟩ := siteQuery_inj (hl.trans (parents_length s)) ((List.length_map _).trans (parents_length t)) hq
    exact hb ⟨e, hd⟩
  | rep t i hi hd => exact siteQuery_ne_siteRepQuery s t xs i _ hq
  | wots w hs =>
    have e := congrArg queryTag hq
    rw [queryTag_siteQuery, signedCall, queryTag_wotsCall] at e
    exact absurd e (by decide)

theorem not_honest_rep {s : Site} {i : Nat} {x : BitVec 256} (hi : i < siteExtra s) (hx : x ≠ callAns v s i) :
    ¬ HonestCall v sd sw sc (siteRepQuery s i x) := by
  intro a
  generalize hq : siteRepQuery s i x = q at a
  cases a with
  | site t hd => exact siteQuery_ne_siteRepQuery t s _ i x hq.symm
  | rep t j hj hd => obtain ⟨rfl, rfl, e⟩ := siteRepQuery_inj hi hj hq; exact hx e
  | wots w hs =>
    have e := congrArg queryTag hq
    rw [queryTag_siteRepQuery, signedCall, queryTag_wotsCall] at e
    exact absurd e (by decide)

theorem not_honest_wots {w : WotsLeaf} {c : Nat} {m : Node × Node} (hc : c < 2 ^ 24) (hsc : ∀ w, (sw w).isSome → sc w < 2 ^ 24)
    (hne : wotsQuery w c m.1 m.2 ≠ signedCall v sc w) : ¬ HonestCall v sd sw sc (wotsQuery w c m.1 m.2) := by
  intro a
  generalize hq : wotsQuery w c m.1 m.2 = q at a
  cases a with
  | site t hd =>
    have e := congrArg queryTag hq
    rw [canonicalQuery, queryTag_siteQuery, queryTag_wotsCall] at e
    exact absurd e (by decide)
  | rep t i hi hd =>
    have e := congrArg queryTag hq
    rw [queryTag_siteRepQuery, queryTag_wotsCall] at e
    exact absurd e (by decide)
  | wots w' hs =>
    obtain ⟨rfl, _⟩ := wotsQuery_inj hc (hsc w' hs) hq
    exact hne hq

/-- The signer's search stops at the first counter with its word, so a strike on the honest pair uses a later counter. -/
theorem IsWotsStrike.later {w : WotsLeaf} {ctr : Nat} (a : IsWotsStrike h v sw sc Q w ctr (msgPair v w))
    (hfirst : ∀ c < sc w, decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w c (msgPair v w).1 (msgPair v w).2)) ≠ sw w) : sc w < ctr := by
  obtain ⟨ds, e, hd⟩ := a.hit
  rcases Nat.lt_trichotomy ctr (sc w) with hl | hl | hl
  · exact absurd (hd.trans e.symm) (hfirst ctr hl)
  · exact absurd (by rw [hl]; rfl) a.other
  · exact hl

/-- **A counter strike is a bad call.** `tgt` holds at least the signed words. -/
theorem queryBad_of_wots {tgt : Words} {w : Plant} {f : WotsLeaf} {c : Nat} {m : Node × Node} (htgt : ∀ f ds, sw f = some ds → tgt f = some ds)
    (a : IsWotsStrike h w.vals sw sc Q f c m) (sd' : List GoodDigest) (sw' : Words) :
    queryBad tgt sd' sw' (wotsQuery f c m.1 m.2) (h (wotsQuery f c m.1 m.2)) w := by
  obtain ⟨ds, e, hd⟩ := a.hit
  have ht := queryTag_wotsCall f c m.1 m.2
  have h1 : frame (wotsQuery f c m.1 m.2) = none := frame_none_of_tag (by rw [ht]; decide)
  have h2 : repFrame (wotsQuery f c m.1 m.2) = none := repFrame_none_of_tag (by rw [ht]; decide)
  have h3 : prfAny (wotsQuery f c m.1 m.2) = none := by
    rcases hp : prfAny (wotsQuery f c m.1 m.2) with _ | x
    · rfl
    · have e := (decodeBy_spec hp).2
      have := congrArg queryTag e
      rw [ht, queryTag_prfQuery] at this; exact absurd this (by decide)
  have h4 : prfMsgFrame (wotsQuery f c m.1 m.2) = none := by
    rcases hp : prfMsgFrame (wotsQuery f c m.1 m.2) with _ | x
    · rfl
    · have := queryTag_of_prfMsgFrame hp
      rw [ht] at this; exact absurd this (by decide)
  unfold queryBad
  rw [h1, h2, h3, h4, wotsFrame_wotsQuery]
  exact .inr ⟨ds, htgt f ds e, hd⟩

/-- A completed pair of calls at a doubled node, from wrong inputs. -/
theorem repWin_of_isStrike {s : Site} {xs : List Node} (a : IsStrike h v sd sw Q s xs) (h1 : siteExtra s = 1) (hx : xs ≠ (parents s).map (labelNode v))
    {checks : List Check} (hans : ∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1) (hck : ∀ q, Q q → ¬ HonestCall v sd sw sc q → ∃ ch ∈ checks, ch.2.2.1 = q) :
    RepWin v (repFirstOf checks) (repMidOf checks) s := by
  have hne : s ≠ topRootSite := ne_topRootSite_of_extra (by omega)
  have hhit := a.hit
  rw [h1, matchesSite, if_neg hne] at hhit
  obtain ⟨ch, hm, e⟩ := hck _ a.first (not_honest_site a.len fun b => hx b.1)
  refine ⟨h (siteQuery s xs), List.mem_filterMap.2 ⟨ch, hm, ?_⟩, ?_⟩
  · unfold repFirstStep; rw [e, frame_siteQuery s xs a.len, hans ch hm, e]; exact if_neg (by omega)
  set y := h (siteQuery s xs) with hy
  by_cases hc : y = callAns v s 0
  · refine ⟨v.av s, ?_, rfl⟩
    have hmid : midOf v (repMidOf checks) s 0 y = some (v.av s) := by
      unfold midOf
      rw [if_pos (by omega), h1, if_pos hc, ← callAns_last v s, h1]
    rw [h1, RepeatCore.endOf, hmid]; rfl
  · refine ⟨h (siteRepQuery s 0 y), ?_, hhit⟩
    obtain ⟨ch2, hm2, e2⟩ := hck _ (a.rep 0 (by omega)) (not_honest_rep (by omega) hc)
    have e2 : ch2.2.2.1 = siteRepQuery s 0 y := e2
    have hin : (s, 0, y, h (siteRepQuery s 0 y)) ∈ repMidOf checks := by
      refine List.mem_filterMap.2 ⟨ch2, hm2, ?_⟩
      unfold repMidStep
      rw [e2, frame_siteRepQuery, repFrame_siteRepQuery s 0 y (by omega), hans ch2 hm2, e2]; rfl
    have hall : ∀ e ∈ repMidOf checks, e.2.2.2 = h (siteRepQuery e.1 e.2.1 e.2.2.1) := by
      intro e he
      obtain ⟨ch, hmem, hst⟩ := List.mem_filterMap.1 he
      unfold repMidStep at hst
      rcases hfr : frame ch.2.2.1 with _ | _
      · rw [hfr] at hst
        obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 hst
        rw [← he]; dsimp only
        rw [hans ch hmem, (siteRepQuery_of_repFrame hp).1]
      · rw [hfr] at hst; cases hst
    have hlook : repLookup (repMidOf checks) s 0 y = some (h (siteRepQuery s 0 y)) := by
      unfold repLookup
      generalize hf : List.find? _ (repMidOf checks) = r
      rcases r with _ | e
      · exact absurd (List.find?_eq_none.1 hf _ hin) (by simp)
      · have hp := List.find?_some hf
        simp only [decide_eq_true_eq] at hp
        rw [Option.map_some, hall e (List.mem_of_find?_eq_some hf), hp.1, hp.2.1, hp.2.2]
    have hmid : midOf v (repMidOf checks) s 0 y = some (h (siteRepQuery s 0 y)) := by
      unfold midOf
      rw [if_pos (by omega), h1, if_neg hc]; exact hlook
    rw [h1, RepeatCore.endOf, hmid]; rfl

/-- **The bill pays for every strike.** `checks` holds the calls of `Q` that are not honest, with their answers. The bad call is bad at every
earlier state `sd', sw'` of the signer, so it was bad when it was made. -/
theorem strike_billed {tgt : Words} {w : Plant} (htgt : ∀ f ds, sw f = some ds → tgt f = some ds) (hsc : ∀ f, (sw f).isSome → sc f < 2 ^ 24)
    {checks : List Check} (hans : ∀ ch ∈ checks, ch.2.2.2 = h ch.2.2.1) (hck : ∀ q, Q q → ¬ HonestCall w.vals sd sw sc q → ∃ ch ∈ checks, ch.2.2.1 = q)
    (a : Strike h w.vals sd sw sc Q) :
    (∃ q, Q q ∧ ¬ HonestCall w.vals sd sw sc q ∧ ∀ sd' sw', (∀ g ∈ sd', g ∈ sd) → (∀ f ds, sw' f = some ds → sw f = some ds) →
      queryBad tgt sd' sw' q (h q) w) ∨ ∃ s, RepWin w.vals (repFirstOf checks) (repMidOf checks) s := by
  rcases a with ⟨s, xs, a⟩ | ⟨f, c, m, a⟩
  · have hnh := not_honest_site (sc := sc) a.len a.bad
    by_cases h0 : siteExtra s = 0
    · refine .inl ⟨_, a.first, hnh, fun sd' sw' _ _ => ?_⟩
      have b := a.hit
      rw [h0] at b
      unfold queryBad; rw [frame_siteQuery s xs a.len]; exact .inr ⟨h0, b⟩
    · have h1 : siteExtra s = 1 := by have := siteExtra_le s; omega
      by_cases hx : xs = (parents s).map (labelNode w.vals)
      · refine .inl ⟨_, a.first, hnh, fun sd' sw' hd hw => ?_⟩
        have hu : ∃ u ∈ parents s, ¬ Disclosed sd sw u := by
          by_contra hd; push Not at hd; exact a.bad ⟨hx, hd⟩
        obtain ⟨u, hu, hn⟩ := hu
        unfold queryBad; rw [frame_siteQuery s xs a.len]
        refine .inl ⟨⟨u, hu, fun b => hn (disclosed_mono hd hw u b)⟩, fun i u hi _ => ?_⟩
        rw [hx, List.getElem?_map, hi]; rfl
      · exact .inr ⟨s, repWin_of_isStrike a h1 hx hans hck⟩
  · have hm : wotsQuery f (c % 2 ^ 24) m.1 m.2 = wotsQuery f c m.1 m.2 := wotsQuery_mod f c m.1 m.2
    refine .inl ⟨_, a.call, ?_, fun sd' sw' _ _ => queryBad_of_wots htgt a sd' sw'⟩
    rw [← hm]
    exact not_honest_wots (Nat.mod_lt _ (by decide)) hsc (by rw [hm]; exact a.other)

end ShrincsGolfCandidate.S2795.Red
