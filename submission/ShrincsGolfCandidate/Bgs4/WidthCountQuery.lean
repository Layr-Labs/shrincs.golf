import ShrincsGolfCandidate.Bgs4.WidthCountSign
namespace ShrincsGolfCandidate.Bgs4.WidthCount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered coverageDensity)
open Security.BlindBound (phi pendSum tag3Sum guessWeight remCredit stepCost)
open WidthBlind
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000
attribute [local irreducible] M_FTS M_WOTS htMaxCtr htSearchCap LIFETIME treehashM searchLoop sampleVec firstSome patchAt
open private pendingUnsampled_congr firstUndisclosedIdx_spec from ShrincsGolfCandidate.Bgs4.Security.BlindBound
theorem blindAllowed_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {q : Query}
    {act : ProbComp (BitVec 256 × BlindState mFts mWots)}
    (hinv : CountInv tape st) (ha : blindAllowedRaw st q = some act) :
    (∀ p ∈ support act, CountInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue act (fun p => phi tape p.2) ≤ phi tape st := by
  classical
  unfold blindAllowedRaw at ha
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    rw [hfr] at ha; dsimp only at ha
    split_ifs at ha with hcond
    injection ha with hact; subst hact
    constructor
    · intro r hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨q', hq', rfl⟩
      exact ⟨(ensureNh_support hinv hq').1, (ensureNh_support hinv hq').2.1⟩
    · rw [expectedValue_bind]
      apply expectedValue_le_of_support
      intro q' hq'
      simp only [expectedValue_pure]
      exact (ensureNh_support hinv hq').2.2.le
  | none =>
    rw [hfr] at ha; dsimp only at ha
    cases hh : hMsgFrame q with
    | some p =>
      rcases p with ⟨c, r, msg⟩
      rw [hh] at ha; dsimp only at ha
      cases hfts : st.ftsMap msg with
      | none => rw [hfts] at ha; cases ha
      | some raw =>
        rw [hfts] at ha; dsimp only at ha
        split_ifs at ha with hcond
        injection ha with hact; subst hact
        exact ⟨fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hinv, rfl⟩,
          by simp⟩
    | none =>
      rw [hh] at ha; dsimp only at ha
      cases hw : wotsFrame q with
      | none => rw [hw] at ha; cases ha
      | some p =>
        rcases p with ⟨w, c, nd⟩
        rw [hw] at ha; dsimp only at ha
        cases hwr : st.wotsRawMap w with
        | none => rw [hwr] at ha; cases ha
        | some raw =>
          rw [hwr] at ha; dsimp only at ha
          split_ifs at ha with hcond
          injection ha with hact; subst hact
          exact ⟨fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hinv, rfl⟩,
            by simp⟩


theorem site_unsampled {mF mW : Nat} {st : BlindState mF mW} {s : Site} (h : st.nvMap s=none)
    (lo : Bool) (v : Node) : ∀ g∈WidthPending.siteGuesses lo s v, PendingUnsampled st g := by
  cases lo <;> simp only [WidthPending.siteGuesses,Bool.false_eq_true,if_false,if_true,
    List.mem_cons,List.not_mem_nil,or_false]
  · rintro g rfl; exact h
  · rintro g (rfl|rfl) <;> exact h

theorem parent_unsampled {mF mW : Nat} {tape : List GoodDigest} {st : BlindState mF mW}
    (ok : CountInv tape st) (s : Site) (xs : List Node) :
    ∀ g∈WidthPending.parentList st s xs, PendingUnsampled st g := by
  unfold WidthPending.parentList
  cases h:firstUndisclosedIdx st.sd st.sw 0 (parents s) with
  | none => simp
  | some v =>
    obtain ⟨i,u⟩:=v; dsimp only
    cases hd : xs[i]? with
    | none => simp
    | some v =>
      have hidden := (firstUndisclosedIdx_spec _ _ _ _ _ _ h).2
      cases u with
      | inl sd =>
        intro g hg
        have eq : g = .seed sd (nodeLo v) := List.mem_singleton.mp hg
        subst g
        cases hsv : st.svMap sd with
        | none => exact hsv
        | some a => exact False.elim (hidden (ok.hsv sd (by simp [hsv])))
      | inr par =>
        apply site_unsampled
        cases hnv : st.nvMap par with
        | none => rfl
        | some a => exact False.elim (hidden (ok.hnv par (by simp [hnv])))

theorem record_inv {mFts mWots : Nat} {tape : List GoodDigest} {st : BlindState mFts mWots}
    (hinv : CountInv tape st) (q : Query) (y : BitVec 256) :
    CountInv tape (WidthPending.recordBad st q y) ∧
    (WidthPending.recordBad st q y).tapeRest = st.tapeRest := by
  classical
  unfold WidthPending.recordBad
  cases hfr : frame q with
  | some v =>
    obtain ⟨s,xs⟩:=v; dsimp only
    have base : ∀ g∈WidthPending.parentList st s xs++st.pending, PendingUnsampled st g := fun g hg =>
      (List.mem_append.mp hg).elim (parent_unsampled hinv s xs g) (hinv.hpending g)
    unfold WidthPending.recordFrame
    cases hv : st.nvMap s with
    | some nd =>
      exact ⟨⟨hinv.hcons,hinv.hsv,hinv.hnv,hinv.hrLo,hinv.hwotsSigned,
        fun g hg => pendingUnsampled_congr rfl rfl rfl (base g hg),
        hinv.htapeRest,hinv.hftsTape,hinv.hsdTape⟩,rfl⟩
    | none =>
      refine ⟨⟨hinv.hcons,hinv.hsv,hinv.hnv,hinv.hrLo,hinv.hwotsSigned,?_,
        hinv.htapeRest,hinv.hftsTape,hinv.hsdTape⟩,rfl⟩
      intro g hg
      exact pendingUnsampled_congr rfl rfl rfl ((List.mem_append.mp hg).elim
        (site_unsampled hv _ _ g) (base g))
  | none =>
    unfold blindRecordBad; simp only [hfr]
    split_ifs with ht1 ht2
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
    · refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
        hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · trivial
      · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
    · cases hh : hMsgFrame q with
      | some p =>
        rcases p with ⟨_, r, msg⟩
        dsimp only
        refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
          hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
        intro g hg
        dsimp only at hg
        by_cases hnot : msg ∉ st.signedMsgs
        · rw [if_pos hnot] at hg
          rcases List.mem_cons.mp hg with rfl | hmem
          · cases hr : st.rLoMap msg with
            | none => exact hr
            | some _ => exact absurd (hinv.hrLo msg (by simp [hr])) hnot
          · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
        · rw [if_neg hnot] at hg
          exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg)
      | none =>
        cases hw : wotsFrame q with
        | some p =>
          rcases p with ⟨w, _, nd⟩
          dsimp only
          refine ⟨⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned, ?_,
            hinv.htapeRest, hinv.hftsTape, hinv.hsdTape⟩, rfl⟩
          intro g hg
          dsimp only at hg
          by_cases hsw : st.sw w = none
          · simp only [hsw, ↓reduceIte] at hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · cases hnv : st.nvMap (honestMsgSite w) with
              | none => exact hnv
              | some _ =>
                exact absurd (hinv.hnv (honestMsgSite w) (by simp [hnv]))
                  (not_disclosed_honestMsgSite hinv.hcons hsw)
            · exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hmem)
          · simp only [hsw, ↓reduceIte] at hg
            exact pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg)
        | none =>
          exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩

theorem blindQuery_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots}
    (hinv : CountInv tape st) (q : Query) :
    (∀ p ∈ support (blindQueryRaw st q), CountInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue (blindQueryRaw st q) (fun p => phi tape p.2) ≤ phi tape st + stepCost tape := by
  unfold blindQueryRaw
  cases ha : blindAllowedRaw st q with
  | some act =>
    obtain ⟨hsup, hexp⟩ := blindAllowed_step hinv ha
    exact ⟨hsup, hexp.trans le_self_add⟩
  | none =>
    cases hc : st.cache q with
    | some y =>
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hinv, rfl⟩
      · simp only [expectedValue_pure]; exact le_self_add
    | none =>
      cases hw : wotsFrame q with
      | some p =>
        rcases p with ⟨w, _, _⟩
        constructor
        · intro r hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨⟨_, st1⟩, h1, y, _, rfl⟩
          obtain ⟨hinv1, ht1, _⟩ := ensureWotsTgt_support hinv h1
          obtain ⟨hinv2, ht2⟩ := record_inv hinv1 q y
          exact ⟨hinv2, ht2.trans ht1⟩
        · rw [expectedValue_bind]
          apply expectedValue_le_of_support
          intro ⟨_, st1⟩ h1
          obtain ⟨_, _, hphi1⟩ := ensureWotsTgt_support hinv h1
          simp only [expectedValue_bind, expectedValue_pure]
          rw [← hphi1]
          exact WidthStep.expected_record tape st1 q
      | none =>
        constructor
        · intro r hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨y, _, rfl⟩
          exact record_inv hinv q y
        · simp only [expectedValue_bind, expectedValue_pure]
          exact WidthStep.expected_record tape st q


end ShrincsGolfCandidate.Bgs4.WidthCount
#print axioms ShrincsGolfCandidate.Bgs4.WidthCount.blindQuery_step
