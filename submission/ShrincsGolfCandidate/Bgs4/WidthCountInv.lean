import ShrincsGolfCandidate.Bgs4.WidthBlind
import ShrincsGolfCandidate.Bgs4.WidthStep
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
open private pendingUnsampled_congr probEvent_pendingHit_extendSecrets_le one_le_sum_map_of_mem ite_any_le_sum_map expectedValue_list_sum sum_map_le_sum_map from ShrincsGolfCandidate.Bgs4.Security.BlindBound
structure CountInv {mFts mWots : Nat}
    (tape : List GoodDigest) (st : BlindState mFts mWots) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hsv : ∀ sd, (st.svMap sd).isSome = true → Disclosed st.sd st.sw (.inl sd)
  hnv : ∀ s, (st.nvMap s).isSome = true → Disclosed st.sd st.sw (.inr s)
  hrLo : ∀ m, (st.rLoMap m).isSome = true → m ∈ st.signedMsgs
  hwotsSigned : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    ∃ raw, st.wotsRawMap w = some raw ∧
      firstSome (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (ctr0, cw0)
  hpending : ∀ g ∈ st.pending, PendingUnsampled st g
  htapeRest : ∀ gd ∈ st.tapeRest, gd ∈ tape
  hftsTape : ∀ m raw ctr gd, st.ftsMap m = some raw →
    firstSome decodeHMsg mFts raw = some (ctr, gd) → gd ∈ tape
  hsdTape : ∀ gd ∈ st.sd, gd ∈ tape

theorem boundInv_of_fields {mFts mWots : Nat}
    {tape : List GoodDigest} {st1 st2 : BlindState mFts mWots} (h : CountInv tape st1)
    (hsv : st2.svMap = st1.svMap) (hnv : st2.nvMap = st1.nvMap)
    (hrLo : st2.rLoMap = st1.rLoMap) (hfts : st2.ftsMap = st1.ftsMap)
    (hw : st2.wotsRawMap = st1.wotsRawMap) (hsd : st2.sd = st1.sd)
    (hsw : st2.sw = st1.sw) (hsm : st2.signedMsgs = st1.signedMsgs)
    (ht : st2.tapeRest = st1.tapeRest) (hp : st2.pending = st1.pending) :
    CountInv tape st2 := by
  refine ⟨hsd ▸ hsw ▸ h.hcons, fun sd hs => hsd ▸ hsw ▸ h.hsv sd (hsv ▸ hs),
    fun s hs => hsd ▸ hsw ▸ h.hnv s (hnv ▸ hs), fun m hm => hsm ▸ h.hrLo m (hrLo ▸ hm),
    fun w c cw hs => hw ▸ h.hwotsSigned w c cw (hsw ▸ hs),
    fun g hg => pendingUnsampled_congr hsv.symm hnv.symm hrLo.symm (h.hpending g (hp ▸ hg)),
    fun gd hgd => h.htapeRest gd (ht ▸ hgd),
    fun m r c gd hm hf => h.hftsTape m r c gd (hfts ▸ hm) hf,
    fun gd hgd => h.hsdTape gd (hsd ▸ hgd)⟩

theorem boundInv_init {mFts mWots : Nat}
    (topNd : Node) (tape : List GoodDigest) :
    CountInv tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) := by
  refine ⟨(blindInv_init (mFts := mFts) (mWots := mWots) topNd tape).hcons,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sd h; simp [initBlindState] at h
  · intro s h
    simp only [initBlindState] at h
    by_cases hs : s = topRootSite
    · subst hs; exact disclosed_topRootSite _ _
    · simp [hs] at h
  · intro m h; simp [initBlindState] at h
  · intro w ctr0 cw0 h; cases h
  · intro g hg; cases hg
  · intro gd hgd; exact hgd
  · intro m raw ctr gd h _; cases h
  · intro gd hgd; cases hgd

theorem phi_init {mFts mWots : Nat}
    (topNd : Node) (tape : List GoodDigest) :
    phi tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) = 0 := by
  simp [phi, tag3Sum, pendSum, initBlindState]

theorem terminal_blindBad_le {mFts mWots : Nat}
    {D : Finset Query} (hD : FullDomain D)
    {tape : List GoodDigest} {st : BlindState mFts mWots} (hinv : CountInv tape st) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      pure (blindBad st (extendSecrets st ωRest))] ≤ phi tape st := by
  rw [probOutput_bind_eq_expectedValue]
  have hpt : ∀ ωRest : FullSecrets mFts mWots,
      Pr[= true | (pure (blindBad st (extendSecrets st ωRest)) : ProbComp Bool)] ≤
        ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        (st.pending.map fun g =>
          if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0).sum := by
    intro ωRest
    rw [probOutput_pure]
    by_cases hbb : blindBad st (extendSecrets st ωRest) = true
    · rw [if_pos hbb.symm]
      unfold blindBad at hbb
      rcases Bool.or_eq_true_iff.mp hbb with h12 | hpend
      · rcases Bool.or_eq_true_iff.mp h12 with hnt3 | htag3
        · rw [if_pos hnt3]
          exact le_trans le_self_add le_self_add
        · obtain ⟨y, hyMem, hyCov⟩ := List.any_eq_true.mp htag3
          have hcovT : hMsgCovered tape y :=
            BgsOccupancy.hMsgCovered_mono hinv.hsdTape (of_decide_eq_true hyCov)
          have h1 : (1 : ENNReal) ≤ tag3Sum tape st.tag3Ans :=
            one_le_sum_map_of_mem hyMem (by rw [if_pos hcovT])
          exact h1.trans (le_add_self.trans le_self_add)
      · have h1 := ite_any_le_sum_map st.pending (pendingHit (extendSecrets st ωRest))
        rw [if_pos hpend] at h1
        exact h1.trans le_add_self
    · have hne : true ≠ blindBad st (extendSecrets st ωRest) := fun heq => hbb heq.symm
      rw [if_neg hne]; exact bot_le
  calc
    expectedValue (sampleFullSecrets mFts mWots D)
        (fun ωRest => Pr[= true | (pure (blindBad st (extendSecrets st ωRest)) : ProbComp Bool)])
      ≤ expectedValue (sampleFullSecrets mFts mWots D)
          (fun ωRest =>
            ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
            (st.pending.map fun g =>
              if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0).sum) :=
        expectedValue_mono _ hpt
    _ = expectedValue (sampleFullSecrets mFts mWots D)
          (fun _ => (if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        (st.pending.map fun g =>
          expectedValue (sampleFullSecrets mFts mWots D)
            (fun ωRest => if pendingHit (extendSecrets st ωRest) g = true then (1 : ENNReal) else 0)).sum := by
        rw [expectedValue_add, expectedValue_list_sum]
    _ ≤ ((if st.badNonTag3 = true then (1 : ENNReal) else 0) + tag3Sum tape st.tag3Ans) +
        pendSum st.pending := by
        apply add_le_add (expectedValue_le_of_le _ fun _ => le_rfl)
        unfold pendSum
        apply sum_map_le_sum_map
        intro g hg
        rw [expectedValue_ite_one]
        exact probEvent_pendingHit_extendSecrets_le hD st g (hinv.hpending g hg)
    _ = phi tape st := rfl


end ShrincsGolfCandidate.Bgs4.WidthCount
#print axioms ShrincsGolfCandidate.Bgs4.WidthCount.terminal_blindBad_le
