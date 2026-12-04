import ShrincsGolfCandidate.Bgs4.WidthCoupleAbsorb
import ShrincsGolfCandidate.Bgs4.WidthRecord

namespace ShrincsGolfCandidate.Bgs4.WidthCouple
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered coverageDensity sampleGoodDigest)
open WidthBlind WidthFull WidthDetach
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw WidthFull.projectedProgram
theorem revealRLo_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (msg : Message)
    (hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BitVec 128 × BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st' r,
      st'.rLoMap msg = some r →
      (∀ m, (st'.rLoMap m).isSome ↔ (st.rLoMap m).isSome ∨ m = msg) →
      st'.svMap = st.svMap → st'.nvMap = st.nvMap → st'.ftsMap = st.ftsMap →
      st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) →
      (∀ ωRest, DetDom st' (detSt (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st' ωRest)] ≤
      Pr[= true | kBlind (r, st')]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st ωRest)] ≤
    Pr[= true | revealRLo st msg >>= kBlind] := by
  unfold revealRLo
  cases hr : st.rLoMap msg with
  | some r =>
    simp only [pure_bind]
    refine hk st r hr (fun m => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
    by_cases hm : m = msg
    · subst hm; simp [hr]
    · simp [hm]
  | none =>
    rw [← probOutput_evalSPMF, ← absorb_rLo hD st msg hr kDet, probOutput_evalSPMF]
    simp only [bind_assoc, pure_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro r
    apply mul_le_mul' le_rfl
    let hit := st.pending.any fun g => match g with | .rLo m' v => decide (m' = msg ∧ v = r) | _ => false
    let pend' := st.pending.filter fun g => match g with | .rLo m' _ => decide (m' ≠ msg) | _ => true
    set st' : BlindState mFts mWots :=
      { st with rLoMap := Function.update st.rLoMap msg (some r), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
    have hExt : ∀ ωR, extend st' ωR = extend { st with rLoMap := Function.update st.rLoMap msg (some r) } ωR :=
      fun _ => rfl
    simp_rw [← hExt]
    refine hk st' r (by simp [st']) (fun m => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
    · by_cases hm : m = msg
      · subst hm; simp [st']
      · simp [st', hm]
    · intro g hg
      obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
      have hp0 := hpend g hg0
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed sd' _ => exact hp0
      | site s' _ => exact hp0
      | rLo m' _ =>
        have hne : m' ≠ msg := of_decide_eq_true hflt
        simp only [PendingUnsampled] at hp0 ⊢
        simp [st', Function.update_of_ne hne, hp0]
    · intro ωR
      have hExt2 := extendSecrets_rLo_update_of_none st msg hr r ωR
      have hd0 := hd { ωR with rLo := Function.update ωR.rLo msg r }
      rw [← hExt2, ← hExt ωR] at hd0
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
      · intro hbad
        have h1 := hd0.hbad hbad
        have hrEq : (extend st' ωR).rLo msg = r := by simp [st', extend]
        have heq := revealRLo_pending_equiv st msg r (extend st' ωR) hrEq
        exact heq.trans h1
      · rcases hd0.htag4 p hp with hnt | hne
        · exact Or.inl (by simp [st', hnt])
        · exact Or.inr hne

theorem revealLabel_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (u : Label)
    (hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st',
      (∀ sd, (st'.svMap sd).isSome ↔ (st.svMap sd).isSome ∨ u = .inl sd) →
      (∀ s, (st'.nvMap s).isSome ↔ (st.nvMap s).isSome ∨ u = .inr s) →
      st'.rLoMap = st.rLoMap → st'.ftsMap = st.ftsMap →
      st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) →
      (∀ ωRest, DetDom st' (detSt (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st' ωRest)] ≤
      Pr[= true | kBlind st']) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st ωRest)] ≤
    Pr[= true | revealLabel st u >>= kBlind] := by
  cases u with
  | inl sd =>
    dsimp only [revealLabel, revealSeed]
    cases hs : st.svMap sd with
    | some x =>
      dsimp only; simp only [pure_bind]
      refine hk st (fun sd' => ?_) (fun s' => by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
      by_cases he : sd' = sd
      · subst he; simp [hs]
      · simp [Ne.symm he]
    | none =>
      dsimp only
      rw [← probOutput_evalSPMF, ← absorb_sv hD st sd hs kDet, probOutput_evalSPMF]
      simp only [bind_assoc, pure_bind]
      rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro x
      apply mul_le_mul' le_rfl
      let hit := st.pending.any fun g => match g with | .seed sd' v => decide (sd' = sd ∧ v = x) | _ => false
      let pend' := st.pending.filter fun g => match g with | .seed sd' _ => decide (sd' ≠ sd) | _ => true
      set st' : BlindState mFts mWots :=
        { st with svMap := Function.update st.svMap sd (some x), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
      have hExt : ∀ ωR, extend st' ωR = extend { st with svMap := Function.update st.svMap sd (some x) } ωR :=
        fun _ => rfl
      simp_rw [← hExt]
      refine hk st' (fun sd' => ?_) (fun s' => by simp [st']) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · by_cases he : sd' = sd
        · subst he; simp [st']
        · simp [st', he, Ne.symm he]
      · intro g hg
        obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
        have hp0 := hpend g hg0
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed sd' _ =>
          have hne : sd' ≠ sd := of_decide_eq_true hflt
          simp only [PendingUnsampled] at hp0 ⊢
          simp [st', Function.update_of_ne hne, hp0]
        | site s' _ => exact hp0
        | rLo m' _ => exact hp0
      · intro ωR
        have hExt2 := extendSecrets_sv_update_of_none st sd hs x ωR
        have hd0 := hd { ωR with v := { ωR.v with sv := Function.update ωR.v.sv sd x } }
        rw [← hExt2, ← hExt ωR] at hd0
        refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
        · intro hbad
          have h1 := hd0.hbad hbad
          have hxEq : (extend st' ωR).v.sv sd = x := by simp [st', extend]
          exact (revealSeed_pending_equiv st sd x (extend st' ωR) hxEq).trans h1
        · rcases hd0.htag4 p hp with hnt | hne
          · exact Or.inl (by simp [st', hnt])
          · exact Or.inr hne
  | inr s =>
    dsimp only [revealLabel, revealSite]
    cases hn : st.nvMap s with
    | some nd =>
      dsimp only; simp only [pure_bind]
      refine hk st (fun sd' => by simp) (fun s' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
      by_cases he : s' = s
      · subst he; simp [hn]
      · simp [Ne.symm he]
    | none =>
      dsimp only
      rw [← probOutput_evalSPMF, ← absorb_nv hD st s hn kDet, probOutput_evalSPMF]
      simp only [bind_assoc, pure_bind]
      rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro nd
      apply mul_le_mul' le_rfl
      let hit := st.pending.any fun g => match g with | .site s' v => decide (s' = s ∧ v = nd) | _ => false
      let pend' := st.pending.filter fun g => match g with | .site s' _ => decide (s' ≠ s) | _ => true
      set st' : BlindState mFts mWots :=
        { st with nvMap := Function.update st.nvMap s (some nd), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
      have hExt : ∀ ωR, extend st' ωR = extend { st with nvMap := Function.update st.nvMap s (some nd) } ωR :=
        fun _ => rfl
      simp_rw [← hExt]
      refine hk st' (fun sd' => by simp [st']) (fun s' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · by_cases he : s' = s
        · subst he; simp [st']
        · simp [st', he, Ne.symm he]
      · intro g hg
        obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
        have hp0 := hpend g hg0
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed sd' _ => exact hp0
        | site s' _ =>
          have hne : s' ≠ s := of_decide_eq_true hflt
          simp only [PendingUnsampled] at hp0 ⊢
          simp [st', Function.update_of_ne hne, hp0]
        | rLo m' _ => exact hp0
      · intro ωR
        have hExt2 := extendSecrets_nv_update_of_none st s hn nd ωR
        have hd0 := hd { ωR with v := { ωR.v with nv := Function.update ωR.v.nv s nd } }
        rw [← hExt2, ← hExt ωR] at hd0
        refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
        · intro hbad
          have h1 := hd0.hbad hbad
          have hndEq : (extend st' ωR).v.nv s = nd := by simp [st', extend]
          exact (revealSite_pending_equiv st s nd (extend st' ωR) hndEq).trans h1
        · rcases hd0.htag4 p hp with hnt | hne
          · exact Or.inl (by simp [st', hnt])
          · exact Or.inr hne

theorem revealLabels_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (L : List Label) :
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
      (_hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
      (kDet : FullSecrets mFts mWots → ProbComp Bool)
      (kBlind : BlindState mFts mWots → ProbComp Bool),
      (∀ st',
        (∀ sd, (st'.svMap sd).isSome ↔ (st.svMap sd).isSome ∨ .inl sd ∈ L) →
        (∀ s, (st'.nvMap s).isSome ↔ (st.nvMap s).isSome ∨ .inr s ∈ L) →
        st'.rLoMap = st.rLoMap → st'.ftsMap = st.ftsMap →
        st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
        st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
        st'.log = st.log → st'.cache = st.cache →
        (∀ g ∈ st'.pending, PendingUnsampled st' g) →
        (∀ ωRest, DetDom st' (detSt (extend st' ωRest)) (extend st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st' ωRest)] ≤
        Pr[= true | kBlind st']) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st ωRest)] ≤
      Pr[= true | revealLabels st L >>= kBlind] := by
  induction L with
  | nil =>
    intro st detSt hpend hd kDet kBlind hk
    simp only [revealLabels, pure_bind]
    exact hk st (fun _ => by simp) (fun _ => by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
  | cons u rest ih =>
    intro st detSt hpend hd kDet kBlind hk
    simp only [revealLabels, bind_assoc]
    apply revealLabel_step hD st detSt u hpend hd kDet (fun st1 => revealLabels st1 rest >>= kBlind)
    intro st1 hsv1 hnv1 hr1 hfts1 htgt1 hraw1 hsd1 hsw1 hsm1 hlog1 hc1 hpend1 hd1
    apply ih st1 detSt hpend1 hd1 kDet kBlind
    intro st2 hsv2 hnv2 hr2 hfts2 htgt2 hraw2 hsd2 hsw2 hsm2 hlog2 hc2 hpend2 hd2
    refine hk st2 (fun sd => ?_) (fun s => ?_)
      (hr2.trans hr1) (hfts2.trans hfts1) (htgt2.trans htgt1) (hraw2.trans hraw1)
      (hsd2.trans hsd1) (hsw2.trans hsw1) (hsm2.trans hsm1) (hlog2.trans hlog1) (hc2.trans hc1)
      hpend2 hd2
    · rw [hsv2, hsv1, List.mem_cons, or_assoc]
      exact or_congr_right (or_congr_left eq_comm)
    · rw [hnv2, hnv1, List.mem_cons, or_assoc]
      exact or_congr_right (or_congr_left eq_comm)


end ShrincsGolfCandidate.Bgs4.WidthCouple
