import ShrincsGolfCandidate.Bgs4.WidthCoupleInteract
import ShrincsGolfCandidate.Bgs4.WidthDetachReal
import ShrincsGolfCandidate.Bgs4.WidthCountOnline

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
theorem fullDomain_projectedDomain (Q : Nat) (adv : Adversary bgs4Sizes) :
    FullDomain (projectedDomain Q adv) :=
  ⟨mem_listSeed_projectedDomain Q adv,mem_listSite_projectedDomain Q adv,
   mem_listWots_projectedDomain Q adv,mem_listMsg_projectedDomain Q adv⟩

/-- Step 5c: The detached game's winning probability is bounded by the online blind simulator
    run on an independent digest tape `tape ← sampleTape (min Q LIFETIME)` followed by realizing
    unsampled secrets `ωRest ← sampleFullSecrets`. -/
theorem detached_le_blind {mFts mWots : Nat} (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | sampleFullSecrets mFts mWots (projectedDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅] ≤
    Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots (projectedDomain Q adv) >>= fun ωRest =>
        pure (blindBad st (extend st ωRest))] := by
  let D := projectedDomain Q adv
  have hD : FullDomain D := fullDomain_projectedDomain Q adv
  let stEmpty : BlindState mFts mWots :=
    { svMap := fun _ => none, nvMap := fun _ => none, nhMap := fun _ => none,
      rLoMap := fun _ => none, ftsMap := fun _ => none, wotsTgtMap := fun _ => none,
      wotsRawMap := fun _ => none, sd := [], sw := fun _ => none, signedMsgs := [],
      log := [], cache := ∅, tapeRest := [], badNonTag3 := false, pending := [], tag3Ans := [] }
  have hExtEmpty : ∀ ω : FullSecrets mFts mWots, extend stEmpty ω = ω := by
    intro ω; cases ω with
    | mk sk v rLo rHi ftsRaw wotsRaw => cases v; rfl
  have hLHS :
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ω =>
        (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅] =
      Pr[= true | ($ᵗ Node : ProbComp Node) >>= fun topNd =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          (simulateQ shared (detachedGameRaw (extend (initBlindState topNd []) ωRest) Q adv)).run' ∅] := by
    have hinitEq : ∀ topNd : Node,
        initBlindState (mFts := mFts) (mWots := mWots) topNd [] =
          { stEmpty with nvMap := Function.update stEmpty.nvMap topRootSite (some topNd) } := by
      intro topNd
      unfold initBlindState; dsimp only [stEmpty]; congr 1
      funext s; by_cases h : s = topRootSite
      · subst h; simp
      · simp [h]
    have hS :
        𝒮[sampleFullSecrets mFts mWots D >>= fun ω =>
            (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅] =
        𝒮[($ᵗ Node : ProbComp Node) >>= fun topNd =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              (simulateQ shared (detachedGameRaw (extend (initBlindState topNd []) ωRest) Q adv)).run' ∅] := by
      have h1 := absorb_nv hD stEmpty topRootSite rfl
        (fun ω => (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅)
      simp_rw [hExtEmpty] at h1
      simp_rw [hinitEq]
      exact h1.symm
    rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
  have hRHS :
      Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
        runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          pure (blindBad st (extend st ωRest))] =
      Pr[= true | ($ᵗ Node : ProbComp Node) >>= fun topNd =>
        BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
        blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
        (match r.1 with
        | some (some forgery, remAfter) =>
            if r.2.log.Contains forgery.message forgery.signature then pure r.2
            else blindRunHashRaw (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
        | _ => pure r.2) >>= fun st =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          pure (blindBad st (extend st ωRest))] := by
    have hS :
        𝒮[BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
            runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extend st ωRest))] =
        𝒮[($ᵗ Node : ProbComp Node) >>= fun topNd =>
            BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
            blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
            (match r.1 with
            | some (some forgery, remAfter) =>
                if r.2.log.Contains forgery.message forgery.signature then pure r.2
                else blindRunHashRaw (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
            | _ => pure r.2) >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extend st ωRest))] := by
      have hStep : ∀ tape,
          (runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extend st ωRest))) =
          ($ᵗ Node : ProbComp Node) >>= fun topNd =>
            blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
            (match r.1 with
            | some (some forgery, remAfter) =>
                if r.2.log.Contains forgery.message forgery.signature then pure r.2
                else blindRunHashRaw (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
            | _ => pure r.2) >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extend st ωRest)) := by
        intro tape
        unfold runBlindGameRaw
        simp only [bind_assoc]
        congr 1
      simp_rw [hStep]
      exact evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape (min Q LIFETIME)) ($ᵗ Node) _
    rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
  rw [hLHS, hRHS, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro topNd
  apply mul_le_mul' le_rfl
  set pk := nodeLo topNd
  set st0 : BlindState mFts mWots := initBlindState topNd []
  have hL2 : ∀ ωRest,
      (simulateQ shared (detachedGameRaw (extend st0 ωRest) Q adv)).run' ∅ =
      (simulateQ shared (detachedInteractRaw (extend st0 ωRest) (adv pk) Q (min Q LIFETIME) initDetState)).run st0.cache >>=
        fun p =>
          match p.1.1 with
          | some (some forgery, remAfter) =>
              if p.1.2.log.Contains forgery.message forgery.signature then pure (finalBadRaw p.1.2)
              else (simulateQ shared (detachedRunHashRaw (extend st0 ωRest)
                (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) p.1.2)).run p.2 >>=
                  fun q => pure (finalBadRaw q.1.2)
          | _ => pure (finalBadRaw p.1.2) := by
    intro ωRest
    have hpkEq : nodeLo ((extend st0 ωRest).v.nv topRootSite) = pk := by
      simp [st0, initBlindState, extend, pk]
    unfold detachedGameRaw
    rw [hpkEq, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    apply congrArg (Bind.bind _); funext ⟨⟨res, st1⟩, c1⟩
    cases res with
    | none => simp
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        dsimp only; split_ifs
        · simp
        · rw [simulateQ_bind, StateT.run_bind, map_bind]
          apply congrArg (Bind.bind _); funext ⟨⟨_, st2⟩, _⟩; simp
  simp_rw [hL2]
  have hinitTape : ∀ tape, initBlindState (mFts := mFts) (mWots := mWots) topNd tape = { st0 with tapeRest := tape } :=
    fun _ => rfl
  simp_rw [hinitTape]
  let kBlind : BlindState mFts mWots → Option (Option (Forgery bgs4Sizes) × Nat) → ProbComp Bool :=
    fun st1 res =>
      (match res with
      | some (some forgery, remAfter) =>
          if st1.log.Contains forgery.message forgery.signature then pure st1
          else blindRunHashRaw (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st1 >>= fun q => pure q.2
      | _ => pure st1) >>= fun st2 =>
      sampleFullSecrets mFts mWots D >>= fun ωRest =>
        pure (blindBad st2 (extend st2 ωRest))
  have hkTape : ∀ st' t res, kBlind { st' with tapeRest := t } res = kBlind st' res := by
    intro st' t res
    dsimp only [kBlind]
    cases res with
    | none => simp only [pure_bind]; rfl
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none => simp only [pure_bind]; rfl
      | some forgery =>
        dsimp only; split_ifs
        · simp only [pure_bind]; rfl
        · rw [map_blindRunHash_tapeRest]
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]; rfl
  change _ ≤ Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
    blindInteractRaw (adv pk) Q (min Q LIFETIME) { st0 with tapeRest := tape } >>= fun r => kBlind r.2 r.1]
  apply blind_interact_ge_detached hD (adv pk) Q (min Q LIFETIME) (min Q LIFETIME) le_rfl
    st0 (fun _ => initDetState) (blindInv_init topNd []) (fun ωR => detDom_init topNd [] (extend st0 ωR))
    (fun ω p =>
      match p.1.1 with
      | some (some forgery, remAfter) =>
          if p.1.2.log.Contains forgery.message forgery.signature then pure (finalBadRaw p.1.2)
          else (simulateQ shared (detachedRunHashRaw ω
            (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) p.1.2)).run p.2 >>=
              fun q => pure (finalBadRaw q.1.2)
      | _ => pure (finalBadRaw p.1.2))
    kBlind hkTape
  intro st1 detSt1 res hi1 hd1
  dsimp only [kBlind]
  have hleaf : ∀ (stF : BlindState mFts mWots) (detStF : FullSecrets mFts mWots → DetState),
      BlindInv stF → (∀ ωR, DetDom stF (detStF (extend stF ωR)) (extend stF ωR)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR => pure (finalBadRaw (detStF (extend stF ωR)))] ≤
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR => pure (blindBad stF (extend stF ωR))] := by
    intro stF detStF hiF hdF
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro ωR
    apply mul_le_mul' le_rfl
    simp only [probOutput_pure]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (finalBad_le_blindBad hiF (hdF ωR) h1.symm).symm h2
    · exact bot_le
    · exact le_rfl
  cases res with
  | none =>
    simp only [pure_bind]
    exact hleaf st1 detSt1 hi1 hd1
  | some pair =>
    rcases pair with ⟨osig, remAfter⟩
    cases osig with
    | none =>
      simp only [pure_bind]
      exact hleaf st1 detSt1 hi1 hd1
    | some forgery =>
      dsimp only
      have hlogEq : ∀ ωR, (detSt1 (extend st1 ωR)).log.Contains forgery.message forgery.signature ↔
          st1.log.Contains forgery.message forgery.signature :=
        fun ωR => by rw [(hd1 ωR).hlog]
      by_cases hlog : st1.log.Contains forgery.message forgery.signature
      · simp_rw [show ∀ ωR, (detSt1 (extend st1 ωR)).log.Contains forgery.message forgery.signature from
          fun ωR => (hlogEq ωR).mpr hlog]
        simp only [if_pos hlog, ↓reduceIte, pure_bind]
        exact hleaf st1 detSt1 hi1 hd1
      · simp_rw [show ∀ ωR, ¬ (detSt1 (extend st1 ωR)).log.Contains forgery.message forgery.signature from
          fun ωR h => hlog ((hlogEq ωR).mp h)]
        simp only [if_neg hlog, ↓reduceIte, bind_assoc, pure_bind]
        apply blind_runHash_ge_detached hD
          (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter)
          st1 detSt1 hi1 hd1
          (fun _ q => pure (finalBadRaw q.1.2))
          (fun st2 _ => sampleFullSecrets mFts mWots D >>= fun ωR => pure (blindBad st2 (extend st2 ωR)))
        intro st2 detSt2 _ hi2 hd2
        exact hleaf st2 detSt2 hi2 hd2

end ShrincsGolfCandidate.Bgs4.WidthCouple
