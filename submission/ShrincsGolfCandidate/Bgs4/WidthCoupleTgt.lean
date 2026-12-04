import ShrincsGolfCandidate.Bgs4.WidthCoupleBase
import ShrincsGolfCandidate.Bgs4.WidthCoupleAbsorb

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

private theorem reject_zero (l : Nat) : decodeWots l 0#256 = none := by
  unfold decodeWots
  have hsum : wotsSum (extractWotsDigit l (0#256)) = 0 := by
    unfold wotsSum extractWotsDigit wotsDigitNat
    apply Finset.sum_eq_zero; intro i _
    split_ifs <;> simp
  have hv : htV l ≠ 0 := by rcases l with _ | _ | _ | _ | n <;> simp [htV]
  simp [hsum, hv.symm]


def dummySecrets (mFts mWots : Nat) : FullSecrets mFts mWots :=
  { sk := 0, v := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, rLo := fun _ => 0, rHi := fun _ => 0,
    ftsRaw := fun _ _ => 0, wotsRaw := fun _ _ => 0 }

theorem ensureWotsTgt_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (w : WotsLeaf)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BlindState mFts mWots → ValidWots w.l.val → ProbComp Bool)
    (hk : ∀ st' (tgt : ValidWots w.l.val), BlindInv st' →
      st'.wotsTgtMap w = some tgt →
      st'.nvMap = st.nvMap → st'.wotsRawMap = st.wotsRawMap → st'.ftsMap = st.ftsMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ ωRest, DetDom st' (detSt (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st' ωRest)] ≤
      Pr[= true | kBlind st' tgt]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st ωRest)] ≤
    Pr[= true | ensureWotsTgtRaw st w >>= fun r => kBlind r.2 r.1] := by
  unfold ensureWotsTgtRaw
  cases ht : st.wotsTgtMap w with
  | some tgt =>
    simp only [pure_bind]
    exact hk st tgt hi ht rfl rfl rfl rfl rfl rfl rfl rfl hd
  | none =>
    have hnoneRaw : st.wotsRawMap w = none := by
      cases hr : st.wotsRawMap w with
      | none => rfl
      | some raw =>
        obtain ⟨tgt, htgt, _⟩ := hi.hwotsRawPatch w raw hr
        rw [ht] at htgt; cases htgt
    rw [← probOutput_evalSPMF, ← absorb_wotsTgt hD st w hnoneRaw ht kDet, probOutput_evalSPMF]
    simp only [bind_assoc, pure_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro tgt
    apply mul_le_mul' le_rfl
    set st' : BlindState mFts mWots := { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) }
    have hi' : BlindInv st' := by
      refine ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, ?_, ?_, hi.hpending⟩
      · intro w' ctr0 cw0 hsw'
        obtain ⟨raw, tgt0, hraw, htgt0, hfs, hcw⟩ := hi.hwotsSigned w' ctr0 cw0 hsw'
        have hne : w' ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact ⟨raw, tgt0, hraw, by simp [st', Function.update_of_ne hne, htgt0], hfs, hcw⟩
      · intro w' raw hraw
        obtain ⟨tgt0, htgt0, hfs⟩ := hi.hwotsRawPatch w' raw hraw
        have hne : w' ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact ⟨tgt0, by simp [st', Function.update_of_ne hne, htgt0], hfs⟩
    have hd' : ∀ ωR, DetDom st' (detSt (extend st' ωR)) (extend st' ωR) := by
      intro ωR
      have hExt := extendSecrets_wotsTgt_update_of_none st w hnoneRaw ht tgt ωR
      have hd0 := hd { ωR with wotsRaw := Function.update ωR.wotsRaw w (WidthTargets.patch w mWots (ωR.wotsRaw w) tgt) }
      rw [← hExt] at hd0
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, fun p hp => ?_⟩
      rcases hd0.htag4 p hp with hnt | ⟨tgt0, htgt0, hne0⟩
      · exact Or.inl hnt
      · have hne : p.1 ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact Or.inr ⟨tgt0, by simp [st', Function.update_of_ne hne, htgt0], hne0⟩
    exact hk st' tgt hi' (by simp [st']) rfl rfl rfl rfl rfl rfl rfl rfl hd'

theorem ensureWotsRaw_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (w : WotsLeaf)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : (Fin mWots → BitVec 256) × BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st' raw, BlindInv st' →
      st'.wotsRawMap w = some raw →
      st'.ftsMap = st.ftsMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs → st'.log = st.log →
      st'.cache = st.cache →
      (∀ w' raw', st.wotsRawMap w' = some raw' → st'.wotsRawMap w' = some raw') →
      (∀ ωRest, DetDom st' (detSt (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st' ωRest)] ≤
      Pr[= true | kBlind (raw, st')]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extend st ωRest)] ≤
    Pr[= true | ensureWotsRawRaw st w >>= kBlind] := by
  unfold ensureWotsRawRaw
  cases hr : st.wotsRawMap w with
  | some raw =>
    simp only [pure_bind]
    exact hk st raw hi hr rfl rfl rfl rfl rfl rfl (fun _ _ h => h) hd
  | none =>
    simp only [bind_assoc, pure_bind]
    apply ensureWotsTgt_step hD st detSt w hi hd kDet
      (fun st1 tgt => sampleVec mWots >>= fun raw0 =>
        let raw := WidthTargets.patch w mWots raw0 tgt
        kBlind (raw, { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) }))
    intro st1 tgt hi1 htgt1 _ hraw1 hfts1 hsd1 hsw1 hsm1 hlog1 hcache1 hd1
    have hnone1 : st1.wotsRawMap w = none := hraw1 ▸ hr
    rw [← probOutput_evalSPMF, ← absorb_wotsRaw_of_tgt hD st1 w hnone1 tgt htgt1 kDet, probOutput_evalSPMF]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro raw0
    apply mul_le_mul' le_rfl
    set raw := WidthTargets.patch w mWots raw0 tgt
    set st2 : BlindState mFts mWots := { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) }
    have hi2 : BlindInv st2 := by
      refine ⟨hi1.hcons, hi1.hsv, hi1.hnv, hi1.hrLo, hi1.hftsSigned, ?_, ?_, hi1.hpending⟩
      · intro w' ctr0 cw0 hsw'
        obtain ⟨r', t', hr', ht', hfs', hcw'⟩ := hi1.hwotsSigned w' ctr0 cw0 hsw'
        have hne : w' ≠ w := fun he => by subst he; rw [hnone1] at hr'; cases hr'
        exact ⟨r', t', by simp [st2, Function.update_of_ne hne, hr'], ht', hfs', hcw'⟩
      · intro w' r' hr'
        by_cases he : w' = w
        · subst he
          simp only [st2, Function.update_self, Option.some.injEq] at hr'
          subst hr'
          refine ⟨tgt, htgt1, fun c cw hfs => ?_⟩
          by_cases htValid : WidthBook.valid w'.l.val tgt.1
          ·
            have hvp : vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw =
                patchAt (WidthWotsPatch.filteredDecodeValidWots w'.l.val) (WidthWotsPatch.filteredReencodeWots w'.l.val) (htSearchCap mWots w'.l.val)
                  (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw0) ⟨tgt.1,htValid⟩ :=
              by simp [raw, WidthTargets.patch, htValid, WidthWotsPatch.filteredPatchWotsPrefix]
            rw [hvp, WidthWotsPatch.filteredFirstSome_decodeWots_eq_map,
                firstSome_patchAt (WidthWotsPatch.filteredDecodeValidWots w'.l.val) (WidthWotsPatch.filteredReencodeWots w'.l.val) (WidthWotsPatch.filteredDecodeValidWots_reencodeWots w'.l.val)] at hfs
            cases hfv : firstSome (WidthWotsPatch.filteredDecodeValidWots w'.l.val) (htSearchCap mWots w'.l.val)
                (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw0) with
            | none => rw [hfv] at hfs; cases hfs
            | some p =>
              rw [hfv] at hfs
              simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hfs
              exact (Prod.mk.inj hfs).2.symm
          · obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (WidthBook.decode w'.l.val) _ _ c cw hfs
            simp only [raw,WidthTargets.patch,htValid,↓reduceDIte,vecPrefix] at hdec
            have hz : decodeWots w'.l.val (0 : BitVec 256) = none := reject_zero _
            rw [WidthBook.decode, hz] at hdec
            cases hdec
        · simp only [st2, Function.update_of_ne he] at hr'
          exact hi1.hwotsRawPatch w' r' hr'
    have hd2 : ∀ ωR, DetDom st2 (detSt (extend st2 ωR)) (extend st2 ωR) := by
      intro ωR
      have hExt := extendSecrets_wotsRaw_update_of_tgt st1 w hnone1 tgt htgt1 raw0 ωR
      have hd0 := hd1 { ωR with wotsRaw := Function.update ωR.wotsRaw w raw0 }
      rw [← hExt] at hd0
      exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
    refine hk st2 raw hi2 (by simp [st2]) hfts1 hsd1 hsw1 hsm1 hlog1 hcache1 ?_ hd2
    intro w' r' hr'
    have hne : w' ≠ w := fun he => by subst he; rw [hr] at hr'; cases hr'
    simp [st2, Function.update_of_ne hne, hraw1, hr']

end ShrincsGolfCandidate.Bgs4.WidthCouple
