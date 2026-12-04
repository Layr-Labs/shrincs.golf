import ShrincsGolfCandidate.Bgs4.WidthCountInv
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
open private pendingUnsampled_congr revealRLo_support revealLabels_support revealRLo_expected_phi_le revealLabels_expected_phi_le ensureWotsTgt_support disclosed_of_updateSw4 signedConsistent_updateSw4 from ShrincsGolfCandidate.Bgs4.Security.BlindBound
theorem ensureNh_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {s : Site}
    {res : BitVec 127 × BlindState mFts mWots}
    (hinv : CountInv tape st) (hmem : res ∈ support (ensureNh st s)) :
    CountInv tape res.2 ∧ res.2.tapeRest = st.tapeRest ∧ phi tape res.2 = phi tape st := by
  unfold ensureNh at hmem
  cases h : st.nhMap s with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨hinv, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

theorem ensureWotsTgt_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {w : WotsLeaf}
    {res : ValidWots w.l.val × BlindState mFts mWots}
    (hinv : CountInv tape st) (hmem : res ∈ support (ensureWotsTgtRaw st w)) :
    CountInv tape res.2 ∧ res.2.tapeRest = st.tapeRest ∧ phi tape res.2 = phi tape st := by
  unfold ensureWotsTgtRaw at hmem
  cases h : st.wotsTgtMap w with
  | some _ =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨hinv, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

theorem ensureWotsRaw_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {w : WotsLeaf}
    {res : (Fin mWots → BitVec 256) × BlindState mFts mWots}
    (hinv : CountInv tape st) (hmem : res ∈ support (ensureWotsRawRaw st w)) :
    CountInv tape res.2 ∧
    res.2.wotsRawMap w = some res.1 ∧
    (∀ w' raw', st.wotsRawMap w' = some raw' → res.2.wotsRawMap w' = some raw') ∧
    res.2.tapeRest = st.tapeRest ∧
    phi tape res.2 = phi tape st := by
  unfold ensureWotsRawRaw at hmem
  cases h : st.wotsRawMap w with
  | some raw =>
    rw [h, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hinv, h, fun _ _ hx => hx, rfl, rfl⟩
  | none =>
    rw [h] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨⟨tgt, st1⟩, h1, raw0, _, rfl⟩
    have hinv1 := (ensureWotsTgt_support hinv h1).1
    have ht1 := (ensureWotsTgt_support hinv h1).2.1
    have hphi1 := (ensureWotsTgt_support hinv h1).2.2
    have hw1 : st1.wotsRawMap = st.wotsRawMap := by
      unfold ensureWotsTgtRaw at h1
      cases h' : st.wotsTgtMap w with
      | some _ => rw [h', support_pure, Set.mem_singleton_iff] at h1; cases h1; rfl
      | none =>
        rw [h'] at h1
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨_, _, h1eq⟩; cases h1eq; rfl
    have hmono : ∀ w' raw', st.wotsRawMap w' = some raw' →
        Function.update st1.wotsRawMap w (some (WidthTargets.patch w mWots raw0 tgt)) w' =
          some raw' := by
      intro w' raw' hw'
      by_cases he : w' = w
      · subst he; rw [h] at hw'; cases hw'
      · rw [Function.update_of_ne he, hw1]; exact hw'
    have hinv2 : CountInv tape { st1 with
        wotsRawMap := Function.update st1.wotsRawMap w (some (WidthTargets.patch w mWots raw0 tgt)) } := by
      refine ⟨hinv1.hcons, hinv1.hsv, hinv1.hnv, hinv1.hrLo, ?_,
        fun g hg => pendingUnsampled_congr rfl rfl rfl (hinv1.hpending g hg),
        hinv1.htapeRest, hinv1.hftsTape, hinv1.hsdTape⟩
      intro w' ctr0 cw0 hsw
      obtain ⟨raw', hraw', hfs'⟩ := hinv1.hwotsSigned w' ctr0 cw0 hsw
      rw [hw1] at hraw'
      exact ⟨raw', hmono w' raw' hraw', hfs'⟩
    exact ⟨hinv2, by simp, hmono, ht1, hphi1⟩

theorem blindEnsureFts_support {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    {res : (Fin mFts → BitVec 256) × BlindState mFts mWots}
    (hinv : CountInv tape st) (hlen : 1 ≤ st.tapeRest.length)
    (hmem : res ∈ support (blindEnsureFts st msg)) :
    CountInv tape res.2 ∧
    st.tapeRest.length - 1 ≤ res.2.tapeRest.length ∧
    (∀ ctr gd, firstSome decodeHMsg mFts res.1 = some (ctr, gd) → gd ∈ tape) ∧
    phi tape res.2 = phi tape st := by
  unfold blindEnsureFts at hmem
  cases hfts : st.ftsMap msg with
  | some raw =>
    rw [hfts, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hinv, Nat.sub_le _ _, fun ctr gd hf => hinv.hftsTape msg raw ctr gd hfts hf, rfl⟩
  | none =>
    rw [hfts] at hmem
    cases ht : st.tapeRest with
    | nil => rw [ht] at hlen; simp at hlen
    | cons gd rest =>
      rw [ht] at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨raw0, _, rfl⟩
      have hgdMem : gd ∈ tape := hinv.htapeRest gd (by rw [ht]; exact List.mem_cons_self ..)
      have hrestMem : ∀ x ∈ rest, x ∈ tape := fun x hx =>
        hinv.htapeRest x (by rw [ht]; exact List.mem_cons_of_mem gd hx)
      have hrawTape : ∀ ctr gd',
          firstSome decodeHMsg mFts (patchAt decodeHMsg reencodeHMsg mFts raw0 gd) = some (ctr, gd') →
          gd' ∈ tape := by
        intro ctr gd' hf
        rw [firstSome_patchAt decodeHMsg reencodeHMsg decodeHMsg_reencodeHMsg mFts raw0 gd] at hf
        cases h0 : firstSome decodeHMsg mFts raw0 with
        | none => rw [h0] at hf; cases hf
        | some p =>
          rw [h0] at hf
          have hp := Option.some.inj hf
          rw [← (Prod.mk.inj hp).2]; exact hgdMem
      have hinv' : CountInv tape { st with
          ftsMap := Function.update st.ftsMap msg (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd))
          tapeRest := rest } := by
        refine ⟨hinv.hcons, hinv.hsv, hinv.hnv, hinv.hrLo, hinv.hwotsSigned,
          fun g hg => pendingUnsampled_congr rfl rfl rfl (hinv.hpending g hg),
          hrestMem, ?_, hinv.hsdTape⟩
        intro m' raw' ctr gd' hm' hf'
        dsimp only at hm'
        by_cases he : m' = msg
        · subst he
          simp only [Function.update_self, Option.some.injEq] at hm'
          subst hm'
          exact hrawTape ctr gd' hf'
        · rw [Function.update_of_ne he] at hm'
          exact hinv.hftsTape m' raw' ctr gd' hm' hf'
      refine ⟨hinv', ?_, hrawTape, rfl⟩
      simp

theorem blindSignFromRaw_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    {rawFts : Fin mFts → BitVec 256}
    (hinv : CountInv tape st)
    (hraw : ∀ ctr gd, firstSome decodeHMsg mFts rawFts = some (ctr, gd) → gd ∈ tape) :
    (∀ p ∈ support (blindSignFromRawRaw st msg rawFts),
      CountInv tape p.2 ∧ p.2.tapeRest = st.tapeRest) ∧
    expectedValue (blindSignFromRawRaw st msg rawFts) (fun p => phi tape p.2) ≤ phi tape st := by
  unfold blindSignFromRawRaw
  cases hfs : firstSome decodeHMsg mFts rawFts with
  | none =>
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨boundInv_of_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    · simp [phi]
  | some pair =>
    rcases pair with ⟨ctrFts, gd⟩
    have hgdTape : gd ∈ tape := hraw ctrFts gd hfs
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    constructor
    · intro p hp
      simp only [mem_support_bind_iff] at hp
      rcases hp with ⟨⟨r0, st0⟩, h0, ⟨r1, st1⟩, h1, ⟨r2, st2⟩, h2, ⟨r3, st3⟩, h3, hrest⟩
      obtain ⟨hinv0, hr0_0, _, ht0, _⟩ := ensureWotsRaw_support hinv h0
      obtain ⟨hinv1, hr1_1, hm1, ht1, _⟩ := ensureWotsRaw_support hinv0 h1
      obtain ⟨hinv2, hr2_2, hm2, ht2, _⟩ := ensureWotsRaw_support hinv1 h2
      obtain ⟨hinv3, hr3_3, hm3, ht3, _⟩ := ensureWotsRaw_support hinv2 h3
      have ht3eq : st3.tapeRest = st.tapeRest := ht3.trans (ht2.trans (ht1.trans ht0))
      have hfailInv : CountInv tape { st3 with log := st3.log ++ [⟨msg, none⟩] } :=
        boundInv_of_fields hinv3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      cases hf0 : firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
          (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) with
      | none =>
        simp only [hf0, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p0 =>
      cases hf1 : firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
          (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) with
      | none =>
        simp only [hf0, hf1, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p1 =>
      cases hf2 : firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
          (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) with
      | none =>
        simp only [hf0, hf1, hf2, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p2 =>
      cases hf3 : firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
          (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | none =>
        simp only [hf0, hf1, hf2, hf3, support_pure, Set.mem_singleton_iff] at hrest
        subst hrest; exact ⟨hfailInv, ht3eq⟩
      | some p3 =>
      simp only [hf0, hf1, hf2, hf3] at hrest
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩
      rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest
      generalize hLdef : sigDisclosedLabels gd ![cw0, cw1, cw2, cw3] = LL at hrest
      rcases hrest with ⟨⟨r, st4⟩, h4, st5, h5, rfl⟩
      let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
      let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
      have hwRaw : ∀ l : Fin D_LAYERS,
          st3.wotsRawMap (wotsLeafOfPos l pos) = some (![r0, r1, r2, r3] l) := by
        intro l; fin_cases l
        · exact hm3 _ _ (hm2 _ _ (hm1 _ _ hr0_0))
        · exact hm3 _ _ (hm2 _ _ hr1_1)
        · exact hm3 _ _ hr2_2
        · exact hr3_3
      have hfsAll : ∀ l : Fin D_LAYERS,
          firstSome (WidthBook.decode l.val) (htSearchCap mWots l.val)
            (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (![r0, r1, r2, r3] l)) =
          some (ctrs l, cws l) := by
        intro l; fin_cases l
        · exact hf0
        · exact hf1
        · exact hf2
        · exact hf3
      have hvalid : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
        intro l
        obtain ⟨_, hdec, _⟩ := firstSome_some_spec (WidthBook.decode l.val) (htSearchCap mWots l.val) _ _ _ (hfsAll l)
        exact ((WidthBook.some_iff l.val _ _).mp hdec).2.1
      have hagree : ∀ l : Fin D_LAYERS, ∀ q, st3.sw (wotsLeafOfPos l pos) = some q → q = (ctrs l, cws l) := by
        intro l ⟨ctrOld, cwOld⟩ hswOld
        obtain ⟨rawOld, hrawOld, hfsOld⟩ := hinv3.hwotsSigned _ ctrOld cwOld hswOld
        have hrawEq : rawOld = ![r0, r1, r2, r3] l := Option.some.inj (hrawOld.symm.trans (hwRaw l))
        subst hrawEq
        exact Option.some.inj (hfsOld.symm.trans (hfsAll l))
      obtain ⟨hp4, hrLo4, hsv4, hnv4, hfts4, hw4, hsd4, hsw4, hsm4, ht4⟩ :=
        revealRLo_support hinv3.hpending h4
      obtain ⟨hp5, hsv5, hnv5, hrLo5, hfts5, hw5, hsd5, hsw5, hsm5, ht5⟩ :=
        revealLabels_support LL hp4 h5
      subst hLdef
      refine ⟨?_, ht5.trans (ht4.trans ht3eq)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsd5, hsd4, hsw5, hsw4]
        exact signedConsistent_updateSw4 hinv3.hcons gd ctrs cws hvalid
      · intro sd' hsd'
        rw [hsd5, hsd4, hsw5, hsw4]
        apply disclosed_of_updateSw4 gd ctrs cws hagree
        rcases hsv5 sd' hsd' with h4' | hin
        · rw [hsv4] at h4'; exact Or.inl (hinv3.hsv sd' h4')
        · exact Or.inr hin
      · intro s' hs'
        rw [hsd5, hsd4, hsw5, hsw4]
        apply disclosed_of_updateSw4 gd ctrs cws hagree
        rcases hnv5 s' hs' with h4' | hin
        · rw [hnv4] at h4'; exact Or.inl (hinv3.hnv s' h4')
        · exact Or.inr hin
      · intro m hm
        rw [hrLo5] at hm
        rw [hsm5, hsm4]
        rcases hrLo4 m hm with h3' | rfl
        · exact List.mem_cons_of_mem msg (hinv3.hrLo m h3')
        · exact List.mem_cons_self ..
      · intro w ctr0 cw0 hsw
        dsimp only at hsw
        rw [hsw5, hsw4] at hsw
        rw [hw5, hw4]
        unfold updateSw4 at hsw
        by_cases he : w = wotsLeafOfPos w.l pos
        · rw [if_pos he] at hsw
          have hpEq := Option.some.inj hsw
          rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
          rw [he]
          exact ⟨![r0, r1, r2, r3] w.l, hwRaw w.l, hfsAll w.l⟩
        · rw [if_neg he] at hsw
          exact hinv3.hwotsSigned w ctr0 cw0 hsw
      · intro g hg
        have hu := hp5 g hg
        cases g <;> exact hu
      · intro gd' hgd'
        rw [ht5, ht4] at hgd'
        exact hinv3.htapeRest gd' hgd'
      · intro m raw ctr gd' hm hf
        rw [hfts5, hfts4] at hm
        exact hinv3.hftsTape m raw ctr gd' hm hf
      · intro gd' hgd'
        rcases List.mem_cons.mp hgd' with rfl | hmem
        · exact hgdTape
        · rw [hsd5, hsd4] at hmem
          exact hinv3.hsdTape gd' hmem
    · -- Expected potential bound for `blindSignFromRawRaw`:
      have hrawBound : ∀ {stA : BlindState mFts mWots} {w : WotsLeaf}
          (hinvA : CountInv tape stA)
          (f : (Fin mWots → BitVec 256) × BlindState mFts mWots → ENNReal),
          (∀ p ∈ support (ensureWotsRawRaw stA w), f p ≤ phi tape p.2) →
          expectedValue (ensureWotsRawRaw stA w) f ≤ phi tape stA := by
        intro stA w hinvA f hf
        apply expectedValue_le_of_support
        intro p hp
        exact (hf p hp).trans (ensureWotsRaw_support hinvA hp).2.2.2.2.le
      rw [expectedValue_bind]; apply hrawBound hinv; intro ⟨r0, st0⟩ h0
      have hinv0 := (ensureWotsRaw_support hinv h0).1
      rw [expectedValue_bind]; apply hrawBound hinv0; intro ⟨r1, st1⟩ h1
      have hinv1 := (ensureWotsRaw_support hinv0 h1).1
      rw [expectedValue_bind]; apply hrawBound hinv1; intro ⟨r2, st2⟩ h2
      have hinv2 := (ensureWotsRaw_support hinv1 h2).1
      rw [expectedValue_bind]; apply hrawBound hinv2; intro ⟨r3, st3⟩ h3
      dsimp only
      cases hf0 : firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
          (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) with
      | none => simp [phi]
      | some p0 =>
      cases hf1 : firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
          (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) with
      | none => simp [phi]
      | some p1 =>
      cases hf2 : firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
          (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) with
      | none => simp [phi]
      | some p2 =>
      cases hf3 : firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
          (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | none => simp [phi]
      | some p3 =>
      rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩
      rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
      dsimp only
      generalize sigDisclosedLabels gd ![cw0, cw1, cw2, cw3] = LL
      rw [expectedValue_bind]
      calc
        expectedValue (revealRLo st3 msg) _
          = expectedValue (revealRLo st3 msg) (fun p =>
              expectedValue (revealLabels p.2 LL)
                (phi tape)) := by
            congr 1; funext p
            rw [expectedValue_bind]
            congr 1; funext st5
            simp only [expectedValue_pure]
            rfl
        _ ≤ expectedValue (revealRLo st3 msg) (fun p => phi tape p.2) :=
            expectedValue_mono _ fun p => revealLabels_expected_phi_le tape _ p.2
        _ ≤ phi tape st3 := revealRLo_expected_phi_le tape st3 msg

theorem blindSignStep_step {mFts mWots : Nat}
    {tape : List GoodDigest} {st : BlindState mFts mWots} {msg : Message}
    (hinv : CountInv tape st) (hlen : 1 ≤ st.tapeRest.length) :
    (∀ p ∈ support (blindSignStepRaw st msg),
      CountInv tape p.2 ∧ st.tapeRest.length - 1 ≤ p.2.tapeRest.length) ∧
    expectedValue (blindSignStepRaw st msg) (fun p => phi tape p.2) ≤ phi tape st := by
  unfold blindSignStepRaw
  constructor
  · intro p hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨⟨rawFts, stA⟩, hA, hB⟩
    obtain ⟨hinvA, hlenA, hrawA, _⟩ := blindEnsureFts_support hinv hlen hA
    obtain ⟨hinvB, htB⟩ := (blindSignFromRaw_step hinvA hrawA).1 p hB
    exact ⟨hinvB, by rw [htB]; exact hlenA⟩
  · rw [expectedValue_bind]
    apply expectedValue_le_of_support
    intro ⟨rawFts, stA⟩ hA
    obtain ⟨hinvA, _, hrawA, hphiA⟩ := blindEnsureFts_support hinv hlen hA
    exact (blindSignFromRaw_step hinvA hrawA).2.trans hphiA.le


end ShrincsGolfCandidate.Bgs4.WidthCount
#print axioms ShrincsGolfCandidate.Bgs4.WidthCount.blindSignStep_step
