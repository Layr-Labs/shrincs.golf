import ShrincsGolfCandidate.Bgs4.WidthFullPeel

/-! Addressed finite-table reprogramming for the variable-width BGS circuit.
The proof is adapted from the five-layer argument in competition entry #167.
Every stored circuit answer is raw and uniformly distributed on 256 bits. -/
namespace ShrincsGolfCandidate.Bgs4.WidthFull
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] layer1 WidthPeel.layer0 layer2 layer3 layer4

/-- **Full-Overlay Law**: Sampling `ω ← sampleFullSecretsForSk mFts mWots D sk` and `g ← tableDraw D`,
    then applying `addressedTable (extend D ∅ g) ω` restricted to `D`, has the exact law of `tableDraw D`. -/
theorem addressedTable_law {α : Type} {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSk mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => addressedTable (extend D ∅ g) ω q.val)] =
    𝒮[tableDraw D >>= k] := by
  classical
  simp only [sampleFullSecretsForSk, bind_assoc, pure_bind]
  simp_rw [addressedTable_eq_layers hmFts hmWots]
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have h4 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127)
      (rLo rHi : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256),
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
        tableDraw D >>= fun g =>
        k (layer4 mWots D nv wotsRaw (listWots D)
            (layer3 mFts D rLo ftsRaw (listMsg D)
              (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
                (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))] := by
    intro sv nv nh rLo rHi ftsRaw
    have hcomm : ∀ (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D nv wotsRaw (listWots D)
          (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))) =
        layer3 mFts D rLo ftsRaw (listMsg D)
          (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (WidthPeel.layer0 D sv nv nh (listSite D)
              (layer1 D (skSeedOf sk) sv Q1 (layer4 mWots D nv wotsRaw (listWots D) g)))) := by
      intro wotsRaw g; funext q
      cases hwf : wotsFrame q.val with
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ hwf]
        exact layer3_congr_at hmFts _ _ _ _
          (layer2_congr_at _ _ _ _ _
            (layer0_congr_at _ _ _ _ _
              (layer1_congr_at _ _ _ _ hQ1nd (layer4_of_none hmWots _ _ _ _ _ hwf).symm)))
      | some p =>
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame hwf
        have h3 : hMsgFrame q.val = none := by
          cases h : hMsgFrame q.val with | none => rfl | some r =>
            have := queryTag_of_hMsgFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
        have h2 : prfMsgFrame (skPrfOf sk) q.val = none := by
          cases h : prfMsgFrame (skPrfOf sk) q.val with | none => rfl | some r =>
            have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        rw [layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
            layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots, hwf]; dsimp only
        rw [layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
            layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer4 hmWots D nv (listWots D) (listWots_nodup D)
      (fun g => k (layer3 mFts D rLo ftsRaw (listMsg D)
        (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))))
  have h3 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127)
      (rLo rHi : Message → BitVec 128),
      𝒮[sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
        tableDraw D >>= fun g =>
        k (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] := by
    intro sv nv nh rLo rHi
    have hcomm : ∀ (ftsRaw : Message → Fin mFts → BitVec 256) (g : D → BitVec 256),
        layer3 mFts D rLo ftsRaw (listMsg D)
          (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))) =
        layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (WidthPeel.layer0 D sv nv nh (listSite D)
            (layer1 D (skSeedOf sk) sv Q1 (layer3 mFts D rLo ftsRaw (listMsg D) g))) := by
      intro ftsRaw g; funext q
      cases hmf : hMsgFrame q.val with
      | none =>
        rw [layer3_of_none hmFts _ _ _ _ _ hmf]
        exact layer2_congr_at _ _ _ _ _
          (layer0_congr_at _ _ _ _ _
            (layer1_congr_at _ _ _ _ hQ1nd (layer3_of_none hmFts _ _ _ _ _ hmf).symm))
      | some p =>
        have htag : queryTag q.val = TAG_H_MSG := queryTag_of_hMsgFrame hmf
        have h2 : prfMsgFrame (skPrfOf sk) q.val = none := by
          cases h : prfMsgFrame (skPrfOf sk) q.val with | none => rfl | some r =>
            have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
        rw [layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer3_apply_eq hmFts, layer3_apply_eq hmFts, hmf]; dsimp only
        rw [layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer3 hmFts D rLo (listMsg D) (listMsg_nodup D)
      (fun g => k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
        (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))
  have h2 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127),
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
        sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
        tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] =
      𝒮[tableDraw D >>= fun g =>
        k (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] := by
    intro sv nv nh
    have hcomm : ∀ (rLo rHi : Message → BitVec 128) (g : D → BitVec 256),
        layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)) =
        WidthPeel.layer0 D sv nv nh (listSite D)
          (layer1 D (skSeedOf sk) sv Q1 (layer2 D (skPrfOf sk) rLo rHi (listMsg D) g)) := by
      intro rLo rHi g; funext q
      cases hpf : prfMsgFrame (skPrfOf sk) q.val with
      | none =>
        rw [layer2_of_none _ _ _ _ _ _ hpf]
        exact layer0_congr_at _ _ _ _ _
          (layer1_congr_at _ _ _ _ hQ1nd (layer2_of_none _ _ _ _ _ _ hpf).symm)
      | some msg =>
        have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame hpf).1
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
        rw [layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer2_apply_eq, layer2_apply_eq, hpf]; dsimp only
        rw [layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer2 D (skPrfOf sk) (listMsg D) (listMsg_nodup D)
      (fun g => k (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))
  have h0 : ∀ (sv : Seed → BitVec 128),
      𝒮[sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
        tableDraw D >>= fun g =>
        k (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] =
      𝒮[tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)] := by
    intro sv
    have hcomm : ∀ (nv : Site → Node) (nh : Site → BitVec 127) (g : D → BitVec 256),
        WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g) =
        layer1 D (skSeedOf sk) sv Q1 (WidthPeel.layer0 D sv nv nh (listSite D) g) := by
      intro nv nh g; funext q
      cases hfr : frame q.val with
      | none =>
        rw [layer0_of_none _ _ _ _ _ _ hfr]
        exact layer1_congr_at _ _ _ _ hQ1nd (layer0_of_none _ _ _ _ _ _ hfr).symm
      | some p =>
        have h1 : prfFrame (skSeedOf sk) q.val = none := prfFrame_eq_none_of_frame hfr
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, WidthPeel.layer0_apply_eq, WidthPeel.layer0_apply_eq, hfr]; dsimp only
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact WidthPeel.law D sv (listSite D) (listSite_nodup D) (listSite_pairwise D)
      (fun g => k (layer1 D (skSeedOf sk) sv Q1 g))
  trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)]
  · apply evalSPMF_bind_congr' _; intro sv
    trans 𝒮[sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
        tableDraw D >>= fun g => k (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))]
    · apply evalSPMF_bind_congr' _; intro nv
      apply evalSPMF_bind_congr' _; intro nh
      trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
          tableDraw D >>= fun g => k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))]
      · apply evalSPMF_bind_congr' _; intro rLo
        apply evalSPMF_bind_congr' _; intro rHi
        trans 𝒮[sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
            tableDraw D >>= fun g => k (layer3 mFts D rLo ftsRaw (listMsg D)
              (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
                (WidthPeel.layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))]
        · apply evalSPMF_bind_congr' _; intro ftsRaw
          exact h4 sv nv nh rLo rHi ftsRaw
        · exact h3 sv nv nh rLo rHi
      · exact h2 sv nv nh
    · exact h0 sv
  · refine peel_layer1 D (skSeedOf sk) Q1 (Finset.nodup_toList _) (listSeed D) (listSeed_nodup D) ?_ k
    intro q hq
    have hqD : q ∈ D := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).1
    exact ⟨hqD, fun s0 os1 hp =>
      let ⟨h0, h1⟩ := mem_domSeed_of_prfFrame hqD hp
      ⟨(mem_listSeed D s0).mpr h0, fun s1 hs1 => (mem_listSeed D s1).mpr (h1 s1 hs1)⟩⟩

end ShrincsGolfCandidate.Bgs4.WidthFull
