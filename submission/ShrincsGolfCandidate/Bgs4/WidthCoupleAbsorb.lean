import ShrincsGolfCandidate.Bgs4.WidthCoupleBase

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
theorem extendSecrets_sv_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (sd : Seed) (hnone : st.svMap sd = none) (x : BitVec 128) (ω : FullSecrets mFts mWots) :
    extend { st with svMap := Function.update st.svMap sd (some x) } ω =
      extend st { ω with v := { ω.v with sv := Function.update ω.v.sv sd x } } := by
  unfold extend; congr 1; congr 1
  funext sd'; by_cases h : sd' = sd
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

theorem extendSecrets_nv_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (hnone : st.nvMap s = none) (nd : Node) (ω : FullSecrets mFts mWots) :
    extend { st with nvMap := Function.update st.nvMap s (some nd) } ω =
      extend st { ω with v := { ω.v with nv := Function.update ω.v.nv s nd } } := by
  unfold extend; congr 1; congr 1
  funext s'; by_cases h : s' = s
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

theorem extendSecrets_nh_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (hnone : st.nhMap s = none) (nh : BitVec 127) (ω : FullSecrets mFts mWots) :
    extend { st with nhMap := Function.update st.nhMap s (some nh) } ω =
      extend st { ω with v := { ω.v with nh := Function.update ω.v.nh s nh } } := by
  unfold extend; congr 1; congr 1
  funext s'; by_cases h : s' = s
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

theorem extendSecrets_rLo_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (m : Message) (hnone : st.rLoMap m = none) (r : BitVec 128) (ω : FullSecrets mFts mWots) :
    extend { st with rLoMap := Function.update st.rLoMap m (some r) } ω =
      extend st { ω with rLo := Function.update ω.rLo m r } := by
  unfold extend; congr 1
  funext m'; by_cases h : m' = m
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

theorem extendSecrets_fts_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (m : Message) (hnone : st.ftsMap m = none) (raw : Fin mFts → BitVec 256) (ω : FullSecrets mFts mWots) :
    extend { st with ftsMap := Function.update st.ftsMap m (some raw) } ω =
      extend st { ω with ftsRaw := Function.update ω.ftsRaw m raw } := by
  unfold extend; congr 1
  funext m'; by_cases h : m' = m
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

theorem extendSecrets_wotsRaw_update_of_tgt {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (hnone : st.wotsRawMap w = none) (tgt : ValidWots w.l.val) (htgt : st.wotsTgtMap w = some tgt)
    (raw0 : Fin mWots → BitVec 256) (ω : FullSecrets mFts mWots) :
    extend { st with wotsRawMap := Function.update st.wotsRawMap w (some (WidthTargets.patch w mWots raw0 tgt)) } ω =
      extend st { ω with wotsRaw := Function.update ω.wotsRaw w raw0 } := by
  unfold extend; congr 1
  funext w'; by_cases h : w' = w
  · subst h; simp [hnone, htgt]
  · simp [Function.update_of_ne h]

theorem extendSecrets_wotsTgt_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (hnoneRaw : st.wotsRawMap w = none) (hnoneTgt : st.wotsTgtMap w = none)
    (tgt : ValidWots w.l.val) (ω : FullSecrets mFts mWots) :
    extend { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) } ω =
      extend st { ω with wotsRaw := Function.update ω.wotsRaw w (WidthTargets.patch w mWots (ω.wotsRaw w) tgt) } := by
  unfold extend; congr 1
  funext w'; by_cases h : w' = w
  · subst h; simp [hnoneRaw, hnoneTgt]
  · simp [Function.update_of_ne h]

theorem absorb_sv {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (sd : Seed) (hnone : st.svMap sd = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with svMap := Function.update st.svMap sd (some x) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_sv_update_of_none st sd hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  exact sampleFn_update_absorb (listSeed D) (listSeed_nodup D) 0 ($ᵗ BitVec 128) (by simp)
    sd (hD.seed sd) (fun sv => do
      let nv ← sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node)
      let nh ← sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127))
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_nv {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (s : Site) (hnone : st.nvMap s = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ Node : ProbComp Node) >>= fun nd =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with nvMap := Function.update st.nvMap s (some nd) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_nv_update_of_none st s hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ Node) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ Node) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  exact sampleFn_update_absorb (listSite D) (listSite_nodup D) 0 ($ᵗ Node) (by simp)
    s (hD.site s) (fun nv => do
      let nh ← sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127))
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_nh {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (s : Site) (hnone : st.nhMap s = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with nhMap := Function.update st.nhMap s (some nh) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_nh_update_of_none st s hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  exact sampleFn_update_absorb (listSite D) (listSite_nodup D) 0 ($ᵗ BitVec 127) (by simp)
    s (hD.site s) (fun nh => do
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_rLo {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.rLoMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun r =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with rLoMap := Function.update st.rLoMap m (some r) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_rLo_update_of_none st m hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) 0 ($ᵗ BitVec 128) (by simp)
    m (hD.msg m) (fun rLo => do
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_fts_raw {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.ftsMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleVec mFts >>= fun raw =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with ftsMap := Function.update st.ftsMap m (some raw) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_fts_update_of_none st m hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) (fun _ => 0) (sampleVec mFts) (by simp)
    m (hD.msg m) (fun ftsRaw => do
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_fts_patch {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.ftsMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleGoodDigest >>= fun gd => sampleVec mFts >>= fun raw0 =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with ftsMap := Function.update st.ftsMap m (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  rw [evalSPMF_bind_bind_swap sampleGoodDigest (sampleVec mFts)]
  have h1 :
      𝒮[sampleVec mFts >>= fun raw0 => sampleGoodDigest >>= fun gd =>
        sampleFullSecrets mFts mWots D >>= fun ω =>
          k (extend { st with ftsMap := Function.update st.ftsMap m (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) } ω)] =
      𝒮[(sampleVec mFts >>= fun raw0 => sampleGoodDigest >>= fun gd =>
          pure (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) >>= fun raw =>
        sampleFullSecrets mFts mWots D >>= fun ω =>
          k (extend { st with ftsMap := Function.update st.ftsMap m (some raw) } ω)] := by
    simp only [bind_assoc, pure_bind]
  rw [h1, evalSPMF_bind_left (patchFts_law mFts)]
  exact absorb_fts_raw hD st m hnone k

theorem absorb_wotsRaw_of_tgt {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (w : WotsLeaf) (hnone : st.wotsRawMap w = none)
    (tgt : ValidWots w.l.val) (htgt : st.wotsTgtMap w = some tgt)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleVec mWots >>= fun raw0 =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with wotsRawMap := Function.update st.wotsRawMap w (some (WidthTargets.patch w mWots raw0 tgt)) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_wotsRaw_update_of_tgt st w hnone tgt htgt]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts))]
  apply evalSPMF_bind_congr' _; intro ftsRaw
  exact sampleFn_update_absorb (listWots D) (listWots_nodup D) (fun _ => 0) (sampleVec mWots) (by simp)
    w (hD.wots w) (fun wotsRaw =>
      k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

theorem absorb_wotsTgt {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (w : WotsLeaf)
    (hnoneRaw : st.wotsRawMap w = none) (hnoneTgt : st.wotsTgtMap w = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[WidthTargets.sample w.l.val >>= fun tgt =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extend { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extend st ω)] := by
  simp_rw [extendSecrets_wotsTgt_update_of_none st w hnoneRaw hnoneTgt]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  rw [evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts))]
  apply evalSPMF_bind_congr' _; intro ftsRaw
  let g : (WotsLeaf → Fin mWots → BitVec 256) → ProbComp β := fun wotsRaw =>
    k (extend st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw })
  have her := sampleFn_erase (listWots D) (listWots_nodup D) (fun _ => 0) (sampleVec mWots) w (hD.wots w)
  have hL :
      𝒮[WidthTargets.sample w.l.val >>= fun tgt =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
          g (Function.update wotsRaw w (WidthTargets.patch w mWots (wotsRaw w) tgt))] =
      𝒮[WidthTargets.sample w.l.val >>= fun tgt =>
        sampleVec mWots >>= fun raw0 =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w (WidthTargets.patch w mWots raw0 tgt))] := by
    apply evalSPMF_bind_congr' _; intro tgt
    rw [evalSPMF_bind_left her]
    simp only [bind_assoc, pure_bind]
    apply evalSPMF_bind_congr' _; intro raw0
    apply evalSPMF_bind_congr' _; intro f
    simp only [Function.update_self, Function.update_idem]
  have hR :
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= g] =
      𝒮[sampleVec mWots >>= fun raw =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w raw)] := by
    rw [evalSPMF_bind_left her]
    simp only [bind_assoc, pure_bind]
  change 𝒮[WidthTargets.sample w.l.val >>= fun tgt =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
        g (Function.update wotsRaw w (WidthTargets.patch w mWots (wotsRaw w) tgt))] =
    𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= g]
  rw [hL, hR, evalSPMF_bind_bind_swap (WidthTargets.sample w.l.val) (sampleVec mWots)]
  have hP :
      𝒮[sampleVec mWots >>= fun raw0 => WidthTargets.sample w.l.val >>= fun tgt =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w (WidthTargets.patch w mWots raw0 tgt))] =
      𝒮[(sampleVec mWots >>= fun raw0 => WidthTargets.sample w.l.val >>= fun tgt =>
          pure (WidthTargets.patch w mWots raw0 tgt)) >>= fun raw =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w raw)] := by
    simp only [bind_assoc, pure_bind]
  rw [hP, evalSPMF_bind_left (WidthTargets.patch_law w mWots)]


end ShrincsGolfCandidate.Bgs4.WidthCouple
