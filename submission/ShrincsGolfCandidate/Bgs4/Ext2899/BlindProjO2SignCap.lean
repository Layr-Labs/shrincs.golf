import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2SiteCost
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjH2899

/-!
# EXT-15C-O2 · `BlindProjO2SignCap.lean`: `prSearch` congruence + disclosed-only dependence
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeSig mkParsedSig fullOverlay decodeHMsg decodeHWots

/-! ### 1. `prSearch` congruence and `signPlain` evaluation -/

theorem plantedWots_congr {mFts mWots : Nat} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hw : ω₁.wotsRaw = ω₂.wotsRaw) (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    plantedWots ω₁ l pos = plantedWots ω₂ l pos := by
  unfold plantedWots; rw [hw]

theorem plantedWots_eq_wotsTarget (ω : FullSecrets M_FTS M_WOTS) (l : Fin D_LAYERS)
    (pos : Fin (2 ^ H_TOTAL)) :
    plantedWots ω l pos = wotsTarget ω.wotsRaw (wotsLeafOfPos l pos) := rfl

theorem plantedSig_isSome_congr {mFts mWots : Nat} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hw : ω₁.wotsRaw = ω₂.wotsRaw) (msg : Message) (i : Nat) (gd : GoodDigest) :
    (plantedSig ω₁ msg i gd).isSome = (plantedSig ω₂ msg i gd).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [plantedSig_isSome_iff, plantedSig_isSome_iff]
  constructor
  · intro h l; rw [← plantedWots_congr hw l _]; exact h l
  · intro h l; rw [plantedWots_congr hw l _]; exact h l

/-- `prSearch` depends ONLY on `base` at `wireHMsg`, `ω.prfMsg`, and `ω.wotsRaw`. -/
theorem prSearch_eq {mFts mWots : Nat} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hp : ω₁.prfMsg = ω₂.prfMsg) (hw : ω₁.wotsRaw = ω₂.wotsRaw) (msg : Message) :
    ∀ fuel i, prSearch ω₁ msg fuel i = prSearch ω₂ msg fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    rw [prSearch_succ, prSearch_succ, hp]
    refine congrArg _ (funext fun ans => ?_)
    cases decodeHMsg ans with
    | none => exact ih (i + 1)
    | some gd =>
      dsimp only
      rw [plantedSig_isSome_congr hw msg i gd]
      split_ifs
      · rfl
      · exact ih (i + 1)

theorem eval_prSearch_base_congr {mFts mWots : Nat} {base₁ base₂ : Hash}
    (hH : ∀ r m, base₁ (wireHMsg r m) = base₂ (wireHMsg r m))
    (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i,
      evalWithAnswerFn base₁ (prSearch ω msg fuel i) =
        evalWithAnswerFn base₂ (prSearch ω msg fuel i) ∧
      queriedOn base₁ (prSearch ω msg fuel i) =
        queriedOn base₂ (prSearch ω msg fuel i) := by
  have hgen : ∀ {α : Type} (p : OracleComp HashSpec α),
      (∀ q ∈ queriedOn base₁ p, base₁ q = base₂ q) →
      evalWithAnswerFn base₁ p = evalWithAnswerFn base₂ p ∧ queriedOn base₁ p = queriedOn base₂ p := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro _; exact ⟨rfl, rfl⟩
    | query_bind q k ih =>
      intro hq
      have h1 : base₁ q = base₂ q := hq q (List.mem_cons_self)
      have hrest : ∀ r ∈ queriedOn base₁ (k (base₁ q)), base₁ r = base₂ r :=
        fun r hr => hq r (List.mem_cons_of_mem q hr)
      obtain ⟨he, htr⟩ := ih (base₁ q) hrest
      constructor
      · change evalWithAnswerFn base₁ (k (base₁ q)) = evalWithAnswerFn base₂ (k (base₂ q))
        rw [← h1]; exact he
      · change q :: queriedOn base₁ (k (base₁ q)) = q :: queriedOn base₂ (k (base₂ q))
        rw [← h1, htr]
  intro fuel i
  refine hgen (prSearch ω msg fuel i) fun q hq => ?_
  obtain ⟨c, _, rfl⟩ := queriedOn_prSearch_hmsg base₁ ω msg fuel i q hq
  exact hH _ _

theorem prSearch_congr {mFts mWots : Nat} {base₁ base₂ : Hash} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hH : ∀ r m, base₁ (wireHMsg r m) = base₂ (wireHMsg r m))
    (hp : ω₁.prfMsg = ω₂.prfMsg) (hw : ω₁.wotsRaw = ω₂.wotsRaw) (msg : Message)
    (fuel i : Nat) :
    evalWithAnswerFn base₁ (prSearch ω₁ msg fuel i) =
      evalWithAnswerFn base₂ (prSearch ω₂ msg fuel i) ∧
    queriedOn base₁ (prSearch ω₁ msg fuel i) =
      queriedOn base₂ (prSearch ω₂ msg fuel i) := by
  rw [prSearch_eq hp hw msg fuel i]
  exact eval_prSearch_base_congr hH ω₂ msg fuel i

theorem eval_signPlain_fullOverlay_eq {base baseH : Hash}
    (hH : ∀ r m, base (wireHMsg r m) = baseH (wireHMsg r m))
    (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (signPlain (ω.sk, msg)) =
      (evalWithAnswerFn baseH (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2) := by
  rw [eval_signIdealPlain_fullOverlay]
  unfold signFromSecrets
  rw [signLoopFromSecrets_eq_prSearch, (eval_prSearch_base_congr hH ω msg M_FTS 0).1]

/-! ### 1b. Output seam: `signAccepts` / `SignOutDetCap` (instantiated only at `signPlain`) -/

/-- Accept bit of the sign program's output (the plain signer always accepts). -/
def signAccepts (_sgn : SignProg) (_baseH : Hash) (_prfMsg : Message → BitVec 256)
    (_wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (_msg : Message) : Bool := true

/-- The sign output under `fullOverlay base ω` is the planted signature at the `prSearch` hit (or
    `none` when not accepted), and depends on `base` only through `H_msg`. -/
def SignOutDetCap (sgn : SignProg) : Prop :=
  ∀ {base baseH : Hash}, (∀ r m, base (wireHMsg r m) = baseH (wireHMsg r m)) →
    ∀ (ω : FullSecrets M_FTS M_WOTS) (msg : Message),
      evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) =
        if signAccepts sgn baseH ω.prfMsg ω.wotsRaw msg then
          (evalWithAnswerFn baseH (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2)
        else none

theorem eval_sgn_fullOverlay_eq {sgn : SignProg} (_hI : SignIface sgn) (hCap : SignOutDetCap sgn)
    {base baseH : Hash} (hH : ∀ r m, base (wireHMsg r m) = baseH (wireHMsg r m))
    (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) =
      if signAccepts sgn baseH ω.prfMsg ω.wotsRaw msg then
        (evalWithAnswerFn baseH (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2)
      else none :=
  hCap hH ω msg

theorem signOutDetCap_plain : SignOutDetCap signPlain := by
  intro base baseH hH ω msg
  rw [eval_signPlain_fullOverlay_eq hH ω msg, signAccepts, if_pos rfl]

/-! ### 2. Disclosed-only dependence (`Disclosed2899`, `allowedAns`, `canonicalParsedSig`) -/

def vAgreeOn (P : Label → Prop) (v₁ v₂ : CircuitVals) : Prop :=
  (∀ s : Seed, P (.inl s) → v₁.sv s = v₂.sv s) ∧
  (∀ s : Site, P (.inr s) → v₁.av s = v₂.av s)

theorem labelNode_congr_of_vAgreeOn {P : Label → Prop} {v₁ v₂ : CircuitVals}
    (h : vAgreeOn P v₁ v₂) {u : Label} (hu : P u) : labelNode v₁ u = labelNode v₂ u := by
  cases u with
  | inl s => simp only [labelNode, h.1 s hu]
  | inr s => simp only [labelNode, CircuitVals.raw_eq, h.2 s hu]

theorem disclosed_mono_cons {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {gd : GoodDigest} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p,
      sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    {u : Label} (hu : Disclosed2899 sd sw u) :
    Disclosed2899 (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) u := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hsw : ∀ w p, sw w = some p → updateSw4 sw pos ctrs cws w = some p :=
    fun _ _ hp => updateSw4_mono_some hagree hp
  have hswSome : ∀ w, (sw w).isSome → (updateSw4 sw pos ctrs cws w).isSome := by
    intro w hw; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hw; rw [hsw w p hp]; rfl
  cases u with
  | inl s =>
    cases s with
    | bgs => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | ht => rcases hu with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, hsw _ _ h1, h2⟩
  | inr s =>
    cases s with
    | bgsLeafChain => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | bgsLeaf => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | bgsEdgeChain => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | bgsNode => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | bgsMerkle => rcases hu with ⟨gd', hm, h⟩; exact ⟨gd', List.mem_cons_of_mem gd hm, h⟩
    | htF => rcases hu with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, hsw _ _ h1, h2⟩
    | htLeaf => rcases hu with ⟨lf', h1, h2⟩; exact ⟨lf', hswSome _ h1, h2⟩
    | htH =>
      rcases hu with htop | ⟨lf', h1, h2⟩
      · exact Or.inl htop
      · exact Or.inr ⟨lf', hswSome _ h1, h2⟩

theorem disclosed_honestMsgChild_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome) (b : Fin 2) :
    Disclosed2899 sd sw (.inr (honestMsgChild w b)) := by
  obtain ⟨gd, hmem, hwEq⟩ := hcons.toDigest w hw
  have hbit : ∀ (x : Nat) (hx : x < 2) (y : Nat) (hy : y < 2), x = y ∨ siblingIdx x = y := by
    intro x hx y hy; unfold siblingIdx; split_ifs <;> omega
  unfold honestMsgChild
  split_ifs with h0
  · simp only [bgsMerkleSite, BGS_U, Nat.reduceSub, Disclosed2899]
    refine ⟨gd, hmem, ?_, ?_⟩
    · have htr := congrArg (fun z : WotsLeaf => z.tree.val) hwEq
      have hlf := congrArg (fun z : WotsLeaf => z.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at htr hlf
      have hdiv := htTree_zero_mul_add_leaf gd.pos.toNat
      have e1 : htTree w.l.val gd.pos.toNat = htTree 0 gd.pos.toNat := by rw [h0]
      have e2 : htLeaf w.l.val gd.pos.toNat = htLeaf 0 gd.pos.toNat := by rw [h0]
      omega
    · have hq : gd.uIdx.val / 2 ^ (1 + 1) < 2 := by
        have := gd.uIdx.isLt; unfold BGS_O at this; omega
      rcases hbit (gd.uIdx.val / 2 ^ (1 + 1)) hq b.val b.isLt with he | hs
      · exact Or.inl he
      · exact Or.inr ⟨by decide, hs⟩
  · set prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hgt : 1 < htHeight prevL.val := by
      rcases prevL with ⟨_ | _ | _ | _ | n, hp⟩ <;> simp [htHeight, D_LAYERS] at hp ⊢
    have hprevSw := hcons.ofDigest gd hmem prevL
    have hprevTr : (wotsLeafOfPos prevL ⟨gd.pos.toNat, gd.pos.isLt⟩).tree.val =
        w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
      have hsucc := htTree_succ_mul_add_leaf prevL.val
        (by dsimp only [prevL]; have := w.l.isLt; unfold D_LAYERS at *; omega) gd.pos.toNat
      have hpl : prevL.val + 1 = w.l.val := by dsimp only [prevL]; omega
      rw [hpl] at hsucc
      have htr := congrArg (fun z : WotsLeaf => z.tree.val) hwEq
      have hlf := congrArg (fun z : WotsLeaf => z.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at htr hlf ⊢
      rw [htr, hlf]
      exact hsucc.symm
    have hdis : ∀ (tr : Fin (2 ^ htTreeBits prevL.val))
        (htr : tr.val = (wotsLeafOfPos prevL ⟨gd.pos.toNat, gd.pos.isLt⟩).tree.val)
        (lvl : Nat) (hl : lvl ≤ htHeight prevL.val) (hlEq : lvl = htHeight prevL.val - 1)
        (hb : b.val < 2 ^ (htHeight prevL.val - lvl)),
        Disclosed2899 sd sw (.inr (htTreeLabel prevL tr lvl b.val hl hb)) := by
      intro tr htr lvl hl hlEq hb
      cases lvl with
      | zero => omega
      | succ k =>
        simp only [htTreeLabel, Disclosed2899]
        right
        let lf' := (wotsLeafOfPos prevL ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf
        have htrEq : tr = (wotsLeafOfPos prevL ⟨gd.pos.toNat, gd.pos.isLt⟩).tree := Fin.ext htr
        refine ⟨lf', ?_, ?_⟩
        · have : (⟨prevL, tr, lf'⟩ : WotsLeaf) = wotsLeafOfPos prevL ⟨gd.pos.toNat, gd.pos.isLt⟩ := by
            rw [htrEq]; rfl
          rwa [this]
        · have hdiv2 : lf'.val / 2 ^ (k + 1) < 2 := by
            apply Nat.div_lt_of_lt_mul
            have : lf'.val < 2 ^ htHeight prevL.val := lf'.isLt
            have he : 2 ^ (k + 1) * 2 = 2 ^ htHeight prevL.val := by
              rw [← pow_succ, show k + 1 + 1 = htHeight prevL.val by omega]
            omega
          rcases hbit (lf'.val / 2 ^ (k + 1)) hdiv2 b.val b.isLt with he | hs
          · exact Or.inl he
          · exact Or.inr ⟨by omega, hs⟩
    exact hdis _ hprevTr.symm (htHeight prevL.val - 1) (Nat.sub_le _ _) rfl _

/-- The authentication path of a signed leaf is disclosed, so agreeing values give the same path. -/
theorem htAuthPath_congr_of_signed {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v₁ v₂ : CircuitVals} (hv : vAgreeOn (Disclosed2899 sd sw) v₁ v₂) (w : WotsLeaf)
    (hsw : (sw w).isSome = true) :
    htAuthPath v₁ w.l w.tree w.leaf (htHeight w.l.val) le_rfl =
      htAuthPath v₂ w.l w.tree w.leaf (htHeight w.l.val) le_rfl := by
  unfold htAuthPath
  refine List.map_congr_left fun lvl _ => ?_
  apply labelNode_congr_of_vAgreeOn hv
  rcases lvl with ⟨lv, hlv⟩
  cases lv with
  | zero =>
    simp only [htTreeLabel, Disclosed2899]
    exact ⟨w.leaf, hsw, Or.inr (by simp)⟩
  | succ k =>
    simp only [htTreeLabel, Disclosed2899]
    exact Or.inr ⟨w.leaf, hsw, Or.inr ⟨hlv, rfl⟩⟩

theorem honestTarget_congr_of_signed {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v₁ v₂ : CircuitVals} (hv : vAgreeOn (Disclosed2899 sd sw) v₁ v₂) (w : WotsLeaf)
    (hsw : (sw w).isSome = true) : honestTarget v₁ w = honestTarget v₂ w := by
  unfold honestTarget
  rw [htAuthPath_congr_of_signed hv w hsw]

theorem allowedAns_congr_disclosed {ω₁ ω₂ : FullSecrets M_FTS M_WOTS} {st : DetState}
    (hcons : SignedConsistent st.sd st.sw) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (hv : vAgreeOn (Disclosed2899 st.sd st.sw) ω₁.v ω₂.v) (q : Query) :
    allowedAns ω₁ st q = allowedAns ω₂ st q := by
  classical
  unfold allowedAns
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    dsimp only
    by_cases hall : ∀ u ∈ parents s, Disclosed2899 st.sd st.sw u
    · have hmap : (parents s).map (labelNode ω₁.v) = (parents s).map (labelNode ω₂.v) :=
        List.map_congr_left fun u hu => labelNode_congr_of_vAgreeOn hv (hall u hu)
      have hs : Disclosed2899 st.sd st.sw (.inr s) := disclosed_of_parents st.sd st.sw s hall
      rw [hmap, hv.2 s hs]
    · rw [if_neg (fun h => hall h.2), if_neg (fun h => hall h.2)]
  | none =>
    cases hwf : wotsFrame q with
    | none => rfl
    | some wf =>
      rcases wf with ⟨w, c, lt, rt⟩
      dsimp only
      by_cases hsw : (st.sw w).isSome
      · have hp : honestMsgPair ω₁.v w = honestMsgPair ω₂.v w := by
          unfold honestMsgPair
          rw [labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChild_of_signed hcons hsw 0),
              labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChild_of_signed hcons hsw 1)]
        have ht := honestTarget_congr_of_signed hv w hsw
        have hsr : swapRaw ω₁ w = swapRaw ω₂ w := by
          funext i
          show carrySwap w.l.val (honestTarget ω₁.v w) (ω₁.wotsRaw w i) =
            carrySwap w.l.val (honestTarget ω₂.v w) (ω₂.wotsRaw w i)
          rw [ht, hw]
        simp [hsw, hp, ht, hsr]
        split_ifs with h
        · exact congrArg some (congrFun hsr _)
        · exact Eq.refl none
      · simp [hsw]

private theorem bgsOpenOwner_eq_openOwner' (gd : GoodDigest) (s : Fin BGS_R) :
    bgsOpenOwner gd s = openOwner gd s := by
  unfold bgsOpenOwner openOwner; split_ifs <;> rfl

private theorem disclosed_bgsEdge_helper (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (gd : GoodDigest) (s : Fin BGS_R) (j : Fin BGS_L) (hmem : gd ∈ sd) :
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    Disclosed2899 sd sw (bgsEdgeLabel pos s (bgsOpenOwner gd s) j
      ⟨siblingIdx ((gd.leaves s).val / 2 ^ (BGS_L - 1 - j.val)), by
        have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
          (by simpa [BGS_T, BGS_L] using (gd.leaves s).isLt) (by have := j.isLt; unfold BGS_L at *; omega)
        have hexp : BGS_L - (BGS_L - 1 - j.val) = j.val + 1 := by
          have := j.isLt; unfold BGS_L at *; omega
        rwa [hexp] at h1⟩
      (bgsCap j.val - (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val)
      (Nat.sub_le _ _)) := by
  intro pos
  rw [bgsOpenOwner_eq_openOwner']
  set cwVal : Nat := (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val with hcwDef
  have hcwLe : cwVal ≤ bgsCap j.val := layerCw_cap gd s.val _
  have key : cwVal = bgsCap j.val → ∀ k : Fin 7, k.val = j.val → (layerCw gd s.val k).val = bgsCap j.val := by
    intro hcwEq k hk
    obtain ⟨kv, hkv⟩ := k
    dsimp only at hk
    subst hk
    exact hcwDef.symm.trans hcwEq
  have hstGen : ∀ (st : Nat) (hst : st ≤ bgsCap j.val),
      bgsCap j.val - cwVal ≤ st →
      Disclosed2899 sd sw (bgsEdgeLabel pos s (openOwner gd s) j
        ⟨siblingIdx ((gd.leaves s).val / 2 ^ (BGS_L - 1 - j.val)), by
          have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
            (by simpa [BGS_T, BGS_L] using (gd.leaves s).isLt) (by have := j.isLt; unfold BGS_L at *; omega)
          have hexp : BGS_L - (BGS_L - 1 - j.val) = j.val + 1 := by
            have := j.isLt; unfold BGS_L at *; omega
          rwa [hexp] at h1⟩ st hst) := by
    intro st hst hle
    cases st with
    | zero =>
      have hcwEq : cwVal = bgsCap j.val := by omega
      unfold bgsEdgeLabel
      split_ifs with h5 hlt
      · simp only [Disclosed2899]
        refine ⟨gd, hmem, rfl, rfl, Or.inr ⟨?_, ?_⟩⟩
        · simp [BGS_L, h5]
        · have := key hcwEq ⟨5, by decide⟩ h5.symm
          rw [h5] at this; exact this
      · simp only [Disclosed2899]
        refine ⟨gd, hmem, rfl, rfl, Or.inr ⟨by have := s.isLt; unfold BGS_R at *; omega,
          by decide, ?_, ?_⟩⟩
        · simp [BGS_L, h5]
        · have := key hcwEq ⟨5, by decide⟩ h5.symm
          rw [h5] at this; exact this
      · simp only [Disclosed2899]
        have hne0 : j.val + 1 ≠ 0 := by omega
        refine ⟨gd, hmem, rfl, ?_⟩
        rw [if_neg hne0]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · simp [show BGS_L - (j.val + 1) = BGS_L - 1 - j.val by omega]
        · simpa [hcwDef] using hcwEq
    | succ m =>
      simp only [bgsEdgeLabel, Disclosed2899]
      refine ⟨gd, hmem, rfl, rfl, Or.inr ⟨?_, hle⟩⟩
      simp [BGS_L]
  exact hstGen _ (Nat.sub_le _ _) le_rfl

theorem canonicalParsedSig_congr_disclosed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) (r : RVal)
    {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed2899 (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws)) v₁ v₂) :
    canonicalParsedSig v₁ gd cws r ctrs = canonicalParsedSig v₂ gd cws r ctrs := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  let sd' := gd :: sd
  let sw' := updateSw4 sw pos ctrs cws
  have hmem : gd ∈ sd' := List.mem_cons_self
  have hswL : ∀ l : Fin D_LAYERS, sw' (wotsLeafOfPos l pos) = some (ctrs l, cws l) :=
    fun l => updateSw4_apply_layer sw pos ctrs cws l
  have hBgs : canonicalBgsFtsNodes v₁ gd = canonicalBgsFtsNodes v₂ gd := by
    unfold canonicalBgsFtsNodes
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.flatMap_congr fun k _ => ?_
      set s : Fin BGS_R := ⟨BGS_R - 1 - k.val, by have := k.isLt; unfold BGS_R at *; omega⟩
      unfold canonicalBgsLayerNodes bgsSavedNodes bgsSavedEdges
      refine congrArg₂ (· ++ ·) ?_ ?_
      · refine List.map_congr_left fun j _ => ?_
        exact labelNode_congr_of_vAgreeOn hv (disclosed_bgsEdge_helper sd' sw' gd s j hmem)
      · refine congrArg (fun x => [x]) ?_
        apply labelNode_congr_of_vAgreeOn hv
        rw [bgsOpenOwner_eq_openOwner']
        set cw6 : Nat := (layerCw gd s.val ⟨6, by decide⟩).val with hcw6Def
        have hcw6Le : cw6 ≤ bgsCap BGS_L := layerCw_cap gd s.val _
        have hleafGen : ∀ (st : Nat) (hst : st ≤ bgsCap BGS_L),
            bgsCap BGS_L - cw6 ≤ st →
            Disclosed2899 sd' sw' (bgsLeafLabel pos s (openOwner gd s) (gd.leaves s) st hst) := by
          intro st hst hle
          cases st with
          | zero =>
            simp only [bgsLeafLabel, Disclosed2899]
            refine ⟨gd, hmem, rfl, rfl, rfl, ?_⟩
            exact (show cw6 = bgsCap BGS_L by omega)
          | succ m =>
            simp only [bgsLeafLabel, Disclosed2899]
            refine ⟨gd, hmem, rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
            show bgsCap BGS_L - (layerCw gd s.val ⟨6, by decide⟩).val ≤ m + 1
            rw [← hcw6Def]; exact hle
        exact hleafGen _ (Nat.sub_le _ _) le_rfl
    · unfold bgsMerkleAuthPath
      refine List.map_congr_left fun h _ => ?_
      apply labelNode_congr_of_vAgreeOn hv
      rcases h with ⟨hv', hlt⟩
      cases hv' with
      | zero =>
        simp only [bgsMerkleSite, bgsOwnerRootSite, Disclosed2899, ↓reduceIte]
        exact ⟨gd, hmem, rfl, Or.inr ⟨trivial, by simp⟩, trivial⟩
      | succ k =>
        simp only [bgsMerkleSite, Disclosed2899]
        exact ⟨gd, hmem, rfl, Or.inr ⟨hlt, rfl⟩⟩
  have hHtChains : ∀ l : Fin D_LAYERS,
      htSavedChains v₁ l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l) =
      htSavedChains v₂ l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l) := by
    intro l
    unfold htSavedChains
    refine List.map_congr_left fun ci _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    have hchGen : ∀ (st : Nat) (hst : st ≤ htW l.val - 1),
        htW l.val - 1 - (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val ≤ st →
        Disclosed2899 sd' sw' (htChainLabel l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf ci st hst) := by
      intro st hst hle
      have hsw' : sw' ⟨l, (wotsLeafOfPos l pos).tree, (wotsLeafOfPos l pos).leaf⟩ = some (ctrs l, cws l) :=
        hswL l
      cases st with
      | zero =>
        simp only [htChainLabel, Disclosed2899]
        exact ⟨ctrs l, cws l, hsw', by omega⟩
      | succ m =>
        simp only [htChainLabel, Disclosed2899]
        exact ⟨ctrs l, cws l, hsw', by omega⟩
    exact hchGen _ (Nat.sub_le _ _) le_rfl
  have hHtAuth : ∀ l : Fin D_LAYERS, htAuthPiece v₁ pos l = htAuthPiece v₂ pos l := by
    intro l
    unfold htAuthPiece
    congr 1
    unfold htAuthPath
    refine List.map_congr_left fun lvl _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    have hsw0 : sw' ⟨l, (wotsLeafOfPos l pos).tree, (wotsLeafOfPos l pos).leaf⟩ = some (ctrs l, cws l) :=
      hswL l
    have hsw' : (sw' ⟨l, (wotsLeafOfPos l pos).tree, (wotsLeafOfPos l pos).leaf⟩).isSome = true := by
      rw [hsw0]; rfl
    rcases lvl with ⟨lv, hlv⟩
    cases lv with
    | zero =>
      simp only [htTreeLabel, Disclosed2899]
      exact ⟨(wotsLeafOfPos l pos).leaf, hsw', Or.inr (by simp)⟩
    | succ k =>
      simp only [htTreeLabel, Disclosed2899]
      exact Or.inr ⟨(wotsLeafOfPos l pos).leaf, hsw', Or.inr ⟨hlv, rfl⟩⟩
  have hS1 : canonicalHtStep1 v₁ pos cws = canonicalHtStep1 v₂ pos cws :=
    List.flatMap_congr fun l _ => by simp only [htStep1Piece, hHtChains l]
  have hOt : canonicalHtOthers v₁ pos cws = canonicalHtOthers v₂ pos cws :=
    List.flatMap_congr fun l _ => by simp only [htOthersPiece, hHtChains l]
  have hAu : canonicalHtAuths v₁ pos = canonicalHtAuths v₂ pos :=
    List.flatMap_congr fun l _ => hHtAuth l
  unfold canonicalParsedSig
  dsimp only
  rw [hBgs, hS1, hOt, hAu]

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2
