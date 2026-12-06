import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjO2SiteCost
import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjH

/-!
# Cubic3S Track S4: `prSearch` Congruence & Disclosed-Only Dependence (`Proj/BlindProjO2SignCap.lean`)

Port of `Bgs4/Ext2899/BlindProjO2SignCap.lean` onto `Cubic3S`:
- `prSearch_congr`, `eval_signPlain_fullOverlay_eq`, `SignOutDetCap`, `signOutDetCap_plain`.
- `vAgreeOn`, `disclosed_mono_cons` (for all 10 `Cubic3S` `Site` + 2 `Seed` constructors),
  `disclosed_honestMsgChild_of_signed`, `allowedAns_congr_disclosed`, and
  `canonicalParsedSig_congr_disclosed` / `canonicalSig_congr_disclosed`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Cubic3S.Security.Localize
open ShrincsGolfCandidate.Cubic3S.Security.Sim
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
open ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig canonicalSig encodeSig mkParsedSig fullOverlay decodeHMsg decodeHWots

/-! ### 1. `prSearch` congruence and `signPlain` evaluation -/

theorem plantedWots_congr' {mFts mWots : Nat} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hw : ω₁.wotsRaw = ω₂.wotsRaw) (l : Fin D_LAYERS) (pos : Fin HT_INST) :
    plantedWots ω₁ l pos = plantedWots ω₂ l pos := by
  unfold plantedWots; rw [hw]

theorem plantedWots_eq_wotsTarget (ω : FullSecrets M_FTS M_WOTS) (l : Fin D_LAYERS)
    (pos : Fin HT_INST) :
    plantedWots ω l pos = wotsTarget ω.wotsRaw (wotsLeafOfPos l pos) := rfl

theorem plantedSig_isSome_congr {mFts mWots : Nat} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hw : ω₁.wotsRaw = ω₂.wotsRaw) (msg : Message) (i : Nat) (gd : HMsgOut) :
    (plantedSig ω₁ msg i gd).isSome = (plantedSig ω₂ msg i gd).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [plantedSig_isSome_iff, plantedSig_isSome_iff]
  constructor
  · intro h l; rw [← plantedWots_congr' hw l _]; exact h l
  · intro h l; rw [plantedWots_congr' hw l _]; exact h l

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
      queryTrace base₁ (prSearch ω msg fuel i) =
        queryTrace base₂ (prSearch ω msg fuel i) := by
  have hgen : ∀ {α : Type} (p : OracleComp HashSpec α),
      (∀ q ∈ queryTrace base₁ p, base₁ q = base₂ q) →
      evalWithAnswerFn base₁ p = evalWithAnswerFn base₂ p ∧ queryTrace base₁ p = queryTrace base₂ p := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro _; exact ⟨rfl, rfl⟩
    | query_bind q k ih =>
      intro hq
      have h1 : base₁ q = base₂ q := hq q (List.mem_cons_self)
      have hrest : ∀ r ∈ queryTrace base₁ (k (base₁ q)), base₁ r = base₂ r :=
        fun r hr => hq r (List.mem_cons_of_mem q hr)
      obtain ⟨he, htr⟩ := ih (base₁ q) hrest
      constructor
      · change evalWithAnswerFn base₁ (k (base₁ q)) = evalWithAnswerFn base₂ (k (base₂ q))
        rw [← h1]; exact he
      · change q :: queryTrace base₁ (k (base₁ q)) = q :: queryTrace base₂ (k (base₂ q))
        rw [← h1, htr]
  intro fuel i
  refine hgen (prSearch ω msg fuel i) fun q hq => ?_
  obtain ⟨c, _, rfl⟩ := queryTrace_prSearch_hmsg base₁ ω msg fuel i q hq
  exact hH _ _

theorem prSearch_congr {mFts mWots : Nat} {base₁ base₂ : Hash} {ω₁ ω₂ : FullSecrets mFts mWots}
    (hH : ∀ r m, base₁ (wireHMsg r m) = base₂ (wireHMsg r m))
    (hp : ω₁.prfMsg = ω₂.prfMsg) (hw : ω₁.wotsRaw = ω₂.wotsRaw) (msg : Message)
    (fuel i : Nat) :
    evalWithAnswerFn base₁ (prSearch ω₁ msg fuel i) =
      evalWithAnswerFn base₂ (prSearch ω₂ msg fuel i) ∧
    queryTrace base₁ (prSearch ω₁ msg fuel i) =
      queryTrace base₂ (prSearch ω₂ msg fuel i) := by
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

/-! ### 1b. Output seam: `signAccepts` / `SignOutDetCap` -/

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

/-! ### 2. Disclosed-only dependence (`Disclosed`, `allowedAns`, `canonicalSig`) -/

def vAgreeOn (P : Label → Prop) (v₁ v₂ : CircuitVals) : Prop :=
  (∀ s : Seed, P (.inl s) → v₁.sv s = v₂.sv s) ∧
  (∀ s : Site, P (.inr s) → v₁.av s = v₂.av s)

theorem labelNode_congr_of_vAgreeOn {P : Label → Prop} {v₁ v₂ : CircuitVals}
    (h : vAgreeOn P v₁ v₂) {u : Label} (hu : P u) : labelNode v₁ u = labelNode v₂ u := by
  cases u with
  | inl s => simp only [labelNode, h.1 s hu]
  | inr s => simp only [labelNode, h.2 s hu]

theorem disclosed_mono_cons {sd : List HMsgOut} {sw : SignedWots}
    {gd : HMsgOut} {ctrs : Fin D_LAYERS → Nat} {cws : (l : Fin D_LAYERS) → WotsDigits l.val}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p,
      sw (wotsLeafOfPos l gd.pos) = some p → p = (ctrs l, cws l))
    {u : Label} (hu : Disclosed sd sw u) :
    Disclosed (gd :: sd) (updateSw4 sw gd.pos ctrs cws) u := by
  have hsub : ∀ p ∈ sd, p ∈ gd :: sd := fun _ hp => List.mem_cons_of_mem gd hp
  have hsw : ∀ w p, sw w = some p → updateSw4 sw gd.pos ctrs cws w = some p :=
    fun _ _ hp => updateSw4_mono_some hagree hp
  have hswSome : ∀ w, (sw w).isSome → (updateSw4 sw gd.pos ctrs cws w).isSome := by
    intro w hw; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hw; rw [hsw w p hp]; rfl
  cases u with
  | inl s =>
    cases s with
    | fts => rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | ht => rcases hu with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, hsw _ _ h1, h2⟩
  | inr s =>
    cases s with
    | ftsTermLeafGuard => rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | ftsTermLeaf => rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | ftsTermEdgeGuard => rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | ftsTermNode pos who j pidx =>
      simp only [Disclosed] at hu ⊢
      split_ifs at hu ⊢
      · rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
      · rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | ftsMidEdgeGuard pos s who j idx st =>
      rcases hu with hext | ⟨p, hm, h⟩
      · exact Or.inl fun lf hlf => ownerRootDisclosed_mono hsub pos (R_MID - (s.val + 1)) _ (hext lf hlf)
      · exact Or.inr ⟨p, hsub p hm, h⟩
    | ftsMidNode pos s who j pidx =>
      simp only [Disclosed] at hu ⊢
      split_ifs at hu ⊢
      · rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
      · unfold midSubDisclosed at hu ⊢
        split_ifs at hu ⊢
        · exact ownerRootDisclosed_mono hsub pos (R_MID - s.val) who.val hu
        · rcases hu with hext | ⟨p, hm, h⟩
          · exact Or.inl fun lf hlf => ownerRootDisclosed_mono hsub pos (R_MID - (s.val + 1)) _ (hext lf hlf)
          · exact Or.inr ⟨p, hsub p hm, h⟩
        · rcases hu with hext | ⟨p, hm, h⟩
          · exact Or.inl fun lf hlf => ownerRootDisclosed_mono hsub pos (R_MID - (s.val + 1)) _ (hext lf hlf)
          · exact Or.inr ⟨p, hsub p hm, h⟩
    | ftsUpper => rcases hu with ⟨p, hm, h⟩; exact ⟨p, hsub p hm, h⟩
    | htF => rcases hu with ⟨c, cw, h1, h2⟩; exact ⟨c, cw, hsw _ _ h1, h2⟩
    | htLeaf => rcases hu with ⟨lf', h1, h2⟩; exact ⟨lf', hswSome _ h1, h2⟩
    | htH =>
      rcases hu with htop | ⟨lf', h1, h2⟩
      · exact Or.inl htop
      · exact Or.inr ⟨lf', hswSome _ h1, h2⟩

theorem disclosed_honestMsgChildSite_of_signed {sd : List HMsgOut} {sw : SignedWots}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hw : (sw w).isSome)
    (side : Fin 2) {cs : Site} (hcs : honestMsgChildSite w side = some cs) :
    Disclosed sd sw (.inr cs) := by
  obtain ⟨gd, hmem, hwEq⟩ := hcons.toDigest w hw
  have hbit : ∀ (x : Nat) (hx : x < 2) (y : Nat) (hy : y < 2), x = y ∨ siblingIdx x = y := by
    intro x hx y hy; unfold siblingIdx; split_ifs <;> omega
  unfold honestMsgChildSite at hcs
  by_cases hl0 : w.l.val = 0
  · simp only [hl0, ↓reduceDIte] at hcs
    split_ifs at hcs with hp
    cases hcs
    refine ⟨gd, hmem, ?_⟩
    apply Fin.ext
    have htr := congrArg (fun z : WotsLeaf => z.tree.val) hwEq
    have hlf := congrArg (fun z : WotsLeaf => z.leaf.val) hwEq
    dsimp only [wotsLeafOfPos] at htr hlf
    have e1 : htTree w.l.val gd.pos.val = htTree 0 gd.pos.val := by rw [hl0]
    have e2 : htLeaf w.l.val gd.pos.val = htLeaf 0 gd.pos.val := by rw [hl0]
    rw [e1] at htr; rw [e2] at hlf
    simp only [htTree, htLeaf, htBitOffset, htHeight, pow_zero, Nat.div_one] at htr hlf
    dsimp only
    omega
  · simp only [hl0, ↓reduceDIte] at hcs
    cases hcs
    set lp : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hprevSw := hcons.ofDigest gd hmem lp
    have htrVal : (wotsLeafOfPos lp gd.pos).tree.val = w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
      have hsucc : lp.val + 1 = w.l.val := by dsimp [lp]; omega
      have hbo : htBitOffset w.l.val = htBitOffset lp.val + htHeight lp.val := by
        simpa [hsucc] using htBitOffset_succ lp.val (by dsimp [lp]; have := w.l.isLt; unfold D_LAYERS at *; omega)
      have htr := congrArg (fun z : WotsLeaf => z.tree.val) hwEq
      have hlf := congrArg (fun z : WotsLeaf => z.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at htr hlf ⊢
      simp only [htTree, htLeaf] at htr hlf ⊢
      rw [← hbo]
      rw [pow_add, ← Nat.div_div_eq_div_mul] at htr
      have hdiv := Nat.div_add_mod (gd.pos.val / 2 ^ htBitOffset w.l.val) (2 ^ htHeight w.l.val)
      rw [← htr, ← hlf] at hdiv
      linarith
    right
    let lf' := (wotsLeafOfPos lp gd.pos).leaf
    have htrLt : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits lp.val :=
      htrVal ▸ (wotsLeafOfPos lp gd.pos).tree.isLt
    have htrEq : (⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, htrLt⟩ : Fin (2 ^ htTreeBits lp.val)) =
        (wotsLeafOfPos lp gd.pos).tree := Fin.ext htrVal.symm
    refine ⟨lf', ?_, ?_⟩
    · have : (⟨lp, ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, htrLt⟩, lf'⟩ : WotsLeaf) =
          wotsLeafOfPos lp gd.pos := by
        dsimp only [wotsLeafOfPos, lf'] at htrEq ⊢
        rw [htrEq]
      rw [this]; exact hprevSw
    · have hdiv2 : lf'.val / 2 ^ (htHeight lp.val - 2 + 1) < 2 := by
        have hlt : lf'.val < 2 ^ htHeight lp.val := lf'.isLt
        have hlp_cases : lp.val = 0 ∨ lp.val = 1 ∨ lp.val = 2 ∨ lp.val = 3 := by
          have := lp.isLt; unfold D_LAYERS at this; omega
        have hexp : htHeight lp.val - 2 + 1 = htHeight lp.val - 1 := by
          rcases hlp_cases with h | h | h | h <;> (rw [h]; decide)
        have h2 : 2 ^ (htHeight lp.val - 1) * 2 = 2 ^ htHeight lp.val := by
          rcases hlp_cases with h | h | h | h <;> (rw [h]; decide)
        rw [hexp]
        exact Nat.div_lt_of_lt_mul (by omega)
      exact hbit _ hdiv2 side.val side.isLt

theorem honestMsgChild_congr_of_signed {sd : List HMsgOut} {sw : SignedWots}
    (hcons : SignedConsistent sd sw) {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) {w : WotsLeaf} (hw : (sw w).isSome) :
    honestMsgChild v₁ w = honestMsgChild v₂ w := by
  obtain ⟨gd, _, hwEq⟩ := hcons.toDigest w hw
  have hval : wotsActive w := by rw [hwEq]; exact wotsActive_wotsLeafOfPos w.l gd.pos
  obtain ⟨s0, s1, hs0, hs1, _, hpair⟩ := honestMsgChildSite_some_of_valid hval
  rw [hpair v₁, hpair v₂]
  rw [labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChildSite_of_signed hcons hw 0 hs0),
      labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChildSite_of_signed hcons hw 1 hs1)]

theorem allowedAns_congr_disclosed {ω₁ ω₂ : FullSecrets M_FTS M_WOTS} {st : DetState}
    (hcons : SignedConsistent st.sd st.sw) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (hv : vAgreeOn (Disclosed st.sd st.sw) ω₁.v ω₂.v) (q : Query) :
    allowedAns ω₁ st q = allowedAns ω₂ st q := by
  classical
  unfold allowedAns
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    dsimp only
    by_cases hall : ∀ u ∈ parents s, Disclosed st.sd st.sw u
    · have hmap : (parents s).map (labelNode ω₁.v) = (parents s).map (labelNode ω₂.v) :=
        List.map_congr_left fun u hu => labelNode_congr_of_vAgreeOn hv (hall u hu)
      have hs : Disclosed st.sd st.sw (.inr s) := disclosed_of_parents st.sd st.sw s hall
      rw [hmap, hv.2 s hs]
    · rw [if_neg (fun h => hall h.2), if_neg (fun h => hall h.2)]
  | none =>
    cases hwf : wotsFrame q with
    | none => rfl
    | some wf =>
      rcases wf with ⟨w, c, lt, rt⟩
      dsimp only
      by_cases hsw : (st.sw w).isSome
      · have hp : honestMsgChild ω₁.v w = honestMsgChild ω₂.v w :=
          honestMsgChild_congr_of_signed hcons hv hsw
        simp [hsw, hp, hw]
      · simp [hsw]

private theorem disclosed_ftsTermLeafLabel_of (sd : List HMsgOut) (sw : SignedWots)
    (gd : HMsgOut) (hmem : gd ∈ sd) (st : Nat) (hst : st ≤ CAPS_TERM_2)
    (hge : CAPS_TERM_2 - ftsTermCw gd 2 ≤ st) :
    Disclosed sd sw (ftsTermLeafLabel gd.pos (ftsTermOwner gd) (ftsTermLeaf gd) st hst) := by
  have hle : ftsTermCw gd 2 ≤ CAPS_TERM_2 := ftsTermCw_le_cap gd 2
  cases st with
  | zero => exact ⟨gd, hmem, rfl, rfl, rfl, by omega⟩
  | succ k => exact ⟨gd, hmem, rfl, rfl, rfl, by omega⟩

private theorem disclosed_ftsTermEdgeLabel_of (sd : List HMsgOut) (sw : SignedWots)
    (gd : HMsgOut) (hmem : gd ∈ sd) (j : Fin L_TERM) (idx : Fin (2 ^ (j.val + 1)))
    (hsib : siblingIdx ((ftsTermLeaf gd).val / 2 ^ (1 - j.val)) = idx.val)
    (st : Nat) (hst : st ≤ termCap j.val)
    (hge : termCap j.val - ftsTermCw gd ⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ ≤ st) :
    Disclosed sd sw (ftsTermEdgeLabel gd.pos (ftsTermOwner gd) j idx st hst) := by
  have hle := ftsTermCw_le_cap gd ⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩
  cases st with
  | zero =>
    unfold ftsTermEdgeLabel
    split_ifs with hj1
    · simp only [Disclosed]
      have hidx : siblingIdx (ftsTermLeaf gd).val = idx.val := by simpa [hj1] using hsib
      have hjv : (⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ : Fin 3) = 1 := Fin.ext hj1
      rw [hjv] at hge hle; simp only [hj1] at hge
      have hle' : ftsTermCw gd 1 ≤ CAPS_TERM_1 := hle
      have hge' : CAPS_TERM_1 - ftsTermCw gd 1 ≤ 0 := hge
      exact ⟨gd, hmem, rfl, rfl, Or.inr ⟨hidx, by omega⟩⟩
    · have hj0 : j.val = 0 := by have := j.isLt; unfold L_TERM at this; omega
      simp only [Disclosed, show ¬(1 : Nat) = 0 by decide, ↓reduceIte]
      have hidx : siblingIdx ((ftsTermLeaf gd).val / 2) = idx.val := by simpa [hj0] using hsib
      have hjv : (⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ : Fin 3) = 0 := Fin.ext hj0
      rw [hjv] at hge hle; simp only [hj0] at hge
      have hle' : ftsTermCw gd 0 ≤ CAPS_TERM_0 := hle
      have hge' : CAPS_TERM_0 - ftsTermCw gd 0 ≤ 0 := hge
      exact ⟨gd, hmem, rfl, rfl, Or.inr ⟨hidx, by omega⟩⟩
  | succ k =>
    exact ⟨gd, hmem, rfl, rfl, Or.inr ⟨hsib, hge⟩⟩

private theorem disclosed_ftsMidEdgeLabel_of (sd : List HMsgOut) (sw : SignedWots)
    (gd : HMsgOut) (hmem : gd ∈ sd) (s : Fin R_MID) (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1)))
    (hsib : siblingIdx ((ftsMidLeaf gd s).val / 2 ^ (2 - j.val)) = idx.val)
    (st : Nat) (hst : st ≤ midPhysCap j.val)
    (hge : midPhysCap j.val - ftsMidCw gd s j ≤ st) :
    Disclosed sd sw (ftsMidEdgeLabel gd.pos s (ftsMidOwner gd s) j idx st hst) := by
  have hle := ftsMidCw_le_physCap gd s j
  cases st with
  | zero =>
    unfold ftsMidEdgeLabel
    split_ifs with hj2 hj1
    · exfalso
      have hcap : ftsMidCw gd s 2 ≤ CAPS_MID_2 := (ftsMidCw_le_cap gd s).2.2
      have hjv : j = ⟨2, by decide⟩ := Fin.ext hj2
      rw [hjv] at hge
      have hge' : PHYS_MID_2 - ftsMidCw gd s 2 ≤ 0 := hge
      unfold CAPS_MID_2 PHYS_MID_2 at *; omega
    · simp only [Disclosed, show ¬(2 : Nat) = 0 by decide, and_false, ↓reduceIte, midSubDisclosed, show ¬(2 : Nat) = 1 by decide]
      have hidx : siblingIdx ((ftsMidLeaf gd s).val / 2) = idx.val := by simpa [hj1] using hsib
      have hjv : j = ⟨1, by decide⟩ := Fin.ext hj1
      rw [hjv] at hge hle
      have hle' : ftsMidCw gd s 1 ≤ midPhysCap 1 := hle
      have hge' : midPhysCap 1 - ftsMidCw gd s 1 ≤ 0 := hge
      exact Or.inr ⟨gd, hmem, rfl, rfl, Or.inr ⟨hidx, by omega⟩⟩
    · have hj0 : j.val = 0 := by have := j.isLt; unfold L_MID at this; omega
      simp only [Disclosed, show ¬(1 : Nat) = 0 by decide, and_false, ↓reduceIte, midSubDisclosed]
      have hidx : siblingIdx ((ftsMidLeaf gd s).val / 4) = idx.val := by simpa [hj0] using hsib
      have hjv : j = ⟨0, by decide⟩ := Fin.ext hj0
      rw [hjv] at hge hle
      have hle' : ftsMidCw gd s 0 ≤ midPhysCap 0 := hle
      have hge' : midPhysCap 0 - ftsMidCw gd s 0 ≤ 0 := hge
      exact Or.inr ⟨gd, hmem, rfl, rfl, Or.inr ⟨hidx, by omega⟩⟩
  | succ k =>
    exact Or.inr ⟨gd, hmem, rfl, rfl, Or.inr ⟨hsib, hge⟩⟩

private theorem disclosed_htChainLabel_of (sd : List HMsgOut) (sw : SignedWots)
    (w : WotsLeaf) (ctr : Nat) (cw : WotsDigits w.l.val) (hsw : sw w = some (ctr, cw))
    (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htMaxStep w.l.val ci.val)
    (hge : htMaxStep w.l.val ci.val - (cw ci).val ≤ st) :
    Disclosed sd sw (htChainLabel w.l w.tree w.leaf ci st hst) := by
  have hle : (cw ci).val ≤ htMaxStep w.l.val ci.val := by
    have hlt := (cw ci).isLt; unfold htMaxStep; omega
  cases st with
  | zero => exact ⟨ctr, cw, hsw, by omega⟩
  | succ k => exact ⟨ctr, cw, hsw, by omega⟩

theorem canonicalParsedSig_congr_disclosed {sd : List HMsgOut} {sw : SignedWots}
    (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) (r : RVal)
    {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed (gd :: sd) (updateSw4 sw gd.pos ctrs cws)) v₁ v₂) :
    canonicalParsedSig v₁ r gd ctrs cws = canonicalParsedSig v₂ r gd ctrs cws := by
  let sd' := gd :: sd
  let sw' := updateSw4 sw gd.pos ctrs cws
  have hmem : gd ∈ sd' := List.mem_cons_self
  have hswL : ∀ l : Fin D_LAYERS, sw' (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l) :=
    fun l => updateSw4_apply_layer sw gd.pos ctrs cws l
  have hS1 : canonFtsS1 v₁ gd = canonFtsS1 v₂ gd := by
    unfold canonFtsS1
    exact labelNode_congr_of_vAgreeOn hv (disclosed_ftsTermLeafLabel_of sd' sw' gd hmem _ (Nat.sub_le _ _) le_rfl)
  have hTE : canonFtsTermEdges v₁ gd = canonFtsTermEdges v₂ gd := by
    unfold canonFtsTermEdges; dsimp only
    have h1 := disclosed_ftsTermEdgeLabel_of sd' sw' gd hmem ⟨1, by decide⟩
      ⟨siblingIdx (ftsTermLeaf gd).val, siblingIdx_lt_pow (by decide) (ftsTermLeaf gd).isLt⟩
      (by simp) (CAPS_TERM_1 - ftsTermCw gd 1) (Nat.sub_le _ _) le_rfl
    have h0 := disclosed_ftsTermEdgeLabel_of sd' sw' gd hmem ⟨0, by decide⟩
      ⟨siblingIdx ((ftsTermLeaf gd).val / 2), siblingIdx_lt_pow (by decide) (by have := (ftsTermLeaf gd).isLt; change _ < 2; omega)⟩
      (by simp) (CAPS_TERM_0 - ftsTermCw gd 0) (Nat.sub_le _ _) le_rfl
    rw [labelNode_congr_of_vAgreeOn hv h1, labelNode_congr_of_vAgreeOn hv h0]
  have hMid : ∀ s : Fin R_MID, canonFtsMidRow v₁ gd s = canonFtsMidRow v₂ gd s := by
    intro s
    unfold canonFtsMidRow; dsimp only
    have h2 := disclosed_ftsMidEdgeLabel_of sd' sw' gd hmem s ⟨2, by decide⟩
      ⟨siblingIdx (ftsMidLeaf gd s).val, siblingIdx_lt_pow (by decide) (ftsMidLeaf gd s).isLt⟩
      (by simp) (PHYS_MID_2 - ftsMidCw gd s 2) (Nat.sub_le _ _) le_rfl
    have h1 := disclosed_ftsMidEdgeLabel_of sd' sw' gd hmem s ⟨1, by decide⟩
      ⟨siblingIdx ((ftsMidLeaf gd s).val / 2), siblingIdx_lt_pow (by decide) (by have := (ftsMidLeaf gd s).isLt; change _ < 4; omega)⟩
      (by simp) (PHYS_MID_1 - ftsMidCw gd s 1) (Nat.sub_le _ _) le_rfl
    have h0 := disclosed_ftsMidEdgeLabel_of sd' sw' gd hmem s ⟨0, by decide⟩
      ⟨siblingIdx ((ftsMidLeaf gd s).val / 4), siblingIdx_lt_pow (by decide) (by have := (ftsMidLeaf gd s).isLt; change _ < 2; omega)⟩
      (by simp) (PHYS_MID_0 - ftsMidCw gd s 0) (Nat.sub_le _ _) le_rfl
    rw [labelNode_congr_of_vAgreeOn hv h2, labelNode_congr_of_vAgreeOn hv h1, labelNode_congr_of_vAgreeOn hv h0]
  have hFtsCh : canonFtsChains v₁ gd = canonFtsChains v₂ gd := by
    unfold canonFtsChains
    rw [hTE]
    congr 2
    exact List.map_congr_left fun step _ => hMid _
  have hFtsUp : canonFtsUpperAuth v₁ gd = canonFtsUpperAuth v₂ gd := by
    unfold canonFtsUpperAuth; dsimp only
    have hu8 : (ftsUIdx gd).val < 8 := (ftsUIdx gd).isLt
    have hd0 : Disclosed sd' sw' (.inr (ftsUpperSite gd.pos 0 (siblingIdx (ftsUIdx gd).val) (by decide)
        (siblingIdx_lt_pow (by decide) hu8))) := by
      simp only [ftsUpperSite, Disclosed, and_self, ↓reduceIte]; exact ⟨gd, hmem, rfl⟩
    have hd1 : Disclosed sd' sw' (.inr (ftsUpperSite gd.pos 1 (siblingIdx ((ftsUIdx gd).val / 2)) (by decide)
        (siblingIdx_lt_pow (by decide) (by change _ < 4; omega)))) := by
      simp only [ftsUpperSite, Disclosed]; exact ⟨gd, hmem, rfl⟩
    have hd2 : Disclosed sd' sw' (.inr (ftsUpperSite gd.pos 2 (siblingIdx ((ftsUIdx gd).val / 4)) (by decide)
        (siblingIdx_lt_pow (by decide) (by change _ < 2; omega)))) := by
      simp only [ftsUpperSite, Disclosed]; exact ⟨gd, hmem, rfl⟩
    rw [labelNode_congr_of_vAgreeOn hv hd0, labelNode_congr_of_vAgreeOn hv hd1, labelNode_congr_of_vAgreeOn hv hd2]
  have hHtCh : ∀ l : Fin D_LAYERS,
      canonHtSavedChains v₁ (wotsLeafOfPos l gd.pos) (cws l) =
      canonHtSavedChains v₂ (wotsLeafOfPos l gd.pos) (cws l) := by
    intro l
    unfold canonHtSavedChains
    refine List.map_congr_left fun ci _ => ?_
    exact labelNode_congr_of_vAgreeOn hv
      (disclosed_htChainLabel_of sd' sw' (wotsLeafOfPos l gd.pos) (ctrs l) (cws l) (hswL l) ci _ (Nat.sub_le _ _) le_rfl)
  have hHtS1 : canonHtS1s v₁ gd.pos cws = canonHtS1s v₂ gd.pos cws :=
    List.map_congr_left fun l _ => by dsimp only; rw [hHtCh l]
  have hHtOth : canonHtOths v₁ gd.pos cws = canonHtOths v₂ gd.pos cws := by
    unfold canonHtOths; congr 1
    exact List.map_congr_left fun l _ => by dsimp only; rw [hHtCh l]
  have hHtAu : canonHtAuths v₁ gd.pos = canonHtAuths v₂ gd.pos := by
    unfold canonHtAuths; congr 1
    refine List.map_congr_left fun l _ => ?_
    unfold canonHtAuthPiece
    refine List.map_congr_left fun k _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    have hsw' : (sw' (wotsLeafOfPos l gd.pos)).isSome := by rw [hswL l]; rfl
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [htTreeSite, Disclosed, pow_zero, Nat.div_one]
      exact ⟨(wotsLeafOfPos l gd.pos).leaf, hsw', Or.inr rfl⟩
    | succ k' =>
      simp only [htTreeSite, Disclosed]
      exact Or.inr ⟨(wotsLeafOfPos l gd.pos).leaf, hsw', Or.inr rfl⟩
  unfold canonicalParsedSig
  rw [hS1, hFtsCh, hFtsUp, hHtS1, hHtOth, hHtAu]

theorem canonicalSig_congr_disclosed {sd : List HMsgOut} {sw : SignedWots}
    (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) (r : RVal)
    {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed (gd :: sd) (updateSw4 sw gd.pos ctrs cws)) v₁ v₂) :
    canonicalSig v₁ r gd ctrs cws = canonicalSig v₂ r gd ctrs cws := by
  unfold canonicalSig
  rw [canonicalParsedSig_congr_disclosed gd ctrs cws r hv]

end ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjO2
