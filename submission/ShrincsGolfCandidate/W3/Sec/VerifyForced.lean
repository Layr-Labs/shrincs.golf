import ShrincsGolfCandidate.W3.Sec.CouplingStep
import ShrincsGolfCandidate.W3.Sec.WotsC

/-!
# Deterministic Verifier-Forcing & Terminal Forgery Contradiction

Given a fixed oracle view `H q := (c q).getD 0#256` whose underlying cache `c` and ghost trace
`gh` satisfy `CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)` (projected to the `w3Config`-free
`ForcedView`), if `verifyTrace mStar (g w3PkSource) sigBytes` evaluates to `some ()` with every
hash query executed by `verifyTrace` cached in `c` and marked in `gh.pubQueried`, then:
1. Top-down across all 5 hypertree layers (`xmssClimb` → `wotsVerify` → `hashDigestC`), every
   `ht.lL` equals the exact honest layer signature for `wp (layerWotsId pos L)` and
   `cpRoot = g (.inr (.cpNode pos ⟨16, _⟩ ⟨0, _⟩))`.
2. Top-down across the Octopus tree (`octClimb` → `octLevel` → `cpLeavesV` → `cpChain`) plus
   `octPadZero`, `parsed.cp` equals the exact honest CPORS signature and `covered gh.signedBodies pos idxs hs`.
3. Under `gh.signedBodies ⊆ tape` (`log.WithinLifetime`) and the Phase-2 honest-signing log
   invariant (`hhm_log`), the `H_msg` query contradicts either `no_pub_cov` (if public) or
   `¬ log.Contains mStar sigBytes` (if honest, by `encodeSig_decodeSig`).
-/

namespace ShrincsGolfCandidate.W3.Sec.VerifyForced
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.Events
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.WotsC
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.BlindReduction
open ShrincsGolfCandidate.W3.Sec.SpecModel
open ShrincsGolfCandidate.W3.Sec.Preplant
open ShrincsGolfCandidate.W3.Sec.CouplingStep

/-! ### 1. `AllQueriesSat` and `ForcedView` (`w3Config`-free projection of `CoupleRel`) -/

/-- Every `HashSpec.query q` executed by `p` under answer function `H` satisfies predicate `P q`. -/
def AllQueriesSat (H : Hash) (P : Query → Prop) {α : Type} : OracleComp HashSpec α → Prop :=
  OracleComp.construct (fun _ => True) (fun q _ ih => P q ∧ ih (H q))

@[simp] theorem allQueriesSat_pure (H : Hash) (P : Query → Prop) {α : Type} (a : α) :
    AllQueriesSat H P (pure a) ↔ True := Iff.rfl

theorem allQueriesSat_query (H : Hash) (P : Query → Prop) (q : Query) :
    AllQueriesSat H P (HashSpec.query q) ↔ P q := by
  change (P q ∧ True) ↔ P q
  simp

theorem allQueriesSat_bind (H : Hash) (P : Query → Prop) {α β : Type}
    (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    AllQueriesSat H P (p >>= k) ↔
      AllQueriesSat H P p ∧ AllQueriesSat H P (k (evalWithAnswerFn H p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [AllQueriesSat]
  | query_bind q next ih =>
      rw [bind_assoc]
      change (P q ∧ AllQueriesSat H P (next (H q) >>= k)) ↔
        (P q ∧ AllQueriesSat H P (next (H q))) ∧
          AllQueriesSat H P (k (evalWithAnswerFn H (next (H q))))
      rw [ih (H q), and_assoc]

theorem allQueriesSat_map (H : Hash) (P : Query → Prop) {α β : Type}
    (f : α → β) (p : OracleComp HashSpec α) :
    AllQueriesSat H P (f <$> p) ↔ AllQueriesSat H P p := by
  rw [map_eq_bind_pure_comp, allQueriesSat_bind]; simp

private theorem eval_hashQuery (H : Hash) (q : Query) :
    evalWithAnswerFn H (HashSpec.query q) = H q := rfl

/-- Predicate satisfied by every query executed inside `verifyTrace` under `markPub`. -/
def PubCached (c : QueryCache HashSpec) (gh : GhostTrace) (q : Query) : Prop :=
  (c q).isSome ∧ gh.pubQueried q = true

/-- Canonical `Hash` view extracted from a query cache `c`. -/
def cacheHash (c : QueryCache HashSpec) : Hash :=
  fun q => (c q).getD 0#256

theorem cache_eq_some_of_isSome {c : QueryCache HashSpec} {q : Query} (h : (c q).isSome) :
    c q = some (cacheHash c q) := by
  unfold cacheHash
  cases hc : c q with
  | none => rw [hc] at h; simp at h
  | some y => simp

/-- `w3Config`-free projection of `CoupleRel` containing only the deterministic forcing invariants. -/
structure ForcedView (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (tape : DigestTape) (c : QueryCache HashSpec) (gh : GhostTrace) where
  seen : W3Source → Option (BitVec 128)
  stCache : QueryCache HashSpec
  extendsPlanted : ExtendsPlanted sk g hi wp c
  cache_overlay : ∀ q, (∀ m, q ≠ qR sk m) → plantedCache sk g hi wp q = none → c q = stCache q
  cache_disj_planted : ∀ q, stCache q ≠ none → plantedCache sk g hi wp q = none
  no_site_coll : ∀ v xs (y : BitVec 256), xs.length = (w3Parents v).length →
    stCache (w3QSite v xs) = some y → trunc128 y ≠ g (.inr v)
  no_digestC_coll : ∀ wid msgRoot ctr (y : BitVec 256),
    stCache (w3QDigestC wid msgRoot ctr) = some y →
    (digestCProjOfSplit w3SplitDigestC).proj y ≠ wotsTargetOfPrefix (wp wid)
  no_pub_cov : ∀ ctr m r (y : BitVec 256),
    stCache (w3QHmsg ctr m r) = some y → gh.honestHmsg (w3QHmsg ctr m r) = false →
    ¬ (powGood y = true ∧ distinctIdx (hmsgCporsIdx y) ∧
       covered tape (hmsgPos y) (hmsgCporsIdx y) (hmsgCporsH y))
  sec_cpors0 : ∀ pos pr b, seen (.inl (.cpors pos pr, b)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ j : Fin 9,
      row.1 = pos ∧ (row.2.1 j).toNat = 2 * pr.val + (if b then 1 else 0) ∧ row.2.2 j = false
  sec_cpors1 : ∀ pos lf, seen (.inr (.cpChain pos lf ⟨0, by decide⟩)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ j : Fin 9,
      row.1 = pos ∧ (row.2.1 j).toNat = lf.val
  sec_wots : ∀ wid pr b, seen (.inl (.wots wid pr, b)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ c' dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c', dig) ∧
      (wotsDigit dig ⟨2 * pr.val + (if b then 1 else 0), by cases b <;> have := pr.isLt <;> simp <;> omega⟩).toNat = 0
  sec_chain : ∀ wid ch stp, seen (.inr (.chain wid ch stp)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ c' dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c', dig) ∧
      (wotsDigit dig ch).toNat ≤ stp.val + 1
  pub_site_seen : ∀ v, gh.pubQueried (w3QSite v ((w3Parents v).map g)) = true →
    ∀ u ∈ w3Parents v, seen u ≠ none

def forcedViewOfCoupleRel {sk : SecretKey} {g : Table w3Config.Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {rem : DigestTape} {gh : GhostTrace}
    {st : BlindConfig.State w3Config} {gs : Record w3Config.Source × Bool}
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    ForcedView sk g hi wp tape c gh where
  seen := st.seen
  stCache := st.cache
  extendsPlanted := hrel.extendsPlanted
  cache_overlay := hrel.cache_overlay
  cache_disj_planted := hrel.cache_disj_planted
  no_site_coll := hrel.no_site_coll
  no_digestC_coll := hrel.no_digestC_coll
  no_pub_cov := hrel.no_pub_cov
  sec_cpors0 := hrel.sec_cpors0
  sec_cpors1 := hrel.sec_cpors1
  sec_wots := hrel.sec_wots
  sec_chain := hrel.sec_chain
  pub_site_seen := hrel.pub_site_seen

/-! ### 2. Master Site-Forcing Lemma -/

private theorem w3QSite_ne_qR (v : W3PublicSite) (xs : List (Bytes 16)) (sk : SecretKey) (m : Message) :
    w3QSite v xs ≠ qR sk m := by
  intro heq; have hd := congrArg w3DomainOf heq
  rw [w3DomainOf_w3QSite, w3DomainOf_qR] at hd; cases hd

private theorem w3QDigestC_ne_qR (wid : W3WotsId) (msgRoot : Bytes 16) (ctr : Bytes 3)
    (sk : SecretKey) (m : Message) : w3QDigestC wid msgRoot ctr ≠ qR sk m := by
  intro heq; have hd := congrArg w3DomainOf heq
  rw [w3DomainOf_w3QDigestC, w3DomainOf_qR] at hd; cases hd

private theorem w3QHmsg_ne_qR (ctr : BitVec 28) (m : Message) (r : BitVec 132)
    (sk : SecretKey) (m' : Message) : w3QHmsg ctr m r ≠ qR sk m' := by
  intro heq; have hd := congrArg w3DomainOf heq
  rw [w3DomainOf_w3QHmsg, w3DomainOf_qR] at hd; cases hd

private theorem plantedCache_none_of_hmsg' (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (ctr : BitVec 28) (m : Message) (r : BitVec 132) :
    plantedCache sk g hi wp (w3QHmsg ctr m r) = none := by
  cases hpl : plantedCache sk g hi wp (w3QHmsg ctr m r) with
  | none => rfl
  | some y =>
      rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid, k, _, hq⟩
      · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QSecret] at hd; cases hd
      · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QSite] at hd; cases hd
      · have hd := congrArg w3DomainOf hq; rw [w3DomainOf_w3QHmsg, w3DomainOf_w3QDigestC] at hd; cases hd

/-- Master forcing lemma for any public circuit node `v : W3PublicSite`. -/
theorem site_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (v : W3PublicSite) (xs : List (Bytes 16)) (hlen : xs.length = (w3Parents v).length)
    (hpub : PubCached c gh (w3QSite v xs))
    (heq : trunc128 (cacheHash c (w3QSite v xs)) = g (.inr v)) :
    xs = (w3Parents v).map g ∧ ∀ u ∈ w3Parents v, fv.seen u ≠ none := by
  have hxs : xs = (w3Parents v).map g := by
    by_contra hne
    have hnotPl : plantedCache sk g hi wp (w3QSite v xs) = none := by
      cases hpl : plantedCache sk g hi wp (w3QSite v xs) with
      | none => rfl
      | some y =>
          rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v', hq, _⟩ | ⟨wid, k, _, hq⟩
          · exact False.elim (SpecModel.w3QSecret_ne_w3QSite sk sp v xs hq.symm)
          · have hlen' : ((w3Parents v').map g).length = (w3Parents v').length := List.length_map _
            obtain ⟨rfl, hxs_eq⟩ := w3QSite_inj hlen hlen' hq
            exact False.elim (hne hxs_eq)
          · exact False.elim (SpecModel.w3QSite_ne_w3QDigestC v xs wid _ _ hq)
    have hceq : c (w3QSite v xs) = fv.stCache (w3QSite v xs) :=
      fv.cache_overlay _ (w3QSite_ne_qR v xs sk) hnotPl
    have hcsome : c (w3QSite v xs) = some (cacheHash c (w3QSite v xs)) :=
      cache_eq_some_of_isSome hpub.1
    rw [hcsome] at hceq
    exact fv.no_site_coll v xs (cacheHash c (w3QSite v xs)) hlen hceq.symm heq
  refine ⟨hxs, ?_⟩
  have hpq : gh.pubQueried (w3QSite v ((w3Parents v).map g)) = true := by rw [← hxs]; exact hpub.2
  exact fv.pub_site_seen v hpq

/-! ### 3. XMSS Climb Forcing -/

private def xmssNode_target_source (l : Fin 5) (tr : W3TreeIdx l)
    (h idx : Nat) (hh : h ≤ layerHeight l) (hidx : idx < 2 ^ (layerHeight l - h)) :
    W3Source :=
  if h0 : h = 0 then
    .inr (.wotsPk ⟨l, tr, ⟨idx, by simpa [h0] using hidx⟩⟩)
  else
    .inr (.xmssNode l tr ⟨h - 1, by omega⟩ ⟨idx, by
      have : layerHeight l - 1 - (h - 1) = layerHeight l - h := by omega
      rwa [this]⟩)

private theorem xmssNode_target_source_congr (l : Fin 5) (tr : W3TreeIdx l)
    {h₁ h₂ idx₁ idx₂ : Nat} {hh₁ : h₁ ≤ layerHeight l} {hh₂ : h₂ ≤ layerHeight l}
    {hi₁ : idx₁ < 2 ^ (layerHeight l - h₁)} {hi₂ : idx₂ < 2 ^ (layerHeight l - h₂)}
    (heqh : h₁ = h₂) (heqi : idx₁ = idx₂) :
    xmssNode_target_source l tr h₁ idx₁ hh₁ hi₁ = xmssNode_target_source l tr h₂ idx₂ hh₂ hi₂ := by
  subst heqh; subst heqi; rfl

private theorem xmssClimbAux_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W3TreeIdx l) :
    ∀ (rem height idx : Nat) (hsum : height + rem ≤ layerHeight l)
      (hidx : idx < 2 ^ (layerHeight l - height))
      (node : Bytes 16) (auth : Fin rem → Bytes 16),
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (xmssClimbAux l tr.val rem (height + 1) idx node auth) →
      evalWithAnswerFn (cacheHash c)
        (xmssClimbAux l tr.val rem (height + 1) idx node auth) =
        g (xmssNode_target_source l tr (height + rem) (idx / 2 ^ rem) hsum (by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
          have : layerHeight l - (height + rem) + rem = layerHeight l - height := by omega
          rwa [this])) →
      node = g (xmssNode_target_source l tr height idx (by omega) hidx) ∧
      ∀ (j : Fin rem),
        let cur := idx / 2 ^ j.val
        let sib := if cur % 2 == 0 then cur + 1 else cur - 1
        have hsib : sib < 2 ^ (layerHeight l - (height + j.val)) := by
          have hpow : 2 ^ (layerHeight l - height) = 2 ^ j.val * 2 ^ (layerHeight l - (height + j.val)) := by
            rw [← pow_add]; congr 1; omega
          have hcur : cur < 2 ^ (layerHeight l - (height + j.val)) := by
            dsimp only [cur]
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hidx
          have heven : 2 ∣ 2 ^ (layerHeight l - (height + j.val)) := by
            have hpos : 1 ≤ layerHeight l - (height + j.val) := by omega
            rw [show layerHeight l - (height + j.val) = (layerHeight l - (height + j.val) - 1) + 1 by omega, pow_succ]
            exact Nat.dvd_mul_left 2 _
          dsimp only [sib]; split_ifs with he
          · have : cur % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
          · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcur
        auth j = g (xmssNode_target_source l tr (height + j.val) sib (by omega) hsib)
  | 0, height, idx, hsum, hidx, node, auth, _, heval => by
      simp only [xmssClimbAux, evalWithAnswerFn_pure, Nat.add_zero, Nat.pow_zero, Nat.div_one] at heval
      exact ⟨heval, fun j => Fin.elim0 j⟩
  | rem + 1, height, idx, hsum, hidx, node, auth, hsat, heval => by
      have hidx_div : idx / 2 < 2 ^ (layerHeight l - (height + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by omega), show (2 ^ (layerHeight l - (height + 1))) * 2 =
          2 ^ (layerHeight l - height) by rw [← pow_succ]; congr 1; omega]
        exact hidx
      have hsum' : (height + 1) + rem ≤ layerHeight l := by omega
      have htarget_eq :
          xmssNode_target_source l tr (height + (rem + 1)) (idx / 2 ^ (rem + 1)) hsum (by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
            have : layerHeight l - (height + (rem + 1)) + (rem + 1) = layerHeight l - height := by omega
            rwa [this]) =
          xmssNode_target_source l tr ((height + 1) + rem) ((idx / 2) / 2 ^ rem) hsum' (by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
            have : layerHeight l - ((height + 1) + rem) + rem = layerHeight l - (height + 1) := by omega
            rwa [this]) :=
        xmssNode_target_source_congr l tr (by omega)
          (by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ])
      rw [htarget_eq] at heval
      simp only [xmssClimbAux] at hsat heval
      set v : W3PublicSite := .xmssNode l tr ⟨height, by omega⟩ ⟨idx / 2, by
        have : layerHeight l - 1 - height = layerHeight l - (height + 1) := by omega
        rwa [this]⟩
      have hv_target : xmssNode_target_source l tr (height + 1) (idx / 2) (by omega) hidx_div = .inr v := by
        unfold xmssNode_target_source; simp [v]
      have hlen2 : (w3Parents v).length = 2 := by dsimp only [v, w3Parents]; split_ifs <;> rfl
      have h2pow : 2 * 2 ^ (layerHeight l - (height + 1)) = 2 ^ (layerHeight l - height) := by
        rw [Nat.mul_comm, ← pow_succ]; congr 1; omega
      have hpar_def : (w3Parents v).map g =
          [g (xmssNode_target_source l tr height (2 * (idx / 2)) (by omega) (by omega)),
           g (xmssNode_target_source l tr height (2 * (idx / 2) + 1) (by omega) (by omega))] := by
        dsimp only [v, w3Parents, xmssNode_target_source]
        by_cases h0 : height = 0 <;> simp [h0]
      have hstep :
          (node = g (xmssNode_target_source l tr height idx (by omega) hidx) ∧
           auth ⟨0, Nat.succ_pos rem⟩ = g (xmssNode_target_source l tr height
             (if idx % 2 == 0 then idx + 1 else idx - 1) (by omega) (by
               have heven : 2 ∣ 2 ^ (layerHeight l - height) := by
                 have : 1 ≤ layerHeight l - height := by omega
                 rw [show layerHeight l - height = (layerHeight l - height - 1) + 1 by omega, pow_succ]
                 exact Nat.dvd_mul_left 2 _
               split_ifs with he
               · have : idx % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
               · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx))) ∧
          ∀ (j' : Fin rem),
            let cur := (idx / 2) / 2 ^ j'.val
            let sib := if cur % 2 == 0 then cur + 1 else cur - 1
            have hsib : sib < 2 ^ (layerHeight l - (height + 1 + j'.val)) := by
              have hpow : 2 ^ (layerHeight l - (height + 1)) = 2 ^ j'.val * 2 ^ (layerHeight l - (height + 1 + j'.val)) := by
                rw [← pow_add]; congr 1; omega
              have hcur : cur < 2 ^ (layerHeight l - (height + 1 + j'.val)) := by
                dsimp only [cur]
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hidx_div
              have heven : 2 ∣ 2 ^ (layerHeight l - (height + 1 + j'.val)) := by
                have : 1 ≤ layerHeight l - (height + 1 + j'.val) := by omega
                rw [show layerHeight l - (height + 1 + j'.val) = (layerHeight l - (height + 1 + j'.val) - 1) + 1 by omega, pow_succ]
                exact Nat.dvd_mul_left 2 _
              dsimp only [sib]; split_ifs with he
              · have : cur % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
              · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcur
            auth j'.succ = g (xmssNode_target_source l tr (height + 1 + j'.val) sib (by omega) hsib) := by
        by_cases hbit : (idx % 2 == 0) = true
        · simp only [hbit, ↓reduceIte] at hsat heval ⊢
          rw [allQueriesSat_bind] at hsat
          rw [evalWithAnswerFn_bind] at heval
          have ih := xmssClimbAux_forced fv l tr rem (height + 1) (idx / 2) hsum' hidx_div
            _ (fun j => auth j.succ) hsat.2 heval
          have hq : w3QSite v [node, auth ⟨0, Nat.succ_pos rem⟩] =
              qXmssNode (layerByte l) (addr48 tr.val) (addr16 (height + 1)) (addr16 (idx / 2))
                node (auth ⟨0, Nat.succ_pos rem⟩) := rfl
          have hpub : PubCached c gh (w3QSite v [node, auth ⟨0, Nat.succ_pos rem⟩]) := by
            rw [hq]; have h := hsat.1; unfold hashXmssNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w3QSite v [node, auth ⟨0, Nat.succ_pos rem⟩])) = g (.inr v) := by
            rw [hq, ← hv_target]; have h := ih.1; unfold hashXmssNode at h
            simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
          have hxs := (site_forced fv v [node, auth ⟨0, Nat.succ_pos rem⟩] (by simp [hlen2]) hpub htr).1
          rw [hpar_def] at hxs
          simp only [List.cons.injEq, and_true] at hxs
          have hm : idx % 2 = 0 := beq_iff_eq.mp hbit
          refine ⟨⟨?_, ?_⟩, ih.2⟩
          · rw [hxs.1]; congr 1; exact xmssNode_target_source_congr l tr rfl (by omega)
          · rw [hxs.2]; congr 1; exact xmssNode_target_source_congr l tr rfl (by omega)
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hsat heval ⊢
          rw [allQueriesSat_bind] at hsat
          rw [evalWithAnswerFn_bind] at heval
          have ih := xmssClimbAux_forced fv l tr rem (height + 1) (idx / 2) hsum' hidx_div
            _ (fun j => auth j.succ) hsat.2 heval
          have hq : w3QSite v [auth ⟨0, Nat.succ_pos rem⟩, node] =
              qXmssNode (layerByte l) (addr48 tr.val) (addr16 (height + 1)) (addr16 (idx / 2))
                (auth ⟨0, Nat.succ_pos rem⟩) node := rfl
          have hpub : PubCached c gh (w3QSite v [auth ⟨0, Nat.succ_pos rem⟩, node]) := by
            rw [hq]; have h := hsat.1; unfold hashXmssNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w3QSite v [auth ⟨0, Nat.succ_pos rem⟩, node])) = g (.inr v) := by
            rw [hq, ← hv_target]; have h := ih.1; unfold hashXmssNode at h
            simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
          have hxs := (site_forced fv v [auth ⟨0, Nat.succ_pos rem⟩, node] (by simp [hlen2]) hpub htr).1
          rw [hpar_def] at hxs
          simp only [List.cons.injEq, and_true] at hxs
          have hm : idx % 2 = 1 := by have hne : idx % 2 ≠ 0 := fun h0 => hbit (beq_iff_eq.mpr h0); omega
          refine ⟨⟨?_, ?_⟩, ih.2⟩
          · rw [hxs.2]; congr 1; exact xmssNode_target_source_congr l tr rfl (by omega)
          · rw [hxs.1]; congr 1; exact xmssNode_target_source_congr l tr rfl (by omega)
      refine ⟨hstep.1.1, fun j => ?_⟩
      cases j using Fin.cases with
      | zero =>
          change auth ⟨0, Nat.succ_pos rem⟩ = _
          rw [hstep.1.2]; congr 1
          exact xmssNode_target_source_congr l tr (by simp) (by simp)
      | succ j' =>
          rw [hstep.2 j']
          congr 1
          have hdiv : idx / 2 / 2 ^ j'.val = idx / 2 ^ (j'.val + 1) := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ]
          exact xmssNode_target_source_congr l tr (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ, hdiv])

/-- Top-level `xmssClimb` forcing. -/
theorem xmssClimb_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W3TreeIdx l) (lf : W3LeafIdx l)
    (pkLeaf : Bytes 16) (auth : Fin (layerHeight l) → Bytes 16)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh)
      (xmssClimb l tr.val (layerHeight l) lf.val pkLeaf auth))
    (heval : evalWithAnswerFn (cacheHash c)
      (xmssClimb l tr.val (layerHeight l) lf.val pkLeaf auth) =
      g (.inr (.xmssNode l tr ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, Nat.two_pow_pos _⟩))) :
    pkLeaf = g (.inr (.wotsPk ⟨l, tr, lf⟩)) ∧
    ∀ j : Fin (layerHeight l), auth j = g (xmssAuthSource l tr lf j) := by
  have hpos : 0 < layerHeight l := by fin_cases l <;> decide
  have hdiv_lt : lf.val / 2 ^ layerHeight l < 2 ^ (layerHeight l - (0 + layerHeight l)) := by
    rw [Nat.div_eq_of_lt lf.isLt]; exact Nat.two_pow_pos _
  have htarget :
      xmssNode_target_source l tr (0 + layerHeight l) (lf.val / 2 ^ layerHeight l) (by omega) hdiv_lt =
      .inr (.xmssNode l tr ⟨layerHeight l - 1, by omega⟩ ⟨0, Nat.two_pow_pos _⟩) := by
    have h1 := xmssNode_target_source_congr l tr (h₁ := 0 + layerHeight l) (h₂ := layerHeight l)
      (idx₁ := lf.val / 2 ^ layerHeight l) (idx₂ := 0) (hh₁ := by omega) (hh₂ := le_refl _)
      (hi₁ := hdiv_lt) (hi₂ := Nat.two_pow_pos _) (Nat.zero_add _) (Nat.div_eq_of_lt lf.isLt)
    rw [h1]
    unfold xmssNode_target_source
    have hne : layerHeight l ≠ 0 := by omega
    rw [dif_neg hne]
  have haux := xmssClimbAux_forced fv l tr (layerHeight l) 0 lf.val (by omega)
    lf.isLt pkLeaf auth hsat (by rw [htarget]; exact heval)
  refine ⟨?_, fun j => ?_⟩
  · have h1 := haux.1; simp only [xmssNode_target_source, ↓reduceDIte] at h1; exact h1
  · rw [haux.2 j]
    congr 1
    unfold xmssAuthSource xmssNode_target_source
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    · have hne : 0 + j.val ≠ 0 := by omega
      simp only [h0, hne, ↓reduceDIte]
      have hnode_eq : ∀ {lvl₁ lvl₂ : Fin (layerHeight l)}
          {i₁ : Fin (2 ^ (layerHeight l - 1 - lvl₁.val))}
          {i₂ : Fin (2 ^ (layerHeight l - 1 - lvl₂.val))},
          lvl₁ = lvl₂ → i₁.val = i₂.val →
          (Sum.inr (.xmssNode l tr lvl₁ i₁) : W3Source) = .inr (.xmssNode l tr lvl₂ i₂) := by
        rintro lvl₁ lvl₂ i₁ i₂ rfl hi; congr 2; exact Fin.ext hi
      exact hnode_eq (Fin.ext (by dsimp only; omega)) rfl

/-! ### 4. WOTS+C Chain, Leaf & Layer Forcing -/

private theorem wotsChain_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (wid : W3WotsId) (ch : Fin 20) :
    ∀ (steps start : Nat) (hsum : start + steps ≤ 63) (x : Bytes 16),
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (wotsChain wid.1 wid.2.1.val wid.2.2.val ch.val start steps x) →
      evalWithAnswerFn (cacheHash c)
        (wotsChain wid.1 wid.2.1.val wid.2.2.val ch.val start steps x) =
        g (wotsNodeSource wid ch (start + steps) hsum) →
      x = g (wotsNodeSource wid ch start (by omega)) ∧
      (0 < steps → fv.seen (wotsNodeSource wid ch start (by omega)) ≠ none)
  | 0, start, hsum, x, _, heval => by
      simp only [wotsChain, evalWithAnswerFn_pure, Nat.add_zero] at heval
      exact ⟨heval, fun h => by omega⟩
  | steps + 1, start, hsum, x, hsat, heval => by
      simp only [wotsChain] at hsat heval
      rw [allQueriesSat_bind] at hsat
      rw [evalWithAnswerFn_bind] at heval
      have hsum' : (start + 1) + steps ≤ 63 := by omega
      have hsrc_eq : wotsNodeSource wid ch (start + (steps + 1)) hsum =
          wotsNodeSource wid ch ((start + 1) + steps) hsum' := by
        congr 1; omega
      rw [hsrc_eq] at heval
      have ih := wotsChain_forced fv wid ch steps (start + 1) hsum' _ hsat.2 heval
      set v : W3PublicSite := .chain wid ch ⟨start, by omega⟩
      have hv_src : wotsNodeSource wid ch (start + 1) (by omega) = .inr v := by
        unfold wotsNodeSource; simp [v]
      have hq : w3QSite v [x] =
          qChain (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val)
            (addr16 ch.val) (addr16 start) x := rfl
      have hlen : ([x] : List (Bytes 16)).length = (w3Parents v).length := by
        dsimp only [v, w3Parents]; split_ifs <;> rfl
      have hpub : PubCached c gh (w3QSite v [x]) := by
        rw [hq]; have h := hsat.1; unfold hashChain at h
        rwa [allQueriesSat_map, allQueriesSat_query] at h
      have htr : trunc128 (cacheHash c (w3QSite v [x])) = g (.inr v) := by
        rw [hq, ← hv_src]; have h := ih.1; unfold hashChain at h
        simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
      obtain ⟨hxs, hseen⟩ := site_forced fv v [x] hlen hpub htr
      have hpar : w3Parents v = [wotsNodeSource wid ch start (by omega)] := by
        dsimp only [v, w3Parents, wotsNodeSource]
        by_cases h0 : start = 0 <;> simp [h0]
      rw [hpar] at hxs hseen
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
      exact ⟨hxs, fun _ => hseen _ (List.mem_cons_self ..)⟩

private theorem wotsVerifyChains_spec (H : Hash) (P : Query → Prop)
    (l : Fin 5) (tr lf : Nat) (dig : BitVec 256) (sig : Fin 20 → Bytes 16) :
    ∀ (rem idx : Nat) (acc : Fin 20 → Bytes 16),
      AllQueriesSat H P (wotsVerifyChains l tr lf dig sig rem idx acc) →
      ∀ (j : Fin 20),
        (j.val < idx → evalWithAnswerFn H (wotsVerifyChains l tr lf dig sig rem idx acc) j = acc j) ∧
        (idx ≤ j.val → j.val < idx + rem →
          evalWithAnswerFn H (wotsVerifyChains l tr lf dig sig rem idx acc) j =
            evalWithAnswerFn H (wotsChain l tr lf j.val (wotsDigit dig j).toNat
              (WOTS_MAX_STEP - (wotsDigit dig j).toNat) (sig j)) ∧
          AllQueriesSat H P (wotsChain l tr lf j.val (wotsDigit dig j).toNat
            (WOTS_MAX_STEP - (wotsDigit dig j).toNat) (sig j)))
  | 0, idx, acc, _, j => ⟨fun _ => by simp [wotsVerifyChains], fun h1 h2 => by omega⟩
  | rem + 1, idx, acc, hsat, j => by
      simp only [wotsVerifyChains] at hsat ⊢
      rw [allQueriesSat_bind] at hsat
      rw [evalWithAnswerFn_bind]
      have ih := wotsVerifyChains_spec H P l tr lf dig sig rem (idx + 1) _ hsat.2 j
      constructor
      · intro hj
        have hkeep := ih.1 (by omega)
        have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
        simpa [hne] using hkeep
      · intro hge hlt
        by_cases hjeq : j.val = idx
        · have hkeep := ih.1 (by omega)
          have h20 : idx < 20 := by omega
          have hj_fin : (⟨idx, h20⟩ : Fin 20) = j := Fin.ext hjeq.symm
          have hsat1 := hsat.1
          simp only [wotsVerifyOneChain, h20, ↓reduceDIte, hj_fin] at hsat1 hkeep ⊢
          simp only [hjeq, beq_self_eq_true, ↓reduceIte] at hkeep
          rw [hjeq]
          exact ⟨hkeep, hsat1⟩
        · exact ih.2 (by omega) (by omega)

private theorem wotsAcceptOfPrefix_good {ys : List (BitVec 256)} {c : Bytes 3} {dig : BitVec 256}
    (h : wotsAcceptOfPrefix ys = some (c, dig)) : wotsDigestGood dig = true := by
  unfold wotsAcceptOfPrefix at h
  cases hlast : ys.getLast? with
  | none => rw [hlast] at h; cases h
  | some d =>
      rw [hlast] at h; dsimp only at h
      split_ifs at h with hg
      · cases h; exact hg

private theorem digestCProj_eq_of_digits_eq {y₁ y₂ : BitVec 256}
    (hg₁ : wotsDigestGood y₁ = true) (hg₂ : wotsDigestGood y₂ = true)
    (hdig : wotsDigit y₁ = wotsDigit y₂) :
    (digestCProjOfSplit w3SplitDigestC).proj y₁ = (digestCProjOfSplit w3SplitDigestC).proj y₂ := by
  have hb₁ : (w3SplitDigestC y₁).1 = 0#8 :=
    (w3SplitDigestC_b0_zero y₁).mpr (Bool.and_eq_true _ _ |>.mp hg₁).1
  have hb₂ : (w3SplitDigestC y₂).1 = 0#8 :=
    (w3SplitDigestC_b0_zero y₂).mpr (Bool.and_eq_true _ _ |>.mp hg₂).1
  dsimp only [digestCProjOfSplit]
  have hd₁ : (w3SplitDigestC y₁).2.1 = wotsDigit y₁ := rfl
  have hd₂ : (w3SplitDigestC y₂).2.1 = wotsDigit y₂ := rfl
  rw [hb₁, hb₂, hd₁, hd₂, hdig]

/-- Single hypertree layer verification forcing. -/
private theorem layerSig_ext {hp : Nat} {a b : LayerSig hp}
    (h1 : a.wotsCtr = b.wotsCtr) (h2 : ∀ j, a.wotsSig j = b.wotsSig j)
    (h3 : ∀ j, a.xmssAuth j = b.xmssAuth j) : a = b := by
  rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
  simp only [LayerSig.mk.injEq]
  exact ⟨h1, funext h2, funext h3⟩

private theorem cpSig_ext {a b : CpSig}
    (h1 : ∀ j, a.chain j = b.chain j) (h2 : ∀ i, a.oct i = b.oct i) : a = b := by
  rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩
  simp only [CpSig.mk.injEq]
  exact ⟨funext h1, funext h2⟩

theorem htLayerVerify_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    (hwp : ∀ w, ValidWotsPrefix (wp w))
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W3TreeIdx l) (lf : W3LeafIdx l) (msgRoot : Bytes 16)
    (lsig : LayerSig (layerHeight l))
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh)
      (htLayerVerify l (layerHeight l) tr.val lf.val msgRoot lsig))
    (heval : (evalWithAnswerFn (cacheHash c)
      (htLayerVerify l (layerHeight l) tr.val lf.val msgRoot lsig)).1 =
      some (g (.inr (.xmssNode l tr ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, Nat.two_pow_pos _⟩)))) :
    let wid : W3WotsId := ⟨l, tr, lf⟩
    msgRoot = g (w3ChildRoot wid) ∧
    ∃ cHon digHon,
      wotsAcceptOfPrefix (wp wid) = some (cHon, digHon) ∧
      lsig = ⟨cHon, fun j => g (wotsSigSource wid digHon j), fun j => g (xmssAuthSource l tr lf j)⟩ := by
  dsimp only
  set wid : W3WotsId := ⟨l, tr, lf⟩
  simp only [htLayerVerify] at hsat heval
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind] at heval
  cases hpk : (evalWithAnswerFn (cacheHash c) (wotsVerify l tr.val lf.val msgRoot lsig.wotsCtr lsig.wotsSig)).1 with
  | none => rw [hpk] at heval; simp at heval
  | some pkLeaf =>
      rw [hpk] at hsat heval
      dsimp only at hsat heval
      rw [allQueriesSat_bind] at hsat
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at heval
      obtain ⟨hpk_eq, hauth_eq⟩ := xmssClimb_forced fv l tr lf pkLeaf lsig.xmssAuth hsat.2.1 heval
      -- Unpack wotsVerify
      have hwsat := hsat.1
      simp only [wotsVerify] at hwsat hpk
      rw [allQueriesSat_bind] at hwsat
      rw [evalWithAnswerFn_bind] at hpk
      set dig := evalWithAnswerFn (cacheHash c) (hashDigestC l tr.val lf.val msgRoot lsig.wotsCtr)
      have hgood : wotsDigestGood dig = true := by
        by_contra hbad
        have hbf : wotsDigestGood dig = false := Bool.eq_false_iff.mpr hbad
        simp [hbf] at hpk
      have hnot_good : (!wotsDigestGood dig) = false := by simp [hgood]
      simp only [hnot_good, Bool.false_eq_true, ↓reduceIte] at hwsat hpk
      rw [allQueriesSat_bind] at hwsat
      rw [allQueriesSat_bind] at hwsat
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at hpk
      -- Force hashWotsPk -> all 20 chain endpoints!
      set pks := evalWithAnswerFn (cacheHash c) (wotsVerifyChains l tr.val lf.val dig lsig.wotsSig WOTS_ELL 0 (fun _ => 0#128))
      have hpks_forced : (List.finRange 20).map pks = (w3Parents (.wotsPk wid)).map g := by
        have hq : w3QSite (.wotsPk wid) ((List.finRange 20).map pks) =
            qWotsPk (layerByte l) (addr48 tr.val) (addr16 lf.val) pks := by
          dsimp only [w3QSite]; congr 1; funext j; simp
        have hlen : ((List.finRange 20).map pks).length = (w3Parents (.wotsPk wid)).length := by
          simp [w3Parents]
        have hpub : PubCached c gh (w3QSite (.wotsPk wid) ((List.finRange 20).map pks)) := by
          rw [hq]; have h := hwsat.2.2.1
          unfold hashWotsPk at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
        have htr : trunc128 (cacheHash c (w3QSite (.wotsPk wid) ((List.finRange 20).map pks))) = g (.inr (.wotsPk wid)) := by
          rw [hq, ← hpk_eq]; unfold hashWotsPk at hpk
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpk
        exact (site_forced fv (.wotsPk wid) ((List.finRange 20).map pks) hlen hpub htr).1
      -- Force every chain j : Fin 20
      have hchain_all : ∀ j : Fin 20,
          lsig.wotsSig j = g (wotsSigSource wid dig j) ∧
          ((wotsDigit dig j).toNat < 63 → fv.seen (wotsSigSource wid dig j) ≠ none) := by
        intro j
        have ⟨hepj, hsatj⟩ := (wotsVerifyChains_spec (cacheHash c) (PubCached c gh) l tr.val lf.val
          dig lsig.wotsSig WOTS_ELL 0 (fun _ => 0#128) hwsat.2.1 j).2 (Nat.zero_le _) (by simp [WOTS_ELL])
        have hpkj : pks j = g (.inr (.chain wid j ⟨62, by omega⟩)) := by
          have hget := congrArg (fun xs => xs[j.val]?) hpks_forced
          simp [w3Parents] at hget
          exact hget
        have hsum : (wotsDigit dig j).toNat + (WOTS_MAX_STEP - (wotsDigit dig j).toNat) ≤ 63 := by
          unfold WOTS_MAX_STEP; have := (wotsDigit dig j).isLt; omega
        have htarget : wotsNodeSource wid j ((wotsDigit dig j).toNat + (WOTS_MAX_STEP - (wotsDigit dig j).toNat)) hsum =
            .inr (.chain wid j ⟨62, by omega⟩) := by
          unfold wotsNodeSource
          have heq63 : (wotsDigit dig j).toNat + (WOTS_MAX_STEP - (wotsDigit dig j).toNat) = 63 := by
            unfold WOTS_MAX_STEP; have := (wotsDigit dig j).isLt; omega
          simp [heq63]
        have hcf := wotsChain_forced fv wid j (WOTS_MAX_STEP - (wotsDigit dig j).toNat)
          (wotsDigit dig j).toNat hsum (lsig.wotsSig j) hsatj (by rw [htarget, ← hpkj, ← hepj])
        have hsig_src : wotsNodeSource wid j (wotsDigit dig j).toNat (by omega) = wotsSigSource wid dig j := by
          unfold wotsNodeSource wotsSigSource; rfl
        rw [hsig_src] at hcf
        exact ⟨hcf.1, fun hlt => hcf.2 (by unfold WOTS_MAX_STEP; omega)⟩
      -- Any seen chain source yields honest acceptance with digHon j ≤ dig j
      have hseen_honest : ∀ j : Fin 20, fv.seen (wotsSigSource wid dig j) ≠ none →
          ∃ cHon digHon, wotsAcceptOfPrefix (wp wid) = some (cHon, digHon) ∧
            (wotsDigit digHon j).toNat ≤ (wotsDigit dig j).toNat := by
        intro j hs
        unfold wotsSigSource at hs
        by_cases hd0 : (wotsDigit dig j).toNat = 0
        · simp only [hd0, ↓reduceDIte] at hs
          obtain ⟨_, _, cHon, digHon, _, hacc, hdh0⟩ := fv.sec_wots wid ⟨j.val / 2, by omega⟩ (j.val % 2 == 1) hs
          have hj_eq : (⟨2 * (j.val / 2) + (if (j.val % 2 == 1) = true then 1 else 0),
              by split_ifs <;> have := j.isLt <;> omega⟩ : Fin 20) = j := by
            apply Fin.ext; by_cases hm : j.val % 2 = 1
            · simp [hm]; omega
            · have hm0 : (j.val % 2 == 1) = false := beq_false_of_ne hm; simp [hm0]; omega
          rw [hj_eq] at hdh0
          exact ⟨cHon, digHon, hacc, by omega⟩
        · simp only [hd0, ↓reduceDIte] at hs
          obtain ⟨_, _, cHon, digHon, _, hacc, hdhle⟩ := fv.sec_chain wid j ⟨(wotsDigit dig j).toNat - 1, by
            have := (wotsDigit dig j).isLt; omega⟩ hs
          dsimp only at hdhle
          exact ⟨cHon, digHon, hacc, by omega⟩
      have hsum_dig : (∑ j : Fin 20, (wotsDigit dig j).toNat) = 670 := by
        have h := (Bool.and_eq_true _ _ |>.mp hgood).2
        have h' : wotsDigitSum dig = 670 := by simpa [WOTS_TARGET_SUM] using beq_iff_eq.mp h
        rw [w3SplitDigestC_sum_eq] at h'
        exact h'
      obtain ⟨j₀, hj₀_lt⟩ := const_sum_exists_lt_63 (d' := wotsDigit dig) hsum_dig
      obtain ⟨cHon, digHon, hacc, _⟩ := hseen_honest j₀ ((hchain_all j₀).2 hj₀_lt)
      have hgood_hon : wotsDigestGood digHon = true := wotsAcceptOfPrefix_good hacc
      have hdigs_eq : wotsDigit dig = wotsDigit digHon := by
        by_contra hne
        have hsum_hon : (∑ j : Fin 20, (wotsDigit digHon j).toNat) = 670 := by
          have h := (Bool.and_eq_true _ _ |>.mp hgood_hon).2
          have h' : wotsDigitSum digHon = 670 := by simpa [WOTS_TARGET_SUM] using beq_iff_eq.mp h
          rw [w3SplitDigestC_sum_eq] at h'
          exact h'
        obtain ⟨j₁, hj₁_lt⟩ := const_sum_bv6_exists_lt (d := wotsDigit digHon) (d' := wotsDigit dig)
          hsum_hon hsum_dig hne
        have hj₁_63 : (wotsDigit dig j₁).toNat < 63 := by
          have := (wotsDigit digHon j₁).isLt; omega
        obtain ⟨cHon', digHon', hacc', hle'⟩ := hseen_honest j₁ ((hchain_all j₁).2 hj₁_63)
        rw [hacc] at hacc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hacc'
        rw [← hacc'.2] at hle'
        omega
      have hproj_eq : (digestCProjOfSplit w3SplitDigestC).proj dig = wotsTargetOfPrefix (wp wid) := by
        unfold wotsTargetOfPrefix; rw [hacc]
        exact digestCProj_eq_of_digits_eq hgood hgood_hon hdigs_eq
      set qd := w3QDigestC wid msgRoot lsig.wotsCtr
      have hqd_pub : PubCached c gh qd := by
        have h := hwsat.1; unfold hashDigestC at h; rwa [allQueriesSat_query] at h
      have hdig_eq_H : dig = cacheHash c qd := rfl
      have hst_none : fv.stCache qd = none := by
        cases hsc : fv.stCache qd with
        | none => rfl
        | some y =>
            have hpl_none : plantedCache sk g hi wp qd = none :=
              fv.cache_disj_planted qd (by simp [hsc])
            have hceq := fv.cache_overlay qd (w3QDigestC_ne_qR wid msgRoot lsig.wotsCtr sk) hpl_none
            rw [cache_eq_some_of_isSome hqd_pub.1, hsc, Option.some.injEq] at hceq
            have hnc := fv.no_digestC_coll wid msgRoot lsig.wotsCtr y hsc
            rw [← hceq, ← hdig_eq_H] at hnc
            exact False.elim (hnc hproj_eq)
      cases hpl : plantedCache sk g hi wp qd with
      | none =>
          have hceq := fv.cache_overlay qd (w3QDigestC_ne_qR wid msgRoot lsig.wotsCtr sk) hpl
          rw [cache_eq_some_of_isSome hqd_pub.1, hst_none] at hceq
          cases hceq
      | some y =>
          rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid', k, hk, hq⟩
          · exact False.elim (SpecModel.w3QSecret_ne_w3QDigestC sk sp wid msgRoot lsig.wotsCtr hq.symm)
          · exact False.elim (SpecModel.w3QSite_ne_w3QDigestC v _ wid msgRoot lsig.wotsCtr hq.symm)
          · obtain ⟨rfl, hmsg_eq, hctr_eq⟩ := w3QDigestC_inj.mp hq
            have hc_pl : c qd = some y := by
              rw [show qd = w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k) from hq]
              exact fv.extendsPlanted.digestC wid k y hk
            have hy_eq : dig = y := by
              have hc' := cache_eq_some_of_isSome hqd_pub.1
              rw [hc_pl, Option.some.injEq] at hc'
              exact hc'.symm
            rw [← hy_eq] at hk
            have ⟨_, hacc_last⟩ := (hwp wid).good_implies_last hk hgood
            rw [hacc] at hacc_last
            simp only [Option.some.injEq, Prod.mk.injEq] at hacc_last
            rcases hacc_last with ⟨hc_eq, hd_eq⟩
            have hlsig_ctr : lsig.wotsCtr = cHon := by rw [hctr_eq, hc_eq]
            refine ⟨hmsg_eq, cHon, digHon, hacc, ?_⟩
            exact layerSig_ext hlsig_ctr (fun j => by dsimp only; rw [hd_eq]; exact (hchain_all j).1) hauth_eq

/-! ### 5. CPORS+FP & Octopus Verification Forcing -/

private theorem cpNodeSource_eq_cpNode' (pos : BitVec 43) (l : Nat) (hl : l < 17) (n : Nat)
    (hn : n < 2 ^ (16 - l)) :
    cpNodeSource pos (l + 1) n = .inr (.cpNode pos ⟨l, hl⟩ ⟨n, hn⟩) := by
  unfold cpNodeSource
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hlm : l % 17 = l := Nat.mod_eq_of_lt hl
  have hfn : ∀ (a b : Fin 17) (hab : a = b) (x : Fin (2 ^ (16 - a.val))) (y : Fin (2 ^ (16 - b.val))),
      x.val = y.val → (Sum.inr (.cpNode pos a x) : W3Source) = .inr (.cpNode pos b y) := by
    rintro a _ rfl x y hxy; exact congrArg (fun z => (Sum.inr (.cpNode pos a z) : W3Source)) (Fin.ext hxy)
  refine hfn _ _ (Fin.ext hlm) _ _ ?_
  dsimp only
  rw [hlm]
  exact Nat.mod_eq_of_lt hn

private theorem cpNodeSource_zero_eq (pos : BitVec 43) (n : Nat) (hn : n < 131072) :
    cpNodeSource pos 0 n = .inr (.cpChain pos ⟨n, hn⟩ ⟨1, by decide⟩) := by
  unfold cpNodeSource
  simp only [↓reduceIte]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt hn)

private theorem w3Parents_cpNode_eq (pos : BitVec 43) (l : Nat) (hl : l < 17) (n : Nat)
    (hn : n < 2 ^ (16 - l)) :
    w3Parents (.cpNode pos ⟨l, hl⟩ ⟨n, hn⟩) =
      [cpNodeSource pos l (2 * n), cpNodeSource pos l (2 * n + 1)] := by
  dsimp only [w3Parents]
  by_cases h0 : l = 0
  · subst h0
    simp only [↓reduceDIte]
    have hL : 2 * n < 131072 := by omega
    have hR : 2 * n + 1 < 131072 := by omega
    rw [cpNodeSource_zero_eq pos (2 * n) hL, cpNodeSource_zero_eq pos (2 * n + 1) hR]
  · simp only [h0, ↓reduceDIte]
    have hpow : 2 ^ (16 - (l - 1)) = 2 * 2 ^ (16 - l) := by
      rw [show 16 - (l - 1) = (16 - l) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hL : 2 * n < 2 ^ (16 - (l - 1)) := by omega
    have hR : 2 * n + 1 < 2 ^ (16 - (l - 1)) := by omega
    have hL' : cpNodeSource pos l (2 * n) = .inr (.cpNode pos ⟨l - 1, by omega⟩ ⟨2 * n, hL⟩) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega]
      exact cpNodeSource_eq_cpNode' pos (l - 1) (by omega) (2 * n) hL
    have hR' : cpNodeSource pos l (2 * n + 1) = .inr (.cpNode pos ⟨l - 1, by omega⟩ ⟨2 * n + 1, hR⟩) := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega]
      exact cpNodeSource_eq_cpNode' pos (l - 1) (by omega) (2 * n + 1) hR
    rw [hL', hR']

private theorem ascStrict_tail {x : Nat} {xs : List Nat} (h : ascStrict (x :: xs) = true) :
    ascStrict xs = true := by
  cases xs with
  | nil => simp [ascStrict]
  | cons y rest =>
      rw [ascStrict] at h
      exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem ascStrict_head_lt {x y : Nat} {rest : List Nat}
    (h : ascStrict (x :: y :: rest) = true) : x < y := by
  rw [ascStrict] at h
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1

private theorem ascStrict_lt_of_mem : ∀ {x : Nat} {xs : List Nat},
    ascStrict (x :: xs) = true → ∀ z ∈ xs, x < z
  | _, [], _, _, hz => by simp at hz
  | x, y :: rest, h, z, hz => by
      have hxy := ascStrict_head_lt h
      have htail := ascStrict_tail h
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact hxy
      · exact Nat.lt_trans hxy (ascStrict_lt_of_mem htail z hrest)

private theorem mem_octStep_fst : ∀ (ns : List Nat) (p : Nat),
    p ∈ (octStep ns).1 → ∃ z ∈ ns, p = z / 2
  | [], _, hp => by simp [octStep] at hp
  | [x], p, hp => by
      simp only [octStep, List.mem_singleton] at hp
      exact ⟨x, List.mem_singleton_self _, hp⟩
  | x :: y :: rest, p, hp => by
      rw [octStep] at hp
      split_ifs at hp
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨x, List.mem_cons_self .., rfl⟩
        · obtain ⟨z, hz, rfl⟩ := mem_octStep_fst rest p hrest
          exact ⟨z, List.mem_cons_of_mem x (List.mem_cons_of_mem y hz), rfl⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨x, List.mem_cons_self .., rfl⟩
        · obtain ⟨z, hz, rfl⟩ := mem_octStep_fst (y :: rest) p hrest
          exact ⟨z, List.mem_cons_of_mem x hz, rfl⟩
termination_by ns => ns.length

private theorem ascStrict_cons_of_lt {p : Nat} {ps : List Nat}
    (hlt : ∀ q ∈ ps, p < q) (hasc : ascStrict ps = true) :
    ascStrict (p :: ps) = true := by
  cases ps with
  | nil => simp [ascStrict]
  | cons q rest =>
      rw [ascStrict, Bool.and_eq_true]
      exact ⟨decide_eq_true (hlt q (List.mem_cons_self ..)), hasc⟩

private theorem octStep_ascStrict : ∀ (ns : List Nat),
    ascStrict ns = true → ascStrict (octStep ns).1 = true
  | [], _ => by simp [octStep, ascStrict]
  | [x], _ => by simp [octStep, ascStrict]
  | x :: y :: rest, h => by
      have hxy := ascStrict_head_lt h
      have hty := ascStrict_tail h
      rw [octStep]
      split_ifs with heq
      · have ih := octStep_ascStrict rest (ascStrict_tail hty)
        refine ascStrict_cons_of_lt ?_ ih
        intro q hq
        obtain ⟨z, hz, rfl⟩ := mem_octStep_fst rest q hq
        have hyz : y < z := ascStrict_lt_of_mem hty z hz
        omega
      · have ih := octStep_ascStrict (y :: rest) hty
        refine ascStrict_cons_of_lt ?_ ih
        intro q hq
        obtain ⟨z, hz, rfl⟩ := mem_octStep_fst (y :: rest) q hq
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hrest
        · omega
        · have hyz : y < z := ascStrict_lt_of_mem hty z hrest
          omega
termination_by ns => ns.length

private theorem octStep_ne_nil : ∀ (ns : List Nat), ns ≠ [] → (octStep ns).1 ≠ []
  | [], h => False.elim (h rfl)
  | [x], _ => by simp [octStep]
  | x :: y :: rest, _ => by
      rw [octStep]
      split_ifs <;> simp

private theorem octStep_lt {l : Nat} (hl : l < 17) (ns : List Nat)
    (hlt : ∀ x ∈ ns, x < 2 ^ (17 - l)) :
    ∀ p ∈ (octStep ns).1, p < 2 ^ (17 - (l + 1)) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_octStep_fst ns p hp
  have hzlt := hlt z hz
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  have hpow : 2 ^ (17 - (l + 1)) * 2 = 2 ^ (17 - l) := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [hpow]; exact hzlt

private theorem octAuthSourcesStep_eq_octStep (pos : BitVec 43) (l : Nat) :
    ∀ (ns : List Nat),
      (octAuthSourcesStep pos l ns).1 = (octStep ns).1 ∧
      (octAuthSourcesStep pos l ns).2.length = (octStep ns).2
  | [] => by simp [octAuthSourcesStep, octStep]
  | [x] => by simp [octAuthSourcesStep, octStep]
  | x :: y :: rest => by
      rw [octAuthSourcesStep, octStep]
      split_ifs
      · have ih := octAuthSourcesStep_eq_octStep pos l rest
        exact ⟨by simp [ih.1], ih.2⟩
      · have ih := octAuthSourcesStep_eq_octStep pos l (y :: rest)
        exact ⟨by simp [ih.1], by simp [ih.2]⟩
termination_by ns => ns.length

private theorem octAuthSourcesAux_length (pos : BitVec 43) :
    ∀ (rem l : Nat) (ns : List Nat),
      (octAuthSourcesAux pos rem l ns).length = octSizeAux rem ns
  | 0, _, _ => rfl
  | rem + 1, l, ns => by
      simp only [octAuthSourcesAux, octSizeAux, List.length_append]
      have hst := octAuthSourcesStep_eq_octStep pos l ns
      rw [hst.1, hst.2, octAuthSourcesAux_length pos rem (l + 1)]

private theorem octLevel_shape (H : Hash) (pos : BitVec 43) (l : Nat) :
    ∀ (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)),
      (octStep (nodes.map Prod.fst)).2 ≤ auth.length →
      (evalWithAnswerFn H (octLevel pos l nodes auth)).1.map Prod.fst =
        (octStep (nodes.map Prod.fst)).1 ∧
      (evalWithAnswerFn H (octLevel pos l nodes auth)).2 =
        auth.drop (octStep (nodes.map Prod.fst)).2
  | [], auth, _ => by simp [octLevel, octStep]
  | [(x, v)], auth, hlen => by
      cases auth with
      | nil => simp [octStep] at hlen
      | cons a tl =>
          simp only [octLevel, octStep, List.map_cons, List.map_nil, List.headD_cons, List.tail_cons,
            List.drop_succ_cons, List.drop_zero]
          by_cases hmod : x % 2 = 0 <;>
            simp only [hmod, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure] <;>
            exact ⟨rfl, trivial⟩
  | (x, v) :: (y, w) :: rest, auth, hlen => by
      simp only [List.map_cons] at hlen ⊢
      rw [octLevel, octStep]
      by_cases heq : x / 2 = y / 2
      · rw [if_pos heq, if_pos heq]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hlen' : (octStep (rest.map Prod.fst)).2 ≤ auth.length := by
          rw [octStep, if_pos heq] at hlen; exact hlen
        have ih := octLevel_shape H pos l rest auth hlen'
        exact ⟨by simp [ih.1], ih.2⟩
      · rw [if_neg heq, if_neg heq]
        cases auth with
        | nil =>
            rw [octStep, if_neg heq] at hlen; simp at hlen
        | cons a tl =>
            have hlen' : (octStep (((y, w) :: rest).map Prod.fst)).2 ≤ tl.length := by
              rw [octStep, if_neg heq] at hlen
              simp only [List.map_cons, List.length_cons] at hlen ⊢
              omega
            have ih := octLevel_shape H pos l ((y, w) :: rest) tl hlen'
            simp only [List.headD_cons, List.tail_cons]
            by_cases hmod : x % 2 = 0 <;>
              (simp only [hmod, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure];
               refine ⟨by simp [ih.1], ?_⟩;
               rw [show (octStep (y :: rest.map Prod.fst)).2 + 1 =
                 Nat.succ (octStep (y :: rest.map Prod.fst)).2 from rfl, List.drop_succ_cons];
               exact ih.2)
termination_by nodes _ => nodes.length

private theorem sibIdx_lt_two_pow' {k x : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) :
    sibIdx x < 2 ^ k := by
  have heven : 2 ∣ 2 ^ k := by
    rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  obtain ⟨m, hm⟩ := heven
  unfold sibIdx
  split_ifs <;> omega

private theorem octLevel_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh) (pos : BitVec 43) (l : Nat) (hl : l < 17) :
    ∀ (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)),
      ascStrict (nodes.map Prod.fst) = true →
      (∀ p ∈ nodes, p.1 < 2 ^ (17 - l)) →
      (octStep (nodes.map Prod.fst)).2 ≤ auth.length →
      AllQueriesSat (cacheHash c) (PubCached c gh) (octLevel pos l nodes auth) →
      (∀ p ∈ (evalWithAnswerFn (cacheHash c) (octLevel pos l nodes auth)).1,
        p.2 = g (cpNodeSource pos (l + 1) p.1)) →
      (∀ p ∈ nodes, p.2 = g (cpNodeSource pos l p.1)) ∧
      auth.take (octStep (nodes.map Prod.fst)).2 =
        (octAuthSourcesStep pos l (nodes.map Prod.fst)).2.map g
  | [], auth, _, _, _, _, _ => by simp [octStep, octAuthSourcesStep]
  | [(x, v)], auth, _, hlt, hlen, hsat, hpar => by
      cases auth with
      | nil => simp [octStep] at hlen
      | cons a tl =>
          have hx : x < 2 ^ (17 - l) := hlt (x, v) (List.mem_singleton_self _)
          have hdiv : x / 2 < 2 ^ (16 - l) := by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
            have hpow : 2 ^ (16 - l) * 2 = 2 ^ (17 - l) := by
              rw [← Nat.pow_succ]; congr 1; omega
            rw [hpow]; exact hx
          set site : W3PublicSite := .cpNode pos ⟨l, hl⟩ ⟨x / 2, hdiv⟩
          have hsite_src : cpNodeSource pos (l + 1) (x / 2) = .inr site :=
            cpNodeSource_eq_cpNode' pos l hl (x / 2) hdiv
          have hpar_eq : w3Parents site =
              [cpNodeSource pos l (2 * (x / 2)), cpNodeSource pos l (2 * (x / 2) + 1)] :=
            w3Parents_cpNode_eq pos l hl (x / 2) hdiv
          have hlen2 : (w3Parents site).length = 2 := by rw [hpar_eq]; rfl
          rw [octLevel] at hsat hpar
          simp only [List.headD_cons, List.tail_cons] at hsat hpar
          have hva : v = g (cpNodeSource pos l x) ∧ a = g (cpNodeSource pos l (sibIdx x)) := by
            by_cases heven : x % 2 = 0
            · simp only [heven, ↓reduceIte] at hsat hpar
              rw [allQueriesSat_bind] at hsat
              rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hpar
              have hpar0 : evalWithAnswerFn (cacheHash c) (hashCpNode pos (l + 1) (x / 2) v a) =
                  g (cpNodeSource pos (l + 1) (x / 2)) :=
                hpar (x / 2, _) (List.mem_singleton_self _)
              have hq : w3QSite site [v, a] =
                  qCpNode (pos48 pos) (addr16 (l + 1)) (addr16 (x / 2)) v a := rfl
              have hpub : PubCached c gh (w3QSite site [v, a]) := by
                rw [hq]; have h := hsat.1; unfold hashCpNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
              have htr : trunc128 (cacheHash c (w3QSite site [v, a])) = g (.inr site) := by
                rw [hq, ← hsite_src]; unfold hashCpNode at hpar0
                simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpar0
              have hxs := (site_forced fv site [v, a] (by simp [hlen2]) hpub htr).1
              rw [hpar_eq] at hxs
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
              have h2x : 2 * (x / 2) = x := by omega
              have hsib : 2 * (x / 2) + 1 = sibIdx x := by unfold sibIdx; simp [heven]; omega
              exact ⟨by rw [← h2x]; exact hxs.1, by rw [← hsib]; exact hxs.2⟩
            · simp only [heven, ↓reduceIte] at hsat hpar
              rw [allQueriesSat_bind] at hsat
              rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hpar
              have hpar0 : evalWithAnswerFn (cacheHash c) (hashCpNode pos (l + 1) (x / 2) a v) =
                  g (cpNodeSource pos (l + 1) (x / 2)) :=
                hpar (x / 2, _) (List.mem_singleton_self _)
              have hq : w3QSite site [a, v] =
                  qCpNode (pos48 pos) (addr16 (l + 1)) (addr16 (x / 2)) a v := rfl
              have hpub : PubCached c gh (w3QSite site [a, v]) := by
                rw [hq]; have h := hsat.1; unfold hashCpNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
              have htr : trunc128 (cacheHash c (w3QSite site [a, v])) = g (.inr site) := by
                rw [hq, ← hsite_src]; unfold hashCpNode at hpar0
                simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpar0
              have hxs := (site_forced fv site [a, v] (by simp [hlen2]) hpub htr).1
              rw [hpar_eq] at hxs
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
              have hsib : 2 * (x / 2) = sibIdx x := by unfold sibIdx; simp [heven]; omega
              have h2x : 2 * (x / 2) + 1 = x := by omega
              exact ⟨by rw [← h2x]; exact hxs.2, by rw [← hsib]; exact hxs.1⟩
          refine ⟨?_, ?_⟩
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hva.1
          · simp [octStep, octAuthSourcesStep, hva.2]
  | (x, v) :: (y, w) :: rest, auth, hasc, hlt, hlen, hsat, hpar => by
      have hx : x < 2 ^ (17 - l) := hlt (x, v) (List.mem_cons_self ..)
      have hxy : x < y := ascStrict_head_lt (by simpa only [List.map_cons] using hasc)
      have hdiv : x / 2 < 2 ^ (16 - l) := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        have hpow : 2 ^ (16 - l) * 2 = 2 ^ (17 - l) := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [hpow]; exact hx
      set site : W3PublicSite := .cpNode pos ⟨l, hl⟩ ⟨x / 2, hdiv⟩
      have hsite_src : cpNodeSource pos (l + 1) (x / 2) = .inr site :=
        cpNodeSource_eq_cpNode' pos l hl (x / 2) hdiv
      have hpar_eq : w3Parents site =
          [cpNodeSource pos l (2 * (x / 2)), cpNodeSource pos l (2 * (x / 2) + 1)] :=
        w3Parents_cpNode_eq pos l hl (x / 2) hdiv
      have hlen2 : (w3Parents site).length = 2 := by rw [hpar_eq]; rfl
      simp only [List.map_cons] at hasc hlen ⊢
      rw [octLevel] at hsat hpar
      rw [octStep, octAuthSourcesStep]
      by_cases heq : x / 2 = y / 2
      · rw [if_pos heq, if_pos heq]
        rw [if_pos heq] at hsat hpar
        rw [allQueriesSat_bind, allQueriesSat_bind] at hsat
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hpar
        dsimp only at hpar
        have hpar_head : evalWithAnswerFn (cacheHash c) (hashCpNode pos (l + 1) (x / 2) v w) =
            g (cpNodeSource pos (l + 1) (x / 2)) :=
          hpar (x / 2, _) (List.mem_cons_self ..)
        have hpar_tail : ∀ p ∈ (evalWithAnswerFn (cacheHash c) (octLevel pos l rest auth)).1,
            p.2 = g (cpNodeSource pos (l + 1) p.1) :=
          fun p hp => hpar p (List.mem_cons_of_mem _ hp)
        have hq : w3QSite site [v, w] =
            qCpNode (pos48 pos) (addr16 (l + 1)) (addr16 (x / 2)) v w := rfl
        have hpub : PubCached c gh (w3QSite site [v, w]) := by
          rw [hq]; have h := hsat.1; unfold hashCpNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
        have htr : trunc128 (cacheHash c (w3QSite site [v, w])) = g (.inr site) := by
          rw [hq, ← hsite_src]; unfold hashCpNode at hpar_head
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpar_head
        have hxs := (site_forced fv site [v, w] (by simp [hlen2]) hpub htr).1
        rw [hpar_eq] at hxs
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
        have h2x : 2 * (x / 2) = x := by omega
        have h2y : 2 * (x / 2) + 1 = y := by omega
        have hlen' : (octStep (rest.map Prod.fst)).2 ≤ auth.length := by
          rw [octStep, if_pos heq] at hlen; exact hlen
        have ih := octLevel_forced fv pos l hl rest auth (ascStrict_tail (ascStrict_tail hasc))
          (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
          hlen' hsat.2.1 hpar_tail
        refine ⟨?_, ih.2⟩
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hrest
        · rw [← h2x]; exact hxs.1
        · rw [← h2y]; exact hxs.2
        · exact ih.1 p hrest
      · rw [if_neg heq, if_neg heq]
        rw [if_neg heq] at hsat hpar
        cases auth with
        | nil =>
            rw [octStep, if_neg heq] at hlen; simp at hlen
        | cons a tl =>
            simp only [List.headD_cons, List.tail_cons] at hsat hpar
            have hstep_res : (v = g (cpNodeSource pos l x) ∧ a = g (cpNodeSource pos l (sibIdx x))) ∧
                AllQueriesSat (cacheHash c) (PubCached c gh) (octLevel pos l ((y, w) :: rest) tl) ∧
                (∀ p ∈ (evalWithAnswerFn (cacheHash c) (octLevel pos l ((y, w) :: rest) tl)).1,
                  p.2 = g (cpNodeSource pos (l + 1) p.1)) := by
              by_cases heven : x % 2 = 0
              · simp only [heven, ↓reduceIte] at hsat hpar
                rw [allQueriesSat_bind, allQueriesSat_bind] at hsat
                rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hpar
                dsimp only at hpar
                have hpar_head : evalWithAnswerFn (cacheHash c) (hashCpNode pos (l + 1) (x / 2) v a) =
                    g (cpNodeSource pos (l + 1) (x / 2)) :=
                  hpar (x / 2, _) (List.mem_cons_self ..)
                have hpar_tail : ∀ p ∈ (evalWithAnswerFn (cacheHash c) (octLevel pos l ((y, w) :: rest) tl)).1,
                    p.2 = g (cpNodeSource pos (l + 1) p.1) :=
                  fun p hp => hpar p (List.mem_cons_of_mem _ hp)
                have hq : w3QSite site [v, a] =
                    qCpNode (pos48 pos) (addr16 (l + 1)) (addr16 (x / 2)) v a := rfl
                have hpub : PubCached c gh (w3QSite site [v, a]) := by
                  rw [hq]; have h := hsat.1; unfold hashCpNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
                have htr : trunc128 (cacheHash c (w3QSite site [v, a])) = g (.inr site) := by
                  rw [hq, ← hsite_src]; unfold hashCpNode at hpar_head
                  simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpar_head
                have hxs := (site_forced fv site [v, a] (by simp [hlen2]) hpub htr).1
                rw [hpar_eq] at hxs
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
                have h2x : 2 * (x / 2) = x := by omega
                have hsib : 2 * (x / 2) + 1 = sibIdx x := by unfold sibIdx; simp [heven]; omega
                exact ⟨⟨by rw [← h2x]; exact hxs.1, by rw [← hsib]; exact hxs.2⟩, hsat.2.1, hpar_tail⟩
              · simp only [heven, ↓reduceIte] at hsat hpar
                rw [allQueriesSat_bind, allQueriesSat_bind] at hsat
                rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hpar
                dsimp only at hpar
                have hpar_head : evalWithAnswerFn (cacheHash c) (hashCpNode pos (l + 1) (x / 2) a v) =
                    g (cpNodeSource pos (l + 1) (x / 2)) :=
                  hpar (x / 2, _) (List.mem_cons_self ..)
                have hpar_tail : ∀ p ∈ (evalWithAnswerFn (cacheHash c) (octLevel pos l ((y, w) :: rest) tl)).1,
                    p.2 = g (cpNodeSource pos (l + 1) p.1) :=
                  fun p hp => hpar p (List.mem_cons_of_mem _ hp)
                have hq : w3QSite site [a, v] =
                    qCpNode (pos48 pos) (addr16 (l + 1)) (addr16 (x / 2)) a v := rfl
                have hpub : PubCached c gh (w3QSite site [a, v]) := by
                  rw [hq]; have h := hsat.1; unfold hashCpNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
                have htr : trunc128 (cacheHash c (w3QSite site [a, v])) = g (.inr site) := by
                  rw [hq, ← hsite_src]; unfold hashCpNode at hpar_head
                  simpa only [evalWithAnswerFn_map, eval_hashQuery] using hpar_head
                have hxs := (site_forced fv site [a, v] (by simp [hlen2]) hpub htr).1
                rw [hpar_eq] at hxs
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
                have hsib : 2 * (x / 2) = sibIdx x := by unfold sibIdx; simp [heven]; omega
                have h2x : 2 * (x / 2) + 1 = x := by omega
                exact ⟨⟨by rw [← h2x]; exact hxs.2, by rw [← hsib]; exact hxs.1⟩, hsat.2.1, hpar_tail⟩
            obtain ⟨hva, hsat_tl, hpar_tl⟩ := hstep_res
            have hlen' : (octStep (((y, w) :: rest).map Prod.fst)).2 ≤ tl.length := by
              rw [octStep, if_neg heq] at hlen
              simp only [List.map_cons, List.length_cons] at hlen ⊢; omega
            have ih := octLevel_forced fv pos l hl ((y, w) :: rest) tl (ascStrict_tail hasc)
              (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
              hlen' hsat_tl hpar_tl
            refine ⟨?_, ?_⟩
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hrest
              · exact hva.1
              · exact ih.1 p (List.mem_cons.mpr hrest)
            · simp only [List.map_cons] at ih ⊢
              rw [show (octStep (y :: rest.map Prod.fst)).2 + 1 =
                Nat.succ (octStep (y :: rest.map Prod.fst)).2 from rfl,
                List.take_succ_cons, hva.2, ih.2]
termination_by nodes _ => nodes.length

private theorem octClimb_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh) (pos : BitVec 43) :
    ∀ (rem l : Nat) (_hsum : l + rem = 17) (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)),
      nodes ≠ [] →
      ascStrict (nodes.map Prod.fst) = true →
      (∀ p ∈ nodes, p.1 < 2 ^ (17 - l)) →
      octSizeAux rem (nodes.map Prod.fst) ≤ auth.length →
      AllQueriesSat (cacheHash c) (PubCached c gh) (octClimb pos rem l nodes auth) →
      ((evalWithAnswerFn (cacheHash c) (octClimb pos rem l nodes auth)).1.headD (0, 0#128)).2 =
        g (cpNodeSource pos 17 0) →
      (∀ p ∈ nodes, p.2 = g (cpNodeSource pos l p.1)) ∧
      auth.take (octSizeAux rem (nodes.map Prod.fst)) =
        (octAuthSourcesAux pos rem l (nodes.map Prod.fst)).map g
  | 0, l, hsum, nodes, auth, hne, hasc, hlt, _, _, heval => by
      have hl17 : l = 17 := by omega
      subst hl17
      simp only [octClimb, evalWithAnswerFn_pure, octSizeAux, octAuthSourcesAux,
        List.take_zero, List.map_nil] at heval ⊢
      cases nodes with
      | nil => exact False.elim (hne rfl)
      | cons p rest =>
          rcases p with ⟨x, v⟩
          have hx0 : x = 0 := by
            have := hlt (x, v) (List.mem_cons_self ..); simp at this; exact this
          cases rest with
          | nil =>
              subst hx0
              simp only [List.headD_cons] at heval
              refine ⟨fun q hq => ?_, trivial⟩
              simp only [List.mem_singleton] at hq; subst hq; exact heval
          | cons q rest' =>
              have hlt1 : x < q.1 := ascStrict_head_lt (by simpa only [List.map_cons] using hasc)
              have hq0 : q.1 = 0 := by
                have := hlt q (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp at this; exact this
              omega
  | rem + 1, l, hsum, nodes, auth, hne, hasc, hlt, hlen, hsat, heval => by
      simp only [octClimb, octSizeAux, octAuthSourcesAux, List.map_append] at hlen hsat heval ⊢
      rw [allQueriesSat_bind] at hsat
      rw [evalWithAnswerFn_bind] at heval
      set res := evalWithAnswerFn (cacheHash c) (octLevel pos l nodes auth)
      have hlen1 : (octStep (nodes.map Prod.fst)).2 ≤ auth.length := by omega
      have hsh := octLevel_shape (cacheHash c) pos l nodes auth hlen1
      have hne' : res.1 ≠ [] := by
        intro hnil
        have h1 := hsh.1; rw [hnil] at h1
        exact octStep_ne_nil (nodes.map Prod.fst) (by simpa using hne) h1.symm
      have hasc' : ascStrict (res.1.map Prod.fst) = true := by
        rw [hsh.1]; exact octStep_ascStrict _ hasc
      have hlt' : ∀ p ∈ res.1, p.1 < 2 ^ (17 - (l + 1)) := by
        intro p hp
        have hmem : p.1 ∈ res.1.map Prod.fst := List.mem_map_of_mem hp
        rw [hsh.1] at hmem
        exact octStep_lt (by omega) _ (fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hlt q hq) p.1 hmem
      have hlen2 : octSizeAux rem (res.1.map Prod.fst) ≤ res.2.length := by
        rw [hsh.1, hsh.2, List.length_drop]; omega
      have ih := octClimb_forced fv pos rem (l + 1) (by omega) res.1 res.2
        hne' hasc' hlt' hlen2 hsat.2 heval
      have hlv := octLevel_forced fv pos l (by omega) nodes auth hasc hlt hlen1 hsat.1 ih.1
      refine ⟨hlv.1, ?_⟩
      have hst_eq := (octAuthSourcesStep_eq_octStep pos l (nodes.map Prod.fst)).1
      rw [List.take_add, hlv.2, ← hsh.2, ← hsh.1, ih.2, hsh.1, hst_eq]

private theorem cpChain_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh) (pos : BitVec 43)
    (gIdx : Nat) (hg : gIdx < 131072) (h : Nat) (hh : h < 2) (x : Bytes 16)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (cpChain pos gIdx h (CP_C - h) x))
    (heval : evalWithAnswerFn (cacheHash c) (cpChain pos gIdx h (CP_C - h) x) =
      g (cpNodeSource pos 0 gIdx)) :
    x = g (cpChainSource pos gIdx h) ∧
    (h = 0 → fv.seen (.inl (.cpors pos ⟨gIdx / 2, by omega⟩, gIdx % 2 == 1)) ≠ none) ∧
    (h = 1 → fv.seen (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)) ≠ none) := by
  have hleaf : cpNodeSource pos 0 gIdx = .inr (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩) :=
    cpNodeSource_zero_eq pos gIdx hg
  have h1_step : ∀ (x1 : Bytes 16),
      AllQueriesSat (cacheHash c) (PubCached c gh) (hashCpChain pos gIdx 1 x1) →
      evalWithAnswerFn (cacheHash c) (hashCpChain pos gIdx 1 x1) =
        g (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩)) →
      x1 = g (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)) ∧
      fv.seen (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)) ≠ none := by
    intro x1 hs1 he1
    set v1 : W3PublicSite := .cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩
    have hq1 : w3QSite v1 [x1] =
        qCpChain (pos48 pos) (addr16 gIdx) (addr16 (gIdx / 2 ^ 16)) (addr16 1) x1 := rfl
    have hpub1 : PubCached c gh (w3QSite v1 [x1]) := by
      rw [hq1]; unfold hashCpChain at hs1; rwa [allQueriesSat_map, allQueriesSat_query] at hs1
    have htr1 : trunc128 (cacheHash c (w3QSite v1 [x1])) = g (.inr v1) := by
      rw [hq1]; unfold hashCpChain at he1; simpa only [evalWithAnswerFn_map, eval_hashQuery] using he1
    obtain ⟨hxs1, hseen1⟩ := site_forced fv v1 [x1] (by rfl) hpub1 htr1
    simp only [v1, w3Parents, Nat.one_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hxs1
    exact ⟨hxs1, hseen1 _ (List.mem_cons_self ..)⟩
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · -- h = 0: 2 steps (step 0 then step 1)
    simp only [CP_C, Nat.sub_zero, cpChain, allQueriesSat_bind, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure, hleaf] at hsat heval
    obtain ⟨hx1, _⟩ := h1_step _ hsat.2.1 heval
    set v0 : W3PublicSite := .cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩
    have hq0 : w3QSite v0 [x] =
        qCpChain (pos48 pos) (addr16 gIdx) (addr16 (gIdx / 2 ^ 16)) (addr16 0) x := rfl
    have hpub0 : PubCached c gh (w3QSite v0 [x]) := by
      rw [hq0]; have h := hsat.1; unfold hashCpChain at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
    have htr0 : trunc128 (cacheHash c (w3QSite v0 [x])) = g (.inr v0) := by
      rw [hq0]; unfold hashCpChain at hx1; simpa only [evalWithAnswerFn_map, eval_hashQuery] using hx1
    obtain ⟨hxs0, hseen0⟩ := site_forced fv v0 [x] (by rfl) hpub0 htr0
    simp only [v0, w3Parents, ↓reduceDIte, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hxs0
    have hsrc0 : cpChainSource pos gIdx 0 =
        .inl (.cpors pos ⟨gIdx / 2, by omega⟩, gIdx % 2 == 1) := by
      unfold cpChainSource
      simp only [↓reduceIte, Nat.mod_eq_of_lt hg]
    rw [hsrc0]
    exact ⟨hxs0, fun _ => hseen0 _ (List.mem_cons_self ..), fun h1 => by omega⟩
  · -- h = 1: 1 step (step 1)
    simp only [CP_C, cpChain, allQueriesSat_bind, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure, hleaf] at hsat heval
    obtain ⟨hx1, hseen1⟩ := h1_step x hsat.1 heval
    have hsrc1 : cpChainSource pos gIdx 1 = .inr (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩) := by
      unfold cpChainSource
      simp only [Nat.one_ne_zero, ↓reduceIte]
      congr 2; exact Fin.ext (Nat.mod_eq_of_lt hg)
    rw [hsrc1]
    exact ⟨hx1, fun h0 => by omega, fun _ => hseen1⟩

private theorem cpLeavesV_shape (H : Hash) (pos : BitVec 43) (chain : Fin 9 → Bytes 16) :
    ∀ (fs : List Nat) (idx : Nat),
      (evalWithAnswerFn H (cpLeavesV pos chain fs idx)).map Prod.fst = fs.map (· / CP_C) ∧
      (evalWithAnswerFn H (cpLeavesV pos chain fs idx)).length = fs.length
  | [], _ => by simp [cpLeavesV]
  | f :: rest, idx => by
      simp only [cpLeavesV, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons, List.length_cons]
      have ih := cpLeavesV_shape H pos chain rest (idx + 1)
      exact ⟨by rw [ih.1], by rw [ih.2]⟩

private theorem cpLeavesV_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh) (pos : BitVec 43) (chain : Fin 9 → Bytes 16) :
    ∀ (fs : List Nat) (idx : Nat) (hlen : idx + fs.length ≤ 9),
      (∀ f ∈ fs, f / CP_C < 131072) →
      AllQueriesSat (cacheHash c) (PubCached c gh) (cpLeavesV pos chain fs idx) →
      (∀ p ∈ evalWithAnswerFn (cacheHash c) (cpLeavesV pos chain fs idx),
        p.2 = g (cpNodeSource pos 0 p.1)) →
      (∀ (k : Nat) (hk : k < fs.length),
        let f := fs.getD k 0
        chain ⟨idx + k, by omega⟩ = g (cpChainSource pos (f / CP_C) (f % CP_C))) ∧
      (∀ f ∈ fs, ∃ row ∈ gh.signedBodies, ∃ j' : Fin 9,
        row.1 = pos ∧ (row.2.1 j').toNat = f / CP_C ∧ (row.2.2 j' = false ∨ f % CP_C = 1))
  | [], _, _, _, _, _ => ⟨fun _ hk => by simp at hk, fun _ hf => by simp at hf⟩
  | f :: rest, idx, hlen, hlt, hsat, hval => by
      simp only [cpLeavesV, allQueriesSat_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hsat hval
      have hf_lt : f / CP_C < 131072 := hlt f (List.mem_cons_self ..)
      have hf_mod : f % CP_C < 2 := Nat.mod_lt f (by decide : 0 < CP_C)
      have hval_hd : evalWithAnswerFn (cacheHash c) (cpChain pos (f / CP_C) (f % CP_C) (CP_C - f % CP_C)
          (chain ⟨idx % 9, Nat.mod_lt _ (by decide)⟩)) = g (cpNodeSource pos 0 (f / CP_C)) :=
        hval _ (List.mem_cons_self ..)
      have hval_tl : ∀ p ∈ evalWithAnswerFn (cacheHash c) (cpLeavesV pos chain rest (idx + 1)),
          p.2 = g (cpNodeSource pos 0 p.1) :=
        fun p hp => hval p (List.mem_cons_of_mem _ hp)
      obtain ⟨hch_eq, hseen0, hseen1⟩ := cpChain_forced fv pos (f / CP_C) hf_lt (f % CP_C) hf_mod
        (chain ⟨idx % 9, Nat.mod_lt _ (by decide)⟩) hsat.1 hval_hd
      have ih := cpLeavesV_forced fv pos chain rest (idx + 1) (by simp at hlen; omega)
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hsat.2.1 hval_tl
      have hidx_mod : idx % 9 = idx := Nat.mod_eq_of_lt (by simp at hlen; omega)
      have hf_cov : ∃ row ∈ gh.signedBodies, ∃ j' : Fin 9,
          row.1 = pos ∧ (row.2.1 j').toNat = f / CP_C ∧ (row.2.2 j' = false ∨ f % CP_C = 1) := by
        rcases (show f % CP_C = 0 ∨ f % CP_C = 1 by omega) with h0 | h1
        · obtain ⟨row, hrow, j', hpos', hidx', hhj⟩ :=
            fv.sec_cpors0 pos ⟨(f / CP_C) / 2, by omega⟩ ((f / CP_C) % 2 == 1) (hseen0 h0)
          refine ⟨row, hrow, j', hpos', ?_, Or.inl hhj⟩
          by_cases hm : (f / CP_C) % 2 = 1
          · simp [hm] at hidx'; omega
          · have hm0 : ((f / CP_C) % 2 == 1) = false := beq_false_of_ne hm
            simp [hm0] at hidx'; omega
        · obtain ⟨row, hrow, j', hpos', hidx'⟩ := fv.sec_cpors1 pos ⟨f / CP_C, hf_lt⟩ (hseen1 h1)
          exact ⟨row, hrow, j', hpos', hidx', Or.inr h1⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getD_cons_zero]
            have hfin : (⟨idx, by simp at hlen; omega⟩ : Fin 9) = ⟨idx % 9, Nat.mod_lt _ (by decide)⟩ :=
              Fin.ext hidx_mod.symm
            rw [hfin]; exact hch_eq
        | succ k' =>
            simp only [List.getD_cons_succ]
            have hfin : (⟨idx + (k' + 1), by simp at hk hlen; omega⟩ : Fin 9) = ⟨(idx + 1) + k', by simp at hk hlen; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]
            exact ih.1 k' (by simp at hk; omega)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact hf_cov
        · exact ih.2 x hrest

/-- Full CPORS+FP verification forcing: forces both `sig.chain` and all 92 `sig.oct` slots
(using `octPadZero`) to equal the exact honest CPORS signature, AND proves `covered gh.signedBodies`. -/
theorem cpVerify_forced {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (d : BitVec 256) (sig : CpSig)
    (hcan : cpCanonical d sig = true)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (cpVerify (hmsgPos d) (cpSorted d) sig))
    (heval : evalWithAnswerFn (cacheHash c) (cpVerify (hmsgPos d) (cpSorted d) sig) =
      g (.inr (.cpNode (hmsgPos d) ⟨16, by decide⟩ ⟨0, by decide⟩))) :
    sig = {
      chain := fun j =>
        let f := (cpSorted d).getD j.val 0
        g (cpChainSource (hmsgPos d) (f / CP_C) (f % CP_C))
      oct := fun i => ((cpOctSources (hmsgPos d) (cpSorted d)).map g).getD i.val 0#128 } ∧
    covered gh.signedBodies (hmsgPos d) (hmsgCporsIdx d) (hmsgCporsH d) := by
  set pos := hmsgPos d
  set sorted := cpSorted d
  have hacc : cpAccept d = true := (Bool.and_eq_true _ _ |>.mp hcan).1
  have hpad : octPadZero sig.oct (octSize (cpIdxs d)) = true := (Bool.and_eq_true _ _ |>.mp hcan).2
  have hasc : ascStrict (cpIdxs d) = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacc).1).2
  have hoct_le : octSize (cpIdxs d) ≤ 92 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hacc).2
  have hsort_len : sorted.length = 9 := cpSorted_length d
  have hsort_lt : ∀ f ∈ sorted, f / CP_C < 131072 := by
    intro f hf
    have hmem : f ∈ List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat) :=
      (List.perm_insertionSort (· ≤ ·) _).subset hf
    rw [List.mem_ofFn] at hmem
    obtain ⟨j, rfl⟩ := hmem
    have hj := (hmsgField d j).isLt
    unfold CP_C; omega
  simp only [cpVerify, allQueriesSat_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hsat heval
  set leaves := evalWithAnswerFn (cacheHash c) (cpLeavesV pos sig.chain sorted 0)
  have hlsh := cpLeavesV_shape (cacheHash c) pos sig.chain sorted 0
  have hleaves_fst : leaves.map Prod.fst = cpIdxs d := hlsh.1
  have hleaves_ne : leaves ≠ [] := by
    intro hnil; have h : leaves.length = sorted.length := hlsh.2; rw [hnil, hsort_len] at h; cases h
  have hleaves_lt : ∀ p ∈ leaves, p.1 < 2 ^ (17 - 0) := by
    intro p hp
    have hm : p.1 ∈ leaves.map Prod.fst := List.mem_map_of_mem hp
    rw [hleaves_fst] at hm
    obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hm
    rw [← hfeq]; exact hsort_lt f hf
  have hroot_src : g (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)) = g (cpNodeSource pos 17 0) := by
    rw [cpNodeSource_eq_cpNode' pos 16 (by decide) 0 (by decide)]
  rw [hroot_src] at heval
  obtain ⟨hleaves_val, hoct_take⟩ := octClimb_forced fv pos CP_A 0 (by decide) leaves (List.ofFn sig.oct)
    hleaves_ne (by rw [hleaves_fst]; exact hasc) hleaves_lt
    (by rw [hleaves_fst, List.length_ofFn]; exact hoct_le)
    hsat.2.1 heval
  obtain ⟨hch_eq, hcov_f⟩ := cpLeavesV_forced fv pos sig.chain sorted 0
    (by omega) hsort_lt hsat.1 hleaves_val
  refine ⟨cpSig_ext (fun j => ?_) (fun i => ?_), ?_⟩
  · have h := hch_eq j.val (by rw [hsort_len]; exact j.isLt)
    simpa only [Nat.zero_add] using h
  · dsimp only
    have hoct_len : ((cpOctSources pos sorted).map g).length = octSize (cpIdxs d) := by
      rw [List.length_map]; exact octAuthSourcesAux_length pos CP_A 0 (cpIdxs d)
    by_cases hilt : i.val < octSize (cpIdxs d)
    · have h1 : ((List.ofFn sig.oct).take (octSize (cpIdxs d)))[i.val]? = some (sig.oct i) := by
        rw [List.getElem?_take, if_pos hilt, List.getElem?_ofFn, dif_pos i.isLt]
      have h2 : ((cpOctSources pos sorted).map g)[i.val]? =
          some (((cpOctSources pos sorted).map g).getD i.val 0#128) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have htake' : (List.ofFn sig.oct).take (octSize (cpIdxs d)) = (cpOctSources pos sorted).map g := by
        simpa only [hleaves_fst, octSize, cpOctSources, cpIdxs] using hoct_take
      rw [htake'] at h1
      rw [h1, Option.some.injEq] at h2
      exact h2
    · have hpad_i : (decide (i.val < octSize (cpIdxs d)) || sig.oct i == 0#128) = true :=
        List.all_eq_true.mp hpad i (List.mem_finRange i)
      simp only [hilt, decide_false, Bool.false_or, beq_iff_eq] at hpad_i
      rw [hpad_i, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  · -- Prove `covered gh.signedBodies pos (hmsgCporsIdx d) (hmsgCporsH d)`
    intro j
    have hf_mem : (hmsgField d j).toNat ∈ sorted :=
      (List.perm_insertionSort (· ≤ ·) _).mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨row, hrow, j', hpos', hidx', hbit⟩ := hcov_f _ hf_mem
    have hf_eq := hmsgField_toNat_eq d j
    have hdiv_eq : (hmsgField d j).toNat / CP_C = (hmsgCporsIdx d j).toNat := by
      rw [hf_eq]; unfold CP_C; cases hmsgCporsH d j <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hmod_eq : (hmsgField d j).toNat % CP_C = if hmsgCporsH d j then 1 else 0 := by
      rw [hf_eq]; unfold CP_C; cases hmsgCporsH d j <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hrow_in : (row.2.1, row.2.2) ∈ rowsAt gh.signedBodies pos := by
      unfold rowsAt
      exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hrow, decide_eq_true hpos'⟩, rfl⟩
    refine ⟨(row.2.1, row.2.2), hrow_in, j', ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [hidx', hdiv_eq]
    · rcases hbit with h0 | h1
      · exact Or.inl h0
      · rw [hmod_eq] at h1
        cases hh : hmsgCporsH d j with
        | true => exact Or.inr rfl
        | false => simp [hh] at h1

/-! ### 6. Terminal Deterministic Forgery Contradiction -/

private theorem rloOf132_combine132 (rlo : Bytes 16) (rhi : BitVec 4) :
    rloOf132 (combine132 rlo rhi) = rlo := by
  unfold rloOf132 combine132
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
  simp [hi]

private theorem rhiOf132_combine132 (rlo : Bytes 16) (rhi : BitVec 4) :
    rhiOf132 (combine132 rlo rhi) = rhi := by
  unfold rhiOf132 combine132
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
  have hge : ¬ (128 + i < 128) := by omega
  have hsub : 128 + i - 128 = i := by omega
  simp [hi, hge, hsub]

/-- **Terminal Forgery Contradiction:** under `CoupleRel`, a fresh verified forgery with
`gh.signedBodies ⊆ tape` and `hhm_log` is impossible! -/
theorem terminal_forgery_false {sk : SecretKey} {g : Table w3Config.Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    (hwp : ∀ w, ValidWotsPrefix (wp w))
    {tape : DigestTape} {c : QueryCache HashSpec} {rem_t : DigestTape} {gh : GhostTrace}
    {st : BlindConfig.State w3Config} {gs : Record w3Config.Source × Bool}
    (hrel : CoupleRel sk g hi wp tape (c, rem_t, gh) (st, gs))
    (log : SigningLog W3_SIZES) (mStar : Message) (sigBytes : Bytes SIG_BYTES)
    (hsb_sub : ∀ row ∈ gh.signedBodies, row ∈ tape)
    (hhm_log : ∀ ctr m r d us buildSig,
      gh.honestHmsg (w3QHmsg ctr m r) = true →
      c (w3QHmsg ctr m r) = some d →
      cpAccept d = true →
      w3SignBodyPlan wp (hmsgPos d) (hmsgCporsIdx d) (hmsgCporsH d) r ctr = some (us, buildSig) →
      log.Contains m (buildSig g))
    (hnot_in : ¬ log.Contains mStar sigBytes)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (verifyTrace mStar (g w3PkSource) sigBytes))
    (hver : (evalWithAnswerFn (cacheHash c) (verifyTrace mStar (g w3PkSource) sigBytes)).output.isSome = true) :
    False := by
  let gW : Table W3Source := g
  let fv : ForcedView sk gW hi wp tape c gh := forcedViewOfCoupleRel hrel
  simp only [verifyTrace] at hsat hver
  set parsed := decodeSig sigBytes
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind] at hver
  set hmsgDig := evalWithAnswerFn (cacheHash c) (hashHmsg parsed.rlo parsed.rhc mStar)
  have hcan : cpCanonical hmsgDig parsed.cp = true := by
    by_contra hbad
    have hbf : cpCanonical hmsgDig parsed.cp = false := Bool.eq_false_iff.mpr hbad
    simp [hbf] at hver
  have hnot_can : (!cpCanonical hmsgDig parsed.cp) = false := by simp [hcan]
  simp only [hnot_can, Bool.false_eq_true, ↓reduceIte] at hsat hver
  have hacc : cpAccept hmsgDig = true := (Bool.and_eq_true _ _ |>.mp hcan).1
  have hpow : powGood hmsgDig = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacc).1).1
  have hdist : distinctIdx (hmsgCporsIdx hmsgDig) := distinctIdx_of_cpAccept hacc
  rw [allQueriesSat_bind] at hsat
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  set pos := hmsgPos hmsgDig
  set cpRoot := evalWithAnswerFn (cacheHash c) (cpVerify pos (cpSorted hmsgDig) parsed.cp)
  have hht_sat := hsat.2.2.1
  have hht_out : (evalWithAnswerFn (cacheHash c) (htVerify pos cpRoot parsed.ht)).1 =
      some (gW w3PkSource) := by
    cases hht : (evalWithAnswerFn (cacheHash c) (htVerify pos cpRoot parsed.ht)).1 with
    | none => rw [hht] at hver; simp at hver
    | some candPk =>
        rw [hht] at hver; dsimp only at hver
        simp only [evalWithAnswerFn_pure] at hver
        by_cases heq : candPk = gW w3PkSource
        · exact congrArg some heq
        · have hbf : (candPk == gW w3PkSource) = false := beq_false_of_ne heq
          dsimp only [gW] at hbf
          rw [if_neg (by simp [hbf])] at hver
          simp at hver
  simp only [htVerify] at hht_sat hht_out
  rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
  cases hr0 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 0 9 (layerTreeIdx pos 0) (layerLeafIdx pos 0) cpRoot parsed.ht.l0)).1 with
  | none => rw [hr0] at hht_out; simp at hht_out
  | some root0 =>
    rw [hr0] at hht_sat hht_out; dsimp only at hht_sat hht_out
    rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
    cases hr1 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 1 9 (layerTreeIdx pos 1) (layerLeafIdx pos 1) root0 parsed.ht.l1)).1 with
    | none => rw [hr1] at hht_out; simp at hht_out
    | some root1 =>
      rw [hr1] at hht_sat hht_out; dsimp only at hht_sat hht_out
      rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
      cases hr2 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 2 9 (layerTreeIdx pos 2) (layerLeafIdx pos 2) root1 parsed.ht.l2)).1 with
      | none => rw [hr2] at hht_out; simp at hht_out
      | some root2 =>
        rw [hr2] at hht_sat hht_out; dsimp only at hht_sat hht_out
        rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
        cases hr3 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 3 8 (layerTreeIdx pos 3) (layerLeafIdx pos 3) root2 parsed.ht.l3)).1 with
        | none => rw [hr3] at hht_out; simp at hht_out
        | some root3 =>
          rw [hr3] at hht_sat hht_out; dsimp only at hht_sat hht_out
          rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
          cases hr4 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 4 8 (layerTreeIdx pos 4) (layerLeafIdx pos 4) root3 parsed.ht.l4)).1 with
          | none => rw [hr4] at hht_out; simp at hht_out
          | some pkTop =>
            rw [hr4] at hht_out; simp only [evalWithAnswerFn_pure, Option.some.injEq] at hht_out
            -- Force all 5 HT layers top-down (4 -> 3 -> 2 -> 1 -> 0)
            let tr0 : W3TreeIdx 0 := ⟨layerTreeIdx pos 0, layerTreeIdx_lt pos 0⟩
            let lf0 : W3LeafIdx 0 := ⟨layerLeafIdx pos 0, layerLeafIdx_lt pos 0⟩
            let tr1 : W3TreeIdx 1 := ⟨layerTreeIdx pos 1, layerTreeIdx_lt pos 1⟩
            let lf1 : W3LeafIdx 1 := ⟨layerLeafIdx pos 1, layerLeafIdx_lt pos 1⟩
            let tr2 : W3TreeIdx 2 := ⟨layerTreeIdx pos 2, layerTreeIdx_lt pos 2⟩
            let lf2 : W3LeafIdx 2 := ⟨layerLeafIdx pos 2, layerLeafIdx_lt pos 2⟩
            let tr3 : W3TreeIdx 3 := ⟨layerTreeIdx pos 3, layerTreeIdx_lt pos 3⟩
            let lf3 : W3LeafIdx 3 := ⟨layerLeafIdx pos 3, layerLeafIdx_lt pos 3⟩
            let tr4 : W3TreeIdx 4 := ⟨layerTreeIdx pos 4, layerTreeIdx_lt pos 4⟩
            let lf4 : W3LeafIdx 4 := ⟨layerLeafIdx pos 4, layerLeafIdx_lt pos 4⟩
            have htr4_zero : tr4 = ⟨0, by decide⟩ := by
              apply Fin.ext; dsimp only [tr4, layerTreeIdx, layerPos, layerPosShift, layerHeight]
              have hlt := pos.isLt; omega
            have hpk_node : pkTop = gW (.inr (.xmssNode 4 tr4 ⟨layerHeight 4 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hht_out, htr4_zero]; rfl
            obtain ⟨hroot3_eq, c4, d4, hacc4, hl4_eq⟩ :=
              htLayerVerify_forced hwp fv 4 tr4 lf4 root3 parsed.ht.l4 hht_sat.2.2.2.2.1
                (hr4.trans (congrArg some hpk_node))
            have hroot3_node : root3 = gW (.inr (.xmssNode 3 tr3 ⟨layerHeight 3 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot3_eq]; congr 1; dsimp only [w3ChildRoot]; congr 1; congr 1
              exact Fin.ext (w3ChildTreeIdx_pos pos ⟨3, by omega⟩)
            obtain ⟨hroot2_eq, c3, d3, hacc3, hl3_eq⟩ :=
              htLayerVerify_forced hwp fv 3 tr3 lf3 root2 parsed.ht.l3 hht_sat.2.2.2.1
                (hr3.trans (congrArg some hroot3_node))
            have hroot2_node : root2 = gW (.inr (.xmssNode 2 tr2 ⟨layerHeight 2 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot2_eq]; congr 1; dsimp only [w3ChildRoot]; congr 1; congr 1
              exact Fin.ext (w3ChildTreeIdx_pos pos ⟨2, by omega⟩)
            obtain ⟨hroot1_eq, c2, d2, hacc2, hl2_eq⟩ :=
              htLayerVerify_forced hwp fv 2 tr2 lf2 root1 parsed.ht.l2 hht_sat.2.2.1
                (hr2.trans (congrArg some hroot2_node))
            have hroot1_node : root1 = gW (.inr (.xmssNode 1 tr1 ⟨layerHeight 1 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot1_eq]; congr 1; dsimp only [w3ChildRoot]; congr 1; congr 1
              exact Fin.ext (w3ChildTreeIdx_pos pos ⟨1, by omega⟩)
            obtain ⟨hroot0_eq, c1, d1, hacc1, hl1_eq⟩ :=
              htLayerVerify_forced hwp fv 1 tr1 lf1 root0 parsed.ht.l1 hht_sat.2.1
                (hr1.trans (congrArg some hroot1_node))
            have hroot0_node : root0 = gW (.inr (.xmssNode 0 tr0 ⟨layerHeight 0 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot0_eq]; congr 1; dsimp only [w3ChildRoot]; congr 1; congr 1
              exact Fin.ext (w3ChildTreeIdx_pos pos ⟨0, by omega⟩)
            obtain ⟨hcpRoot_eq, c0, d0, hacc0, hl0_eq⟩ :=
              htLayerVerify_forced hwp fv 0 tr0 lf0 cpRoot parsed.ht.l0 hht_sat.1
                (hr0.trans (congrArg some hroot0_node))
            have hcpRoot_node : cpRoot = gW (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)) := by
              rw [hcpRoot_eq]; congr 1
              have hp0 : w3PosOfWots0 tr0 lf0 = pos := w3PosOfWots0_pos pos
              dsimp only [w3ChildRoot]; rw [hp0]
            -- Force CPORS signature and coverage
            obtain ⟨hcp_eq, hcov_sb⟩ := cpVerify_forced fv hmsgDig parsed.cp hcan hsat.2.1 hcpRoot_node
            -- Final H_msg dichotomy
            set rStar : BitVec 132 := combine132 parsed.rlo (rhcRhi parsed.rhc)
            set ctrStar : BitVec 28 := rhcCtr parsed.rhc
            have hqhm_eq : w3QHmsg ctrStar mStar rStar = qHmsg parsed.rlo parsed.rhc mStar := by
              unfold w3QHmsg
              rw [rloOf132_combine132, rhiOf132_combine132, rhcOf_rhcRhi_rhcCtr]
            have hqhm_pub : PubCached c gh (w3QHmsg ctrStar mStar rStar) := by
              rw [hqhm_eq]; have h := hsat.1; unfold hashHmsg at h; rwa [allQueriesSat_query] at h
            have hc_hm : c (w3QHmsg ctrStar mStar rStar) = some hmsgDig := by
              have hc' := cache_eq_some_of_isSome hqhm_pub.1
              have hdig_eq : cacheHash c (w3QHmsg ctrStar mStar rStar) = hmsgDig := by
                rw [hqhm_eq]; rfl
              rwa [hdig_eq] at hc'
            cases hhm_flag : gh.honestHmsg (w3QHmsg ctrStar mStar rStar) with
            | false =>
                have hnotPl := plantedCache_none_of_hmsg' sk gW hi wp ctrStar mStar rStar
                have hceq := fv.cache_overlay _ (w3QHmsg_ne_qR ctrStar mStar rStar sk) hnotPl
                rw [hc_hm] at hceq
                have hcov_tape : covered tape pos (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) :=
                  covered_mono hsb_sub hcov_sb
                exact fv.no_pub_cov ctrStar mStar rStar hmsgDig hceq.symm hhm_flag
                  ⟨hpow, hdist, hcov_tape⟩
            | true =>
                have hplan : ∃ us buildSig,
                    w3SignBodyPlan wp pos (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) rStar ctrStar =
                      some (us, buildSig) ∧
                    buildSig gW = sigBytes := by
                  have ha0 : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨0, by omega⟩)) = some (c0, d0) := hacc0
                  have ha1 : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨1, by omega⟩)) = some (c1, d1) := hacc1
                  have ha2 : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨2, by omega⟩)) = some (c2, d2) := hacc2
                  have ha3 : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨3, by omega⟩)) = some (c3, d3) := hacc3
                  have ha4 : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨4, by omega⟩)) = some (c4, d4) := hacc4
                  unfold w3SignBodyPlan
                  rw [ha0, ha1, ha2, ha3, ha4]
                  refine ⟨_, _, rfl, ?_⟩
                  dsimp only
                  have henc : encodeSig parsed = sigBytes := encodeSig_decodeSig sigBytes
                  rw [← henc]
                  apply congrArg encodeSig
                  rcases parsed with ⟨rloP, cpP, ⟨l0P, l1P, l2P, l3P, l4P⟩, rhcP⟩
                  dsimp only [rStar, ctrStar] at hcp_eq hl0_eq hl1_eq hl2_eq hl3_eq hl4_eq ⊢
                  rw [rloOf132_combine132, rhiOf132_combine132, rhcOf_rhcRhi_rhcCtr,
                    ← cpSorted_eq_ofFields hmsgDig, hcp_eq, hl0_eq, hl1_eq, hl2_eq, hl3_eq, hl4_eq]
                  rfl
                obtain ⟨us, buildSig, hpl_eq, hsig_eq⟩ := hplan
                have hlogged := hhm_log ctrStar mStar rStar hmsgDig us buildSig
                  hhm_flag hc_hm hacc hpl_eq
                rw [hsig_eq] at hlogged
                exact hnot_in hlogged

end ShrincsGolfCandidate.W3.Sec.VerifyForced

#print axioms ShrincsGolfCandidate.W3.Sec.VerifyForced.site_forced
#print axioms ShrincsGolfCandidate.W3.Sec.VerifyForced.xmssClimb_forced
#print axioms ShrincsGolfCandidate.W3.Sec.VerifyForced.htLayerVerify_forced
#print axioms ShrincsGolfCandidate.W3.Sec.VerifyForced.cpVerify_forced
#print axioms ShrincsGolfCandidate.W3.Sec.VerifyForced.terminal_forgery_false
