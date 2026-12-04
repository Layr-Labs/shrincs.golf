import ShrincsGolfCandidate.W2.Sec.CouplingStep
import ShrincsGolfCandidate.W2.Sec.WotsC

/-!
# Deterministic Verifier-Forcing & Terminal Forgery Contradiction

Given a fixed oracle view `H q := (c q).getD 0#256` whose underlying cache `c` and ghost trace
`gh` satisfy `CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)` (projected to the `w2Config`-free
`ForcedView`), if `verifyTrace mStar (g w2PkSource) sigBytes` evaluates to `some ()` with every
hash query executed by `verifyTrace` cached in `c` and marked in `gh.pubQueried`, then:
1. Top-down across all 5 hypertree layers (`xmssClimb` → `wotsVerify` → `hashDigestC`), every
   `ht.lL` equals the exact honest layer signature for `wp (layerWotsId pos L)` and
   `forsRoot = g (.inr (.forsRoots pos))`.
2. Top-down across all 8 FORS trees (`hashForsRoots` → `forsClimb` → `hashForsLeaf`), every
   `fors t` agrees with the exact honest FORS tree signature on every auth slot the verifier reads
   (`14` slots for trees `0..5`, `13` for trees `6, 7`) and `∀ t : Fin 8, ∃ row ∈ gh.signedBodies,
   row.1 = pos ∧ leafKey t (row.2 t) = leafKey t (idxs t)`.
3. Under `gh.signedBodies ⊆ tape` (`log.WithinLifetime`) and the Phase-2 honest-signing log
   invariant (`hhm_log`), the `H_msg` query contradicts either `no_pub_cov` (if public) or
   `¬ log.Contains mStar sigBytes` (if honest, by `encodeSig_decodeSig`).
-/

namespace ShrincsGolfCandidate.W2.Sec.VerifyForced
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Sec.Events
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.WotsC
open ShrincsGolfCandidate.W2.Sec.BlindCore
open ShrincsGolfCandidate.W2.Sec.BlindReduction
open ShrincsGolfCandidate.W2.Sec.SpecModel
open ShrincsGolfCandidate.W2.Sec.Preplant
open ShrincsGolfCandidate.W2.Sec.CouplingStep

/-! ### 1. `AllQueriesSat` and `ForcedView` (`w2Config`-free projection of `CoupleRel`) -/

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

/-- `w2Config`-free projection of `CoupleRel` containing only the deterministic forcing invariants. -/
structure ForcedView (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256))
    (tape : DigestTape) (c : QueryCache HashSpec) (gh : GhostTrace) where
  seen : W2Source → Option (BitVec 128)
  stCache : QueryCache HashSpec
  extendsPlanted : ExtendsPlanted sk g hi wp c
  cache_overlay : ∀ q, (∀ m, q ≠ qR sk m) → plantedCache sk g hi wp q = none → c q = stCache q
  cache_disj_planted : ∀ q, stCache q ≠ none → plantedCache sk g hi wp q = none
  no_site_coll : ∀ v xs (y : BitVec 256), xs.length = (w2Parents v).length →
    stCache (w2QSite v xs) = some y → trunc128 y ≠ g (.inr v)
  no_digestC_coll : ∀ wid msgRoot ctr (y : BitVec 256),
    stCache (w2QDigestC wid msgRoot ctr) = some y →
    (digestCProjOfSplit w2SplitDigestC).proj y ≠ wotsTargetOfPrefix (wp wid)
  no_pub_cov : ∀ ctr m r (y : BitVec 256),
    stCache (qHmsg ctr m r) = some y → gh.honestHmsg (qHmsg ctr m r) = false →
    ¬ (powGood y = true ∧ covered tape (hmsgPos y) (hmsgForsIdx y))
  sec_fors : ∀ pos t pr b, seen (.inl (.fors pos t pr, b)) ≠ none →
    ∃ row ∈ gh.signedBodies, row.1 = pos ∧
      forsLeafIdx t (row.2 t) = 2 * pr.val + (if b then 1 else 0)
  sec_wots : ∀ wid pr b, seen (.inl (.wots wid pr, b)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ c' dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c', dig) ∧
      (wotsDigit dig ⟨2 * pr.val + (if b then 1 else 0), by cases b <;> have := pr.isLt <;> simp <;> omega⟩).toNat = 0
  sec_chain : ∀ wid ch stp, seen (.inr (.chain wid ch stp)) ≠ none →
    ∃ row ∈ gh.signedBodies, ∃ c' dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c', dig) ∧
      (wotsDigit dig ch).toNat ≤ stp.val + 1
  pub_site_seen : ∀ v, gh.pubQueried (w2QSite v ((w2Parents v).map g)) = true →
    ∀ u ∈ w2Parents v, seen u ≠ none

def forcedViewOfCoupleRel {sk : SecretKey} {g : Table w2Config.Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {rem : DigestTape} {gh : GhostTrace}
    {st : BlindConfig.State w2Config} {gs : Record w2Config.Source × Bool}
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
  sec_fors := hrel.sec_fors
  sec_wots := hrel.sec_wots
  sec_chain := hrel.sec_chain
  pub_site_seen := hrel.pub_site_seen

/-! ### 2. Master Site-Forcing Lemma -/

private theorem w2QSite_ne_qR (v : W2PublicSite) (xs : List (Bytes 16)) (sk : SecretKey) (m : Message) :
    w2QSite v xs ≠ qR sk m := by
  intro heq; have hd := congrArg w2DomainOf heq
  rw [w2DomainOf_w2QSite, w2DomainOf_qR] at hd; cases hd

private theorem w2QDigestC_ne_qR (wid : W2WotsId) (msgRoot : Bytes 16) (ctr : Bytes 3)
    (sk : SecretKey) (m : Message) : w2QDigestC wid msgRoot ctr ≠ qR sk m := by
  intro heq; have hd := congrArg w2DomainOf heq
  rw [w2DomainOf_w2QDigestC, w2DomainOf_qR] at hd; cases hd

private theorem qHmsg_ne_qR (ctr : Bytes 4) (m : Message) (r : Bytes 17)
    (sk : SecretKey) (m' : Message) : qHmsg ctr m r ≠ qR sk m' := by
  intro heq; have hd := congrArg w2DomainOf heq
  rw [w2DomainOf_qHmsg, w2DomainOf_qR] at hd; cases hd

private theorem plantedCache_none_of_hmsg' (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256))
    (ctr : Bytes 4) (m : Message) (r : Bytes 17) :
    plantedCache sk g hi wp (qHmsg ctr m r) = none := by
  cases hpl : plantedCache sk g hi wp (qHmsg ctr m r) with
  | none => rfl
  | some y =>
      rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid, k, _, hq⟩
      · have hd := congrArg w2DomainOf hq; rw [w2DomainOf_qHmsg, w2DomainOf_w2QSecret] at hd; cases hd
      · have hd := congrArg w2DomainOf hq; rw [w2DomainOf_qHmsg, w2DomainOf_w2QSite] at hd; cases hd
      · have hd := congrArg w2DomainOf hq; rw [w2DomainOf_qHmsg, w2DomainOf_w2QDigestC] at hd; cases hd

/-- Master forcing lemma for any public circuit node `v : W2PublicSite`. -/
theorem site_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (v : W2PublicSite) (xs : List (Bytes 16)) (hlen : xs.length = (w2Parents v).length)
    (hpub : PubCached c gh (w2QSite v xs))
    (heq : trunc128 (cacheHash c (w2QSite v xs)) = g (.inr v)) :
    xs = (w2Parents v).map g ∧ ∀ u ∈ w2Parents v, fv.seen u ≠ none := by
  have hxs : xs = (w2Parents v).map g := by
    by_contra hne
    have hnotPl : plantedCache sk g hi wp (w2QSite v xs) = none := by
      cases hpl : plantedCache sk g hi wp (w2QSite v xs) with
      | none => rfl
      | some y =>
          rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v', hq, _⟩ | ⟨wid, k, _, hq⟩
          · exact False.elim (w2QSecret_ne_w2QSite sk sp v xs hq.symm)
          · have hlen' : ((w2Parents v').map g).length = (w2Parents v').length := List.length_map _
            obtain ⟨rfl, hxs_eq⟩ := w2QSite_inj hlen hlen' hq
            exact False.elim (hne hxs_eq)
          · exact False.elim (w2QSite_ne_w2QDigestC v xs wid _ _ hq)
    have hceq : c (w2QSite v xs) = fv.stCache (w2QSite v xs) :=
      fv.cache_overlay _ (w2QSite_ne_qR v xs sk) hnotPl
    have hcsome : c (w2QSite v xs) = some (cacheHash c (w2QSite v xs)) :=
      cache_eq_some_of_isSome hpub.1
    rw [hcsome] at hceq
    exact fv.no_site_coll v xs (cacheHash c (w2QSite v xs)) hlen hceq.symm heq
  refine ⟨hxs, ?_⟩
  have hpq : gh.pubQueried (w2QSite v ((w2Parents v).map g)) = true := by rw [← hxs]; exact hpub.2
  exact fv.pub_site_seen v hpq

/-! ### 3. XMSS Climb Forcing -/

private def xmssNode_target_source (l : Fin 5) (tr : W2TreeIdx l)
    (h idx : Nat) (hh : h ≤ layerHeight l) (hidx : idx < 2 ^ (layerHeight l - h)) :
    W2Source :=
  if h0 : h = 0 then
    .inr (.wotsPk ⟨l, tr, ⟨idx, by simpa [h0] using hidx⟩⟩)
  else
    .inr (.xmssNode l tr ⟨h - 1, by omega⟩ ⟨idx, by
      have : layerHeight l - 1 - (h - 1) = layerHeight l - h := by omega
      rwa [this]⟩)

private theorem xmssNode_target_source_congr (l : Fin 5) (tr : W2TreeIdx l)
    {h₁ h₂ idx₁ idx₂ : Nat} {hh₁ : h₁ ≤ layerHeight l} {hh₂ : h₂ ≤ layerHeight l}
    {hi₁ : idx₁ < 2 ^ (layerHeight l - h₁)} {hi₂ : idx₂ < 2 ^ (layerHeight l - h₂)}
    (heqh : h₁ = h₂) (heqi : idx₁ = idx₂) :
    xmssNode_target_source l tr h₁ idx₁ hh₁ hi₁ = xmssNode_target_source l tr h₂ idx₂ hh₂ hi₂ := by
  subst heqh; subst heqi; rfl

private theorem xmssClimbAux_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W2TreeIdx l) :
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
      set v : W2PublicSite := .xmssNode l tr ⟨height, by omega⟩ ⟨idx / 2, by
        have : layerHeight l - 1 - height = layerHeight l - (height + 1) := by omega
        rwa [this]⟩
      have hv_target : xmssNode_target_source l tr (height + 1) (idx / 2) (by omega) hidx_div = .inr v := by
        unfold xmssNode_target_source; simp [v]
      have hlen2 : (w2Parents v).length = 2 := by dsimp only [v, w2Parents]; split_ifs <;> rfl
      have h2pow : 2 * 2 ^ (layerHeight l - (height + 1)) = 2 ^ (layerHeight l - height) := by
        rw [Nat.mul_comm, ← pow_succ]; congr 1; omega
      have hpar_def : (w2Parents v).map g =
          [g (xmssNode_target_source l tr height (2 * (idx / 2)) (by omega) (by omega)),
           g (xmssNode_target_source l tr height (2 * (idx / 2) + 1) (by omega) (by omega))] := by
        dsimp only [v, w2Parents, xmssNode_target_source]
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
          have hq : w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩] =
              qXmssNode (layerByte l) (addr48 tr.val) (addr16 (height + 1)) (addr16 (idx / 2))
                node (auth ⟨0, Nat.succ_pos rem⟩) := rfl
          have hpub : PubCached c gh (w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩]) := by
            rw [hq]; have h := hsat.1; unfold hashXmssNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩])) = g (.inr v) := by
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
          have hq : w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node] =
              qXmssNode (layerByte l) (addr48 tr.val) (addr16 (height + 1)) (addr16 (idx / 2))
                (auth ⟨0, Nat.succ_pos rem⟩) node := rfl
          have hpub : PubCached c gh (w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node]) := by
            rw [hq]; have h := hsat.1; unfold hashXmssNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node])) = g (.inr v) := by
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
theorem xmssClimb_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W2TreeIdx l) (lf : W2LeafIdx l)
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
    (by simpa using lf.isLt) pkLeaf auth hsat (by rw [htarget]; exact heval)
  refine ⟨?_, fun j => ?_⟩
  · simpa [xmssNode_target_source] using haux.1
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
          (Sum.inr (.xmssNode l tr lvl₁ i₁) : W2Source) = .inr (.xmssNode l tr lvl₂ i₂) := by
        rintro lvl₁ lvl₂ i₁ i₂ rfl hi; congr 2; exact Fin.ext hi
      exact hnode_eq (Fin.ext (by dsimp only; omega)) rfl

/-! ### 4. WOTS+C Chain, Leaf & Layer Forcing -/

private theorem wotsChain_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (wid : W2WotsId) (ch : Fin 20) :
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
      set v : W2PublicSite := .chain wid ch ⟨start, by omega⟩
      have hv_src : wotsNodeSource wid ch (start + 1) (by omega) = .inr v := by
        unfold wotsNodeSource; simp [v]
      have hq : w2QSite v [x] =
          qChain (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val)
            (addr16 ch.val) (addr16 start) x := rfl
      have hlen : ([x] : List (Bytes 16)).length = (w2Parents v).length := by
        dsimp only [v, w2Parents]; split_ifs <;> rfl
      have hpub : PubCached c gh (w2QSite v [x]) := by
        rw [hq]; have h := hsat.1; unfold hashChain at h
        rwa [allQueriesSat_map, allQueriesSat_query] at h
      have htr : trunc128 (cacheHash c (w2QSite v [x])) = g (.inr v) := by
        rw [hq, ← hv_src]; have h := ih.1; unfold hashChain at h
        simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
      obtain ⟨hxs, hseen⟩ := site_forced fv v [x] hlen hpub htr
      have hpar : w2Parents v = [wotsNodeSource wid ch start (by omega)] := by
        dsimp only [v, w2Parents, wotsNodeSource]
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
    (digestCProjOfSplit w2SplitDigestC).proj y₁ = (digestCProjOfSplit w2SplitDigestC).proj y₂ := by
  have hb₁ : (w2SplitDigestC y₁).1 = 0#8 :=
    (w2SplitDigestC_b0_zero y₁).mpr (Bool.and_eq_true _ _ |>.mp hg₁).1
  have hb₂ : (w2SplitDigestC y₂).1 = 0#8 :=
    (w2SplitDigestC_b0_zero y₂).mpr (Bool.and_eq_true _ _ |>.mp hg₂).1
  dsimp only [digestCProjOfSplit]
  rw [hb₁, hb₂, w2SplitDigestC_digits, w2SplitDigestC_digits, hdig]

/-- Single hypertree layer verification forcing. -/
private theorem layerSig_ext {hp : Nat} {a b : LayerSig hp}
    (h1 : a.wotsCtr = b.wotsCtr) (h2 : ∀ j, a.wotsSig j = b.wotsSig j)
    (h3 : ∀ j, a.xmssAuth j = b.xmssAuth j) : a = b := by
  rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
  simp only [LayerSig.mk.injEq]
  exact ⟨h1, funext h2, funext h3⟩

private theorem forsTreeSig_ext {a b : ForsTreeSig}
    (h1 : a.skVal = b.skVal) (h2 : ∀ j, a.auth j = b.auth j) : a = b := by
  rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩
  simp only [ForsTreeSigGen.mk.injEq]
  exact ⟨h1, funext h2⟩

theorem htLayerVerify_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    (hwp : ∀ w, ValidWotsPrefix (wp w))
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (l : Fin 5) (tr : W2TreeIdx l) (lf : W2LeafIdx l) (msgRoot : Bytes 16)
    (lsig : LayerSig (layerHeight l))
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh)
      (htLayerVerify l (layerHeight l) tr.val lf.val msgRoot lsig))
    (heval : (evalWithAnswerFn (cacheHash c)
      (htLayerVerify l (layerHeight l) tr.val lf.val msgRoot lsig)).1 =
      some (g (.inr (.xmssNode l tr ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, Nat.two_pow_pos _⟩)))) :
    let wid : W2WotsId := ⟨l, tr, lf⟩
    msgRoot = g (w2ChildRoot wid) ∧
    ∃ cHon digHon,
      wotsAcceptOfPrefix (wp wid) = some (cHon, digHon) ∧
      lsig = ⟨cHon, fun j => g (wotsSigSource wid digHon j), fun j => g (xmssAuthSource l tr lf j)⟩ := by
  dsimp only
  set wid : W2WotsId := ⟨l, tr, lf⟩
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
      have hpks_forced : (List.finRange 20).map pks = (w2Parents (.wotsPk wid)).map g := by
        have hq : w2QSite (.wotsPk wid) ((List.finRange 20).map pks) =
            qWotsPk (layerByte l) (addr48 tr.val) (addr16 lf.val) pks := by
          dsimp only [w2QSite]; congr 1; funext j; simp
        have hlen : ((List.finRange 20).map pks).length = (w2Parents (.wotsPk wid)).length := by
          simp [w2Parents]
        have hpub : PubCached c gh (w2QSite (.wotsPk wid) ((List.finRange 20).map pks)) := by
          rw [hq]; have h := hwsat.2.2.1
          unfold hashWotsPk at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
        have htr : trunc128 (cacheHash c (w2QSite (.wotsPk wid) ((List.finRange 20).map pks))) = g (.inr (.wotsPk wid)) := by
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
          simp [w2Parents] at hget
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
      have hsum_dig : (∑ j : Fin 20, (wotsDigit dig j).toNat) = 660 := by
        rw [w2SplitDigestC_sum_eq]
        have h := (Bool.and_eq_true _ _ |>.mp hgood).2
        simpa [WOTS_TARGET_SUM] using beq_iff_eq.mp h
      obtain ⟨j₀, hj₀_lt⟩ := const_sum_exists_lt_63 (d' := wotsDigit dig) hsum_dig
      obtain ⟨cHon, digHon, hacc, _⟩ := hseen_honest j₀ ((hchain_all j₀).2 hj₀_lt)
      have hgood_hon : wotsDigestGood digHon = true := wotsAcceptOfPrefix_good hacc
      have hdigs_eq : wotsDigit dig = wotsDigit digHon := by
        by_contra hne
        have hsum_hon : (∑ j : Fin 20, (wotsDigit digHon j).toNat) = 660 := by
          rw [w2SplitDigestC_sum_eq]
          have h := (Bool.and_eq_true _ _ |>.mp hgood_hon).2
          simpa [WOTS_TARGET_SUM] using beq_iff_eq.mp h
        obtain ⟨j₁, hj₁_lt⟩ := const_sum_bv6_exists_lt (d := wotsDigit digHon) (d' := wotsDigit dig)
          hsum_hon hsum_dig hne
        have hj₁_63 : (wotsDigit dig j₁).toNat < 63 := by
          have := (wotsDigit digHon j₁).isLt; omega
        obtain ⟨cHon', digHon', hacc', hle'⟩ := hseen_honest j₁ ((hchain_all j₁).2 hj₁_63)
        rw [hacc] at hacc'
        simp only [Option.some.injEq, Prod.mk.injEq] at hacc'
        rw [← hacc'.2] at hle'
        omega
      have hproj_eq : (digestCProjOfSplit w2SplitDigestC).proj dig = wotsTargetOfPrefix (wp wid) := by
        unfold wotsTargetOfPrefix; rw [hacc]
        exact digestCProj_eq_of_digits_eq hgood hgood_hon hdigs_eq
      set qd := w2QDigestC wid msgRoot lsig.wotsCtr
      have hqd_pub : PubCached c gh qd := by
        have h := hwsat.1; unfold hashDigestC at h; rwa [allQueriesSat_query] at h
      have hdig_eq_H : dig = cacheHash c qd := rfl
      have hst_none : fv.stCache qd = none := by
        cases hsc : fv.stCache qd with
        | none => rfl
        | some y =>
            have hpl_none : plantedCache sk g hi wp qd = none :=
              fv.cache_disj_planted qd (by simp [hsc])
            have hceq := fv.cache_overlay qd (w2QDigestC_ne_qR wid msgRoot lsig.wotsCtr sk) hpl_none
            rw [cache_eq_some_of_isSome hqd_pub.1, hsc, Option.some.injEq] at hceq
            have hnc := fv.no_digestC_coll wid msgRoot lsig.wotsCtr y hsc
            rw [← hceq, ← hdig_eq_H] at hnc
            exact False.elim (hnc hproj_eq)
      cases hpl : plantedCache sk g hi wp qd with
      | none =>
          have hceq := fv.cache_overlay qd (w2QDigestC_ne_qR wid msgRoot lsig.wotsCtr sk) hpl
          rw [cache_eq_some_of_isSome hqd_pub.1, hst_none] at hceq
          cases hceq
      | some y =>
          rcases plantedCache_some_cases hpl with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid', k, hk, hq⟩
          · exact False.elim (w2QSecret_ne_w2QDigestC sk sp wid msgRoot lsig.wotsCtr hq.symm)
          · exact False.elim (w2QSite_ne_w2QDigestC v _ wid msgRoot lsig.wotsCtr hq.symm)
          · obtain ⟨rfl, hmsg_eq, hctr_eq⟩ := w2QDigestC_inj.mp hq
            have hc_pl : c qd = some y := by
              rw [show qd = w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k) from hq]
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

/-! ### 5. FORS Verification Forcing -/

private def forsNode_target_source (pos : BitVec 44) (t : Fin 8)
    (h idx : Nat) (hh : h ≤ 14) (hidx : idx < 2 ^ (14 - h)) :
    W2Source :=
  if h0 : h = 0 then
    .inr (.forsLeaf pos t ⟨idx, by simpa [h0] using hidx⟩)
  else
    .inr (.forsNode pos t ⟨h - 1, by omega⟩ ⟨idx, by
      have : 13 - (h - 1) = 14 - h := by omega
      rwa [this]⟩)

private theorem forsNode_target_source_congr (pos : BitVec 44) (t : Fin 8)
    {h₁ h₂ idx₁ idx₂ : Nat} {hh₁ : h₁ ≤ 14} {hh₂ : h₂ ≤ 14}
    {hi₁ : idx₁ < 2 ^ (14 - h₁)} {hi₂ : idx₂ < 2 ^ (14 - h₂)}
    (heqh : h₁ = h₂) (heqi : idx₁ = idx₂) :
    forsNode_target_source pos t h₁ idx₁ hh₁ hi₁ = forsNode_target_source pos t h₂ idx₂ hh₂ hi₂ := by
  subst heqh; subst heqi; rfl

private theorem forsClimbAux_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (t : Fin 8) :
    ∀ (rem height idx : Nat) (hsum : height + rem ≤ 14)
      (hidx : idx < 2 ^ (14 - height))
      (node : Bytes 16) (auth : Fin rem → Bytes 16),
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (forsClimbAux pos t rem (height + 1) idx node auth) →
      evalWithAnswerFn (cacheHash c)
        (forsClimbAux pos t rem (height + 1) idx node auth) =
        g (forsNode_target_source pos t (height + rem) (idx / 2 ^ rem) hsum (by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
          have : 14 - (height + rem) + rem = 14 - height := by omega
          rwa [this])) →
      node = g (forsNode_target_source pos t height idx (by omega) hidx) ∧
      ∀ (j : Fin rem),
        let cur := idx / 2 ^ j.val
        let sib := if cur % 2 == 0 then cur + 1 else cur - 1
        have hsib : sib < 2 ^ (14 - (height + j.val)) := by
          have hpow : 2 ^ (14 - height) = 2 ^ j.val * 2 ^ (14 - (height + j.val)) := by
            rw [← pow_add]; congr 1; omega
          have hcur : cur < 2 ^ (14 - (height + j.val)) := by
            dsimp only [cur]
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hidx
          have heven : 2 ∣ 2 ^ (14 - (height + j.val)) := by
            have : 1 ≤ 14 - (height + j.val) := by omega
            rw [show 14 - (height + j.val) = (14 - (height + j.val) - 1) + 1 by omega, pow_succ]
            exact Nat.dvd_mul_left 2 _
          dsimp only [sib]; split_ifs with he
          · have : cur % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
          · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcur
        auth j = g (forsNode_target_source pos t (height + j.val) sib (by omega) hsib)
  | 0, height, idx, hsum, hidx, node, auth, _, heval => by
      simp only [forsClimbAux, evalWithAnswerFn_pure, Nat.add_zero, Nat.pow_zero, Nat.div_one] at heval
      exact ⟨heval, fun j => Fin.elim0 j⟩
  | rem + 1, height, idx, hsum, hidx, node, auth, hsat, heval => by
      have hidx_div : idx / 2 < 2 ^ (14 - (height + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by omega), show (2 ^ (14 - (height + 1))) * 2 =
          2 ^ (14 - height) by rw [← pow_succ]; congr 1; omega]
        exact hidx
      have hsum' : (height + 1) + rem ≤ 14 := by omega
      have htarget_eq :
          forsNode_target_source pos t (height + (rem + 1)) (idx / 2 ^ (rem + 1)) hsum (by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
            have : 14 - (height + (rem + 1)) + (rem + 1) = 14 - height := by omega
            rwa [this]) =
          forsNode_target_source pos t ((height + 1) + rem) ((idx / 2) / 2 ^ rem) hsum' (by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
            have : 14 - ((height + 1) + rem) + rem = 14 - (height + 1) := by omega
            rwa [this]) :=
        forsNode_target_source_congr pos t (by omega)
          (by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ])
      rw [htarget_eq] at heval
      simp only [forsClimbAux] at hsat heval
      set v : W2PublicSite := .forsNode pos t ⟨height, by omega⟩ ⟨idx / 2, by
        have : 13 - height = 14 - (height + 1) := by omega
        rwa [this]⟩
      have hv_target : forsNode_target_source pos t (height + 1) (idx / 2) (by omega) hidx_div = .inr v := by
        unfold forsNode_target_source; simp [v]
      have hlen2 : (w2Parents v).length = 2 := by dsimp only [v, w2Parents]; split_ifs <;> rfl
      have h2pow : 2 * 2 ^ (14 - (height + 1)) = 2 ^ (14 - height) := by
        rw [Nat.mul_comm, ← pow_succ]; congr 1; omega
      have hpar_def : (w2Parents v).map g =
          [g (forsNode_target_source pos t height (2 * (idx / 2)) (by omega) (by omega)),
           g (forsNode_target_source pos t height (2 * (idx / 2) + 1) (by omega) (by omega))] := by
        dsimp only [v, w2Parents, forsNode_target_source]
        by_cases h0 : height = 0 <;> simp [h0]
      have hstep :
          (node = g (forsNode_target_source pos t height idx (by omega) hidx) ∧
           auth ⟨0, Nat.succ_pos rem⟩ = g (forsNode_target_source pos t height
             (if idx % 2 == 0 then idx + 1 else idx - 1) (by omega) (by
               have heven : 2 ∣ 2 ^ (14 - height) := by
                 have : 1 ≤ 14 - height := by omega
                 rw [show 14 - height = (14 - height - 1) + 1 by omega, pow_succ]
                 exact Nat.dvd_mul_left 2 _
               split_ifs with he
               · have : idx % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
               · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx))) ∧
          ∀ (j' : Fin rem),
            let cur := (idx / 2) / 2 ^ j'.val
            let sib := if cur % 2 == 0 then cur + 1 else cur - 1
            have hsib : sib < 2 ^ (14 - (height + 1 + j'.val)) := by
              have hpow : 2 ^ (14 - (height + 1)) = 2 ^ j'.val * 2 ^ (14 - (height + 1 + j'.val)) := by
                rw [← pow_add]; congr 1; omega
              have hcur : cur < 2 ^ (14 - (height + 1 + j'.val)) := by
                dsimp only [cur]
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hidx_div
              have heven : 2 ∣ 2 ^ (14 - (height + 1 + j'.val)) := by
                have : 1 ≤ 14 - (height + 1 + j'.val) := by omega
                rw [show 14 - (height + 1 + j'.val) = (14 - (height + 1 + j'.val) - 1) + 1 by omega, pow_succ]
                exact Nat.dvd_mul_left 2 _
              dsimp only [sib]; split_ifs with he
              · have : cur % 2 = 0 := beq_iff_eq.mp he; obtain ⟨k, hk⟩ := heven; omega
              · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcur
            auth j'.succ = g (forsNode_target_source pos t (height + 1 + j'.val) sib (by omega) hsib) := by
        by_cases hbit : (idx % 2 == 0) = true
        · simp only [hbit, ↓reduceIte] at hsat heval ⊢
          rw [allQueriesSat_bind] at hsat
          rw [evalWithAnswerFn_bind] at heval
          have ih := forsClimbAux_forced fv pos t rem (height + 1) (idx / 2) hsum' hidx_div
            _ (fun j => auth j.succ) hsat.2 heval
          have hq : w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩] =
              qForsNode (pos48 pos) (addr16 t.val) (addr16 (height + 1)) (addr16 (idx / 2))
                node (auth ⟨0, Nat.succ_pos rem⟩) := rfl
          have hpub : PubCached c gh (w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩]) := by
            rw [hq]; have h := hsat.1; unfold hashForsNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w2QSite v [node, auth ⟨0, Nat.succ_pos rem⟩])) = g (.inr v) := by
            rw [hq, ← hv_target]; have h := ih.1; unfold hashForsNode at h
            simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
          have hxs := (site_forced fv v [node, auth ⟨0, Nat.succ_pos rem⟩] (by simp [hlen2]) hpub htr).1
          rw [hpar_def] at hxs
          simp only [List.cons.injEq, and_true] at hxs
          have hm : idx % 2 = 0 := beq_iff_eq.mp hbit
          refine ⟨⟨?_, ?_⟩, ih.2⟩
          · rw [hxs.1]; congr 1; exact forsNode_target_source_congr pos t rfl (by omega)
          · rw [hxs.2]; congr 1; exact forsNode_target_source_congr pos t rfl (by omega)
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hsat heval ⊢
          rw [allQueriesSat_bind] at hsat
          rw [evalWithAnswerFn_bind] at heval
          have ih := forsClimbAux_forced fv pos t rem (height + 1) (idx / 2) hsum' hidx_div
            _ (fun j => auth j.succ) hsat.2 heval
          have hq : w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node] =
              qForsNode (pos48 pos) (addr16 t.val) (addr16 (height + 1)) (addr16 (idx / 2))
                (auth ⟨0, Nat.succ_pos rem⟩) node := rfl
          have hpub : PubCached c gh (w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node]) := by
            rw [hq]; have h := hsat.1; unfold hashForsNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
          have htr : trunc128 (cacheHash c (w2QSite v [auth ⟨0, Nat.succ_pos rem⟩, node])) = g (.inr v) := by
            rw [hq, ← hv_target]; have h := ih.1; unfold hashForsNode at h
            simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
          have hxs := (site_forced fv v [auth ⟨0, Nat.succ_pos rem⟩, node] (by simp [hlen2]) hpub htr).1
          rw [hpar_def] at hxs
          simp only [List.cons.injEq, and_true] at hxs
          have hm : idx % 2 = 1 := by have hne : idx % 2 ≠ 0 := fun h0 => hbit (beq_iff_eq.mpr h0); omega
          refine ⟨⟨?_, ?_⟩, ih.2⟩
          · rw [hxs.2]; congr 1; exact forsNode_target_source_congr pos t rfl (by omega)
          · rw [hxs.1]; congr 1; exact forsNode_target_source_congr pos t rfl (by omega)
      refine ⟨hstep.1.1, fun j => ?_⟩
      cases j using Fin.cases with
      | zero =>
          change auth ⟨0, Nat.succ_pos rem⟩ = _
          rw [hstep.1.2]; congr 1
          exact forsNode_target_source_congr pos t (by simp) (by simp)
      | succ j' =>
          rw [hstep.2 j']
          congr 1
          have hdiv : idx / 2 / 2 ^ j'.val = idx / 2 ^ (j'.val + 1) := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ]
          exact forsNode_target_source_congr pos t (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ, hdiv])

private theorem forsVerifyTreesGen_spec (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14)
    (H : Hash) (P : Query → Prop)
    (pos : BitVec 44) (idxs : Fin 8 → Nat) (sig : ForsSig) :
    ∀ (rem idx : Nat) (acc : Fin 8 → Bytes 16),
      AllQueriesSat H P (forsVerifyTreesGen hf hle pos idxs sig rem idx acc) →
      ∀ (t : Fin 8),
        (t.val < idx →
          evalWithAnswerFn H (forsVerifyTreesGen hf hle pos idxs sig rem idx acc) t = acc t) ∧
        (idx ≤ t.val → t.val < idx + rem →
          let leaf := evalWithAnswerFn H (hashForsLeaf pos t (idxs t) (sig t).skVal)
          evalWithAnswerFn H (forsVerifyTreesGen hf hle pos idxs sig rem idx acc) t =
            evalWithAnswerFn H (forsClimb pos t (hf t + 1) (idxs t) leaf
              (cutAuth (hf t + 1) (hle t) (sig t).auth)) ∧
          AllQueriesSat H P (hashForsLeaf pos t (idxs t) (sig t).skVal) ∧
          AllQueriesSat H P (forsClimb pos t (hf t + 1) (idxs t) leaf
            (cutAuth (hf t + 1) (hle t) (sig t).auth)))
  | 0, idx, acc, _, t => ⟨fun _ => by simp [forsVerifyTreesGen], fun h1 h2 => by omega⟩
  | rem + 1, idx, acc, hsat, t => by
      simp only [forsVerifyTreesGen] at hsat ⊢
      by_cases h8 : idx < 8
      · simp only [h8, ↓reduceDIte] at hsat ⊢
        rw [allQueriesSat_bind] at hsat
        rw [allQueriesSat_bind] at hsat
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
        have ih := forsVerifyTreesGen_spec hf hle H P pos idxs sig rem (idx + 1) _ hsat.2.2 t
        constructor
        · intro ht
          have hkeep := ih.1 (by omega)
          have hne : (t.val == idx) = false := beq_false_of_ne (by omega)
          simpa [hne] using hkeep
        · intro hge hlt
          by_cases hteq : t.val = idx
          · have hkeep := ih.1 (by omega)
            have ht_fin : (⟨idx, h8⟩ : Fin 8) = t := Fin.ext hteq.symm
            simp only [hteq, beq_self_eq_true, ↓reduceIte] at hkeep
            subst ht_fin
            exact ⟨hkeep, hsat.1, hsat.2.1⟩
          · exact ih.2 (by omega) (by omega)
      · simp only [h8, ↓reduceDIte] at hsat ⊢
        have ih := forsVerifyTreesGen_spec hf hle H P pos idxs sig rem (idx + 1) acc hsat t
        constructor
        · intro ht; exact ih.1 (by omega)
        · intro _ _; have := t.isLt; omega

/-- The honest FORS signature shape of `w2SignBodyPlan`: revealed secret leaf, the auth slots the
verifier reads, and zero in the unused slot of each short tree. -/
def honestForsSig (g : Table W2Source) (pos : BitVec 44) (idxs : ForsIdx) : ForsSig :=
  fun t => ⟨g (forsSkSource pos t (idxs t)),
    fun j => if j.val < forsHm1 t + 1 then g (forsAuthSource pos t (idxs t) j) else 0#128⟩

/-- Full FORS verification forcing (per-tree heights): the secret leaf and every auth slot that the
verifier reads are forced, and every opened leaf was opened by an honest signature at `pos`. -/
theorem forsVerify_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (idxs : ForsIdx) (fsig : ForsSig)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (forsVerify pos idxs fsig))
    (heval : evalWithAnswerFn (cacheHash c) (forsVerify pos idxs fsig) = g (.inr (.forsRoots pos))) :
    (∀ t : Fin 8, (fsig t).skVal = g (forsSkSource pos t (idxs t)) ∧
      ∀ j : Fin 14, j.val < forsHm1 t + 1 →
        (fsig t).auth j = g (forsAuthSource pos t (idxs t) j)) ∧
    ∀ t : Fin 8, ∃ row ∈ gh.signedBodies, row.1 = pos ∧
      leafKey t (row.2 t) = leafKey t (idxs t) := by
  unfold forsVerify forsVerifyGen at hsat heval
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind] at heval
  set roots := evalWithAnswerFn (cacheHash c)
    (forsVerifyTreesGen forsHm1 forsA_le14 pos (forsLeafIdxs idxs) fsig FORS_K 0 (fun _ => 0#128))
  have hroots_forced : (List.finRange 8).map roots = (w2Parents (.forsRoots pos)).map g := by
    have hq : w2QSite (.forsRoots pos) ((List.finRange 8).map roots) =
        qForsRoots (pos48 pos) roots := by
      dsimp only [w2QSite]; congr 1; funext t; simp
    have hlen : ((List.finRange 8).map roots).length = (w2Parents (.forsRoots pos)).length := by
      simp [w2Parents]
    have hpub : PubCached c gh (w2QSite (.forsRoots pos) ((List.finRange 8).map roots)) := by
      rw [hq]; have h := hsat.2; unfold hashForsRoots at h
      rwa [allQueriesSat_map, allQueriesSat_query] at h
    have htr : trunc128 (cacheHash c (w2QSite (.forsRoots pos) ((List.finRange 8).map roots))) =
        g (.inr (.forsRoots pos)) := by
      rw [hq]; unfold hashForsRoots at heval
      simpa only [evalWithAnswerFn_map, eval_hashQuery] using heval
    exact (site_forced fv (.forsRoots pos) ((List.finRange 8).map roots) hlen hpub htr).1
  have hnode_eq : ∀ (t : Fin 8) {lvl₁ lvl₂ : Fin 14}
      {i₁ : Fin (2 ^ (13 - lvl₁.val))}
      {i₂ : Fin (2 ^ (13 - lvl₂.val))},
      lvl₁ = lvl₂ → i₁.val = i₂.val →
      (Sum.inr (.forsNode pos t lvl₁ i₁) : W2Source) = .inr (.forsNode pos t lvl₂ i₂) := by
    rintro t lvl₁ lvl₂ i₁ i₂ rfl hi; congr 2; exact Fin.ext hi
  have htree : ∀ t : Fin 8,
      ((fsig t).skVal = g (forsSkSource pos t (idxs t)) ∧
        ∀ j : Fin 14, j.val < forsHm1 t + 1 →
          (fsig t).auth j = g (forsAuthSource pos t (idxs t) j)) ∧
      ∃ row ∈ gh.signedBodies, row.1 = pos ∧ leafKey t (row.2 t) = leafKey t (idxs t) := by
    intro t
    have hH13 : forsHm1 t ≤ 13 := forsHm1_le t
    have hLlt : forsLeafIdx t (idxs t) < 2 * 2 ^ forsHm1 t := forsLeafIdx_lt t (idxs t)
    have hL14 : forsLeafIdx t (idxs t) < 2 ^ (14 - 0) := by
      have : 2 ^ forsHm1 t ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hH13
      omega
    have hLn : forsLeafIdx t (idxs t) < 2 ^ (forsHm1 t + 1) := by rw [pow_succ]; omega
    have ⟨hrt, hsat_lf, hsat_cl⟩ := (forsVerifyTreesGen_spec forsHm1 forsA_le14 (cacheHash c)
      (PubCached c gh) pos (forsLeafIdxs idxs) fsig FORS_K 0 (fun _ => 0#128) hsat.1 t).2
      (Nat.zero_le _) (by simp [FORS_K])
    dsimp only [forsLeafIdxs] at hrt hsat_lf hsat_cl
    have hroot_t : roots t =
        g (.inr (.forsNode pos t ⟨forsHm1 t, by omega⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
      have hget := congrArg (fun xs => xs[t.val]?) hroots_forced
      simp [w2Parents] at hget
      exact hget
    have hdiv_lt : forsLeafIdx t (idxs t) / 2 ^ (forsHm1 t + 1) <
        2 ^ (14 - (0 + (forsHm1 t + 1))) := by
      rw [Nat.div_eq_of_lt hLn]; exact Nat.two_pow_pos _
    have htarget : forsNode_target_source pos t (0 + (forsHm1 t + 1))
        (forsLeafIdx t (idxs t) / 2 ^ (forsHm1 t + 1)) (by omega) hdiv_lt =
        .inr (.forsNode pos t ⟨forsHm1 t, by omega⟩ ⟨0, Nat.two_pow_pos _⟩) := by
      unfold forsNode_target_source
      have hne : 0 + (forsHm1 t + 1) ≠ 0 := by omega
      rw [dif_neg hne]
      exact hnode_eq t (Fin.ext (by dsimp only; omega)) (Nat.div_eq_of_lt hLn)
    have hcl := forsClimbAux_forced fv pos t (forsHm1 t + 1) 0 (forsLeafIdx t (idxs t)) (by omega)
      hL14 _ (cutAuth (forsHm1 t + 1) (forsA_le14 t) (fsig t).auth) hsat_cl
      (by rw [htarget, ← hroot_t]; exact hrt.symm)
    set vlf : W2PublicSite := .forsLeaf pos t ⟨forsLeafIdx t (idxs t), hL14⟩
    have hlf_eq : evalWithAnswerFn (cacheHash c)
        (hashForsLeaf pos t (forsLeafIdx t (idxs t)) (fsig t).skVal) = g (.inr vlf) := by
      simpa [forsNode_target_source, vlf] using hcl.1
    have hq_lf : w2QSite vlf [(fsig t).skVal] =
        qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (forsLeafIdx t (idxs t))) (fsig t).skVal := rfl
    have hpub_lf : PubCached c gh (w2QSite vlf [(fsig t).skVal]) := by
      rw [hq_lf]; unfold hashForsLeaf at hsat_lf
      rwa [allQueriesSat_map, allQueriesSat_query] at hsat_lf
    have htr_lf : trunc128 (cacheHash c (w2QSite vlf [(fsig t).skVal])) = g (.inr vlf) := by
      rw [hq_lf]; unfold hashForsLeaf at hlf_eq
      simpa only [evalWithAnswerFn_map, eval_hashQuery] using hlf_eq
    obtain ⟨hxs_lf, hseen_lf⟩ := site_forced fv vlf [(fsig t).skVal] rfl hpub_lf htr_lf
    have hpar_lf : w2Parents vlf = [forsSkSource pos t (idxs t)] := rfl
    rw [hpar_lf] at hxs_lf hseen_lf
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs_lf
    have hseen_sk : fv.seen (forsSkSource pos t (idxs t)) ≠ none := hseen_lf _ (List.mem_cons_self ..)
    obtain ⟨row, hrow, hpos_eq, hidx_eq⟩ := fv.sec_fors pos t ⟨forsLeafIdx t (idxs t) / 2, by
      have : 2 ^ forsHm1 t ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hH13
      omega⟩ (forsLeafIdx t (idxs t) % 2 == 1) hseen_sk
    have hidx_key : leafKey t (row.2 t) = leafKey t (idxs t) := by
      rw [leafKey_eq_forsLeafIdx, leafKey_eq_forsLeafIdx, hidx_eq]
      by_cases hm : forsLeafIdx t (idxs t) % 2 = 1
      · simp [hm]; omega
      · have hm0 : (forsLeafIdx t (idxs t) % 2 == 1) = false := beq_false_of_ne hm
        simp [hm0]; omega
    refine ⟨⟨hxs_lf, fun j hj => ?_⟩, row, hrow, hpos_eq, hidx_key⟩
    have hcut : (fsig t).auth j =
        cutAuth (forsHm1 t + 1) (forsA_le14 t) (fsig t).auth ⟨j.val, hj⟩ := rfl
    rw [hcut, hcl.2 ⟨j.val, hj⟩]
    congr 1
    unfold forsAuthSource forsNode_target_source
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    · have hne : 0 + j.val ≠ 0 := by omega
      simp only [h0, hne, ↓reduceDIte]
      exact hnode_eq t (Fin.ext (by dsimp only; omega)) rfl
  exact ⟨fun t => (htree t).1, fun t => (htree t).2⟩

/-- Decoded signatures are canonical: `decodeSig` fills the unused short-tree auth slot with zero. -/
theorem forsCanon_decodeSig (b : Bytes SIG_BYTES) : ForsCanon (decodeSig b).fors := by
  intro t j hj
  by_cases h : t.val < 6
  · rw [forsHm1_of_lt h] at hj; have := j.isLt; omega
  · rw [forsHm1_of_ge h] at hj
    simp only [decodeSig, decodeForsSig, if_neg h, decodeForsShortTreeSig]
    exact padAuth_of_ge _ j hj

/-! ### 6. Terminal Deterministic Forgery Contradiction -/

/-- **Terminal Forgery Contradiction:** under `CoupleRel`, a fresh verified forgery with
`gh.signedBodies ⊆ tape` and `hhm_log` is impossible! -/
theorem terminal_forgery_false {sk : SecretKey} {g : Table w2Config.Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    (hwp : ∀ w, ValidWotsPrefix (wp w))
    {tape : DigestTape} {c : QueryCache HashSpec} {rem_t : DigestTape} {gh : GhostTrace}
    {st : BlindConfig.State w2Config} {gs : Record w2Config.Source × Bool}
    (hrel : CoupleRel sk g hi wp tape (c, rem_t, gh) (st, gs))
    (log : SigningLog W2_SIZES) (mStar : Message) (sigBytes : Bytes SIG_BYTES)
    (hsb_sub : ∀ row ∈ gh.signedBodies, row ∈ tape)
    (hhm_log : ∀ ctr m r d us buildSig,
      gh.honestHmsg (qHmsg ctr m r) = true →
      c (qHmsg ctr m r) = some d →
      powGood d = true →
      w2SignBodyPlan wp (hmsgPos d) (hmsgForsIdx d) r ctr = some (us, buildSig) →
      log.Contains m (buildSig g))
    (hnot_in : ¬ log.Contains mStar sigBytes)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (verifyTrace mStar (g w2PkSource) sigBytes))
    (hver : (evalWithAnswerFn (cacheHash c) (verifyTrace mStar (g w2PkSource) sigBytes)).output.isSome = true) :
    False := by
  let gW : Table W2Source := g
  let fv : ForcedView sk gW hi wp tape c gh := forcedViewOfCoupleRel hrel
  set parsed := decodeSig sigBytes
  simp only [verifyTrace] at hsat hver
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind] at hver
  set hmsgDig := evalWithAnswerFn (cacheHash c) (hashHmsg parsed.powCtr mStar parsed.r)
  have hpow : powGood hmsgDig = true := by
    by_contra hbad
    have hbf : powGood hmsgDig = false := Bool.eq_false_iff.mpr hbad
    simp [hbf] at hver
  have hnot_pow : (!powGood hmsgDig) = false := by simp [hpow]
  simp only [hnot_pow, Bool.false_eq_true, ↓reduceIte] at hsat hver
  rw [allQueriesSat_bind] at hsat
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  set pos := hmsgPos hmsgDig
  set idxs := hmsgForsIdx hmsgDig
  set forsRoot := evalWithAnswerFn (cacheHash c) (forsVerify pos idxs parsed.fors)
  have hht_sat := hsat.2.2.1
  have hht_out : (evalWithAnswerFn (cacheHash c) (htVerify pos forsRoot parsed.ht)).1 =
      some (gW w2PkSource) := by
    cases hht : (evalWithAnswerFn (cacheHash c) (htVerify pos forsRoot parsed.ht)).1 with
    | none => rw [hht] at hver; simp at hver
    | some candPk =>
        rw [hht] at hver; dsimp only at hver
        simp only [evalWithAnswerFn_pure] at hver
        by_cases heq : candPk = gW w2PkSource
        · exact congrArg some heq
        · have hbf : (candPk == gW w2PkSource) = false := beq_false_of_ne heq
          dsimp only [gW] at hbf
          rw [if_neg (by simp [hbf])] at hver
          simp at hver
  simp only [htVerify] at hht_sat hht_out
  rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
  cases hr0 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 0 9 (layerTreeIdx pos 0) (layerLeafIdx pos 0) forsRoot parsed.ht.l0)).1 with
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
        cases hr3 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 3 9 (layerTreeIdx pos 3) (layerLeafIdx pos 3) root2 parsed.ht.l3)).1 with
        | none => rw [hr3] at hht_out; simp at hht_out
        | some root3 =>
          rw [hr3] at hht_sat hht_out; dsimp only at hht_sat hht_out
          rw [allQueriesSat_bind] at hht_sat; rw [evalWithAnswerFn_bind] at hht_out
          cases hr4 : (evalWithAnswerFn (cacheHash c) (htLayerVerify 4 8 (layerTreeIdx pos 4) (layerLeafIdx pos 4) root3 parsed.ht.l4)).1 with
          | none => rw [hr4] at hht_out; simp at hht_out
          | some pkTop =>
            rw [hr4] at hht_out; simp only [evalWithAnswerFn_pure, Option.some.injEq] at hht_out
            subst hht_out
            -- Top-down forcing L = 4, 3, 2, 1, 0 with concrete tree/leaf indices
            let tr4 : W2TreeIdx 4 := ⟨layerTreeIdx pos 4, layerTreeIdx_lt pos 4⟩
            let lf4 : W2LeafIdx 4 := ⟨layerLeafIdx pos 4, layerLeafIdx_lt pos 4⟩
            let tr3 : W2TreeIdx 3 := ⟨layerTreeIdx pos 3, layerTreeIdx_lt pos 3⟩
            let lf3 : W2LeafIdx 3 := ⟨layerLeafIdx pos 3, layerLeafIdx_lt pos 3⟩
            let tr2 : W2TreeIdx 2 := ⟨layerTreeIdx pos 2, layerTreeIdx_lt pos 2⟩
            let lf2 : W2LeafIdx 2 := ⟨layerLeafIdx pos 2, layerLeafIdx_lt pos 2⟩
            let tr1 : W2TreeIdx 1 := ⟨layerTreeIdx pos 1, layerTreeIdx_lt pos 1⟩
            let lf1 : W2LeafIdx 1 := ⟨layerLeafIdx pos 1, layerLeafIdx_lt pos 1⟩
            let tr0 : W2TreeIdx 0 := ⟨layerTreeIdx pos 0, layerTreeIdx_lt pos 0⟩
            let lf0 : W2LeafIdx 0 := ⟨layerLeafIdx pos 0, layerLeafIdx_lt pos 0⟩
            have htr4_eq : tr4 = ⟨0, by decide⟩ := Fin.ext (layerTreeIdx_top pos)
            have hL4_eval : (evalWithAnswerFn (cacheHash c)
                (htLayerVerify 4 (layerHeight 4) tr4.val lf4.val root3 parsed.ht.l4)).1 =
                some (gW (.inr (.xmssNode 4 tr4 ⟨layerHeight 4 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩))) := by
              have h4 : (evalWithAnswerFn (cacheHash c)
                  (htLayerVerify 4 (layerHeight 4) tr4.val lf4.val root3 parsed.ht.l4)).1 = some (gW w2PkSource) := hr4
              rw [h4]; exact congrArg (fun x => some (gW (.inr x))) (by rw [htr4_eq]; rfl)
            obtain ⟨hroot3_eq, c4, d4, hacc4, hl4_eq⟩ :=
              htLayerVerify_forced hwp fv 4 tr4 lf4 root3 parsed.ht.l4 hht_sat.2.2.2.2.1 hL4_eval
            have hroot3_node : root3 = gW (.inr (.xmssNode 3 tr3 ⟨layerHeight 3 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot3_eq]; congr 1; dsimp only [w2ChildRoot]; congr 1; congr 1
              exact Fin.ext (w2ChildTreeIdx_pos pos ⟨3, by omega⟩)
            obtain ⟨hroot2_eq, c3, d3, hacc3, hl3_eq⟩ :=
              htLayerVerify_forced hwp fv 3 tr3 lf3 root2 parsed.ht.l3 hht_sat.2.2.2.1
                (hr3.trans (congrArg some hroot3_node))
            have hroot2_node : root2 = gW (.inr (.xmssNode 2 tr2 ⟨layerHeight 2 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot2_eq]; congr 1; dsimp only [w2ChildRoot]; congr 1; congr 1
              exact Fin.ext (w2ChildTreeIdx_pos pos ⟨2, by omega⟩)
            obtain ⟨hroot1_eq, c2, d2, hacc2, hl2_eq⟩ :=
              htLayerVerify_forced hwp fv 2 tr2 lf2 root1 parsed.ht.l2 hht_sat.2.2.1
                (hr2.trans (congrArg some hroot2_node))
            have hroot1_node : root1 = gW (.inr (.xmssNode 1 tr1 ⟨layerHeight 1 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot1_eq]; congr 1; dsimp only [w2ChildRoot]; congr 1; congr 1
              exact Fin.ext (w2ChildTreeIdx_pos pos ⟨1, by omega⟩)
            obtain ⟨hroot0_eq, c1, d1, hacc1, hl1_eq⟩ :=
              htLayerVerify_forced hwp fv 1 tr1 lf1 root0 parsed.ht.l1 hht_sat.2.1
                (hr1.trans (congrArg some hroot1_node))
            have hroot0_node : root0 = gW (.inr (.xmssNode 0 tr0 ⟨layerHeight 0 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) := by
              rw [hroot0_eq]; congr 1; dsimp only [w2ChildRoot]; congr 1; congr 1
              exact Fin.ext (w2ChildTreeIdx_pos pos ⟨0, by omega⟩)
            obtain ⟨hforsRoot_eq, c0, d0, hacc0, hl0_eq⟩ :=
              htLayerVerify_forced hwp fv 0 tr0 lf0 forsRoot parsed.ht.l0 hht_sat.1
                (hr0.trans (congrArg some hroot0_node))
            have hforsRoot_node : forsRoot = gW (.inr (.forsRoots pos)) := by
              rw [hforsRoot_eq]; congr 1
              have hp0 : w2PosOfWots0 tr0 lf0 = pos := w2PosOfWots0_pos pos
              dsimp only [w2ChildRoot]; rw [hp0]
            -- Force FORS signature and coverage
            obtain ⟨hfors_eq, hcov_sb⟩ := forsVerify_forced fv pos idxs parsed.fors hsat.2.1 hforsRoot_node
            -- Final H_msg dichotomy
            have hqhm_pub : PubCached c gh (qHmsg parsed.powCtr mStar parsed.r) := by
              have h := hsat.1; unfold hashHmsg at h; rwa [allQueriesSat_query] at h
            have hc_hm : c (qHmsg parsed.powCtr mStar parsed.r) = some hmsgDig :=
              cache_eq_some_of_isSome hqhm_pub.1
            cases hhm_flag : gh.honestHmsg (qHmsg parsed.powCtr mStar parsed.r) with
            | false =>
                have hnotPl := plantedCache_none_of_hmsg' sk gW hi wp parsed.powCtr mStar parsed.r
                have hceq := fv.cache_overlay _ (qHmsg_ne_qR parsed.powCtr mStar parsed.r sk) hnotPl
                rw [hc_hm] at hceq
                have hcov_tape : covered tape pos idxs := by
                  intro t
                  obtain ⟨row, hrow, hp, hi'⟩ := hcov_sb t
                  exact ⟨row, hsb_sub row hrow, hp, hi'⟩
                exact fv.no_pub_cov parsed.powCtr mStar parsed.r hmsgDig hceq.symm hhm_flag
                  ⟨hpow, hcov_tape⟩
            | true =>
                have hplan : ∃ us buildSig,
                    w2SignBodyPlan wp pos idxs parsed.r parsed.powCtr = some (us, buildSig) ∧
                    buildSig gW = sigBytes := by
                  have ha0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) = some (c0, d0) := hacc0
                  have ha1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) = some (c1, d1) := hacc1
                  have ha2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) = some (c2, d2) := hacc2
                  have ha3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) = some (c3, d3) := hacc3
                  have ha4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) = some (c4, d4) := hacc4
                  unfold w2SignBodyPlan
                  rw [ha0, ha1, ha2, ha3, ha4]
                  refine ⟨_, _, rfl, ?_⟩
                  dsimp only
                  have henc : encodeSig parsed = sigBytes := encodeSig_decodeSig sigBytes
                  have hcanon : ForsCanon parsed.fors := forsCanon_decodeSig sigBytes
                  rw [← henc]
                  apply congrArg encodeSig
                  have hfors_all : parsed.fors = honestForsSig gW pos idxs := by
                    funext t
                    refine forsTreeSig_ext (hfors_eq t).1 (fun j => ?_)
                    by_cases hj : j.val < forsHm1 t + 1
                    · rw [(hfors_eq t).2 j hj]
                      simp only [honestForsSig, hj, ↓reduceIte]
                    · rw [hcanon t j (by omega)]
                      simp only [honestForsSig, hj, ↓reduceIte]
                  rcases parsed with ⟨rP, pcP, fP, ⟨l0P, l1P, l2P, l3P, l4P⟩⟩
                  dsimp only at hfors_all hl0_eq hl1_eq hl2_eq hl3_eq hl4_eq
                  rw [hfors_all, hl0_eq, hl1_eq, hl2_eq, hl3_eq, hl4_eq]
                  rfl
                obtain ⟨us, buildSig, hpl_eq, hsig_eq⟩ := hplan
                have hlogged := hhm_log parsed.powCtr mStar parsed.r hmsgDig us buildSig
                  hhm_flag hc_hm hpow hpl_eq
                rw [hsig_eq] at hlogged
                exact hnot_in hlogged

end ShrincsGolfCandidate.W2.Sec.VerifyForced

#print axioms ShrincsGolfCandidate.W2.Sec.VerifyForced.site_forced
#print axioms ShrincsGolfCandidate.W2.Sec.VerifyForced.xmssClimb_forced
#print axioms ShrincsGolfCandidate.W2.Sec.VerifyForced.htLayerVerify_forced
#print axioms ShrincsGolfCandidate.W2.Sec.VerifyForced.forsVerify_forced
#print axioms ShrincsGolfCandidate.W2.Sec.VerifyForced.terminal_forgery_false
