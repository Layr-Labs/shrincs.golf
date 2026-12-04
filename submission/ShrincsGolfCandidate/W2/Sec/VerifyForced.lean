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
   `fors t` equals the exact honest FORS tree signature and `∀ t : Fin 8, ∃ row ∈ gh.signedBodies,
   row.1 = pos ∧ row.2 t = idxs t`.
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
  sec_fors : ∀ pos pr b, seen (.inl (.pors pos pr, b)) ≠ none →
    ∃ row ∈ gh.signedBodies, row.1 = pos ∧ ∃ i : Fin 9, (row.2 i).toNat = 2 * pr.val + (if b then 1 else 0)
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

/-! ### 5. PORS+FP Verification Forcing -/

private theorem pors_xor_one_eq (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
      simp only [Nat.testBit_zero]
      split_ifs with h
      · simp [h, show (n + 1) % 2 = 1 by omega]
      · simp [show n % 2 = 1 by omega, show (n - 1) % 2 = 0 by omega]
  | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (1 : Nat) / 2 = 0 := rfl
      rw [h1, Nat.zero_testBit, Bool.xor_false]
      split_ifs with h <;> (congr 1; omega)

private theorem porsNodeSource_succ_eq (pos : BitVec 44) (lvl idx : Nat)
    (hlvl : lvl < PORS_A) (hidx : idx < 2 ^ (16 - lvl)) :
    porsNodeSource pos (lvl + 1) idx = .inr (.porsNode pos ⟨lvl, hlvl⟩ ⟨idx, hidx⟩) := by
  have h17 : PORS_A = 17 := rfl
  unfold porsNodeSource
  have hne : lvl + 1 ≠ 0 := by omega
  have hle : lvl + 1 ≤ 17 := by omega
  have hlt : idx < 2 ^ (17 - (lvl + 1)) := by
    rw [show 17 - (lvl + 1) = 16 - lvl by omega]; exact hidx
  simp only [hne, ↓reduceDIte, hle, hlt]
  congr 2

private theorem w2Parents_porsNode_map (g : Table W2Source) (pos : BitVec 44)
    (lvl idx : Nat) (hlvl : lvl < PORS_A) (hidx : idx < 2 ^ (16 - lvl)) :
    (w2Parents (.porsNode pos ⟨lvl, hlvl⟩ ⟨idx, hidx⟩)).map g =
      [g (porsNodeSource pos lvl (2 * idx)), g (porsNodeSource pos lvl (2 * idx + 1))] := by
  have h17 : PORS_A = 17 := rfl
  have hpow : 2 * 2 ^ (16 - lvl) = 2 ^ (17 - lvl) := by
    rw [Nat.mul_comm, ← pow_succ]; congr 1; omega
  have h2l : 2 * idx < 2 ^ (17 - lvl) := by omega
  have h2r : 2 * idx + 1 < 2 ^ (17 - lvl) := by omega
  dsimp only [w2Parents, porsNodeSource]
  by_cases h0 : lvl = 0
  · subst h0
    have h2l' : 2 * idx < 131072 := by simpa using h2l
    have h2r' : 2 * idx + 1 < 131072 := by simpa using h2r
    simp [h2l', h2r']
  · have hle : lvl ≤ 17 := by omega
    simp only [h0, ↓reduceDIte, hle, h2l, h2r, List.map_cons, List.map_nil]

private theorem porsVerifyStep_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (lvl : Nat) (hlvl : lvl < PORS_A)
    (auth : Fin PORS_MAX_AUTH → Bytes 16) :
    ∀ (cur : List (Nat × Bytes 16)) (authIdx : Nat),
      (∀ p ∈ cur, p.1 < 2 ^ (PORS_A - lvl)) →
      (hab : authIdx + (octStep (cur.map Prod.fst)).2.length ≤ PORS_MAX_AUTH) →
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (porsVerifyStep pos (lvl + 1) auth cur authIdx) →
      (evalWithAnswerFn (cacheHash c)
        (porsVerifyStep pos (lvl + 1) auth cur authIdx)).1 =
        (octStep (cur.map Prod.fst)).1.map (fun p => (p, g (porsNodeSource pos (lvl + 1) p))) →
      (∀ p ∈ cur, p.2 = g (porsNodeSource pos lvl p.1)) ∧
      (∀ i (hi : i < (octStep (cur.map Prod.fst)).2.length),
        auth ⟨authIdx + i, by omega⟩ =
          g (porsNodeSource pos lvl ((octStep (cur.map Prod.fst)).2[i]'hi)))
  | [], _, _, _, _, _ => by
      constructor
      · intro _ h; cases h
      · intro _ hi; simp [octStep] at hi
  | [(x, vx)], authIdx, hlt, hab, hsat, hout => by
      have h17 : PORS_A = 17 := rfl
      have hx : x < 2 ^ (17 - lvl) := by simpa [h17] using hlt (x, vx) List.mem_cons_self
      have hdiv : x / 2 < 2 ^ (16 - lvl) := by
        have hpow : 2 ^ (17 - lvl) = 2 ^ (16 - lvl) * 2 := by
          rw [← pow_succ]; congr 1; omega
        omega
      have hab0 : authIdx < PORS_MAX_AUTH := by
        simp only [List.map_cons, List.map_nil, octStep, List.length_singleton] at hab; omega
      set v : W2PublicSite := .porsNode pos ⟨lvl, hlvl⟩ ⟨x / 2, hdiv⟩
      have hlen2 : (w2Parents v).length = 2 := by dsimp only [v, w2Parents]; split_ifs <;> rfl
      have hv_src : porsNodeSource pos (lvl + 1) (x / 2) = .inr v :=
        porsNodeSource_succ_eq pos lvl (x / 2) hlvl hdiv
      have hpar := w2Parents_porsNode_map g pos lvl (x / 2) hlvl hdiv
      simp only [porsVerifyStep, dif_pos hab0, List.map_cons, List.map_nil, octStep] at hsat hout
      by_cases hev : (x % 2 == 0) = true
      · simp only [hev, ↓reduceIte, allQueriesSat_bind, allQueriesSat_pure, and_true,
          evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.cons.injEq, Prod.mk.injEq,
          true_and, and_true] at hsat hout
        have hq : w2QSite v [vx, auth ⟨authIdx, hab0⟩] =
            qPorsNode (pos48 pos) (addr16 (lvl + 1)) (addr16 (x / 2)) vx (auth ⟨authIdx, hab0⟩) := rfl
        have hpub : PubCached c gh (w2QSite v [vx, auth ⟨authIdx, hab0⟩]) := by
          rw [hq]; unfold hashPorsNode at hsat; rwa [allQueriesSat_map, allQueriesSat_query] at hsat
        have htr : trunc128 (cacheHash c (w2QSite v [vx, auth ⟨authIdx, hab0⟩])) = g (.inr v) := by
          rw [hq, ← hv_src]; unfold hashPorsNode at hout
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using hout
        have hxs := (site_forced fv v [vx, auth ⟨authIdx, hab0⟩] (by simp [hlen2]) hpub htr).1
        rw [hpar] at hxs
        simp only [List.cons.injEq, and_true] at hxs
        have hm : x % 2 = 0 := beq_iff_eq.mp hev
        have h2a : 2 * (x / 2) = x := by omega
        have h2b : 2 * (x / 2) + 1 = x ^^^ 1 := by rw [pors_xor_one_eq, if_pos hm]; omega
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · simp only [List.mem_singleton] at hp; subst hp
          rw [hxs.1, h2a]
        · simp only [List.map_cons, List.map_nil, octStep, List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [octStep, h2b] using hxs.2
      · simp only [hev, Bool.false_eq_true, ↓reduceIte, allQueriesSat_bind, allQueriesSat_pure,
          and_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.cons.injEq, Prod.mk.injEq,
          true_and, and_true] at hsat hout
        have hq : w2QSite v [auth ⟨authIdx, hab0⟩, vx] =
            qPorsNode (pos48 pos) (addr16 (lvl + 1)) (addr16 (x / 2)) (auth ⟨authIdx, hab0⟩) vx := rfl
        have hpub : PubCached c gh (w2QSite v [auth ⟨authIdx, hab0⟩, vx]) := by
          rw [hq]; unfold hashPorsNode at hsat; rwa [allQueriesSat_map, allQueriesSat_query] at hsat
        have htr : trunc128 (cacheHash c (w2QSite v [auth ⟨authIdx, hab0⟩, vx])) = g (.inr v) := by
          rw [hq, ← hv_src]; unfold hashPorsNode at hout
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using hout
        have hxs := (site_forced fv v [auth ⟨authIdx, hab0⟩, vx] (by simp [hlen2]) hpub htr).1
        rw [hpar] at hxs
        simp only [List.cons.injEq, and_true] at hxs
        have hm : x % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.mpr h0)
        have h2a : 2 * (x / 2) = x ^^^ 1 := by rw [pors_xor_one_eq, if_neg hm]; omega
        have h2b : 2 * (x / 2) + 1 = x := by omega
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · simp only [List.mem_singleton] at hp; subst hp
          rw [hxs.2, h2b]
        · simp only [List.map_cons, List.map_nil, octStep, List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [octStep, h2a] using hxs.1
  | (x, vx) :: (y, vy) :: rest, authIdx, hlt, hab, hsat, hout => by
      have h17 : PORS_A = 17 := rfl
      have hx : x < 2 ^ (17 - lvl) := by simpa [h17] using hlt (x, vx) List.mem_cons_self
      have hdiv : x / 2 < 2 ^ (16 - lvl) := by
        have hpow : 2 ^ (17 - lvl) = 2 ^ (16 - lvl) * 2 := by
          rw [← pow_succ]; congr 1; omega
        omega
      set v : W2PublicSite := .porsNode pos ⟨lvl, hlvl⟩ ⟨x / 2, hdiv⟩
      have hlen2 : (w2Parents v).length = 2 := by dsimp only [v, w2Parents]; split_ifs <;> rfl
      have hv_src : porsNodeSource pos (lvl + 1) (x / 2) = .inr v :=
        porsNodeSource_succ_eq pos lvl (x / 2) hlvl hdiv
      have hpar := w2Parents_porsNode_map g pos lvl (x / 2) hlvl hdiv
      simp only [porsVerifyStep, List.map_cons, octStep] at hsat hout hab
      by_cases hpair : (x % 2 == 0 && y == x + 1) = true
      · simp only [hpair, ↓reduceIte, allQueriesSat_bind, allQueriesSat_pure, and_true,
          evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons, List.cons.injEq,
          Prod.mk.injEq, true_and] at hsat hout hab
        have hq : w2QSite v [vx, vy] =
            qPorsNode (pos48 pos) (addr16 (lvl + 1)) (addr16 (x / 2)) vx vy := rfl
        have hpub : PubCached c gh (w2QSite v [vx, vy]) := by
          rw [hq]; have h := hsat.1; unfold hashPorsNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
        have htr : trunc128 (cacheHash c (w2QSite v [vx, vy])) = g (.inr v) := by
          rw [hq, ← hv_src]; have h := hout.1; unfold hashPorsNode at h
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
        have hxs := (site_forced fv v [vx, vy] (by simp [hlen2]) hpub htr).1
        rw [hpar] at hxs
        simp only [List.cons.injEq, and_true] at hxs
        have hp_and := Bool.and_eq_true _ _ |>.mp hpair
        have hm : x % 2 = 0 := beq_iff_eq.mp hp_and.1
        have hyx : y = x + 1 := beq_iff_eq.mp hp_and.2
        have h2a : 2 * (x / 2) = x := by omega
        have h2b : 2 * (x / 2) + 1 = y := by omega
        have ih := porsVerifyStep_forced fv pos lvl hlvl auth rest authIdx
          (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
          hab hsat.2 hout.2
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · rw [hxs.1, h2a]
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · rw [hxs.2, h2b]
            · exact ih.1 p hp''
        · simp only [List.map_cons, octStep, hpair, ↓reduceIte] at hi ⊢
          exact ih.2 i hi
      · simp only [hpair, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsat hout hab
        have hab0 : authIdx < PORS_MAX_AUTH := by omega
        have hab' : (authIdx + 1) + (octStep (((y, vy) :: rest).map Prod.fst)).2.length ≤ PORS_MAX_AUTH := by
          simp only [List.map_cons]; omega
        have hlt' : ∀ p ∈ (y, vy) :: rest, p.1 < 2 ^ (PORS_A - lvl) := fun p hp =>
          hlt p (List.mem_cons_of_mem _ hp)
        rw [dif_pos hab0] at hsat hout
        have hstep :
            vx = g (porsNodeSource pos lvl x) ∧
            auth ⟨authIdx, hab0⟩ = g (porsNodeSource pos lvl (x ^^^ 1)) ∧
            AllQueriesSat (cacheHash c) (PubCached c gh)
              (porsVerifyStep pos (lvl + 1) auth ((y, vy) :: rest) (authIdx + 1)) ∧
            (evalWithAnswerFn (cacheHash c)
              (porsVerifyStep pos (lvl + 1) auth ((y, vy) :: rest) (authIdx + 1))).1 =
              (octStep (((y, vy) :: rest).map Prod.fst)).1.map
                (fun p => (p, g (porsNodeSource pos (lvl + 1) p))) := by
          by_cases hev : (x % 2 == 0) = true
          · simp only [hev, ↓reduceIte, allQueriesSat_bind, allQueriesSat_pure, and_true,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons, List.cons.injEq,
              Prod.mk.injEq, true_and] at hsat hout
            have hq : w2QSite v [vx, auth ⟨authIdx, hab0⟩] =
                qPorsNode (pos48 pos) (addr16 (lvl + 1)) (addr16 (x / 2)) vx (auth ⟨authIdx, hab0⟩) := rfl
            have hpub : PubCached c gh (w2QSite v [vx, auth ⟨authIdx, hab0⟩]) := by
              rw [hq]; have h := hsat.1; unfold hashPorsNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
            have htr : trunc128 (cacheHash c (w2QSite v [vx, auth ⟨authIdx, hab0⟩])) = g (.inr v) := by
              rw [hq, ← hv_src]; have h := hout.1; unfold hashPorsNode at h
              simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
            have hxs := (site_forced fv v [vx, auth ⟨authIdx, hab0⟩] (by simp [hlen2]) hpub htr).1
            rw [hpar] at hxs
            simp only [List.cons.injEq, and_true] at hxs
            have hm : x % 2 = 0 := beq_iff_eq.mp hev
            have h2a : 2 * (x / 2) = x := by omega
            have h2b : 2 * (x / 2) + 1 = x ^^^ 1 := by rw [pors_xor_one_eq, if_pos hm]; omega
            exact ⟨by rw [hxs.1, h2a], by rw [hxs.2, h2b], hsat.2, by simpa only [List.map_cons] using hout.2⟩
          · simp only [hev, Bool.false_eq_true, ↓reduceIte, allQueriesSat_bind, allQueriesSat_pure,
              and_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons, List.cons.injEq,
              Prod.mk.injEq, true_and] at hsat hout
            have hq : w2QSite v [auth ⟨authIdx, hab0⟩, vx] =
                qPorsNode (pos48 pos) (addr16 (lvl + 1)) (addr16 (x / 2)) (auth ⟨authIdx, hab0⟩) vx := rfl
            have hpub : PubCached c gh (w2QSite v [auth ⟨authIdx, hab0⟩, vx]) := by
              rw [hq]; have h := hsat.1; unfold hashPorsNode at h; rwa [allQueriesSat_map, allQueriesSat_query] at h
            have htr : trunc128 (cacheHash c (w2QSite v [auth ⟨authIdx, hab0⟩, vx])) = g (.inr v) := by
              rw [hq, ← hv_src]; have h := hout.1; unfold hashPorsNode at h
              simpa only [evalWithAnswerFn_map, eval_hashQuery] using h
            have hxs := (site_forced fv v [auth ⟨authIdx, hab0⟩, vx] (by simp [hlen2]) hpub htr).1
            rw [hpar] at hxs
            simp only [List.cons.injEq, and_true] at hxs
            have hm : x % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.mpr h0)
            have h2a : 2 * (x / 2) = x ^^^ 1 := by rw [pors_xor_one_eq, if_neg hm]; omega
            have h2b : 2 * (x / 2) + 1 = x := by omega
            exact ⟨by rw [hxs.2, h2b], by rw [hxs.1, h2a], hsat.2, by simpa only [List.map_cons] using hout.2⟩
        have ih := porsVerifyStep_forced fv pos lvl hlvl auth ((y, vy) :: rest) (authIdx + 1)
          hlt' hab' hstep.2.2.1 hstep.2.2.2
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hstep.1
          · exact ih.1 p hp'
        · simp only [List.map_cons, octStep, hpair, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          cases i with
          | zero =>
              simpa only [Nat.add_zero, List.getElem_cons_zero] using hstep.2.1
          | succ i' =>
              have hi' : i' < (octStep (((y, vy) :: rest).map Prod.fst)).2.length := by
                simp only [List.map_cons]; simp only [List.length_cons] at hi; omega
              have hfin : (⟨authIdx + (i' + 1), by omega⟩ : Fin PORS_MAX_AUTH) =
                  ⟨(authIdx + 1) + i', by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin]
              simpa only [List.map_cons, List.getElem_cons_succ] using ih.2 i' hi'

private theorem list_eq_map_fst_of_snd {α β : Type} (f : α → β) :
    ∀ (l : List (α × β)), (∀ p ∈ l, p.2 = f p.1) → l = (l.map Prod.fst).map (fun a => (a, f a))
  | [], _ => rfl
  | (a, b) :: rest, h => by
      have h1 : b = f a := h (a, b) List.mem_cons_self
      have h2 := list_eq_map_fst_of_snd f rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp [h1, ← h2]

private theorem porsVerifyClimb_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (auth : Fin PORS_MAX_AUTH → Bytes 16) :
    ∀ (rem lvl : Nat) (cur : List (Nat × Bytes 16)) (authIdx : Nat),
      lvl + rem ≤ PORS_A →
      (∀ p ∈ cur, p.1 < 2 ^ (PORS_A - lvl)) →
      (hab : authIdx + (octAuthCoords lvl rem (cur.map Prod.fst)).length ≤ PORS_MAX_AUTH) →
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (porsVerifyClimb pos auth rem lvl cur authIdx) →
      (evalWithAnswerFn (cacheHash c)
        (porsVerifyClimb pos auth rem lvl cur authIdx)).1 =
        (Nat.iterate (fun u => (octStep u).1) rem (cur.map Prod.fst)).map
          (fun p => (p, g (porsNodeSource pos (lvl + rem) p))) →
      (∀ p ∈ cur, p.2 = g (porsNodeSource pos lvl p.1)) ∧
      (∀ i (hi : i < (octAuthCoords lvl rem (cur.map Prod.fst)).length),
        let coord := (octAuthCoords lvl rem (cur.map Prod.fst))[i]'hi
        auth ⟨authIdx + i, by omega⟩ = g (porsNodeSource pos coord.1 coord.2))
  | 0, lvl, cur, _, _, _, _, _, hout => by
      simp only [porsVerifyClimb, evalWithAnswerFn_pure, Function.iterate_zero_apply,
        Nat.add_zero] at hout
      refine ⟨fun p hp => ?_, fun i hi => by simp [octAuthCoords] at hi⟩
      rw [hout] at hp
      simp only [List.mem_map] at hp
      obtain ⟨a, _, ha⟩ := hp
      rcases p with ⟨x, vx⟩
      simp only [Prod.mk.injEq] at ha
      rw [← ha.1, ← ha.2]
  | rem + 1, lvl, cur, authIdx, hsum, hlt, hab, hsat, hout => by
      simp only [porsVerifyClimb, allQueriesSat_bind, allQueriesSat_pure, and_true,
        evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hsat hout
      set stepRes := evalWithAnswerFn (cacheHash c) (porsVerifyStep pos (lvl + 1) auth cur authIdx)
      have hshape := eval_porsVerifyStep_shape (cacheHash c) pos (lvl + 1) auth cur authIdx
      dsimp only at hshape
      have hnext_fst : stepRes.1.map Prod.fst = (octStep (cur.map Prod.fst)).1 := hshape.1
      have hnext_aidx : stepRes.2.1 = authIdx + (octStep (cur.map Prod.fst)).2.length := hshape.2.1
      have hcoords_eq : octAuthCoords lvl (rem + 1) (cur.map Prod.fst) =
          (octStep (cur.map Prod.fst)).2.map (fun s => (lvl, s)) ++
            octAuthCoords (lvl + 1) rem (octStep (cur.map Prod.fst)).1 := rfl
      have hlen_coords : (octAuthCoords lvl (rem + 1) (cur.map Prod.fst)).length =
          (octStep (cur.map Prod.fst)).2.length +
            (octAuthCoords (lvl + 1) rem (octStep (cur.map Prod.fst)).1).length := by
        rw [hcoords_eq, List.length_append, List.length_map]
      have hlt_next : ∀ p ∈ stepRes.1, p.1 < 2 ^ (PORS_A - (lvl + 1)) := by
        intro p hp
        have hm : p.1 ∈ (octStep (cur.map Prod.fst)).1 := by
          rw [← hnext_fst]; exact List.mem_map_of_mem hp
        obtain ⟨x, hx, hpx⟩ := octStep_fst_mem_div hm
        simp only [List.mem_map] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        have hqlt := hlt q hq
        have hpow : 2 ^ (PORS_A - lvl) = 2 ^ (PORS_A - (lvl + 1)) * 2 := by
          rw [← pow_succ]; congr 1; omega
        omega
      have hab_next : stepRes.2.1 + (octAuthCoords (lvl + 1) rem (stepRes.1.map Prod.fst)).length ≤
          PORS_MAX_AUTH := by
        rw [hnext_aidx, hnext_fst]; omega
      have hout_next :
          (evalWithAnswerFn (cacheHash c)
            (porsVerifyClimb pos auth rem (lvl + 1) stepRes.1 stepRes.2.1)).1 =
          (Nat.iterate (fun u => (octStep u).1) rem (stepRes.1.map Prod.fst)).map
            (fun p => (p, g (porsNodeSource pos ((lvl + 1) + rem) p))) := by
        rw [hnext_fst, ← Function.iterate_succ_apply (fun u => (octStep u).1) rem (cur.map Prod.fst),
          show (lvl + 1) + rem = lvl + (rem + 1) by omega]
        exact hout
      have ih := porsVerifyClimb_forced fv pos auth rem (lvl + 1) stepRes.1 stepRes.2.1
        (by omega) hlt_next hab_next hsat.2 hout_next
      have hstep_out : stepRes.1 =
          (octStep (cur.map Prod.fst)).1.map (fun p => (p, g (porsNodeSource pos (lvl + 1) p))) := by
        rw [← hnext_fst]
        exact list_eq_map_fst_of_snd (fun p => g (porsNodeSource pos (lvl + 1) p)) stepRes.1 ih.1
      have hstep_forced := porsVerifyStep_forced fv pos lvl (by omega) auth cur authIdx
        hlt (by omega) hsat.1 hstep_out
      refine ⟨hstep_forced.1, fun i hi => ?_⟩
      by_cases hlt_s : i < (octStep (cur.map Prod.fst)).2.length
      · have hget : (octAuthCoords lvl (rem + 1) (cur.map Prod.fst))[i]'hi =
            (lvl, (octStep (cur.map Prod.fst)).2[i]'hlt_s) := by
          simp only [hcoords_eq]
          rw [List.getElem_append_left (by rw [List.length_map]; exact hlt_s), List.getElem_map]
        dsimp only; rw [hget]
        exact hstep_forced.2 i hlt_s
      · set j := i - (octStep (cur.map Prod.fst)).2.length
        have hj : j < (octAuthCoords (lvl + 1) rem (stepRes.1.map Prod.fst)).length := by
          rw [hnext_fst]; omega
        have hget : (octAuthCoords lvl (rem + 1) (cur.map Prod.fst))[i]'hi =
            (octAuthCoords (lvl + 1) rem (stepRes.1.map Prod.fst))[j]'hj := by
          have hge : ((octStep (cur.map Prod.fst)).2.map (fun s => (lvl, s))).length ≤ i := by
            simp only [List.length_map]; omega
          simp only [hcoords_eq, List.getElem_append_right hge, List.length_map]
          congr 1
          · rw [hnext_fst]
        dsimp only; rw [hget]
        have hfin : (⟨authIdx + i, by omega⟩ : Fin PORS_MAX_AUTH) =
            ⟨stepRes.2.1 + j, by omega⟩ := Fin.ext (by dsimp only; rw [hnext_aidx]; omega)
        rw [hfin]
        exact ih.2 j hj

private theorem porsVerifyLeaves_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (sortedIdxs : List Nat) (skVals : Fin PORS_K → Bytes 16) :
    ∀ (rem i : Nat),
      i + rem ≤ PORS_K →
      (∀ k, i ≤ k → k < i + rem → sortedIdxs.getD k 0 < 131072) →
      AllQueriesSat (cacheHash c) (PubCached c gh)
        (porsVerifyLeaves pos sortedIdxs skVals rem i) →
      (∀ p ∈ evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sortedIdxs skVals rem i),
        p.2 = g (porsNodeSource pos 0 p.1)) →
      ∀ k (hk : k < PORS_K), i ≤ k → k < i + rem →
        skVals ⟨k, hk⟩ = g (porsSkSource pos (sortedIdxs.getD k 0)) ∧
        ∃ row ∈ gh.signedBodies, row.1 = pos ∧
          ∃ t : Fin 9, (row.2 t).toNat = sortedIdxs.getD k 0
  | 0, _, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, i, hsum, hlt, hsat, hout, k, hk, hlo, hhi => by
      have hi_lt : i < PORS_K := by omega
      simp only [porsVerifyLeaves, dif_pos hi_lt, allQueriesSat_bind, allQueriesSat_pure, and_true,
        evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hsat hout
      have hidx_lt : sortedIdxs.getD i 0 < 131072 := hlt i (le_refl _) (by omega)
      by_cases hki : k = i
      · subst hki
        set idx := sortedIdxs.getD k 0
        set vlf : W2PublicSite := .porsLeaf pos ⟨idx, hidx_lt⟩
        have hhead : evalWithAnswerFn (cacheHash c) (hashPorsLeaf pos idx (skVals ⟨k, hk⟩)) =
            g (.inr vlf) := by
          have hm := hout (idx, evalWithAnswerFn (cacheHash c) (hashPorsLeaf pos idx (skVals ⟨k, hk⟩)))
            List.mem_cons_self
          have hns : porsNodeSource pos 0 idx = .inr vlf := by
            unfold porsNodeSource; rw [dif_pos rfl, dif_pos hidx_lt]
          simpa only [hns] using hm
        have hq : w2QSite vlf [skVals ⟨k, hk⟩] =
            qPorsLeaf (pos48 pos) (addr16 (idx % 65536)) (addr16 (idx / 65536)) (skVals ⟨k, hk⟩) := rfl
        have hpub : PubCached c gh (w2QSite vlf [skVals ⟨k, hk⟩]) := by
          rw [hq]; have h := hsat.1
          unfold hashPorsLeaf at h
          rwa [allQueriesSat_map, allQueriesSat_query] at h
        have htr : trunc128 (cacheHash c (w2QSite vlf [skVals ⟨k, hk⟩])) = g (.inr vlf) := by
          rw [hq]; unfold hashPorsLeaf at hhead
          simpa only [evalWithAnswerFn_map, eval_hashQuery] using hhead
        obtain ⟨hxs, hseen⟩ := site_forced fv vlf [skVals ⟨k, hk⟩] rfl hpub htr
        have hpar : w2Parents vlf = [porsSkSource pos idx] := by
          dsimp only [w2Parents, porsSkSource, vlf]
          rw [dif_pos hidx_lt]
        rw [hpar] at hxs hseen
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
        have hseen_sk : fv.seen (porsSkSource pos idx) ≠ none := hseen _ List.mem_cons_self
        dsimp only [porsSkSource] at hseen_sk
        rw [dif_pos hidx_lt] at hseen_sk
        obtain ⟨row, hrow, hpos_eq, t, ht_eq⟩ :=
          fv.sec_fors pos ⟨idx / 2, by omega⟩ (idx % 2 == 1) hseen_sk
        have ht_val : (row.2 t).toNat = idx := by
          rw [ht_eq]
          by_cases hm : idx % 2 = 1
          · simp [hm]; omega
          · have hm0 : (idx % 2 == 1) = false := beq_false_of_ne hm
            simp [hm0]; omega
        exact ⟨hxs, row, hrow, hpos_eq, t, ht_val⟩
      · exact porsVerifyLeaves_forced fv pos sortedIdxs skVals rem (i + 1) (by omega)
          (fun j hj1 hj2 => hlt j (by omega) (by omega))
          hsat.2 (fun p hp => hout p (List.mem_cons_of_mem _ hp))
          k hk (by omega) (by omega)

private theorem iter_octStep_singleton_zero_vf :
    ∀ (k : Nat) (l : List Nat), l.Pairwise (· < ·) → l ≠ [] → (∀ x ∈ l, x < 2 ^ k) →
      Nat.iterate (fun u => (octStep u).1) k l = [0]
  | 0, l, hp, hne, hlt => by
      cases l with
      | nil => exact absurd rfl hne
      | cons a rest =>
          have ha : a = 0 := by have := hlt a List.mem_cons_self; omega
          cases rest with
          | nil => simp [ha]
          | cons b _ =>
              rw [List.pairwise_cons] at hp
              have := hp.1 b List.mem_cons_self
              have := hlt b (List.mem_cons_of_mem _ List.mem_cons_self); omega
  | k + 1, l, hp, hne, hlt => by
      rw [Function.iterate_succ_apply]
      refine iter_octStep_singleton_zero_vf k (octStep l).1 (octStep_strictSorted hp)
        (octStep_nonempty hne) (fun p hp' => ?_)
      obtain ⟨x, hx, rfl⟩ := octStep_fst_mem_div hp'
      have := hlt x hx; rw [pow_succ] at this; omega

private theorem forsVerify_forced_core {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (sorted : List Nat)
    (hsorted_len : sorted.length = PORS_K)
    (hsorted_pw : sorted.Pairwise (· < ·))
    (hsorted_lt : ∀ x ∈ sorted, x < 2 ^ PORS_A)
    (hoct : octAuthCount PORS_A sorted ≤ PORS_MAX_AUTH)
    (skVals : Fin PORS_K → Bytes 16) (auth : Fin PORS_MAX_AUTH → Bytes 16)
    (hsat1 : AllQueriesSat (cacheHash c) (PubCached c gh)
      (porsVerifyLeaves pos sorted skVals PORS_K 0))
    (hsat2 : AllQueriesSat (cacheHash c) (PubCached c gh)
      (porsVerifyClimb pos auth PORS_A 0
        (evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sorted skVals PORS_K 0)) 0))
    (heval :
      (let climbRes := evalWithAnswerFn (cacheHash c)
        (porsVerifyClimb pos auth PORS_A 0
          (evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sorted skVals PORS_K 0)) 0)
      if porsAuthPadZero auth climbRes.2.1 then
        match climbRes.1 with
        | [(_, root)] => some root
        | _ => none
      else none) = some (g (.inr (.porsNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)))) :
    (∀ i : Fin PORS_K, skVals i = g (porsSkSource pos (sorted.getD i.val 0))) ∧
    (∀ j : Fin PORS_MAX_AUTH, auth j =
      match (octAuthCoords 0 PORS_A sorted)[j.val]? with
      | some (lvl, sib) => g (porsNodeSource pos lvl sib)
      | none => 0#128) ∧
    (∀ k < PORS_K, ∃ row ∈ gh.signedBodies, row.1 = pos ∧
      ∃ t : Fin 9, (row.2 t).toNat = sorted.getD k 0) := by
  have hsorted_ne : sorted ≠ [] := by intro h; simp [h, PORS_K] at hsorted_len
  set leaves := evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sorted skVals PORS_K 0)
  have hleaves_fst : leaves.map Prod.fst = sorted := by
    have h1 := eval_porsVerifyLeaves_fst (cacheHash c) pos sorted skVals PORS_K 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h1
    exact h1
  have hleaves_lt : ∀ p ∈ leaves, p.1 < 2 ^ (PORS_A - 0) := by
    intro p hp
    have hm : p.1 ∈ sorted := by rw [← hleaves_fst]; exact List.mem_map_of_mem hp
    simpa only [Nat.sub_zero] using hsorted_lt p.1 hm
  have hshape := eval_porsVerifyClimb_shape (cacheHash c) pos auth PORS_A 0 leaves 0
  dsimp only at hshape
  rw [hleaves_fst] at hshape
  generalize hclimb_def : evalWithAnswerFn (cacheHash c) (porsVerifyClimb pos auth PORS_A 0 leaves 0) = climbRes at heval hshape
  have hit : Nat.iterate (fun u => (octStep u).1) PORS_A sorted = [0] :=
    iter_octStep_singleton_zero_vf PORS_A sorted hsorted_pw hsorted_ne hsorted_lt
  have htop_fst : climbRes.1.map Prod.fst = [0] := hshape.1.trans hit
  have hauth_used : climbRes.2.1 = (octAuthCoords 0 PORS_A sorted).length := by
    simpa only [Nat.zero_add, octAuthCount] using hshape.2.1
  rcases climbRes with ⟨top, authUsed, climbComp⟩
  dsimp only at htop_fst hauth_used heval
  have hpad : porsAuthPadZero auth authUsed = true := by
    by_contra hnp
    have hbf : porsAuthPadZero auth authUsed = false := Bool.eq_false_iff.mpr hnp
    rw [if_neg (by simp [hbf])] at heval
    cases heval
  have htop_eq : (evalWithAnswerFn (cacheHash c) (porsVerifyClimb pos auth PORS_A 0 leaves 0)).1 =
      (Nat.iterate (fun u => (octStep u).1) PORS_A (leaves.map Prod.fst)).map
        (fun p => (p, g (porsNodeSource pos (0 + PORS_A) p))) := by
    rw [hclimb_def, hleaves_fst, hit]
    simp only [List.map_cons, List.map_nil]
    cases top with
    | nil => simp at htop_fst
    | cons hd tl =>
        cases tl with
        | cons _ _ => simp at htop_fst
        | nil =>
            rw [if_pos hpad] at heval
            simp only [Option.some.injEq] at heval
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at htop_fst
            rcases hd with ⟨x0, r0⟩
            dsimp only at htop_fst heval
            subst htop_fst
            have hsrc : porsNodeSource pos (0 + PORS_A) 0 =
                .inr (.porsNode pos ⟨16, by decide⟩ ⟨0, by decide⟩) :=
              porsNodeSource_succ_eq pos 16 0 (by decide) (by decide)
            rw [heval, hsrc]
  have hab : 0 + (octAuthCoords 0 PORS_A (leaves.map Prod.fst)).length ≤ PORS_MAX_AUTH := by
    rw [Nat.zero_add, hleaves_fst]; exact hoct
  have hclimb := porsVerifyClimb_forced fv pos auth PORS_A 0 leaves 0 (le_refl _)
    hleaves_lt hab hsat2 htop_eq
  have hleaves_getD_lt : ∀ k, 0 ≤ k → k < 0 + PORS_K → sorted.getD k 0 < 131072 := by
    intro k _ hk
    have hmem : sorted.getD k 0 ∈ sorted := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    simpa [PORS_A] using hsorted_lt _ hmem
  have hlf := porsVerifyLeaves_forced fv pos sorted skVals PORS_K 0 (le_refl _)
    hleaves_getD_lt hsat1 hclimb.1
  refine ⟨fun i => (hlf i.val i.isLt (Nat.zero_le _) i.isLt).1, fun j => ?_,
    fun k hk => (hlf k hk (Nat.zero_le _) (by omega)).2⟩
  by_cases hlt : j.val < (octAuthCoords 0 PORS_A sorted).length
  · rw [List.getElem?_eq_getElem hlt]
    have hlt' : j.val < (octAuthCoords 0 PORS_A (leaves.map Prod.fst)).length := by
      rwa [hleaves_fst]
    have hauth_j := hclimb.2 j.val hlt'
    dsimp only at hauth_j
    have hfin : (⟨0 + j.val, by omega⟩ : Fin PORS_MAX_AUTH) = j := Fin.ext (Nat.zero_add _)
    rw [hfin] at hauth_j
    simpa only [hleaves_fst] using hauth_j
  · rw [List.getElem?_eq_none (by omega)]
    unfold porsAuthPadZero at hpad
    rw [List.all_eq_true] at hpad
    have hj := hpad j (List.mem_finRange j)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
    rcases hj with hbad | hzero
    · omega
    · exact hzero

/-- Full PORS+FP verification forcing: forces exact `skVals`, exact `auth` (including zero padding
on all slots `≥ octAuthCount`), and full leaf coverage `covered gh.signedBodies pos idxs`. -/
theorem forsVerify_forced {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {tape : DigestTape} {c : QueryCache HashSpec} {gh : GhostTrace}
    (fv : ForcedView sk g hi wp tape c gh)
    (pos : BitVec 44) (idxs : ForsIdx) (fsig : ForsSig)
    (hgood : porsIdxGood idxs = true)
    (hsat : AllQueriesSat (cacheHash c) (PubCached c gh) (forsVerify pos idxs fsig))
    (heval : (evalWithAnswerFn (cacheHash c) (forsVerify pos idxs fsig)).1 =
      some (g (.inr (.porsNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)))) :
    fsig = ⟨fun i => g (porsSkSource pos ((porsSorted idxs).getD i.val 0)),
      fun j => match (octAuthCoords 0 PORS_A (porsSorted idxs))[j.val]? with
        | some (lvl, sib) => g (porsNodeSource pos lvl sib)
        | none => 0#128⟩ ∧
    covered gh.signedBodies pos idxs := by
  rcases fsig with ⟨skVals, auth⟩
  have ⟨hinj, hoct⟩ := (porsIdxGood_iff idxs).mp hgood
  have hsorted_len : (porsSorted idxs).length = PORS_K := porsSorted_length idxs
  have hsorted_lt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
  have hsorted_pw : (porsSorted idxs).Pairwise (· < ·) :=
    (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
  unfold forsVerify at hsat heval
  dsimp only at hsat heval ⊢
  generalize hsorted_eq : porsSorted idxs = sorted at hsat heval hsorted_len hsorted_lt hsorted_pw hoct ⊢
  rw [allQueriesSat_bind, allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at heval
  have heval' :
      (let climbRes := evalWithAnswerFn (cacheHash c)
        (porsVerifyClimb pos auth PORS_A 0
          (evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sorted skVals PORS_K 0)) 0)
      if porsAuthPadZero auth climbRes.2.1 then
        match climbRes.1 with
        | [(_, root)] => some root
        | _ => none
      else none) = some (g (.inr (.porsNode pos ⟨16, by decide⟩ ⟨0, by decide⟩))) := by
    dsimp only
    generalize evalWithAnswerFn (cacheHash c)
      (porsVerifyClimb pos auth PORS_A 0
        (evalWithAnswerFn (cacheHash c) (porsVerifyLeaves pos sorted skVals PORS_K 0)) 0) = cr at heval ⊢
    rcases cr with ⟨top, authUsed, climbComp⟩
    dsimp only at heval ⊢
    split_ifs at heval ⊢
    · cases top with
      | nil => simp only [evalWithAnswerFn_pure] at heval; cases heval
      | cons a tl => cases tl <;> simpa only [evalWithAnswerFn_pure] using heval
    · simp only [evalWithAnswerFn_pure] at heval; cases heval
  obtain ⟨hsk, hauth, hcov⟩ := forsVerify_forced_core fv pos sorted
    hsorted_len hsorted_pw hsorted_lt hoct skVals auth hsat.1 hsat.2.1 heval'
  refine ⟨congrArg₂ ForsSig.mk (funext hsk) (funext hauth), hinj, fun j => ?_⟩
  · have hmem : (idxs j).toNat ∈ sorted := by
      rw [← hsorted_eq]; exact (porsSorted_mem_iff idxs _).mpr ⟨j, rfl⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    have hk_getD : sorted.getD k 0 = (idxs j).toNat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; exact hk_eq
    obtain ⟨row, hrow, hpos_eq, t, ht_eq⟩ := hcov k (by omega)
    refine ⟨row, hrow, hpos_eq, t, BitVec.eq_of_toNat_eq ?_⟩
    rw [ht_eq, hk_getD]

/-! ### 6. Terminal Deterministic Forgery Contradiction -/

private theorem w2ChildRoot_pos_succ (pos : BitVec 44) (l : Fin 4) :
    w2ChildRoot ⟨l.succ, ⟨layerTreeIdx pos l.succ, layerTreeIdx_lt pos l.succ⟩,
        ⟨layerLeafIdx pos l.succ, layerLeafIdx_lt pos l.succ⟩⟩ =
      .inr (.xmssNode l.castSucc ⟨layerTreeIdx pos l.castSucc, layerTreeIdx_lt pos l.castSucc⟩
        ⟨layerHeight l.castSucc - 1, by fin_cases l <;> decide⟩ ⟨0, Nat.two_pow_pos _⟩) := by
  rcases l with ⟨l, hl⟩
  dsimp only [w2ChildRoot, Fin.succ, Fin.castSucc, Fin.castAdd]
  congr 1; congr 1
  exact Fin.ext (w2ChildTreeIdx_pos pos ⟨l, hl⟩)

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
  have hpors : porsIdxGood (hmsgForsIdx hmsgDig) = true := ((Bool.and_eq_true _ _).mp hpow).2
  have hnot_pow : (!powGood hmsgDig) = false := by simp [hpow]
  simp only [hnot_pow, Bool.false_eq_true, ↓reduceIte] at hsat hver
  rw [allQueriesSat_bind] at hsat
  rw [evalWithAnswerFn_bind] at hver
  set pos := hmsgPos hmsgDig
  set idxs := hmsgForsIdx hmsgDig
  generalize hfv : evalWithAnswerFn (cacheHash c) (forsVerify pos idxs parsed.fors) = forsRes at hsat hver
  rcases forsRes with ⟨forsRootOpt, forsComp⟩
  cases forsRootOpt with
  | none => simp at hver
  | some forsRoot =>
    dsimp only at hsat hver
    rw [allQueriesSat_bind] at hsat
    rw [evalWithAnswerFn_bind] at hver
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
              have hroot3_node : root3 = gW (.inr (.xmssNode 3 tr3 ⟨layerHeight 3 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) :=
                hroot3_eq.trans (congrArg gW (w2ChildRoot_pos_succ pos ⟨3, by omega⟩))
              obtain ⟨hroot2_eq, c3, d3, hacc3, hl3_eq⟩ :=
                htLayerVerify_forced hwp fv 3 tr3 lf3 root2 parsed.ht.l3 hht_sat.2.2.2.1
                  (hr3.trans (congrArg some hroot3_node))
              have hroot2_node : root2 = gW (.inr (.xmssNode 2 tr2 ⟨layerHeight 2 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) :=
                hroot2_eq.trans (congrArg gW (w2ChildRoot_pos_succ pos ⟨2, by omega⟩))
              obtain ⟨hroot1_eq, c2, d2, hacc2, hl2_eq⟩ :=
                htLayerVerify_forced hwp fv 2 tr2 lf2 root1 parsed.ht.l2 hht_sat.2.2.1
                  (hr2.trans (congrArg some hroot2_node))
              have hroot1_node : root1 = gW (.inr (.xmssNode 1 tr1 ⟨layerHeight 1 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) :=
                hroot1_eq.trans (congrArg gW (w2ChildRoot_pos_succ pos ⟨1, by omega⟩))
              obtain ⟨hroot0_eq, c1, d1, hacc1, hl1_eq⟩ :=
                htLayerVerify_forced hwp fv 1 tr1 lf1 root0 parsed.ht.l1 hht_sat.2.1
                  (hr1.trans (congrArg some hroot1_node))
              have hroot0_node : root0 = gW (.inr (.xmssNode 0 tr0 ⟨layerHeight 0 - 1, by decide⟩ ⟨0, Nat.two_pow_pos _⟩)) :=
                hroot0_eq.trans (congrArg gW (w2ChildRoot_pos_succ pos ⟨0, by omega⟩))
              obtain ⟨hforsRoot_eq, c0, d0, hacc0, hl0_eq⟩ :=
                htLayerVerify_forced hwp fv 0 tr0 lf0 forsRoot parsed.ht.l0 hht_sat.1
                  (hr0.trans (congrArg some hroot0_node))
              have hforsRoot_node : forsRoot = gW (.inr (.porsNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)) := by
                rw [hforsRoot_eq]; congr 1
                have hp0 : w2PosOfWots0 tr0 lf0 = pos := w2PosOfWots0_pos pos
                dsimp only [w2ChildRoot]; rw [hp0]
              -- Force PORS+FP signature and coverage
              obtain ⟨hfors_eq, hcov_sb⟩ := forsVerify_forced fv pos idxs parsed.fors hpors hsat.2.1
                (by rw [hfv, hforsRoot_node])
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
                  have hcov_tape : covered tape pos idxs := covered_mono hsb_sub hcov_sb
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
                    rw [← henc]
                    apply congrArg encodeSig
                    rcases parsed with ⟨rP, pcP, fP, ⟨l0P, l1P, l2P, l3P, l4P⟩⟩
                    dsimp only at hfors_eq hl0_eq hl1_eq hl2_eq hl3_eq hl4_eq
                    rw [hfors_eq, hl0_eq, hl1_eq, hl2_eq, hl3_eq, hl4_eq]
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
