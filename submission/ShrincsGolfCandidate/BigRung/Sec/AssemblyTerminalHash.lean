import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalOutcomes
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeAddresses

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame AssemblyStatements Sites BlindRates PrivateEncoding
open ShrincsGolfCandidate.BigRung.Spec

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

private noncomputable def pv (g : Table sites.Site) (d : TapeDigest.DState) (x : PrivateInput) : BitVec 256 :=
  if h : ∃ v, privOf v = some x then g h.choose else
    match x with
    | .rand m => (((d.out m).map Prod.fst).getD 0).setWidth 256
    | _ => 0

private theorem pv_source {g : Table sites.Site} {d : TapeDigest.DState} {v : Site} {x : PrivateInput}
    (h : privOf v = some x) : pv g d x = g v := by
  have hex : ∃ v, privOf v = some x := ⟨_, h⟩
  rw [pv, dif_pos hex, AssemblyBridge.privOf_injective hex.choose_spec h]

private theorem pv_rand {g : Table sites.Site} {d : TapeDigest.DState} {m : Message} {o : TapeDigest.Outcome}
    (h : d.out m = some o) : T128 (pv g d (.rand m)) = o.1 := by
  have hno : ¬ ∃ v, privOf v = some (.rand m) := by rintro ⟨v, hv⟩; cases v <;> cases hv
  rw [pv, dif_neg hno]
  simp only [h, Option.map_some, Option.getD_some, T128,
    BitVec.extractLsb'_setWidth_of_le (by decide : 0 + 128 ≤ 256), BitVec.extractLsb'_eq_self]

open Classical in
private noncomputable def base (g : Table sites.Site) (sk : SecretKey) (st : St7) (q : Query) : BitVec 256 :=
  if hx : ∃ x, request sk x = q then pv g st.2 hx.choose else
    (st.2.table q).getD ((st.1.2.table q).getD ((st.1.1.2.1.cache q).getD 0))

private theorem no_private_digest {sk : SecretKey} {q : Query}
    (h : classOf q = some .mdig ∨ classOf q = some .odig) : ¬ ∃ x, request sk x = q := by
  rintro ⟨x, rfl⟩
  rw [classOf_request] at h
  rcases h with h | h <;> cases x <;> cases h

private theorem hash_private (g : Table sites.Site) (sk : SecretKey) (st : St7) (x : PrivateInput) :
    BlindSitesSound.overlay sites g (base g sk st) (request sk x) = pv g st.2 x := by
  have hnone : sites.addr (request sk x) = none := by
    apply addr_eq_none_of_classOf
    rw [classOf_request]
    cases x <;> simp [PrivateInput.callClass]
  rw [BlindSitesSound.overlay_none hnone, base]
  have hex : ∃ x', request sk x' = request sk x := ⟨_, rfl⟩
  rw [dif_pos hex, request_injective sk hex.choose_spec]

structure Completion (sk : SecretKey) (g : Table sites.Site) (st : St7) (residual : Hash) : Prop where
  cache : Extends residual st.1.1.2.1.cache
  digest : Extends (BlindSitesSound.overlay sites g residual) st.2.table
  layer : Extends (BlindSitesSound.overlay sites g residual) st.1.2.table
  rand : RandAgrees (BlindSitesSound.overlay sites g residual) sk st.2
  planted : g = CircuitScheme.honestTable (BlindSitesSound.overlay sites g residual)
    (LabelsStatements.startOf (BlindSitesSound.overlay sites g residual) sk)

/-- A no-key-hit run admits ONE extension simultaneously realizing the planted table, both digest
tables, all stored randomizers, and the residual cache used by the site replay. -/
theorem completion_of (routing : RoutingInv) (logged : HandlerLog) (cache : CacheLogged)
    (a : Adversary sizes) (Q : ℕ) (t : List TapeDigest.Row) (g : Table sites.Site)
    (w : CutOut × St7) (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)))
    (sk : SecretKey) (hkey : ¬ keyHit (sk, w)) : ∃ residual, Completion sk g w.2 residual := by
  obtain ⟨hs, hd, hl⟩ := routing a Q t g w hw
  refine ⟨base g sk w.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y hy
    have hq := cache _ (MGL a Q) t g w hw q (by rw [hy]; exact Option.some_ne_none _)
    rw [logged _ _ t g w hw] at hq
    have hpriv : ¬ ∃ x, request sk x = q := fun hx => hkey ((PrivateRate.hit_iff _ _).mpr ⟨q, hq, hx⟩)
    have hD : w.2.2.table q = none := by
      by_contra hn
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hn
      exact (hs q hq).1 (hd q y' hy')
    have hL : w.2.1.2.table q = none := by
      by_contra hn
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hn
      exact (hs q hq).2 (hl q y' hy')
    simp [base, hpriv, hD, hL, hy]
  · intro q y hy
    have hc := hd q y hy
    rw [BlindSitesSound.overlay_none (addr_eq_none_of_classOf (by simp [hc]))]
    simp [base, no_private_digest (sk := sk) (Or.inl hc), hy]
  · intro q y hy
    have hc := hl q y hy
    have hD : w.2.2.table q = none := by
      by_contra hn
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hn
      rw [hd q y' hy'] at hc
      cases hc
    rw [BlindSitesSound.overlay_none (addr_eq_none_of_classOf (by simp [hc]))]
    simp [base, no_private_digest (sk := sk) (Or.inr hc), hD, hy]
  · intro m o ho
    change T128 (BlindSitesSound.overlay sites g _ (request sk (.rand m))) = _
    rw [hash_private]
    exact pv_rand ho
  · apply CircuitScheme.honestTable_unique
    · exact fun v hv => (BlindSitesSound.overlay_wire sites_laws g _ hv).symm
    · intro v hv
      cases v with
      | oseed i key chain =>
        have hc : chain.val < 2 ^ 8 := lt_of_lt_of_le chain.isLt ((layer_chains_le i).1.trans (by decide))
        rw [LabelsStatements.startOf, oseed_bridge i _ _ key.isLt hc sk]
        change _ = BlindSitesSound.overlay sites g _ (request sk (.oseed i _ _))
        rw [hash_private]
        simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
          (pv_source (g := g) (d := w.2.2) (v := .oseed i key chain) rfl).symm
      | fseed idx gc group chain =>
        have hg : group.val < 2 ^ 4 := lt_of_lt_of_le group.isLt (by decide : child.k ≤ 2 ^ 4)
        have hc : chain.val < 2 ^ 8 := lt_of_lt_of_le chain.isLt (by decide : child.s ≤ 2 ^ 8)
        rw [LabelsStatements.startOf, fseed_bridge _ _ _ _ idx.isLt gc.isLt hg hc sk]
        change _ = BlindSitesSound.overlay sites g _ (request sk (.fseed _ _ _ _))
        rw [hash_private]
        simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
          (pv_source (g := g) (d := w.2.2) (v := .fseed idx gc group chain) rfl).symm
      | _ => cases hv

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.completion_of
